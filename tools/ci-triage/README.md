# ci-triage

Shadow pilot for #3052: scores each failed GitHub Actions attempt across the owners listed in
`owners` with every judge listed in `judges` (Jev and Fireworks Rune, both System One decision
models, same log and same questions) and appends one line to `~/.local/state/ci-triage/verdicts.jsonl`. It posts,
reruns and changes nothing on GitHub. Runs on quant-dev under a systemd user timer.

## Secrets

All in one 1Password vault, `Automation` (every key a machine reads unattended), read at run time with `op read` by the service account `quant-dev`
(read items on that vault only). The only secret on the host is the service account token.

| Item | Holds |
|---|---|
| `TypeSafe` | field `credential`: the TypeSafe API key |
| `Fireworks` | field `credential`: a Fireworks API key made for this use |
| `GitHub` | field `credential`: a fine-grained PAT with "Public repositories (read-only)" access, which can list runs and download job logs of any public repository. Expiry at most 366 days: zaofang and animal-spirits refuse fine-grained tokens with a longer lifetime (HTTP 403) |

## Files on the host

| Path | Holds |
|---|---|
| `~/.config/ci-triage/op.env` | `OP_SERVICE_ACCOUNT_TOKEN=...`, mode 600 |
| `~/.config/ci-triage/judges` | One line per judge: `<name> <endpoint> <model> <op:// key reference>`; delete a line to drop a judge |
| `~/.config/ci-triage/owners` | One line per owner, all with the same token: `<owner> op://Automation/GitHub/credential` |
| `~/.config/ci-triage/private` | Optional: `owner/repo` per line, private repos whose logs may go to the judges; needs a token with Actions read on them, which the public-only `GitHub` token lacks |
| `~/.local/lib/ci-triage/ci_triage.py` | Copy of `tools/ci_triage.py` |
| `~/.local/state/ci-triage/verdicts.jsonl` | One record per scored attempt |

`judges` for the pilot:

```
jev https://api.typesafe.ai/v1/systemone jev-latest op://Automation/TypeSafe/credential
rune https://api.fireworks.ai/inference/v1/systemone accounts/fireworks/models/rune op://Automation/Fireworks/credential
```

A judge that errors is recorded with its error; an attempt is retried next tick only when every
judge failed.

## Install

Needs python3 (3.9 or later) and the 1Password CLI `op`.

```
install -Dm644 tools/ci_triage.py ~/.local/lib/ci-triage/ci_triage.py
install -Dm644 -t ~/.config/systemd/user tools/ci-triage/ci-triage.service tools/ci-triage/ci-triage.timer
systemctl --user daemon-reload
systemctl --user start ci-triage.service
sudo journalctl _SYSTEMD_USER_UNIT=ci-triage.service -n 20
systemctl --user enable --now ci-triage.timer
```

quant-dev keeps no user journal, so logs are read with `sudo journalctl` as above. The last line
reads `scored N attempts since T, F owners or repos failed`; each failure is logged above it with
the owner or repo and GitHub's status and message, and the run then exits 1 so the unit shows failed.

Stop with `systemctl --user disable --now ci-triage.timer`. Each tick scores at most 40 attempts, one call per judge each.
