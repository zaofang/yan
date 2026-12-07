# ci-triage

Shadow pilot for #3052: scores each failed GitHub Actions attempt across the owners listed in
`owners` with Jev and appends one line to `~/.local/state/ci-triage/verdicts.jsonl`. It posts,
reruns and changes nothing on GitHub. Runs on quant-dev under a systemd user timer.

## Secrets

All in one 1Password vault, `CI Triage`, read at run time with `op read` by a service account
limited to that vault. The only secret on the host is the service account token.

| Item | Holds |
|---|---|
| `TypeSafe` | field `credential`: the TypeSafe API key |
| `GitHub <owner>` | field `credential`: a fine-grained PAT for that owner, all repositories, Actions read and Metadata read only |

## Files on the host

| Path | Holds |
|---|---|
| `~/.config/ci-triage/op.env` | `OP_SERVICE_ACCOUNT_TOKEN=...` and `CI_TRIAGE_TYPESAFE_REF=op://CI Triage/TypeSafe/credential`, mode 600 |
| `~/.config/ci-triage/owners` | One line per owner: `<owner> op://CI Triage/GitHub <owner>/credential` |
| `~/.config/ci-triage/private` | Optional: `owner/repo` per line, private repos whose logs may go to TypeSafe |
| `~/.local/lib/ci-triage/ci_triage.py` | Copy of `tools/ci_triage.py` |
| `~/.local/state/ci-triage/verdicts.jsonl` | One record per scored attempt |

## Install

Needs python3 (3.9 or later) and the 1Password CLI `op`.

```
install -Dm644 tools/ci_triage.py ~/.local/lib/ci-triage/ci_triage.py
install -Dm644 -t ~/.config/systemd/user tools/ci-triage/ci-triage.service tools/ci-triage/ci-triage.timer
systemctl --user daemon-reload
systemctl --user start ci-triage.service && journalctl --user -u ci-triage -n 20
systemctl --user enable --now ci-triage.timer
```

Stop with `systemctl --user disable --now ci-triage.timer`. Each tick makes at most 40 Jev calls.
