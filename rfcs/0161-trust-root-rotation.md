# 0161: Trust root rotation and revocation

- Status: draft
- Research: `docs/research/2026-11-30-completeness-gap-audit.md` (#2215); The Update Framework specification 1.0.33, sections 5.3 (root update) and 6.1 (key management); Go checksum database design (Russ Cox, "Transparent Logs for Skeptical Clients", 2019) and the `GOSUMDB` setting; Sigstore's TUF-distributed `trusted_root.json`; C2SP `signed-note` and `tlog-witness`
- Rows: filled in when accepted

## Summary

A `yan` release embeds the Yan log key, the witness set with its quorum, Sigstore's root and the release
signing identities (19.3, 19.6), and nothing says how any of them changes. A key that cannot be rotated
is a key whose compromise ends the registry's guarantees until every user installs a new toolchain, and
a toolchain update is itself verified with those keys. This RFC puts all of them in one versioned,
threshold-signed root document in the TUF root format, gives clients TUF's update rule for it, and
defines rotation, revocation, the emergency override and the incident runbook.

## Decisions

### D1: one root document, updated by TUF's chained rule

The toolchain embeds `root.json` version N in the TUF 1.0 root format. Its roles:

| Role | Keys | Signs |
|---|---|---|
| `root` | 5 offline hardware keys, threshold 3 | the next root version |
| `log` | the Yan log's `signed-note` keys, each `active` or `next` | checkpoints (19.3) |
| `witness` | the witness keys and the quorum | checkpoint cosignatures |
| `release` | the release build key and the rebuilder identities (Sigstore subject and issuer) | toolchain releases (19.6) |

Sigstore's own TUF root stays embedded as it is and is updated by Sigstore's TUF client; the Yan root
names its version floor only. Clients fetch `<index>/@root/<N+1>.json` until it is absent. Version
N+1 is accepted only if it is signed by a threshold of the `root` keys of version N and by a threshold
of its own `root` keys, its version is exactly N+1 and it has not expired (TUF 5.3.4 to 5.3.10). The
accepted root is stored beside the last checkpoint (19.3); the trusted root is the higher of the stored
and the embedded one. A root expires 365 days after signing and is re-signed before then. A rejected
update is a new error and verification stops: nothing falls back to the older root.

Options weighed: (1) TUF's root format and update rule only (recommended; one audited rule, the one
Sigstore and PyPI use, without running a TUF repository whose freshness the witnessed log already
gives); (2) a full TUF repository with targets, snapshot and timestamp roles (duplicates the log's
freshness and consistency guarantees; 19.3 rejected it); (3) keys baked into the binary with no update
path, as today (a compromise needs every user to reinstall).

- Decision: pending
- Row: pending

### D2: log key rotation and revocation

The `log` role always lists the next key beside the active one, so a planned rotation needs no root
update at the moment of the switch: the log starts signing with the `next` key and the following root
version marks it `active` and lists a new `next`. A checkpoint is accepted when signed by an `active` or
`next` key of the trusted root and cosigned by the witness quorum. Revocation is a root update that
drops the key. Because every checkpoint must still be consistent with the client's stored checkpoint
and cosigned by the witness quorum (19.3), a stolen log key alone cannot show a client a forked log;
the root update removes it before witnesses are also at risk.

- Decision: pending
- Row: pending

### D3: witness set and quorum

The witness set and the quorum change only by root update. The quorum stays a strict majority of the
listed witnesses and never falls below 2. A witness is removed by the root update that follows its
compromise or retirement.

- Decision: pending
- Row: pending

### D4: release signing and rebuilders

`yan self update` checks a release against the `release` role of the trusted root: the release build
signature and one independent rebuilder signature (19.6). A new release's embedded root must chain
from the trusted root by D1's rule, so an update cannot replace the root it was verified with.

- Decision: pending
- Row: pending

### D5: emergency override

A `trust_root` field in the user's `config.yag` (19.1) names a root file that replaces the embedded
and stored roots. The workspace file arrives with a cloned repository, so there the field is refused.
It exists for a compromise of the `root` keys themselves, for private registries and for air-gapped
mirrors. Every command that verifies against it reports a new warning naming the file and its root
version. Replacing the trust root after a root key compromise joins the permitted breakage list of
20.1.

- Decision: pending
- Row: pending

### D6: incident runbook

The repository publishes `SECURITY.md` and `docs/security/key-incident.md`. The runbook names the key
holders' roles, the steps for each key class (detect, revoke by root update, re-sign, publish an
advisory, notify witnesses), the time to a signed root update (24 hours for the `log` and `release`
roles), and the drill the release process runs once per minor release.

- Decision: pending
- Row: pending

## Spec changes

- 19.3 Trust roots: the root document, its roles and the update rule (D1), log keys (D2), witnesses (D3).
- 19.6: release signing against the `release` role (D4).
- 19.1 Configuration: `trust_root` in the user file only (D5).
- 20.1: permitted breakage gains trust root replacement after a root key compromise (D5).
- 25: a new error (root update rejected) and a new warning (override in effect), numbered with the rows.
