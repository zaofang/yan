# 0156: Platform packages: user-written platforms with an entry contract

- Status: accepted
- Research: [What yan can take from Roc](../docs/research/2026-11-30-roc.md)
- Rows: pending (#2405)

## Summary

A yan platform is one of a fixed list of capability bundles (`cli`, `service`, `job`, `wasm`,
`freestanding`; 7.4, 19.2), and a foreign host embeds yan through `@export` with a `yan_world *` built
from explicit grants (12.7). There is no way to write a domain platform in yan: a game loop, a
per-request web server, a plugin or modding host, a simulation step function. Roc makes this its central
idea: every app names one platform, the platform alone provides I/O, it declares what the app must
supply (`requires { ... for main : { init, update, render } }`) and which modules it exposes, and it
owns memory policy, so that "an I/O mismatch is caught at build time" and a platform can be a sandbox
(langref `platforms.md`, roc-lang.org/faq, read 2026-11-30). This RFC adds platform packages that keep
every yan security rule: a platform package is ordinary yan code layered on a built-in platform, so it
creates no new way to obtain host authority.

## Decisions

### D1: where a platform package gets its authority

R672 makes host handlers unforgeable: only the built-in platform before `main`, or a `yan_world`, builds
one, and user code only attenuates or wraps handles it was given. Options:

1. A platform package may construct host handlers itself (Roc's model, where the host is foreign code
   with full authority).
2. A platform package is layered on a built-in platform: it receives that platform's handlers like any
   `main`, and gives the app only handlers it builds by attenuating or wrapping them.

Option 1 adds a third trusted constructor and an unconfined class to audit (R673). Option 2 needs no
change to R672 or to RFC 0026's threat model: a platform package reaches the host only through
capabilities it was given, which section 7 already allows for any handler written in yan.

Recommendation: option 2. A foreign host that owns `main` (Roc's common case) keeps using 12.7 exports
with `yan_world`; D5 lets such a host present itself as a platform to the app.

- Decision: accepted as recommended (Antonio, "Accept all four", message `cmsg_01SJnkFw57Nxa3jfs4D1y1Qn5H6bfZij7oH2kYm5vaHXd1`, 2026-11-30)
- Row: pending (#2405)
### D2: the entry contract

Recommendation: a platform package declares one trait marked `@entry` (spelling to be settled in the
surface sections) that the application implements, for example `init`, `update` and `render` for a game
loop, or `handle(request)` for a server. The application package has no `main`; it names the platform
in `package.yag` (`platform = "@studio/game"`) and provides exactly one `impl` of the entry trait,
checked like any impl (E-codes of section 10 apply). The platform's own `main` runs on its base
platform, binds the handlers it chooses, and calls the entry methods. Type parameters of the entry trait
let the app pick types the platform treats abstractly, as Roc's `requires { [Model : model] for ... }`
does, through ordinary associated types (10).

- Decision: accepted as recommended (Antonio, "Accept all four", message `cmsg_01SJnkFw57Nxa3jfs4D1y1Qn5H6bfZij7oH2kYm5vaHXd1`, 2026-11-30)
- Row: pending (#2405)
### D3: ceilings and checking

Recommendation: a platform package declares the capability set it exposes to applications, as a
capability set (7.1, R431). An application's ceiling is that set, intersected with its own
`capabilities` list if it has one; using anything outside is E314, checked transitively as today
(19.2). The platform package itself has an ordinary ceiling against its base platform, and `yan audit`
shows both layers. A library package never names a platform, so libraries stay portable; if a library's
`uses` exceed what the chosen platform exposes, that is E314 at the application, which is Roc's "caught
at build time".

- Decision: accepted as recommended (Antonio, "Accept all four", message `cmsg_01SJnkFw57Nxa3jfs4D1y1Qn5H6bfZij7oH2kYm5vaHXd1`, 2026-11-30)
- Row: pending (#2405)
### D4: allocation and scheduling policy

Roc lets the host supply `malloc` and `free`, so a web server can give each request an arena. In yan,
`alloc` and `sched` are ambient capability handlers that any scope may rebind with `with` (7.3, 5.5).
Recommendation: no new mechanism. A platform binds `alloc` and `sched` around each entry call, which
already gives per-request arenas and per-frame budgets. The spec gains an example and a conformance case
showing it.

- Decision: accepted as recommended (Antonio, "Accept all four", message `cmsg_01SJnkFw57Nxa3jfs4D1y1Qn5H6bfZij7oH2kYm5vaHXd1`, 2026-11-30)
- Row: pending (#2405)
### D5: foreign hosts as platforms

Recommendation: a platform package may consist of a C host plus a yan shim. The shim's `@export`
functions take the `yan_world *` (12.7), build the exposed handlers from its grants, and call the
application's entry impl. The grants a `yan_world` carries stay the only host authority, as R672
requires, and the package's ceiling must list every capability the world can grant.

- Decision: accepted as recommended (Antonio, "Accept all four", message `cmsg_01SJnkFw57Nxa3jfs4D1y1Qn5H6bfZij7oH2kYm5vaHXd1`, 2026-11-30)
- Row: pending (#2405)
### D6: one platform per program, and tests

Recommendation: a program has exactly one platform, as in Roc; a dependency graph that names two is an
error at the application. Tests of an application run under the test handler set (7.3) with the entry
impl called by a platform-supplied test driver (`@test_support`), so platform authors ship simulated
hosts, for example a fixed-step game clock on `virtual` time.

- Decision: accepted as recommended (Antonio, "Accept all four", message `cmsg_01SJnkFw57Nxa3jfs4D1y1Qn5H6bfZij7oH2kYm5vaHXd1`, 2026-11-30)
- Row: pending (#2405)
## Evidence and risks

- Roc: platforms as the unit of I/O, sandboxing and memory policy; one platform per app; `requires`
  contract; per-request arenas in the nea web server (langref `platforms.md`, FAQ).
- yan already has every building block: handlers as values, attenuation (17.6), capability sets,
  transitive ceilings, unforgeable host handlers and C exports. The RFC names the pattern and checks it.
- Risk: platform fragmentation, which Roc accepts as domain fit. Mitigation: the built-in platforms stay
  the default, and a platform package declares its base, so `yan audit` can always trace an app back to
  host authority.
- Security review: D1 option 2 and D5 add no host constructor; the RFC 0026 reviewer should confirm
  that a platform package cannot hand an application a handler stronger than its own grants (#2406).

## Spec changes

7.3 and 7.4 (platform packages, layering, exposed set), 10 (`@entry` trait), 12.7 (foreign host as
platform), 15 and 14 (surface spelling of the entry trait and `platform = "..."`), 19.2 (application
ceiling from the platform), 18 (`yan audit` layers; test driver), 24 (cases: a game-loop platform, an
app exceeding the exposed set, two platforms in one graph).
