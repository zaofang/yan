# 0227: An actor's state and its replies are Send

- Status: accepted (2026-12-26, under standing acceptance #2437); issue #4373, decision #DECISION
- Research: no study (no Claude Doc). The evidence is the runtime and spec facts below, at the
  #4371 fix `56d5ccc6`, and the three languages cited under the decisions.
- Rows: R1552 (D1), R1553 (D2), with their conformance cases in the same PR (case with row,
  #1025).

## Summary

6.4 says "channel and actor message payloads MUST be Send" and R1040 checks each argument of a
handler call, but nothing covers the state an actor is spawned or started with, or the value a
handler returns to its caller. So `actor.spawn(C(rs=[r.share()]))` keeps one share of an `Rc` in
the spawner and moves another into the actor, a state holding a closure that captures an `Rc` is
accepted, and a handler may return a share of an `Rc` its state keeps. This RFC makes the state
(D1) and the reply (D2) payloads, checked by the one computation R1040 already uses.

## Evidence

- **Where a handler runs.** 9.1 runs "a handler ... as its actor's task" (R398), and the bound
  `sched` may be `seeded` (baton-passing OS threads), `pool` (OS threads) or a `std.evented`
  handler (carriers); 9.6 says actors "run on the bound `sched`". The elaborator already refuses a
  `@thread_affine` capability in a handler because "a message crosses to the actor's task"
  (`crates/yan-elab/src/lower/actor.rs:40`, RFC 0135 D4), and R415 moves a running actor "with its
  state and queue" to another image.
- **What the runtime does today.** Both executors run every task on one thread: the native actor
  table is thread-local (`crates/yan-rt/src/actor.rs:342`) and its closures run on the calling
  task (`actor.rs:1-5`), under the cooperative scheduler (`crates/yan-rt/src/sched.rs:1-5`); the
  interpreter runs "channels and local actors on one thread" (`crates/yan-interp/src/sync.rs:2`).
  The state is the spawner's value moved in (`sync.rs:390`, `actor.rs:493`); a start runs in the
  starter's task (`crates/yan-interp/src/supervise.rs:272`) and a restart in the task whose call
  crashed the actor (`supervise.rs:213`), and each state is then handed to the actor. Nothing
  keeps the spawner from holding a share of an `Rc` the state holds, and 6.4's "an `Rc` never
  leaves its task" is what lets `Rc` counts be plain. Single-threaded execution is an
  implementation fact, not the model.
- **Today.** Accepted at `56d5ccc6`, in Yan Agent and Yan: a spawn of a state holding an `Rc`,
  of a state holding a closure that captures one, a `ChildSpec` whose argument or start result
  holds one, and a handler returning a list of `Rc`s from its state.
- **Rust.** `tokio::spawn` requires `F: Future + Send + 'static` and `F::Output: Send + 'static`:
  "the spawned task may execute on the current thread, or it may be sent to a different thread"
  (docs.rs, tokio 1.52 `task::spawn`). actix's `Addr::send`, `do_send` and `recipient` require
  `M: Message + Send` and `M::Result: Send` (docs.rs, actix 0.13 `Addr`): the reply is bounded
  like the message.
- **Pony.** Only `iso`, `val` and `tag` may be sent to another actor; "`trn`, `ref`, `box`"
  cannot (tutorial, Passing and Sharing). A reference is sendable when it "can be safely sent as an
  argument to an asynchronous method call to another actor" (Clebsch, Drossopoulou, Blessing and
  McNeil, "Deny Capabilities for Safe, Fast Actors", AGERE 2015). Behaviours "always return
  `None`" (tutorial, Actors), so a result comes back only as another message, with sendable
  arguments.
- **Erlang.** "All data in messages sent between Erlang processes is copied", and sharing is lost
  "when a term is passed as the initial process arguments in the `spawn` call" (Efficiency Guide,
  Processes): spawn arguments and replies cross by copy, so no process shares a mutable cell.

## Decisions

### D1: an actor's state is Send

The state `actor.spawn` moves in, and for `actor.start` and `cluster.spawn` the `ChildSpec`'s
arguments and the state its start returns at each start and restart, MUST be Send (E415). The
check is R1040's by type, with a generic state decided where it is instantiated, and the closure
check of R1292 and R1550 for a closure the state holds or the start closure captures.

Options weighed:

- (A) The state and the start's arguments are payloads. One rule with the message arguments, and
  what the handler model already says: the handler runs as the actor's task. Chosen.
- (B) A state never leaves the task that spawned it. Contradicts 9.1's scheduling of handlers as
  their own tasks, the `seeded`, `pool` and evented handlers, R415's moves and RFC 0135 D4, and
  would pin every actor to its spawner's thread. Rejected.
- (C) Check only the start's arguments, as Pony checks constructor arguments and lets the
  actor's own fields be anything. In Yan a start runs outside the actor (in the starter's task,
  and a restart in the crashing caller's), and a spawn's state is built by the spawner, so the
  state itself crosses. Rejected.

- Decision: accepted under standing acceptance (#2437), 2026-12-26, decision issue #DECISION
- Row: R1552

### D2: a handler call's reply is a payload

A handler call's reply, the handler's result and its failure, moves from the actor's task back to
the caller's and MUST be Send (E415), by type at the call, decided where a generic handler is
instantiated.

Options weighed:

- (A) The reply is a payload. Matches tokio's `Output: Send`, actix's `M::Result: Send`, Erlang's
  copied reply and Pony's reply-as-message, and closes the hole D1 leaves: a handler returning a
  share of an `Rc` its state keeps. Chosen.
- (B) The reply is not a payload. Leaves that share live in two tasks. Rejected.

One-way sends (R813) have a unit result and an empty failure, so D2 adds nothing to them. A reply
through `Remote` is still Wire (R408), which is stronger.

- Decision: accepted under standing acceptance (#2437), 2026-12-26, decision issue #DECISION
- Row: R1553

## Spec changes

- 6.4, after "Channel and actor message payloads MUST be Send (E415)": D1 and D2.
- 9.6, the first actors bullet: a handler runs as its actor's task, so state, arguments and reply
  are Send.
- 17.3, the `std.actor` row: `spawn` moves in a Send state.
