# Asynchronous resource reservation and cleanup

[ResourceLedger.v](../theories/Ext/ResourceLedger.v) models the part of a
managed lifetime between issuing a resource request and recording its
cleanup outcome. A reservation allocates the next ordinal and records its
subject before the acquisition can report success or refusal. A seal
prevents new reservations and keeps earlier ordinals available for late
results.

A successful acquisition creates an obligation at its original ordinal. A
release must claim that obligation before reporting `Released` or `Leaked`.
A seal and terminal status for every ticket are the conditions for a
drained ledger. Acquisition refusal is terminal. A pending acquisition,
owned resource, or pending release prevents drain.

The executable checker and the transition relation agree on steps and
traces (`next_spec`, `run_spec`). Every transition preserves the subject of
an existing ordinal. A completed trace from an owned ticket contains one
release claim, and a completed trace after a late acquisition contains
exactly one release outcome of that ordinal
(`drained_owned_ticket_has_one_claim`,
`late_acquired_ticket_drains_with_exactly_one_outcome`). The executable
examples cover a late leak receipt, refusal to drain a pending ticket,
refusal to reserve after sealing, and refusal to record an unclaimed
release.

The enclosing lifecycle checks authority, chooses cleanup order, and
combines ledger drain with its own hold checks. The exact-outcome theorems
apply to traces that reach a drained endpoint. Progress to that endpoint
depends on the host reporting acquisition and release outcomes.
[Intersect.v](../theories/Ext/Intersect.v) gives ordering for live
effect fibers and their dependencies. [Resource.v](../errors/theories/Resource.v)
records release or leakage when a resource operation already installed in
the managed store is undone. Relating a ledger outcome to that model
requires identifying the exact core operation token.

## Native acquisition and undo boundary

[AsyncResourceBoundary.v](../errors/theories/AsyncResourceBoundary.v) uses
the prepare/commit interpretation of [Async.v](../errors/theories/Async.v).
An external answer selects the actual input of a Core operation. A refused
preparation becomes a program failure and creates no acquired-operation
entry.

For a disposed requester that is still Loading, the proof follows the
original Core rules. The declared dependency, captured PID and actual
binding identify the service state. A successful `IsAcq` operation takes
the current Core token, enters `oplog` and pushes the actual inverse as a
`UOp` on that fiber's stack. The stale request cannot finish publication.
Its following `LDivert` keeps the stack, and `Resource.popped` finds that
exact token. If the native undo is enabled, the same managed successor
underlies both the release and leak outcomes.

The examples run the original `Resource.rrun_labels` on a table produced
by `Async.prog'`. They check a successful late landing, the two physical
release outcomes, a refused preparation, two installed acquisitions on
separate episodes of one fiber, and complete retirement. If diversion
occurs before the result, `LStep` cannot commit it. A restart followed by
a new begin can reproduce the same fiber, program, dependency view and
allocator value when no operation committed in between. A host completion
therefore needs a reservation identity that survives sealing and
distinguishes those episodes.

An integration must link a pending ticket to the actual loading episode
before dispatch. It must either defer diversion for a particular in-flight
iteration or record a post-diversion success as a separate physical
compensation obligation. The present boundary lemmas use native
`Resource` accounting for the first case. The ledger models the second
case independently. Linking those cases with a single reservation and
proving joint recovery and progress remain open. The external release
outcome remains a host observation.

## Exact outcomes for journaled acquisitions

[ResourceExactness.v](../errors/theories/ResourceExactness.v) strengthens
`Resource.all_unloaded` for accepted native resource executions. Under
the premises of the Core relational state invariant, each journaled
`IsAcq` token occurs exactly once in the concatenation of `released`
and `leaked` when no fiber is installed. The invariant also states
that recorded tokens still identify acquisition operations in the
journal and do not occur in a live undo item. The proof uses the actual
pop transition and shows that later transitions cannot reintroduce old
live undo tokens. The premises are bounded bodies, total provisioning,
well-behaved operations, uniform inverses and the existing contextual
inverse compatibility of `StateInv.sinv_step`. The result covers tokens
committed to the Core journal. Physical successes outside that journal
still require the separate compensation obligation described above.
