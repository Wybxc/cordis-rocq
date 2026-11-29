# Asynchronous resource acquisition and cleanup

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

A post-diversion compensation rule must link each pending request to its
original loading episode before dispatch. It must distinguish physical
successes that entered the Core journal from successes that need a
separate compensation obligation. This draft proves the native
`Resource` accounting for acquisitions that committed. The post-diversion
reservation, its compensation rule, and joint recovery and progress remain
open. The physical release outcome remains a host observation.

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
