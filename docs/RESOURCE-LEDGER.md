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

## Reservations and post-diversion compensation

[AsyncResourceReservation.v](../errors/theories/AsyncResourceReservation.v)
reserves a fresh ordinal against an actual Loading `IsAcq` operation,
its requester, and its captured provider PID. The same requester cannot
have two pending reservations. Pending reservations fence the raw `LStep`
for that requester. Across accepted interleavings, a retained pending
ordinal preserves the exact component, parent, Loading continuation, undo
stack, and capture. `ODispose` leaves that iteration eligible to land when
the native operation still matches. Successful `LDivert` and `ORestart`
close the pending ordinal even when the same fiber and view recur later.

A matching live success takes the native `LStep` and records the exact
journal token and `UOp`. A live refusal abandons its iteration through an
accepted native restart or diversion and leaves the journal and release
logs unchanged. A success reported against a detached ordinal creates a
compensation obligation. It has one claim and one final release or leak
receipt. The compensation steps leave the entire native `Resource` state
unchanged. An accepted trace projects to the original `Resource` trace.

The checked examples run the native diversion and restart rules. They
cover live completion after disposal but before diversion, compensation
after actual diversion, and a replacement Loading iteration with the same
fiber, capture, and native allocation clock. The replacement receives a
different reservation ordinal. An accepted suffix cannot record a second
outcome for a compensated ordinal.

The host supplies the acquisition and release outcomes. The model uses
an already prepared `POp` and the existing `Async` elaboration boundary.
Host code must associate its physical acquisition with the issued
ordinal and provide the matching release or leak report. Joint progress
for a host that stops reporting outcomes remains outside this result.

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
use the separate compensation obligation described above.
