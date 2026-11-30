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
its requester, and its resolved provider PID. Reservation and landing use
Core's binding resolver. A declared dependency uses the captured view.
An operation on the requester's own provision can use its staged binding.

Every successful tagged Core operation is reached through a named
`LiveCommit`. Pending reservations also fence the raw `LStep` for their
requester, and each requester has at most one pending reservation.
The remaining native paths still include resolution errors, ordinary
operations, diversion, and cleanup. Across accepted interleavings, a
retained pending ordinal preserves the exact component, parent, Loading
continuation, undo stack, and capture. `ODispose` leaves that iteration
eligible to land when the operation still matches. Accepted `LDivert` and
`ORestart` detach the old ordinal even when the same fiber and view recur.

A matching live success takes the native `LStep` and records the exact
journal token and `UOp`. A matching live refusal takes the failing
operation's native `LStep` and enters the Core `EOp` failure path with
the existing inverse stack. The journal and release logs are unchanged.
This transition models a prepared operation whose service transition
returns failure. A refusal during external preparation uses the separate
`Async` elaboration to `PFail`.

A success reported against a detached ordinal creates a compensation
obligation. It has one claim and one final release or leak receipt.
The compensation steps preserve the entire native `Resource` state.
An accepted trace projects to the original `Resource` trace.

The checked examples run the native diversion and restart rules. They
cover a reservation on a self-provided binding, a current refusal recorded
as `EOp`, live completion between disposal and diversion, compensation
after diversion, and a replacement Loading iteration with the same
fiber, capture, and native allocation clock. The replacement receives a
different reservation ordinal. An accepted suffix cannot record a second
outcome for a compensated ordinal.

The host supplies the acquisition and release outcomes. The model uses
an already prepared `POp` and the existing `Async` elaboration boundary.
Host code must associate its physical acquisition with the issued
ordinal and provide the matching release or leak report. In particular,
completing detached physical compensation still depends on the host.

## Lifecycle progress while the host is silent

The autonomous scheduler takes ordinary Core lifecycle steps, records either
native undo outcome, and reserves eligible new acquisitions. Completion,
compensation, and administrative changes remain external inputs. A Reserve
step preserves the native state and consumes exactly one eligible actor at
that state. Native steps and this reservation count give a well-founded
scheduler under the Core body-bound and rank premises.
[Autonomous termination](../errors/theories/AsyncResourceTermination.v)

At a reachable quiet state under the Core rank condition, each fiber is
Core-settled or Loading with its current target and an actual pending
reservation. A pending actor whose view has become stale can still divert.
In particular, a provider undergoing native retirement can proceed without
a host completion report from a stale dependent.
[Quiet-state characterization](../errors/theories/AsyncResourceProgress.v)

## Exact outcomes for journaled acquisitions

`all_unloaded_exact` in [ResourceExactness.v](../errors/theories/ResourceExactness.v)
proves that accepted native `Resource` executions ending with no installed
fibers record exactly one outcome for every journaled `IsAcq` token.
Its endpoint has the same premises as `Resource.all_unloaded`. The
compensation results above cover successful acquisitions whose reservation
detached before any native journal entry.

## One outcome per successful reservation

[ResourceReservationOutcome.v](../errors/theories/ResourceReservationOutcome.v)
uses the accepted acquisition history to count each late success and
compensation receipt for its reservation slot. A live success assigns its
slot a unique tagged native journal token, and every tagged native journal
token belongs to exactly one committed slot. A detached success uses
only its compensation receipts.

After all native fibers uninstall, a successful reservation has exactly one
release or leak across the native outcome log and the compensation receipts,
or has zero outcomes with compensation still owed or in progress. `Owed`
and `Releasing` are outstanding host obligations. The host must finish the
physical compensation and report a release or a leak. Native scheduler
progress alone does not provide that result. This accounting theorem
uses the native counting theorem merged in [#11](https://github.com/alpha-beta-eta/cordis-rocq/pull/11).
A computed example reaches an empty native fiber table with a native leak
and a detached release. It also checks the preceding state while the same
detached compensation is still in progress.

`autonomous_retirement_accounts_for_reservations` connects the lifecycle
and accounting results. Under the body bound and rank premises, the
autonomous scheduler terminates from the reachable prefix. At any reachable
autonomous-quiet endpoint where retirement was requested for every still
installed fiber, no native fiber remains installed. The combined outcome
theorem then applies to the full history, including any compensation still
owed. Quiet states can also contain fibers whose retirement was never
requested.
