# Invocation scopes as Intersect reactions

This draft studies two requirements for acknowledged invocation. An admitted
call captures a generation before retirement can interleave. A callback owner
retains its effects until the admitted scope has retired.

## Boundaries of existing Intersect

The computations in [InvocationIntersectExamples.v](../theories/Ext/InvocationIntersectExamples.v)
start from Core's actual initial state and use Intersect's existing run function.

- A reaction allocates an inactive child with an empty view. Beginning it
  immediately captures provision 2. The same child captures provision 4 if
  the provider restarts before its first begin.
- An Active parent can still react while its captured dependency is hidden
  by retirement. In the example, the subsequent child begin is refused.
- An actual registry registration and lookup select a no-provision callback
  owner in the dispatcher example. The dispatcher's reaction child holds the
  registry provider. The separate registration owner can undo its registration
  and disappear while the child remains Active.
- When the owner is itself the reaction parent, the undo-stack entry for its
  child blocks undo of earlier effects. Core can still mark the Active child
  disposed through the ordinary child-retirement step. This serves the
  intersection-effect semantics, where ending the parent withdraws the effect.

## Restricted invocation profile

[InvocationIntersect.v](../theories/Ext/InvocationIntersect.v) identifies the
callback owner with the reaction parent. Admission checks that the owner is
Active with its current dependency target, runs the actual reaction and begin as
one step, and restricts the child's captured view to that owner's bindings.

The profile records the resulting owner and scope identifiers. A pending scope
keeps its captured view when a provider closes. The profile stops the parent
from forcing child retirement and stops cleanup of the parent while the recorded
child is present. A Confirm input projects to Core ODispose of a pending
scope. The scope finishes its ordinary Core cleanup, and its removal lifts the
parent's hold. The example checks both the refusal before confirmation and
the continued parent hold between confirmation and removal.

The profile uses Core fiber identifiers and captured provision identifiers.
There is no separate Core episode identifier for an owner without a provision.
The owner cannot finish unloading while an admitted child remains present.
Connecting these holds to asynchronous host completion across repeated loads
will also need an explicit episode identity, as in the asynchronous resource
work.

Each accepted word expands to a run of the existing Intersect machine.
atomic_admission_starts_fresh_child verifies that the admitted state includes
the actual fresh reaction child with a Core Loading snapshot and the declared
owner as parent. invocation_run_effect_exact uses Intersect's existing shadow
semantics under its original service hypotheses. invocation_lifecycle_terminates
uses IntersectLive's bounded and ranked lifecycle termination once external
inputs stop.

## Holds across accepted inputs

[InvocationHolds.v](../theories/Ext/InvocationHolds.v) ties the admission record
and the lifetime guard to the actual Core fiber.

- `recorded_admission_opens_physical_pin` associates the recorded pair with the
  fresh installed child and its captured view at admission.
- `unconfirmed_step_preserves_pin` preserves that child's parent, installed
  status, unset disposal flag, and exact view across accepted inputs other than
  `Confirm` for that child. This includes successful and failing native
  `LStep` operations, admission of other children, and confirmation of other
  children. The step uses Core well-formedness and actual spawn ownership.
- `unconfirmed_prefix_preserves_pin` derives those invariants from a reachable
  Intersect state and the existing bounded-body hypothesis. For every accepted
  finite continuation before confirmation, `unconfirmed_prefix_keeps_exact_provider`
  proves that each captured key still has the same provision identifier and an
  installed provider, using Core's `provider_outlives` theorem.
- `owner_cleanup_requires_physical_absence` checks an accepted ordinary owner
  retirement step against actual fiber absence for every recorded child. The
  check still applies after confirmation while the child is being removed.

These are safety statements about the modeled fibers and provision bindings.

Confirmations are external input in this draft. A stopped host may leave an
invocation pending, so accessibility of lifecycle steps alone gives no drain
progress. The example's lookup explains why general dispatch needs authenticated
ownership beyond the current same-parent profile. Further work must connect
admissions to actual registration selection, connect confirmation to host
settlement, and account for gracefully draining or cooperatively cancelling
already admitted calls. Self-provision authority, asynchronous acquisition,
nested call policy, and a relative progress theorem remain open.
