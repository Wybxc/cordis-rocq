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

## Admission and settlement

[InvocationIntersect.v](../theories/Ext/InvocationIntersect.v) identifies the
callback owner with the reaction parent. Admission checks that the owner is
Active with its current dependency target, runs the actual reaction and begin
as one step, and restricts the child's captured view to that owner's bindings.
Before publishing the new child, it checks that both the owner and each exact
captured provider are open. The check also rejects a provider that has received
a disposal request and remains visible to native Core until it leaves Active.
An accepted admission records the owner and child fiber identifiers.

An admitted scope can itself act as the owner of another invocation once it is
Active. The inner call captures a subset of the outer scope's physical bindings.
Admission requires the outer scope's committed view to match its current target.
A stale outer scope therefore cannot admit another call. The inner scope also
checks its parent and each endpoint it captures for closure. The computed nested
examples check both a matching capture and refusal after the shared provider
restarts.
The check uses the inner capture, which may omit some of the outer scope's
dependencies. Each accepted child holds its parent until physical removal, so
the holds compose along the same-parent nesting chain.

The invocation profile distinguishes two terminal inputs.

- `Confirm child` reports host completion of the admitted child.
- `Expire child` permits forced retirement when the child, its owner, or one of
  its exact captured providers is disposed or Unloading. This includes the
  child's own failed native body even while both kinds of endpoint are open.
  A provider restart can put it in Unloading while its disposed bit remains
  unset. A pending child with an open lifetime and open endpoints cannot
  expire. The model uses a retirement condition with no clock.

Both inputs project to the same native `Core (ODispose child)` transition.
They record separate outcomes in `confirmed` and `expired`. A second terminal
input for the same child is refused. Disposal begins ordinary Core cleanup.
The owner remains held until the child fiber has physically been removed.

An immediate-revocation scheduler takes `Expire` as soon as it becomes enabled.
This models the immediate revocation policy of EDSL's `seal`. A host that uses
graceful drain waits for `Confirm` and keeps the scope's pins while the work runs.
The safety and recovery results quantify over all accepted label schedules,
which include both policies. Both use ordinary native cleanup after settlement.
A graceful host may signal cooperative cancellation and report `Confirm` once
the work has acknowledged that signal and finished. Deliberately postponing an
enabled expiry can keep an endpoint in retirement until the host confirms.

The profile uses Core fiber identifiers and captured provision identifiers.
An owner without a provision has no separate Core episode identifier. Connecting
the model to host completion across repeated loads still requires authentic
registration selection and activation identity.

## Checked properties

Each accepted word expands to a run of the existing Intersect machine.
`atomic_admission_starts_fresh_child` identifies the actual fresh reaction child
with its loading snapshot and parent. `admit_scope_checks_open_endpoints` records
the open-endpoint check for that same fresh child. `invocation_run_effect_exact`
uses Intersect's shadow semantics under its original service hypotheses.

[InvocationHolds.v](../theories/Ext/InvocationHolds.v) proves physical holds
before settlement and across cleanup.

- `recorded_admission_opens_physical_pin` connects the recorded pair to the
  fresh installed child and its captured view at admission.
- `unsettled_step_preserves_pin` preserves the child's parent, installed
  status, unset disposal flag, and exact view across accepted inputs other
  than that child's confirmation or expiry. This includes successful and
  failing native `LStep` operations and settlement of other children.
- `unsettled_prefix_keeps_exact_provider` preserves the same provision
  identifier and an installed provider for each captured key across such a
  prefix, using Core's `provider_outlives` theorem and the bounded-body
  hypothesis.
- `owner_cleanup_requires_physical_absence` requires the fiber of every
  recorded child to be absent before ordinary cleanup of its owner.

[InvocationOutcomes.v](../theories/Ext/InvocationOutcomes.v) proves that outcomes
are persistent, distinct, and name actual admitted children. Under the same
bounded-body hypothesis, `unloaded_admitted_scope_has_exactly_one_outcome`
shows that an admitted child absent from reachable Core state has exactly one
entry across both outcome ledgers.

[InvocationScheduler.v](../theories/Ext/InvocationScheduler.v) uses the number
of unsettled admissions and IntersectLive's ranked termination theorem.
`lifecycle_and_expiry_terminate` proves that the scheduler formed by native
lifecycle steps and guarded expiry is well-founded under the bounded and
ranked premises. Admission, confirmation, and other external inputs are
outside this scheduler relation.

[InvocationDrain.v](../theories/Ext/InvocationDrain.v) proves
`scheduler_quiet_settled`. Each remaining fiber at a reachable quiet state
satisfies Core's settled condition or is an unlogged admitted scope with an
open lifetime and open captured endpoints. `quiet_has_no_disposed_fiber` and
`quiet_has_no_unloading_fiber` exclude both forms of outstanding native
retirement. `lifecycle_and_expiry_drain` combines these conclusions with
well-foundedness. Every maximal run of the scheduler finishes native
retirement without relying on a host completion message.

A pending child of a closing owner enables expiry. A recorded child can
still block the owner while physically present. The proof follows the ranked
child or dependency chain to the remaining native cleanup. Each child
records at most one terminal outcome. The failed-body example takes
`Expire`, `LUnloaded`, and `LRemove` while the owner remains open and the
confirmation ledger remains empty.

## Host boundary

The physical guarantees describe Core fibers and their provision bindings.
Confirm is an external report. Expire records a modeled disposal request. An
already-started native Loading iteration may still step before diversion and
undo. A host implementing forced retirement needs to enforce revocation or
fence further access before freeing its resources. A host that cannot enforce
that boundary needs graceful draining. The model specifies neither host
completion nor interruption of arbitrary running business code.

The examples use actual native transitions to exercise both settlement causes,
including admission refusal on a disposed but still visible provider and
continued owner holds until physical removal. General dispatch requires
authenticated selection of the registration owner, which the current
same-parent profile leaves open. Self-provision authority, asynchronous
resource acquisition, and nesting across a different callback owner remain
separate extensions.
