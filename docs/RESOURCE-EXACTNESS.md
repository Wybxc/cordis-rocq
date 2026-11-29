# Exact outcomes for journaled acquisitions

[ResourceExactness.v](../errors/theories/ResourceExactness.v) strengthens
`Resource.all_unloaded` for accepted native `Resource` executions. When no
fiber is installed, each `IsAcq` token in the Core journal occurs exactly
once across the concatenated `released` and `leaked` logs. The invariant
also ensures that each recorded token identifies an acquisition in the
journal and no longer occurs in a live undo item.

The proof follows the native pop transition.
[CoreLiveTokenFrame.v](../errors/theories/CoreLiveTokenFrame.v) shows that
later Core steps preserve old journal entries and cannot reintroduce old
live undo tokens. Its `step_sorted_stacks` tracks the decreasing operation
tokens in each undo stack. Core provenance (`Prov`) provides token freshness
and distinctness across fibers. Together these facts ensure that a popped
token disappears from the live stacks. The endpoint `all_unloaded_exact`
has the same premises as `Resource.all_unloaded` and applies to arbitrary
service algebras.

The result covers acquisitions committed to the Core journal. The host
supplies the release or leak outcome. A physical acquisition that never
committed after a loading episode was diverted requires a separate
compensation obligation.
