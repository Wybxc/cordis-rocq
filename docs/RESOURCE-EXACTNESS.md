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
live undo tokens. The endpoint theorem uses the existing premises of
`StateInv.sinv_step`: bounded bodies, total provisioning, well-behaved
operations, uniform inverses, and contextual inverse compatibility.

The result covers acquisitions committed to the Core journal. The host
supplies the release or leak outcome. A physical acquisition that never
committed after a loading episode was diverted requires a separate
compensation obligation.
