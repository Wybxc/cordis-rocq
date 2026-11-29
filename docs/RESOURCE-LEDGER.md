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
