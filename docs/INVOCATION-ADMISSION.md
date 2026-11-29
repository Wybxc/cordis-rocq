# Invocation admission and drain

[InvocationAdmission.v](../theories/Ext/InvocationAdmission.v) separates
admitting asynchronous work, closing an endpoint to fresh admissions, and
acknowledging that a scope has drained. A snapshot records the owner
generation, a finite view with one provider per service key, extra pins,
and grants. Dispatch supplies the selected snapshot. Admission checks
that every pinned generation is accepting and records the whole snapshot
in one step.

A local subscope inherits the exact snapshot and grants of an existing
scope. It can therefore retain generations that have started closing.
Fresh nested dispatch still checks every pin for acceptance. Local
delegation and nested dispatch both require a running caller whose
ancestors remain live and unrevoked. Cancellation forbids either form of
new work through the cancelled scope or its descendants. Closing and
revocation preserve already held pins.

Acknowledgment requires the body to have ended, every direct child to
have acknowledged, and the host to report that the scope's work and
resources have settled. Each scope keeps its own pins through every
accepted step until its exact acknowledgment. Physical release also
requires a separate generation teardown readiness fact and the absence
of any live holder.

The checked examples exercise admission followed by closure and local
delegation, rejection of a fresh nested dispatch on the closing snapshot,
cancellation inherited by a child, refusal of early acknowledgment,
and release after child-first drain. The model treats dispatch and the
two settlement predicates as host inputs. Reaching a drained endpoint
depends on the host and its outstanding work.

[Intersect.v](../theories/Ext/Intersect.v) expresses the lifetime of an
effect as a fiber with an actual parent and captured provision IDs.
That model protects physical dependencies through the core step function.
Applying its blocking lemmas to an admitted scope would require a
correspondence from that scope and its pins to an installed effect
fiber and its provision view.
