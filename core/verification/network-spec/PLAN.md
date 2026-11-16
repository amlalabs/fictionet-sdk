# Network specification plan

One unit: the complete network transition contract and containment obligations.

- Written: ports, deterministic link conditions, immutable prefix routing and gateways.
- Written: byte projection, packet acceptance, delivery, holding, drops and accounting.
- Written and built: positive and negative examples, including early delivery, wrong-port delivery and repeated delivery rejection.
- Review corrections built: byte-container coverage and timer wakeups for finite holds.
- Complete: public state and output projections preserve actual bytes, routes, held rows and counters; matching model histories carry proof-only acceptance metadata.
- Complete: two consecutive reviews of the final interface and behavior have no unresolved specification issue; the last source edit builds with axiom audits.
- Delivery: merge current main, rebuild and fast-forward main as one specification unit. The external network report records the resulting commit and build measurements.

No specification units remain. All fields of `RequiredRefinement` are targets for the later implementation proof, including exact counter representation without silent overflow. No field has been discharged over a translation in this specification-only unit.

This package specifies behavior only. Translation and implementation refinement proofs belong to the later network implementation work.
