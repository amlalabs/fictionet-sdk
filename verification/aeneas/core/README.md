Full core extraction is blocked by the retained entropy implementation.

With the spike's Charon executable and the aeneas preset, extracting the
actual core crate reports unsupported generic associated types in
hybrid-array's ArraySize trait, reached through Sha256 in Stream::child.
Charon exits successfully with ten warnings.

The spike's Aeneas executable exits with status two. It rejects the mixed
mutually recursive declarations hybrid_array::Array, ArraySize and
AssocArraySize. No Lean translation is produced, and no opaque replacement
or additional axiom has been introduced.

The Lake target names the expected translation, FictionetCore. Its source
is absent because translation failed. A successful Lake build and proofs
of the complete crate remain unfinished.

The public machine traits and Either have been rewritten. The former
composition tests were deleted before that rewrite; their replacement
world properties and the rate limiter port remain unfinished because work
stopped at the extraction blocker.
