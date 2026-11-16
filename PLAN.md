# DNS specification fix plan

Task: close the reported RDATA, pointer provenance, legacy compression and
truncation authority gaps, without reading Rust or changing implementation.

- Complete, ready to merge: RDATA decoding and encoding. Parse the legacy formats named
  by RFC 3597 and the named modern formats; remove speculative opaque name
  scanning; distinguish receiver decompression from sender compression.
- Next: response truncation. Derive required authority from the selected
  response and connect the protocol obligation to the engine answer plan.
- Pending: recheck touched earlier corrections against the RFCs, build each
  touched spec package, record results and merge each completed unit.

Validation: both touched spec lake builds pass; cargo xtask verify proto-dns
passes. Kernel checked examples preserve the earlier checks and cover legacy
reception, compressed sender rejection, exact RP/RRSIG targets and binary
payload rejection. No Rust files were read or edited.
