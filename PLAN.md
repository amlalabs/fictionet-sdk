# DNS specification fix plan

Task: close the reported RDATA, pointer provenance, legacy compression and
truncation authority gaps, without reading Rust or changing implementation.

- Merged: RDATA decoding and encoding. Parse the legacy formats named
  by RFC 3597 and the named modern formats; remove speculative opaque name
  scanning; distinguish receiver decompression from sender compression.
- Complete: response truncation. Derive required authority from the selected
  response and connect the protocol obligation to the engine answer plan.
- Rechecked: earlier compression spelling, SRV targets, SIG/RRSIG grouping,
  NXT identity, required-data size witness, referral AA and transport limits.
  Fixed class-sensitive authority and aligned SOA TTL with RFC 2308.
- Complete: protocol and engine lake builds, verification command, kernel
  checks and report. Integration commits are recorded in the external report.

Validation: both touched spec lake builds pass; cargo xtask verify proto-dns
passes. Kernel checked examples preserve the earlier checks and cover legacy
reception, compressed sender rejection, exact RP/RRSIG targets and binary
payload rejection. No Rust files were read or edited.
