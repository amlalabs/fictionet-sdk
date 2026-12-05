module

public import HpackProofs.Effect.EncodeBlock

@[expose] public section

set_option autoImplicit false

/-! # The field block encoder

Re-exports `HpackProofs.Effect.EncodeBlock` (including `encode_spec`,
`push_field_spec`, `fieldOctets`, `sizeOctets`, and `afterBlock`). -/
