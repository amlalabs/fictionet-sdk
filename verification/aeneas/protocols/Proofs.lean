import PrefixInt
import QuicVarint

/-! The theorems about the two integers of the protocols crate.

The prefix integer of HPACK and QPACK, in `PrefixInt`: `read_total`,
`read_split`, `new_flags`, `write_spec`, `wire_read`, `write_then_read`.

The variable-length integer of QUIC, in `QuicVarint`: `read_total`,
`read_split`, `new_spec`, `write_spec`, `wire_read`, `write_then_read`,
`default_start`, `new_shortest`. -/
