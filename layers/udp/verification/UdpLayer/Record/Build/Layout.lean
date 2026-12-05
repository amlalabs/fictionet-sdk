import FictionetLayerUdp.Groups.memory_Layout

/-! # The builder of `fictionet_layer_udp.memory.Layout`

The one place proofs and checks build a `Layout` from nothing
(the fields that matter as arguments, the rest defaulted), so a field the Rust
code adds changes this builder, not every proof. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpBuild

/-- An arena layout: rows, entries and payload octets per queue, and the totals. -/
@[simp] abbrev layout
    (rows : Usize)
    (entries : Usize)
    (payload_bytes : Usize)
    (entries_total : Usize)
    (payload_total : Usize) :
    memory.Layout :=
  { rows := rows,
    entries := entries,
    payload_bytes := payload_bytes,
    entries_total := entries_total,
    payload_total := payload_total }

end UdpBuild
