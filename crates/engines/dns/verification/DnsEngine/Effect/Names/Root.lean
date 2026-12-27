import FictionetEngineDns

/-! # `names::Name::ROOT`, the one place proofs read it

`Name::ROOT` is the root name: one octet, the zero length octet that ends a
name (RFC 1035 3.1), in an array of zeros. `name_root_len` and
`name_root_wire` state it; they are the only proofs that unfold it. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Names

theorem name_root_len : names.Name.ROOT.len = 1#u8 := by
  unfold names.Name.ROOT; rfl

theorem name_root_wire : names.Name.ROOT.wire = Array.repeat 255#usize 0#u8 := by
  unfold names.Name.ROOT; rfl

theorem name_root_wire_val : names.Name.ROOT.wire.val = List.replicate 255 0#u8 := by
  rw [name_root_wire, Array.repeat_val]; rfl

end DnsEffect.Names
