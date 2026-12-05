import FictionetEngineDns
import DnsEngine.Effect.Names.NameValid
import DnsEngine.Effect.Names.NameBytes

/-! # `names::Name::ROOT`, the one place proofs read it

`Name::ROOT` is the root name: one octet, the zero length octet that ends a
name (RFC 1035 3.1), in an array of zeros. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Names

theorem name_root_len : names.Name.ROOT.len = 1#u8 := by
  unfold names.Name.ROOT; rfl

theorem name_root_wire : names.Name.ROOT.wire = Array.repeat 255#usize 0#u8 := by
  unfold names.Name.ROOT; rfl

theorem name_root_wire_val : names.Name.ROOT.wire.val = List.replicate 255 0#u8 := by
  rw [name_root_wire, Array.repeat_val]; rfl

/-- The root name's octets: the one zero octet. -/
theorem nameBytes_root : (nameBytes names.Name.ROOT).val = [0#u8] := by
  rw [nameBytes_val, name_root_wire_val, name_root_len]; rfl

theorem nameValid_root : nameValid names.Name.ROOT = true := by
  unfold nameValid
  rw [name_root_wire_val, name_root_len]
  rw [show (List.replicate 255 0#u8).take (1#u8).val = [0#u8] from rfl, nameLabelsValid_cons]
  rfl

end DnsEffect.Names
