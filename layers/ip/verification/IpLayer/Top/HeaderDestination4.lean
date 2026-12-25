import IpLayer.Effect.Host.HeaderFor

/-! # IP sends nothing to 0.0.0.0 -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

/-- The IPv4 destination of a packet that IP has a header for is not 0.0.0.0. -/
theorem header_for_destination4 {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {request : fictionet_interface_datagrams.IpSend U32 Unit}
    {head : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)} {to_ : Std.Array U8 4#usize}
    (ready : Host.header_for mem host request = ok (.Now head)) (ipv4 : request.destination = .V4 to_) :
    (core.num.U32.from_be_bytes to_).val ≠ 0 := by
  have top {d : Std.Array U8 4#usize} {first : U32} (is : request.destination = .V4 d)
      (read : core.num.U32.from_be_bytes d >>> 24#i32 = ok first) (some_ : first ≠ 0#u32) :
      (core.num.U32.from_be_bytes to_).val ≠ 0 := by
    cases ipv4.symm.trans is
    obtain ⟨_, run, value⟩ := Library.ok_of_spec (show core.num.U32.from_be_bytes to_ >>> 24#i32 ⦃ r =>
      r.val = (core.num.U32.from_be_bytes to_).val / 2 ^ 24 ⦄ by step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
    cases Library.ok_inj (run.symm.trans read)
    exact fun zero => some_ (UScalar.eq_of_val_eq (by rw [value, zero]; rfl))
  cases (IpEffect.header_for_effect mem _ _ _).mp ready with
  | unspecified is _ _ _ _ _ route | held is _ _ _ _ _ route =>
    cases route with
    | routed read some_ => exact top is read some_
  | anyIp is _ _ _ _ _ _ header =>
    cases (IpEffect.header_any_ip4_effect mem _ _ _ _ _).mp header with
    | routed read some_ => exact top is read some_
  | v6 wrong | v6Refused wrong => cases ipv4.symm.trans wrong

#print axioms header_for_destination4

end IpLayerTop
