import FictionetProtoIp.Groups.ip_PutIpv4_Insts_Fictionet_codecEmitEmit_emit
import CodecMeaning.Emit

/-! # What `PutIpv4` emits -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip

set_option autoImplicit false

namespace Ipv4PutEmit

/-- A header that nothing is written of yet goes whole to the front of a buffer that holds it. -/
theorem emit_spec {put : ip.PutIpv4} {out : Slice U8} (start : put.at.val = 0) (short : put.length.val ≤ 60)
    (fits : put.length.val ≤ out.val.length) :
    ip.PutIpv4.Insts.Fictionet_codecEmitEmit.emit put out ⦃ r =>
      r.2.2.val = put.bytes.val.take put.length.val ++ out.val.drop put.length.val ⦄ := by
  have bytes : put.bytes.val.length = 60 := by simp
  have left : core.num.Usize.saturating_sub put.length put.at = put.length :=
    UScalar.eq_of_val_eq (by rw [CodecInputProofs.usize_sat_sub_val, start]; omega)
  have count : core.cmp.impls.OrdUsize.min put.length (Slice.len out) = put.length :=
    UScalar.eq_of_val_eq (by simp; omega)
  have stop : core.num.Usize.saturating_add put.at put.length = put.length :=
    UScalar.eq_of_val_eq (by have := Library.usize_sat_add_val put.at put.length; scalar_tac)
  have at_ : put.at ≤ put.length ∧ put.length.val ≤ (Array.to_slice put.bytes).length := by
    simp [Array.to_slice]; scalar_tac
  have fits' : put.length.val ≤ out.length := fits
  simp only [ip.PutIpv4.Insts.Fictionet_codecEmitEmit.emit, lift, bind_ok, left, count, stop, core.slice.Slice.get,
    core.slice.Slice.get_mut, core.slice.index.SliceIndexRangeUsizeSlice.get,
    core.slice.index.SliceIndexRangeToUsizeSlice.get_mut, at_, fits', and_self, ↓reduceIte,
    core.slice.Slice.copy_from_slice, uncurry_apply_pair]
  rw [ite_eq_left (UScalar.eq_of_val_eq (by simp [List.slice, Array.to_slice, start]; omega))]
  simp only [bind_ok, WP.spec_ok]
  simp [List.setSlice!, List.slice, Array.to_slice, start, bytes, short, fits]

end Ipv4PutEmit
