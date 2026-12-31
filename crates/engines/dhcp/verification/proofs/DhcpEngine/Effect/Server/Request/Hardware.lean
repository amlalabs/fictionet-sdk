import FictionetEngineDhcp.Groups.server_Hardware_EMPTY
import DhcpEngine.Lemmas.Server.Lib
import DhcpEngine.Effect.Client.Base
import FictionetEngineDhcp.Groups.server_request_Request_hardware

/-! # `request::Request::hardware`, the one place proofs read it

`Request.hardware r`: returns `hardwareOf r`, a `server.Hardware` whose `htype`
is `r.header.htype`, whose `length` is `min r.header.hlen 16`, and whose first
`length` octets come from `r.chaddr` with the remaining octets zeroed.

Form: straight-line (one outcome). `hardware_eq` is the only proof that unfolds
`server.request.Request.hardware`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerReq

/-- The capped hardware address length (`min r.header.hlen 16`). -/
def hardwareLen (r : server.request.Request) : Usize :=
  let hlen : Usize := UScalar.cast .Usize r.header.hlen
  if hlen > 16#usize then 16#usize else hlen

theorem hardwareLen_le (r : server.request.Request) : (hardwareLen r).val ≤ 16 := by
  unfold hardwareLen
  dsimp only
  split
  · decide
  · rename_i h
    have : ¬ 16 < (UScalar.cast .Usize r.header.hlen).val := fun h' => h
        ((UScalar.lt_equiv _ _).2 h')
    omega

/-- Pure model of `request::Request::hardware`. -/
def hardwareOf (r : server.request.Request) : server.Hardware :=
  let n := (hardwareLen r).val
  { htype := r.header.htype
    length := UScalar.cast .U8 (hardwareLen r)
    octets := Array.make 16#usize (r.chaddr.val.take n ++ List.replicate (16 - n) 0#u8) (by
      have hlen := hardwareLen_le r
      have hch := r.chaddr.property
      simp [List.length_append, List.length_take, List.length_replicate, hch]
      omega) }

theorem hardwareOf_length_le (r : server.request.Request) : (hardwareOf r).length.val ≤ 16 := by
  unfold hardwareOf
  dsimp only
  rw [UScalar.cast_val_eq]
  have hlen := hardwareLen_le r
  rw [Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)]
  exact hlen

/-- The effect lemma of `request::Request::hardware`. -/
theorem hardware_eq (r : server.request.Request) :
    server.request.Request.hardware r = ok (hardwareOf r) := by
  unfold server.request.Request.hardware
  set hlen : Usize := UScalar.cast .Usize r.header.hlen
  have hlen16 : (hardwareLen r).val ≤ 16 := hardwareLen_le r
  have hstep_if : (if hlen > 16#usize then ok 16#usize else ok hlen) = ok (hardwareLen r) := by
    unfold hardwareLen; dsimp only; split <;> rfl
  rw [show lift (UScalar.cast .Usize r.header.hlen) = ok hlen from rfl, bind_ok,
    hstep_if, bind_ok,
    show lift (UScalar.cast .U8 (hardwareLen r)) = ok (UScalar.cast .U8 (hardwareLen r)) from rfl,
    bind_ok]
  obtain ⟨⟨s, back⟩, hs, hval, hslen, hback⟩ := ok_of_spec
    (Array.index_mut_SliceIndexRangeToUsizeSlice server.Hardware.EMPTY.octets
      { «end» := hardwareLen r }
      (by exact (UScalar.le_equiv _ _).2 (by simp; exact hlen16)))
  rw [bind_pair _ _ _ _ hs]
  rw [Array.index_SliceIndexRangeToUsizeSlice]
  have hch_len : r.chaddr.to_slice.val.length = 16 := by simp [Array.to_slice]
  obtain ⟨s1, hs1, hs1val, -⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := hardwareLen r }
      r.chaddr.to_slice (by simp only [Slice.length, hch_len]; exact hlen16))
  rw [hs1, bind_ok]
  have hcopy_len : s.val.length = s1.val.length := by
    simp only [Slice.length] at hslen
    rw [hslen, hs1val]
    simp [List.slice, Array.to_slice, hlen16]
  have hcopy : core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1 = ok s1 :=
    DhcpEncode.copy_from_slice_ok s s1 hcopy_len
  rw [hcopy, bind_ok]
  unfold hardwareOf
  dsimp only
  have hoct : back s1 = Array.make 16#usize
      (r.chaddr.val.take (hardwareLen r).val ++ List.replicate (16 - (hardwareLen r).val) 0#u8) (by
        have hlen := hardwareLen_le r
        have hch := r.chaddr.property
        simp [List.length_append, List.length_take, List.length_replicate, hch]
        omega) := by
    apply (Array.eq_iff _ _).2
    have hb := hback s1
    have hemp : server.Hardware.EMPTY.octets.val = List.replicate 16 0#u8 := by
      unfold server.Hardware.EMPTY
      simp [Array.repeat]
    have hs1v : s1.val = r.chaddr.val.take (hardwareLen r).val := by
      rw [hs1val]
      simp [List.slice, Array.to_slice]
    have hlen_s1 : (r.chaddr.val.take (hardwareLen r).val).length = (hardwareLen r).val := by
      have h16 : (16#usize).val = 16 := rfl
      rw [List.length_take, r.chaddr.property, h16]
      omega
    rw [hb, hemp, hs1v, List.setSlice!]
    simp only [List.take_zero, List.nil_append, List.length_replicate, Nat.sub_zero, Nat.zero_add,
      hlen_s1, Nat.min_eq_left hlen16, List.take_take, Nat.min_self, List.drop_replicate]
    simp
  rw [hoct]

end DhcpServerReq
