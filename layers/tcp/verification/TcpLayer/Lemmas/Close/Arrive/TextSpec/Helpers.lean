import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Totals
import TcpLayer.Lemmas.Data.Ring.RingReadAtSpec
import TcpLayer.Effect.Ring.Wrap

/-! # TcpLayerTopCloseArriveTextSpec: machine-integer, slice and ring wrap and extend helpers -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveSyncSpec TcpLayerTopCloseArriveAckSpec
open TcpLayerTopCloseArriveUnaSpec
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveTextSpec

section Helpers

theorem u64_max_eq : UScalar.max UScalarTy.U64 = 2 ^ 64 - 1 := by
  rw [UScalar.max_def]; simp [UScalarTy.numBits]

theorem usize_max_ge_slice_len {α : Type} (s : Slice α) :
    s.length ≤ UScalar.max UScalarTy.Usize := by
  have hb := s.len.hBounds
  rw [UScalar.max_def]
  simp only [Slice.len_val, Slice.length] at hb ⊢
  omega

private theorem usize_le_u64 (x : Usize) : x.val < 2 ^ 64 := by
  have hb := x.hBounds
  have hs : 2 ^ UScalarTy.Usize.numBits ≤ 2 ^ 64 := by
    rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
  omega

theorem cast_u64_usize (x : Usize) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]; simp only [UScalarTy.numBits]
  exact Nat.mod_eq_of_lt (usize_le_u64 x)

theorem slice_len_lt_usize_bits {α : Type} (s : Slice α) :
    s.length < 2 ^ UScalarTy.Usize.numBits := by
  have := s.len.hBounds
  simpa [Slice.len_val] using this

theorem add_ok {ty : UScalarTy} (x y : UScalar ty) (h : x.val + y.val ≤ UScalar.max ty) :
    ∃ z : UScalar ty, x + y = ok z ∧ z.val = x.val + y.val :=
  ok_of_spec (UScalar.add_spec (x := x) (y := y) h)

theorem sub_ok {ty : UScalarTy} (x y : UScalar ty) (h : y.val ≤ x.val) :
    ∃ z : UScalar ty, x - y = ok z ∧ z.val = x.val - y.val := by
  obtain ⟨z, hz, hzv, _⟩ := ok_of_spec (UScalar.sub_spec (x := x) (y := y) h)
  exact ⟨z, hz, hzv⟩

theorem one_usize_val : (1#usize).val = 1 := rfl

theorem zero_usize_val : (0#usize).val = 0 := rfl

theorem add_mod_eq {a b c m : Nat} (h : a % m = c) (hc : c < m) :
    (a + b) % m = (c + b) % m := by
  rw [Nat.add_mod a b m, Nat.add_mod c b m, h, Nat.mod_eq_of_lt hc]

theorem slice_index_total {α : Type} (s : Slice α) (i : Usize) (hi : i.val < s.length) :
    ∃ x, Slice.index_usize s i = ok x ∧ x = s.val[i.val] := by
  obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec s i hi)
  exact ⟨x, hx, hxv⟩

theorem setSlice_length {α : Type} (l s : List α) (i : Nat) :
    (l.setSlice! i s).length = l.length := by
  simp [List.length_setSlice!]

theorem setSlice_getElem_outside {α : Type} [Inhabited α] (l s : List α) (i k : Nat)
    (hk : k < l.length) (hout : k < i ∨ i + s.length ≤ k) :
    (l.setSlice! i s)[k]'(by rw [setSlice_length]; exact hk) = l[k] := by
  have h1 := List.getElem!_setSlice!_same l s i k hout
  rw [getElem!_pos _ k (by rw [setSlice_length]; exact hk), getElem!_pos l k hk] at h1
  exact h1

theorem setSlice_getElem_inside {α : Type} [Inhabited α] (l s : List α) (i j : Nat)
    (hj : j < s.length) (hfit : i + j < l.length) :
    (l.setSlice! i s)[i + j]'(by rw [setSlice_length]; exact hfit) = s[j] := by
  have h1 : (l.setSlice! i s)[i + j]! = s[j]! := by
    have := List.getElem!_setSlice!_middle l s i (i + j) ⟨by omega, by omega, by omega⟩
    simpa [Nat.add_sub_cancel_left] using this
  rw [getElem!_pos _ (i + j) (by rw [setSlice_length]; exact hfit), getElem!_pos s j hj] at h1
  exact h1

theorem ring_extend_total_spec {B : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (lwB : PoolProofs.Lawful iR iM) (r : ring.Ring B) (count : Usize)
    (hwf : RingWf lwB r) (hfit : count.val ≤ (lwB.view r.storage).length - r.len.val) :
    ∃ r' : ring.Ring B,
      ring.Ring.extend iR iM r count = ok r' ∧
      r'.storage = r.storage ∧ r'.start = r.start ∧
      r'.len.val = r.len.val + count.val ∧
      RingWf lwB r' := by
  obtain ⟨r', hr', hst, hstart, hwf', hlen⟩ := TcpLayerTopDataRing.ring_extend_spec lwB r count hwf
  exact ⟨r', hr', hst, hstart, by rw [hlen]; omega, hwf'⟩

end Helpers

end TcpLayerTopCloseArriveTextSpec
