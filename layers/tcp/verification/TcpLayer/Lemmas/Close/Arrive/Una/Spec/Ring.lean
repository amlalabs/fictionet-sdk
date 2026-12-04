import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Acceptable

/-! # TcpLayerTopCloseArriveUnaSpec: ring.Ring.consume totality, RingWf and the ringByteAt shift -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveUnaSpec

section Helpers

/-! ## 1. `ring.Ring.consume` totality, `RingWf`, and `ringByteAt` shift -/

theorem ring_consume_spec {B : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    (lwB : PoolProofs.Lawful iR iM) (r : ring.Ring B) (count : Usize)
    (hwf : RingWf lwB r) :
    let taken : Nat := min count.val r.len.val
    ∃ r' : ring.Ring B, ring.Ring.consume iR iM r count = ok r' ∧
      r'.storage = r.storage ∧
      r'.len.val = r.len.val - taken ∧
      RingWf lwB r' ∧
      ∀ k, k < r'.len.val → ringByteAt lwB r' k = ringByteAt lwB r (k + taken) := by
  intro taken
  unfold ring.Ring.consume
  rw [lwB.as_ref r.storage, bind_ok]
  set cap := Slice.len (lwB.view r.storage)
  have hcap_val : cap.val = (lwB.view r.storage).length := by simp [cap, Slice.len, Slice.length]
  obtain ⟨hcap_half, hlen_le, hst_lt, hcap0⟩ := hwf
  set takenU : Usize := if count < r.len then count else r.len
  have htaken_eq : (if count < r.len then ok count else ok r.len) = ok takenU := by
    dsimp only [takenU]; split <;> rfl
  have htaken_val : takenU.val = min count.val r.len.val := by
    dsimp only [takenU]
    by_cases h : count < r.len
    · have hv : count.val < r.len.val := h; simp only [h, ↓reduceIte]; omega
    · have hv : ¬ (count.val < r.len.val) := h; simp only [h, ↓reduceIte]; omega
  obtain ⟨newLen, hnewLen, hnewLenV⟩ := ok_of_spec (UScalar.sub_spec (x := r.len) (y := takenU) (by omega))
  by_cases hcap_pos : cap > 0#usize
  · have hcp : 0 < (lwB.view r.storage).length := by
      have : (0#usize).val < cap.val := hcap_pos; have h0 : (0#usize).val = 0 := rfl; omega
    have hst_lt' : r.start.val < (lwB.view r.storage).length := hst_lt hcp
    have humax : Usize.max = UScalar.max UScalarTy.Usize := by
      simp [Usize.max_def, UScalar.max_def, Usize.numBits, UScalarTy.numBits]
    obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (UScalar.add_spec (x := r.start) (y := takenU) (by omega))
    have hwrap : ∃ newStart : Usize, ring.wrap i1 cap = ok newStart ∧
        newStart.val = (r.start.val + takenU.val) % (lwB.view r.storage).length ∧
        newStart.val < (lwB.view r.storage).length := by
      unfold ring.wrap
      by_cases hlt : i1 < cap
      · have hltv : i1.val < cap.val := hlt
        refine ⟨i1, by simp [hlt], ?_, by omega⟩
        rw [Nat.mod_eq_of_lt (by omega)]; exact hi1v
      · have hgev : cap.val ≤ i1.val := by have : ¬ (i1.val < cap.val) := hlt; omega
        obtain ⟨d, hd, hdv⟩ := ok_of_spec (UScalar.sub_spec (x := i1) (y := cap) hgev)
        refine ⟨d, by simp [hlt, hd], ?_, by omega⟩
        have hmod : (r.start.val + takenU.val) % (lwB.view r.storage).length =
            (r.start.val + takenU.val - (lwB.view r.storage).length) % (lwB.view r.storage).length := by
          have : r.start.val + takenU.val = (r.start.val + takenU.val - (lwB.view r.storage).length) + (lwB.view r.storage).length := by omega
          conv_lhs => rw [this]
          exact Nat.add_mod_right _ _
        rw [hmod, Nat.mod_eq_of_lt (by omega)]; omega
    obtain ⟨newStart, hwr, hwrv, hwr_lt⟩ := hwrap
    refine ⟨{ r with start := newStart, len := newLen }, ?_, rfl, by dsimp only [taken]; omega,
      ⟨hcap_half, by dsimp only; omega, fun _ => hwr_lt, fun h0 => by dsimp only at h0; omega⟩, ?_⟩
    · simp only [htaken_eq, bind_ok, hnewLen, hcap_pos, ↓reduceIte, hi1, hwr]
    · intro k _
      unfold ringByteAt
      have hne0 : (lwB.view r.storage).length ≠ 0 := by omega
      simp only [hne0, ↓reduceIte, hwrv]
      have hidx : ((r.start.val + takenU.val) % (lwB.view r.storage).length + k) % (lwB.view r.storage).length =
          (r.start.val + (k + min count.val r.len.val)) % (lwB.view r.storage).length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, htaken_val]
        congr 1; omega
      rw [hidx]
  · have hcz : (lwB.view r.storage).length = 0 := by
      have : ¬ ((0#usize).val < cap.val) := hcap_pos; have h0 : (0#usize).val = 0 := rfl; omega
    obtain ⟨hs0, hl0⟩ := hcap0 hcz
    refine ⟨{ r with len := newLen }, ?_, rfl, by dsimp only [taken]; omega,
      ⟨hcap_half, by dsimp only; omega, fun h => by dsimp only at h; omega, fun _ => ⟨hs0, by dsimp only; omega⟩⟩,
      fun k hk => by dsimp only at hk; omega⟩
    simp only [htaken_eq, bind_ok, hnewLen, hcap_pos, ↓reduceIte]

end Helpers

#print axioms TcpLayerTopCloseArriveUnaSpec.ring_consume_spec

end TcpLayerTopCloseArriveUnaSpec
