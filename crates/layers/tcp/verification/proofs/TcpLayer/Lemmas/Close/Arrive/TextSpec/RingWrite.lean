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
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Helpers
import TcpLayer.Lemmas.Data.Ring.RingCopyIntoFreeSpec

/-! # TcpLayerTopCloseArriveTextSpec: Ring.copy_at, Ring.write_at and Ring.write total specs -/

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

/-- Two rings with the same start and storage length read the same octet at
`k` when their storage agrees at that position. -/
private theorem ringByteAt_eq_of_get {B : Type} {iR : core.convert.AsRef B (Slice U8)}
    {iM : core.convert.AsMut B (Slice U8)} (lwB : PoolProofs.Lawful iR iM) {r r' : ring.Ring B}
    {k : Nat} (hstart : r'.start = r.start)
    (hlen : (lwB.view r'.storage).val.length = (lwB.view r.storage).val.length)
    (hget : (lwB.view r'.storage).val[(r.start.val + k) % (lwB.view r.storage).val.length]? =
      (lwB.view r.storage).val[(r.start.val + k) % (lwB.view r.storage).val.length]?) :
    ringByteAt lwB r' k = ringByteAt lwB r k := by
  unfold ringByteAt Slice.length
  simp only [hstart, hlen, List.getD_eq_getElem?_getD, hget]

/-- The octet at `k` of a ring whose storage holds `b` at that position. -/
private theorem ringByteAt_of_get {B : Type} {iR : core.convert.AsRef B (Slice U8)}
    {iM : core.convert.AsMut B (Slice U8)} (lwB : PoolProofs.Lawful iR iM) {r : ring.Ring B}
    {k : Nat} {b : U8} (hpos : 0 < (lwB.view r.storage).val.length)
    (hget : (lwB.view r.storage).val[(r.start.val + k) % (lwB.view r.storage).val.length]? = some b) :
    ringByteAt lwB r k = UInt8.ofNat b.val := by
  unfold ringByteAt Slice.length
  have h0 : (lwB.view r.storage).val.length ≠ 0 := by omega
  simp only [h0, ↓reduceIte, List.getD_eq_getElem?_getD, hget, Option.getD_some]

theorem ring_write_at_total_spec {B : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (lwB : PoolProofs.Lawful iR iM) (r : ring.Ring B) (offset : Usize) (data : Slice U8)
    (hwf : RingWf lwB r)
    (hfit : offset.val + data.length ≤ r.size.val - r.len.val) :
    ∃ r' : ring.Ring B,
      ring.Ring.write_at iR iM r offset data = ok r' ∧
      r'.start = r.start ∧ r'.len = r.len ∧
      r'.size.val = r.size.val ∧
      RingWf lwB r' ∧
      (∀ k, k < r.size.val →
        (k < r.len.val + offset.val ∨ r.len.val + offset.val + data.length ≤ k) →
        ringByteAt lwB r' k = ringByteAt lwB r k) ∧
      (∀ j, j < data.length →
        ringByteAt lwB r' (r.len.val + offset.val + j) = UInt8.ofNat (data.val[j]!).val) := by
  obtain ⟨r', hr', hwf', hlen', hstart, hlenr, hbytes, hdata, hkeep⟩ :=
    TcpLayerTopDataRing.ring_write_at_spec lwB r offset data hwf hfit
  have hle := hwf.sized.2.1
  have stored : (lwB.view r.storage).val.length = r.size.val := hwf.stored
  have hl : (lwB.view r'.storage).val.length = (lwB.view r.storage).val.length :=
    hwf'.stored.trans (hlen'.trans stored.symm)
  refine ⟨r', hr', hstart, hlenr, hlen', hwf', ?_, ?_⟩
  · intro k hk hout
    apply ringByteAt_eq_of_get lwB hstart hl
    by_cases hkl : k < r.len.val
    · have hcap : 0 < (lwB.view r.storage).val.length := by omega
      have h1 := congrArg (fun l => l[k]?) hbytes
      simp only [TcpLayerTopDataRing.ringBytes, hstart, hlenr] at h1
      rw [TcpLayerTopDataRing.ringSlice_getElem? (s := (lwB.view r'.storage).val)
          (by rw [hl]; exact hcap) hkl,
        TcpLayerTopDataRing.ringSlice_getElem? hcap hkl, hl] at h1
      exact h1
    · have h2 := hkeep (k - r.len.val) (by omega) (by omega)
      have he : r.start.val + r.len.val + (k - r.len.val) = r.start.val + k := by omega
      rw [he, ← stored] at h2
      exact h2
  · intro j hj
    have hj' : j < data.val.length := hj
    have hd : data.val[j]? = some data.val[j]! := by simp [hj']
    refine ringByteAt_of_get lwB (r := r') ?_ ?_
    · omega
    have he : r'.start.val + (r.len.val + offset.val + j) = r.start.val + r.len.val + offset.val + j := by
      rw [hstart]; omega
    rw [he, hl, stored, hdata j hj, hd]

theorem ring_write_total_spec {B : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (lwB : PoolProofs.Lawful iR iM) (r : ring.Ring B) (data : Slice U8)
    (hwf : RingWf lwB r)
    (hfit : data.length ≤ r.size.val - r.len.val) :
    ∃ r' : ring.Ring B,
      ring.Ring.write iR iM r data = ok (data.len, r') ∧
      r'.start = r.start ∧ r'.len.val = r.len.val + data.length ∧
      r'.size.val = r.size.val ∧
      RingWf lwB r' ∧
      (∀ k, k < r.len.val → ringByteAt lwB r' k = ringByteAt lwB r k) ∧
      (∀ j, j < data.length → ringByteAt lwB r' (r.len.val + j) = UInt8.ofNat (data.val[j]!).val) := by
  obtain ⟨taken, r', hr', hwf', hlen', htaken, hstart, hlenr, hbytes, -⟩ :=
    TcpLayerTopDataRing.ring_write_spec lwB r data hwf
  have hle := hwf.sized.2.1
  have stored : (lwB.view r.storage).val.length = r.size.val := hwf.stored
  have htv : taken.val = data.length := by omega
  have ht : taken = data.len := UScalar.eq_of_val_eq (by rw [htv, Slice.len_val])
  rw [ht] at hr'
  have hl : (lwB.view r'.storage).val.length = (lwB.view r.storage).val.length :=
    hwf'.stored.trans (hlen'.trans stored.symm)
  have hbytes_at : ∀ i : Nat, (TcpLayerTopDataRing.ringBytes lwB r')[i]? =
      (TcpLayerTopDataRing.ringBytes lwB r ++ data.val.take taken.val)[i]? := fun i => by
    rw [hbytes]
  refine ⟨r', hr', hstart, by omega, hlen', hwf', ?_, ?_⟩
  · intro k hk
    have hcap : 0 < (lwB.view r.storage).val.length := by omega
    apply ringByteAt_eq_of_get lwB hstart hl
    have h1 := hbytes_at k
    have hrl : (TcpLayerTopDataRing.ringBytes lwB r).length = r.len.val :=
      TcpLayerTopDataRing.ringSlice_length _ _ _ hcap
    have hk' : k < (TcpLayerTopDataRing.ringBytes lwB r).length := by rw [hrl]; exact hk
    rw [List.getElem?_append_left hk'] at h1
    simp only [TcpLayerTopDataRing.ringBytes, hstart] at h1
    rw [TcpLayerTopDataRing.ringSlice_getElem? (s := (lwB.view r'.storage).val)
        (by rw [hl]; exact hcap) (show k < r'.len.val by omega),
      TcpLayerTopDataRing.ringSlice_getElem? hcap hk, hl] at h1
    exact h1
  · intro j hj
    have hcap : 0 < (lwB.view r.storage).val.length := by omega
    have hj' : j < data.val.length := hj
    have hd : data.val[j]? = some data.val[j]! := by simp [hj']
    have h1 := hbytes_at (r.len.val + j)
    have hrl : (TcpLayerTopDataRing.ringBytes lwB r).length = r.len.val :=
      TcpLayerTopDataRing.ringSlice_length _ _ _ hcap
    have hge : (TcpLayerTopDataRing.ringBytes lwB r).length ≤ r.len.val + j := by rw [hrl]; omega
    rw [List.getElem?_append_right hge, hrl, Nat.add_sub_cancel_left,
      List.getElem?_take_of_lt (show j < taken.val by omega), hd] at h1
    simp only [TcpLayerTopDataRing.ringBytes, hstart] at h1
    rw [TcpLayerTopDataRing.ringSlice_getElem? (s := (lwB.view r'.storage).val)
        (by rw [hl]; exact hcap) (show r.len.val + j < r'.len.val by omega), hl] at h1
    refine ringByteAt_of_get lwB (r := r') ?_ ?_
    · omega
    rw [hstart, hl]
    exact h1

end Helpers

end TcpLayerTopCloseArriveTextSpec
