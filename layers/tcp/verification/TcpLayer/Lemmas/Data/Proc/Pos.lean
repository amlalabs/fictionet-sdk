import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult

/-! # Open-row no-FIN `.process` RX text & urgent RFC bridge (`TcpLayerTopDataProcRfc`)

Bridges `arrive.Conn.arrive_text` (via `TcpLayerTopDataRunsMem`) to `TcpProtoSpec`
receive-side semantics for open-row no-FIN `.process` arrivals:
* `inRange32_iff_nat`, `receivePositions_open_nofin`, `consumePositions_eq_of_prefix`
* `peerOctets_length_eq_rcvdData`, `acceptedBytes_fst_eq_rcvdData`
* `receiveArrival_open_nofin`, `receiveState_snoc_process_nofin`, `receiveQueueOk_open_nofin`,
  `rcvdData_snoc_process_nofin`
* `recvOctets_and_acceptedBytes_snoc_process_nofin`
* `receive_snoc_process_after_fin` (for `CloseWait`/`Closing`/`LastAck`/`TimeWait`)
* `rxUrgentOffset_open`, `rcvUpOffset_snoc_process_open`
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.SackRecovery

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataProcPos

open TcpLayerAcceptable (lifted ok_of_spec lift_seq_spec)
open TcpLayerArrive (ofNat32 le32_nat lt32_nat cast_usize_u64)

/-! ## Serial arithmetic and `inRange32` / `lifted` helpers -/

private theorem mod_sub_mod_eq (M a b : Nat) (hM : 0 < M) (hle : a ≤ b) (hspan : b - a < M) :
    (M - a % M + b % M) % M = b - a := by
  have ham := Nat.mod_lt a hM
  have hb_mod : b % M = (a % M + (b - a)) % M := by
    conv => lhs; rw [← Nat.add_sub_of_le hle]
    rw [Nat.add_mod, Nat.mod_eq_of_lt hspan]
  rw [hb_mod, Nat.add_mod (M - a % M), Nat.mod_mod, ← Nat.add_mod,
      show M - a % M + (a % M + (b - a)) = M + (b - a) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt hspan]

private theorem mod_add_sub_mod_eq (M a b : Nat) (hM : 0 < M) (hle : a ≤ b) (hspan : b - a < M) :
    (b % M + M - a % M) % M = b - a := by
  have ham := Nat.mod_lt a hM
  rw [show b % M + M - a % M = M - a % M + b % M by omega]
  exact mod_sub_mod_eq M a b hM hle hspan

theorem inRange32_iff_nat (lo x : UInt32) (n : Nat) :
    inRange32 lo n x = true ↔ (x - lo).toNat < n := by
  unfold inRange32
  rw [TcpProtoSpec.SerialEquivalence.sub_toNat]
  simp only [Option.any_some, decide_eq_true_eq]

theorem ofNat32_add_eq (a b : Nat) :
    UInt32.ofNat a + UInt32.ofNat b = UInt32.ofNat (a + b) := by
  apply UInt32.eq_of_toBitVec_eq
  simp [UInt32.toBitVec_add, UInt32.ofNat, BitVec.ofNat_add]

theorem ofNat32_sub_toNat {a b : Nat} (hle : a ≤ b) (hspan : b - a < 4294967296) :
    (UInt32.ofNat b - UInt32.ofNat a).toNat = b - a := by
  rw [UInt32.toNat_sub, ofNat32, ofNat32]
  simp only [Nat.reducePow]
  exact mod_sub_mod_eq 4294967296 a b (by omega) hle hspan

theorem le32_ofNat_true {a b : Nat} (hle : a ≤ b) (hspan : b - a < 2147483648) :
    le32 (UInt32.ofNat a) (UInt32.ofNat b) = true := by
  rw [le32_nat, ofNat32, ofNat32, decide_eq_true_eq,
      mod_add_sub_mod_eq 4294967296 a b (by omega) hle (by omega)]
  exact hspan

theorem le32_ofNat_false {a b : Nat} (hlt : b < a) (hspan : a - b ≤ 2147483648) :
    le32 (UInt32.ofNat a) (UInt32.ofNat b) = false := by
  rw [le32_nat, ofNat32, ofNat32, decide_eq_false_iff_not]
  have ham := Nat.mod_lt a (show 0 < 4294967296 by omega)
  have hbm := Nat.mod_lt b (show 0 < 4294967296 by omega)
  have ha_mod : a % 4294967296 = (b % 4294967296 + (a - b)) % 4294967296 := by
    conv => lhs; rw [← Nat.add_sub_of_le (Nat.le_of_lt hlt)]
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : a - b < 4294967296)]
  have heq : (b % 4294967296 + 4294967296 - a % 4294967296) % 4294967296 = 4294967296 - (a - b) := by
    by_cases hwrap : b % 4294967296 + (a - b) < 4294967296
    · rw [ha_mod, Nat.mod_eq_of_lt hwrap,
          show b % 4294967296 + 4294967296 - (b % 4294967296 + (a - b)) = 4294967296 - (a - b) by omega,
          Nat.mod_eq_of_lt (by omega)]
    · have hsub_lt : b % 4294967296 + (a - b) - 4294967296 < 4294967296 := by omega
      have hmod2 : (b % 4294967296 + (a - b)) % 4294967296 = b % 4294967296 + (a - b) - 4294967296 := by
        conv => lhs; rw [← Nat.sub_add_cancel (show 4294967296 ≤ b % 4294967296 + (a - b) by omega)]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt]
      rw [ha_mod, hmod2,
          show b % 4294967296 + 4294967296 - (b % 4294967296 + (a - b) - 4294967296) =
            4294967296 + (4294967296 - (a - b)) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  rw [heq]; omega

theorem lifted_mod_eq (base w : Nat) (hge : 4294967296 ≤ base) (hw : w < 4294967296) :
    lifted base w % 4294967296 = w := by
  have hbm := Nat.mod_lt base (show 0 < 4294967296 by omega)
  set d := TcpLayerAcceptable.dist base w
  have hd_mod : (base + d) % 4294967296 = w := by
    dsimp only [d, TcpLayerAcceptable.dist]
    rw [Nat.add_mod base, Nat.mod_mod, Nat.add_mod_mod,
        show base % 4294967296 + (w + 4294967296 - base % 4294967296) = w + 4294967296 by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hw]
  unfold lifted
  change (if d < 2147483648 then base + d else base + d - 4294967296) % 4294967296 = w
  split
  · exact hd_mod
  · have hge_sub : 4294967296 ≤ base + d := by omega
    rw [← Nat.add_mod_right (base + d - 4294967296) 4294967296, Nat.sub_add_cancel hge_sub]
    exact hd_mod

theorem lifted_bounds (base w : Nat) (hge : 4294967296 ≤ base) (_hw : w < 4294967296) :
    base - lifted base w ≤ 2147483648 ∧ lifted base w - base < 2147483648 := by
  set d := TcpLayerAcceptable.dist base w
  have hd_lt : d < 4294967296 := Nat.mod_lt _ (show 0 < 4294967296 by omega)
  unfold lifted
  change base - (if d < 2147483648 then base + d else base + d - 4294967296) ≤ 2147483648 ∧
         (if d < 2147483648 then base + d else base + d - 4294967296) - base < 2147483648
  split <;> omega

theorem ofNat32_lifted_eq (base : Nat) (w : UInt32) (hge : 4294967296 ≤ base) :
    UInt32.ofNat (lifted base w.toNat) = w := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  show (UInt32.ofNat (lifted base w.toNat)).toNat = w.toNat
  rw [ofNat32, lifted_mod_eq base w.toNat hge w.toBitVec.isLt]

theorem le32_succ_self_false (x : UInt32) : le32 (x + 1) x = false := by
  rw [le32_nat, UInt32.toNat_add]
  have hx : x.toNat < 4294967296 := x.toBitVec.isLt
  have h1 : (1 : UInt32).toNat = 1 := rfl
  simp only [h1, Nat.reducePow, decide_eq_false_iff_not]; omega

theorem eq_of_le32_of_lt32_succ {x f : UInt32}
    (h1 : le32 x f = true) (h2 : lt32 f (x + 1) = true) : f = x := by
  rw [le32_nat, decide_eq_true_eq] at h1
  rw [lt32_nat, decide_eq_true_eq, UInt32.toNat_add] at h2
  have hx : x.toNat < 4294967296 := x.toBitVec.isLt
  have hf : f.toNat < 4294967296 := f.toBitVec.isLt
  have h1n : (1 : UInt32).toNat = 1 := rfl
  rw [h1n] at h2
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  show f.toNat = x.toNat
  omega

theorem lt32_self_succ (x : UInt32) : lt32 x (x + 1) = true := by
  rw [lt32_nat, decide_eq_true_eq, UInt32.toNat_add]
  have hx : x.toNat < 4294967296 := x.toBitVec.isLt
  have h1n : (1 : UInt32).toNat = 1 := rfl
  rw [h1n]; omega

/-! ## `receivePositions` and `consumePositions` for open no-FIN arrivals -/

/-- The positions an open-row segment without SYN brings, with or without FIN
(RFC 9293 section 3.9, SEG.LEN counts the FIN): the sequence numbers from
`max pos RCV.NXT` to `min (pos + SEG.LEN) RCV.EDGE`, `pos` the segment's start
lifted at RCV.NXT. -/
theorem receivePositions_open (a : Agreed) (p : List Event) (r : Rx) (nxt edge : Nat)
    (hpeer : (peerSyn p).isSome = true)
    (hnosyn : r.seg.header.flags.syn = false)
    (hnxt : r.d.rcvNxt = UInt32.ofNat nxt)
    (hwnd : r.d.rcvWnd = edge - nxt)
    (hnxt_ge : 4294967296 ≤ nxt)
    (hle : nxt ≤ edge)
    (hspan : edge - nxt ≤ 1073741824)
    (hdlen : r.seg.data.length ≤ 1073741824)
    (hsa : ∀ w ∈ sentAcks a p, ∀ y,
      le32 (UInt32.ofNat nxt) y = true →
      inRange32 w.1 w.2 y = true →
      inRange32 (UInt32.ofNat nxt) (edge - nxt) y = true) :
    let pos := lifted nxt r.seg.header.seq.toNat
    let lo_acc := max pos nxt
    let hi_acc := min (pos + r.seg.segLen) edge
    (receivePositions a p r).Nodup ∧
    (∀ y, y ∈ receivePositions a p r ↔ ∃ q, lo_acc ≤ q ∧ q < hi_acc ∧ y = UInt32.ofNat q) := by
  dsimp only
  have hseglen : r.seg.segLen ≤ r.seg.data.length + 1 := by
    cases hfn : r.seg.header.flags.fin <;> simp [Segment.segLen, hnosyn, hfn]
  have hpeer_none : (peerSyn p).isNone = false := by
    cases h : peerSyn p <;> simp [h] at hpeer ⊢
  have hpos_mod : UInt32.ofNat (lifted nxt r.seg.header.seq.toNat) = r.seg.header.seq :=
    ofNat32_lifted_eq nxt r.seg.header.seq hnxt_ge
  have hpos_bd := lifted_bounds nxt r.seg.header.seq.toNat hnxt_ge r.seg.header.seq.toBitVec.isLt
  generalize lifted nxt r.seg.header.seq.toNat = pos at hpos_mod hpos_bd ⊢
  have hnodup_map : ((List.range r.seg.segLen).map (fun i => r.seg.header.seq + UInt32.ofNat i)).Nodup := by
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro i hi j hj heq
    rw [List.mem_range] at hi hj
    rw [← hpos_mod, ofNat32_add_eq, ofNat32_add_eq] at heq
    have hmod : (pos + i) % 4294967296 = (pos + j) % 4294967296 := by
      have := congrArg UInt32.toNat heq; simpa [ofNat32] using this
    omega
  refine ⟨hnodup_map.filter _, fun y => ?_⟩
  simp only [receivePositions, List.mem_filter, List.mem_map, List.mem_range,
    hpeer_none, Bool.false_eq_true, ↓reduceIte, hnxt, hwnd, Bool.and_eq_true, Bool.or_eq_true,
    List.any_eq_true]
  constructor
  · rintro ⟨⟨j, hj, rfl⟩, hle_y, hin_y | ⟨w, hw, hin_w⟩⟩
    · have hseq_j : r.seg.header.seq + UInt32.ofNat j = UInt32.ofNat (pos + j) := by
        rw [← hpos_mod, ofNat32_add_eq]
      rw [hseq_j] at hle_y hin_y ⊢
      have hge_nxt : nxt ≤ pos + j := by
        by_contra hlt
        have hf := le32_ofNat_false (a := nxt) (b := pos + j) (by omega) (by omega)
        rw [hf] at hle_y; cases hle_y
      rw [inRange32_iff_nat] at hin_y
      have hlt_edge : pos + j < edge := by
        have hsub : (UInt32.ofNat (pos + j) - UInt32.ofNat nxt).toNat = (pos + j) - nxt :=
          ofNat32_sub_toNat hge_nxt (by omega)
        rw [hsub] at hin_y; omega
      exact ⟨pos + j, Nat.max_le.mpr ⟨Nat.le_add_right pos j, hge_nxt⟩,
        Nat.lt_min.mpr ⟨Nat.add_lt_add_left hj pos, hlt_edge⟩, rfl⟩
    · have hin_y := hsa w hw _ hle_y hin_w
      have hseq_j : r.seg.header.seq + UInt32.ofNat j = UInt32.ofNat (pos + j) := by
        rw [← hpos_mod, ofNat32_add_eq]
      rw [hseq_j] at hle_y hin_y ⊢
      have hge_nxt : nxt ≤ pos + j := by
        by_contra hlt
        have hf := le32_ofNat_false (a := nxt) (b := pos + j) (by omega) (by omega)
        rw [hf] at hle_y; cases hle_y
      rw [inRange32_iff_nat] at hin_y
      have hlt_edge : pos + j < edge := by
        have hsub : (UInt32.ofNat (pos + j) - UInt32.ofNat nxt).toNat = (pos + j) - nxt :=
          ofNat32_sub_toNat hge_nxt (by omega)
        rw [hsub] at hin_y; omega
      exact ⟨pos + j, Nat.max_le.mpr ⟨Nat.le_add_right pos j, hge_nxt⟩,
        Nat.lt_min.mpr ⟨Nat.add_lt_add_left hj pos, hlt_edge⟩, rfl⟩
  · rintro ⟨q, hq1, hq2, rfl⟩
    rw [Nat.max_le] at hq1; rw [Nat.lt_min] at hq2
    have hq_sub_len : q - pos < r.seg.segLen := Nat.sub_lt_left_of_lt_add hq1.1 hq2.1
    have hq_add : pos + (q - pos) = q := Nat.add_sub_of_le hq1.1
    have hq_sub_edge : q - nxt < edge - nxt := Nat.sub_lt_sub_right hq1.2 hq2.2
    have hq_sub_2g : q - nxt < 2147483648 := Nat.lt_of_lt_of_le hq_sub_edge (Nat.le_trans hspan (by omega))
    have hq_sub_4g : q - nxt < 4294967296 := Nat.lt_of_lt_of_le hq_sub_edge (Nat.le_trans hspan (by omega))
    refine ⟨⟨q - pos, hq_sub_len, ?_⟩, le32_ofNat_true hq1.2 hq_sub_2g, Or.inl ?_⟩
    · rw [← hpos_mod, ofNat32_add_eq, hq_add]
    · rw [inRange32_iff_nat, ofNat32_sub_toNat hq1.2 hq_sub_4g]; exact hq_sub_edge

/-- A segment's FIN is not offered (`receiveArrival`'s `offersFin`): the
segment has no FIN, or its place (the octet after the text, RFC 9293 section
3.9) is below RCV.NXT or at or past RCV.EDGE. -/
def FinNotOffered (r : Rx) (nxt edge : Nat) : Prop :=
  r.seg.header.flags.fin = false ∨
    lifted nxt r.seg.header.seq.toNat + r.seg.data.length < nxt ∨
    edge ≤ lifted nxt r.seg.header.seq.toNat + r.seg.data.length

/-- The positions of an open-row segment whose FIN is not offered are those of
its text: from `max pos RCV.NXT` to `min (pos + text) RCV.EDGE`. Without FIN
SEG.LEN is the text; with a FIN below RCV.NXT every position is below RCV.NXT,
and with a FIN at or past RCV.EDGE the FIN's place is cut by the window. -/
theorem receivePositions_open_nofin (a : Agreed) (p : List Event) (r : Rx) (nxt edge : Nat)
    (hpeer : (peerSyn p).isSome = true)
    (hnosyn : r.seg.header.flags.syn = false)
    (hnoOffer : FinNotOffered r nxt edge)
    (hnxt : r.d.rcvNxt = UInt32.ofNat nxt)
    (hwnd : r.d.rcvWnd = edge - nxt)
    (hnxt_ge : 4294967296 ≤ nxt)
    (hle : nxt ≤ edge)
    (hspan : edge - nxt ≤ 1073741824)
    (hdlen : r.seg.data.length ≤ 1073741824)
    (hsa : ∀ w ∈ sentAcks a p, ∀ y,
      le32 (UInt32.ofNat nxt) y = true →
      inRange32 w.1 w.2 y = true →
      inRange32 (UInt32.ofNat nxt) (edge - nxt) y = true) :
    let pos := lifted nxt r.seg.header.seq.toNat
    let lo_acc := max pos nxt
    let hi_acc := min (pos + r.seg.data.length) edge
    (receivePositions a p r).Nodup ∧
    (∀ y, y ∈ receivePositions a p r ↔ ∃ q, lo_acc ≤ q ∧ q < hi_acc ∧ y = UInt32.ofNat q) := by
  dsimp only
  obtain ⟨hnd, hmem⟩ := receivePositions_open a p r nxt edge hpeer hnosyn hnxt hwnd hnxt_ge hle
    hspan hdlen hsa
  have hsl : r.seg.segLen = r.seg.data.length + (if r.seg.header.flags.fin then 1 else 0) := by
    simp [Segment.segLen, hnosyn]
  refine ⟨hnd, fun y => ?_⟩
  rw [hmem y]
  unfold FinNotOffered at hnoOffer
  generalize lifted nxt r.seg.header.seq.toNat = pos at hnoOffer ⊢
  constructor
  · rintro ⟨q, h1, h2, rfl⟩
    refine ⟨q, h1, ?_, rfl⟩
    have h1' := Nat.max_le.mp h1
    have h2' := Nat.lt_min.mp h2
    refine Nat.lt_min.mpr ⟨?_, h2'.2⟩
    rcases hnoOffer with hf | hlo | hhi
    · rw [hsl, hf] at h2'
      simpa using h2'.1
    · rw [hsl] at h2'
      split at h2' <;> omega
    · omega
  · rintro ⟨q, h1, h2, rfl⟩
    refine ⟨q, h1, ?_, rfl⟩
    have h2' := Nat.lt_min.mp h2
    refine Nat.lt_min.mpr ⟨?_, h2'.2⟩
    rw [hsl]
    split <;> omega

/-- `receiveArrival`'s `offersFin` is false for a segment whose FIN is not
offered (`FinNotOffered`). -/
theorem offersFin_false_open (a : Agreed) (p : List Event) (r : Rx) (nxt edge : Nat)
    (hpeer : (peerSyn p).isSome = true)
    (hnosyn : r.seg.header.flags.syn = false)
    (hnoOffer : FinNotOffered r nxt edge)
    (hnxt : r.d.rcvNxt = UInt32.ofNat nxt)
    (hwnd : r.d.rcvWnd = edge - nxt)
    (hnxt_ge : 4294967296 ≤ nxt)
    (hle : nxt ≤ edge)
    (hspan : edge - nxt ≤ 1073741824)
    (hdlen : r.seg.data.length ≤ 1073741824)
    (hsa : ∀ w ∈ sentAcks a p, ∀ y,
      le32 (UInt32.ofNat nxt) y = true →
      inRange32 w.1 w.2 y = true →
      inRange32 (UInt32.ofNat nxt) (edge - nxt) y = true) :
    (r.seg.header.flags.fin &&
      (receivePositions a p r).contains
        (r.seg.header.seq + UInt32.ofNat (r.seg.segLen - 1))) = false := by
  cases hf : r.seg.header.flags.fin with
  | false => rfl
  | true =>
    have hsl : r.seg.segLen = r.seg.data.length + 1 := by
      simp [Segment.segLen, hnosyn, hf]
    have hout : lifted nxt r.seg.header.seq.toNat + r.seg.data.length < nxt ∨
        edge ≤ lifted nxt r.seg.header.seq.toNat + r.seg.data.length := by
      unfold FinNotOffered at hnoOffer
      rcases hnoOffer with h | h
      · rw [hf] at h; cases h
      · exact h
    have hmem := (receivePositions_open a p r nxt edge hpeer hnosyn hnxt hwnd hnxt_ge hle
      hspan hdlen hsa).2
    have hpos_mod : UInt32.ofNat (lifted nxt r.seg.header.seq.toNat) = r.seg.header.seq :=
      ofNat32_lifted_eq nxt r.seg.header.seq hnxt_ge
    have hpos_bd := lifted_bounds nxt r.seg.header.seq.toNat hnxt_ge r.seg.header.seq.toBitVec.isLt
    rw [Bool.true_and, Bool.eq_false_iff]
    intro hc
    obtain ⟨q, h1, h2, heq⟩ := (hmem _).mp (List.contains_iff_mem.mp hc)
    rw [hsl, Nat.add_sub_cancel] at heq
    rw [hsl] at h2
    generalize lifted nxt r.seg.header.seq.toNat = pos at hpos_mod hpos_bd hout h1 h2
    rw [← hpos_mod, ofNat32_add_eq] at heq
    have h1' := Nat.max_le.mp h1
    have h2' := Nat.lt_min.mp h2
    have hmod : (pos + r.seg.data.length) % 4294967296 = q % 4294967296 := by
      have := congrArg UInt32.toNat heq; simpa [ofNat32] using this
    have hqq : q = pos + r.seg.data.length := by omega
    omega

theorem mem_receivePositions_iff_nat (a : Agreed) (p : List Event) (r : Rx) (nxt edge q : Nat)
    (hpeer : (peerSyn p).isSome = true)
    (hnosyn : r.seg.header.flags.syn = false)
    (hnofin : r.seg.header.flags.fin = false)
    (hnxt : r.d.rcvNxt = UInt32.ofNat nxt)
    (hwnd : r.d.rcvWnd = edge - nxt)
    (hnxt_ge : 4294967296 ≤ nxt)
    (hle : nxt ≤ edge)
    (hspan : edge - nxt ≤ 1073741824)
    (hdlen : r.seg.data.length ≤ 1073741824)
    (hsa : ∀ w ∈ sentAcks a p, ∀ y,
      le32 (UInt32.ofNat nxt) y = true →
      inRange32 w.1 w.2 y = true →
      inRange32 (UInt32.ofNat nxt) (edge - nxt) y = true)
    (hq1 : nxt ≤ q) (hq2 : q < edge) :
    UInt32.ofNat q ∈ receivePositions a p r ↔
      (lifted nxt r.seg.header.seq.toNat ≤ q ∧ q < lifted nxt r.seg.header.seq.toNat + r.seg.data.length) := by
  have hmem := (receivePositions_open_nofin a p r nxt edge hpeer hnosyn (Or.inl hnofin) hnxt hwnd
    hnxt_ge hle hspan hdlen hsa).2 (UInt32.ofNat q)
  rw [hmem]
  clear hmem
  generalize lifted nxt r.seg.header.seq.toNat = pos
  constructor
  · rintro ⟨q', h1, h2, heq⟩
    rw [Nat.max_le] at h1; rw [Nat.lt_min] at h2
    have hmod : q % 4294967296 = q' % 4294967296 := by
      have := congrArg UInt32.toNat heq; simpa [ofNat32] using this
    have hqq : q = q' := by omega
    subst hqq; exact ⟨h1.1, h2.1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨q, Nat.max_le.mpr ⟨h1, hq1⟩, Nat.lt_min.mpr ⟨h2, hq2⟩, rfl⟩

private theorem list_nodup_len_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (l qs : List α), l.Nodup → (∀ x ∈ l, x ∈ qs) → l.length ≤ qs.length
  | [], _, _, _ => Nat.zero_le _
  | a :: t, qs, hnd, hsub => by
    have hnd' := List.nodup_cons.mp hnd
    have ha : a ∈ qs := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ t, x ∈ qs.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hnd'.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have ih := list_nodup_len_le_of_subset t (qs.erase a) hnd'.2 hsub'
    have hlen : (qs.erase a).length = qs.length - 1 := List.length_erase_of_mem ha
    have hpos : 0 < qs.length := List.length_pos_of_mem ha
    simp only [List.length_cons]; omega

theorem consumePositions_eq_of_prefix (qs : List UInt32) (nxt nxt' : Nat)
    (hle : nxt ≤ nxt') (hspan : nxt' - nxt < 2147483648)
    (hcov : ∀ q, nxt ≤ q → q < nxt' → UInt32.ofNat q ∈ qs)
    (hstop : UInt32.ofNat nxt' ∉ qs) :
    nxt' - nxt ≤ qs.length ∧
    consumePositions qs.length (UInt32.ofNat nxt) qs = UInt32.ofNat nxt' := by
  have hlen : nxt' - nxt ≤ qs.length := by
    let l := (List.range (nxt' - nxt)).map (fun j => UInt32.ofNat (nxt + j))
    have hnd : l.Nodup := by
      rw [List.nodup_map_iff_inj_on List.nodup_range]
      intro i hi j hj heq
      rw [List.mem_range] at hi hj
      have hmod : (nxt + i) % 4294967296 = (nxt + j) % 4294967296 := by
        have := congrArg UInt32.toNat heq; simpa [ofNat32] using this
      omega
    have hsub : ∀ x ∈ l, x ∈ qs := by
      intro x hx
      simp only [l, List.mem_map, List.mem_range] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      exact hcov (nxt + j) (by omega) (by omega)
    have hle_l := list_nodup_len_le_of_subset l qs hnd hsub
    simpa [l] using hle_l
  refine ⟨hlen, ?_⟩
  have hgen : ∀ (d fuel base : Nat), d ≤ fuel →
      (∀ k, k < d → UInt32.ofNat (base + k) ∈ qs) →
      UInt32.ofNat (base + d) ∉ qs →
      consumePositions fuel (UInt32.ofNat base) qs = UInt32.ofNat (base + d) := by
    intro d
    induction d with
    | zero =>
      intro fuel base _ _ hnot
      cases fuel with
      | zero => simp [consumePositions]
      | succ f =>
        unfold consumePositions
        have hcon : qs.contains (UInt32.ofNat base) = false := by
          simp only [List.contains_eq_mem, decide_eq_false_iff_not]
          simpa using hnot
        simp only [hcon, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    | succ d ih =>
      intro fuel base hle_f hc hnot
      cases fuel with
      | zero => omega
      | succ f =>
        unfold consumePositions
        have hcon : qs.contains (UInt32.ofNat base) = true := by
          simp only [List.contains_eq_mem, decide_eq_true_eq]
          simpa using hc 0 (Nat.zero_lt_succ d)
        simp only [hcon, ↓reduceIte]
        have hadd : UInt32.ofNat base + 1 = UInt32.ofNat (base + 1) := ofNat32_add_eq base 1
        rw [hadd]
        have hstep := ih f (base + 1) (by omega)
          (fun k hk => by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hc (k + 1) (by omega))
          (by simpa [Nat.add_assoc, Nat.add_comm 1 d] using hnot)
        simpa [Nat.add_assoc, Nat.add_comm 1 d] using hstep
  have hres := hgen (nxt' - nxt) qs.length nxt hlen
    (fun k hk => hcov (nxt + k) (by omega) (by omega))
    (by rwa [Nat.add_sub_of_le hle])
  rwa [Nat.add_sub_of_le hle] at hres

/-! ## Unconditional `peerOctets.length = rcvdData` and `acceptedBytes` accumulator -/

theorem consumePositions_steps (qs : List UInt32) (n0 : UInt32)
    (hbd : ∀ y ∈ qs, le32 n0 y = true) :
    ∀ (fuel : Nat) (n : UInt32) (d0 : Nat),
      n = n0 + UInt32.ofNat d0 → d0 ≤ 2147483648 →
      ∃ d, d0 ≤ d ∧ d ≤ 2147483648 ∧
        consumePositions fuel n qs = n0 + UInt32.ofNat d ∧
        ∀ k, d0 ≤ k → k < d → n0 + UInt32.ofNat k ∈ qs := by
  intro fuel
  induction fuel with
  | zero =>
    intro n d0 hn hd0
    exact ⟨d0, Nat.le_refl _, hd0, by simpa [consumePositions] using hn, fun _ h1 h2 => by omega⟩
  | succ fuel ih =>
    intro n d0 hn hd0
    unfold consumePositions
    by_cases hc : qs.contains n = true
    · simp only [hc, ↓reduceIte]
      have hmem : n ∈ qs := by simpa [List.contains_eq_mem] using hc
      have hle := hbd n hmem
      have hd0_lt : d0 < 2147483648 := by
        rw [hn, le32_nat, UInt32.toNat_add, ofNat32, decide_eq_true_eq] at hle
        have hn0 : n0.toNat < 4294967296 := n0.toBitVec.isLt
        omega
      have hn1 : n + 1 = n0 + UInt32.ofNat (d0 + 1) := by
        rw [hn, UInt32.add_assoc]
        change n0 + (UInt32.ofNat d0 + UInt32.ofNat 1) = n0 + UInt32.ofNat (d0 + 1)
        rw [ofNat32_add_eq]
      obtain ⟨d, hge, hle_d, heq, hall⟩ := ih (n + 1) (d0 + 1) hn1 (by omega)
      refine ⟨d, by omega, hle_d, heq, fun k hk1 hk2 => ?_⟩
      by_cases hkeq : k = d0
      · subst hkeq; rwa [← hn]
      · exact hall k (by omega) hk2
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact ⟨d0, Nat.le_refl _, hd0, hn, fun _ h1 h2 => by omega⟩

theorem filterMap_range_drop_one {α : Type} (d idx : Nat) (hidx : idx < d)
    (f : Nat → Option α) (hnone : f idx = none) (hsome : ∀ k < d, k ≠ idx → (f k).isSome = true) :
    ((List.range d).filterMap f).length = d - 1 := by
  have haux : ∀ (l : List Nat), l.Nodup → (∀ k ∈ l, k < d) →
      (l.filterMap f).length = l.length - (if idx ∈ l then 1 else 0) := by
    intro l
    induction l with
    | nil => intro _ _; simp
    | cons a t ih =>
      intro hnd hall
      have hnd' := List.nodup_cons.mp hnd
      have ih' := ih hnd'.2 (fun k hk => hall k (List.mem_cons_of_mem a hk))
      by_cases ha : a = idx
      · subst a
        simp only [List.filterMap_cons, hnone, List.mem_cons, true_or, ↓reduceIte,
          List.length_cons]
        have hnot : idx ∉ t := hnd'.1
        simp only [hnot, ↓reduceIte, Nat.sub_zero] at ih'
        omega
      · have hne : a ≠ idx := ha
        have hsm := hsome a (hall a (List.mem_cons_self ..)) hne
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsm
        simp only [List.filterMap_cons, hv, List.length_cons, List.mem_cons, hne, false_or]
        rw [ih']
        by_cases ht : idx ∈ t
        · have hpos : 0 < t.length := List.length_pos_of_mem ht
          simp [ht]; omega
        · have hne' : idx ≠ a := hne.symm
          simp [ht, hne']
  have h1 := haux (List.range d) List.nodup_range (fun k hk => List.mem_range.mp hk)
  have hmem : idx ∈ List.range d := List.mem_range.mpr hidx
  simpa [hmem] using h1

theorem filterMap_range_all_some {α : Type} (d : Nat) (f : Nat → Option α)
    (hsome : ∀ k < d, (f k).isSome = true) :
    ((List.range d).filterMap f).length = d := by
  have haux : ∀ (l : List Nat), (∀ k ∈ l, k < d) → (l.filterMap f).length = l.length := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a t ih =>
      intro hall
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hsome a (hall a (List.mem_cons_self ..)))
      simp only [List.filterMap_cons, hv, List.length_cons]
      rw [ih (fun k hk => hall k (List.mem_cons_of_mem a hk))]
  simpa using haux (List.range d) (fun k hk => List.mem_range.mp hk)


/-- A lifted position between the observed send cursors is outstanding across wire wrap. -/
theorem outstanding_of_lifted {st : TcpProtoSpec.SndState} {iss una maxSent pos : Nat}
    (syn : st.iss = some (UInt32.ofNat iss))
    (start : st.una = UInt32.ofNat una) (finish : st.nxt = UInt32.ofNat maxSent)
    (width : maxSent - una < 4294967296) (atOrAfter : una ≤ pos) (before : pos < maxSent) :
    TcpProtoSpec.outstanding st (UInt32.ofNat pos) = true := by
  unfold TcpProtoSpec.outstanding
  rw [syn, start, finish]
  simp only [Option.isSome_some, Bool.true_and]
  rw [inRange32_iff_nat, ofNat32_sub_toNat atOrAfter (by omega),
    ofNat32_sub_toNat (by omega) width]
  omega

/-- Wire coverage agrees with the lifted segment bounds over a short send window. -/
theorem occupies_of_lifted_window (packet : TcpProtoSpec.Segment)
    {una maxSent seqNo endSeq pos : Nat}
    (wireSeq : packet.header.seq = UInt32.ofNat seqNo) (wireLen : packet.segLen = endSeq - seqNo)
    (width : maxSent - una ≤ 1073741826) (segmentWidth : endSeq - seqNo < 2147483648)
    (seqLo : una ≤ seqNo) (seqHi : seqNo ≤ maxSent)
    (posLo : una ≤ pos) (posHi : pos < maxSent) :
    TcpProtoSpec.occupies packet (UInt32.ofNat pos) = decide (seqNo ≤ pos ∧ pos < endSeq) := by
  apply Bool.eq_iff_iff.mpr
  simp only [TcpProtoSpec.SendStream.occupies_toNat, wireSeq, wireLen, decide_eq_true_eq]
  by_cases ordered : seqNo ≤ pos
  · rw [ofNat32_sub_toNat ordered (by omega)]
    omega
  · have reversed := le32_ofNat_false (a := seqNo) (b := pos) (by omega) (by omega)
    rw [TcpLayerArrive.le32_nat, decide_eq_false_iff_not] at reversed
    rw [UInt32.toNat_sub]
    have beforeRing := (UInt32.ofNat seqNo).toNat_lt
    omega

#print axioms inRange32_iff_nat
#print axioms receivePositions_open
#print axioms receivePositions_open_nofin
#print axioms offersFin_false_open
#print axioms mem_receivePositions_iff_nat
#print axioms consumePositions_eq_of_prefix

end TcpLayerTopDataProcPos
