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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Scoreboard

/-! # The Rust checks against the decision (`TcpLayerTopDataGeneralRxBridge`)

`arrive_open_general_with`'s checks on an open row `c` read the Rust segment
`sg`; `openRx` reads the segment `s` the octets decode to. `SegRel sg s` ties
the two (flags, SEG.SEQ, SEG.ACK, SEG.WND, text length, the first TSopt). Under it:

* `pawsRejects_eq`: the Rust PAWS verdict is `rxPawsRej`;
* `missingStamp_eq`: the Rust missing-TSopt test is `rxMissing` (non-<RST>);
* `acceptable_eq`: the Rust acceptability test is `rxInWin`;
* `zeroWindowAllow_iff`: the Rust zero-window allowance is RFC 9293 section
  3.10.7.4's, at RCV.NXT (ACK or URG) or RCV.NXT + 1 (ACK);
* `lift_at_next_iff`: the lifted SEG.SEQ is RCV.NXT exactly when SEG.SEQ is.

Each uses the Rust functions' own specs (`TcpLayerAcceptable`,
`TcpLayerArrive`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralOpenBranch

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralRxBridge

variable {B E : Type}

theorem SegRel.seq_toNat {sg : arrive.Seg} {s : Segment} (h : SegRel sg s) :
    s.header.seq.toNat = sg.seq.val := by
  rw [h.seq]
  exact UInt32.toNat_ofNat_of_lt' (by have := sg.seq.hBounds; simpa using this)

theorem SegRel.tsVal_head {sg : arrive.Seg} {s : Segment} (h : SegRel sg s) :
    (s.tsValues.map (·.1)).head? = sg.stamps.map (fun p => UInt32.ofNat p.1.val) := by
  rw [List.head?_map, ← h.stamps, Option.map_map]
  rfl

theorem SegRel.tsValues_nil_iff {sg : arrive.Seg} {s : Segment} (h : SegRel sg s) :
    s.tsValues = [] ↔ sg.stamps = none := by
  have e := h.stamps
  constructor
  · intro hn; rw [hn] at e; cases hs : sg.stamps with
    | none => rfl
    | some p => rw [hs] at e; simp at e
  · intro hn; rw [hn] at e
    cases hl : s.tsValues with
    | nil => rfl
    | cons q qs => rw [hl] at e; simp at e

theorem pawsRejects_eq (c : conn.Conn B E) {sg : arrive.Seg} {s : Segment} (h : SegRel sg s) :
    pawsRejects c sg = rxPawsRej c s := by
  have hr : s.header.flags.rst = (Flags.ofNat sg.flags.val).rst := by rw [h.flags]
  unfold pawsRejects rxPawsRej rxTsOn rxIdle
  rw [h.tsVal_head, hr]
  cases (Flags.ofNat sg.flags.val).rst
  · cases hst : c.agreed.stamps
    · simp
    · cases sg.stamps with
      | none => simp
      | some p =>
        simp only [Option.map_some, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
        congr 1
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
        omega
  · simp

theorem missingStamp_eq (c : conn.Conn B E) {sg : arrive.Seg} {s : Segment} (h : SegRel sg s)
    (hr : s.header.flags.rst = false) :
    missingStamp c sg = rxMissing c s := by
  unfold missingStamp rxMissing rxTsOn
  rw [hr]
  have e := h.tsValues_nil_iff
  cases hs : sg.stamps with
  | none =>
    have : s.tsValues = [] := e.mpr hs
    cases hst : c.agreed.stamps <;> simp [this, core.option.Option.is_none]
  | some p =>
    have : s.tsValues ≠ [] := fun h0 => by have := e.mp h0; rw [hs] at this; cases this
    cases hl : s.tsValues with
    | nil => exact absurd hl this
    | cons q qs => cases hst : c.agreed.stamps <;> simp [core.option.Option.is_none]

theorem segLen_eq {sg : arrive.Seg} {s : Segment} (h : SegRel sg s) (L : U64)
    (hL : arrive.segment_length sg = ok L) :
    s.segLen = L.val ∧ L.val ≤ 65537 := by
  obtain ⟨L', hL', hLv⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerArrive.segment_length_spec sg (by have := h.text_le; omega))
  rw [hL] at hL'
  obtain rfl := TcpLayerArrive.ok_inj hL'
  refine ⟨?_, ?_⟩
  · rw [hLv, Segment.segLen, ← h.text, h.flags]
  · rw [hLv]; have := h.text_le; split <;> split <;> omega

/-- The Rust acceptability test is `rxInWin`. -/
theorem acceptable_eq (c : conn.Conn B E) {sg : arrive.Seg} {s : Segment} (h : SegRel sg s)
    (hB : 4294967296 ≤ c.recv.next.val) (hB2 : c.recv.next.val < 2 ^ 62)
    (hW : c.recv.edge.val - c.recv.next.val ≤ 1073741824)
    (L W : U64) (isAcc : Bool)
    (hL : arrive.segment_length sg = ok L) (hWv : W.val = c.recv.edge.val - c.recv.next.val)
    (hacc : arrive.acceptable c.recv.next W sg.seq L = ok isAcc) :
    isAcc = rxInWin c s := by
  obtain ⟨hlen, hLle⟩ := segLen_eq h L hL
  have e := TcpLayerAcceptable.acceptable_rfc c.recv.next W sg.seq L s hB hB2
    (by rw [hWv]; exact hW) (by omega) h.seq_toNat hlen
  rw [hacc, hWv] at e
  exact TcpLayerArrive.ok_inj e

/-- The lifted SEG.SEQ is RCV.NXT exactly when SEG.SEQ is RCV.NXT. -/
theorem lift_at_next_iff (c : conn.Conn B E) {sg : arrive.Seg} {s : Segment} (h : SegRel sg s)
    (hB : 4294967296 ≤ c.recv.next.val) (hB2 : c.recv.next.val < 2 ^ 62) (ls : U64)
    (hls : seq.lift_seq c.recv.next sg.seq = ok ls) :
    ls = c.recv.next ↔ s.header.seq = rxRcvNxt c := by
  obtain ⟨ls', hls', hlsv⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.recv.next sg.seq hB2)
  rw [hls] at hls'
  obtain rfl := TcpLayerArrive.ok_inj hls'
  have hsq : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simpa using this
  have hat := TcpLayerAcceptable.at_next c.recv.next.val sg.seq.val hB hsq
  rw [← hlsv] at hat
  have hseqeq : s.header.seq = rxRcvNxt c ↔ sg.seq.val = c.recv.next.val % 4294967296 := by
    rw [h.seq, rxRcvNxt, TcpLayerArrive.ofNat32_eq, Nat.mod_eq_of_lt hsq]
  rw [hseqeq]
  constructor
  · intro e; exact hat.mp (congrArg UScalar.val e)
  · intro e; exact UScalar.eq_of_val_eq (hat.mpr e)

/-- The lifted SEG.SEQ is RCV.NXT + 1 exactly when SEG.SEQ is RCV.NXT + 1. -/
theorem lift_at_next1_iff (c : conn.Conn B E) {sg : arrive.Seg} {s : Segment} (h : SegRel sg s)
    (hB : 4294967296 ≤ c.recv.next.val) (hB2 : c.recv.next.val < 2 ^ 62) (ls : U64)
    (hls : seq.lift_seq c.recv.next sg.seq = ok ls) :
    ls = core.num.U64.saturating_add c.recv.next 1#u64 ↔ s.header.seq = rxRcvNxt c + 1 := by
  obtain ⟨ls', hls', hlsv⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.recv.next sg.seq hB2)
  rw [hls] at hls'
  obtain rfl := TcpLayerArrive.ok_inj hls'
  have hsq : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simpa using this
  have hsat_val : (core.num.U64.saturating_add c.recv.next 1#u64).val = c.recv.next.val + 1 := by
    rw [core.num.U64.saturating_add_val_eq]
    have hbound : c.recv.next.val + 1 ≤ UScalar.max .U64 := by scalar_tac
    have h1 : (1#u64).val = 1 := rfl
    omega
  have hseqn := h.seq_toNat
  constructor
  · intro e
    have hv : ls.val = c.recv.next.val + 1 := by rw [e, hsat_val]
    rw [hlsv] at hv
    have hm : sg.seq.val = (c.recv.next.val + 1) % 4294967296 := by
      unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist at hv; split at hv <;> omega
    apply UInt32.toNat_inj.mp
    rw [hseqn, hm]
    simp only [rxRcvNxt, UInt32.toNat_add, TcpLayerArrive.ofNat32, UInt32.toNat_one, Nat.reducePow]
    omega
  · intro e
    have hv : sg.seq.val = (c.recv.next.val + 1) % 4294967296 := by
      have := congrArg UInt32.toNat e
      rw [hseqn] at this
      simp only [rxRcvNxt, UInt32.toNat_add, TcpLayerArrive.ofNat32, UInt32.toNat_one,
        Nat.reducePow] at this
      omega
    apply UScalar.eq_of_val_eq
    rw [hlsv, hsat_val]
    unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist
    have hd : (sg.seq.val + 4294967296 - c.recv.next.val % 4294967296) % 4294967296 = 1 := by
      rw [hv]; omega
    rw [hd]; simp

/-- The Rust zero-window allowance is RFC 9293 section 3.10.7.4's. -/
theorem zeroWindowAllow_iff (c : conn.Conn B E) {sg : arrive.Seg} {s : Segment} (h : SegRel sg s)
    (hB : 4294967296 ≤ c.recv.next.val) (hB2 : c.recv.next.val < 2 ^ 62)
    (W ls : U64) (hWv : W.val = c.recv.edge.val - c.recv.next.val)
    (hls : seq.lift_seq c.recv.next sg.seq = ok ls) :
    zeroWindowAllow c sg W ls = true ↔
      (rxRcvWnd c = 0 ∧ s.header.flags.syn = false ∧
        ((s.header.seq = rxRcvNxt c ∧ (s.header.flags.ack = true ∨ s.header.flags.urg = true)) ∨
         (s.header.seq = rxRcvNxt c + 1 ∧ s.header.flags.ack = true))) := by
  have hW0 : W = 0#u64 ↔ rxRcvWnd c = 0 := by
    unfold rxRcvWnd
    constructor
    · intro e; rw [← hWv, e]; rfl
    · intro e; exact UScalar.eq_of_val_eq (by rw [hWv, e]; rfl)
  have e1 := lift_at_next_iff c h hB hB2 ls hls
  have e2 := lift_at_next1_iff c h hB hB2 ls hls
  unfold zeroWindowAllow
  rw [← h.flags]
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', hW0, e1, e2]
  constructor
  · rintro ⟨⟨hw, hs⟩, hc⟩; exact ⟨hw, hs, hc⟩
  · rintro ⟨hw, hs, hc⟩; exact ⟨⟨hw, hs⟩, hc⟩

end TcpLayerTopDataGeneralRxBridge
