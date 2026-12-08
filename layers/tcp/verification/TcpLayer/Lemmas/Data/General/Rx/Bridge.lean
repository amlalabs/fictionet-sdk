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
import TcpLayer.Effect.Arrive.RetryPassiveSyn
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Proc.Pos
import TcpLayer.Lemmas.Scoreboard

/-! # The Rust checks against the decision (`TcpLayerTopDataGeneralRxBridge`)

`arrive_open_general_with`'s checks on an open row `c` read the Rust segment
`sg`; `openRx` reads the segment `s` the octets decode to. `SegRel sg s` ties
the two (flags, SEG.SEQ, SEG.ACK, SEG.WND, text length, the first TSopt). Under it:

* `pawsRejects_eq`: the Rust PAWS verdict is `rxPawsRej`;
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

private theorem passive_retry_mask_value : (~~~(arrive.ECE ||| arrive.CWR)).val = 63 := by
  rw [arrive.ECE_eq, arrive.CWR_eq]
  rfl

/-- The native repeat guard ignores only the two ECN flag bits. -/
theorem passive_retry_flags (flags : U8)
    (mask : flags &&& ~~~(arrive.ECE ||| arrive.CWR) = arrive.SYN) :
    let f := Flags.ofNat flags.val
    f.syn = true ∧ f.fin = false ∧ f.rst = false ∧ f.psh = false ∧
      f.ack = false ∧ f.urg = false := by
  have bits := congrArg UScalar.val mask
  rw [UScalar.val_and, passive_retry_mask_value, arrive.SYN_eq] at bits
  change flags.val &&& 63 = 2 at bits
  have read (i : Nat) (included : (63 : Nat).testBit i = true) :
      flags.val.testBit i = (2 : Nat).testBit i := by
    have same := congrArg (fun (n : Nat) => n.testBit i) bits
    simpa only [Nat.testBit_and, included, Bool.and_true] using same
  exact ⟨read 1 rfl, read 0 rfl, read 2 rfl, read 3 rfl, read 4 rfl, read 5 rfl⟩

theorem passive_retry_native_mask (flags : U8)
    (syn : (Flags.ofNat flags.val).syn = true)
    (fin : (Flags.ofNat flags.val).fin = false) (rst : (Flags.ofNat flags.val).rst = false)
    (psh : (Flags.ofNat flags.val).psh = false) (ack : (Flags.ofNat flags.val).ack = false)
    (urg : (Flags.ofNat flags.val).urg = false) :
    flags &&& ~~~(arrive.ECE ||| arrive.CWR) = arrive.SYN := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.val_and, passive_retry_mask_value, arrive.SYN_eq]
  change flags.val &&& 63 = 2
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases low : i < 6
  · have included : (63 : Nat).testBit i = true := by interval_cases i <;> rfl
    rw [included, Bool.and_true]
    interval_cases i
    · exact fin
    · exact syn
    · exact rst
    · exact psh
    · exact ack
    · exact urg
  · have high : 64 ≤ 2 ^ i :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt low)
    rw [Nat.testBit_lt_two_pow (show 63 < 2 ^ i by omega),
      Nat.testBit_lt_two_pow (show 2 < 2 ^ i by omega), Bool.and_false]

/-- An IRS within the receive half-space is the unique lift of its wire sequence. -/
theorem lifted_eq_irs_of_wire {next irs value : U64} {wire : U32}
    (nextLow : 4294967296 ≤ next.val) (nextHigh : next.val < 2 ^ 62)
    (irsLe : irs.val ≤ next.val) (irsNear : next.val - irs.val ≤ 2147483648)
    (lifted : seq.lift_seq next wire = ok value)
    (wireEq : UInt32.ofNat wire.val = UInt32.ofNat irs.val) : value = irs := by
  obtain ⟨lift, run, position⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec next wire nextHigh)
  have position' : value.val = TcpLayerAcceptable.lifted next.val wire.val := by
    rw [← TcpLayerScoreboard.ok_inj (run.symm.trans lifted)]
    exact position
  have wireBound : wire.val < 4294967296 := by scalar_tac
  obtain ⟨lower, upper⟩ := TcpLayerTopDataProcPos.lifted_bounds next.val wire.val nextLow wireBound
  have modEq := (TcpLayerArrive.ofNat32_eq _ _).mp wireEq
  have same : value.val % 4294967296 = irs.val % 4294967296 := by
    rw [position', TcpLayerTopDataProcPos.lifted_mod_eq _ _ nextLow wireBound]
    rwa [Nat.mod_eq_of_lt wireBound] at modEq
  apply UScalar.eq_of_val_eq
  rw [← position'] at lower upper
  omega

/-- Read the retry decision from the native segment and the recorded peer SYN. -/
theorem passiveSynRetry_of_native (a : Agreed) (p : List Event) (x : Rx) (sg : arrive.Seg)
    (seg : SegRel sg x.seg) {next irs : U64}
    (nextLow : 4294967296 ≤ next.val) (nextHigh : next.val < 2 ^ 62)
    (lifted : seq.lift_seq next sg.seq = ok irs)
    {peer : Rx} (recorded : peerSyn p = some peer)
    (peerSeq : peer.seg.header.seq = UInt32.ofNat irs.val)
    (listens : relistens a p = true) (original : reopenedLog p = false)
    (verdict : x.d.verdict = .outsideWindow)
    (mask : sg.flags &&& ~~~(arrive.ECE ||| arrive.CWR) = arrive.SYN)
    (empty : sg.text = 0#usize) :
    passiveSynRetry a p x = true := by
  obtain ⟨syn, fin, rst, psh, ack, urg⟩ := passive_retry_flags sg.flags mask
  obtain ⟨value, run, val⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec next sg.seq nextHigh)
  obtain rfl : value = irs := TcpLayerScoreboard.ok_inj (run.symm.trans lifted)
  have wire : sg.seq.val < 4294967296 := by scalar_tac
  have eqSeq : peer.seg.header.seq = x.seg.header.seq := by
    rw [peerSeq, seg.seq, TcpLayerArrive.ofNat32_eq, val,
      TcpLayerTopDataProcPos.lifted_mod_eq _ _ nextLow wire, Nat.mod_eq_of_lt wire]
  have noText : x.seg.data = [] := by
    apply List.length_eq_zero_iff.mp
    rw [← seg.text, empty]
    rfl
  simp [passiveSynRetry, listens, original, verdict, recorded, seg.flags,
    syn, fin, rst, psh, ack, urg, noText, eqSeq]


variable {B E : Type}

/-- A declined native retry also fails the recorded peer SYN check as a whole. -/
theorem passiveSynRetry_of_declined
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {c out : conn.Conn B E} {sg : arrive.Seg} {ls : U64} {unsent : Bool}
    {a : Agreed} {p : List Event} (x : Rx) (seg : SegRel sg x.seg)
    (state : c.state = .SynReceived)
    (nextLow : 4294967296 ≤ c.recv.next.val) (nextHigh : c.recv.next.val < 2 ^ 62)
    (irsLe : c.recv.irs.val ≤ c.recv.next.val) (irsNear : c.recv.next.val - c.recv.irs.val ≤ 2147483648)
    (lifted : seq.lift_seq c.recv.next sg.seq = ok ls)
    {peer : Rx} (recorded : peerSyn p = some peer)
    (peerSeq : peer.seg.header.seq = UInt32.ofNat c.recv.irs.val)
    (listener : relistens a p = true ∧ reopenedLog p = false →
      TcpLayerReturnsToListen.returnsToListen c = true)
    (declined : arrive.Conn.retry_passive_syn iR iM eR eM c sg ls false unsent = ok (false, out)) :
    passiveSynRetry a p x = false := by
  change c.incarnation.state = .SynReceived at state
  cases retry : passiveSynRetry a p x with
  | false => rfl
  | true =>
    simp only [passiveSynRetry, Bool.and_assoc] at retry
    simp only [recorded, Option.any_some, Bool.and_eq_true, Bool.not_eq_true',
      beq_iff_eq, List.isEmpty_iff] at retry
    obtain ⟨listens, original, _, syn, ack, fin, rst, psh, urg, empty, wire⟩ := retry
    rw [seg.flags] at syn ack fin rst psh urg
    have mask := passive_retry_native_mask sg.flags syn fin rst psh ack urg
    have noText : sg.text = 0#usize := UScalar.eq_of_val_eq (by rw [seg.text, empty]; rfl)
    have atIrs := lifted_eq_irs_of_wire nextLow nextHigh irsLe irsNear lifted
      (seg.seq.symm.trans (wire.symm.trans peerSeq))
    have synState : TcpLayerStateRead.synReceived c.incarnation.state = true := by rw [state]; rfl
    rw [TcpEffect.retry_passive_syn_eq, ite_eq_left ⟨rfl, mask, noText, atIrs, synState⟩,
      TcpLayerReturnsToListen.returns_to_listen_eq, bind_ok, listener ⟨listens, original⟩] at declined
    cases unsent <;> simp only [Bool.false_eq_true, ↓reduceIte] at declined
    · obtain ⟨⟨paced, checked⟩, _, run⟩ := Library.bind_ok_inv declined
      exact Bool.noConfusion (Library.ok_pair_inj run).1
    · exact Bool.noConfusion (Library.ok_pair_inj declined).1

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
