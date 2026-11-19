import TcpEngineRefines.DecorateFlags

/-! # Segment acceptance (RFC 9293 section 3.10.7.4, table six)

The Receive fork's first reads, each against the spec's function of the
related TCB (`TcbRel`) and the segment's view (`segment`):

- `honored_window_spec`: `Tcb::honored_window` is `TcpSpec.honoredWindow`
  (RFC 7323 section 2.4, rule 1). Receive positions are the spec's plus
  `2^32`, so the right edge less RCV.NXT is the spec's difference.
- `segment_length_spec`: `segment_length` is `TcpSpec.segmentLength`
  (RFC 9293 section 3.4: the text, plus one for SYN, plus one for FIN).
- `acceptable_spec`: both sides of the acceptability test. The engine's
  answer is `true` exactly when `TcpSpec.acceptable` holds of the spec TCB
  and the segment, in all four cases of the table.

`RecvBounds` names the facts about the receive side these reads need for
their 64-bit arithmetic: RCV.NXT is at least the spec's 0 (the engine
keeps it at or above `RECEIVE_BASE = 2^32`, so the lift is the spec's), it
stays below the work margin (`Engine.Spent`'s receive clause gives
`rcvNext + 2^32 < horizon - 2^32 < 2^63`), and the honored window is below
`2^32` (`Tcb.WindowFits` with `receive_capacity < 2^32`, which `valid`
requires). The arrival's text is below `2^32` octets: an IPv6 jumbogram's
payload length is a 32-bit field (RFC 2675 section 2), and nothing longer
reaches TCP.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-- The receive-side bounds the receive cores read (see the module
docstring for where each comes from). -/
structure RecvBounds (t : TcpSpec.Tcb) : Prop where
  base : 0 ≤ t.rcvNext
  high : t.rcvNext + 2 ^ 32 < 2 ^ 63
  window : TcpSpec.honoredWindow t < 2 ^ 32

/-! ## Flag tests and lengths -/

theorem fin_bit : ∀ x : Fin 256, ((x.val &&& 1) != 0) = x.val.testBit 0 := by decide +kernel

/-- `has(flags, FIN)` reads the FIN bit (bit 0). -/
theorem has_fin (f : U8) : rules.has f fictionet_proto_tcp.tcp.flags.FIN = ok (f.val.testBit 0) := by
  have e : fictionet_proto_tcp.tcp.flags.FIN = 1#u8 := by
    unfold fictionet_proto_tcp.tcp.flags.FIN; rfl
  rw [e, has_and]
  have hf : f.val < 256 := by have := f.hBounds; simp only [UScalarTy.numBits] at this; omega
  have key := fin_bit ⟨f.val, hf⟩
  simp only at key
  rw [← key]
  rfl

theorem segment_fin (view : B → Slice U8) (p : types.Segment B) :
    (segment view p).fin = p.flags.val.testBit 0 := rfl

/-- `Payload::len` is the length of the payload's view. -/
theorem payload_len_spec (W : World B S) (p : types.Payload B) (exact : PayloadExact W.view p) :
    ∃ n, types.Payload.len W.asRef p = ok n ∧ n.val = (payload W.view p).length := by
  obtain ⟨h1, h2, hm⟩ := exact
  unfold types.Payload.len
  simp only [OctetsProofs.len_spec, bind_ok]
  have hl : (payload W.view p).length =
      (octets W.view p.first).length + (octets W.view p.second).length := by
    simp [payload]
  have hsum : (OctetsProofs.length p.first).val + (OctetsProofs.length p.second).val ≤
      Usize.max := by
    rw [h1, h2, ← hl]; exact hm
  obtain ⟨n, hn, hnv⟩ := TableProofs.ok_of_spec
    (Usize.add_spec (x := OctetsProofs.length p.first) (y := OctetsProofs.length p.second) hsum)
  exact ⟨n, hn, by rw [hnv, h1, h2, hl]⟩

theorem bit_ok (b : Bool) :
    (if b then ok 1#u64 else ok 0#u64 : Result U64) = ok (if b then 1#u64 else 0#u64) := by
  cases b <;> rfl

theorem bit_val (b : Bool) : (if b then 1#u64 else 0#u64).val = if b then 1 else 0 := by
  cases b <;> rfl

theorem add_ok (x y : U64) (h : x.val + y.val < 2 ^ 64) :
    ∃ z, x + y = ok z ∧ z.val = x.val + y.val := by
  obtain ⟨z, hz, hv⟩ := TableProofs.ok_of_spec (U64.add_spec (x := x) (y := y) (by scalar_tac))
  exact ⟨z, hz, hv⟩

/-- RFC 9293 section 3.4 (`TcpSpec.segmentLength`): the text, then one for
SYN and one for FIN. -/
theorem segment_length_spec (W : World B S) (p : types.Segment B)
    (exact : PayloadExact W.view p.payload) (small : (payload W.view p.payload).length < 2 ^ 32) :
    ∃ n, rules.segment_length W.asRef p = ok n ∧
      n.val = TcpSpec.segmentLength (segment W.view p) := by
  obtain ⟨n, hn, hnv⟩ := payload_len_spec W p.payload exact
  have hc : (UScalar.cast .U64 n).val = n.val := by
    rw [UScalar.cast_val_eq]
    simp only [UScalarTy.numBits]
    rw [Nat.mod_eq_of_lt (by omega)]
  obtain ⟨z1, hz1, hz1v⟩ := add_ok (UScalar.cast .U64 n) (if p.flags.val.testBit 1 then 1#u64 else 0#u64)
    (by rw [hc, bit_val]; split <;> omega)
  obtain ⟨z2, hz2, hz2v⟩ := add_ok z1 (if p.flags.val.testBit 0 then 1#u64 else 0#u64)
    (by rw [hz1v, hc, bit_val, bit_val]; split <;> split <;> omega)
  refine ⟨z2, ?_, ?_⟩
  · unfold rules.segment_length
    simp only [has_syn, has_fin, bind_ok, bit_ok, hn, lift, hz1, hz2]
  · rw [hz2v, hz1v, hc, bit_val, bit_val, hnv]
    simp only [TcpSpec.segmentLength, TcpSpec.Segment.syn, TcpSpec.Segment.fin]
    rfl

/-! ## The honored window -/

/-- RFC 7323 section 2.4, rule 1 (`TcpSpec.honoredWindow`). -/
theorem honored_window_spec {tc : control.Tcb} {t : TcpSpec.Tcb} (r : TcbRel tc t) :
    ∃ x, tc.honored_window = ok x ∧ x.val = TcpSpec.honoredWindow t := by
  obtain ⟨d, hd, hdv⟩ := TableProofs.ok_of_spec (sub0_spec tc.max_rcv_right tc.rcv_next)
  obtain ⟨m, hm, hmv⟩ := TableProofs.ok_of_spec (max64_spec tc.rcv_window d)
  refine ⟨m, by unfold control.Tcb.honored_window; rw [hd, bind_ok, hm], ?_⟩
  have h1 := r.maxRcvRight
  have h2 := r.rcvNext
  unfold rpos at h1 h2
  rw [hmv, hdv, r.rcvWindow, TcpSpec.honoredWindow]
  omega

/-- `in_window` is `TcpSpec.inWindow` on the values, when the right edge
does not wrap. -/
theorem in_window_ok (next window position : U64) (h : next.val + window.val < 2 ^ 64) :
    control.in_window next window position =
      ok (decide (next.val ≤ position.val ∧ position.val < next.val + window.val)) := by
  obtain ⟨z, hz, hzv⟩ := add_ok next window h
  unfold control.in_window
  rw [hz, bind_ok]
  congr 1
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, ← hzv]
  constructor
  · intro ⟨a, b⟩; exact ⟨by scalar_tac, by scalar_tac⟩
  · intro ⟨a, b⟩; exact ⟨by scalar_tac, by scalar_tac⟩

/-! ## Acceptability -/

/-- The engine's lift of a received sequence number is the spec's, shifted
to the receive side. -/
theorem rcv_lift_spec (W : World B S)
    (s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) {t : TcpSpec.Tcb}
    (r : TcbRel s.tcb t) (bd : RecvBounds t) (q : U32) :
    ∃ x, rules.Tcp.rcv_lift W.asRef W.asMut W.clone W.services s q = ok x ∧
      (x.val : Int) = TcpSpec.liftSeq t.rcvNext (seq q) + 2 ^ 32 := by
  have hrn := r.rcvNext
  unfold rpos at hrn
  have b1 := bd.base
  have b2 := bd.high
  obtain ⟨x, hx, hxv⟩ := lift_seq_total s.tcb.rcv_next q (by omega)
  refine ⟨x, hx, ?_⟩
  rw [hxv (by omega), hrn]
  exact liftSeq_shift t.rcvNext (seq q)

/-- RFC 9293 section 3.10.7.4, table six, both sides: `acceptable` returns
`true` exactly when the spec's `acceptable` holds, and `false` exactly when
it fails. -/
theorem acceptable_spec (W : World B S)
    (s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) {t : TcpSpec.Tcb}
    (r : TcbRel s.tcb t) (bd : RecvBounds t) (p : types.Segment B)
    (exact : PayloadExact W.view p.payload) (small : (payload W.view p.payload).length < 2 ^ 32) :
    ∃ b, rules.Tcp.acceptable W.asRef W.asMut W.clone W.services s p = ok b ∧
      (b = true ↔ TcpSpec.acceptable t (segment W.view p)) := by
  have hrn := r.rcvNext
  unfold rpos at hrn
  have b1 := bd.base
  have b2 := bd.high
  have b3 := bd.window
  obtain ⟨pos, hpos, hposv⟩ := rcv_lift_spec W s r bd p.seq
  obtain ⟨w, hw, hwv⟩ := honored_window_spec r
  obtain ⟨n, hn, hnv⟩ := segment_length_spec W p exact small
  have range := TcpSpec.liftSeq_range t.rcvNext (seq p.seq)
  have hsl : TcpSpec.segmentLength (segment W.view p) ≤ (payload W.view p.payload).length + 2 := by
    simp only [TcpSpec.segmentLength]; split <;> split <;> simp [segment]
  have hseg : (segment W.view p).seq = seq p.seq := rfl
  have edge : s.tcb.rcv_next.val + w.val < 2 ^ 64 := by omega
  unfold rules.Tcp.acceptable
  simp only [hpos, hw, hn, bind_ok]
  unfold TcpSpec.acceptable TcpSpec.inWindow
  simp only [hseg]
  by_cases hn0 : n = 0#u64
  · have hl : TcpSpec.segmentLength (segment W.view p) = 0 := by
      rw [← hnv, hn0]; rfl
    simp only [hn0, ↓reduceIte, hl]
    by_cases hw0 : w = 0#u64
    · have hh : TcpSpec.honoredWindow t = 0 := by rw [← hwv, hw0]; rfl
      simp only [hw0, ↓reduceIte, hh]
      refine ⟨_, rfl, ?_⟩
      rw [decide_eq_true_iff]
      constructor
      · intro e; rw [e] at hposv; omega
      · intro e; apply UScalar.eq_of_val_eq; omega
    · have hh : TcpSpec.honoredWindow t ≠ 0 := by
        intro e; apply hw0; apply UScalar.eq_of_val_eq; rw [hwv, e]; rfl
      simp only [hw0, ↓reduceIte, hh]
      rw [in_window_ok _ _ _ edge]
      refine ⟨_, rfl, ?_⟩
      rw [decide_eq_true_iff]
      omega
  · have hl : TcpSpec.segmentLength (segment W.view p) ≠ 0 := by
      intro e; apply hn0; apply UScalar.eq_of_val_eq; rw [hnv, e]; rfl
    simp only [hn0, ↓reduceIte, hl]
    rw [in_window_ok _ _ _ edge]
    obtain ⟨i, hi, hiv⟩ := add_ok pos n (by omega)
    obtain ⟨i1, hi1, hi1v⟩ := TableProofs.ok_of_spec (U64.sub_spec (x := i) (y := 1#u64) (by
      have : (1#u64 : U64).val = 1 := rfl
      rw [this, hiv]; omega))
    simp only [bind_ok, hi, hi1]
    rw [in_window_ok _ _ _ edge, bind_ok]
    refine ⟨_, rfl, ?_⟩
    have one : (1#u64 : U64).val = 1 := rfl
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    have gt : (w > 0#u64) ↔ 0 < w.val := by scalar_tac
    rw [gt]
    constructor
    · rintro ⟨h0, h1 | h1⟩
      · exact ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩
      · exact ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩
    · rintro ⟨h0, h1 | h1⟩
      · exact ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩
      · exact ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩

#print axioms has_fin
#print axioms segment_length_spec
#print axioms honored_window_spec
#print axioms acceptable_spec

end TcpEngineRefines
