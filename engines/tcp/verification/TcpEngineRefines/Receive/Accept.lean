import TcpEngineRefines.DecorateFlags
import TcpEngineRefines.Events.Recent

/-! # Segment acceptance (RFC 9293 section 3.10.7.4, table six)

The Receive fork's first reads, each against the spec's function of the
related TCB (`TcbRel`) and the segment's view (`segment`):

- `honored_window_spec`: `Tcb::honored_window` is `TcpSpec.honoredWindow`
  (RFC 7323 section 2.4, rule 1). Receive positions are the spec's plus
  `2^32`, so the right edge less RCV.NXT is the spec's difference.
- `segment_length_spec`: `segment_length` is `TcpSpec.segmentLength`
  (RFC 9293 section 3.4: the text, plus one for SYN, plus one for FIN),
  with a text of `2^33` octets or more counted by `longText`.
- `acceptable_spec`: both sides of the acceptability test, for an arrival
  of any length. The engine's answer is `true` exactly when
  `TcpSpec.acceptable` holds of the spec TCB and the segment, in all four
  cases of the table.

These reads take the relation's `Positions` (`Rel.positions`) for their
64-bit arithmetic: RCV.NXT is at least the spec's 0 (`base`: the engine
keeps it at or above `RECEIVE_BASE = 2^32`, so the lift is the spec's), it
stays below the work margin (`rcvHigh`: `Engine.Spent`'s receive clause),
and the honored window is below `2^32` (`window`). The arrival's text may
have any length the model admits.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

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

/-- A `usize` is below `2^64` (it has 32 or 64 bits). -/
theorem usize_lt64 (x : Usize) : x.val < 2 ^ 64 := by
  have h : x.val < 2 ^ UScalarTy.Usize.numBits := x.bv.isLt
  have e : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
  rcases System.Platform.numBits_eq with hn | hn <;> rw [e, hn] at h <;> omega

/-- `as u128` on a `usize` keeps its value. -/
theorem usize_wide (x : Usize) : (UScalar.cast .U128 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  have := usize_lt64 x
  exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)

/-- `Payload::wide_len` is the length of the payload's view, for every
payload whose parts' lengths are exact: the sum of two `usize`s fits a
`u128`. -/
theorem payload_wide_len_spec (W : World B S) (p : types.Payload B)
    (exact : PayloadExact W.view p) :
    ∃ n, types.Payload.wide_len W.asRef p = ok n ∧ n.val = (payload W.view p).length := by
  obtain ⟨h1, h2⟩ := exact
  unfold types.Payload.wide_len
  simp only [OctetsProofs.len_spec, lift, bind_ok]
  have a1 := usize_wide (OctetsProofs.length p.first)
  have a2 := usize_wide (OctetsProofs.length p.second)
  have b1 := usize_lt64 (OctetsProofs.length p.first)
  have b2 := usize_lt64 (OctetsProofs.length p.second)
  obtain ⟨n, hn, hnv⟩ := TableProofs.ok_of_spec
    (U128.add_spec (x := UScalar.cast .U128 (OctetsProofs.length p.first))
      (y := UScalar.cast .U128 (OctetsProofs.length p.second)) (by rw [a1, a2]; scalar_tac))
  refine ⟨n, hn, ?_⟩
  rw [hnv, a1, a2, h1, h2]
  simp [payload]

theorem bit_ok (b : Bool) :
    (if b then ok 1#u64 else ok 0#u64 : Result U64) = ok (if b then 1#u64 else 0#u64) := by
  cases b <;> rfl

theorem bit_val (b : Bool) : (if b then 1#u64 else 0#u64).val = if b then 1 else 0 := by
  cases b <;> rfl

theorem add_ok (x y : U64) (h : x.val + y.val < 2 ^ 64) :
    ∃ z, x + y = ok z ∧ z.val = x.val + y.val := by
  obtain ⟨z, hz, hv⟩ := TableProofs.ok_of_spec (U64.add_spec (x := x) (y := y) (by scalar_tac))
  exact ⟨z, hz, hv⟩

/-! ## The text length (`text_length`, `LONG`)

`text_length` counts a text of `2^33` octets or more as `2^33` plus its
length modulo `2^32` (`longText`). The receive tests read lengths only
through it. Every one of them answers for such a text as for its true
length, because a lifted position is within `2^31` of RCV.NXT and the
honored window is below `2^32` (`Positions`): the text then ends past the
honored right edge either way. The wire value of SEG.SEQ + SEG.LEN is kept
(`longText_mod`). -/

/-- The length `text_length` gives a text of `k` octets. -/
def longText (k : Nat) : Nat := if k < 2 ^ 33 then k else 2 ^ 33 + k % 2 ^ 32

theorem longText_short {k : Nat} (h : k < 2 ^ 33) : longText k = k := by
  unfold longText
  split <;> omega

theorem longText_long {k : Nat} (h : 2 ^ 33 ≤ k) :
    2 ^ 33 ≤ longText k ∧ longText k < 2 ^ 33 + 2 ^ 32 := by
  have := Nat.mod_lt k (show 0 < 2 ^ 32 by norm_num)
  simp only [longText, show ¬ k < 2 ^ 33 by omega, ↓reduceIte]
  omega

/-- A text is either counted exactly, or counted at `2^33` or more and is
at least that long. -/
theorem longText_cases (k : Nat) :
    longText k = k ∨ (2 ^ 33 ≤ k ∧ 2 ^ 33 ≤ longText k ∧ longText k < 2 ^ 33 + 2 ^ 32) := by
  by_cases h : k < 2 ^ 33
  · exact Or.inl (longText_short h)
  · exact Or.inr ⟨by omega, longText_long (by omega)⟩

theorem longText_lt (k : Nat) : longText k < 2 ^ 33 + 2 ^ 32 := by
  have := Nat.mod_lt k (show 0 < 2 ^ 32 by norm_num)
  unfold longText
  split <;> omega

/-- The segment length with the text counted by `longText`: the spec's, or
at least `2^33` (below `2^34`) for a segment at least that long. -/
theorem segmentLength_long (p : TcpSpec.Segment) :
    longText p.data.length + (if p.syn then 1 else 0) + (if p.fin then 1 else 0) =
        TcpSpec.segmentLength p ∨
      (2 ^ 33 ≤ longText p.data.length + (if p.syn then 1 else 0) + (if p.fin then 1 else 0) ∧
        longText p.data.length + (if p.syn then 1 else 0) + (if p.fin then 1 else 0) < 2 ^ 34 ∧
        2 ^ 33 ≤ TcpSpec.segmentLength p) := by
  unfold TcpSpec.segmentLength
  rcases longText_cases p.data.length with h | ⟨h1, h2, h3⟩
  · left; rw [h]
  · right; refine ⟨?_, ?_, ?_⟩ <;> split <;> split <;> omega

theorem longText_mod (k : Nat) : longText k % 2 ^ 32 = k % 2 ^ 32 := by
  unfold longText
  split
  · rfl
  · omega

theorem long_spec : rules.LONG = ok 8589934592#u64 := by
  unfold rules.LONG
  rfl

/-- `text_length` is `longText` of the payload's length. -/
theorem text_length_spec (W : World B S) (p : types.Segment B)
    (exact : PayloadExact W.view p.payload) :
    ∃ n, rules.text_length W.asRef p = ok n ∧ n.val = longText (payload W.view p.payload).length := by
  obtain ⟨n, hn, hnv⟩ := payload_wide_len_spec W p.payload exact
  unfold rules.text_length
  simp only [hn, lift, bind_ok, long_spec]
  have hL : (UScalar.cast .U128 8589934592#u64).val = 8589934592 := by
    rw [U64.cast_U128_val_eq]; rfl
  have narrow64 : ∀ x : U128, x.val < 2 ^ 64 → (UScalar.cast .U64 x).val = x.val := fun x h => by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)
  by_cases hs : (payload W.view p.payload).length < 2 ^ 33
  · have hlt : n < UScalar.cast .U128 8589934592#u64 := by
      show n.val < (UScalar.cast .U128 8589934592#u64).val
      rw [hL, hnv]; exact hs
    simp only [hlt, ↓reduceIte]
    exact ⟨_, rfl, by rw [narrow64 n (by omega), hnv, longText_short hs]⟩
  · have hge : ¬ n < UScalar.cast .U128 8589934592#u64 := by
      show ¬ n.val < (UScalar.cast .U128 8589934592#u64).val
      rw [hL, hnv]; exact hs
    simp only [hge, ↓reduceIte]
    have hm : (n &&& 4294967295#u128).val = n.val % 4294967296 := by
      have := Nat.and_two_pow_sub_one_eq_mod n.val 32
      norm_num at this
      simpa using this
    have hlo := Nat.mod_lt n.val (show 0 < 4294967296 by norm_num)
    have hc : (UScalar.cast .U64 (n &&& 4294967295#u128)).val = n.val % 4294967296 := by
      rw [narrow64 _ (by rw [hm]; omega), hm]
    obtain ⟨z, hz, hzv⟩ := add_ok 8589934592#u64 (UScalar.cast .U64 (n &&& 4294967295#u128))
      (by rw [hc]; have : (8589934592#u64 : U64).val = 8589934592 := rfl
          omega)
    refine ⟨z, hz, ?_⟩
    rw [hzv, hc, hnv]
    simp only [longText, hs, ↓reduceIte]
    rfl

/-- RFC 9293 section 3.4 (`TcpSpec.segmentLength`): the text, then one for
SYN and one for FIN, with the text counted by `longText`. The count is
`TcpSpec.segmentLength` itself for every text below `2^33` octets
(`segment_length_exact`). -/
theorem segment_length_spec (W : World B S) (p : types.Segment B)
    (exact : PayloadExact W.view p.payload) :
    ∃ n, rules.segment_length W.asRef p = ok n ∧
      n.val = longText (segment W.view p).data.length +
        (if (segment W.view p).syn then 1 else 0) + (if (segment W.view p).fin then 1 else 0) := by
  obtain ⟨n, hn, hnv⟩ := text_length_spec W p exact
  have hb : n.val < 2 ^ 33 + 2 ^ 32 := by rw [hnv]; exact longText_lt _
  obtain ⟨z1, hz1, hz1v⟩ := add_ok n (if p.flags.val.testBit 1 then 1#u64 else 0#u64)
    (by rw [bit_val]; split <;> omega)
  obtain ⟨z2, hz2, hz2v⟩ := add_ok z1 (if p.flags.val.testBit 0 then 1#u64 else 0#u64)
    (by rw [hz1v, bit_val, bit_val]; split <;> split <;> omega)
  refine ⟨z2, ?_, ?_⟩
  · unfold rules.segment_length
    simp only [has_syn, has_fin, bind_ok, bit_ok, hn, hz1, hz2]
  · rw [hz2v, hz1v, bit_val, bit_val, hnv]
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

/-- RFC 9293 section 3.10.7.4, table six, both sides: `acceptable` returns
`true` exactly when the spec's `acceptable` holds, and `false` exactly when
it fails. -/
theorem acceptable_spec (W : World B S)
    (s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) {t : TcpSpec.Tcb}
    (r : TcbRel s.tcb t) (bd : Positions t) (p : types.Segment B)
    (exact : PayloadExact W.view p.payload) :
    ∃ b, rules.Tcp.acceptable W.asRef W.asMut W.clone W.services s p = ok b ∧
      (b = true ↔ TcpSpec.acceptable t (segment W.view p)) := by
  have hrn := r.rcvNext
  unfold rpos at hrn
  have b1 := bd.base
  have b2 := bd.rcvHigh
  have b3 := bd.window
  obtain ⟨pos, hpos, hposv⟩ := rcv_lift_rpos_spec W s r ⟨bd.base, bd.rcvHigh⟩ p.seq
  unfold rpos at hposv
  obtain ⟨w, hw, hwv⟩ := honored_window_spec r
  obtain ⟨n, hn, hnv⟩ := segment_length_spec W p exact
  have range := TcpSpec.liftSeq_range t.rcvNext (seq p.seq)
  -- The engine's count is the spec's, or both are at least `2^33`.
  have hcase := segmentLength_long (segment W.view p)
  rw [← hnv] at hcase
  have hseg : (segment W.view p).seq = seq p.seq := rfl
  have edge : s.tcb.rcv_next.val + w.val < 2 ^ 64 := by omega
  unfold rules.Tcp.acceptable
  simp only [hpos, hw, hn, bind_ok]
  unfold TcpSpec.acceptable TcpSpec.inWindow
  simp only [hseg]
  by_cases hn0 : n = 0#u64
  · have hl : TcpSpec.segmentLength (segment W.view p) = 0 := by
      have : n.val = 0 := by rw [hn0]; rfl
      omega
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
  · have hnz : n.val ≠ 0 := by
      intro e; apply hn0; apply UScalar.eq_of_val_eq; rw [e]; rfl
    have hl : TcpSpec.segmentLength (segment W.view p) ≠ 0 := by omega
    simp only [hn0, ↓reduceIte, hl]
    rw [in_window_ok _ _ _ edge]
    have hnb : n.val < 2 ^ 34 := by
      have := longText_lt (segment W.view p).data.length
      rw [hnv]; split <;> split <;> omega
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
#print axioms text_length_spec
#print axioms segment_length_spec
#print axioms honored_window_spec
#print axioms acceptable_spec

end TcpEngineRefines
