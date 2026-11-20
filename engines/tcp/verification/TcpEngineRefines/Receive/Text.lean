import TcpEngineRefines.Receive.Window

/-! # The positions a segment's text may fill (`text_bounds`)

RFC 9293 section 3.10.7.4, steps six to eight. `retain_text`,
`append_text` and `receive_text` all start from `text_bounds`: the
position of the segment's first octet (after a SYN, which takes one), and
the range `[low, high)` of positions it may fill: at or above RCV.NXT,
below the honored right edge (RFC 7323 section 2.4, rule 1) and below a
held FIN; and how many new octets the reassembly capacity still admits
(SHLD-31). `TcpSpec.retainText` reads the same four things octet by octet
(`inWindow`, `heldFin`, `receiveCapacity - ready.length` against
`held.length`). `text_bounds_spec` states each against the spec TCB:

- `first` is `segStart t p` (the lifted sequence number, plus one for
  SYN) on the receive side (plus `2^32`);
- `low` is the larger of it and RCV.NXT;
- `high` is the smallest of the text's end, the honored right edge, and
  the held FIN;
- `budget` is `receiveCapacity - ready.length - held.length`.

`heldList_length` gives the engine's held count as the held list's length:
the count is over every slot, and the slots of the ready text hold no bit.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open fictionet_engine_tcp

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-! ## The held count is the held list's length -/

theorem heldFrom_length (n : Nat) (l : List U64) (bytes : List U8) :
    ∀ k base, (heldFrom n l bytes base k).length =
      ∑ i ∈ Finset.range k, (bitOf l ((base + i) % n)).toNat := by
  intro k
  induction k with
  | zero => intro base; simp [heldFrom]
  | succ k ih =>
    intro base
    rw [Finset.sum_range_succ', heldFrom.eq_2]
    have e : ∑ i ∈ Finset.range k, (bitOf l ((base + (i + 1)) % n)).toNat =
        ∑ i ∈ Finset.range k, (bitOf l ((base + 1 + i) % n)).toNat :=
      Finset.sum_congr rfl (fun i _ => by rw [show base + (i + 1) = base + 1 + i by omega])
    rw [e, ← ih (base + 1), Nat.add_zero]
    by_cases hb : bitOf l (base % n) = true
    · simp only [Nat.add_zero, hb, ↓reduceIte, List.length_cons, Bool.toNat_true]
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      simp [Bool.eq_false_iff.mpr hb]

theorem heldList_length {N WORDS : Usize} (w : receive.Window N WORDS) (sh : Shape w) :
    (heldList w).length = w.held_count.val := by
  have hle := sh.ready_le
  rw [sh.count, heldList, heldFrom_length, heldBits]
  have hN : 0 < N.val := by have := sh.words; have := sh.some_words; omega
  rw [← sum_rotate N.val (fun s => (bitOf w.held.val s).toNat) w.start.val,
    Finset.sum_Ico_eq_sum_range, show w.start.val + N.val - w.start.val = w.ready.val + (N.val - w.ready.val) by
      omega, Finset.sum_range_add]
  have zero : ∑ i ∈ Finset.range w.ready.val, (bitOf w.held.val ((w.start.val + i) % N.val)).toNat = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp only [Finset.mem_range] at hi
    rw [sh.ready_clear _ (by omega) (by omega)]
    rfl
  rw [zero, Nat.zero_add]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.add_assoc]

/-! ## `text_bounds` -/

/-- RFC 9293 section 3.10.7.4: the spec position of a segment's first
octet; a SYN takes the position before it. -/
def segStart (t : TcpSpec.Tcb) (p : TcpSpec.Segment) : Int :=
  TcpSpec.liftSeq t.rcvNext p.seq + (if p.syn then 1 else 0)

/-- The end of the range a segment's text may fill: the text's end, the
honored right edge, and a held FIN, whichever is first. -/
def textHigh (t : TcpSpec.Tcb) (p : TcpSpec.Segment) : Int :=
  let m := min (segStart t p + p.data.length) (t.rcvNext + TcpSpec.honoredWindow t)
  match t.heldFin with
  | none => m
  | some f => min m f

/-- RFC 9293 section 3.10.7.4 and SHLD-31: `text_bounds` against the spec
TCB, on the receive side (positions plus `2^32`). -/
theorem text_bounds_spec (W : World B S)
    (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) {t : TcpSpec.Tcb}
    (b : Body W s t) (bd : Positions t) (p : types.Segment B)
    (exact : PayloadExact W.view p.payload) :
    ∃ first low high budget,
      rules.TcpConnection.text_bounds W.asRef W.asMut W.clone W.services s p = ok (first, low, high, budget) ∧
      (first.val : Int) = segStart t (segment W.view p) + 2 ^ 32 ∧
      (low.val : Int) = max (segStart t (segment W.view p)) t.rcvNext + 2 ^ 32 ∧
      (high.val : Int) = textHigh t (segment W.view p) + 2 ^ 32 ∧
      budget.val = t.receiveCapacity - t.ready.length - t.held.length := by
  have r := b.tcb
  have hrn := r.rcvNext
  unfold rpos at hrn
  have b1 := bd.base
  have b2 := bd.rcvHigh
  have b3 := bd.window
  obtain ⟨pos, hpos, hposv⟩ := rcv_lift_rpos_spec W s r ⟨bd.base, bd.rcvHigh⟩ p.seq
  unfold rpos at hposv
  have range := TcpSpec.liftSeq_range t.rcvNext (seq p.seq)
  obtain ⟨n, hn, hnv⟩ := text_length_spec W p exact
  have hcase := longText_cases (payload W.view p.payload).length
  have hnlt := longText_lt (payload W.view p.payload).length
  obtain ⟨first, hf, hfv⟩ := add_ok pos (if p.flags.val.testBit 1 then 1#u64 else 0#u64)
    (by rw [bit_val]; split <;> omega)
  obtain ⟨i2, hi2, hi2v⟩ := add_ok first n (by rw [hfv, hnv, bit_val]; split <;> omega)
  obtain ⟨w, hw, hwv⟩ := honored_window_spec r
  obtain ⟨i4, hi4, hi4v⟩ := add_ok s.tcb.rcv_next w (by omega)
  obtain ⟨high, hh, hhv⟩ := TableProofs.ok_of_spec (min64_spec i2 i4)
  obtain ⟨low, hl, hlv⟩ := TableProofs.ok_of_spec (max64_spec first s.tcb.rcv_next)
  obtain ⟨cap, hcap, hcapv⟩ := TableProofs.ok_of_spec (sub0_spec s.tcb.receive_capacity s.window.ready)
  obtain ⟨bud, hbud, hbudv⟩ := TableProofs.ok_of_spec (sub0_spec cap s.window.held_count)
  have hready : t.ready.length = s.window.ready.val := by
    rw [← b.window.ready]; simp [readyList]
  have hheld : t.held.length = s.window.held_count.val := by
    rw [b.window.held.length_eq, heldList_length _ b.window.shape]
  have hsyn : (segment W.view p).syn = p.flags.val.testBit 1 := rfl
  have hseq : (segment W.view p).seq = seq p.seq := rfl
  have hstart : (first.val : Int) = segStart t (segment W.view p) + 2 ^ 32 := by
    rw [hfv, bit_val]
    unfold segStart
    rw [hsyn, hseq]
    cases p.flags.val.testBit 1 <;> simp <;> omega
  have hlen : (segment W.view p).data.length = (payload W.view p.payload).length := rfl
  have hsr : t.rcvNext - 2147483648 ≤ segStart t (segment W.view p) := by
    unfold segStart; rw [hseq]; split <;> omega
  have hfin := r.heldFin
  cases hhf : s.tcb.held_fin with
  | none =>
    have tf : t.heldFin = none := by
      cases e : t.heldFin with
      | none => rfl
      | some f => obtain ⟨x, hx, -⟩ := (hfin f).mp e; rw [hhf] at hx; cases hx
    refine ⟨first, low, high, bud, ?_, hstart, ?_, ?_, ?_⟩
    · unfold rules.TcpConnection.text_bounds
      simp only [has_syn, bind_ok, bit_ok, hpos, hf, hn, hi2, hw, hi4, hh, hhf, hl,
        receive.Window.impl.ready, receive.Window.impl.held, hcap, hbud]
    · rw [hlv]; push_cast; omega
    · rw [hhv, hi2v, hi4v, hnv, hwv]
      unfold textHigh
      rw [tf, hlen]
      push_cast
      omega
    · rw [hbudv, hcapv, r.receiveCapacity, hready, hheld]
  | some f =>
    obtain ⟨hi, hhi, hhiv⟩ := TableProofs.ok_of_spec (min64_spec high f)
    have tf : t.heldFin = some ((f.val : Int) - 2 ^ 32) := by
      cases e : t.heldFin with
      | none =>
        have := (hfin ((f.val : Int) - 2 ^ 32)).mpr ⟨f, hhf, by unfold rpos; ring⟩
        rw [e] at this; cases this
      | some g =>
        obtain ⟨x, hx, hxv⟩ := (hfin g).mp e
        rw [hhf] at hx; cases hx
        unfold rpos at hxv
        congr 1; omega
    refine ⟨first, low, hi, bud, ?_, hstart, ?_, ?_, ?_⟩
    · unfold rules.TcpConnection.text_bounds
      simp only [has_syn, bind_ok, bit_ok, hpos, hf, hn, hi2, hw, hi4, hh, hhf, hhi, hl,
        receive.Window.impl.ready, receive.Window.impl.held, hcap, hbud]
    · rw [hlv]; push_cast; omega
    · rw [hhiv, hhv, hi2v, hi4v, hnv, hwv]
      unfold textHigh
      rw [tf, hlen]
      push_cast
      omega
    · rw [hbudv, hcapv, r.receiveCapacity, hready, hheld]

#print axioms heldList_length
#print axioms text_bounds_spec

end TcpEngineRefines
