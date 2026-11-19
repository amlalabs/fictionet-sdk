import TcpEngineRefines.Receive.TextDrain
import TcpEngineRefines.Receive.MidRecv

/-! # `receive_text` against `TcpSpec.receiveText`

RFC 9293 section 3.10.7.4, steps six and seven, both sides, in the
middle-of-event shape (`Mid -> Mid`). `receive_text` keeps the segment's
text and takes the contiguous part from RCV.NXT (`text_fast` or
`text_general`, which end in `TextAfter`), then moves RCV.NXT, RCV.WND and
the ACK counters, arms the SACK trigger, and answers how soon to
acknowledge (RFC 5681 section 4.2, RFC 9293 section 3.8.6.3).
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open fictionet_engine_tcp

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-- RFC 9293 section 3.8.6.3: an engine ACK need as the spec's. -/
def ackNeed : rules.AckNeed → TcpSpec.AckNeed
  | .None => .none
  | .Delayable => .delayable
  | .Immediate => .immediate

/-- `control::readable` is `TcpSpec.readable`. -/
theorem readable_state (x : types.State) :
    control.readable x = ok (TcpSpec.readable (state x)) := by
  cases x <;> rfl

/-- A translated four-way tuple bind on a known result. -/
theorem bind_quad_ok {α β γ δ ε : Type} {m : Result (α × β × γ × δ)} {a : α} {b : β} {c : γ}
    {d : δ} (h : m = ok (a, b, c, d)) (f : α → β → γ → δ → Result ε) :
    (do let (x, y, z, v) ← m; f x y z v) = f a b c d := by
  rw [h, bind_ok]; rfl

/-- A translated pair bind whose result meets `P`, followed by a step that
answers for every such pair. -/
theorem exists_pair_bind {α β γ δ : Type} {m : Result (α × β)} {f : α → β → Result (γ × δ)}
    (P : α → β → Prop) {R : γ → δ → Prop} (h : ∃ a b, m = ok (a, b) ∧ P a b)
    (k : ∀ a b, P a b → ∃ c d, f a b = ok (c, d) ∧ R c d) :
    ∃ c d, (do let (x, y) ← m; f x y) = ok (c, d) ∧ R c d := by
  obtain ⟨a, b, hm, hp⟩ := h
  obtain ⟨c, d, hf, hr⟩ := k a b hp
  exact ⟨c, d, by rw [bind_pair_ok hm, hf], hr⟩

/-- `receiveText`'s TCB once the text step has run. -/
def textTcb (t : TcpSpec.Tcb) (seg : TcpSpec.Segment) : TcpSpec.Tcb :=
  { t with
    held := (textDrain t seg).2.2, ready := t.ready ++ (textDrain t seg).1,
    rcvNext := (textDrain t seg).2.1,
    rcvWindow := t.rcvWindow - (textDrain t seg).1.length,
    unackedBytes := t.unackedBytes + (textDrain t seg).1.length,
    unackedSegments := t.unackedSegments +
      if t.localMss ≤ seg.data.length ∧ t.unackedSegments < 2 then 1 else 0,
    sackTrigger := if (textDrain t seg).1.isEmpty then some (segStart t seg) else none }

/-- `receiveText`'s ACK need once the text step has run. -/
def textNeed (t : TcpSpec.Tcb) (seg : TcpSpec.Segment) : TcpSpec.AckNeed :=
  if segStart t seg ≠ t.rcvNext ∨ ¬t.held.isEmpty ∨ ¬(textDrain t seg).2.2.isEmpty then .immediate
  else if 2 * t.localMss ≤ (textTcb t seg).unackedBytes ∨ 2 ≤ (textTcb t seg).unackedSegments
  then .immediate else .delayable

/-- `receiveText` on readable state, a segment with text and an open
window, is the text step. -/
theorem receiveText_text (t : TcpSpec.Tcb) (seg : TcpSpec.Segment)
    (hrd : TcpSpec.readable t.state = true) (hem : seg.data.isEmpty = false)
    (hz : TcpSpec.honoredWindow t ≠ 0) :
    TcpSpec.receiveText t seg = (textTcb t seg, textNeed t seg) := by
  unfold TcpSpec.receiveText
  simp only [hrd, hem, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hz]
  rfl

/-- RFC 9293 section 3.10.7.4, steps six and seven (`TcpSpec.receiveText`),
both sides: `receive_text` returns normally, its ACK need is the spec's,
and the engine after it is the spec TCB after it, ready text, RCV.NXT and
held text included, for every segment. Premises beyond `Mid`: the
relation's `Positions`; the spec's `Tcb.WindowWf` (part of `Tcb.Wf`, kept
by every step: `run_wf`); the readable states before the peer's FIN
(`opened`, the spec invariant `TcpSpec.Ready.opened`); word bounds on the
ACK byte count and the MSS (from `TcpSpec.Ready.counts`); and the segment's slices
formed (decision 7). -/
theorem receive_text_mid (W : World B S)
    {s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {rel fx : List TcpSpec.Effect} (mid : Mid W s a t rel fx)
    (pos : Positions t) (wf : t.WindowWf)
    (opened : TcpSpec.readable t.state = true → t.peerFin = false)
    (counts : t.unackedBytes < 2 ^ 62 ∧ t.localMss < 2 ^ 62)
    (p : types.Segment B) (f1 : Formed W.view p.payload.first) (f2 : Formed W.view p.payload.second)
    (exact : PayloadExact W.view p.payload) :
    ∃ need s', rules.Tcp.receive_text W.asRef W.asMut W.clone W.services s p = ok (need, s') ∧
      ackNeed need = (TcpSpec.receiveText t (segment W.view p)).2 ∧
      Mid W s' a (TcpSpec.receiveText t (segment W.view p)).1 rel fx := by
  have b := mid.body
  have r := b.tcb
  have wv := b.window
  set seg := segment W.view p with hseg
  have hdata : seg.data = payload W.view p.payload := rfl
  unfold rules.Tcp.receive_text
  rw [readable_state, r.state, payload_empty_spec W p.payload exact]
  simp only [bind_ok]
  cases hrd : TcpSpec.readable t.state
  · simp only [Bool.false_eq_true, not_false_eq_true, decide_true, Bool.true_or, ↓reduceIte]
    have e : TcpSpec.receiveText t seg = (t, .none) := by
      simp [TcpSpec.receiveText, hrd]
    exact ⟨_, _, rfl, by rw [e]; rfl, by rw [e]; exact mid⟩
  cases hem : (payload W.view p.payload).isEmpty
  case true =>
    simp only [not_true_eq_false, decide_false, Bool.or_true, ↓reduceIte]
    have e : TcpSpec.receiveText t seg = (t, .none) := by
      simp [TcpSpec.receiveText, hrd, hdata, hem]
    exact ⟨_, _, rfl, by rw [e]; rfl, by rw [e]; exact mid⟩
  simp only [not_true_eq_false, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨hw, hhw, hhwv⟩ := honored_window_spec r
  rw [hhw, bind_ok]
  by_cases hz : TcpSpec.honoredWindow t = 0
  · have : hw = 0#u64 := by scalar_tac
    simp only [this, ↓reduceIte]
    have e : TcpSpec.receiveText t seg = (t, .immediate) := by
      simp [TcpSpec.receiveText, hrd, hdata, hem, hz]
    exact ⟨_, _, rfl, by rw [e]; rfl, by rw [e]; exact mid⟩
  have hz' : ¬ hw = 0#u64 := fun h => hz (by rw [← hhwv, h]; rfl)
  simp only [hz', ↓reduceIte, receive.Window.impl.held, bind_ok]
  have pf := opened hrd
  obtain ⟨first, low, high, budget, htb, hfv, hlv, hhv, hbv⟩ := text_bounds_spec W s b pos p exact
  rw [bind_quad_ok htb]
  rw [← hseg] at hfv hlv hhv
  rw [receiveText_text t seg hrd (by rw [hdata]; exact hem) hz]
  have hrn : (s.tcb.rcv_next.val : Int) = t.rcvNext + 2 ^ 32 := r.rcvNext
  refine exists_pair_bind (fun s1 d => ∃ w', s1 = { s with window := w' } ∧ TextAfter w' t seg d)
    ?_ ?_
  · by_cases hc : (decide ¬s.window.held_count > 0#u64 && decide (low = s.tcb.rcv_next)) = true
    · simp only [hc, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨hc0, hcl⟩ := hc
      have h0 : s.window.held_count.val = 0 := by scalar_tac
      obtain ⟨c, w', happ, after⟩ := text_fast W s b pf p f1 f2 first low high budget hfv hlv hhv hbv
        h0 (by rw [hcl])
      rw [bind_pair_ok happ]
      exact ⟨_, _, rfl, w', rfl, after⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨c, w', hgen, after⟩ := text_general W s b pos wf pf p f1 f2 first low high budget hfv
        hlv hhv hbv
      simp only [receive.Window.impl.held, bind_ok] at hgen
      exact ⟨_, _, hgen, w', rfl, after⟩
  rintro s1 d ⟨w', rfl, after⟩
  dsimp only
  -- The octets taken: their count, and its bound.
  set L := (textDrain t seg).1.length with hL
  have hd : d.val = L := after.count
  have hlen : t.ready.length + L = w'.ready.val := by
    have := congrArg List.length after.ready
    simp only [readyList, List.length_map, List.length_range, List.length_append] at this
    omega
  have hrecv := mid.frame.recv
  have hw'r := after.shape.ready_le
  have hda : (textDrain t seg).2.1 = t.rcvNext + L := TcpSpec.drain_after _ _ _
  have hrh := pos.rcvHigh
  have hub := r.unackedBytes
  have hus := r.unackedSegments
  have hrw := r.rcvWindow
  have hmss := r.localMss
  obtain ⟨cnt1, cnt3⟩ := counts
  obtain ⟨i2, hi2, hi2v⟩ := add_ok s.tcb.rcv_next d (by omega)
  obtain ⟨i3, hi3, hi3v⟩ := TableProofs.ok_of_spec (sub0_spec s.tcb.rcv_window d)
  obtain ⟨i4, hi4, hi4v⟩ := add_ok s.tcb.unacked_bytes d (by omega)
  obtain ⟨n, hn, hnv⟩ := payload_wide_len_spec W p.payload exact
  simp only [hi2, hi3, hi4, hn, bind_ok, lift]
  -- The full-sized segment count, stopped at 2 (RFC 5681 section 4.2, RFC
  -- 9293 section 3.8.6.3).
  obtain ⟨i7, hi7, hi7v⟩ : ∃ i7 : U64,
      (if (UScalar.cast .U128 s.tcb.local_mss <= n) && (s.tcb.unacked_segments < 2#u64)
        then s.tcb.unacked_segments + 1#u64
        else ok s.tcb.unacked_segments) = ok i7 ∧
      i7.val = t.unackedSegments +
        (if t.localMss ≤ seg.data.length ∧ t.unackedSegments < 2 then 1 else 0) := by
    have hnw : n.val = seg.data.length := by rw [hnv]; rfl
    have hc : ((UScalar.cast .U128 s.tcb.local_mss <= n) && (s.tcb.unacked_segments < 2#u64)) =
        decide (t.localMss ≤ seg.data.length ∧ t.unackedSegments < 2) := by
      have g1 : UScalar.cast .U128 s.tcb.local_mss ≤ n ↔ s.tcb.local_mss.val ≤ n.val := by
        show (UScalar.cast .U128 s.tcb.local_mss).val ≤ n.val ↔ _
        rw [U64.cast_U128_val_eq]
      have g2 : s.tcb.unacked_segments < 2#u64 ↔ s.tcb.unacked_segments.val < 2 := by
        scalar_tac
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq, g1, g2, hnw, hmss, hus]
    rw [hc]
    by_cases hm : t.localMss ≤ seg.data.length ∧ t.unackedSegments < 2
    · obtain ⟨i7, hi7, hi7v⟩ := add_ok s.tcb.unacked_segments 1#u64 (by
        have : (1#u64 : U64).val = 1 := rfl
        omega)
      refine ⟨i7, by rw [decide_eq_true hm]; exact hi7, ?_⟩
      rw [hi7v, hus]; simp only [hm, and_self, ↓reduceIte]; rfl
    · refine ⟨s.tcb.unacked_segments, by rw [decide_eq_false hm]; rfl, ?_⟩
      rw [hus]; simp only [hm, ↓reduceIte, Nat.add_zero]
  simp only [hi7, bind_ok]
  -- The SACK trigger (RFC 2018 section 4): the segment's start when it
  -- added nothing to the ready text.
  obtain ⟨o, ho, hov⟩ : ∃ o : Option U64,
      (if d = 0#u64 then ok (some first) else ok none) = ok o ∧
      ∀ q, (textTcb t seg).sackTrigger = some q ↔ ∃ x, o = some x ∧ rpos x q := by
    by_cases hd0 : d = 0#u64
    · have hL0 : (textDrain t seg).1.isEmpty = true := by
        have : L = 0 := by rw [← hd, hd0]; rfl
        rw [List.isEmpty_iff, ← List.length_eq_zero_iff]; exact this
      refine ⟨some first, by simp only [hd0, ↓reduceIte], fun q => ?_⟩
      simp only [textTcb, hL0, ↓reduceIte, Option.some.injEq, exists_eq_left', rpos]
      constructor <;> intro h <;> omega
    · have hL0 : (textDrain t seg).1.isEmpty = false := by
        have : L ≠ 0 := by
          intro e; apply hd0; apply UScalar.eq_of_val_eq; rw [hd, e]; rfl
        rw [Bool.eq_false_iff, ne_eq, List.isEmpty_iff, ← List.length_eq_zero_iff]; exact this
      refine ⟨none, by simp only [hd0, ↓reduceIte], fun q => ?_⟩
      simp [textTcb, hL0]
  simp only [ho, bind_ok]
  -- The relation after the text step.
  set TC : control.Tcb := { s.tcb with rcv_next := i2, rcv_window := i3, unacked_bytes := i4, unacked_segments := i7, sack_trigger := o } with hTC
  have rt : TcbRel TC (textTcb t seg) :=
    { r with
      rcvNext := by show (i2.val : Int) = (textDrain t seg).2.1 + 2 ^ 32; rw [hda, hi2v, hd]; push_cast; omega
      rcvWindow := by show i3.val = t.rcvWindow - L; rw [hi3v, hrw, hd]
      unackedBytes := by show i4.val = t.unackedBytes + L; rw [hi4v, hub, hd]
      unackedSegments := hi7v
      sackTrigger := hov }
  have wt : WindowView w' (textTcb t seg) :=
    { shape := after.shape
      runs := after.runs
      next := by
        show nextPos w' + (if t.peerFin then 1 else 0) = (textDrain t seg).2.1
        rw [pf, after.next]; simp
      ready := after.ready
      held := after.held }
  have kt : KeepsRecv t (textTcb t seg) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hmid := mid_recv mid rt wt kt (SendShape.keepRecv kt rfl)
  -- The ACK need (RFC 9293 section 3.8.6.3, RFC 5681 section 4.2).
  have hheld : t.held.length = s.window.held_count.val := by
    rw [wv.held.length_eq, heldList_length _ wv.shape]
  have hrest : (textDrain t seg).2.2.length = w'.held_count.val := by
    rw [after.held.length_eq, heldList_length _ after.shape]
  have e1 : (first != s.tcb.rcv_next || decide (s.window.held_count > 0#u64) ||
      decide (w'.held_count > 0#u64)) =
      decide (segStart t seg ≠ t.rcvNext ∨ ¬t.held.isEmpty = true ∨
        ¬(textDrain t seg).2.2.isEmpty = true) := by
    have q1 : first = s.tcb.rcv_next ↔ segStart t seg = t.rcvNext := by
      constructor
      · intro h; rw [h] at hfv; omega
      · intro h; apply UScalar.eq_of_val_eq; omega
    have q2 : s.window.held_count > 0#u64 ↔ ¬t.held.isEmpty = true := by
      have g : s.window.held_count > 0#u64 ↔ 0 < s.window.held_count.val := by scalar_tac
      rw [g, List.isEmpty_iff, ← List.length_eq_zero_iff, hheld]; omega
    have q3 : w'.held_count > 0#u64 ↔ ¬(textDrain t seg).2.2.isEmpty = true := by
      have g : w'.held_count > 0#u64 ↔ 0 < w'.held_count.val := by scalar_tac
      rw [g, List.isEmpty_iff, ← List.length_eq_zero_iff, hrest]; omega
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, q1, q2, q3, or_assoc]
  rw [e1]
  unfold textNeed
  by_cases s1 : segStart t seg ≠ t.rcvNext ∨ ¬t.held.isEmpty = true ∨
      ¬(textDrain t seg).2.2.isEmpty = true
  · simp only [s1, decide_true, ↓reduceIte]
    exact ⟨_, _, rfl, rfl, hmid⟩
  · simp only [s1, decide_false, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨i9, hi9, hi9v⟩ := TableProofs.ok_of_spec (U64.mul_spec (x := 2#u64) (y := s.tcb.local_mss)
      (by have : (2#u64 : U64).val = 2 := rfl; scalar_tac))
    simp only [hi9, bind_ok]
    have e2 : (decide (i9 ≤ i4) || decide (2#u64 ≤ i7)) =
        decide (2 * t.localMss ≤ (textTcb t seg).unackedBytes ∨
          2 ≤ (textTcb t seg).unackedSegments) := by
      have two : (2#u64 : U64).val = 2 := rfl
      have g1 : i9 ≤ i4 ↔ i9.val ≤ i4.val := by scalar_tac
      have g2 : 2#u64 ≤ i7 ↔ 2 ≤ i7.val := by scalar_tac
      rw [Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, decide_eq_true_eq, g1, g2]
      show _ ↔ 2 * t.localMss ≤ t.unackedBytes + L ∨ _
      rw [hi9v, two, hi4v, hub, hd, hmss, hi7v]
      rfl
    rw [e2]
    by_cases s2 : 2 * t.localMss ≤ (textTcb t seg).unackedBytes ∨ 2 ≤ (textTcb t seg).unackedSegments
    · simp only [s2, decide_true, ↓reduceIte]
      exact ⟨_, _, rfl, rfl, hmid⟩
    · simp only [s2, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, _, rfl, rfl, hmid⟩

#print axioms receiveText_text
#print axioms receive_text_mid

end TcpEngineRefines
