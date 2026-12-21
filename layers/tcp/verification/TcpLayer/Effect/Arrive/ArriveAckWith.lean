import FictionetLayerTcp
import Library
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Conn.InvalidAckPaced
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Lemmas.Acceptable

/-! # `Conn::arrive_ack_with`, the one place proofs read it

The fifth check of SEGMENT ARRIVES (RFC 9293 section 3.10.7.4), up to the
per-state steps. SEG.ACK is lifted to the position nearest SND.UNA. An ACK
outside the range `[ackLow, SND.MAX]` (RFC 5961 section 5.2) is answered with
an ACK and the segment dropped. In SYN-RECEIVED an ACK in range that does not
advance past SND.UNA is answered with `<SEQ=SEG.ACK><CTL=RST>`. Otherwise the
ACK of our SYN is taken first (`ack_of_syn`) when our SYN is still
unacknowledged and the ACK covers it, and `accept_ack` does the rest.

`arrive_ack_with_effect` states a run as `ArriveAckWithRun`, one constructor
per outcome; it is the only proof that unfolds `arrive.Conn.arrive_ack_with`.
`ackLow` is the range's low edge, and `ackLow_le_una` says it is never past
SND.UNA. `arrive_ack_with_accept_due` and `arrive_ack_with_accept_kept` are the accepted path as
equations over the whole result, failures included, one per case of `AckOfSynDue`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerAcceptable (sub0_spec ok_of_spec)
open Library (bind_ok_inv)

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

private local instance : DecidableEq conn.State := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (fun h => by cases h)

/-- The low edge of the ACK range: SND.UNA - MAX.SND.WND, at 0 at the least (RFC 5961
section 5.2); once our SYN is acknowledged (SND.UNA > ISS) never below ISS + 1, the first octet
after the SYN: nothing below it was sent (Linux `tcp_ack`). -/
def ackLow (x : conn.Conn B E) : Nat :=
  if x.incarnation.send.iss.val < x.incarnation.send.una.val then
    max (x.incarnation.send.una.val - x.incarnation.send.max_window.val)
      (x.incarnation.send.iss.val + 1)
  else x.incarnation.send.una.val - x.incarnation.send.max_window.val

/-- The low edge is never past SND.UNA. -/
theorem ackLow_le_una (x : conn.Conn B E) : ackLow x ≤ x.incarnation.send.una.val := by
  unfold ackLow; split <;> omega

/-- With our SYN not yet acknowledged the low edge is SND.UNA - MAX.SND.WND. -/
theorem ackLow_of_unacked (x : conn.Conn B E)
    (unacked : ¬ x.incarnation.send.iss.val < x.incarnation.send.una.val) :
    ackLow x = x.incarnation.send.una.val - x.incarnation.send.max_window.val := by
  unfold ackLow; simp only [unacked, ↓reduceIte]

/-- With our SYN acknowledged the low edge is the larger of SND.UNA - MAX.SND.WND and ISS + 1. -/
theorem ackLow_of_acked (x : conn.Conn B E)
    (acked : x.incarnation.send.iss.val < x.incarnation.send.una.val) :
    ackLow x = max (x.incarnation.send.una.val - x.incarnation.send.max_window.val)
      (x.incarnation.send.iss.val + 1) := by
  unfold ackLow; simp only [acked, ↓reduceIte]

/-- The low edge is at or past SND.UNA - MAX.SND.WND (RFC 5961 section 5.2). -/
theorem window_low_le_ackLow (x : conn.Conn B E) :
    x.incarnation.send.una.val - x.incarnation.send.max_window.val ≤ ackLow x := by
  unfold ackLow; split <;> omega

/-- The lifted ACK lies in the range `[ackLow, SND.MAX]`. -/
structure AckInside (x : conn.Conn B E) (ack : U64) : Prop where
  /-- At or past the low edge. -/
  low : ackLow x ≤ ack.val
  /-- At or before SND.MAX. -/
  high : ack.val ≤ x.incarnation.send.max.val

/-- An ACK at or past SND.UNA and at or before SND.MAX is in range. -/
theorem AckInside.of_una_le {x : conn.Conn B E} {ack : U64}
    (from_una : x.incarnation.send.una.val ≤ ack.val) (to_max : ack.val ≤ x.incarnation.send.max.val) :
    AckInside x ack :=
  ⟨Nat.le_trans (ackLow_le_una x) from_una, to_max⟩

/-- An ACK in range is at or past SND.UNA - MAX.SND.WND. -/
theorem AckInside.window_low {x : conn.Conn B E} {ack : U64} (inside : AckInside x ack) :
    x.incarnation.send.una.val - x.incarnation.send.max_window.val ≤ ack.val :=
  Nat.le_trans (window_low_le_ackLow x) inside.low

/-- An ACK in range lies in `[SND.UNA - MAX.SND.WND, SND.MAX]`, the range of RFC 5961
section 5.2. -/
theorem AckInside.window_range {x : conn.Conn B E} {ack : U64} (inside : AckInside x ack) :
    x.incarnation.send.una.val - x.incarnation.send.max_window.val ≤ ack.val ∧
      ack.val ≤ x.incarnation.send.max.val :=
  ⟨inside.window_low, inside.high⟩

/-- With our SYN not yet acknowledged (SND.UNA = ISS), an ACK in
`[SND.UNA - MAX.SND.WND, SND.MAX]` is in range. -/
theorem AckInside.of_window_unacked {x : conn.Conn B E} {ack : U64}
    (unacked : x.incarnation.send.una = x.incarnation.send.iss)
    (low : x.incarnation.send.una.val - x.incarnation.send.max_window.val ≤ ack.val)
    (high : ack.val ≤ x.incarnation.send.max.val) : AckInside x ack :=
  ⟨by rw [ackLow_of_unacked x (by rw [unacked]; exact Nat.lt_irrefl _)]; exact low, high⟩

/-- An ACK below SND.UNA - MAX.SND.WND or past SND.MAX is not in range. -/
theorem not_inside_of_window_out {x : conn.Conn B E} {ack : U64}
    (out : ack.val < x.incarnation.send.una.val - x.incarnation.send.max_window.val ∨
      x.incarnation.send.max.val < ack.val) : ¬ AckInside x ack := fun inside => by
  have := inside.window_low; have := inside.high; omega

/-- Where every ACK not in range drops the segment, a step that did not drop it took an ACK
in range. -/
theorem AckInside.of_out {x : conn.Conn B E} {ack : U64} {step : arrive.Step} {rest : Prop}
    (out : ¬ AckInside x ack → step = .Drop ∧ rest) (kept : step ≠ .Drop) : AckInside x ack :=
  Classical.byContradiction fun outside => kept (out outside).1

/-- Whether the row takes the ACK of our SYN first: in SYN-RECEIVED, or with our SYN still
unacknowledged (the state a CLOSE in SYN-RECEIVED left), for an ACK past SND.UNA. -/
def AckOfSynDue (x : conn.Conn B E) (ack : U64) : Prop :=
  (x.incarnation.state = conn.State.SynReceived ∨
      x.incarnation.send.una = x.incarnation.send.iss) ∧
    x.incarnation.send.una.val < ack.val

/-- The row `accept_ack` reads: after `ack_of_syn` when it is due, else the row as it came. -/
inductive ArriveAckWithOpened (x : conn.Conn B E) (seg : arrive.Seg) (ack : U64) :
    conn.Conn B E → Prop
  /-- The ACK of our SYN is taken first. -/
  | ackOfSyn {opened : conn.Conn B E} (due : AckOfSynDue x ack)
      (run : arrive.Conn.ack_of_syn iR iM eR eM x seg.seq seg.window ack = ok opened) :
      ArriveAckWithOpened x seg ack opened
  /-- Nothing to take first. -/
  | kept (notDue : ¬ AckOfSynDue x ack) : ArriveAckWithOpened x seg ack x

/-- What a run of `arrive_ack_with` on `x` answered. -/
inductive ArriveAckWithRun (x : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) :
    arrive.Step × conn.Conn B E → Prop
  /-- Outside the range: an ACK is owed (unless paced) and the segment dropped. -/
  | drop {ack : U64} (lift : seq.lift_seq x.incarnation.send.una seg.ack = ok ack)
      (outside : ¬ AckInside x ack) :
      ArriveAckWithRun x seg sack sack_len
        (.Drop, dropBadAckRow x seg)
  /-- SYN-RECEIVED, an ACK in range not past SND.UNA: reset. -/
  | reset {ack : U64} (lift : seq.lift_seq x.incarnation.send.una seg.ack = ok ack)
      (inside : AckInside x ack) (synReceived : x.incarnation.state = conn.State.SynReceived)
      (old : ack.val ≤ x.incarnation.send.una.val) :
      ArriveAckWithRun x seg sack sack_len (.Reset (.Reset seg.ack), x)
  /-- Accepted: `accept_ack` of the opened row. -/
  | accept {ack : U64} {opened : conn.Conn B E} {r : arrive.Step × conn.Conn B E}
      (lift : seq.lift_seq x.incarnation.send.una seg.ack = ok ack)
      (inside : AckInside x ack)
      (fresh : ¬ (x.incarnation.state = conn.State.SynReceived ∧
        ack.val ≤ x.incarnation.send.una.val))
      (opening : ArriveAckWithOpened iR iM eR eM x seg ack opened)
      (accept : arrive.Conn.accept_ack iR iM eR eM opened seg sack sack_len ack = ok r) :
      ArriveAckWithRun x seg sack sack_len r

private theorem ite_yes {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp only [h, ↓reduceIte]

private theorem ite_no {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp only [h, ↓reduceIte]

/-- With our SYN acknowledged, the two reads the low edge is made of, and their larger
value is the low edge. -/
private theorem low_parts_acked (x : conn.Conn B E)
    (hgt : x.incarnation.send.una > x.incarnation.send.iss) :
    ∃ d i1, seq.sub0 x.incarnation.send.una x.incarnation.send.max_window = ok d ∧
      x.incarnation.send.iss + 1#u64 = ok i1 ∧ (greater d i1).val = ackLow x := by
  obtain ⟨d, hd, hdv⟩ := ok_of_spec (sub0_spec x.incarnation.send.una x.incarnation.send.max_window)
  have hlt : x.incarnation.send.iss.val < x.incarnation.send.una.val := hgt
  have hb := x.incarnation.send.una.hBounds
  obtain ⟨i1, hi1, hi1v⟩ : ∃ i1, x.incarnation.send.iss + 1#u64 = ok i1 ∧
      i1.val = x.incarnation.send.iss.val + 1 := by
    have := UScalar.add_spec (x := x.incarnation.send.iss) (y := 1#u64) (by scalar_tac)
    obtain ⟨i1, h1, h2⟩ := ok_of_spec this
    exact ⟨i1, h1, by simp at h2; omega⟩
  exact ⟨d, i1, hd, hi1, by rw [greater_val, hdv, hi1v, ackLow_of_acked x hlt]⟩

/-- With our SYN not yet acknowledged, the low edge is the one read. -/
private theorem low_part_unacked (x : conn.Conn B E)
    (hle : ¬ x.incarnation.send.una > x.incarnation.send.iss) :
    ∃ d, seq.sub0 x.incarnation.send.una x.incarnation.send.max_window = ok d ∧
      d.val = ackLow x := by
  obtain ⟨d, hd, hdv⟩ := ok_of_spec (sub0_spec x.incarnation.send.una x.incarnation.send.max_window)
  have hnlt : ¬ x.incarnation.send.iss.val < x.incarnation.send.una.val := fun h => hle h
  exact ⟨d, hd, by rw [ackLow_of_unacked x hnlt]; exact hdv⟩

private theorem outside_test (x : conn.Conn B E) (ack lo : U64) (hlo : lo.val = ackLow x) :
    ((decide (ack < lo) || decide (ack > x.incarnation.send.max)) = true) ↔ ¬ AckInside x ack := by
  constructor
  · intro h inside
    have := inside.low; have := inside.high
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h <;> scalar_tac
  · intro h
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    by_cases hl : ackLow x ≤ ack.val
    · right
      have : ¬ ack.val ≤ x.incarnation.send.max.val := fun hh => h ⟨hl, hh⟩
      scalar_tac
    · left; scalar_tac

/-- The row with its own state written back is the row. -/
private theorem with_state_eq (x : conn.Conn B E) (st : conn.State) (hs : x.incarnation.state = st) :
    { x with incarnation := { x.incarnation with state := st } } = x := by
  rw [← hs]

private theorem ack_of_syn_cond_iff (x : conn.Conn B E) (ack : U64) :
    (((decide (x.incarnation.state = conn.State.SynReceived) ||
        decide (x.incarnation.send.una = x.incarnation.send.iss)) &&
        decide (x.incarnation.send.una < ack)) = true) ↔ AckOfSynDue x ack := by
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, AckOfSynDue]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by scalar_tac⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by scalar_tac⟩

theorem arrive_ack_with_to_run {x : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {r : arrive.Step × conn.Conn B E}
    (h : arrive.Conn.arrive_ack_with iR iM eR eM x seg sack sack_len = ok r) :
    ArriveAckWithRun iR iM eR eM x seg sack sack_len r := by
  unfold arrive.Conn.arrive_ack_with at h
  obtain ⟨ack, hack, h⟩ := bind_ok_inv h
  obtain ⟨lo, hlo, h⟩ := bind_ok_inv h
  have hlov : lo.val = ackLow x := by
    split at hlo
    · rename_i hgt
      obtain ⟨d, i1, hd, hi1, hv⟩ := low_parts_acked x hgt
      rw [hd, bind_ok, hi1, bind_ok, max64_eq] at hlo
      rw [← Result.ok_injective hlo]; exact hv
    · rename_i hle
      obtain ⟨d, hd, hv⟩ := low_part_unacked x hle
      rw [hd] at hlo
      rw [← Result.ok_injective hlo]; exact hv
  split at h
  · rename_i hc
    have hr : r = (arrive.Step.Drop, dropBadAckRow x seg) := by
      apply Result.ok_injective
      rw [← h]
      unfold dropBadAckRow segHasLen
      simp only [TcpLayerHas.has_eq, bind_ok]
      by_cases hl : ((decide (seg.text > 0#usize) || ((seg.flags &&& arrive.SYN) != 0#u8)) ||
          ((seg.flags &&& arrive.FIN) != 0#u8)) = true
      · simp only [hl, ↓reduceIte]
      · have hlf : ((decide (seg.text > 0#usize) || ((seg.flags &&& arrive.SYN) != 0#u8)) ||
            ((seg.flags &&& arrive.FIN) != 0#u8)) = false := Bool.eq_false_iff.mpr hl
        simp only [hlf, Bool.false_eq_true, ↓reduceIte, invalid_ack_paced_eq, bind_ok]
        cases hp : invalidAckWithinPace x
        · simp [invalidAckPacedRow_zero_unpaced _ hp]
        · simp [invalidAckPacedRow_zero_paced _ hp]
    rw [hr]
    exact .drop hack ((outside_test x ack lo hlov).mp hc)
  · rename_i hc
    have inside : AckInside x ack := by
      by_contra hn; exact hc ((outside_test x ack lo hlov).mpr hn)
    obtain ⟨⟨st, syn⟩, hst, h⟩ := bind_ok_inv h
    have hstEq : st = x.incarnation.state ∧ syn = decide (x.incarnation.state = conn.State.SynReceived) := by
      revert hst
      cases x.incarnation.state <;> intro hst <;>
        (simp only [Result.ok.injEq, Prod.mk.injEq] at hst
         exact ⟨hst.1.symm, hst.2.symm⟩)
    obtain ⟨rfl, rfl⟩ := hstEq
    simp only [uncurry_apply_pair, with_state_eq x _ rfl] at h
    split at h
    · rename_i hr
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
      rw [← Result.ok_injective h]
      exact .reset hack inside hr.1 (by have := hr.2; scalar_tac)
    · rename_i hr
      have fresh : ¬ (x.incarnation.state = conn.State.SynReceived ∧
          ack.val ≤ x.incarnation.send.una.val) := by
        intro hf; apply hr
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hf.1, by have := hf.2; scalar_tac⟩
      obtain ⟨opened, hopened, h⟩ := bind_ok_inv h
      have hOpen : ArriveAckWithOpened iR iM eR eM x seg ack opened := by
        split at hopened
        · rename_i hcond
          exact .ackOfSyn ((ack_of_syn_cond_iff x ack).mp hcond) hopened
        · rename_i hcond
          rw [← Result.ok_injective hopened]
          exact .kept (fun due => hcond ((ack_of_syn_cond_iff x ack).mpr due))
      exact .accept hack inside fresh hOpen h

theorem arrive_ack_with_of_run {x : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {r : arrive.Step × conn.Conn B E}
    (run : ArriveAckWithRun iR iM eR eM x seg sack sack_len r) :
    arrive.Conn.arrive_ack_with iR iM eR eM x seg sack sack_len = ok r := by
  obtain ⟨ack, hack⟩ : ∃ a, seq.lift_seq x.incarnation.send.una seg.ack = ok a := by
    cases run <;> exact ⟨_, by assumption⟩
  unfold arrive.Conn.arrive_ack_with
  rw [hack, bind_ok]
  split
  rename_i hgt
  obtain ⟨d, i1, hd, hi1, hv⟩ := low_parts_acked x hgt
  rw [hd, bind_ok, hi1, bind_ok, max64_eq, bind_ok]
  rotate_left
  rename_i hle
  obtain ⟨d, hd, hv⟩ := low_part_unacked x hle
  rw [hd, bind_ok]
  all_goals
    cases run with
    | drop lift outside =>
      cases Result.ok_injective (hack.symm.trans lift)
      rw [ite_yes ((outside_test x _ _ hv).mpr outside)]
      unfold dropBadAckRow segHasLen
      simp only [TcpLayerHas.has_eq, bind_ok]
      by_cases hl : ((decide (seg.text > 0#usize) || ((seg.flags &&& arrive.SYN) != 0#u8)) ||
          ((seg.flags &&& arrive.FIN) != 0#u8)) = true
      · simp only [hl, ↓reduceIte]
      · have hlf : ((decide (seg.text > 0#usize) || ((seg.flags &&& arrive.SYN) != 0#u8)) ||
            ((seg.flags &&& arrive.FIN) != 0#u8)) = false := Bool.eq_false_iff.mpr hl
        simp only [hlf, Bool.false_eq_true, ↓reduceIte, invalid_ack_paced_eq, bind_ok]
        cases hp : invalidAckWithinPace x
        · simp [invalidAckPacedRow_zero_unpaced _ hp]
        · simp [invalidAckPacedRow_zero_paced _ hp]
    | reset lift inside synReceived old =>
      cases Result.ok_injective (hack.symm.trans lift)
      rw [ite_no (fun hc => (outside_test x _ _ hv).mp hc inside)]
      refine (congrArg (fun m => Std.bind m _)
        (?_ : _ = ok (x.incarnation.state, decide (x.incarnation.state = conn.State.SynReceived)))).trans ?_
      · cases x.incarnation.state <;> rfl
      simp only [bind_ok, uncurry_apply_pair, with_state_eq x _ rfl]
      have hr : (decide (x.incarnation.state = conn.State.SynReceived) && decide (ack ≤ x.incarnation.send.una)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨synReceived, by scalar_tac⟩
      rw [ite_yes hr]
    | accept lift inside fresh opening accept =>
      cases Result.ok_injective (hack.symm.trans lift)
      rw [ite_no (fun hc => (outside_test x _ _ hv).mp hc inside)]
      refine (congrArg (fun m => Std.bind m _)
        (?_ : _ = ok (x.incarnation.state, decide (x.incarnation.state = conn.State.SynReceived)))).trans ?_
      · cases x.incarnation.state <;> rfl
      simp only [bind_ok, uncurry_apply_pair, with_state_eq x _ rfl]
      have hr : ¬ (decide (x.incarnation.state = conn.State.SynReceived) && decide (ack ≤ x.incarnation.send.una)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        intro hr; exact fresh ⟨hr.1, by have := hr.2; scalar_tac⟩
      rw [ite_no hr]
      cases opening with
      | ackOfSyn due run =>
        rw [ite_yes ((ack_of_syn_cond_iff x ack).mpr due), run, bind_ok]
        exact accept
      | kept notDue =>
        rw [ite_no (fun hc => notDue ((ack_of_syn_cond_iff x ack).mp hc)), bind_ok]
        exact accept

/-- The effect lemma of `Conn::arrive_ack_with`. -/
theorem arrive_ack_with_effect (x : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8)
    (r : arrive.Step × conn.Conn B E) :
    arrive.Conn.arrive_ack_with iR iM eR eM x seg sack sack_len = ok r ↔
      ArriveAckWithRun iR iM eR eM x seg sack sack_len r :=
  ⟨arrive_ack_with_to_run iR iM eR eM, arrive_ack_with_of_run iR iM eR eM⟩

/-- A run that went on (`Go`) took an ACK in range. -/
theorem inside_of_go {x : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {c2 : conn.Conn B E} {a : U64}
    (h : arrive.Conn.arrive_ack_with iR iM eR eM x seg sack sack_len = ok (.Go, c2))
    (lift : seq.lift_seq x.incarnation.send.una seg.ack = ok a) : AckInside x a := by
  cases arrive_ack_with_to_run iR iM eR eM h with
  | @accept ack _ _ lift' inside _ _ _ =>
    cases Result.ok_injective (lift.symm.trans lift')
    exact inside

/-- A run that went on (`Go`) with nothing to take first was `accept_ack` of the row as it
came, with the ACK in range. -/
theorem accept_of_go_not_due {x : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {c2 : conn.Conn B E} {a : U64}
    (h : arrive.Conn.arrive_ack_with iR iM eR eM x seg sack sack_len = ok (.Go, c2))
    (lift : seq.lift_seq x.incarnation.send.una seg.ack = ok a)
    (notDue : ¬ AckOfSynDue x a) :
    arrive.Conn.accept_ack iR iM eR eM x seg sack sack_len a = ok (.Go, c2) ∧ AckInside x a := by
  cases arrive_ack_with_to_run iR iM eR eM h with
  | @accept ack opened _ lift' inside _ opening accept =>
    cases Result.ok_injective (lift.symm.trans lift')
    cases opening with
    | ackOfSyn due _ => exact absurd due notDue
    | kept _ => exact ⟨accept, inside⟩

/-- With SEG.ACK lifted to `ack`, in range, not a SYN-RECEIVED reset, and the ACK of our
SYN due: `arrive_ack_with` is `ack_of_syn` then `accept_ack`, failures included. -/
theorem arrive_ack_with_accept_due (x : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ack : U64)
    (lift : seq.lift_seq x.incarnation.send.una seg.ack = ok ack)
    (inside : AckInside x ack)
    (fresh : ¬ (x.incarnation.state = conn.State.SynReceived ∧
      ack.val ≤ x.incarnation.send.una.val))
    (due : AckOfSynDue x ack) :
    arrive.Conn.arrive_ack_with iR iM eR eM x seg sack sack_len =
      (do
        let opened ← arrive.Conn.ack_of_syn iR iM eR eM x seg.seq seg.window ack
        arrive.Conn.accept_ack iR iM eR eM opened seg sack sack_len ack) := by
  unfold arrive.Conn.arrive_ack_with
  rw [lift, bind_ok]
  split
  rename_i hgt
  obtain ⟨d, i1, hd, hi1, hv⟩ := low_parts_acked x hgt
  rw [hd, bind_ok, hi1, bind_ok, max64_eq, bind_ok]
  rotate_left
  rename_i hle
  obtain ⟨d, hd, hv⟩ := low_part_unacked x hle
  rw [hd, bind_ok]
  all_goals
    rw [ite_no (fun hc => (outside_test x _ _ hv).mp hc inside)]
    refine (congrArg (fun m => Std.bind m _)
      (?_ : _ = ok (x.incarnation.state, decide (x.incarnation.state = conn.State.SynReceived)))).trans ?_
    · cases x.incarnation.state <;> rfl
    simp only [bind_ok, uncurry_apply_pair, with_state_eq x _ rfl]
    have hr : ¬ (decide (x.incarnation.state = conn.State.SynReceived) &&
        decide (ack ≤ x.incarnation.send.una)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      intro hr; exact fresh ⟨hr.1, by have := hr.2; scalar_tac⟩
    rw [ite_no hr]
    rw [ite_yes ((ack_of_syn_cond_iff x ack).mpr due)]

/-- The same with nothing to take first: `arrive_ack_with` is `accept_ack` of the row as
it came, failures included. -/
theorem arrive_ack_with_accept_kept (x : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ack : U64)
    (lift : seq.lift_seq x.incarnation.send.una seg.ack = ok ack)
    (inside : AckInside x ack)
    (fresh : ¬ (x.incarnation.state = conn.State.SynReceived ∧
      ack.val ≤ x.incarnation.send.una.val))
    (notDue : ¬ AckOfSynDue x ack) :
    arrive.Conn.arrive_ack_with iR iM eR eM x seg sack sack_len =
      arrive.Conn.accept_ack iR iM eR eM x seg sack sack_len ack := by
  unfold arrive.Conn.arrive_ack_with
  rw [lift, bind_ok]
  split
  rename_i hgt
  obtain ⟨d, i1, hd, hi1, hv⟩ := low_parts_acked x hgt
  rw [hd, bind_ok, hi1, bind_ok, max64_eq, bind_ok]
  rotate_left
  rename_i hle
  obtain ⟨d, hd, hv⟩ := low_part_unacked x hle
  rw [hd, bind_ok]
  all_goals
    rw [ite_no (fun hc => (outside_test x _ _ hv).mp hc inside)]
    refine (congrArg (fun m => Std.bind m _)
      (?_ : _ = ok (x.incarnation.state, decide (x.incarnation.state = conn.State.SynReceived)))).trans ?_
    · cases x.incarnation.state <;> rfl
    simp only [bind_ok, uncurry_apply_pair, with_state_eq x _ rfl]
    have hr : ¬ (decide (x.incarnation.state = conn.State.SynReceived) &&
        decide (ack ≤ x.incarnation.send.una)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      intro hr; exact fresh ⟨hr.1, by have := hr.2; scalar_tac⟩
    rw [ite_no hr]
    rw [ite_no (fun hc => notDue ((ack_of_syn_cond_iff x ack).mp hc)), bind_ok]

/-- Whether the row waits in SYN-RECEIVED. -/
def isSynReceived (x : conn.Conn B E) : Bool :=
  match x.incarnation.state with
  | .SynReceived => true
  | _ => false

theorem isSynReceived_iff (x : conn.Conn B E) :
    isSynReceived x = true ↔ x.incarnation.state = conn.State.SynReceived := by
  unfold isSynReceived; split <;> simp_all

/-- Both cases in one equation. The stack's proofs still read it. -/
theorem arrive_ack_with_accept_eq (x : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ack : U64)
    (lift : seq.lift_seq x.incarnation.send.una seg.ack = ok ack)
    (inside : AckInside x ack)
    (fresh : ¬ (x.incarnation.state = conn.State.SynReceived ∧
      ack.val ≤ x.incarnation.send.una.val)) :
    arrive.Conn.arrive_ack_with iR iM eR eM x seg sack sack_len =
      (do
        let opened ←
          if (isSynReceived x ||
              decide (x.incarnation.send.una = x.incarnation.send.iss)) &&
              decide (x.incarnation.send.una < ack)
          then arrive.Conn.ack_of_syn iR iM eR eM x seg.seq seg.window ack
          else ok x
        arrive.Conn.accept_ack iR iM eR eM opened seg sack sack_len ack) := by
  have cond : ((isSynReceived x || decide (x.incarnation.send.una = x.incarnation.send.iss)) &&
      decide (x.incarnation.send.una < ack)) = true ↔ AckOfSynDue x ack := by
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, isSynReceived_iff, AckOfSynDue]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by scalar_tac⟩
  by_cases due : AckOfSynDue x ack
  · rw [ite_yes (cond.mpr due)]
    exact arrive_ack_with_accept_due iR iM eR eM x seg sack sack_len ack lift inside fresh due
  · rw [ite_no (fun h => due (cond.mp h)), bind_ok]
    exact arrive_ack_with_accept_kept iR iM eR eM x seg sack sack_len ack lift inside fresh due

end TcpEffect
