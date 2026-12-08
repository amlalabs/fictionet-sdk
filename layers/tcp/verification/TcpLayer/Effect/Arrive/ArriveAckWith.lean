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
SND.UNA. `arrive_ack_with_accept_eq` is the accepted path as an equation over
the whole result, failures included.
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

/-- Whether the row is in SYN-RECEIVED, as the translation's state match answers it. -/
def isSynReceived (x : conn.Conn B E) : Bool :=
  match x.incarnation.state with
  | .SynReceived => true
  | _ => false

theorem isSynReceived_iff (x : conn.Conn B E) :
    isSynReceived x = true ↔ x.incarnation.state = conn.State.SynReceived := by
  unfold isSynReceived; split <;> simp_all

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

/-- The low edge as the translation computes it. -/
private def lowCalc (x : conn.Conn B E) : Result U64 :=
  if x.incarnation.send.una > x.incarnation.send.iss
  then do
    let i ← seq.sub0 x.incarnation.send.una x.incarnation.send.max_window
    let i1 ← x.incarnation.send.iss + 1#u64
    seq.max64 i i1
  else seq.sub0 x.incarnation.send.una x.incarnation.send.max_window

private theorem low_eq (x : conn.Conn B E) :
    ∃ lo, lowCalc x = ok lo ∧ lo.val = ackLow x := by
  unfold lowCalc
  obtain ⟨d, hd, hdv⟩ := ok_of_spec (sub0_spec x.incarnation.send.una x.incarnation.send.max_window)
  split
  · rename_i hgt
    have hlt : x.incarnation.send.iss.val < x.incarnation.send.una.val := hgt
    have hb := x.incarnation.send.una.hBounds
    obtain ⟨i1, hi1, hi1v⟩ : ∃ i1, x.incarnation.send.iss + 1#u64 = ok i1 ∧
        i1.val = x.incarnation.send.iss.val + 1 := by
      have := UScalar.add_spec (x := x.incarnation.send.iss) (y := 1#u64) (by scalar_tac)
      obtain ⟨i1, h1, h2⟩ := ok_of_spec this
      exact ⟨i1, h1, by simp at h2; omega⟩
    rw [hd, bind_ok, hi1, bind_ok, max64_eq, ackLow_of_acked x hlt]
    exact ⟨greater d i1, rfl, by rw [greater_val, hdv, hi1v]⟩
  · rename_i hle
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

/-- The tail after the range check, with the state's own value put back. -/
private def tail (x : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ack : U64) :
    Result (arrive.Step × conn.Conn B E) :=
  if (isSynReceived x && decide (ack ≤ x.incarnation.send.una))
  then ok (arrive.Step.Reset (arrive.Reply.Reset seg.ack), x)
  else do
    let self1 ←
      if (isSynReceived x ||
          decide (x.incarnation.send.una = x.incarnation.send.iss)) &&
          decide (x.incarnation.send.una < ack)
      then arrive.Conn.ack_of_syn iR iM eR eM x seg.seq seg.window ack
      else ok x
    arrive.Conn.accept_ack iR iM eR eM self1 seg sack sack_len ack

/-- `arrive_ack_with` past the lift and the range check is `tail`. -/
private theorem body_eq (x : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ack lo : U64)
    (hack : seq.lift_seq x.incarnation.send.una seg.ack = ok ack)
    (hlo : lowCalc x = ok lo) :
    arrive.Conn.arrive_ack_with iR iM eR eM x seg sack sack_len =
      if (decide (ack < lo) || decide (ack > x.incarnation.send.max)) = true
      then ok (arrive.Step.Drop, dropBadAckRow x seg)
      else tail iR iM eR eM x seg sack sack_len ack := by
  unfold arrive.Conn.arrive_ack_with tail
  rw [hack, bind_ok]
  unfold lowCalc at hlo
  rw [hlo, bind_ok]
  split
  · unfold dropBadAckRow segHasLen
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
  · cases hs : x.incarnation.state <;>
      simp only [hs, isSynReceived, bind_ok, uncurry_apply_pair, with_state_eq x _ hs]

private theorem opened_iff (x : conn.Conn B E) (seg : arrive.Seg) (ack : U64)
    (opened : conn.Conn B E) :
    (if (isSynReceived x ||
          decide (x.incarnation.send.una = x.incarnation.send.iss)) &&
          decide (x.incarnation.send.una < ack)
      then arrive.Conn.ack_of_syn iR iM eR eM x seg.seq seg.window ack
      else ok x) = ok opened ↔ ArriveAckWithOpened iR iM eR eM x seg ack opened := by
  constructor
  · intro h
    split at h
    · rename_i hc
      refine .ackOfSyn ?_ h
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, isSynReceived_iff] at hc
      exact ⟨hc.1, by scalar_tac⟩
    · rename_i hc
      rw [← Result.ok_injective h]
      refine .kept ?_
      intro due
      apply hc
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, isSynReceived_iff]
      exact ⟨due.1, by have := due.2; scalar_tac⟩
  · intro h
    cases h with
    | ackOfSyn due run =>
      have hc : ((isSynReceived x ||
          decide (x.incarnation.send.una = x.incarnation.send.iss)) &&
          decide (x.incarnation.send.una < ack)) = true := by
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, isSynReceived_iff]
        exact ⟨due.1, by have := due.2; scalar_tac⟩
      rw [ite_yes hc]; exact run
    | kept notDue =>
      have hc : ¬ ((isSynReceived x ||
          decide (x.incarnation.send.una = x.incarnation.send.iss)) &&
          decide (x.incarnation.send.una < ack)) = true := by
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, isSynReceived_iff]
        intro hc; exact notDue ⟨hc.1, by scalar_tac⟩
      rw [ite_no hc]

theorem arrive_ack_with_to_run {x : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {r : arrive.Step × conn.Conn B E}
    (h : arrive.Conn.arrive_ack_with iR iM eR eM x seg sack sack_len = ok r) :
    ArriveAckWithRun iR iM eR eM x seg sack sack_len r := by
  have h0 := h
  unfold arrive.Conn.arrive_ack_with at h0
  obtain ⟨ack, hack, -⟩ := bind_ok_inv h0
  obtain ⟨lo, hlo, hlov⟩ := low_eq x
  rw [body_eq iR iM eR eM x seg sack sack_len ack lo hack hlo] at h
  split at h
  · rename_i hc
    rw [← Result.ok_injective h]
    exact .drop hack ((outside_test x ack lo hlov).mp hc)
  · rename_i hc
    have inside : AckInside x ack := by
      by_contra hn; exact hc ((outside_test x ack lo hlov).mpr hn)
    unfold tail at h
    split at h
    · rename_i hr
      simp only [Bool.and_eq_true, decide_eq_true_eq, isSynReceived_iff] at hr
      rw [← Result.ok_injective h]
      exact .reset hack inside hr.1 (by have := hr.2; scalar_tac)
    · rename_i hr
      have fresh : ¬ (x.incarnation.state = conn.State.SynReceived ∧
          ack.val ≤ x.incarnation.send.una.val) := by
        intro hf; apply hr
        simp only [Bool.and_eq_true, decide_eq_true_eq, isSynReceived_iff]
        exact ⟨hf.1, by have := hf.2; scalar_tac⟩
      obtain ⟨opened, hopened, h⟩ := bind_ok_inv h
      exact .accept hack inside fresh ((opened_iff iR iM eR eM x seg ack opened).mp hopened) h

theorem arrive_ack_with_of_run {x : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {r : arrive.Step × conn.Conn B E}
    (run : ArriveAckWithRun iR iM eR eM x seg sack sack_len r) :
    arrive.Conn.arrive_ack_with iR iM eR eM x seg sack sack_len = ok r := by
  obtain ⟨lo, hlo, hlov⟩ := low_eq x
  cases run with
  | drop lift outside =>
    rw [body_eq iR iM eR eM x seg sack sack_len _ lo lift hlo,
      ite_yes ((outside_test x _ lo hlov).mpr outside)]
  | @reset ack lift inside synReceived old =>
    rw [body_eq iR iM eR eM x seg sack sack_len _ lo lift hlo,
      ite_no (fun hc => (outside_test x _ lo hlov).mp hc inside)]
    unfold tail
    have hr : (isSynReceived x &&
        decide (ack ≤ x.incarnation.send.una)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, isSynReceived_iff]
      exact ⟨synReceived, by scalar_tac⟩
    rw [ite_yes hr]
  | @accept ack opened r lift inside fresh opening accept =>
    rw [body_eq iR iM eR eM x seg sack sack_len _ lo lift hlo,
      ite_no (fun hc => (outside_test x _ lo hlov).mp hc inside)]
    unfold tail
    have hr : ¬ (isSynReceived x &&
        decide (ack ≤ x.incarnation.send.una)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, isSynReceived_iff]
      intro hr; exact fresh ⟨hr.1, by have := hr.2; scalar_tac⟩
    rw [ite_no hr, (opened_iff iR iM eR eM x seg _ _).mpr opening, bind_ok]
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

/-- The accepted path over the whole result, failures included: with the ACK lifted, in range
and not a SYN-RECEIVED reset, `arrive_ack_with` is `accept_ack` of the opened row. -/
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
  obtain ⟨lo, hlo, hlov⟩ := low_eq x
  rw [body_eq iR iM eR eM x seg sack sack_len _ lo lift hlo,
    ite_no (fun hc => (outside_test x _ lo hlov).mp hc inside)]
  unfold tail
  have hr : ¬ (isSynReceived x &&
      decide (ack ≤ x.incarnation.send.una)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, isSynReceived_iff]
    intro hr; exact fresh ⟨hr.1, by have := hr.2; scalar_tac⟩
  rw [ite_no hr]

end TcpEffect
