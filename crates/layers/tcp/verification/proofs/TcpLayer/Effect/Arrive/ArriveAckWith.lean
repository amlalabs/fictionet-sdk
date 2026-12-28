import FictionetLayerTcp
import Library
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Arrive.OfferedBy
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
per outcome; it rests on `arrive_ack_with_eq`, the one equation read off the body.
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

/-- Whether the row waits in SYN-RECEIVED. -/
def isSynReceived (x : conn.Conn B E) : Bool :=
  match x.incarnation.state with
  | .SynReceived => true
  | _ => false

theorem isSynReceived_iff (x : conn.Conn B E) :
    isSynReceived x = true ↔ x.incarnation.state = conn.State.SynReceived := by
  unfold isSynReceived; split <;> simp_all

/-- The low edge of the ACK range: SND.UNA - MAX.SND.WND, at 0 at the least (RFC 5961
section 5.2), and never below what was sent (Linux `tcp_ack`): ISS + 1, the first octet after
our SYN, once the SYN is acknowledged (SND.UNA > ISS), and before that SND.UNA itself. Only
SYN-RECEIVED keeps the whole window there: it answers an old ACK with a reset. -/
def ackLow (x : conn.Conn B E) : Nat :=
  if x.incarnation.send.iss.val < x.incarnation.send.una.val then
    max (x.incarnation.send.una.val - x.incarnation.send.max_window.val)
      (x.incarnation.send.iss.val + 1)
  else if isSynReceived x then
    x.incarnation.send.una.val - x.incarnation.send.max_window.val
  else x.incarnation.send.una.val

/-- The low edge is never past SND.UNA. -/
theorem ackLow_le_una (x : conn.Conn B E) : ackLow x ≤ x.incarnation.send.una.val := by
  unfold ackLow; repeat' split
  all_goals omega

/-- The low edge is at or past SND.UNA - MAX.SND.WND (RFC 5961 section 5.2). -/
theorem window_low_le_ackLow (x : conn.Conn B E) :
    x.incarnation.send.una.val - x.incarnation.send.max_window.val ≤ ackLow x := by
  unfold ackLow; repeat' split
  all_goals omega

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

/-- In SYN-RECEIVED with our SYN not yet acknowledged (SND.UNA = ISS), an ACK in
`[SND.UNA - MAX.SND.WND, SND.MAX]` is in range. -/
theorem AckInside.of_synReceived {x : conn.Conn B E} {ack : U64}
    (state : x.incarnation.state = .SynReceived)
    (unacked : x.incarnation.send.una = x.incarnation.send.iss)
    (low : x.incarnation.send.una.val - x.incarnation.send.max_window.val ≤ ack.val)
    (high : ack.val ≤ x.incarnation.send.max.val) : AckInside x ack :=
  ⟨by simpa only [ackLow, unacked, Nat.lt_irrefl, (isSynReceived_iff x).mpr state, ↓reduceIte] using low,
    high⟩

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
  /-- The ACK of our SYN is taken first, with the window `seg` offers. -/
  | ackOfSyn {offered : U64} {opened : conn.Conn B E} (due : AckOfSynDue x ack)
      (offered_ok : offeredBy x seg = ok offered)
      (run : arrive.Conn.ack_of_syn iR iM eR eM x seg.seq offered ack = ok opened) :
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

private theorem ite_yes {α : Type} {c : Prop} {_ : Decidable c} {a b : α} (h : c) :
    (if c then a else b) = a := by simp only [h, ↓reduceIte]

private theorem ite_no {α : Type} {c : Prop} {_ : Decidable c} {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp only [h, ↓reduceIte]

/-- The low edge the code reads is `ackLow`. -/
private theorem low_read (x : conn.Conn B E) :
    ∃ low, (if x.incarnation.send.una > x.incarnation.send.iss then do
        let i ← seq.sub0 x.incarnation.send.una x.incarnation.send.max_window
        let i1 ← x.incarnation.send.iss + 1#u64
        seq.max64 i i1
      else if decide (x.incarnation.state = conn.State.SynReceived) = true then
        seq.sub0 x.incarnation.send.una x.incarnation.send.max_window
      else ok x.incarnation.send.una) = ok low ∧ low.val = ackLow x := by
  obtain ⟨d, hd, hdv⟩ := ok_of_spec (sub0_spec x.incarnation.send.una x.incarnation.send.max_window)
  simp only [ackLow, isSynReceived_iff, decide_eq_true_eq]
  by_cases acked : x.incarnation.send.iss.val < x.incarnation.send.una.val
  · have := x.incarnation.send.una.hBounds
    obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec
      (UScalar.add_spec (x := x.incarnation.send.iss) (y := 1#u64) (by scalar_tac))
    rw [ite_yes (show x.incarnation.send.una > x.incarnation.send.iss from acked), ite_yes acked, hd, bind_ok,
      hi1, bind_ok, max64_eq]
    exact ⟨_, rfl, by rw [greater_val, hdv, hi1v]; rfl⟩
  · rw [ite_no (show ¬ x.incarnation.send.una > x.incarnation.send.iss from acked), ite_no acked]
    split
    · exact ⟨d, hd, hdv⟩
    · exact ⟨_, rfl, rfl⟩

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

open Classical in
/-- `arrive_ack_with` with SEG.ACK lifted to `ack`, failures included. -/
private theorem arrive_ack_with_eq (x : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ack : U64)
    (lift : seq.lift_seq x.incarnation.send.una seg.ack = ok ack) :
    arrive.Conn.arrive_ack_with iR iM eR eM x seg sack sack_len =
      if ¬ AckInside x ack then ok (.Drop, dropBadAckRow x seg)
      else if x.incarnation.state = .SynReceived ∧ ack.val ≤ x.incarnation.send.una.val then
        ok (.Reset (.Reset seg.ack), x)
      else if AckOfSynDue x ack then do
        let offered ← arrive.Conn.offered_by iR iM eR eM x seg
        let opened ← arrive.Conn.ack_of_syn iR iM eR eM x seg.seq offered ack
        arrive.Conn.accept_ack iR iM eR eM opened seg sack sack_len ack
      else arrive.Conn.accept_ack iR iM eR eM x seg sack sack_len ack := by
  unfold arrive.Conn.arrive_ack_with
  rw [lift, bind_ok]
  refine (congrArg (fun m => Std.bind m _)
    (?_ : _ = ok (x.incarnation.state, decide (x.incarnation.state = conn.State.SynReceived)))).trans ?_
  · cases x.incarnation.state <;> rfl
  obtain ⟨low, low_ok, low_val⟩ := low_read x
  simp only [bind_ok, uncurry_apply_pair, with_state_eq x _ rfl]
  rw [low_ok, bind_ok]
  by_cases inside : AckInside x ack
  · rw [ite_no (fun out => (outside_test x ack low low_val).mp out inside), ite_no (not_not_intro inside)]
    by_cases old : x.incarnation.state = .SynReceived ∧ ack.val ≤ x.incarnation.send.una.val
    · rw [ite_yes old, ite_yes (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact old)]
    · rw [ite_no old, ite_no (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact old)]
      by_cases due : AckOfSynDue x ack
      · rw [ite_yes due, ite_yes ((ack_of_syn_cond_iff x ack).mpr due), Std.bind_assoc]
      · rw [ite_no due, ite_no (fun h => due ((ack_of_syn_cond_iff x ack).mp h)), bind_ok]
  · rw [ite_yes ((outside_test x ack low low_val).mpr inside), ite_yes inside]
    unfold dropBadAckRow segHasLen
    simp only [TcpLayerHas.has_eq, bind_ok]
    by_cases hl : ((decide (seg.text > 0#usize) || ((seg.flags &&& arrive.SYN) != 0#u8)) ||
        ((seg.flags &&& arrive.FIN) != 0#u8)) = true
    · simp only [hl, ↓reduceIte]
    · simp only [Bool.eq_false_iff.mpr hl, Bool.false_eq_true, ↓reduceIte, invalid_ack_paced_eq, bind_ok]
      cases hp : invalidAckWithinPace x
      · simp [invalidAckPacedRow_zero_unpaced _ hp]
      · simp [invalidAckPacedRow_zero_paced _ hp]

theorem arrive_ack_with_to_run {x : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {r : arrive.Step × conn.Conn B E}
    (h : arrive.Conn.arrive_ack_with iR iM eR eM x seg sack sack_len = ok r) :
    ArriveAckWithRun iR iM eR eM x seg sack sack_len r := by
  obtain ⟨ack, lift, -⟩ := bind_ok_inv (by unfold arrive.Conn.arrive_ack_with at h; exact h)
  rw [arrive_ack_with_eq iR iM eR eM x seg sack sack_len ack lift] at h
  split at h
  · rename_i outside
    rw [← Result.ok_injective h]
    exact .drop lift outside
  rename_i inside
  have inside := Classical.not_not.mp inside
  split at h
  · rename_i old
    rw [← Result.ok_injective h]
    exact .reset lift inside old.1 old.2
  rename_i fresh
  split at h
  · rename_i due
    obtain ⟨offered, offered_ok, h⟩ := bind_ok_inv h
    obtain ⟨opened, run, h⟩ := bind_ok_inv h
    exact .accept lift inside fresh
      (.ackOfSyn due ((offered_by_eq iR iM eR eM x seg).symm.trans offered_ok) run) h
  · rename_i notDue
    exact .accept lift inside fresh (.kept notDue) h

theorem arrive_ack_with_of_run {x : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {r : arrive.Step × conn.Conn B E}
    (run : ArriveAckWithRun iR iM eR eM x seg sack sack_len r) :
    arrive.Conn.arrive_ack_with iR iM eR eM x seg sack sack_len = ok r := by
  cases run with
  | drop lift outside => rw [arrive_ack_with_eq iR iM eR eM _ _ _ _ _ lift, ite_yes outside]
  | reset lift inside synReceived old =>
    rw [arrive_ack_with_eq iR iM eR eM _ _ _ _ _ lift, ite_no (not_not_intro inside), ite_yes ⟨synReceived, old⟩]
  | accept lift inside fresh opening accept =>
    rw [arrive_ack_with_eq iR iM eR eM _ _ _ _ _ lift, ite_no (not_not_intro inside), ite_no fresh]
    cases opening with
    | ackOfSyn due offered_ok run =>
      rw [ite_yes due, offered_by_eq, offered_ok, bind_ok, run, bind_ok]
      exact accept
    | kept notDue =>
      rw [ite_no notDue]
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
    | ackOfSyn due _ _ => exact absurd due notDue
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
        let offered ← arrive.Conn.offered_by iR iM eR eM x seg
        let opened ← arrive.Conn.ack_of_syn iR iM eR eM x seg.seq offered ack
        arrive.Conn.accept_ack iR iM eR eM opened seg sack sack_len ack) := by
  rw [arrive_ack_with_eq iR iM eR eM x seg sack sack_len ack lift, ite_no (not_not_intro inside),
    ite_no fresh, ite_yes due]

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
  rw [arrive_ack_with_eq iR iM eR eM x seg sack sack_len ack lift, ite_no (not_not_intro inside),
    ite_no fresh, ite_no notDue]

end TcpEffect
