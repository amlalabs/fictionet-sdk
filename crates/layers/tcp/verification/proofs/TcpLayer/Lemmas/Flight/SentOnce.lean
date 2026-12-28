import TcpLayer.Effect.Flight.SentOnce
import TcpLayer.Effect.Flight.WentOnce
import TcpLayer.Lemmas.Flight.Packet

/-! # What the packet table answers about a segment sent once

On a well-formed table `Flight::sent_once` always answers, and it gives the
time `sentAt` exactly when `SentOnceFrom` holds (`sent_once_rfc`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpEffect TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerFlight

variable {E : Type}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {lw : PoolProofs.Lawful eR eM} {f : flight.Flight E} {iss snd maxBound textBound : Nat}

/-- The table holds the octet `y` in a packet with a send time. -/
def Timed (lw : PoolProofs.Lawful eR eM) (f : flight.Flight E) (y : Nat) : Prop :=
  ∃ g ∈ flightGroups lw f, g.start.val ≤ y ∧ y < g.end.val ∧ g.sent_at ≠ flight.RESENT

/-- An ACK from `una` to `ack` covers the packet `[first, last)` at `una` whole, and `sentAt` is its
send time. Every octet of text the ACK covers has a send time too: Linux also takes no round trip
from an ACK that covers an octet sent again (`tcp_clean_rtx_queue`). When the ACK covers all the
text, up to our FIN at `finAt`, the FIN did not go again. -/
structure SentOnceFrom (lw : PoolProofs.Lawful eR eM) (f : flight.Flight E) (una ack finAt : U64)
    (sentAt : U64) (first last : Nat) : Prop where
  packet : HasPacket lw f sentAt first last
  low : first ≤ una.val
  high : una.val < last
  acked : last ≤ ack.val
  text : last ≤ finAt.val
  timed : ∀ y, una.val ≤ y → y < ack.val → y < finAt.val → Timed lw f y
  fin_once : finAt.val ≤ ack.val → f.fin_resent = false

/-- An octet lies in one group. -/
theorem group_unique (hwf : FlightWf lw f iss snd maxBound textBound) {i j y : Nat}
    (hi : i < f.len.val) (hj : j < f.len.val)
    (lowI : (flightRunAt lw f i).start.val ≤ y) (highI : y < (flightRunAt lw f i).end.val)
    (lowJ : (flightRunAt lw f j).start.val ≤ y) (highJ : y < (flightRunAt lw f j).end.val) : i = j := by
  rcases Nat.lt_trichotomy i j with before | same | after
  · have := hwf.groups_sorted i j before hj
    dsimp only [flightGroupAt] at this
    omega
  · exact same
  · have := hwf.groups_sorted j i after hi
    dsimp only [flightGroupAt] at this
    omega

/-- An octet lies in one packet with a send time. -/
theorem HasPacket.unique (hwf : FlightWf lw f iss snd maxBound textBound) {y a b a' b' : Nat}
    {t t' : U64} (one : HasPacket lw f t a b) (other : HasPacket lw f t' a' b')
    (low : a ≤ y) (high : y < b) (low' : a' ≤ y) (high' : y < b') : t = t' ∧ b = b' := by
  obtain ⟨_, _, held, rfl, start, stop, size, k, place⟩ := one
  obtain ⟨_, _, held', rfl, start', stop', size', k', place'⟩ := other
  obtain ⟨i, hi, rfl⟩ := mem_flightGroups.mp held
  obtain ⟨j, hj, rfl⟩ := mem_flightGroups.mp held'
  obtain rfl := group_unique hwf hi hj (y := y) (by omega) (by omega) (by omega) (by omega)
  have same : k = k' := by
    refine Nat.le_antisymm (Nat.le_of_lt_succ ?_) (Nat.le_of_lt_succ ?_) <;>
      refine Nat.lt_of_mul_lt_mul_left (a := (flightRunAt lw f i).packet_len.val) ?_ <;>
      rw [Nat.mul_succ] <;> omega
  subst same
  exact ⟨rfl, by omega⟩

/-- The walk finds every octet exactly when each has a send time. -/
theorem went_once_timed (hwf : FlightWf lw f iss snd maxBound textBound) {finish : U64}
    {offset : Usize} {position : U64} {went : Bool}
    (run : WentOnceRun eR eM f finish offset position went)
    (before : ∀ i, i < offset.val → (flightGroupAt lw f i).2.1 ≤ position.val)
    (after : ∀ i, offset.val ≤ i → i < f.len.val → position.val < (flightGroupAt lw f i).2.1) :
    went = true ↔ ∀ y, position.val ≤ y → y < finish.val → Timed lw f y := by
  have placed {offset : Usize} {position : U64} {y : Nat}
      (before : ∀ i, i < offset.val → (flightGroupAt lw f i).2.1 ≤ position.val)
      (low : position.val ≤ y) (timed : Timed lw f y) :
      ∃ i, offset.val ≤ i ∧ i < f.len.val ∧ (flightRunAt lw f i).start.val ≤ y ∧
        (flightRunAt lw f i).sent_at ≠ flight.RESENT := by
    obtain ⟨_, held, start, stop, once⟩ := timed
    obtain ⟨i, inside, rfl⟩ := mem_flightGroups.mp held
    refine ⟨i, Nat.le_of_not_lt fun early => ?_, inside, start, once⟩
    have := before i early
    dsimp only [flightGroupAt] at this
    omega
  induction run with
  | @covered _ position reached =>
    have ended : finish.val ≤ position.val := Nat.le_of_not_lt reached
    exact iff_of_true rfl fun y low high => by omega
  | @short offset _ text past =>
    refine iff_of_false Bool.false_ne_true fun all => ?_
    obtain ⟨i, low, inside, -⟩ := placed before (Nat.le_refl _) (all _ (Nat.le_refl _) text)
    have : f.len.val ≤ offset.val := past
    omega
  | @broken offset position _ text within found bad =>
    refine iff_of_false Bool.false_ne_true fun all => ?_
    have inside : offset.val < f.len.val := within
    cases Library.ok_inj ((flight_group_ok hwf.cap offset inside).symm.trans found)
    obtain ⟨i, low, held, start, once⟩ := placed before (Nat.le_refl _) (all _ (Nat.le_refl _) text)
    rcases Nat.eq_or_lt_of_le low with here | later
    · rw [← here] at start once
      exact bad.elim (Nat.not_lt.mpr start) once
    · have := hwf.groups_sorted _ i later held
      have := after _ (Nat.le_refl _) inside
      dsimp only [flightGroupAt] at *
      omega
  | @step offset next position _ _ text within found starts once next_ok rest ih =>
    have inside : offset.val < f.len.val := within
    cases Library.ok_inj ((flight_group_ok hwf.cap offset inside).symm.trans found)
    have nextVal : next.val = offset.val + 1 := Library.add_val next_ok
    have ends := after _ (Nat.le_refl _) inside
    refine (ih (fun i early => ?_) (fun i late held => ?_)).trans ?_
    · rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ (nextVal ▸ early)) with rfl | early
      · exact Nat.le_refl _
      · exact Nat.le_trans (before i early) (Nat.le_of_lt ends)
    · have sorted := hwf.groups_sorted offset.val i (by omega) held
      have filled := (hwf.groups_wf i held).2.2.1
      exact Nat.lt_of_le_of_lt sorted filled
    · refine ⟨fun later y low high => ?_, fun all y low high => all y (by
        dsimp only [flightGroupAt] at ends; omega) high⟩
      by_cases here : y < (flightRunAt lw f offset.val).end.val
      · exact ⟨_, mem_flightGroups.mpr ⟨_, inside, rfl⟩, Nat.le_trans starts low, here, once⟩
      · exact later y (Nat.le_of_not_lt here) high

/-- The walk always answers. -/
theorem flight_went_once_total (hwf : FlightWf lw f iss snd maxBound textBound) (offset : Usize)
    (position finish : U64) :
    ∃ went, flight.Flight.went_once eR eM f offset position finish = ok went := by
  suffices walk : ∀ (left : Nat) (offset : Usize) (position : U64), f.len.val - offset.val ≤ left →
      ∃ went, WentOnceRun eR eM f finish offset position went by
    obtain ⟨went, run⟩ := walk _ offset position (Nat.le_refl _)
    exact ⟨went, (flight_went_once_effect eR eM f offset position finish went).mpr run⟩
  intro left
  induction left with
  | zero =>
    intro offset position within
    by_cases before : position < finish
    · exact ⟨_, .short before (Nat.le_of_sub_eq_zero (Nat.le_zero.mp within))⟩
    · exact ⟨_, .covered before⟩
  | succ left ih =>
    intro offset position within
    by_cases before : position < finish
    · by_cases inside : offset < f.len
      · have insideVal : offset.val < f.len.val := inside
        have found := flight_group_ok hwf.cap offset insideVal
        by_cases bad : position < (flightRunAt lw f offset.val).start ∨
            (flightRunAt lw f offset.val).sent_at = flight.RESENT
        · exact ⟨_, .broken before inside found bad⟩
        · obtain ⟨starts, once⟩ := not_or.mp bad
          obtain ⟨next, next_ok, nextVal⟩ := Library.usize_add_ok offset 1#usize
            (by have := usize_le_max f.len; have : (1#usize).val = 1 := rfl; omega)
          have one : (1#usize).val = 1 := rfl
          obtain ⟨went, rest⟩ := ih next (flightRunAt lw f offset.val).end (by omega)
          exact ⟨went, .step before inside found (Nat.le_of_not_lt starts) once next_ok rest⟩
      · exact ⟨_, .short before (Nat.le_of_not_lt inside)⟩
    · exact ⟨_, .covered before⟩

/-- A question to the packet table with the arguments of `Flight::sent_once`: SND.UNA, SEG.ACK and
where our FIN is. -/
abbrev TableLookup := ∀ {E : Type}, core.convert.AsRef E (Slice assemble.Run) →
  core.convert.AsMut E (Slice assemble.Run) → flight.Flight E → U64 → U64 → U64 → Result U64

/-- What `Flight::sent_once` answers, exactly: it gives the time `sentAt` if and only if an ACK from
`una` to `ack` covers the packet at `una` whole, the table has `sentAt` as that packet's send time,
and it has a send time for every other octet of text the ACK covers (`SentOnceFrom`). In every other
case it answers `RESENT`. That a packet with a send time went once is `sent_once_history_rfc`.

`RESENT` does not say that a segment went more than once. It is also the answer when the table does
not hold an octet: a full table lets small packets go, and an octet missing from it may have been
sent once. -/
def AnswersSentOnce (lookup : TableLookup) : Prop :=
  ∀ {E : Type} {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)} {lw : PoolProofs.Lawful eR eM}
    {f : flight.Flight E} {iss snd maxBound textBound : Nat},
    FlightWf lw f iss snd maxBound textBound → maxBound ≤ seq.LIMIT.val → ∀ una ack finAt : U64,
    ∃ answer, lookup eR eM f una ack finAt = ok answer ∧
      ∀ sentAt, sentAt ≠ flight.RESENT →
        (answer = sentAt ↔ ∃ first last, SentOnceFrom lw f una ack finAt sentAt first last)

theorem sent_once_rfc : AnswersSentOnce (@flight.Flight.sent_once) := by
  intro E eR eM lw f iss snd maxBound textBound hwf hlim una ack finAt
  have answers {sentAt : U64} (run : SentOnceRun eR eM f una ack finAt sentAt) :=
    (flight_sent_once_effect eR eM f una ack finAt sentAt).mpr run
  have least : (lesser ack finAt).val = min ack.val finAt.val := lesser_val ack finAt
  have none_ (wrong : ∀ {sentAt first last}, ¬ SentOnceFrom lw f una ack finAt sentAt first last)
      (sentAt : U64) (known : sentAt ≠ flight.RESENT) :
      flight.RESENT = sentAt ↔ ∃ first last, SentOnceFrom lw f una ack finAt sentAt first last :=
    iff_of_false known.symm fun ⟨_, _, from_⟩ => wrong from_
  by_cases none : lesser ack finAt ≤ una
  · have noneVal : (lesser ack finAt).val ≤ una.val := none
    exact ⟨_, answers (.no_text none), none_ fun from_ => by
      have := from_.high; have := from_.acked; have := from_.text; omega⟩
  by_cases resent : finAt ≤ ack ∧ f.fin_resent = true
  · exact ⟨_, answers (.fin_resent none resent.1 resent.2), none_ fun from_ =>
      Bool.false_ne_true ((from_.fin_once resent.1).symm.trans resent.2)⟩
  obtain ⟨first, first_ok, firstLe, before, after⟩ := flight_first_after_total hwf una
  obtain ⟨went, went_ok⟩ := flight_went_once_total hwf first una (lesser ack finAt)
  have walk := (flight_went_once_effect eR eM f first una (lesser ack finAt) went).mp went_ok
  have timed := went_once_timed hwf walk before after
  cases went with
  | false =>
    exact ⟨_, answers (.broken none resent first_ok went_ok), none_ fun from_ =>
      Bool.false_ne_true (timed.mpr fun y low high =>
        from_.timed y low (by omega) (by omega))⟩
  | true =>
    have text : una.val < (lesser ack finAt).val := Nat.lt_of_not_le none
    have ⟨inside, starts, once⟩ : first.val < f.len.val ∧
        (flightRunAt lw f first.val).start.val ≤ una.val ∧
        (flightRunAt lw f first.val).sent_at ≠ flight.RESENT := by
      cases walk with
      | covered reached => exact (reached text).elim
      | step _ inside found starts once =>
        have insideVal : first.val < f.len.val := inside
        cases Library.ok_inj ((flight_group_ok hwf.cap first insideVal).symm.trans found)
        exact ⟨insideVal, starts, once⟩
    have found := flight_group_ok hwf.cap first inside
    have ends := after first.val (Nat.le_refl _) inside
    obtain ⟨positive, short, filled, whole, inMax, _⟩ := hwf.groups_wf first.val inside
    obtain ⟨run, packet_ok, startLow, _, runEnd, runLen, aligned, _, holds⟩ :=
      packet_run_packet_total (flightRunAt lw f first.val) una positive short filled whole
        (Nat.le_trans inMax hlim) ends
    obtain ⟨runStart, past⟩ := holds starts
    have packet : HasPacket lw f (flightRunAt lw f first.val).sent_at run.start.val run.end.val :=
      ⟨once, _, mem_flightGroups.mpr ⟨first.val, inside, rfl⟩, rfl, startLow, runEnd, by omega, aligned⟩
    by_cases covers : run.end ≤ lesser ack finAt
    · have coversVal : run.end.val ≤ (lesser ack finAt).val := covers
      refine ⟨_, answers (.packet none resent first_ok went_ok found packet_ok covers),
        fun sentAt _ => ⟨?_, fun ⟨_, _, from_⟩ =>
          (packet.unique hwf from_.packet runStart past from_.low from_.high).1⟩⟩
      rintro rfl
      exact ⟨_, _, packet, runStart, past, by omega, by omega,
        fun y low acked text => timed.mp rfl y low (by omega),
        fun all => Bool.eq_false_iff.mpr fun again => resent ⟨all, again⟩⟩
    · have coversVal : ¬ run.end.val ≤ (lesser ack finAt).val := covers
      exact ⟨_, answers (.cut none resent first_ok went_ok found packet_ok covers), none_ fun from_ => by
        have := (packet.unique hwf from_.packet runStart past from_.low from_.high).2
        have := from_.acked
        have := from_.text
        omega⟩

/-- The table holds no packet at our SYN, so an ACK of the SYN learns no send time from it. -/
theorem flight_sent_once_syn (hwf : FlightWf lw f iss snd maxBound textBound)
    (hlim : maxBound ≤ seq.LIMIT.val) {una : U64} (syn : una.val ≤ iss) (ack finAt : U64) :
    flight.Flight.sent_once eR eM f una ack finAt = ok flight.RESENT := by
  obtain ⟨sentAt, run, once⟩ := sent_once_rfc hwf hlim una ack finAt
  by_cases resent : sentAt = flight.RESENT
  · rw [run, resent]
  · obtain ⟨first, last, from_⟩ := (once sentAt resent).mp rfl
    have past := (from_.packet.bounds hwf).1
    have low := from_.low
    omega

end TcpLayerFlight
