import TcpLayer.Effect.Flight.AcknowledgeRetry
import TcpLayer.Effect.Flight.BeginRetry
import TcpLayer.Effect.Flight.RecordFin
import TcpLayer.Effect.Flight.SentOnce
import TcpLayer.Effect.Flight.WentOnce
import TcpLayer.Lemmas.Flight.AlikeAppend

/-! # Acknowledgments and the retry for a smaller path do the same in alike tables

So do the send time of what an ACK covers (`Flight::sent_once`) and the FIN packet (`Flight::record_fin`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpEffect TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerFlight

variable {E : Type _}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {lw : PoolProofs.Lawful eR eM} {one two one' two' : flight.Flight E} {size size' more : Nat}

/-- The marks of alike tables changed in the same way. -/
theorem Alike.marked (alike : Alike lw size size' more one two)
    (marks : one' = { one' with arena := one.arena, capacity := one.capacity, head := one.head, len := one.len, tail := one.tail })
    (same : two' = { one' with arena := two.arena, capacity := two.capacity, head := two.head }) :
    Alike lw size size' more one' two' := by
  have tail : two.tail = one.tail := by rw [alike.marks]
  rw [same, marks]
  refine ⟨⟨alike.cap.cap_ok⟩, ⟨by simpa only [alike.len] using alike.cap'.cap_ok⟩, fun i here => ?_, rfl, alike.places,
    alike.places', alike.room⟩
  have old := alike.runs i here
  simpa only [flightRunAt, alike.len, tail] using old

theorem Alike.cancel (alike : Alike lw size size' more one two) (run : flight.Flight.cancel_retry one = ok one')
    (run' : flight.Flight.cancel_retry two = ok two') : Alike lw size size' more one' two' := by
  rw [flight_cancel_retry_eq] at run run'
  obtain rfl := Library.ok_inj run
  obtain rfl := Library.ok_inj run'
  exact alike.marked rfl (by rw [alike.marks])

theorem Alike.begin_retry (alike : Alike lw size size' more one two) {una max mss : U64} {fin : Bool}
    (run : flight.Flight.begin_retry eR eM one una max mss fin = ok one')
    (run' : flight.Flight.begin_retry eR eM two una max mss fin = ok two') : Alike lw size size' more one' two' := by
  suffices begun : ∀ {a b : flight.Flight E}, flight.Flight.discard_acked_groups eR eM one una = ok a →
      flight.Flight.discard_acked_groups eR eM two una = ok b →
      Alike lw size size' more { a with retry_at := una, retry_end := max, retry_fin := fin }
        { b with retry_at := una, retry_end := max, retry_fin := fin } by
    cases (flight_begin_retry_effect ..).mp run with
    | none_oversized discard_ok none_ cancel_ok =>
      cases (flight_begin_retry_effect ..).mp run' with
      | none_oversized discard_ok' _ cancel_ok' => exact (begun discard_ok discard_ok').cancel cancel_ok cancel_ok'
      | active discard_ok' some_ => cases Library.ok_inj (((begun discard_ok discard_ok').oversized none_).symm.trans some_)
    | active discard_ok some_ =>
      cases (flight_begin_retry_effect ..).mp run' with
      | none_oversized discard_ok' none_ => cases Library.ok_inj (((begun discard_ok discard_ok').oversized some_).symm.trans none_)
      | active discard_ok' => exact begun discard_ok discard_ok'
    | fin discard_ok =>
      cases (flight_begin_retry_effect ..).mp run' with
      | fin discard_ok' => exact begun discard_ok discard_ok'
  intro a b discard_ok discard_ok'
  have alike := alike.discard discard_ok discard_ok'
  exact alike.marked rfl (by rw [alike.marks])

theorem Alike.acknowledge_retry (alike : Alike lw size size' more one two) {una : U64} {still still' : Bool}
    (run : flight.Flight.acknowledge_retry eR eM one una = ok (still, one'))
    (run' : flight.Flight.acknowledge_retry eR eM two una = ok (still', two')) : still' = still ∧ Alike lw size size' more one' two' := by
  cases (flight_acknowledge_retry_effect ..).mp run with
  | empty discard_ok is_empty cancel_ok =>
    cases (flight_acknowledge_retry_effect ..).mp run' with
    | empty discard_ok' _ cancel_ok' => exact ⟨rfl, (alike.discard discard_ok discard_ok').cancel cancel_ok cancel_ok'⟩
    | past_end discard_ok' has_work | active_clear_pending discard_ok' has_work | active_keep_pending discard_ok' has_work =>
      rw [(alike.discard discard_ok discard_ok').marks] at has_work
      exact absurd is_empty has_work
  | past_end discard_ok has_work ge_end cancel_ok =>
    cases (flight_acknowledge_retry_effect ..).mp run' with
    | empty discard_ok' is_empty => rw [(alike.discard discard_ok discard_ok').marks] at is_empty; exact absurd is_empty has_work
    | past_end discard_ok' _ _ cancel_ok' => exact ⟨rfl, (alike.discard discard_ok discard_ok').cancel cancel_ok cancel_ok'⟩
    | active_clear_pending discard_ok' _ lt_end | active_keep_pending discard_ok' _ lt_end =>
      rw [(alike.discard discard_ok discard_ok').marks] at lt_end
      exact absurd ge_end lt_end
  | active_clear_pending discard_ok has_work lt_end max_ok acked =>
    cases (flight_acknowledge_retry_effect ..).mp run' with
    | empty discard_ok' is_empty => rw [(alike.discard discard_ok discard_ok').marks] at is_empty; exact absurd is_empty has_work
    | past_end discard_ok' _ ge_end => rw [(alike.discard discard_ok discard_ok').marks] at ge_end; exact absurd ge_end lt_end
    | active_keep_pending discard_ok' _ _ _ pending =>
      rw [(alike.discard discard_ok discard_ok').marks] at pending
      exact absurd acked pending
    | active_clear_pending discard_ok' _ _ max_ok' =>
      have alike := alike.discard discard_ok discard_ok'
      rw [alike.marks] at max_ok'
      cases Library.ok_inj (max_ok.symm.trans max_ok')
      exact ⟨rfl, alike.marked rfl (by rw [alike.marks])⟩
  | active_keep_pending discard_ok has_work lt_end max_ok pending =>
    cases (flight_acknowledge_retry_effect ..).mp run' with
    | empty discard_ok' is_empty => rw [(alike.discard discard_ok discard_ok').marks] at is_empty; exact absurd is_empty has_work
    | past_end discard_ok' _ ge_end => rw [(alike.discard discard_ok discard_ok').marks] at ge_end; exact absurd ge_end lt_end
    | active_clear_pending discard_ok' _ _ _ acked =>
      rw [(alike.discard discard_ok discard_ok').marks] at acked
      exact absurd acked pending
    | active_keep_pending discard_ok' _ _ max_ok' =>
      have alike := alike.discard discard_ok discard_ok'
      rw [alike.marks] at max_ok'
      cases Library.ok_inj (max_ok.symm.trans max_ok')
      exact ⟨rfl, alike.marked rfl (by rw [alike.marks])⟩

theorem Alike.went_once (alike : Alike lw size size' more one two) {offset : Usize} {at_ finish : U64} {out : Bool}
    (read : flight.Flight.went_once eR eM one offset at_ finish = ok out) :
    flight.Flight.went_once eR eM two offset at_ finish = ok out := by
  rw [flight_went_once_effect] at read ⊢
  have len := alike.len
  induction read with
  | covered reached => exact .covered reached
  | short before past => exact .short before (len ▸ past)
  | broken before within group_ok bad => exact .broken before (len ▸ within) (alike.group within group_ok) bad
  | step before within group_ok starts once next_ok _ ih =>
    exact .step before (len ▸ within) (alike.group within group_ok) starts once next_ok ih

/-- **An ACK takes the same round trip from alike tables.** -/
theorem Alike.sent_once (alike : Alike lw size size' more one two) {una ack fin_at out : U64}
    (read : flight.Flight.sent_once eR eM one una ack fin_at = ok out) :
    flight.Flight.sent_once eR eM two una ack fin_at = ok out := by
  have resent : two.fin_resent = one.fin_resent := by rw [alike.marks]
  have first_group {first : Usize} {group : flight.PacketRun} (text : ¬ lesser ack fin_at ≤ una)
      (went : flight.Flight.went_once eR eM one first una (lesser ack fin_at) = ok true)
      (group_ok : flight.Flight.group eR eM one first = ok group) : flight.Flight.group eR eM two first = ok group := by
    cases (flight_went_once_effect ..).mp went with
    | covered reached => exact absurd (Nat.not_lt.mp reached) text
    | step _ within => exact alike.group within group_ok
  rw [flight_sent_once_effect] at read ⊢
  cases read with
  | no_text none_ => exact .no_text none_
  | fin_resent text past again => exact .fin_resent text past (resent.trans again)
  | broken text once first_ok went =>
    exact .broken text (resent ▸ once) (alike.first_after first_ok) (alike.went_once went)
  | packet text once first_ok went group_ok packet_ok whole =>
    exact .packet text (resent ▸ once) (alike.first_after first_ok) (alike.went_once went) (first_group text went group_ok) packet_ok whole
  | cut text once first_ok went group_ok packet_ok inside =>
    exact .cut text (resent ▸ once) (alike.first_after first_ok) (alike.went_once went) (first_group text went group_ok) packet_ok inside

end TcpLayerFlight
