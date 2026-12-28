import FictionetLayerTcp.Groups.flight_Flight_sent_once
import Library
import TcpLayer.Effect.Seq.Min64
import FictionetLayerTcp.Groups.flight_RESENT

/-! # `Flight::sent_once`, the one place proofs read it

When the first packet of text that an ACK from `una` to `ack` acknowledges
whole was sent (`packet`): `flight.RESENT` when the ACK covers no text
(`no_text`), when it covers all of it and the FIN went again (`fin_resent`),
when an octet is not in the table or went more than once (`broken`), and when
it ends inside the first packet (`cut`). `flight_sent_once_effect` states a run
as `SentOnceRun`; it is the only proof that unfolds `flight.Flight.sent_once`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {E : Type _}
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- What a run of `Flight::sent_once` answers. -/
inductive SentOnceRun (self : flight.Flight E) (una ack finAt : U64) : U64 → Prop
  /-- The ACK covers no text. -/
  | no_text (none : lesser ack finAt ≤ una) : SentOnceRun self una ack finAt flight.RESENT
  /-- The ACK covers all the text, and the FIN went more than once. -/
  | fin_resent (text : ¬ lesser ack finAt ≤ una) (past : finAt ≤ ack) (resent : self.fin_resent = true) :
      SentOnceRun self una ack finAt flight.RESENT
  /-- An octet of the text is not in the table, or went more than once. -/
  | broken {first : Usize} (text : ¬ lesser ack finAt ≤ una)
      (fin_once : ¬ (finAt ≤ ack ∧ self.fin_resent = true))
      (first_ok : flight.Flight.first_after eR eM self una = ok first)
      (went : flight.Flight.went_once eR eM self first una (lesser ack finAt) = ok false) :
      SentOnceRun self una ack finAt flight.RESENT
  /-- The ACK covers the packet at `una` whole. -/
  | packet {first : Usize} {group : flight.PacketRun} {run : assemble.Run}
      (text : ¬ lesser ack finAt ≤ una) (fin_once : ¬ (finAt ≤ ack ∧ self.fin_resent = true))
      (first_ok : flight.Flight.first_after eR eM self una = ok first)
      (went : flight.Flight.went_once eR eM self first una (lesser ack finAt) = ok true)
      (group_ok : flight.Flight.group eR eM self first = ok group)
      (packet_ok : flight.PacketRun.packet group una = ok run)
      (whole : run.end ≤ lesser ack finAt) :
      SentOnceRun self una ack finAt group.sent_at
  /-- The ACK ends inside that packet. -/
  | cut {first : Usize} {group : flight.PacketRun} {run : assemble.Run}
      (text : ¬ lesser ack finAt ≤ una) (fin_once : ¬ (finAt ≤ ack ∧ self.fin_resent = true))
      (first_ok : flight.Flight.first_after eR eM self una = ok first)
      (went : flight.Flight.went_once eR eM self first una (lesser ack finAt) = ok true)
      (group_ok : flight.Flight.group eR eM self first = ok group)
      (packet_ok : flight.PacketRun.packet group una = ok run)
      (inside : ¬ run.end ≤ lesser ack finAt) :
      SentOnceRun self una ack finAt flight.RESENT

/-- What the translation computes, with the text's walk written once. -/
private theorem sent_once_eq (self : flight.Flight E) (una ack finAt : U64) :
    flight.Flight.sent_once eR eM self una ack finAt =
      if lesser ack finAt ≤ una then ok flight.RESENT
      else if finAt ≤ ack ∧ self.fin_resent = true then ok flight.RESENT
      else (do
        let first ← flight.Flight.first_after eR eM self una
        let went ← flight.Flight.went_once eR eM self first una (lesser ack finAt)
        if went then do
          let group ← flight.Flight.group eR eM self first
          let run ← flight.PacketRun.packet group una
          if run.end ≤ lesser ack finAt then ok group.sent_at else ok flight.RESENT
        else ok flight.RESENT) := by
  unfold flight.Flight.sent_once
  rw [min64_eq, bind_ok]
  by_cases past : finAt ≤ ack <;> cases self.fin_resent <;>
    simp only [ge_iff_le, past, Bool.false_eq_true, and_true, and_false, ↓reduceIte]

/-- The effect lemma of `Flight::sent_once`. -/
theorem flight_sent_once_effect (self : flight.Flight E) (una ack finAt out : U64) :
    flight.Flight.sent_once eR eM self una ack finAt = ok out ↔
      SentOnceRun eR eM self una ack finAt out := by
  rw [sent_once_eq]
  constructor
  · intro h
    split at h
    · rename_i none
      cases Library.ok_inj h
      exact .no_text none
    · rename_i text
      split at h
      · rename_i resent
        cases Library.ok_inj h
        exact .fin_resent text resent.1 resent.2
      · rename_i fin_once
        obtain ⟨first, first_ok, h⟩ := Library.bind_ok_inv h
        obtain ⟨went, went_ok, h⟩ := Library.bind_ok_inv h
        cases went with
        | false =>
          cases Library.ok_inj h
          exact .broken text fin_once first_ok went_ok
        | true =>
          obtain ⟨group, group_ok, h⟩ := Library.bind_ok_inv h
          obtain ⟨run, packet_ok, h⟩ := Library.bind_ok_inv h
          split at h
          · rename_i whole
            cases Library.ok_inj h
            exact .packet text fin_once first_ok went_ok group_ok packet_ok whole
          · rename_i inside
            cases Library.ok_inj h
            exact .cut text fin_once first_ok went_ok group_ok packet_ok inside
  · intro run
    cases run with
    | no_text none => rw [ite_eq_left none]
    | fin_resent text past resent => rw [ite_eq_right text, ite_eq_left ⟨past, resent⟩]
    | broken text fin_once first_ok went =>
      rw [ite_eq_right text, ite_eq_right fin_once, first_ok, bind_ok, went, bind_ok]
      rfl
    | packet text fin_once first_ok went group_ok packet_ok whole =>
      rw [ite_eq_right text, ite_eq_right fin_once, first_ok, bind_ok, went, bind_ok, ite_eq_left rfl,
        group_ok, bind_ok, packet_ok, bind_ok, ite_eq_left whole]
    | cut text fin_once first_ok went group_ok packet_ok inside =>
      rw [ite_eq_right text, ite_eq_right fin_once, first_ok, bind_ok, went, bind_ok, ite_eq_left rfl,
        group_ok, bind_ok, packet_ok, bind_ok, ite_eq_right inside]

end TcpEffect
