import TcpLayer.Effect.Output.FinFits
import Library
import FictionetLayerTcp
import TcpLayer.Effect.Output.PlanSyn
import TcpLayer.Effect.Output.SegmentOrNothing

/-! # `Conn::plan_syn_received`, the one place proofs read it

The SYN-RECEIVED planner: the SYN,ACK while SND.NXT is ISS (through
`plan_syn`); else the queued FIN,ACK at SND.NXT when the send buffer is
empty (RFC 9293 section 3.10.4); else what `plan_ack` plans.

`plan_syn_received_effect` states a run as `PlanSynReceivedRun`, one constructor per
outcome. It is the only proof that unfolds
`output.Conn.plan_syn_received`. Build a run with
`(plan_syn_received_effect …).mpr (.fin past queued empty)`; read one with
`cases (plan_syn_received_effect …).mp h with | syn … | fin … | ack …`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Library (bind_ok_inv)

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- What a run of `plan_syn_received` answered. -/
inductive PlanSynReceivedRun (self : conn.Conn B E) : output.Planned → Prop
  | syn {o : Option output.Plan} {r : output.Planned}
      (atIss : self.incarnation.send.next = self.incarnation.send.iss)
      (syn : output.Conn.plan_syn iR iM eR eM self (arrive.SYN ||| arrive.ACK) = ok o)
      (seg : output.segment_or_nothing o = ok r) :
      PlanSynReceivedRun self r
  | fin (past : self.incarnation.send.next ≠ self.incarnation.send.iss)
      (queued : self.incarnation.send.fin = .Queued) (empty : self.send_buffer.len = 0#usize)
      (fits : finFits self self.incarnation.send.next = true) :
      PlanSynReceivedRun self
        (.Segment { seq := self.incarnation.send.next, text := 0#u64, flags := arrive.FIN ||| arrive.ACK })
  | ack {o : Option output.Plan} {r : output.Planned}
      (past : self.incarnation.send.next ≠ self.incarnation.send.iss)
      (noFin : self.incarnation.send.fin = .Queued → self.send_buffer.len = 0#usize →
        finFits self self.incarnation.send.next = false)
      (ack : output.Conn.plan_ack iR iM eR eM self = ok o)
      (seg : output.segment_or_nothing o = ok r) :
      PlanSynReceivedRun self r

theorem plan_syn_received_to_run {self : conn.Conn B E} {r : output.Planned}
    (h : output.Conn.plan_syn_received iR iM eR eM self = ok r) : PlanSynReceivedRun iR iM eR eM self r := by
  unfold output.Conn.plan_syn_received at h
  split at h
  · rename_i atIss
    obtain ⟨i, lifted, h⟩ := bind_ok_inv h
    cases Result.ok_injective lifted
    obtain ⟨o, syn, seg⟩ := bind_ok_inv h
    exact .syn atIss syn seg
  · rename_i past
    -- the FIN state read: the row is rebuilt with the state it read
    split at h
    all_goals rename_i read
    · rw [← read, bind_ok] at h
      have ack : (do let o ← output.Conn.plan_ack iR iM eR eM self; output.segment_or_nothing o) = ok r := h
      obtain ⟨o, ack, seg⟩ := bind_ok_inv ack
      exact .ack past (fun e => by rw [read] at e; cases e) ack seg
    · rw [← read, bind_ok] at h
      have tail : (if self.send_buffer.len = 0#usize then
          (do let b1 ← output.Conn.fin_fits iR iM eR eM self self.incarnation.send.next
              if b1 then (do
                let i ← lift (arrive.FIN ||| arrive.ACK)
                ok (output.Planned.Segment { seq := self.incarnation.send.next, text := 0#u64, flags := i }))
              else (do let o ← output.Conn.plan_ack iR iM eR eM self; output.segment_or_nothing o))
          else (do let o ← output.Conn.plan_ack iR iM eR eM self; output.segment_or_nothing o)) = ok r := h
      split at tail
      · rename_i empty
        rw [fin_fits_eq, bind_ok] at tail
        cases fits : finFits self self.incarnation.send.next with
        | true =>
          simp only [fits, ↓reduceIte, lift, bind_ok] at tail
          cases Result.ok_injective tail
          exact .fin past read empty fits
        | false =>
          simp only [fits, Bool.false_eq_true, ↓reduceIte] at tail
          obtain ⟨o, ack, seg⟩ := bind_ok_inv tail
          exact .ack past (fun _ _ => fits) ack seg
      · rename_i full
        obtain ⟨o, ack, seg⟩ := bind_ok_inv tail
        exact .ack past (fun _ empty => absurd empty full) ack seg
    · rw [bind_ok] at h
      have ack : (do let o ← output.Conn.plan_ack iR iM eR eM self; output.segment_or_nothing o) = ok r := h
      obtain ⟨o, ack, seg⟩ := bind_ok_inv ack
      exact .ack past (fun e => by rw [read] at e; cases e) ack seg

theorem plan_syn_received_of_run {self : conn.Conn B E} {r : output.Planned}
    (run : PlanSynReceivedRun iR iM eR eM self r) : output.Conn.plan_syn_received iR iM eR eM self = ok r := by
  unfold output.Conn.plan_syn_received
  cases run with
  | syn atIss syn seg => simp only [atIss, ↓reduceIte, lift, bind_ok, syn, seg]
  | fin past queued empty fits =>
    simp only [past, ↓reduceIte]
    split
    all_goals rename_i read
    · rw [queued] at read; cases read
    · rw [← read]
      have tail : (if self.send_buffer.len = 0#usize then
          (do let b1 ← output.Conn.fin_fits iR iM eR eM self self.incarnation.send.next
              if b1 then (do
                let i ← lift (arrive.FIN ||| arrive.ACK)
                ok (output.Planned.Segment { seq := self.incarnation.send.next, text := 0#u64, flags := i }))
              else (do let o ← output.Conn.plan_ack iR iM eR eM self; output.segment_or_nothing o))
          else (do let o ← output.Conn.plan_ack iR iM eR eM self; output.segment_or_nothing o)) =
          ok (.Segment { seq := self.incarnation.send.next, text := 0#u64, flags := arrive.FIN ||| arrive.ACK }) := by
            simp only [empty, fin_fits_eq, fits, ↓reduceIte, lift, bind_ok]
      rw [bind_ok]
      exact tail
    · rw [queued] at read; cases read
  | ack past noFin ack seg =>
    simp only [past, ↓reduceIte]
    have acked : (do let o ← output.Conn.plan_ack iR iM eR eM self; output.segment_or_nothing o) = ok r := by
      simp only [ack, bind_ok, seg]
    split
    all_goals rename_i read
    · rw [← read, bind_ok]; exact acked
    · rw [← read, bind_ok]
      have tail : (if self.send_buffer.len = 0#usize then
          (do let b1 ← output.Conn.fin_fits iR iM eR eM self self.incarnation.send.next
              if b1 then (do
                let i ← lift (arrive.FIN ||| arrive.ACK)
                ok (output.Planned.Segment { seq := self.incarnation.send.next, text := 0#u64, flags := i }))
              else (do let o ← output.Conn.plan_ack iR iM eR eM self; output.segment_or_nothing o))
          else (do let o ← output.Conn.plan_ack iR iM eR eM self; output.segment_or_nothing o)) = ok r := by
        by_cases empty : self.send_buffer.len = 0#usize
        · simp only [empty, fin_fits_eq, noFin read empty, Bool.false_eq_true, ↓reduceIte, bind_ok, acked]
        · simp only [empty, ↓reduceIte, acked]
      exact tail
    · rw [bind_ok]; exact acked

/-- `plan_syn_received`, stated once: a run answers `r` exactly when `PlanSynReceivedRun` says so. -/
theorem plan_syn_received_effect (self : conn.Conn B E) (r : output.Planned) :
    output.Conn.plan_syn_received iR iM eR eM self = ok r ↔ PlanSynReceivedRun iR iM eR eM self r :=
  ⟨plan_syn_received_to_run iR iM eR eM, plan_syn_received_of_run iR iM eR eM⟩

/-- While SND.NXT is ISS, `plan_syn_received` plans the SYN,ACK at ISS. -/
theorem plan_syn_received_at_iss {self : conn.Conn B E}
    (atIss : self.incarnation.send.next = self.incarnation.send.iss) :
    output.Conn.plan_syn_received iR iM eR eM self =
      ok (.Segment { seq := self.incarnation.send.iss, text := 0#u64, flags := arrive.SYN ||| arrive.ACK }) :=
  (plan_syn_received_effect iR iM eR eM self _).mpr
    (.syn atIss (plan_syn_at_iss iR iM eR eM _ atIss)
      (segment_or_nothing_eq _))

end TcpEffect
