import Http1Engine.Effect.Http1.RetryOffers
import Http1Engine.Effect.Http1.RetryOfferInit
import Http1Engine.Effect.Http1.RetryPending
import Http1Engine.Effect.Http1.RetryEncoderSafe
import Http1Engine.Effect.Http1.RetryQueuePublic

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (Ok ok_eq_ok bind_eq_ok)
open Http1EngineRuns

set_option autoImplicit false

namespace Http1EnginePorts

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable {s next : Http1 B H K C HEAD LINES PENDING USER WIRE}

/- The last chunk can consult the saved head. On the client, finishing
   can also mark the current request as sent in the pending ring. -/
def WriterSafe (s : Engine) : Prop :=
  PendingFits s.rules ∧ EncoderSafe s.encoder ∧ Offers HEAD s.exchanges ∧ Offer.Ready s.decoder

namespace WriterSafe

theorem send {w} (run : rules.Http1.send aR aM cB hH kK cC s w = ok next) :
    WriterSafe s → WriterSafe next := by
  cases (send_iff aR aM cB hH kK cC _ _ _).mp run <;> subst next <;> exact id

theorem emit {ev} (run : rules.Http1.emit aR aM cB hH kK cC s ev = ok next) :
    WriterSafe s → WriterSafe next := by
  cases (emit_iff aR aM cB hH kK cC _ _ _).mp run <;> subst next <;> exact id

theorem abandon (run : rules.Http1.abandon_response aR aM cB hH kK cC s = ok next) :
    WriterSafe s → WriterSafe next := by
  cases (abandon_response_iff aR aM cB hH kK cC _ _).mp run <;>
    grind only [WriterSafe, → emit]

theorem half (run : rules.Http1.half_close aR aM cB hH kK cC s = ok next) :
    WriterSafe s → WriterSafe next := by
  cases (half_close_iff aR aM cB hH kK cC _ _).mp run <;>
    grind only [WriterSafe, → send, PendingFits, ok.injEq, Http1EngineRules.rules_half_close_eq]

theorem active (run : rules.Http1.active aR aM cB hH kK cC s = ok next) :
    WriterSafe s → WriterSafe next := by
  rw [active_eq, ok.injEq] at run
  subst next
  exact id

private theorem cancelLoop :
    ∀ (s : Engine) (left : Usize), Ok (rules.Http1.cancel_requests_loop aR aM cB hH kK cC s left)
      (fun next => WriterSafe s → WriterSafe next) := by
  apply rules.Http1.cancel_requests_loop.fixpoint_induct aR aM cB hH kK cC
    (motive := fun f => ∀ s left, Ok (f s left) (fun next => WriterSafe s → WriterSafe next))
  · exact Ok.admissible2 (fun s _ next => WriterSafe s → WriterSafe next)
  · intro f ih s left next run held
    dsimp only at run
    split at run
    · refine (bind_eq_ok.mp run).elim fun pair step => ?_
      obtain ⟨_, following⟩ := step
      obtain ⟨item, q⟩ := pair
      obtain ⟨mid, moved, following⟩ := bind_eq_ok.mp following
      obtain ⟨remaining, _, later⟩ := bind_eq_ok.mp following
      apply ih mid remaining next later
      rcases item with _ | (_ | _ | _) <;> grind only [ok.injEq, WriterSafe, → send]
    · obtain rfl := ok_eq_ok.mp run
      exact held

theorem cancel (run : rules.Http1.cancel_requests aR aM cB hH kK cC s = ok next) :
    WriterSafe s → WriterSafe next := by
  cases (cancel_requests_iff aR aM cB hH kK cC _ _).mp run with
  | popped mid loop _ _ _ _ eq | kept mid loop _ eq =>
    subst next
    have := cancelLoop aR aM cB hH kK cC _ _ mid loop
    exact this

private theorem clearPending (run : rules.Http1.clear_pending aR aM cB hH kK cC s = ok next) :
    WriterSafe s → WriterSafe next := by
  have loop : ∀ (s : Engine) (row : Usize), Ok (rules.Http1.clear_pending_loop s row)
      (fun next => WriterSafe s → WriterSafe next) := by
    apply rules.Http1.clear_pending_loop.fixpoint_induct
      (motive := fun f => ∀ s row, Ok (f s row) (fun next => WriterSafe s → WriterSafe next))
    · exact Ok.admissible2 (fun s _ next => WriterSafe s → WriterSafe next)
    · intro f ih s row next step held
      dsimp only at step
      split at step
      · obtain ⟨p, removed, step⟩ := bind_eq_ok.mp step
        obtain ⟨_, _, step⟩ := bind_eq_ok.mp step
        exact ih _ _ _ step ⟨held.1, held.2.1,
          Offers.remove (result := p.1) (t' := p.2) removed held.2.2.1, held.2.2.2⟩
      · obtain rfl := ok_eq_ok.mp step
        exact held
  rw [clear_pending_eq] at run
  exact loop _ _ _ run

theorem close (run : rules.Http1.close aR aM cB hH kK cC s = ok next) :
    WriterSafe s → WriterSafe next := by
  cases (close_iff aR aM cB hH kK cC _ _).mp run <;> rename_i tail
  all_goals
    have kept := clearPending aR aM cB hH kK cC tail.hclear
    have closed := tail.hr
    have sent := tail.hsend
    have emitted := tail.hemit
    grind only [WriterSafe, → cancel, → emit, → send,
      Http1EngineRules.rules_close_eq, ok.injEq, PendingFits]

theorem closure {waited}
    (run : rules.Http1.finish_closure aR aM cB hH kK cC s waited = ok next) :
    WriterSafe s → WriterSafe next := by
  cases (finish_closure_iff aR aM cB hH kK cC _ _).mp run <;> grind only [→ close]

theorem stop (run : rules.Http1.stop aR aM cB hH kK cC s = ok next) :
    WriterSafe s → WriterSafe next := by
  obtain ⟨t⟩ := stop_effect aR aM cB hH kK cC s next run
  exact fun h => closure aR aM cB hH kK cC t.finish_closure
    (half aR aM cB hH kK cC t.half_close (abandon aR aM cB hH kK cC t.abandon h))

theorem application {done}
    (run : rules.Http1.application_close aR aM cB hH kK cC s = ok (done, next)) :
    WriterSafe s → WriterSafe next := by
  rcases application_close_effect aR aM cB hH kK cC s next done run with ⟨_, rfl⟩ | ⟨_, stopped⟩
  · exact id
  · exact stop aR aM cB hH kK cC stopped

theorem finishServer (run : rules.Http1.finish_server aR aM cB hH kK cC s = ok next) :
    WriterSafe s → WriterSafe next := by
  obtain ⟨_, closed, finished⟩ := finish_server_effect aR aM cB hH kK cC s next run
  exact fun h => closure aR aM cB hH kK cC finished (half aR aM cB hH kK cC closed h)

theorem stopBody (run : rules.Http1.stop_body aR aM cB hH kK cC s = ok next) :
    WriterSafe s → WriterSafe next := by
  cases (stop_body_iff aR aM cB hH kK cC _ _).mp run <;>
    grind only [WriterSafe, → cancel, → send, → emit]

theorem transport (run : rules.Http1.transport_failed aR aM cB hH kK cC s = ok next) :
    WriterSafe s → WriterSafe next := by
  obtain ⟨t⟩ := (transport_failed_iff aR aM cB hH kK cC _ _).mp run
  intro h
  have := abandon aR aM cB hH kK cC t.hab h
  exact close aR aM cB hH kK cC t.hcl this

theorem handOver {hand} (run : rules.Http1.hand_over aR aM cB hH kK cC s hand = ok next) :
    WriterSafe s → WriterSafe next := by
  cases (hand_over_iff aR aM cB hH kK cC _ _ _).mp run <;> rename_i tail <;> cases tail <;>
    grind only [WriterSafe, → emit, Http1EngineRules.rules_end_requests_eq, ok.injEq, PendingFits]

theorem finishSending {w} (run : rules.Http1.finish_sending aR aM cB hH kK cC s w = ok next) :
    WriterSafe s → WriterSafe next := by
  cases (finish_sending_iff aR aM cB hH kK cC _ _ _).mp run <;>
    grind only [WriterSafe, → active, → half, → closure, → handOver, → PendingFits.requestSent, ok.injEq]

theorem closeEnd {done}
    (run : rules.Http1.send_close_delimited_end aR aM cB hH kK cC s = ok (done, next)) :
    WriterSafe s → WriterSafe next := by
  cases (send_close_delimited_end_iff aR aM cB hH kK cC _ _).mp run <;>
    grind only [WriterSafe, → half, → closure]

theorem sendEnd {trailers done}
    (run : rules.Http1.send_end aR aM cB hH kK cC s trailers = ok (done, next)) :
    WriterSafe s → WriterSafe next := by
  cases (send_end_iff aR aM cB hH kK cC _ _ _).mp run
  case run tail =>
    cases tail <;> grind only [WriterSafe, → send, → finishSending, → last_safe,
      → fields_safe, → finish_safe]
  all_goals grind only

private theorem sent {bytes length before}
    (t : SendDataSent aR aM cB hH kK cC s next bytes length before)
    (h : WriterSafe s) : WriterSafe next := by
  have first : WriterSafe t.s1 := by
    have encoded := content_safe kK h.2.1 t.hcont
    have pref := t.hs1
    split at pref
    · obtain ⟨_, _, sent⟩ := bind_eq_ok.mp pref
      exact send aR aM cB hH kK cC sent ⟨h.1, encoded, h.2.2⟩
    · rw [← ok_eq_ok.mp pref]
      exact ⟨h.1, encoded, h.2.2⟩
  have second := send aR aM cB hH kK cC t.hs2 first
  have encoded := content_end_safe kK second.2.1 t.hce
  apply active aR aM cB hH kK cC t.hact
  have suffix := t.hs3
  unfold sendDataSuffix at suffix
  split at suffix
  · split at suffix
    · obtain ⟨_, _, sent⟩ := bind_eq_ok.mp suffix
      exact send aR aM cB hH kK cC sent ⟨second.1, encoded, second.2.2⟩
    · rw [← ok_eq_ok.mp suffix]
      exact ⟨second.1, encoded, second.2.2⟩
  · rw [← ok_eq_ok.mp suffix]
    exact ⟨second.1, encoded, second.2.2⟩

theorem sendData {bytes done}
    (run : rules.Http1.send_data aR aM cB hH kK cC s bytes = ok (done, next)) :
    WriterSafe s → WriterSafe next := by
  cases (send_data_iff aR aM cB hH kK cC _ _ _).mp run
  case noneSent t _ | someKeep t _ | someFinish t _ _ _ _ _ =>
    have := sent aR aM cB hH kK cC t
    grind only [WriterSafe, → finish_safe, → finishSending]
  all_goals grind only [WriterSafe, → content_safe]

end WriterSafe
end Http1EnginePorts
