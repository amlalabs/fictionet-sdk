import Http1Engine.Effect.Overrun.Continue
import Http1Engine.Effect.Overrun.Message
import Http1Engine.Effect.Overrun.Response
import Http1Engine.Effect.Returns.ErrorTaken
import Http1Engine.Effect.Timeout.Drive
import Http1Engine.Effect.Timeout.Reserve

/-! # The engine's own work has the room it needs -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineRuns
open Http1EngineLengthBody (bind_eq_ok)
open Http1EnginePorts
open Http1EngineReturns (RunInv error_head_taken)
open Http1Spec.Ref (parseImfFixdate)

set_option autoImplicit false

namespace Http1Timeout

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable {s next : Http1 B H K C HEAD LINES PENDING USER WIRE}

private theorem date_valid {date} (run : rules.Http1.date aR aM cB hH kK cC s = ok date) :
    ∀ now ∈ date, (parseImfFixdate (Http1Bridge.sb now.to_slice)).isSome = true := by
  obtain ⟨_, _, rest⟩ := bind_eq_ok.mp run
  obtain ⟨clock, _, rest⟩ := bind_eq_ok.mp rest
  cases clock with
  | none => cases Result.ok_injective rest; simp
  | some now =>
    simp only [lift, bind_ok, Http1Rfc.SendDate.imf_fixdate_spec] at rest
    split at rest <;> cases Result.ok_injective rest
    · simp_all
    · simp

private theorem error_code (reason : fictionet_engine_http1.Error) :
    (400 ≤ (errorStatusVal reason).val ∧ (errorStatusVal reason).val ≤ 599) ∧
      errorStatusVal reason ≠ 426#u16 := by
  cases reason <;> decide

private theorem oldest_mem {r : connection.Rules PENDING} {row}
    (old : connection.Rules.oldest r = ok (some row)) : row ∈ r.rows.val := by
  cases (Http1EngineRules.oldest_iff ..).mp old with
  | empty _ eq | badStart _ _ eq => cases eq
  | some _ _ _ at_ eq => cases Option.some.inj eq; exact List.mem_of_getElem? at_

theorem error_fits {row} (inv : RunInv s) (live : s.connection.live = true)
    (server : s.server = true) (safe : WriterSafe s) (idle : s.encoder.state = .Idle)
    (old : connection.Rules.oldest s.rules = ok (some row))
    (run : rules.Http1.send_error aR aM cB hH kK cC s row = ok next) : Fits s next 2 4 := by
  cases (send_error_iff ..).mp run
  case noError | noExchange => subst next; simp [Fits]
  case encodeNone reason status req date e wrong found today head _ =>
    have limits := error_limits inv server
    rw [errorFits, ← safe.2.1.2] at limits
    simp only [Bool.and_eq_true, decide_eq_true_eq] at limits
    have asked := (oldest_suits inv live old found).asked server
    rw [Http1Bridge.Head.asked_spec, ok.injEq] at asked
    cases safe.1.2.2 row (oldest_mem old) reason status wrong
    refine absurd rfl (error_head_taken kK idle (date_valid aR aM cB hH kK cC today)
      (error_code reason).1 (error_code reason).2 ?_ limits.1.1 limits.1.2 limits.2 head)
    rw [← asked]
    split_ifs <;> rfl
  case commit pfxEmpty _ _ _ _ _ _ _ _ _ _ first _ _ resume drop start =>
    have := resume_fits aR aM cB hH kK cC resume
    have := drop_fits aR aM cB hH kK cC drop
    have := start_fits aR aM cB hH kK cC start
    cases pfxEmpty <;> grind only [Fits, → send_fits, ok.injEq]

private theorem tick_fits (run : rules.Http1.tick aR aM cB hH kK cC s = ok next) :
    Fits s next 1 0 := by
  cases (tick_iff ..).mp run <;> grind only [Fits, → emit_fits]

private theorem finish_fits (run : rules.Http1.finish_server aR aM cB hH kK cC s = ok next) :
    Fits s next 2 2 := by
  obtain ⟨_, half, finish⟩ := (finish_server_iff ..).mp run
  exact ((half_fits aR aM cB hH kK cC half).trans (finish_closure_fits aR aM cB hH kK cC finish)).mono
    (by simp) (by simp)

private theorem Fits.keeps {e w} (fits : Fits s next e w) (space : Space s 4) (events : e ≤ 3)
    (writes : w ≤ 4) : next.overrun = s.overrun :=
  (fits.mono events writes space.1 space.2).1

private theorem stop_keeps (margin : Margin s)
    (run : rules.Http1.stop aR aM cB hH kK cC s = ok next) : next.overrun = s.overrun := by
  refine (stop_fits aR aM cB hH kK cC run ?_ ?_).1
  · have := margin.1; split at this <;> simp_all <;> omega
  · exact margin.2

theorem drive_keeps (inv : RunInv s) (live : s.connection.live = true) (safe : WriterSafe s)
    (agrees : Agrees s) (margin : Margin s)
    (wires : s.wire.len.val ≤ WIRE.val)
    (run : rules.Http1.drive aR aM cB hH kK cC s = ok (true, next)) : next.overrun = s.overrun := by
  cases (drive_iff ..).mp run
  case none => contradiction
  case sendErrorNone | continueNowNone => subst next; rfl
  case timeout call => exact stop_keeps aR aM cB hH kK cC margin call
  case tick _ own call =>
    have := own_work_room aR aM cB hH kK cC _ _ own
    exact (tick_fits aR aM cB hH kK cC call (by omega) wires).1
  case finishServer _ own call =>
    have room := duty aR aM cB hH kK cC own (by simp) (by simp)
    exact (finish_fits aR aM cB hH kK cC call).keeps room.1 (by simp) (by simp)
  case sendError _ _ own old call =>
    obtain ⟨room, ready⟩ := duty aR aM cB hH kK cC own (by simp) (by simp)
    have server : s.server = true := by cases (own_work_iff ..).mp own <;> grind only
    exact (error_fits aR aM cB hH kK cC inv live server safe (agrees.1 ready) old call).keeps room
      (by simp) (by simp)
  case continueNow _ _ own old call =>
    obtain ⟨room, ready⟩ := duty aR aM cB hH kK cC own (by simp) (by simp)
    have owed : s.server = true ∧ connection.Rules.owed s.rules = ok .Continue := by
      cases (own_work_iff ..).mp own <;> grind only
    have due := (rules_owed_continue_facts _ _ old owed.2).continue_due
    exact (continue_fits aR aM cB hH kK cC (continue_ready inv live owed.1 old due safe
      ⟨rfl, rfl, rfl⟩ (agrees.1 ready)) call).keeps room (by simp) (by simp)

theorem transport_keeps (queues : RetryQueues s) (wide : 0 < WIRE.val)
    (room : rules.Http1.room aR aM cB hH kK cC s rules.RULE_EVENTS 0#usize = ok true)
    (run : rules.Http1.transport_failed aR aM cB hH kK cC s = ok next) :
    next.overrun = s.overrun := by
  rw [room_count, rules.RULE_EVENTS] at room
  obtain ⟨events, wires⟩ : s.user.len.val + 3 ≤ USER.val ∧ s.wire.len.val ≤ WIRE.val := room
  obtain ⟨turn⟩ := (transport_failed_iff ..).mp run
  have told := ((abandon_fits aR aM cB hH kK cC turn.hab).1.mono (e' := 1) (w' := 0)
    (by split <;> simp) le_rfl) (by omega) (by omega)
  obtain ⟨_, held⟩ := (abandon_response_retryQueues aR aM cB hH kK cC queues turn.hab).2.holds
  have empty := (drain_wire held held.1 turn.hloop).1
  have shut := close_fits aR aM cB hH kK cC turn.hcl (by dsimp only; omega)
    (by dsimp only; simp at empty; omega)
  exact shut.1.trans told.1

end Http1Timeout
