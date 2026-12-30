import Http1Engine.Refusals
import Http1Engine.Effect.Http1.TimeoutDeadline
import Http1Engine.Effect.Http1.ReadMessage
import Http1Engine.Effect.Http1.EndOfStream
import Http1Engine.Effect.Http1.Advance
import Http1Engine.Effect.Http1.Receive

/-! # A server reads a waiting head on its first eligible move -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineRuns Http1Timeout

set_option autoImplicit false

namespace Http1Reports

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

variable {s next : Http1 B H K C HEAD LINES PENDING USER WIRE}

private theorem ready (due : HeadDue aR aM cB hH kK cC s) (server : s.server = true) :
    rules.Http1.readable aR aM cB hH kK cC s = ok true := by
  have space := due.events
  have bound : USER.val ≤ Usize.max := by scalar_tac
  obtain ⟨ends, add, count⟩ := Http1Bridge.usize_add_ok s.rules.pending 2#usize (by
    simp only [UScalar.ofNatCore_val_eq]; omega)
  have room : rules.Http1.read_room aR aM cB hH kK cC s = ok true := by
    apply (read_room_iff ..).mpr
    refine .checked due.pulled ends add ((room_count ..).mpr ⟨?_, by simpa [rules.READ_WRITES] using due.writes⟩)
    simp [readRoomEvents, rules.HEAD_EVENTS] at count ⊢
    split <;> scalar_tac
  apply (readable_iff ..).mpr
  refine .head room due.head ((message_ready_iff ..).mpr ?_)
  rcases due.input with ⟨held, n, seg, rest⟩ | ⟨seg, ⟨ending, ended⟩, fresh, -⟩
  · obtain ⟨len, unread, exchange⟩ := rest
    have data : (decide (held.at < n) || s.reading.again) = true := by simpa using unread
    cases started : s.reading.started
    · have free := exchange.resolve_left (by simp [started])
      refine .unstartedServer held n false seg len data started server ?_ ?_
      · simp [Http1EngineRules.rules_full_eq, not_le_of_gt free]
      · simp [messageReadyReadOk, due.head]
    · exact .started held n seg len data started (by simp [messageReadyReadOk, due.head])
  · exact .noSegment seg (by simp [rules.Http1.end_ready, ended, fresh])

private theorem moved {did} (due : HeadDue aR aM cB hH kK cC s)
    (read : rules.Http1.read_message aR aM cB hH kK cC s = ok (did, next)) :
    did = true := by
  cases (read_message_iff ..).mp read with
  | eos empty run =>
    rcases due.input with ⟨_, _, seg, -⟩ | ⟨_, ⟨_, ended⟩, fresh, -⟩
    · rw [empty] at seg; cases seg
    cases (end_of_stream_iff ..).mp run with
    | notEnded other _ => simp [ended] at other
    | alreadySettled _ _ settled _ => rw [fresh] at settled; cases settled
    | ran _ _ _ _ _ _ _ eq => exact (Prod.mk.inj eq).1
  | release held n seg len ge off _ =>
    rcases due.input with ⟨_, _, he, rest⟩ | ⟨empty, -⟩
    · obtain ⟨size, data, -⟩ := rest
      cases Option.some.inj (seg.symm.trans he)
      cases Result.ok_injective (len.symm.trans size)
      simp [not_lt_of_ge ge, off] at data
    · rw [empty] at seg; cases seg
  | extra | stepped | startedServer | startedClient =>
    rename_i eq
    exact (Prod.mk.inj eq).1

theorem progress {did} (server : s.server = true)
    (ran : rules.Http1.advance aR aM cB hH kK cC s = ok (did, next))
    (report : Reports s next (decision aR aM cB hH kK cC s))
    (due : HeadDue aR aM cB hH kK cC s) :
    rules.Http1.advance aR aM cB hH kK cC s = ok (true, next) ∧
    rules.Http1.read_message aR aM cB hH kK cC s = ok (true, next) ∧
    Reports s next (inspect aR s) := by
  have check := ready aR aM cB hH kK cC due server
  have drive : rules.Http1.drive aR aM cB hH kK cC s = ok (false, s) :=
    (drive_iff ..).mpr (.none rfl rfl due.priority)
  have read : rules.Http1.read_message aR aM cB hH kK cC s = ok (did, next) := by
    cases http1_advance_effect aR aM cB hH kK cC s next did ran with
    | noop _ why => simp [due.live, due.transport] at why
    | transportFailed _ failed _ _ => exact (due.transport failed).elim
    | deadReleased dead _ => rw [due.live] at dead; cases dead
    | drove _ _ work => simp [drive] at work
    | received _ _ _ receive =>
      simpa only [rules.Http1.receive, check, bind_ok, ite_true, due.head] using receive
  have didMove := moved aR aM cB hH kK cC due read
  subst did
  refine ⟨ran, read, ?_⟩
  cases below : s.below <;> try exact (due.transport below).elim
  all_goals simpa [decision, due.live, below, drive, check, due.head, bind_ok, uncurry_apply_pair] using report

end Http1Reports
