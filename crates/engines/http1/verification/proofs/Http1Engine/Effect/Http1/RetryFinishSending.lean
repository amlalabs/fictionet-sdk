import Http1Engine.Effect.Http1.RetryQueueClose
import Http1Engine.Effect.Http1.FinishSending
import Http1Engine.Effect.Rules.RequestSent
import Http1Engine.Effect.Rules.ErrorStatus
import Http1BridgeSend
import Http1BridgeEncoder

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineRuns Http1EngineRules

set_option autoImplicit false

namespace Http1EnginePorts

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable {s : Http1 B H K C HEAD LINES PENDING USER WIRE}

private theorem send_held (held : ∃ items, QueueProofs.Holds s.wire items) (w : Wire B) :
    ∃ next, rules.Http1.send aR aM cB hH kK cC s w = ok next := by
  obtain ⟨items, valid⟩ := held
  have empty := QueueProofs.is_empty_spec s.wire items valid
  obtain ⟨answer, q, push, _⟩ := QueueProofs.push_spec s.wire items valid w
  unfold rules.Http1.send
  rw [empty, bind_ok]
  split
  · exact ⟨_, rfl⟩
  · rw [push, bind_ok]
    cases answer <;> exact ⟨_, rfl⟩

theorem send_returns (held : RetryQueues s) (w : Wire B) :
    ∃ next, rules.Http1.send aR aM cB hH kK cC s w = ok next :=
  send_held aR aM cB hH kK cC held.2.holds w

theorem emit_sized_returns (held : RetryQueues s) (ev : Event B)
    {n : Usize} (size : emitOctets aR ev = ok n) (fits : s.user_octets.val + n.val ≤ Usize.max)
    (room : emitParks ev = true → s.parked.val < Usize.max) :
    ∃ next, rules.Http1.emit aR aM cB hH kK cC s ev = ok next := by
  obtain ⟨items, valid⟩ := held.1
  obtain ⟨answer, q, push, _⟩ := QueueProofs.push_spec s.user items valid ev
  cases answer with
  | Err e => exact ⟨_, (emit_iff aR aM cB hH kK cC s _ ev).mpr (.overrun _ size e q push rfl)⟩
  | Ok u =>
    cases u
    obtain ⟨total, add, _⟩ := Http1Bridge.usize_add_ok s.user_octets n fits
    cases free : emitParks ev
    · exact ⟨_, (emit_iff aR aM cB hH kK cC s _ ev).mpr (.unparked _ size q push total add free rfl)⟩
    have space := room free
    obtain ⟨count, inc, _⟩ := Http1Bridge.usize_add_ok s.parked 1#usize (by scalar_tac)
    exact ⟨_, (emit_iff aR aM cB hH kK cC s _ ev).mpr (.parked _ size q push total add free count inc rfl)⟩

theorem emit_unparked_returns (held : RetryQueues s) (ev : Event B)
    {n : Usize} (size : emitOctets aR ev = ok n) (fits : s.user_octets.val + n.val ≤ Usize.max)
    (free : emitParks ev = false) :
    ∃ next, rules.Http1.emit aR aM cB hH kK cC s ev = ok next := by
  exact emit_sized_returns aR aM cB hH kK cC held ev size fits (by simp [free])

theorem emit_returns (held : RetryQueues s) (ev : Event B)
    (empty : emitOctets aR ev = ok 0#usize) (free : emitParks ev = false) :
    ∃ next, rules.Http1.emit aR aM cB hH kK cC s ev = ok next := by
  exact emit_unparked_returns aR aM cB hH kK cC held ev empty (by scalar_tac) free

theorem send_parked {next : Http1 B H K C HEAD LINES PENDING USER WIRE} {w : Wire B}
    (sent : rules.Http1.send aR aM cB hH kK cC s w = ok next) : next.parked = s.parked := by
  cases (send_iff aR aM cB hH kK cC _ _ _).mp sent <;> subst next <;> rfl

private theorem sent_held {s next : Engine} {w}
    (held : ∃ items, QueueProofs.Holds s.wire items)
    (sent : rules.Http1.send aR aM cB hH kK cC s w = ok next) :
    ∃ items, QueueProofs.Holds next.wire items := by
  cases (send_iff ..).mp sent <;> subst next
  case front => exact held
  all_goals rename_i push; exact push_holds held push

-- Cancellation temporarily removes the front before promoting the first control.
private theorem cancel_loop_returns {s : Engine} (held : ∃ items, QueueProofs.Holds s.wire items)
    (left : Usize) :
    ∃ next, rules.Http1.cancel_requests_loop aR aM cB hH kK cC s left = ok next ∧
      (∃ items, QueueProofs.Holds next.wire items) ∧ next.parked = s.parked := by
  rw [rules.Http1.cancel_requests_loop.eq_1]
  split
  · rename_i more
    obtain ⟨items, valid⟩ := held
    obtain ⟨q, pop, kept⟩ := QueueProofs.pop_spec s.wire items valid
    have middle : ∃ items, QueueProofs.Holds q items := ⟨_, kept⟩
    obtain ⟨n, sub, size⟩ := TableProofs.ok_of_spec
      (Usize.sub_spec (x := left) (y := 1#usize) (by simp at more; scalar_tac))
    rw [pop, bind_ok, uncurry_apply_pair]
    have again (w : Wire B) := send_held aR aM cB hH kK cC (s := { s with wire := q }) middle w
    cases items.head? with
    | none =>
      simp only [bind_ok, sub]
      exact cancel_loop_returns (s := { s with wire := q }) middle n
    | some w =>
      cases w with
      | Octets _ _ =>
        simp only [bind_ok, sub]
        exact cancel_loop_returns (s := { s with wire := q }) middle n
      | Finish =>
        obtain ⟨_, sent⟩ := again .Finish
        simp only [sent, bind_ok, sub]
        obtain ⟨_, loop, rest⟩ := cancel_loop_returns
          (sent_held aR aM cB hH kK cC (s := { s with wire := q }) middle sent) n
        exact ⟨_, loop, rest.1, rest.2.trans (send_parked aR aM cB hH kK cC (s := { s with wire := q }) sent)⟩
      | Close =>
        obtain ⟨_, sent⟩ := again .Close
        simp only [sent, bind_ok, sub]
        obtain ⟨_, loop, rest⟩ := cancel_loop_returns
          (sent_held aR aM cB hH kK cC (s := { s with wire := q }) middle sent) n
        exact ⟨_, loop, rest.1, rest.2.trans (send_parked aR aM cB hH kK cC (s := { s with wire := q }) sent)⟩
  · exact ⟨_, rfl, held, rfl⟩
termination_by left.val
decreasing_by all_goals simp_all only [bne_iff_ne]; scalar_tac

theorem cancel_returns (held : RetryQueues s) :
    ∃ next, rules.Http1.cancel_requests aR aM cB hH kK cC s = ok next ∧ next.parked = s.parked := by
  obtain ⟨mid, loop, kept⟩ := cancel_loop_returns aR aM cB hH kK cC
    (s := { s with front := cancelFront s.front }) held.2.holds s.wire.len
  have park := kept.right
  by_cases front : mid.front = none
  · obtain ⟨items, valid⟩ := kept.left
    obtain ⟨q, pop, _⟩ := QueueProofs.pop_spec mid.wire items valid
    exact ⟨_, (cancel_requests_iff aR aM cB hH kK cC s _).mpr (.popped mid loop front _ q pop rfl), park⟩
  · exact ⟨_, (cancel_requests_iff aR aM cB hH kK cC s _).mpr (.kept mid loop front rfl), park⟩

private theorem clear_returns (s : Engine) (row : Usize) :
    ∃ next, rules.Http1.clear_pending_loop s row = ok next := by
  rw [rules.Http1.clear_pending_loop.eq_1]
  split
  · obtain ⟨t, removed, _⟩ := TableProofs.remove_spec s.exchanges row
    obtain ⟨n, inc, size⟩ := Http1Bridge.usize_add_ok row 1#usize (by scalar_tac)
    rw [removed, bind_ok]
    simp only [inc, bind_ok]
    exact clear_returns { s with exchanges := t } n
  · exact ⟨_, rfl⟩
termination_by PENDING.val - row.val
decreasing_by scalar_tac

private theorem close_tail_returns (held : RetryQueues s) :
    ∃ next, Nonempty (CloseTail aR aM cB hH kK cC s next) := by
  obtain ⟨mid, clear⟩ := clear_returns
    { s with read := .Ended, write := .Ended, connection := { s.connection with live := false } } 0#usize
  have kept := clear_pending_core aR aM cB hH kK cC _ mid clear
  have safe : RetryQueues mid := by
    rw [RetryQueues, kept.user, kept.front, kept.wire, kept.wire_octets]
    exact held
  obtain ⟨sent, send⟩ := send_returns aR aM cB hH kK cC
    (s := { mid with rules := { mid.rules with stop_requests := true, stop_processing := true } })
    safe .Close
  obtain ⟨next, emit⟩ := emit_returns aR aM cB hH kK cC
    (send_retryQueues aR aM cB hH kK cC (by exact safe) send) .Closed rfl rfl
  exact ⟨next, ⟨{
    s2 := mid, hclear := clear, r := _, hr := rules_close_eq _,
    s3 := sent, hsend := send, hemit := emit }⟩⟩

theorem close_returns (held : RetryQueues s) :
    ∃ next, rules.Http1.close aR aM cB hH kK cC s = ok next := by
  cases side : s.server with
  | true =>
    obtain ⟨_, ⟨tail⟩⟩ := close_tail_returns aR aM cB hH kK cC held
    exact ⟨_, (close_iff aR aM cB hH kK cC _ _).mpr (.server side tail)⟩
  | false =>
    obtain ⟨mid, cancel, _⟩ := cancel_returns aR aM cB hH kK cC held
    have safe := cancel_requests_retryQueues aR aM cB hH kK cC held cancel
    have start : ∃ n, (if readIsBody mid.read || core.option.Option.is_some mid.abandoned then
        if mid.rules.first != 0#u64 then mid.rules.first - 1#u64 else ok mid.rules.first
        else ok mid.rules.first) = ok n := by
      split
      · split
        · rename_i h
          obtain ⟨n, sub, _⟩ := TableProofs.ok_of_spec
            (U64.sub_spec (x := mid.rules.first) (y := 1#u64) (by simp at h; scalar_tac))
          exact ⟨n, sub⟩
        · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    obtain ⟨n, fromEq⟩ := start
    obtain ⟨after, emit⟩ := emit_returns aR aM cB hH kK cC safe
      (.Recovery n (core.num.U64.wrapping_add mid.rules.first (UScalar.cast .U64 mid.rules.pending))
        mid.history.pipelined (if mid.history.pipelined then !mid.history.last_complete_closed else false)
        mid.history.last_complete_closed) rfl rfl
    obtain ⟨_, ⟨tail⟩⟩ := close_tail_returns aR aM cB hH kK cC
      (emit_retryQueues aR aM cB hH kK cC safe emit)
    exact ⟨_, (close_iff aR aM cB hH kK cC _ _).mpr
      (.client side mid cancel n fromEq after emit tail)⟩

theorem hand_over_returns (held : RetryQueues s) (hand : Handoff) :
    ∃ next, rules.Http1.hand_over aR aM cB hH kK cC s hand = ok next := by
  have tail {mid : Engine} (safe : RetryQueues mid) :
      ∃ next, Nonempty (HandOverTail aR aM cB hH kK cC mid next hand) := by
    obtain ⟨next, emit⟩ := emit_returns aR aM cB hH kK cC
      (s := { mid with
        rules := { mid.rules with stop_requests := true }, handed := true,
        connection := { mid.connection with live := false } })
      safe (.HandedOff hand.number hand.tunnel) rfl rfl
    exact ⟨next, ⟨{ r := _, hr := rules_end_requests_eq _, hemit := emit }⟩⟩
  obtain ⟨_, ⟨done⟩⟩ := tail held
  cases side : s.server with
  | true => exact ⟨_, (hand_over_iff aR aM cB hH kK cC _ _ _).mpr (.server side done)⟩
  | false =>
    by_cases idle : s.rules.pending = 0#usize
    · exact ⟨_, (hand_over_iff aR aM cB hH kK cC _ _ _).mpr (.clientIdle side idle done)⟩
    obtain ⟨after, emit⟩ := emit_returns aR aM cB hH kK cC held
      (.Recovery s.rules.first (core.num.U64.wrapping_add s.rules.first (UScalar.cast .U64 s.rules.pending))
        s.history.pipelined false true) rfl rfl
    obtain ⟨_, ⟨done⟩⟩ := tail (emit_retryQueues aR aM cB hH kK cC held emit)
    exact ⟨_, (hand_over_iff aR aM cB hH kK cC _ _ _).mpr (.clientPending side idle after emit done)⟩

theorem half_close_returns (held : RetryQueues s) :
    ∃ next, rules.Http1.half_close aR aM cB hH kK cC s = ok next := by
  by_cases ended : s.write = .Ended
  · exact ⟨_, (half_close_iff aR aM cB hH kK cC _ _).mpr
      (.alreadyEnded ended _ (rules_half_close_eq _) rfl)⟩
  obtain ⟨_, send⟩ := send_returns aR aM cB hH kK cC
    (s := { s with
      read := halfCloseRead s.connection.peer_ended, write := .Ended,
      rules := { s.rules with stop_requests := true, stop_processing := true }, last_activity := s.now })
    held .Finish
  exact ⟨_, (half_close_iff aR aM cB hH kK cC _ _).mpr
    (.sendFinish ended _ (rules_half_close_eq _) send)⟩

theorem finish_closure_returns (held : RetryQueues s) (waited : Bool := false) :
    ∃ next, rules.Http1.finish_closure aR aM cB hH kK cC s waited = ok next := by
  by_cases endNow : (s.connection.peer_ended || waited) = true ∧ s.write = .Ended
  · obtain ⟨_, close⟩ := close_returns aR aM cB hH kK cC held
    exact ⟨_, (finish_closure_iff aR aM cB hH kK cC _ _).mpr (.close endNow.1 endNow.2 close)⟩
  · exact ⟨_, (finish_closure_iff aR aM cB hH kK cC _ _).mpr (.keep endNow rfl)⟩

/-- A refusal carries the status of its reason. -/
def Replied (info : connection.Info) : Prop :=
  ∀ reason status, info.error = some (reason, status) → status = errorStatusVal reason

theorem Replied.clean {info : connection.Info} (fine : info.error = none) : Replied info := by
  simp [Replied, fine]

/-- The cursor stays in the ring and at most one full turn is occupied.
What a row says of a refusal is right. -/
def PendingFits (r : connection.Rules PENDING) : Prop :=
  r.start.val < PENDING.val ∧ r.pending.val ≤ PENDING.val ∧ ∀ info ∈ r.rows.val, Replied info

theorem PendingFits.row {r : connection.Rules PENDING} (fit : PendingFits r) (n : U64) :
    ∃ j, connection.Rules.row r n = ok j := by
  let offset := core.num.U64.wrapping_sub n r.first
  by_cases missed : offset ≥ UScalar.cast .U64 r.pending
  · exact ⟨_, (row_iff _ _ _).mpr (.missed missed rfl)⟩
  have small : offset.val < r.pending.val := by
    have lower := (UScalar.le_equiv _ _).not.mp missed
    simpa using lower
  have bound : (UScalar.cast .Usize offset).val ≤ PENDING.val := by
    rw [UScalar.cast_val_eq]
    exact (Nat.mod_le _ _).trans (small.le.trans fit.2.1)
  obtain ⟨_, slot⟩ := slot_returns r (UScalar.cast .Usize offset) fit.1 bound
  exact ⟨_, (row_iff _ _ _).mpr (.found missed slot)⟩

private theorem request_sent_returns {r : connection.Rules PENDING} (fit : PendingFits r) (n : U64) :
    ∃ next, connection.Rules.request_sent r n = ok next := by
  obtain ⟨j, read⟩ := fit.row n
  by_cases inside : j < PENDING
  · have len : j.val < r.rows.val.length := by
      rw [Http1Bridge.Encoder.array_length]
      exact (UScalar.lt_equiv _ _).mp inside
    exact ⟨_, (request_sent_iff _ _ _).mpr (.updated _ read inside _ (List.getElem?_eq_getElem len) rfl)⟩
  exact ⟨_, (request_sent_iff _ _ _).mpr (.missed _ read inside rfl)⟩

theorem finish_sending_returns (held : RetryQueues s) (fit : PendingFits s.rules) (w : Sending) :
    ∃ next, rules.Http1.finish_sending aR aM cB hH kK cC s w = ok next := by
  let active := { s with last_activity := s.now }
  have mark : ∃ r, (if active.server then ok active.rules else
      connection.Rules.request_sent active.rules w.number) = ok r := by
    split
    · exact ⟨_, rfl⟩
    · exact request_sent_returns fit w.number
  obtain ⟨r, update⟩ := mark
  have act := active_eq aR aM cB hH kK cC s
  cases closing : w.close.closing with
  | true =>
    obtain ⟨mid, half⟩ := half_close_returns aR aM cB hH kK cC (s := { active with rules := r }) held
    obtain ⟨_, fin⟩ := finish_closure_returns aR aM cB hH kK cC
      (half_close_retryQueues aR aM cB hH kK cC (by exact held) half)
    exact ⟨_, (finish_sending_iff aR aM cB hH kK cC _ _ _).mpr
      (.closing active mid r act update closing half fin)⟩
  | false =>
    cases pending : active.pending_handoff with
    | none =>
      exact ⟨_, (finish_sending_iff aR aM cB hH kK cC _ _ _).mpr
        (.ready active r act update closing pending rfl)⟩
    | some hand =>
      obtain ⟨_, pass⟩ := hand_over_returns aR aM cB hH kK cC
        (s := { active with write := .Ready, rules := r, pending_handoff := none }) held hand
      exact ⟨_, (finish_sending_iff aR aM cB hH kK cC _ _ _).mpr
        (.handOver active r hand act update closing pending pass)⟩

end Http1EnginePorts
