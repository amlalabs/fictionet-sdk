import Http1Engine.Effect.Timeout.Output
import Http1Engine.Effect.Rules.EmptyBody

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineRuns
open Http1EngineLengthBody (Pushed bind_eq_ok)
open fictionet_core (Time)
open Http1Timeout

set_option autoImplicit false

namespace Http1Timeout

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE
local notation "driver" => native (HEAD := HEAD) (LINES := LINES) (PENDING := PENDING)
  (USER := USER) (WIRE := WIRE) aR aM cB hH kK cC

variable {s next : Http1 B H K C HEAD LINES PENDING USER WIRE}

theorem continue_mark {row} (free : s.wire.len.val + 4 ≤ WIRE.val) (clean : Delivers s.read)
    (run : rules.Http1.continue_now aR aM cB hH kK cC s row = ok next) : Mark s next := by
  cases (continue_now_iff ..).mp run
  case sent =>
    rename_i act send
    rw [active_eq, ok.injEq] at act
    subst_vars
    have h := outgoing aR aM cB hH kK cC send (by dsimp only; omega)
    have count : occupied next = occupied s + 1 := h.count
    exact .wrote (.same h.write) (by rw [h.read]; exact clean) h.stamp (output_changed (by omega))
  all_goals subst next; exact quiet_mark clean

private theorem error_response {n kind bytes}
    (empty : rules.empty_body kind = ok true) (ready : s.write = .Ready)
    (free : s.wire.len.val + 3 ≤ WIRE.val)
    (run : rules.Http1.start_response aR aM cB hH kK cC s n true kind true bytes = ok next) :
    Halved s next := by
  cases (start_response_iff ..).mp run
  case emptyKeep => contradiction
  case body => rename_i bad _ _; cases Result.ok_injective (bad.symm.trans empty)
  case emptyClose =>
    rename_i act _ send _ half finish
    rw [active_eq, ok.injEq] at act
    subst_vars
    have h := outgoing aR aM cB hH kK cC send (by dsimp only; omega)
    have len := h.length
    dsimp only at len
    have post := half_result aR aM cB hH kK cC (by omega) half (by
      rw [h.write]; simpa only [ready, writeEnded] using finish)
    refine ⟨post.1, fun live => ?_⟩
    obtain ⟨read, stamp, moved⟩ := post.2 live
    exact ⟨read, stamp.trans h.now, lt_trans (by rw [h.count]; exact Nat.lt_succ_self _) moved⟩

theorem resume {connect}
    (run : rules.Http1.resume_after_connect aR aM cB hH kK cC s connect = ok next) :
    next.write = s.write ∧ next.now = s.now ∧ next.front = s.front ∧ next.wire = s.wire := by
  rw [resume_after_connect_eq, ok.injEq] at run
  split at run <;> grind only

theorem error_mark {row} (free : s.wire.len.val + 4 ≤ WIRE.val)
    (ready : s.write = .Ready) (clean : Delivers s.read)
    (run : rules.Http1.send_error aR aM cB hH kK cC s row = ok next) : Mark s next := by
  cases (send_error_iff ..).mp run
  case noError | noExchange => subst next; exact quiet_mark clean
  case encodeNone =>
    rename_i call
    have stop := closed aR aM cB hH kK cC call
    exact .dead stop.1 stop.2
  case commit =>
    rename_i s1 s2 s3 n r _ _ _ _ _ sentPre _ _ resumed drop start
    have pre : s1.write = .Ready ∧ s1.now = s.now ∧ occupied s ≤ occupied s1 ∧
        s1.wire.len.val ≤ s.wire.len.val + 1 := by
      split at sentPre
      · cases Result.ok_injective sentPre; exact ⟨ready, rfl, le_rfl, Nat.le_succ _⟩
      · have h := outgoing aR aM cB hH kK cC sentPre (by dsimp only; omega)
        exact ⟨h.write.trans ready, h.now, by rw [h.count]; exact Nat.le_succ _, h.length⟩
    obtain ⟨w, now, front, wire⟩ := resume aR aM cB hH kK cC resumed
    have d := (drop_frame aR aM cB hH kK cC drop).1
    have post := error_response aR aM cB hH kK cC (by
      cases row.asked <;> rfl) (d.write.trans (w.trans pre.1)) (by
        rw [d.wire, wire]; dsimp only; have := pre.2.2.2; omega) start
    apply Halved.mark
    refine ⟨post.1, fun live => ?_⟩
    obtain ⟨read, stamp, lt⟩ := post.2 live
    have eq : occupied s3 = occupied s1 := by simp only [occupied,d.wire,wire,d.front,front]
    exact ⟨read, stamp.trans (d.now.trans (now.trans pre.2.1)), lt_of_le_of_lt pre.2.2.1 (eq ▸ lt)⟩

end Http1Timeout
