import Http1Engine.Effect.Timeout.Read
import Http1Engine.Effect.Returns.RankSegment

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

/-- Each individual rule checks the two clocks against exactly its own events. -/
def Mark (s next : Engine) : Prop :=
  Writer s next ∧ (next.connection.live = true → Delivers next.read ∧
    ∀ es, Pushed s.user next.user es →
      (Traffic s next es → next.last_activity = s.now) ∧
      (¬ Traffic s next es → next.last_activity = s.last_activity))

theorem Mark.dead (dead : next.connection.live = false) (stop : next.write = .Ended) :
    Mark s next :=
  ⟨.stop stop, by simp [dead]⟩

theorem Mark.wrote (write : Writer s next) (deliver : Delivers next.read)
    (stamp : next.last_activity = s.now)
    (output : next.front.isSome ≠ s.front.isSome ∨ next.wire.len ≠ s.wire.len) : Mark s next :=
  ⟨write, fun _ => ⟨deliver, fun _ _ => ⟨fun _ => stamp, fun no =>
    (no (output.imp_right Or.inl)).elim⟩⟩⟩

theorem Receipt.mark (read : Receipt s next)
    (noDrop : s.read = .Discard → ∀ x y, s.segment = some x → next.segment = some y → ¬ x.at < y.at) :
    Mark s next := by
  refine ⟨read.1, fun live => ?_⟩
  obtain ⟨clean, report⟩ := read.2 live
  refine ⟨clean, fun es sent => ?_⟩
  cases report with
  | delivered stamp push yes =>
    cases Http1EngineLengthBody.as_pushed_unique sent push
    exact ⟨fun _ => stamp, fun h => (h (.inr (.inr (.inl yes)))).elim⟩
  | quiet stamp front wire push none =>
    cases Http1EngineLengthBody.as_pushed_unique sent push
    refine ⟨fun h => False.elim ?_, fun _ => stamp⟩
    simp only [Traffic, front, wire, ne_eq, not_true_eq_false, false_or] at h
    refine h.elim (fun delivered => ?_) (fun discarded => ?_)
    · obtain ⟨ev, mem, msg⟩ := delivered
      exact none ev mem msg
    · refine discarded.2.elim fun x rest => ?_
      obtain ⟨y, before, after, lt⟩ := rest
      exact noDrop discarded.1 x y before after lt

theorem quiet_mark (clean : Delivers s.read) : Mark s s :=
  (Receipt.id clean).mark (by grind only [lt_irrefl])

theorem release_mark {whole b} (clean : Delivers s.read)
    (run : rules.Http1.release_segment aR aM cB hH kK cC s whole = ok (b, next)) : Mark s next := by
  apply (release_receipt aR aM cB hH kK cC clean run).mark
  cases http1_release_segment_effect aR aM cB hH kK cC _ _ _ _ run <;>
    subst next <;> grind only [lt_irrefl]

theorem receive_mark {b} (clean : Delivers s.read)
    (run : rules.Http1.receive aR aM cB hH kK cC s = ok (b, next)) : Mark s next := by
  cases (receive_iff ..).mp run
  case notReadable => rename_i eq; rw [(Prod.mk.inj eq).2]; exact quiet_mark clean
  case readHead ready read call | readBody ready _ read _ call =>
    exact (read_receipt aR aM cB hH kK cC clean (readable_room aR aM cB hH kK cC _ ready)
      call).mark (by simp [read])
  case receiveData ready _ _ read _ call =>
    exact (data_receipt aR aM cB hH kK cC read clean (readable_room aR aM cB hH kK cC _ ready)
      call).mark (by simp [read])
  case pausedEos ready read call =>
    exact (eof_receipt aR aM cB hH kK cC clean (readable_room aR aM cB hH kK cC _ ready)
      call).mark (by simp [read])
  case discardEos ready _ empty call =>
    exact (eof_receipt aR aM cB hH kK cC clean (readable_room aR aM cB hH kK cC _ ready)
      call).mark (by simp [empty])
  case discardUnread _ read _ _ unread _ discard eq =>
    rw [(Prod.mk.inj eq).2]
    cases (discard_iff ..).mp discard
    case noSegment => grind only
    case someSegment held len segment size act =>
      rw [active_eq, ok.injEq] at act
      rw [← act]
      simp only [rules.Http1.unread, segment, size, bind_ok, ok.injEq, decide_eq_true_eq] at unread
      refine ⟨.same rfl, fun _ => ⟨clean, fun _ _ => ⟨fun _ => rfl, fun no => False.elim (no ?_)⟩⟩⟩
      simp [Traffic, read, segment]
      exact .inr unread
  all_goals rename_i call; exact release_mark aR aM cB hH kK cC clean call

end Http1Timeout
