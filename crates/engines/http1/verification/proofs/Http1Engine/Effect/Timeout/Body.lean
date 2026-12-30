import Http1Engine.Effect.Timeout.Receipt
import Http1Engine.Effect.Returns.FinishReceive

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

theorem data_receipt {rd b} (read : s.read = .Body rd) (clean : Delivers s.read)
    (free : s.user.len.val + 6 ≤ USER.val)
    (run : rules.Http1.receive_data aR aM cB hH kK cC s rd = ok (b, next)) : Receipt s next := by
  have deliver := clean rd read
  cases (receive_data_iff ..).mp run
  case discarded => grind only
  case delivered =>
    rename_i act emit eq
    rw [(Prod.mk.inj eq).2]
    rw [active_eq, ok.injEq] at act
    subst_vars
    have frame := emit_frame aR aM cB hH kK cC emit
    have sent := emitted aR aM cB hH kK cC emit (by dsimp only; omega)
    exact .active (.same frame.write) (frame.read.symm ▸ clean) frame.stamp sent
      (List.mem_singleton_self _) trivial
  all_goals
    rename_i eq
    rw [(Prod.mk.inj eq).2]
    exact .same rfl clean rfl rfl rfl rfl

theorem finish_clean {rd count}
    (run : rules.Http1.finish_receive aR aM cB hH kK cC s rd count = ok next) :
    Delivers next.read := by
  obtain ⟨post⟩ := finish_receive_effect aR aM cB hH kK cC _ _ _ _ run
  intro body
  refine post.after.elim (fun ending => ?_) (fun keep => ?_)
  · rw [(close_core aR aM cB hH kK cC _ _ ending.right.right).read]; simp
  · rw [keep.right, post.core1.read]
    have modes := post.rules_step
    simp only [Http1EngineRules.after_request_eq, ok.injEq] at modes
    grind only

inductive Finished (s next : Engine) (number : U64) (count : Usize) : Prop where
  | closed (dead : next.connection.live = false ∧ next.write = .Ended)
  | delivered (write : next.write = s.write) (stamp : next.last_activity = s.last_activity)
      (sent : Pushed s.user next.user [.EndMessage number count])

theorem finish_receipt {rd : Receiving} {count} (deliver : rd.discard = false)
    (free : s.user.len.val < USER.val)
    (run : rules.Http1.finish_receive aR aM cB hH kK cC s rd count = ok next) :
    Finished s next rd.number count := by
  cases (finish_receive_iff ..).mp run
  case clientClose => rename_i call; exact .closed (closed aR aM cB hH kK cC call)
  all_goals
    rename_i emit
    simp only [deliver, Bool.false_eq_true, ↓reduceIte] at emit
    have frame := emit_frame aR aM cB hH kK cC emit
    have push := emitted aR aM cB hH kK cC emit free
    exact .delivered frame.write frame.stamp push

theorem end_receipt {rd} (read : s.read = .Body rd) (clean : Delivers s.read)
    (free : s.user.len.val + 6 ≤ USER.val)
    (run : rules.Http1.receive_end aR aM cB hH kK cC s rd = ok next) : Receipt s next := by
  obtain ⟨r⟩ := (receive_end_iff ..).mp run
  have post := r.hfr
  rw [← Result.ok_injective ((active_eq ..).symm.trans r.hact)] at post
  cases finish_receipt aR aM cB hH kK cC (clean rd read) (by dsimp only; omega) post with
  | closed stop => exact .close stop.1 stop.2
  | delivered write stamp sent =>
    exact .active (.same write) (finish_clean aR aM cB hH kK cC post) stamp sent
      (List.mem_singleton_self _) trivial

end Http1Timeout
