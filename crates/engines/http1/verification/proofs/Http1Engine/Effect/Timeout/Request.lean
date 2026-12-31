import Http1Engine.Effect.Timeout.Body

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

theorem inserted_frame {n h row}
    (run : rules.Http1.insert aR aM cB hH kK cC s n h = ok (row, next)) :
    Fixed s next ∧ next.user = s.user := by
  cases (http1_insert_iff ..).mp run <;> subst next <;> exact ⟨by constructor <;> rfl, rfl⟩

theorem request_receipt (clean : Delivers s.read) (free : s.user.len.val + 6 ≤ USER.val)
    (run : rules.Http1.server_head aR aM cB hH kK cC s = ok next) : Receipt s next := by
  cases (server_head_iff ..).mp run with
  | overrun _ _ eq => subst next; exact .same rfl clean rfl rfl rfl rfl
  | insertNone _ _ _ ins =>
    obtain ⟨f, user⟩ := inserted_frame aR aM cB hH kK cC ins
    exact .same f.write (by rw [f.read]; exact clean) f.stamp f.front f.wire user
  | accepted p n _ _ s2 s3 s4 _ _ _ mode _ ins _ _ expose state act emit tail =>
    obtain ⟨f, user⟩ := inserted_frame aR aM cB hH kK cC ins
    have read : Delivers mode := by
      refine state.elim (fun empty => ?_) (fun body => ?_)
      · have after := empty.2
        rw [Http1EngineRules.after_request_eq, ok.injEq] at after
        grind only [Delivers]
      · obtain ⟨_, rd, spec, eq⟩ := body
        subst mode
        simpa [Delivers] using spec.discard_eq
    have frame : s2.write = s.write ∧ s2.now = s.now ∧ s2.user = s.user := by
      obtain ⟨_, rfl⟩ := hide_host_kept aR aM cB hH kK cC expose
      exact ⟨f.write, f.now, user⟩
    rw [active_eq, ok.injEq] at act
    subst s3
    have g := emit_frame aR aM cB hH kK cC emit
    have sent := emitted aR aM cB hH kK cC emit (by dsimp only; rw [frame.2.2]; omega)
    change Pushed s2.user s4.user _ at sent
    rw [frame.2.2] at sent
    split at tail
    · have e := emit_frame aR aM cB hH kK cC tail
      have last := emitted aR aM cB hH kK cC tail (by have := sent.len; simp only [List.length_singleton] at this; omega)
      exact .active (.same (e.write.trans (g.write.trans frame.1)))
        (by rw [e.read, g.read]; exact read) (e.stamp.trans (g.stamp.trans frame.2.1))
        (sent.trans last) (List.mem_append_left _ (List.mem_singleton_self _)) trivial
    · cases Result.ok_injective tail
      exact .active (.same (g.write.trans frame.1)) (by rw [g.read]; exact read)
        (g.stamp.trans frame.2.1) sent (List.mem_singleton_self _) trivial

theorem rejected_receipt {err} (free : s.user.len.val + 6 ≤ USER.val)
    (run : rules.Http1.server_rejected aR aM cB hH kK cC s err = ok next) :
    Receipt s next ∧ next.read = .Discard ∧
      next.front = s.front ∧ next.wire = s.wire := by
  cases (server_rejected_iff ..).mp run
  case overrun =>
    subst next
    exact ⟨.same rfl (by simp [Delivers]) rfl rfl rfl rfl, rfl, rfl, rfl⟩
  case' insertNone => rename_i ins emit eq
  case' inserted => rename_i ins _ emit eq

  all_goals
    subst next
    obtain ⟨f, user⟩ := inserted_frame aR aM cB hH kK cC ins
    have g := emit_frame aR aM cB hH kK cC emit
    have sent := emitted aR aM cB hH kK cC emit (by
      try dsimp only
      rw [user]
      dsimp only
      omega)
    try dsimp only at sent
    rw [user] at sent
    have write := g.write.trans f.write
    have front := g.front.trans f.front
    have wire := g.wire.trans f.wire
    exact ⟨.quiet (.same write) (by simp [Delivers]) (g.stamp.trans f.stamp) front wire sent
      (by simp [Message]), rfl, front, wire⟩

end Http1Timeout
