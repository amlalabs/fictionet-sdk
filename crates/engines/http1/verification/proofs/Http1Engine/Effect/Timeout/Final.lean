import Http1Engine.Effect.Timeout.Interim
import Http1Engine.Effect.Timeout.Body

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineRuns
open Http1EngineLengthBody (Pushed bind_eq_ok)
open fictionet_core (Time)
open Http1Timeout
open Http1EngineLengthBody (Ok)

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

private theorem send_stamp {w} (call : rules.Http1.send aR aM cB hH kK cC s w = ok next) :
    next.last_activity = s.last_activity ∧ next.write = s.write := by
  cases (send_iff ..).mp call <;> subst next <;> exact ⟨rfl,rfl⟩

private theorem cancel_stamp (run : rules.Http1.cancel_requests aR aM cB hH kK cC s = ok next) :
    next.last_activity = s.last_activity := by
  have keep : ∀ (s : Engine) (left : Usize), Ok (rules.Http1.cancel_requests_loop aR aM cB hH kK cC s left)
      (fun after => after.last_activity = s.last_activity) := by
    apply rules.Http1.cancel_requests_loop.fixpoint_induct aR aM cB hH kK cC
      (motive := fun f => ∀ s left, Ok (f s left) (fun after => after.last_activity = s.last_activity))
    · exact Ok.admissible2 (fun (s : Engine) (_ : Usize) (after : Engine) => after.last_activity = s.last_activity)
    · intro f ih before left final step
      dsimp only at step
      split at step
      · refine (bind_eq_ok.mp step).elim fun pair rest => ?_
        obtain ⟨item, q⟩ := pair
        obtain ⟨mid, moved, step⟩ := bind_eq_ok.mp rest.2
        obtain ⟨remaining, _, step⟩ := bind_eq_ok.mp step
        rw [ih mid remaining final step]
        rcases item with _ | (_ | _ | _) <;> grind only [ok.injEq, → send_stamp]
      · cases Result.ok_injective step; rfl
  cases (cancel_requests_iff ..).mp run with
  | popped mid loop _ _ _ _ eq | kept mid loop _ eq =>
    subst next
    have result := keep _ _ mid loop
    exact result

private theorem stopping (run : rules.Http1.stop_body aR aM cB hH kK cC s = ok next) :
    next.last_activity = s.last_activity ∧ (next.write = s.write ∨ next.write = .Ended) := by
  cases (stop_body_iff ..).mp run with
  | ready _ cancel _ eq | ended _ cancel _ eq =>
    subst next
    exact ⟨cancel_stamp aR aM cB hH kK cC cancel,
      .inl (cancel_requests_core aR aM cB hH kK cC _ _ cancel).1.write⟩
  | body _ cancel _ _ _ send emit =>
    have g := emit_frame aR aM cB hH kK cC emit
    have h := send_stamp aR aM cB hH kK cC send
    have eq := cancel_stamp aR aM cB hH kK cC cancel
    exact ⟨g.stamp.trans (h.1.trans eq), .inr (g.write.trans h.2)⟩

structure BeforeHead (s next : Engine) : Prop where
  stamp : next.last_activity = s.now
  write : next.write = s.write ∨ next.write = .Ended
  len : next.user.len.val ≤ s.user.len.val + 1
  pushed : ∃ es, Pushed s.user next.user es

structure Response (s next : Engine) : Prop where
  write : next.write = s.write ∨ next.write = .Ended
  stamp : next.last_activity = s.now
  space : next.user.len.val < USER.val
  output : ∃ es, Pushed s.user next.user es ∧ ∃ e ∈ es, Message e

private theorem final_head {ex status kind modern closes}
    (p : ClientFinalPrefix aR aM cB hH kK cC s next ex status kind modern closes)
    (free : s.user.len.val + 6 ≤ USER.val) : Response s next := by
  obtain ⟨d, u⟩ := drop_frame aR aM cB hH kK cC p.hdrop
  have act := Result.ok_injective ((active_eq ..).symm.trans p.hact)
  have stop := p.hstop
  have mid : BeforeHead s p.s3 := by
    have wr := d.write
    have now := d.now
    dsimp only at wr now u
    split at stop
    · obtain ⟨st, w⟩ := stopping aR aM cB hH kK cC stop
      have post := stop_body_core aR aM cB hH kK cC _ _ stop
      have len := post.user_len_le
      obtain ⟨es, pushed, _⟩ := post.user_quiet
      rw [← act] at st w len pushed
      simp only [now, wr, u] at st w len pushed
      exact { stamp := st, write := w, len, pushed := ⟨es, pushed⟩ }
    · have eq := Result.ok_injective stop
      rw [← eq, ← act]
      exact { stamp := now, write := .inl wr, len := by simp [u], pushed := ⟨[], u ▸ Pushed.refl _⟩ }
  have len := mid.len
  obtain ⟨es, before⟩ := mid.pushed
  have sent := emitted aR aM cB hH kK cC p.he1 (by omega)
  have frame := emit_frame aR aM cB hH kK cC p.he1
  have width := sent.len
  simp only [List.length_singleton] at width
  have tail := p.he2
  split at tail
  · have more := emitted aR aM cB hH kK cC tail (by omega)
    have g := emit_frame aR aM cB hH kK cC tail
    have last := more.len
    simp only [List.length_singleton] at last
    exact { write := by rw [g.write, frame.write]; exact mid.write
            stamp := g.stamp.trans (frame.stamp.trans mid.stamp)
            space := by omega
            output := ⟨_, (before.trans sent).trans more, by
              exact ⟨_, List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)), trivial⟩⟩ }
  · have eq := Result.ok_injective tail
    exact { write := by rw [← eq, frame.write]; exact mid.write
            stamp := eq ▸ frame.stamp.trans mid.stamp
            space := by rw [← eq]; omega
            output := by
              rw [← eq]
              exact ⟨_, before.trans sent, by exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), trivial⟩⟩ }

theorem final_receipt {ex status kind modern closes explicit}
    (free : s.user.len.val + 6 ≤ USER.val)
    (run : rules.Http1.client_final aR aM cB hH kK cC s ex status kind modern closes explicit =
      ok next) : Receipt s next := by
  cases (client_final_iff ..).mp run with
  | body _ p _ rd spec eq =>
    subst next
    have h := final_head aR aM cB hH kK cC p free
    refine h.output.elim fun es event => ?_
    obtain ⟨_, mem, msg⟩ := event.2
    exact .active (h.write.elim WriteChange.same WriteChange.stop)
      (by simpa [Delivers] using spec.discard_eq) h.stamp event.1 mem msg
  | empty _ p _ _ spec finish =>
    have h := final_head aR aM cB hH kK cC p free
    cases finish_receipt aR aM cB hH kK cC spec.discard_eq h.space finish with
    | closed stop => exact .close stop.1 stop.2
    | delivered write stamp events =>
      refine h.output.elim fun es event => ?_
      obtain ⟨_, mem, msg⟩ := event.2
      exact .active (by unfold Writer; rw [write]; exact h.write.elim WriteChange.same WriteChange.stop)
        (finish_clean aR aM cB hH kK cC finish) (stamp.trans h.stamp)
        (event.1.trans events) (List.mem_append_left _ mem) msg

end Http1Timeout
