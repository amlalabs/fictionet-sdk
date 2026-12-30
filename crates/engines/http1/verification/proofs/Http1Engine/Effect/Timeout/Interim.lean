import Http1Engine.Effect.Timeout.Receipt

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

theorem drop_frame (run : rules.Http1.drop_oldest aR aM cB hH kK cC s = ok next) :
    Fixed s next ∧ next.user = s.user := by
  cases (drop_oldest_iff ..).mp run <;> subst next <;> exact ⟨by constructor <;> rfl, rfl⟩

theorem proceed_frame {w : Sending} (body : s.write = .Body w)
    (space : s.user.len.val < USER.val)
    (run : rules.Http1.emit aR aM cB hH kK cC
      {s with write := .Body {w with waiting := none}} (.BodyMayProceed w.number) = ok next) :
    Writer s next ∧ Pushed s.user next.user [.BodyMayProceed w.number] := by
  have sent := emitted aR aM cB hH kK cC run space
  have write := (emit_frame aR aM cB hH kK cC run).write
  have notice : ∃ es, Pushed s.user next.user es ∧ .BodyMayProceed w.number ∈ es :=
    ⟨_, sent, List.mem_singleton_self _⟩
  exact ⟨.release w body write notice, sent⟩

private structure Proceed (s next : Engine) : Prop where
  write : Writer s next
  read : next.read = s.read
  now : next.now = s.now
  events : ∃ es, Pushed s.user next.user es ∧ es.length ≤ 1

private theorem Proceed.same (s : Engine) : Proceed s s where
  write := .same rfl
  read := rfl
  now := rfl
  events := ⟨[], .refl _, by simp⟩

private theorem proceed {status n} (space : s.user.len.val < USER.val)
    (run : clientInterimProceed aR aM cB hH kK cC s status n = ok next) :
    Proceed s next := by
  unfold clientInterimProceed at run
  split at run
  · cases body : s.write <;> rw [body] at run
    case Body w =>
      dsimp only at run
      split at run
      · rename_i same
        subst n
        have pair := proceed_frame aR aM cB hH kK cC body space run
        have frame := emit_frame aR aM cB hH kK cC run
        exact {write := pair.1, read := frame.read, now := frame.now, events := ⟨_, pair.2, by simp⟩}
      · cases Result.ok_injective run; exact .same _
    all_goals cases Result.ok_injective run; exact .same _
  · cases Result.ok_injective run; exact .same _

theorem interim_receipt {status modern close faulty after} (nonSwitch : status ≠ 101#u16)
    (clean : Delivers s.read) (free : s.user.len.val + 6 ≤ USER.val)
    (run : rules.Http1.client_interim aR aM cB hH kK cC s status modern close faulty after =
      ok next) : Receipt s next := by
  cases (client_interim_iff ..).mp run
  case closing =>
    rename_i close
    have stop := closed aR aM cB hH kK cC close
    exact .close stop.1 stop.2
  case stay =>
    rename_i prior active _ _ emit _
    rw [active_eq, ok.injEq] at active
    subst_vars
    have effect := proceed aR aM cB hH kK cC (by omega) prior
    obtain ⟨es, sent, len⟩ := effect.events
    have frame := emit_frame aR aM cB hH kK cC emit
    have pushed := emitted aR aM cB hH kK cC emit (by dsimp only; have := sent.len; omega)
    exact .active (effect.write.then_same frame.write pushed) (by rw [frame.read]; exact effect.read.symm ▸ clean)
      (frame.stamp.trans effect.now) (sent.trans pushed)
      (List.mem_append_right _ (List.mem_singleton_self _)) nonSwitch

end Http1Timeout
