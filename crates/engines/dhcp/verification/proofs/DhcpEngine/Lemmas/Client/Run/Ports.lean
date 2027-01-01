import DhcpEngine.Effect.Client.Step
import DhcpEngine.Lemmas.Client.Run.Step
import DhcpEngine.Effect.Client.Below
import DhcpEngine.Effect.Client.Ports

/-! # Cutting each public call into local operations -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp DhcpEngineRfc
open DhcpEffect (ok_inj exceeded inside output_full output_free no_room)

namespace DhcpClientView

variable {B M O Q V W S E : Type} {OUT : Nat}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S) (EInst : Entropy E)

/-- The absolute wake bounds the local move, also where it is the last moment because the sum is
past the caller's clock. -/
theorem timely_of_wake (c : Client B M O Q V W S) (t : fictionet_core.Time) (d : U64)
    (time : t.micros.val / 1000 = c.config.opened_ms.val + c.now.val + d.val)
    (early : ∀ w, Client.wake asRef cl inst c = ok (some w) → t.micros.val ≤ w.micros.val) :
    Timely c (.Tick d) := by
  intro w hw
  obtain ⟨wake, run, value⟩ := DhcpClientTimers.wake_spec asRef cl inst c
  rw [hw] at value
  obtain ⟨at_, rfl, moment⟩ := Option.map_eq_some_iff.1 value
  have := early at_ run
  have := t.micros.hBounds
  scalar_tac

abbrev PortSpec (entropy : E) :=
  Dhcp.ClientCut (fun t : fictionet_core.Time => t.micros.val / 1000) (fun d : U64 => d.val)
    (fun c : Client B M O Q V W S => c.config.opened_ms.val + c.now.val)
    (fun c t => clBadTime c.config.opened_ms.val c t)
    (fun c t => clReturn asRef cl inst c.config.opened_ms.val c t)
    (CallSpec asRef cl inst EInst entropy)

theorem receipt_spec (entropy : E) (c c' : Client B M O Q V W S) (m : Received B)
    (out : core.result.Result Unit (Received B))
    (h : Client.accept asRef cl inst EInst c entropy m = ok (out, c')) :
    ∃ ss, CallSpec asRef cl inst EInst entropy c (.Receive m)
      (match out with | .Ok () => .Consumed | .Err back => .Blocked back) c' ss := by
  cases (DhcpEffect.receive_effect asRef cl inst EInst c entropy m (out, c')).mp h with
  | outside hw => exact ⟨_, .idle ⟨rfl, Or.inl (exceeded asRef cl inst hw)⟩⟩
  | full _ hr => exact ⟨_, .idle ⟨rfl, Or.inr (no_room asRef cl inst hr)⟩⟩
  | taken hw room input hp =>
    obtain ⟨rest, pump⟩ := pump_spec asRef cl inst EInst entropy _ _ hp
    exact ⟨_, .receive hw room input pump⟩

theorem port_spec (entropy : E) (c c' : Client B M O Q V W S) (a : Port B)
    (o : Observation B) (hq : Queued inst OUT c.outputs (itemsOf inst c.outputs))
    (h : clPublic asRef cl inst EInst c entropy a = ok (o, c')) :
    ∃ ss, PortSpec asRef cl inst EInst entropy c a o c' ss := by
  cases a with
  | Step t =>
    obtain ⟨⟨taken, state⟩, step, answer⟩ := DhcpEffect.bind_eq_ok.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj answer)
    cases DhcpEffect.step_effect asRef cl inst EInst c state t entropy taken step with
    | refused reason => exact ⟨_, .refused reason⟩
    | advanced ht advance =>
      obtain ⟨ss, hs⟩ := advance_spec asRef cl inst EInst entropy c state _ advance
      exact ⟨_, .step ht hs⟩
  | Receive t m =>
    obtain ⟨⟨out, state⟩, below, response⟩ := DhcpEffect.bind_eq_ok.mp h
    cases DhcpEffect.below_effect asRef cl inst EInst c state t entropy m out below with
    | returned reason =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj response)
      exact ⟨_, .returned reason⟩
    | present ht run =>
      obtain ⟨ss, hs⟩ := receipt_spec asRef cl inst EInst entropy c state m out run
      cases out <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj response) <;> exact ⟨_, .receive ht hs⟩
    | later ht later advance run =>
      obtain ⟨xs, hx⟩ := advance_spec asRef cl inst EInst entropy c _ _ advance
      obtain ⟨ys, hy⟩ := receipt_spec asRef cl inst EInst entropy _ state m out run
      cases out <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj response) <;> exact ⟨_, .timed ht later hx hy⟩
  | Probe addr result =>
    obtain ⟨⟨ans, state⟩, run, answer⟩ := DhcpEffect.bind_eq_ok.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj answer)
    cases (DhcpEffect.probe_effect asRef cl inst EInst c entropy addr result (ans, state)).mp run with
    | refused hw => exact ⟨_, .probe (.idle (Or.inl ⟨rfl, exceeded asRef cl inst hw⟩))⟩
    | busy hw hk hr =>
      refine ⟨_, .probe (.idle (Or.inr (Or.inl ?_)))⟩
      exact ⟨rfl, inside asRef cl inst hw, (DhcpEffect.probeChecks_iff c addr).mp hk,
        output_full asRef cl inst hr⟩
    | other hw hk =>
      refine ⟨_, .probe (.idle (Or.inr (Or.inr ⟨rfl, inside asRef cl inst hw, ?_⟩)))⟩
      intro checks
      rw [(DhcpEffect.probeChecks_iff c addr).mpr checks] at hk
      cases hk
    | clear hw hk hr hi hp | in_use hw hk hr hi hp =>
      obtain ⟨rest, pump⟩ := pump_spec asRef cl inst EInst entropy _ _ hp
      exact ⟨_, .probe (.probe hw hr ((DhcpEffect.probeChecks_iff c addr).mp hk) hi pump)⟩
  | Command cmd =>
    obtain ⟨⟨ans, state⟩, run, answer⟩ := DhcpEffect.bind_eq_ok.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj answer)
    cases (DhcpEffect.command_effect asRef cl inst EInst c entropy cmd (ans, state)).mp run with
    | outside hw =>
      exact ⟨_, .command (.idle (Or.inl ⟨rfl, Or.inl (exceeded asRef cl inst hw)⟩))⟩
    | full hw hr =>
      exact ⟨_, .command (.idle (Or.inr ⟨rfl, inside asRef cl inst hw, output_full asRef cl inst hr⟩))⟩
    | busy _ _ ha =>
      obtain ⟨_, eq, -⟩ := apply_untaken_spec asRef cl inst EInst entropy c _ cmd _ ha (by simp)
      contradiction
    | refused _ hr ha =>
      obtain ⟨rfl, -, invalid⟩ := apply_untaken_spec asRef cl inst EInst entropy c _ cmd _ ha (by simp)
      refine ⟨_, .command (.idle (Or.inl ⟨rfl, Or.inr ?_⟩))⟩
      exact ⟨output_free asRef cl inst hr, by cases cmd <;> exact invalid⟩
    | consumed hw hr apply hp =>
      obtain ⟨rest, pump⟩ := pump_spec asRef cl inst EInst entropy _ _ hp
      exact ⟨_, .command (.command hw hr apply pump)⟩
  | Give =>
    obtain ⟨⟨out, state⟩, run, answer⟩ := DhcpEffect.bind_eq_ok.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj answer)
    cases (DhcpEffect.drain_effect asRef cl inst EInst c entropy (out, state)).mp run with
    | outside hw => exact ⟨_, .give (.idle ⟨rfl, Or.inl (exceeded asRef cl inst hw)⟩)⟩
    | empty _ pop =>
      obtain ⟨rfl, empty⟩ := pop_none_spec inst hq pop
      exact ⟨_, .give (.idle ⟨rfl, Or.inr empty⟩)⟩
    | taken hw pop ahead hp =>
      obtain ⟨rest, pump⟩ := pump_spec asRef cl inst EInst entropy _ _ hp
      exact ⟨_, .give (.give hw pop ahead pump)⟩

end DhcpClientView
