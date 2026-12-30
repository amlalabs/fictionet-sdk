import DhcpEngine.Effect.Client.Step
import DhcpEngine.Lemmas.Client.Run.Step
import DhcpEngine.Effect.Client.Below
import DhcpEngine.Effect.Client.Ports

/-! # Cutting each public call into local operations -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp DhcpEngineRfc
open DhcpEffect (ok_inj)

namespace DhcpClientView

variable {B M O Q V W S E : Type} {OUT : Nat}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S) (EInst : Entropy E)

/-- The absolute wake bounds the local move even when the addition
would overflow. In that case every representable instant is early. -/
theorem timely_of_wake (c : Client B M O Q V W S) (t d : U64)
    (time : t.val = c.config.opened.val + c.now.val + d.val)
    (early : ∀ w, Client.wake asRef cl inst c = ok (some w) → t.val ≤ w.val) :
    Timely c (.Tick d) := by
  intro w hw
  have sum := U64.checked_add_bv_spec c.config.opened w
  rw [DhcpClientTimers.wake_eq, hw, Option.bind_some] at early
  cases h : U64.checked_add c.config.opened w with
  | none =>
    rw [h] at sum
    have : t.val ≤ U64.max := by scalar_tac
    omega
  | some z =>
    rw [h] at sum
    have hz := early z (by rw [h])
    omega

abbrev PortSpec (entropy : E) :=
  Dhcp.ClientCut (fun t : U64 => t.val)
    (fun c : Client B M O Q V W S => c.config.opened.val + c.now.val)
    (CallSpec asRef cl inst EInst entropy)

theorem receipt_spec (entropy : E) (c c' : Client B M O Q V W S) (m : Received B)
    (out : core.result.Result Unit (Received B))
    (h : Client.accept asRef cl inst EInst c entropy m = ok (out, c')) :
    ∃ ss, CallSpec asRef cl inst EInst entropy c (.Receive m)
      (match out with | .Ok () => .Consumed | .Err back => .Blocked back) c' ss := by
  cases (DhcpEffect.receive_effect asRef cl inst EInst c entropy m (out, c')).mp h with
  | outside _ | full _ _ => exact ⟨_, .idle rfl⟩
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
    | refused => exact ⟨_, .refused⟩
    | advanced ht advance =>
      obtain ⟨ss, hs⟩ := advance_spec asRef cl inst EInst entropy c state _ advance
      exact ⟨_, .step ht hs⟩
  | Receive t m =>
    obtain ⟨⟨out, state⟩, below, response⟩ := DhcpEffect.bind_eq_ok.mp h
    cases DhcpEffect.below_effect asRef cl inst EInst c state t entropy m out below with
    | returned =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj response)
      exact ⟨_, .returned⟩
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
    | refused _ | busy _ _ _ => exact ⟨_, .probe (.idle (Or.inl (by simp)))⟩
    | other _ hk =>
      refine ⟨_, .probe (.idle (Or.inr ?_))⟩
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
    | outside _ | full _ _ => exact ⟨_, .command (.idle (by simp [Untaken]))⟩
    | busy _ _ ha | refused _ _ ha =>
      have same := apply_untaken_spec asRef cl inst EInst entropy c _ cmd _ ha (by simp)
      subst same
      exact ⟨_, .command (.idle (by simp [Untaken]))⟩
    | consumed hw hr apply hp =>
      obtain ⟨rest, pump⟩ := pump_spec asRef cl inst EInst entropy _ _ hp
      exact ⟨_, .command (.command hw hr apply pump)⟩
  | Give =>
    obtain ⟨⟨out, state⟩, run, answer⟩ := DhcpEffect.bind_eq_ok.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj answer)
    cases (DhcpEffect.drain_effect asRef cl inst EInst c entropy (out, state)).mp run with
    | outside _ => exact ⟨_, .give (.idle (Or.inl rfl))⟩
    | empty _ pop =>
      have same := pop_none_spec inst hq pop
      subst same
      exact ⟨_, .give (.idle (Or.inl rfl))⟩
    | taken hw pop ahead hp =>
      obtain ⟨rest, pump⟩ := pump_spec asRef cl inst EInst entropy _ _ hp
      exact ⟨_, .give (.give hw pop ahead pump)⟩

end DhcpClientView
