import DhcpEngine.Record.Address
import FictionetEngineDhcp.Groups.Client_checked_address
import DhcpEngine.Effect.Result

/-! # `Client::checked_address`, the one place proofs read it

Form: Run + iff (`ProbeRun`, `probe_effect`).

`checked_address` takes the result of the address check of the candidate lease
(RFC 2131 §4.4.1): for a client within its limits whose candidate is the
address checked (`probeChecks`) and with room to queue, a clear address is
bound (`Client.bind`) and one in use declined (`Client.decline`), then the
pump runs. `probe_effect` states a run as `ProbeRun`. It is the only proof
that unfolds `Client.checked_address`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M O Q V W S E : Type _}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S) (EInst : Entropy E)

/-- Whether a check of `address` is the check of the candidate lease. -/
def probeChecks (c : Client B M O Q V W S) (address : core.net.ip_addr.Ipv4Addr) : Bool :=
  match c.candidate with
  | none => false
  | some l => decide (l.configuration.address = address)

theorem probeChecks_iff (c : Client B M O Q V W S) (address : core.net.ip_addr.Ipv4Addr) :
    probeChecks c address = true ↔
      ∃ l, c.candidate = some l ∧ l.configuration.address = address := by
  unfold probeChecks
  cases c.candidate <;> simp

/-- A run of `Client::checked_address`: one constructor per outcome. -/
inductive ProbeRun (c : Client B M O Q V W S) (entropy : E) (address : core.net.ip_addr.Ipv4Addr) :
    ProbeResult → Answer × Client B M O Q V W S → Prop
  | refused {result : ProbeResult} (within : Client.within asRef cl inst c = ok false) :
      ProbeRun c entropy address result (.Refused, c)
  | other {result : ProbeResult} (within : Client.within asRef cl inst c = ok true)
      (checks : probeChecks c address = false) :
      ProbeRun c entropy address result (.Consumed, c)
  | busy {result : ProbeResult} (within : Client.within asRef cl inst c = ok true)
      (checks : probeChecks c address = true)
      (room : Client.output_room asRef cl inst c = ok false) :
      ProbeRun c entropy address result (.Busy, c)
  | clear {c₁ c₂ : Client B M O Q V W S}
      (within : Client.within asRef cl inst c = ok true)
      (checks : probeChecks c address = true)
      (room : Client.output_room asRef cl inst c = ok true)
      (bind : Client.bind asRef cl inst c = ok c₁)
      (pump : Client.pump asRef cl inst EInst c₁ entropy = ok c₂) :
      ProbeRun c entropy address .Clear (.Consumed, c₂)
  | in_use {c₁ c₂ : Client B M O Q V W S}
      (within : Client.within asRef cl inst c = ok true)
      (checks : probeChecks c address = true)
      (room : Client.output_room asRef cl inst c = ok true)
      (decline : Client.decline asRef cl inst EInst c entropy = ok c₁)
      (pump : Client.pump asRef cl inst EInst c₁ entropy = ok c₂) :
      ProbeRun c entropy address .InUse (.Consumed, c₂)

/-- The effect lemma of `Client::checked_address`. -/
theorem probe_effect (c : Client B M O Q V W S) (entropy : E) (address : core.net.ip_addr.Ipv4Addr)
    (result : ProbeResult) (r : Answer × Client B M O Q V W S) :
    Client.checked_address asRef cl inst EInst c entropy address result = ok r ↔
      ProbeRun asRef cl inst EInst c entropy address result r := by
  unfold Client.checked_address
  simp only [DhcpAddress.to_bits_eq, bind_ok]
  constructor
  · intro h
    obtain ⟨w, hw, h⟩ := bind_eq_ok.mp h
    cases w
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      rw [← ok_inj h]
      exact .refused hw
    · simp only [↓reduceIte] at h
      obtain ⟨p, hp, h⟩ := bind_eq_ok.mp h
      have hp' : p = (c.candidate, probeChecks c address) := by
        unfold probeChecks
        cases hc : c.candidate <;> simp_all
      subst hp'
      cases hk : probeChecks c address
      · simp only [hk] at h
        rw [← ok_inj h]
        exact .other hw hk
      · simp only [hk] at h
        obtain ⟨b, hb, h⟩ := bind_eq_ok.mp h
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at h
          rw [← ok_inj h]
          exact .busy hw hk hb
        · simp only [↓reduceIte] at h
          obtain ⟨c₁, h1, h⟩ := bind_eq_ok.mp h
          obtain ⟨c₂, hp, h⟩ := bind_eq_ok.mp h
          rw [← ok_inj h]
          cases result with
          | Clear => exact .clear hw hk hb h1 hp
          | InUse => exact .in_use hw hk hb h1 hp
  · intro run
    cases run with
    | refused hw => simp only [hw, bind_ok, Bool.false_eq_true, ↓reduceIte]
    | other hw hk =>
      simp only [hw, bind_ok, ↓reduceIte]
      refine bind_eq_ok.mpr ⟨(c.candidate, false), ?_, rfl⟩
      unfold probeChecks at hk
      cases hc : c.candidate <;> simp_all
    | busy hw hk hb =>
      simp only [hw, bind_ok, ↓reduceIte]
      refine bind_eq_ok.mpr ⟨(c.candidate, true), ?_, bind_eq_ok.mpr ⟨false, hb, rfl⟩⟩
      unfold probeChecks at hk
      cases hc : c.candidate <;> simp_all
    | clear hw hk hb h1 hp =>
      simp only [hw, bind_ok, ↓reduceIte]
      refine bind_eq_ok.mpr ⟨(c.candidate, true), ?_, bind_eq_ok.mpr ⟨true, hb,
        bind_eq_ok.mpr ⟨_, h1, bind_eq_ok.mpr ⟨_, hp, rfl⟩⟩⟩⟩
      unfold probeChecks at hk
      cases hc : c.candidate <;> simp_all
    | in_use hw hk hb h1 hp =>
      simp only [hw, bind_ok, ↓reduceIte]
      refine bind_eq_ok.mpr ⟨(c.candidate, true), ?_, bind_eq_ok.mpr ⟨true, hb,
        bind_eq_ok.mpr ⟨_, h1, bind_eq_ok.mpr ⟨_, hp, rfl⟩⟩⟩⟩
      unfold probeChecks at hk
      cases hc : c.candidate <;> simp_all

end DhcpEffect
