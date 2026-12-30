import DhcpEngine.Record.Address
import FictionetEngineDhcp.Groups.Client_inform_ack
import DhcpEngine.Effect.Result

/-! # `Client::inform_ack`, the one place proofs read it

Form: Run + iff (`InformAckRun`, `inform_ack_effect`).

On the DHCPACK to a DHCPINFORM the client is INFORMED with no timer
running: it queues the vendor notices (`Client.vendor_notices`), reads the
configuration for the address it informed about, or `0` when it has none
(`Client.configure`), and queues the configuration notice
(`Client.notice`). `inform_ack_effect` states a run as `InformAckRun`. It is
the only proof that unfolds `Client.inform_ack`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M O Q V W S : Type _}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S)

/-- A run of `Client::inform_ack`. -/
inductive InformAckRun (c : Client B M O Q V W S) (m : Received B) :
    Client B M O Q V W S → Prop
  | run {c₁ c₂ c₃ : Client B M O Q V W S} {conf : Configuration B}
      (vendor : Client.vendor_notices asRef cl inst
        { c with next_at := none, phase := .Informed, nak_backoff_ms := 0#u64 } m = ok c₁)
      (configure : Client.configure asRef cl inst c₁ m
        (c₁.inform_address.getD DhcpAddress.unspecified) =
        ok (conf, c₂))
      (notice : Client.notice asRef cl inst c₂ (.Initialized conf) = ok c₃) :
      InformAckRun c m c₃

/-- The effect lemma of `Client::inform_ack`. -/
theorem inform_ack_effect (c c' : Client B M O Q V W S) (m : Received B) :
    Client.inform_ack asRef cl inst c m = ok c' ↔ InformAckRun asRef cl inst c m c' := by
  unfold Client.inform_ack
  simp only [DhcpAddress.unspecified_eq, bind_ok]
  constructor
  · intro h
    obtain ⟨c₁, hv, h1⟩ := bind_eq_ok.mp h
    obtain ⟨⟨o, address⟩, ha, h2⟩ := bind_eq_ok.mp h1
    rw [uncurry_apply_pair] at h2
    obtain ⟨⟨conf, c₂⟩, hcf, h3⟩ := bind_eq_ok.mp h2
    rw [uncurry_apply_pair] at h3
    have e : o = c₁.inform_address ∧ address = c₁.inform_address.getD DhcpAddress.unspecified := by
      cases hia : c₁.inform_address with
      | none =>
        rw [hia] at ha
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj ha)
        exact ⟨rfl, rfl⟩
      | some a =>
        rw [hia] at ha
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj ha)
        exact ⟨rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := e
    exact .run hv hcf h3
  · intro run
    match run with
    | .run (c₁ := c₁) (vendor := hv) (configure := hcf) (notice := hn) =>
      refine bind_eq_ok.mpr ⟨_, hv, ?_⟩
      refine bind_eq_ok.mpr ⟨(c₁.inform_address,
        c₁.inform_address.getD DhcpAddress.unspecified), ?_, ?_⟩
      · cases c₁.inform_address <;> rfl
      · exact bind_eq_ok.mpr ⟨_, hcf, hn⟩

end DhcpEffect
