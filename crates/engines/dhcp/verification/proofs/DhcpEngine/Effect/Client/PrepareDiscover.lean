import FictionetEngineDhcp.Groups.Client_prepare_discover
import DhcpEngine.Effect.Result
import DhcpEngine.Record.Address
import FictionetEngineDhcp.Groups.Entropy

/-! # `Client::prepare_discover`, the one place proofs read it

Form: Run + iff (`PrepareDiscoverRun`, `prepare_discover_effect`).

Before a retransmitted DHCPDISCOVER: with a new 'xid', the seconds since the
start (`Client.elapsed`) and an empty offer table (`Client.clear_offers`);
either way, broadcast. `prepare_discover_effect` is the only proof that
unfolds `Client.prepare_discover`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M O Q V W S E : Type _}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S) (EInst : Entropy E)

/-- A run of `Client::prepare_discover`. -/
inductive PrepareDiscoverRun (c : Client B M O Q V W S) (old : U32) :
    Client B M O Q V W S → Prop
  | same (xid : c.xid = old) :
      PrepareDiscoverRun c old { c with discover_destination := DhcpAddress.broadcast }
  | fresh {secs : U16} {c₁ : Client B M O Q V W S} (xid : c.xid ≠ old)
      (elapsed : Client.elapsed asRef cl inst c = ok secs)
      (clear : Client.clear_offers asRef cl inst { c with discover_secs := secs } = ok c₁) :
      PrepareDiscoverRun c old { c₁ with choose_at := none, discover_destination :=
        DhcpAddress.broadcast }

/-- The effect lemma of `Client::prepare_discover`. -/
theorem prepare_discover_effect (c : Client B M O Q V W S) (old : U32)
    (c' : Client B M O Q V W S) :
    Client.prepare_discover asRef cl inst c old = ok c' ↔
      PrepareDiscoverRun asRef cl inst c old c' := by
  unfold Client.prepare_discover
  simp only [DhcpAddress.broadcast_eq, bind_ok]
  constructor
  · intro h
    by_cases hx : c.xid = old
    · have hb : (c.xid != old) = false := by simp [hx]
      rw [hb] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      rw [← ok_inj h]
      exact .same hx
    · have hb : (c.xid != old) = true := by simpa using hx
      rw [hb, ite_eq_left_of_eq_true _ _ (eq_self true)] at h
      obtain ⟨secs, hs, h⟩ := bind_eq_ok.mp h
      obtain ⟨c₁, hc, h⟩ := bind_eq_ok.mp h
      rw [← ok_inj h]
      exact .fresh hx hs hc
  · intro run
    cases run with
    | same hx =>
      have hb : (c.xid != old) = false := by simp [hx]
      rw [hb]
      simp only [Bool.false_eq_true, ↓reduceIte]
    | fresh hx hs hc =>
      have hb : (c.xid != old) = true := by simpa using hx
      rw [hb, ite_eq_left_of_eq_true _ _ (eq_self true)]
      exact bind_eq_ok.mpr ⟨_, hs, bind_eq_ok.mpr ⟨_, hc, rfl⟩⟩

end DhcpEffect
