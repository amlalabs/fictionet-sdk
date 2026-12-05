import FictionetEngineDhcp.Groups.Client_rebooting
import DhcpEngine.Effect.Result

/-! # `Client::nak`, the one place proofs read it

Form: Run + iff (`NakRun`, `nak_effect`).

On a DHCPNAK the client refuses the remembered address for good when it is
in REBOOTING (`Client.rebooting`), remembers the address of the lease it
held (`nakCleared`), queues that address's stop notice (`Client.notice`)
when it held one, and restarts (`Client.restart`). `nak_effect` states a
run as `NakRun`. It is the only proof that unfolds `Client.nak`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M V D W S E : Type _} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- The client a DHCPNAK leaves before its restart: the reboot refusal
raised by `b`, and the address of the lease it held remembered. -/
def nakCleared (c : Client B M V D W S OFFERS OUT) (b : Bool) : Client B M V D W S OFFERS OUT :=
  { c with reboot_rejected := c.reboot_rejected || b,
           previous_address := c.lease.map (·.configuration.address) }

/-- A run of `Client::nak`: one constructor per outcome. -/
inductive NakRun (c : Client B M V D W S OFFERS OUT) (entropy : E) :
    Client B M V D W S OFFERS OUT → Prop
  | quiet {b : Bool} {c' : Client B M V D W S OFFERS OUT}
      (rebooting : Client.rebooting asRef cl inst c = ok b) (lease : c.lease = none)
      (restart : Client.restart asRef cl inst EInst (nakCleared c b) entropy 0#u64 = ok c') :
      NakRun c entropy c'
  | stopped {b : Bool} {l : Lease B} {c₁ c' : Client B M V D W S OFFERS OUT}
      (rebooting : Client.rebooting asRef cl inst c = ok b) (lease : c.lease = some l)
      (notice : Client.notice asRef cl inst (nakCleared c b)
        (.StopAddress l.configuration.address) = ok c₁)
      (restart : Client.restart asRef cl inst EInst c₁ entropy 0#u64 = ok c') :
      NakRun c entropy c'

/-- The client a DHCPNAK leaves when no lease was held. -/
theorem nakCleared_none {c : Client B M V D W S OFFERS OUT} {b : Bool} (h : c.lease = none) :
    nakCleared c b =
      { c with reboot_rejected := c.reboot_rejected || b, previous_address := none,
               lease := none } := by
  unfold nakCleared
  rw [h]
  rfl

/-- The client a DHCPNAK leaves when the lease `l` was held. -/
theorem nakCleared_some {c : Client B M V D W S OFFERS OUT} {b : Bool} {l : Lease B}
    (h : c.lease = some l) :
    nakCleared c b =
      { c with reboot_rejected := c.reboot_rejected || b,
               previous_address := some l.configuration.address, lease := some l } := by
  unfold nakCleared
  rw [h]
  rfl

/-- The effect lemma of `Client::nak`. -/
theorem nak_effect (c c' : Client B M V D W S OFFERS OUT) (entropy : E) :
    Client.nak asRef cl inst EInst c entropy = ok c' ↔ NakRun asRef cl inst EInst c entropy c' := by
  unfold Client.nak
  constructor
  · intro h
    obtain ⟨b, hb, h1⟩ := bind_eq_ok.mp h
    cases hlease : c.lease with
    | none =>
      rw [hlease] at h1
      simp only [bind_ok, uncurry_apply_pair] at h1
      exact .quiet hb hlease (by rw [nakCleared_none hlease]; exact h1)
    | some l =>
      rw [hlease] at h1
      simp only [bind_ok, uncurry_apply_pair] at h1
      obtain ⟨c₁, hc, h2⟩ := bind_eq_ok.mp h1
      exact .stopped hb hlease (by rw [nakCleared_some hlease]; exact hc) h2
  · intro run
    cases run with
    | quiet hb hlease hr =>
      rw [nakCleared_none hlease] at hr
      refine bind_eq_ok.mpr ⟨_, hb, ?_⟩
      rw [hlease]
      simp only [bind_ok, uncurry_apply_pair]
      exact hr
    | stopped hb hlease hn hr =>
      rw [nakCleared_some hlease] at hn
      refine bind_eq_ok.mpr ⟨_, hb, ?_⟩
      rw [hlease]
      simp only [bind_ok, uncurry_apply_pair]
      exact bind_eq_ok.mpr ⟨_, hn, hr⟩

end DhcpEffect
