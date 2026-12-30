import DhcpEngine.Record.Address
import FictionetEngineDhcp.Groups.Client_boot
import DhcpEngine.Effect.Result

/-! # `Client::boot`, the one place proofs read it

Form: Run + iff (`BootRun`, `boot_effect`).

`boot` restarts the client with no 'xid' picked (`Client.restart` with no
delay). With a saved lease whose times are in order (`times_ok`), whose
server is a host address (`host_address`) and whose address no DHCPNAK
refused, it then goes to INIT-REBOOT at once, remembering the lease.

`boot_effect` states a run as `BootRun`. It is the only proof that unfolds
`Client.boot`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpAddress (num)

set_option autoImplicit false

namespace DhcpEffect

variable {B M O Q V W S E : Type _}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S) (EInst : Entropy E)

/-- A run of `Client::boot`: one constructor per outcome. -/
inductive BootRun (c : Client B M O Q V W S) (entropy : E) :
    Option (Lease B) → Client B M O Q V W S → Prop
  /-- No saved lease: the restart. -/
  | fresh {c₁ : Client B M O Q V W S}
      (restart : Client.restart asRef cl inst EInst
        { c with last_xid := none, nak_backoff_ms := 0#u64 } entropy 0#u64 = ok c₁) :
      BootRun c entropy none c₁
  /-- A saved lease to reboot with. -/
  | reboot {l : Lease B} {c₁ : Client B M O Q V W S}
      (restart : Client.restart asRef cl inst EInst
        { c with last_xid := none, nak_backoff_ms := 0#u64 } entropy 0#u64 = ok c₁)
      (times : times_ok l.t1 l.t2 l.expires = ok true)
      (host : host_address (num l.server) = ok true)
      (accepted : c₁.reboot_rejected = false) :
      BootRun c entropy (some l)
        { c₁ with next_at := some c₁.now, phase := Phase.InitReboot, remembered := some l }
  /-- A saved lease the client does not reboot with: the restart. -/
  | kept_init {l : Lease B} {c₁ : Client B M O Q V W S} {b b1 : Bool}
      (restart : Client.restart asRef cl inst EInst
        { c with last_xid := none, nak_backoff_ms := 0#u64 } entropy 0#u64 = ok c₁)
      (times : times_ok l.t1 l.t2 l.expires = ok b)
      (host : host_address (num l.server) = ok b1)
      (refused : (b && b1 && !c₁.reboot_rejected) = false) :
      BootRun c entropy (some l) c₁

/-- The effect lemma of `Client::boot`. -/
theorem boot_effect (c : Client B M O Q V W S) (entropy : E)
    (saved : Option (Lease B)) (c' : Client B M O Q V W S) :
    Client.boot asRef cl inst EInst c entropy saved = ok c' ↔
      BootRun asRef cl inst EInst c entropy saved c' := by
  constructor
  · intro h
    unfold Client.boot at h
    simp only [DhcpAddress.to_bits_eq, bind_ok] at h
    obtain ⟨c₁, hc₁, h⟩ := bind_eq_ok.mp h
    cases saved with
    | none =>
      rw [← ok_inj h]
      exact .fresh hc₁
    | some l =>
      obtain ⟨b, hb, h⟩ := bind_eq_ok.mp h
      obtain ⟨b1, hb1, h⟩ := bind_eq_ok.mp h
      split at h
      · rename_i hc
        rw [← ok_inj h]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨⟨rfl, rfl⟩, hrej⟩ := hc
        exact .reboot hc₁ hb hb1 (by simpa using hrej)
      · rename_i hc
        rw [← ok_inj h]
        refine .kept_init hc₁ hb hb1 ?_
        cases b <;> cases b1 <;> cases hr : c₁.reboot_rejected <;> simp_all
  · intro run
    unfold Client.boot
    simp only [DhcpAddress.to_bits_eq, bind_ok]
    match run with
    | .fresh (restart := hc₁) => rw [hc₁, bind_ok]
    | .reboot (restart := hc₁) (times := hb) (host := hb1) (accepted := hrej) =>
      rw [hc₁, bind_ok]
      dsimp only
      rw [hb, bind_ok, hb1, bind_ok]
      split
      · rfl
      · rename_i hc
        exact absurd (by simp [hrej]) hc
    | .kept_init (restart := hc₁) (times := hb) (host := hb1) (refused := href) =>
      rw [hc₁, bind_ok]
      dsimp only
      rw [hb, bind_ok, hb1, bind_ok]
      split
      · rename_i hc
        cases hr : c'.reboot_rejected <;> simp_all
      · rfl

end DhcpEffect
