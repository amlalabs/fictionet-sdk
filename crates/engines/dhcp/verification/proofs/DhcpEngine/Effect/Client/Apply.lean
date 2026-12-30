import DhcpEngine.Record.Address
import FictionetEngineDhcp.Groups.Client_renewable
import DhcpEngine.Effect.Result
import FictionetEngineDhcp.Groups.Client_apply
import FictionetEngineDhcp.Groups.Client_instruct

/-! # `Client::apply`, the one place proofs read it

Form: Run + iff (`ApplyRun`, `apply_effect`).

`apply` runs one command. `Boot` boots a stopped client; `NetworkChanged`
drops the lease (with a notice that its address is no longer used) and
boots with it; `Inform` starts an INFORM exchange from a stopped client for
a host address; `RenewEarly` begins renewing a renewable client; `Release`
releases the lease. Every other case refuses the command and leaves the
client as it was.

`apply_effect` states a run as `ApplyRun`. It is the only proof that
unfolds `Client.apply`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M O Q V W S E : Type _}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S) (EInst : Entropy E)

/-- A run of `Client::apply`: one constructor per outcome. -/
inductive ApplyRun (c : Client B M O Q V W S) (entropy : E) :
    Command B → Answer × Client B M O Q V W S → Prop
  | boot_refused {saved : Option (Lease B)} (phase : c.phase ≠ Phase.Stopped) :
      ApplyRun c entropy (.Boot saved) (.Refused, c)
  | boot {saved : Option (Lease B)} {c₁ : Client B M O Q V W S}
      (phase : c.phase = Phase.Stopped)
      (boot : Client.boot asRef cl inst EInst c entropy saved = ok c₁) :
      ApplyRun c entropy (.Boot saved) (.Consumed, c₁)
  | network_none {c₁ : Client B M O Q V W S} (lease : c.lease = none)
      (boot : Client.boot asRef cl inst EInst { c with lease := none } entropy none = ok c₁) :
      ApplyRun c entropy .NetworkChanged (.Consumed, c₁)
  | network_some {l : Lease B} {c₁ c₂ : Client B M O Q V W S} (lease : c.lease = some l)
      (notice : Client.notice asRef cl inst { c with lease := none }
        (.StopAddress l.configuration.address) = ok c₁)
      (boot : Client.boot asRef cl inst EInst c₁ entropy (some l) = ok c₂) :
      ApplyRun c entropy .NetworkChanged (.Consumed, c₂)
  | inform_refused {address : core.net.ip_addr.Ipv4Addr} (phase : c.phase ≠ Phase.Stopped) :
      ApplyRun c entropy (.Inform address) (.Refused, c)
  | inform_not_host {address : core.net.ip_addr.Ipv4Addr} (phase : c.phase = Phase.Stopped)
      (host : host_address (DhcpAddress.num address) = ok false) :
      ApplyRun c entropy (.Inform address) (.Refused, c)
  | inform {address : core.net.ip_addr.Ipv4Addr} {c₁ : Client B M O Q V W S}
      (phase : c.phase = Phase.Stopped) (host : host_address (DhcpAddress.num address) = ok true)
      (start : Client.start_inform asRef cl inst EInst c entropy address = ok c₁) :
      ApplyRun c entropy (.Inform address) (.Consumed, c₁)
  | renew_refused (renewable : Client.renewable asRef cl inst c = ok false) :
      ApplyRun c entropy .RenewEarly (.Refused, c)
  | renew {c₁ : Client B M O Q V W S}
      (renewable : Client.renewable asRef cl inst c = ok true)
      (begin : Client.begin_renewal asRef cl inst EInst c entropy false = ok c₁) :
      ApplyRun c entropy .RenewEarly (.Consumed, c₁)
  | release_refused (lease : c.lease = none) : ApplyRun c entropy .Release (.Refused, c)
  | release {l : Lease B} {c₁ : Client B M O Q V W S} (lease : c.lease = some l)
      (release : Client.release asRef cl inst EInst c entropy = ok c₁) :
      ApplyRun c entropy .Release (.Consumed, c₁)

/-- The effect lemma of `Client::apply`. -/
theorem apply_effect (c : Client B M O Q V W S) (entropy : E) (command : Command B)
    (r : Answer × Client B M O Q V W S) :
    Client.apply asRef cl inst EInst c entropy command = ok r ↔
      ApplyRun asRef cl inst EInst c entropy command r := by
  constructor
  · intro h
    unfold Client.apply at h
    cases command with
    | Boot saved =>
      cases hp : c.phase <;> simp only [hp] at h <;>
        first
        | (rw [← ok_inj h]; exact .boot_refused (by simp [hp]))
        | (obtain ⟨c₁, hc₁, h⟩ := bind_eq_ok.mp h
           rw [← ok_inj h]
           exact .boot hp hc₁)
    | NetworkChanged =>
      simp only [core.option.Option.take] at h
      cases hl : c.lease with
      | none =>
        simp only [hl] at h
        obtain ⟨p, hp, h⟩ := bind_eq_ok.mp h
        rw [← ok_inj hp] at h
        obtain ⟨c₁, hc₁, h⟩ := bind_eq_ok.mp h
        rw [← ok_inj h]
        exact .network_none hl hc₁
      | some l =>
        simp only [hl] at h
        obtain ⟨p, hm, h⟩ := bind_eq_ok.mp h
        obtain ⟨c₃, hc₃, hm⟩ := bind_eq_ok.mp hm
        rw [← ok_inj hm] at h
        obtain ⟨c₂, hc₂, h⟩ := bind_eq_ok.mp h
        rw [← ok_inj h]
        exact .network_some hl hc₃ hc₂
    | Inform address =>
      cases hp : c.phase <;> simp only [hp, DhcpAddress.to_bits_eq, bind_ok] at h <;>
        first
        | (rw [← ok_inj h]; exact .inform_refused (by simp [hp]))
        | (obtain ⟨b, hb, h⟩ := bind_eq_ok.mp h
           cases b
           · simp only [Bool.false_eq_true, ↓reduceIte] at h
             rw [← ok_inj h]
             exact .inform_not_host hp hb
           · simp only [↓reduceIte] at h
             obtain ⟨c₁, hc₁, h⟩ := bind_eq_ok.mp h
             rw [← ok_inj h]
             exact .inform hp hb hc₁)
    | RenewEarly =>
      obtain ⟨b, hb, h⟩ := bind_eq_ok.mp h
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        rw [← ok_inj h]
        exact .renew_refused hb
      · simp only [↓reduceIte] at h
        obtain ⟨c₁, hc₁, h⟩ := bind_eq_ok.mp h
        rw [← ok_inj h]
        exact .renew hb hc₁
    | Release =>
      cases hl : c.lease with
      | none =>
        simp only [hl] at h
        rw [← ok_inj h]
        exact .release_refused hl
      | some l =>
        simp only [hl] at h
        obtain ⟨c₁, hc₁, h⟩ := bind_eq_ok.mp h
        rw [← ok_inj h]
        exact .release hl hc₁
  · intro run
    unfold Client.apply
    simp only [DhcpAddress.to_bits_eq, bind_ok]
    cases run with
    | boot_refused hne => cases hp : c.phase <;> simp only; exact absurd hp hne
    | boot hp hc₁ => simp only [hp, hc₁, bind_ok]
    | network_none hl hc₁ =>
      refine bind_eq_ok.mpr ⟨({ c with lease := none }, none), ?_, bind_eq_ok.mpr ⟨_, hc₁, rfl⟩⟩
      simp only [hl]
    | @network_some l c₃ c₂ hl hc₃ hc₂ =>
      refine bind_eq_ok.mpr ⟨(c₃, some l), ?_, bind_eq_ok.mpr ⟨_, hc₂, rfl⟩⟩
      simp only [hl, hc₃, bind_ok]
    | inform_refused hne => cases hp : c.phase <;> simp only; exact absurd hp hne
    | inform_not_host hp hb =>
      simp only [hp, hb, bind_ok, Bool.false_eq_true, ↓reduceIte]
    | inform hp hb hc₁ => simp only [hp, hb, bind_ok, ↓reduceIte, hc₁]
    | renew_refused hb => simp only [hb, bind_ok, Bool.false_eq_true, ↓reduceIte]
    | renew hb hc₁ => simp only [hb, bind_ok, ↓reduceIte, hc₁]
    | release_refused hl => simp only [hl]
    | release hl hc₁ => simp only [hl, hc₁, bind_ok]

end DhcpEffect
