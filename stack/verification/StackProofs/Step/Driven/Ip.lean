import StackProofs.Lemmas.Driven.PrepareIp

/-! # The driven step `ip`: `prepare_ip`, whatever it answers

`net`'s `drain_ip` (`net/src/iface.rs:546`) calls `Stack::prepare_ip` and
stops there when the device has no transmit buffer, or when IP's unit
waits on the link's next hop (`DrainLink`). From a related state the call
returns and keeps the relation: IP's log grows by its `prepare` and the
`unsent` of each unit the link can never send (its SEND error handed up
from the link), the link's by its `header` refusals and its `want`, at the
stack's time; nothing crosses the stack's outer sides. -/

open Aeneas Aeneas.Std Result
open fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackDriven

variable {R MB : Usize}

variable {M Bf Rn Rw Ow UX UM UP UR UAD : Type}
variable {E₁ E₂ E₃ E₄ Q₂ A₂ Q₃ X₃ Q₄ X₄ : Type}
variable {B₁ U₁ W₁ D₁ B₂ U₂ W₂ D₂ B₃ U₃ W₃ D₃ B₄ U₄ W₄ D₄ : Type}
variable {r₁ : Rfc E₁ B₁ U₁ W₁ D₁} {r₂ : Rfc E₂ B₂ U₂ W₂ D₂} {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
  {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
  {rd₁ : Reading B₁ U₁ W₁ D₁ (Took Frame Refusal)
    (Told ToIp fictionet_interface_packets.LinkAnswer Refusal)
    (Asked LinkReq fictionet_interface_packets.Taken fictionet_interface_packets.LinkCall)
    (Item Device Device)}
  {rd₂ : Reading B₂ U₂ W₂ D₂ (Took ToIp Refusal) (Told IpUp A₂ Refusal)
    (Asked IpReq (fictionet_core.layer.PairRefusal IpUp Unreachable) Q₂)
    (Item LinkReq fictionet_interface_packets.Taken)}
  {ipApi : Api (IpState R MB) Q₂ A₂}
  {b₁ b₂ : Nat} {back : Device → Frame → Prop} {bk₁ : fictionet_interface_packets.Taken → ToIp → Prop}
  {bk₂ : Unreachable → IpUp → Prop} {sz₀ : Device → Nat → Prop} {sz₁ : LinkReq → Nat → Prop}
  {sz₂ : IpReq → Nat → Prop}
variable {Rel₁ : LinkState → List E₁ → List LinkH → Prop}
  {Rel₂ : (IpState R MB) → List E₂ → List (IpEv Q₂ A₂) → Prop}
  {Rel₃ : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow → List E₃ → List (TcpEv Q₃ X₃) → Prop}
  {Rel₄ : fictionet_layer_udp.Udp UX UM UP UR UAD → List E₄ → List (UdpEv Q₄ X₄) → Prop}

/-- **`prepare_ip` returns** from a related state, when a link header and
an IP unit always fit a `usize` together (`b₁ + b₂ ≤ usize::MAX`). -/
theorem ip_returns
    (hl : Machines.Calls.MeetsRfc linkTakes linkApi r₁ rd₁ b₁ back bk₁ Rel₁ sz₁ sz₀)
    (hi : Machines.Calls.MeetsRfc (ipTakes R MB) ipApi r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁)
    (fits : b₁ + b₂ ≤ Usize.max)
    {s : State R MB M Bf Rn Rw Ow UX UM UP UR UAD} {g : List (Part E₁ E₂ E₃ E₄)}
    {H : List (DrivenEv Q₃ X₃ Q₄ X₄)} (hrel : Rel Rel₁ Rel₂ Rel₃ Rel₄ s g H) :
    ∃ r, tx.Stack.prepare_ip s.stack = ok r := by
  obtain ⟨h₁, h₂, hp, h₃, h₄, e₁, e₂, -, -, -, -⟩ := hrel
  obtain ⟨r, run⟩ := prepare_ip_run_returns hl hi fits s.stack.last_now e₁ none e₂
  exact prepare_ip_returns run

/-- **The step `ip`.** From a related state, `prepare_ip`, whatever it
answers, keeps the relation: each part's log grows by events at the clock
it reads at the stack's time, and nothing crosses the outer sides. -/
theorem ip_keeps
    (hl : Machines.Calls.MeetsRfc linkTakes linkApi r₁ rd₁ b₁ back bk₁ Rel₁ sz₁ sz₀)
    (hi : Machines.Calls.MeetsRfc (ipTakes R MB) ipApi r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁)
    (lo : LinkOwn r₁ Rel₁) (io : IpOwn r₂ Rel₂)
    {s : State R MB M Bf Rn Rw Ow UX UM UP UR UAD} {g : List (Part E₁ E₂ E₃ E₄)}
    {H : List (DrivenEv Q₃ X₃ Q₄ X₄)} (hrel : Rel Rel₁ Rel₂ Rel₃ Rel₄ s g H)
    {step : Option tx.IpStep} {st' : (Stack R MB)} (run : tx.Stack.prepare_ip s.stack = ok (step, st')) :
    ∃ H', StackWithin r₁ r₂ r₃ r₄ (Rel Rel₁ Rel₂ Rel₃ Rel₄) g s.stack.last_now
      { s with stack := st' } H' ∧ Crossed .quiet H H' := by
  obtain ⟨h₁, h₂, hp, h₃, h₄, o₁, o₂, o₃, o₄, j, own⟩ := rel_holds (r₁ := r₁) (r₂ := r₂)
    (r₃ := r₃) (r₄ := r₄) hrel s.stack.last_now
  obtain ⟨r, prun, -, est, due⟩ := prepare_ip_parts run
  obtain ⟨l₁', l₂', h₁', h₂', q₁, q₂, j', lk, ik, -⟩ := prepare_ip_run_keeps hl hi lo io prun rfl o₁ o₂ j
  have f₁ : st'.link = r.1 := by rw [est]
  have f₂ : st'.ip = r.2.1 := by rw [est]
  have f₃ : st'.last_now = s.stack.last_now := by rw [est]
  refine ⟨H, within_of_holds (by rw [f₁]; exact q₁) (by rw [f₂]; exact q₂) o₃ o₄ j' ?_, rfl, rfl⟩
  refine own_of_keeps own ?_ ?_ f₃ rfl ?_
  · rw [f₁]
    exact lk
  · rw [f₂]
    exact ik
  · rw [f₁]
    exact due

end StackDriven
