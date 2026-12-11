import StackProofs.Lemmas.Driven.Within
import StackProofs.Lemmas.Driven.Up

/-! # Step `udpErrors`: one `pull` of the UDP host

`drain_udp_send_errors` (`net/src/iface.rs:2710`) pulls the upper's UDP
host at the stack's time: a SEND error UDP owes is handed up
(`StackDriven.Call.udpErrors`). UDP's `MeetsRfc.pull` clause takes it by
events at the call; a record it hands up crosses the stack's top side,
tagged with the second transport (`Joins.secondUp`). No frame crosses; the
stack's own facts read no host (`Own.hosts`).

* `udp_errors_returns`: from a related state the pull returns.
* `udp_errors_keeps`: the pull keeps the relation, UDP's log grown by events
  at its clock at the stack's time, and nothing crosses below. -/

open Aeneas Aeneas.Std Result
open fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackDriven

variable {R MB : Usize}

variable {M Bf Rn Rw Ow UX UM UP UR UAD : Type}
  {E₁ E₂ E₃ E₄ Q₁ A₁ Q₂ A₂ Q₃ X₃ : Type}
  {B₁ U₁ W₁ D₁ B₂ U₂ W₂ D₂ B₃ U₃ W₃ D₃ B₄ U₄ W₄ D₄ : Type}
  {umem : fictionet_layer_udp.memory.Memory UX UM UP UR UAD}
  {r₁ : Rfc E₁ B₁ U₁ W₁ D₁} {r₂ : Rfc E₂ B₂ U₂ W₂ D₂} {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
  {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
  {rd₄ : Reading B₄ U₄ W₄ D₄ (Took IpUp Refusal)
      (Told UdpUp (Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize
        fictionet_interface_datagrams.IcmpMessage) × Slice U8) Refusal)
      (Asked fictionet_core.layer.NoUnit fictionet_interface_datagrams_with_ports.RecvError
        (fictionet_interface_datagrams_with_ports.ToUdp Usize (Slice U8) × Slice U8))
      (Item IpReq Unreachable)}
  {b₄ : Nat} {bk₂ : Unreachable → IpUp → Prop}
  {u₄ : fictionet_interface_datagrams_with_ports.RecvError → UdpUp → Prop}
  {sz₂ : IpReq → Nat → Prop} {sz₄ : fictionet_core.layer.NoUnit → Nat → Prop}
  {Rel₁ : LinkState → List E₁ → List (LinkEv Q₁ A₁) → Prop}
  {Rel₂ : (IpState R MB) → List E₂ → List (IpEv Q₂ A₂) → Prop}
  {Rel₃ : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow → List E₃ → List (TcpEv Q₃ X₃) → Prop}
  {Rel₄ : fictionet_layer_udp.Udp UX UM UP UR UAD → List E₄ →
    List (UdpEv (fictionet_interface_datagrams_with_ports.ToUdp Usize (Slice U8) × Slice U8)
      (Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize
        fictionet_interface_datagrams.IcmpMessage) × Slice U8)) → Prop}

/-- **`udpErrors` returns.** From a related state, UDP's `pull` at the
stack's time returns. -/
theorem udp_errors_returns
    (m₄ : Machines.Calls.MeetsRfc (udpTakes umem) (udpApi umem) r₄ rd₄ b₄ bk₂ u₄ Rel₄ sz₄ sz₂)
    {s : State R MB M Bf Rn Rw Ow UX UM UP UR UAD} {g : List (Part E₁ E₂ E₃ E₄)} {H}
    (hr : Rel Rel₁ Rel₂ Rel₃ Rel₄ s g H) :
    ∃ r, (udpTakes umem).pull s.up.udp s.stack.last_now = ok r := by
  obtain ⟨_, _, _, _, _, -, -, -, i₄, -, -⟩ := hr
  obtain ⟨p, udp', -, run, -⟩ := m₄.pull s.stack.last_now i₄
  exact ⟨(p, udp'), run⟩

/-- **`udpErrors` keeps the relation.** A pull of the UDP host at the
stack's time keeps the driven relation: UDP's log grows by events at its
clock, a record it hands up crosses the stack's top side, and no frame
crosses below. -/
theorem udp_errors_keeps
    (m₄ : Machines.Calls.MeetsRfc (udpTakes umem) (udpApi umem) r₄ rd₄ b₄ bk₂ u₄ Rel₄ sz₄ sz₂)
    {s : State R MB M Bf Rn Rw Ow UX UM UP UR UAD} {g : List (Part E₁ E₂ E₃ E₄)} {H}
    (hr : Rel Rel₁ Rel₂ Rel₃ Rel₄ s g H)
    {p : fictionet_core.layer.Pulled UdpUp} {udp' : fictionet_layer_udp.Udp UX UM UP UR UAD}
    (hc : (udpTakes umem).pull s.up.udp s.stack.last_now = ok (p, udp')) :
    ∃ H', StackWithin r₁ r₂ r₃ r₄ (Rel Rel₁ Rel₂ Rel₃ Rel₄) g s.stack.last_now
        { s with up := { s.up with udp := udp' } } H' ∧ Crossed .quiet H H' := by
  obtain ⟨⟨l₁, l₂, l₃, l₄, h₁, h₂, hp, h₃, h₄, i₁, i₂, i₃, i₄, j, t₁, t₂, t₃, t₄⟩, o⟩ :=
    Grown.start (r₁ := r₁) (r₂ := r₂) (r₃ := r₃) (r₄ := r₄) s.stack.last_now hr
  obtain ⟨p', udp'', es, run, i₄', at', on, -⟩ := m₄.pull s.stack.last_now i₄
  rw [hc] at run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  have t₄' := stamped_grow t₄ at' on
  have o' := Own.hosts o s.up.tcp udp'
  cases p with
  | Up x =>
    exact ⟨_, Grown.finish ⟨l₁, l₂, l₃, l₄ ++ es, h₁, h₂, _, h₃, _, i₁, i₂, i₃, i₄',
      j.secondUp (.record x), t₁, t₂, t₃, t₄'⟩ o', by simp [Crossed, Quietly]⟩
  | Taken =>
    exact ⟨H, Grown.finish ⟨l₁, l₂, l₃, l₄ ++ es, h₁, h₂, hp, h₃, h₄ ++ [], i₁, i₂, i₃, i₄',
      by simpa using j, t₁, t₂, t₃, t₄'⟩ o', by simp [Crossed, Quietly]⟩
  | Nothing =>
    exact ⟨H, Grown.finish ⟨l₁, l₂, l₃, l₄ ++ es, h₁, h₂, hp, h₃, h₄ ++ [], i₁, i₂, i₃, i₄',
      by simpa using j, t₁, t₂, t₃, t₄'⟩ o', by simp [Crossed, Quietly]⟩

end StackDriven
