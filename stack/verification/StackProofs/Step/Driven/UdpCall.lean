import StackProofs.Lemmas.Driven.Within
import StackProofs.Lemmas.Driven.Api

/-! # Step `udpCall`: a socket call on the UDP host

`net` calls `Udp::call` on the upper's UDP host at the stack's time
(`StackDriven.Call.udpCall`). It is a call of UDP's own API, which is the
stack's: UDP's `MeetsRfc.call` clause takes it by events at the call, and the
call and its answer cross the stack's top side, tagged with the second
transport (`Joins.secondCall`). No frame crosses; the stack's own facts read
no host (`Own.hosts`).

* `udp_call_returns`: from a related state the call returns, on any
  argument.
* `udp_call_keeps`: the call keeps the relation, UDP's log grown by events at
  its clock at the stack's time, and nothing crosses below. -/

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

/-- **`udpCall` returns.** From a related state, `Udp::call` at the stack's
time returns on any call and buffer. -/
theorem udp_call_returns
    (m₄ : Machines.Calls.MeetsRfc (udpTakes umem) (udpApi umem) r₄ rd₄ b₄ bk₂ u₄ Rel₄ sz₄ sz₂)
    {s : State R MB M Bf Rn Rw Ow UX UM UP UR UAD} {g : List (Part E₁ E₂ E₃ E₄)} {H}
    (hr : Rel Rel₁ Rel₂ Rel₃ Rel₄ s g H)
    (q : fictionet_interface_datagrams_with_ports.ToUdp Usize (Slice U8)) (out : Slice U8) :
    ∃ r, fictionet_layer_udp.Udp.call umem s.up.udp s.stack.last_now q out = ok r := by
  obtain ⟨_, _, _, _, _, -, -, -, i₄, -, -⟩ := hr
  obtain ⟨_, _, -, run, -⟩ := m₄.call s.stack.last_now (q, out) trivial i₄
  obtain ⟨r, hr', -⟩ := bind_ok_inv run
  exact ⟨r, hr'⟩

/-- **`udpCall` keeps the relation.** A socket call on the UDP host at the
stack's time keeps the driven relation: UDP's log grows by events at its
clock, the call and its answer cross the stack's top side, and no frame
crosses below. -/
theorem udp_call_keeps
    (m₄ : Machines.Calls.MeetsRfc (udpTakes umem) (udpApi umem) r₄ rd₄ b₄ bk₂ u₄ Rel₄ sz₄ sz₂)
    {s : State R MB M Bf Rn Rw Ow UX UM UP UR UAD} {g : List (Part E₁ E₂ E₃ E₄)} {H}
    (hr : Rel Rel₁ Rel₂ Rel₃ Rel₄ s g H)
    {q : fictionet_interface_datagrams_with_ports.ToUdp Usize (Slice U8)} {out out' : Slice U8}
    {x : Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize
      fictionet_interface_datagrams.IcmpMessage)}
    {udp' : fictionet_layer_udp.Udp UX UM UP UR UAD}
    (hc : fictionet_layer_udp.Udp.call umem s.up.udp s.stack.last_now q out = ok (x, udp', out')) :
    ∃ H', StackWithin r₁ r₂ r₃ r₄ (Rel Rel₁ Rel₂ Rel₃ Rel₄) g s.stack.last_now
        { s with up := { s.up with udp := udp' } } H' ∧ Crossed .quiet H H' := by
  obtain ⟨⟨l₁, l₂, l₃, l₄, h₁, h₂, hp, h₃, h₄, i₁, i₂, i₃, i₄, j, t₁, t₂, t₃, t₄⟩, o⟩ :=
    Grown.start (r₁ := r₁) (r₂ := r₂) (r₃ := r₃) (r₄ := r₄) s.stack.last_now hr
  obtain ⟨x', udp'', es, run, i₄', at', on⟩ := m₄.call s.stack.last_now (q, out) trivial i₄
  have hrun : (udpApi umem).call s.up.udp s.stack.last_now (q, out) = ok ((x, out'), udp') := by
    simp only [udpApi, hc, Std.bind_ok]
    rfl
  rw [hrun] at run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  refine ⟨_, Grown.finish ⟨l₁, l₂, l₃, l₄ ++ es, h₁, h₂, _, h₃, _, i₁, i₂, i₃, i₄',
    j.secondCall (q, out) (x, out'), t₁, t₂, t₃, stamped_grow t₄ at' on⟩
    (Own.hosts o s.up.tcp udp'), by simp [Crossed, Quietly]⟩

end StackDriven
