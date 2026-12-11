import StackProofs.Lemmas.Driven.Hyps
import StackProofs.Lemmas.Driven.Up
import StackProofs.Lemmas.Driven.Down
import StackProofs.Effect.Tx.DrainUdpPulls
import StackProofs.Effect.Tx.DrainUdpPullsLoop
import StackProofs.Effect.Tx.TxIpHeader
import LinkLayer.Effect.Decide

/-! # UDP's egress, the shared parts

* `udp_drain_keeps`: `drain_udp_pulls` after a refused SEND: one `pull`
  hands the SEND error up (bridge U1 ends the loop there), its record out of
  the stack's top.
* `tx_ip_header_cases`: what `tx_ip_header` answers from IP's header and the
  link's family. -/

open Aeneas Aeneas.Std Result
open fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackDriven

variable {R MB : Usize}

variable {M Bf Rn Rw Ow UX UM UP UR UAD : Type}
  {E₁ E₂ E₃ E₄ Q₂ A₂ Q₃ X₃ : Type}
  {B₁ U₁ W₁ D₁ B₂ U₂ W₂ D₂ B₃ U₃ W₃ D₃ B₄ U₄ W₄ D₄ : Type}
  {tmem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow}
  {umem : fictionet_layer_udp.memory.Memory UX UM UP UR UAD}
  {r₁ : Rfc E₁ B₁ U₁ W₁ D₁} {r₂ : Rfc E₂ B₂ U₂ W₂ D₂} {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
  {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
  {rd₁ : Reading B₁ U₁ W₁ D₁ (Took Frame Refusal)
      (Told ToIp fictionet_interface_packets.LinkAnswer Refusal)
      (Asked LinkReq fictionet_interface_packets.Taken fictionet_interface_packets.LinkCall)
      (Item Device Device)}
  {rd₂ : Reading B₂ U₂ W₂ D₂ (Took ToIp Refusal) (Told IpUp A₂ Refusal)
      (Asked IpReq (fictionet_core.layer.PairRefusal IpUp Unreachable) Q₂)
      (Item LinkReq fictionet_interface_packets.Taken)}
  {rd₃ : Reading B₃ U₃ W₃ D₃ (Took IpUp Refusal) (Told TcpUp X₃ Refusal)
      (Asked fictionet_core.layer.NoUnit fictionet_interface_streams.tcp.TcpError Q₃)
      (Item IpReq Unreachable)}
  {rd₄ : Reading B₄ U₄ W₄ D₄ (Took IpUp Refusal)
      (Told UdpUp (Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize
        fictionet_interface_datagrams.IcmpMessage) × Slice U8) Refusal)
      (Asked fictionet_core.layer.NoUnit fictionet_interface_datagrams_with_ports.RecvError
        (fictionet_interface_datagrams_with_ports.ToUdp Usize (Slice U8) × Slice U8))
      (Item IpReq Unreachable)}
  {ipApi : Api (IpState R MB) Q₂ A₂} {tcpTakes : TcpTakes M Bf Rn Rw Ow}
  {tcpApi : Api (fictionet_layer_tcp.Tcp M Bf Rn Rw Ow) Q₃ X₃}
  {b₁ b₂ b₃ b₄ : Nat} {back : Device → Frame → Prop}
  {bk₁ : fictionet_interface_packets.Taken → ToIp → Prop}
  {bk₂ : Unreachable → IpUp → Prop}
  {u₃ : fictionet_interface_streams.tcp.TcpError → TcpUp → Prop}
  {u₄ : fictionet_interface_datagrams_with_ports.RecvError → UdpUp → Prop}
  {sz₀ : Device → Nat → Prop} {sz₁ : LinkReq → Nat → Prop} {sz₂ : IpReq → Nat → Prop}
  {sz₃ sz₄ : fictionet_core.layer.NoUnit → Nat → Prop}
  {Rel₁ : LinkState → List E₁ →
    List (LinkEv fictionet_interface_packets.LinkCall fictionet_interface_packets.LinkAnswer) → Prop}
  {Rel₂ : (IpState R MB) → List E₂ → List (IpEv Q₂ A₂) → Prop}
  {Rel₃ : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow → List E₃ → List (TcpEv Q₃ X₃) → Prop}
  {Rel₄ : fictionet_layer_udp.Udp UX UM UP UR UAD → List E₄ →
    List (UdpEv (fictionet_interface_datagrams_with_ports.ToUdp Usize (Slice U8) × Slice U8)
      (Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize
        fictionet_interface_datagrams.IcmpMessage) × Slice U8)) → Prop}

/-- **`drain_udp_pulls` keeps UDP.** From UDP related at a log stamped at
`T`, the drain returns; UDP stays related at a log stamped at `T`, what it
handed up out of the stack's top. -/
theorem udp_drain_keeps
    (m₄ : Machines.Calls.MeetsRfc (udpTakes umem) (udpApi umem) r₄ rd₄ b₄ bk₂ u₄ Rel₄ sz₄ sz₂)
    (pc : PullClears umem Rel₄) {u : fictionet_layer_udp.Udp UX UM UP UR UAD} {g₄ l₄ : List E₄}
    {T : U64} {h₄ : List (UdpEv _ _)} (i₄ : Rel₄ u l₄ h₄) (t₄ : Stamped r₄ g₄ T l₄) :
    ∃ u' l₄' e₄, tx.drain_udp_pulls umem u T = ok u' ∧ Rel₄ u' l₄' (h₄ ++ e₄) ∧
      Stamped r₄ g₄ T l₄' ∧
      ∀ {h₁ : List (LinkEv fictionet_interface_packets.LinkCall fictionet_interface_packets.LinkAnswer)}
        {h₂ : List (IpEv Q₂ A₂)} {hp} {h₃ : List (TcpEv Q₃ X₃)} {H},
        DJoins h₁ h₂ hp h₃ h₄ H →
        ∃ ep E, DJoins h₁ h₂ (hp ++ ep) h₃ (h₄ ++ e₄) (H ++ E) ∧ came E = [] ∧ downs E = [] := by
  rw [StackEffect.Tx.drain_udp_pulls_eq, StackEffect.Tx.drain_udp_pulls_loop_eq]
  cases hse : u.send_error with
  | none =>
    refine ⟨u, l₄, [], ?_, by simpa using i₄, t₄, fun j => ⟨[], [], by simpa using j, rfl, rfl⟩⟩
    simp only [↓reduceIte]
    rw [StackEffect.Tx.drain_udp_pulls_loop_eq]
    simp
  | some e =>
    obtain ⟨p, u₁, es, hp, i₄', at', on, -⟩ := m₄.pull T i₄
    have cleared := pc _ _ _ T p u₁ i₄ (by rw [hse]; simp) hp
    have hp' : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull
        umem u T = ok (p, u₁) := hp
    have tail : tx.drain_udp_pulls_loop umem u₁ T true = ok u₁ := by
      rw [StackEffect.Tx.drain_udp_pulls_loop_eq, cleared]
      simp only [↓reduceIte]
      rw [StackEffect.Tx.drain_udp_pulls_loop_eq]
      simp
    refine ⟨u₁, l₄ ++ es, pulled p, ?_, i₄', stamped_grow t₄ at' on, fun j => ?_⟩
    · simp only [↓reduceIte, hp', bind_ok, Aeneas.Std.uncurry, tail]
    · cases p with
      | Up x => exact ⟨_, _, j.secondUp (.record x), by simp, by simp⟩
      | Taken => exact ⟨[], [], by simpa [pulled] using j, rfl, rfl⟩
      | Nothing => exact ⟨[], [], by simpa [pulled] using j, rfl, rfl⟩

/-- **What `tx_ip_header` answers**: IP's header `a`, kept when the link
carries the destination's family or `a` is not `Now`; a `Now` to a family
the link does not carry is refused `LocalNetwork`. -/
theorem tx_ip_header_cases {st : (Stack R MB)} {rq : IpReq}
    {r : fictionet_core.layer.Sending (fictionet_interface_packets.Frame U32) Refusal}
    (h : tx.Stack.tx_ip_header st rq = ok r) :
    ∃ a, (ipTakes R MB).LayerInst.header st.ip rq = ok a ∧
      ((fictionet_layer_link.Link.supports_family
          fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
          st.link rq.destination = ok true ∧ r = a) ∨
       (fictionet_layer_link.Link.supports_family
          fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
          st.link rq.destination = ok false ∧
        ((∃ hd, a = .Now hd) ∧ r = .Never .LocalNetwork ∨ (∀ hd, a ≠ .Now hd) ∧ r = a))) := by
  rw [StackEffect.Tx.tx_ip_header_eq] at h
  obtain ⟨c, hc, h⟩ := bind_ok_inv h
  obtain ⟨a, ha, h⟩ := bind_ok_inv h
  refine ⟨a, ha, ?_⟩
  cases c with
  | true =>
    simp only [↓reduceIte] at h
    exact Or.inl ⟨hc, (Result.ok_injective h).symm⟩
  | false =>
    refine Or.inr ⟨hc, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases a with
    | Now hd =>
      simp only [bind_ok, ↓reduceIte] at h
      exact Or.inl ⟨⟨hd, rfl⟩, (Result.ok_injective h).symm⟩
    | Later =>
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at h
      exact Or.inr ⟨(fun _ e => by cases e), (Result.ok_injective h).symm⟩
    | Never f =>
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at h
      exact Or.inr ⟨(fun _ e => by cases e), (Result.ok_injective h).symm⟩

/-- `tx_ip_header` returns when IP's header does. -/
theorem tx_ip_header_returns {st : (Stack R MB)} {rq : IpReq} {a}
    (ha : (ipTakes R MB).LayerInst.header st.ip rq = ok a) : ∃ r, tx.Stack.tx_ip_header st rq = ok r := by
  have ha' : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
      (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
      st.ip { rq with options := () } = ok a := ha
  rw [StackEffect.Tx.tx_ip_header_eq, LinkEffect.supports_family_eq fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32,
    bind_ok, ha', bind_ok]
  split
  · exact ⟨_, rfl⟩
  · cases a <;> simp
    split <;> exact ⟨_, rfl⟩

section RefusedJoins
variable {Q₁ A₁ Q₄ X₄ : Type} {h₁ : List (LinkEv Q₁ A₁)} {h₂ : List (IpEv Q₂ A₂)}
  {hp : List (PairLog Q₃ X₃ Q₄ X₄)} {h₃ : List (TcpEv Q₃ X₃)} {h₄ : List (UdpEv Q₄ X₄)}
  {H : List (DrivenEv Q₃ X₃ Q₄ X₄)}

/-- The joins after UDP asked IP to send and IP refused for good. -/
theorem joins_ip_never (j : DJoins h₁ h₂ hp h₃ h₄ H) (rq : IpReq) (f : Refusal) :
    ∃ ep, DJoins h₁ (h₂ ++ [.above (.request rq), .up (.never f)]) (hp ++ ep) h₃
      (h₄ ++ [.down (.request rq), .unsent f]) H :=
  ⟨_, by simpa [Item.lift, Item.asked] using (j.secondDown (.request rq)).ipNeverSecond f⟩

/-- The joins after UDP asked IP to send, IP asked the link, and the link
refused for good. -/
theorem joins_link_never (j : DJoins h₁ h₂ hp h₃ h₄ H) (rq : IpReq) (rq' : LinkReq) (f : Refusal) :
    ∃ ep, DJoins (h₁ ++ [.above (.request rq'), .up (.never f)])
      (h₂ ++ [.above (.request rq), .down (.request rq'), .unsent f, .up (.never f)]) (hp ++ ep) h₃
      (h₄ ++ [.down (.request rq), .unsent f]) H :=
  ⟨_, by simpa [Item.lift, Item.asked] using
    ((((j.secondDown (.request rq)).ipDown (.request rq')).linkNever f).ipNeverSecond f)⟩

/-- The joins after UDP's unit went down through IP and the link and out of
the stack. -/
theorem joins_unit_down (j : DJoins h₁ h₂ hp h₃ h₄ H) (rq : IpReq) (o₄ : List U8) (rq' : LinkReq)
    (o₂ : List U8) (d : Device) (o₁ : List U8) :
    ∃ ep, DJoins (h₁ ++ [.above (.unit rq' o₂), .down (.unit d o₁)])
      (h₂ ++ [.above (.unit rq o₄), .down (.unit rq' o₂)]) (hp ++ ep) h₃ (h₄ ++ [.down (.unit rq o₄)])
      (H ++ [.down (.unit d o₁)]) :=
  ⟨_, by simpa [Item.lift, Item.asked] using
    (((j.secondDown (.unit rq o₄)).ipDown (.unit rq' o₂)).linkDown (.unit d o₁))⟩

/-- The joins after UDP's `deferred` call recorded a deferral (`.deferred`):
it crosses no join and no outer side; the pair's log carries it as UDP's. -/
theorem joins_second_deferred (j : DJoins h₁ h₂ hp h₃ h₄ H) (t : Nat) :
    DJoins h₁ h₂ (hp ++ [.deferred t]) h₃ (h₄ ++ [.deferred t]) H := by
  have mg := Merge.second (n₁ := fictionet_layer_tcp.PROTOCOL) (n₂ := fictionet_layer_udp.PROTOCOL)
    (num := upRouted) (h₁ := ([] : List (TcpEv Q₃ X₃)))
    [(.deferred t : UdpEv Q₄ X₄)] Merge.nil (by simp)
  simpa using j.append (e₁ := []) (e₂ := []) (ep := [.deferred t]) (e₃ := []) (e₄ := [.deferred t])
    (E := []) ⟨Passed.nil, ⟨by simp, by simp⟩, by simpa [Ev.lift] using mg, by simp, by simp,
      by simp, by simp, by simp⟩

end RefusedJoins

end StackDriven
