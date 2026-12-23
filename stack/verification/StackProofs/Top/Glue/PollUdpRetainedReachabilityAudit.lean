import StackProofs.Top.Glue.PollConfiguredEvolvingUdpSync
import StackProofs.Top.Glue.PollInitialSockets

/-! Constructor base case and preservation of the source invariants by
`InterfaceOf.configure` and by every step that only removes queued sends. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

section ConstructorAndPublicTransitions

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- Constructor base case from `InterfaceOf.new`, `Udp.new`, and `SocketSet.new`:
establishes `StackUdpSourcesValid s.stack`, initial `Sim` with empty sending
queue (`q₀.sending = []`), vacuous `QueueSourcesCompatible` for every target
configuration `cNew`, and `c₀.boot = boot` (excluding both bootstrap
classifications whenever `boot = .Off`). -/
theorem constructor_retained_audit_base
    {driver : device.Device D} {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32}
    {tcpHost : fictionet_layer_tcp.Tcp TM B G C O} {tcpEntries : TE}
    {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : UdpState} {udpEntries : UE} {caps : sockets.Capacities} {ss : Sockets}
    {boot : Bootstrap}
    (hRows : RowsOk udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (hBoot : udp.fictionet_layer_udpmemoryMemoryInst.BOOTSTRAP = ok boot)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startUdp : Udp.new udp.fictionet_layer_udpmemoryMemoryInst udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss)) :
    let mem := udp.fictionet_layer_udpmemoryMemoryInst
    let ad : UdpEffect.AddressLists :=
      { v4 := Udp.Host.readOr (mem.AddressListInst.ipv4 udpArenas.addresses) (Slice.new U32),
        v6 := Udp.Host.readOr (mem.AddressListInst.ipv6 udpArenas.addresses) (Slice.new U128),
        any_ip := Udp.Host.readOr (mem.AddressListInst.any_ip udpArenas.addresses) false }
    let c₀ : Cfg :=
      { s4 := Udp.Host.readOr (source4_of mem.AddressListInst udpHost.source4 udpArenas.addresses) udpHost.source4,
        s6 := udpHost.source6, z4 := udpHost.size4_max, z6 := udpHost.size6_max,
        cap := udpCfg.payload_bytes.val, ephemeralKey := udpHost.ephemeral_key,
        slotCount := Udp.Host.udpSlotCount mem.fictionet_corelayerRowsSelf_RowsSocketInst udpArenas.rows,
        addrs := ad, boot := boot }
    let q₀ : Udp.Host.Run := { host := { ports := [] }, sending := [], errors := [] }
    StackUdpSourcesValid s.stack ∧
    ss.udp.udp = udpState ∧
    c₀.boot = boot ∧
    (∃ n, CfgOk c₀ ∧ Sim mem c₀ ss.udp.udp q₀ [] n) ∧
    (∀ cNew : Cfg, QueueSourcesCompatible cNew q₀) := by
  have hValid := iface_new_udpSourcesValid ifaceNew
  have hFields := socket_set_new_fields sockNew
  obtain ⟨n, hOk, hSim, _, _⟩ :=
    UdpLayerSim.new_sim udp.fictionet_layer_udpmemoryMemoryInst hRows udpCfg udpHost udpArenas udpState hBoot startUdp
  refine ⟨hValid, hFields.udpLayerEq, rfl, ⟨n, hOk, hFields.udpLayerEq ▸ hSim⟩, fun _ p hp => by cases hp⟩

/-- Public `InterfaceOf.configure` either rejects (leaving `s.stack` unchanged)
or commits with `StackUdpSourcesValid s'.stack` when the evolved native IP
relation holds on the returned IP state. Because `InterfaceOf.configure` acts
only on `self` and never inspects `SocketSet`, discharging source compatibility
for non-empty queued ordinary sends requires a queue-level invariant across the
subsequent `sync_sockets_slow`. -/
theorem iface_configure_preserves_udpSourcesValid
    {c : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
    {g4 : List U32} {g6 : List U128}
    {six : StartSix}
    {ctor : FictionetSpec.Ip.Host.Whole.State → Prop}
    {s s' : iface.InterfaceOf R MB} {applied : Bool}
    {addr : iface.Addressing} {log : List IpEvolvedEv} {h : List IpLayerTop.IpEv}
    (valid : StackUdpSourcesValid s.stack)
    (hCfg : iface.InterfaceOf.configure s addr = ok (applied, s'))
    (relOut : IpNativeEvolvedRel c e4 g4 g6 six ctor s'.stack.ip log h) :
    StackUdpSourcesValid s'.stack ∧ (applied = false → s'.stack = s.stack) := by
  unfold iface.InterfaceOf.configure at hCfg
  obtain ⟨⟨b, st'⟩, hSt, hTail⟩ := Library.bind_ok_inv hCfg
  change (if b = true then
      ok (true, { s with cx := { s.cx with addressing := addr }, changed := false, stack := st' })
    else ok (false, { s with stack := st' })) = ok (applied, s') at hTail
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hTail
    obtain ⟨rfl, rfl⟩ := hTail
    have hSame := (stack_configure_return_fields hSt).1 rfl
    exact ⟨hSame ▸ valid, fun _ => hSame⟩
  | true =>
    simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at hTail
    obtain ⟨rfl, rfl⟩ := hTail
    exact ⟨relOut.configure_udpSourcesValid valid hSt, fun hF => by cases hF⟩

/-- Any survivor-monotone transition (`∀ p ∈ q'.sending, p ∈ q.sending`) —
including every drained `sync_sockets_slow` prefix in
`sync_sockets_slow_retained_check_sources_readback` — inductively preserves
empty sending queues, explicit-source-only queues, and host-address subset
invariants on queued nonzero sources. -/
theorem survivor_monotone_preserves_queue_invariants
    {q q' : Udp.Host.Run} (hSub : ∀ p ∈ q'.sending, p ∈ q.sending) :
    (q.sending = [] → q'.sending = []) ∧
    ((∀ p ∈ q.sending, p.req.source ≠ none) → ∀ p ∈ q'.sending, p.req.source ≠ none) ∧
    (∀ S : Udp.Host.Address → Prop,
      (∀ p ∈ q.sending, ∀ a, p.source = some a → a.zero = false → S a) →
      ∀ p ∈ q'.sending, ∀ a, p.source = some a → a.zero = false → S a) := by
  refine ⟨fun hEmpty => ?_, fun hExp p hp => hExp p (hSub p hp),
    fun S hS p hp a ha hNz => hS p (hSub p hp) a ha hNz⟩
  cases hs : q'.sending with
  | nil => rfl
  | cons p _ =>
    have hm := hSub p (by rw [hs]; exact List.mem_cons_self)
    rw [hEmpty] at hm; cases hm

end ConstructorAndPublicTransitions

#print axioms constructor_retained_audit_base
#print axioms iface_configure_preserves_udpSourcesValid
#print axioms survivor_monotone_preserves_queue_invariants

end StackGlue.Poll
