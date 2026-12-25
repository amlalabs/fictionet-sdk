import StackProofs.Top.Glue.PollEntryIpNativeCapPublic
import StackProofs.Top.Glue.PollBuilderFirstPoll

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage StackEffect.StorageSliceVec
open LinkLayerForm

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr

theorem AdmittedEmptyRoutesCapOutcome.mapObservation
    {tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp}
    {tcpCfg : fictionet_layer_tcp.memory.Config} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {dev dev' : D}
    {s : iface.InterfaceOf R MB} {ss : Socks} {out : State}
    {linkRel : _root_.Link.Calls.Config → StackDriven.LinkState → List LinkConfigEv → List PollLinkEv → Prop}
    {before after : Prop}
    (outcome : AdmittedEmptyRoutesCapOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      linkRel before)
    (map : before → after) :
    AdmittedEmptyRoutesCapOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out linkRel after := by
  obtain ⟨cfg, link, pack, ipCfg, ctor, udpCfg, facts, count, udpPack, linkMtu,
    ipMtu, linkForm, linkRelEq, udpForm, udpRelEq, bundle, control, final, sameDev, obs, rest⟩ := outcome
  exact ⟨cfg, link, pack, ipCfg, ctor, udpCfg, facts, count, udpPack, linkMtu,
    ipMtu, linkForm, linkRelEq, udpForm, udpRelEq, bundle, control, final, sameDev, map obs, rest⟩

/-- The full-range empty-route capacity proof starts at the actual first
poll of the cold builder, with observations on its original socket set. -/
theorem public_full_range_empty_routes_cap_cold_first_poll
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks}
    {timestamp : time.Instant} {out : State} {answer : iface.PollResult}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp)
    (udpLaws : UdpStorageLaws Udp)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpAddresses : UdpAddressesLawful udp)
    (cold : BuilderColdStart driver tcp udp address linkSources ports ipv4Ids dev dev' now
      id tcpCfg tcpArenas tcpKey cookieKey tcp₀ tcp₁ tcpEntries
      udpCfg udpHost udpArenas udpState udpEntries caps s ss)
    (first : iface.InterfaceOf.poll driver tcp udp s timestamp dev' ss = ok (answer, out.toTuple)) :
    AdmittedEmptyRoutesCapOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s
      (withTcpMtu ss s.cx.device_ip_mtu) out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicGrantPollStepObservation driver tcp udp ⟨s, dev', ss⟩ out timestamp answer ∧
        GrantPollStepTrace driver tcp udp ⟨s, dev', ss⟩ out timestamp) := by
  have ctor := initial_sockets_of_builder_cold tcpLaws.rows udpLaws.rows entries cold
  have marked := ctor.2.2.2.2.2.1
  have coldGen := ctor.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have adjusted := builder_cold_first_poll_reduces_to_device_mtu
    (by rw [coldGen]; decide) marked first
  have onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu =
      ok { tcp₁ with device_mtu := s.cx.device_ip_mtu } := rfl
  have socketSized := socketSet_new_with_tcp_mtu s.cx.device_ip_mtu cold.sockNew
  have outcome := public_full_range_empty_routes_cap_poll_first_native_tx tcpLaws udpLaws entries
    udpAddresses cold.ifaceNew cold.startTcp cold.installed onDevice cold.startUdp socketSized adjusted
  have observed := (public_grant_poll_step_observation_iff (start := ⟨s, dev', ss⟩) (out := out)).1 first
  exact outcome.mapObservation (fun _ => ⟨observed, observed.toGrantPollStepTrace⟩)

/-- After the genuine cold first poll, any original empty-route sequence
and a genuine closing poll use the same capacity-aware layer relation. -/
theorem public_full_range_empty_routes_cap_cold_then_poll
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks}
    {firstTime finalTime : time.Instant} {firstOut middle out : State}
    {firstAnswer finalAnswer : iface.PollResult}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp)
    (udpLaws : UdpStorageLaws Udp)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpAddresses : UdpAddressesLawful udp)
    (cold : BuilderColdStart driver tcp udp address linkSources ports ipv4Ids dev dev' now
      id tcpCfg tcpArenas tcpKey cookieKey tcp₀ tcp₁ tcpEntries
      udpCfg udpHost udpArenas udpState udpEntries caps s ss)
    (first : iface.InterfaceOf.poll driver tcp udp s firstTime dev' ss = ok (firstAnswer, firstOut.toTuple))
    (calls : EmptyRoutePublicSequence driver tcp udp firstOut middle)
    (finalPoll : iface.InterfaceOf.poll driver tcp udp middle.ifaceState finalTime middle.dev middle.sockets =
      ok (finalAnswer, out.toTuple)) :
    AdmittedEmptyRoutesCapOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s
      (withTcpMtu ss s.cx.device_ip_mtu) out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicGrantPollStepObservation driver tcp udp ⟨s, dev', ss⟩ firstOut firstTime firstAnswer ∧
        GrantPollStepTrace driver tcp udp ⟨s, dev', ss⟩ firstOut firstTime ∧
        PublicGrantPollStepObservation driver tcp udp middle out finalTime finalAnswer ∧
        GrantPollStepTrace driver tcp udp middle out finalTime) := by
  have ctor := initial_sockets_of_builder_cold tcpLaws.rows udpLaws.rows entries cold
  have marked := ctor.2.2.2.2.2.1
  have coldGen := ctor.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have adjusted := builder_cold_first_poll_reduces_to_device_mtu
    (by rw [coldGen]; decide) marked first
  have onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu =
      ok { tcp₁ with device_mtu := s.cx.device_ip_mtu } := rfl
  have socketSized := socketSet_new_with_tcp_mtu s.cx.device_ip_mtu cold.sockNew
  have warmCalls : EmptyRoutePublicSequence driver tcp udp ⟨s, dev', withTcpMtu ss s.cx.device_ip_mtu⟩ middle :=
    .cons (.poll firstTime firstAnswer adjusted) calls
  have outcome := public_full_range_empty_routes_cap_interleaved_then_poll_native_tx tcpLaws udpLaws entries
    udpAddresses cold.ifaceNew cold.startTcp cold.installed onDevice cold.startUdp socketSized warmCalls finalPoll
  have observed := (public_grant_poll_step_observation_iff (start := ⟨s, dev', ss⟩) (out := firstOut)).1 first
  exact outcome.mapObservation (fun last => ⟨observed, observed.toGrantPollStepTrace, last⟩)

#print axioms AdmittedEmptyRoutesCapOutcome.mapObservation
#print axioms public_full_range_empty_routes_cap_cold_first_poll
#print axioms public_full_range_empty_routes_cap_cold_then_poll

end StackGlue.Poll
