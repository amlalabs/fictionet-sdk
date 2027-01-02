import StackProofs.Effect.Stack.ConfigureLookups
import StackProofs.Top.Glue.PollNetStartInterface
import LinkLayer.Top.Constants
import StackProofs.Top.Glue.PollNetTraceLinkHeld
import StackProofs.Top.Glue.PollAppliedHeldStart
import StackProofs.Top.Glue.PollIpIdle
import StackProofs.Top.Glue.PollNetTraceStart
import StackProofs.Top.Glue.PollNetTraceStartTcp
import StackProofs.Top.Glue.PollNetTraceStartReceivePolicy
import StackProofs.Top.Glue.PollPublicRouteLifecycleRoutes
import StackProofs.Top.Glue.PollUdpAnyIpCopied

/-! # The reached state a public trace starts from

A network as its constructors made it, with the receive limit it was given, is a reached
state. Link, IP, TCP and what crosses between the layers come from the constructor runs;
what UDP starts from is `PublicUdpStart`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls
open FictionetSpec.Ip.Host IpLayerTop

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory} {arenas : lm.Arenas}

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- What the fresh socket set gives UDP: an empty history, with nothing accepted, that
holds in every model with these UDP settings. -/
structure PublicUdpStart {state : p.State} (start : PublicNetStart p state) where
  udpCfg : UdpLayerSim.Cfg
  udpFacts : Udp.Host.Facts
  udpLayer : LayerFactsOf udpCfg udpFacts
  made : UdpNewMade p.udp.fictionet_layer_udpmemoryMemoryInst start.udpCfg start.udpHost start.udpArenas
    state.sockets.udp.udp udpCfg udpFacts
  udpRows : Usize
  history : PublicSourceHistory
  rows : (udpRowsOf p.udp).count state.sockets.udp.udp.rows = ok udpRows
  log : history.log = []
  ordinary : history.ordinary = []
  reached : ∀ m : PublicModel p, m.base.udpCfg = udpCfg → m.base.udpFacts = udpFacts →
    m.udpRows = udpRows → m.udp = history → m.accepted = [] → m.ended = [] →
    PublicUdpReached p state.sockets m

/-- IP at its start, on the MTU the interface has and the device's own answer to whether it is a loopback. -/
theorem made_ip_of_iface_new {im : IpMemory} {ipArenas : im.Arenas} {packetBytes : Usize} {D : Type} {driver : device.Device D}
    {address : Option (Std.Array U8 6#usize)} {sources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : fictionet_core.Time} {s : ifaceOn! lm im}
    (made : iface.InterfaceOf.new lm.mem im.mem driver arenas ipArenas address sources ports ipv4Ids packetBytes dev now = ok (some s, dev')) :
    ∃ caps mtu ipStart, driver.capabilities dev = ok caps ∧ s.cx.device_ip_mtu.val = mtu.val ∧
      IpNativeUnifiedRel (initStackIpConfig mtu caps.loopback ipv4Ids.seed) [] [] [] publicInitialSix ipStart s.stack.ip [] [] ∧
      ∃ refused, ∀ q, ipStart q → q.refused = refused ∧ q.ring = s.stack.ip.host.icmp.most.val ∧
        (_root_.Link.Calls.placesOf im.messagesRef ipArenas.messages).length = q.ring + 4 := by
  obtain ⟨mtu, loopback, mtuEq, _, _, _, _, _, live⟩ :=
    ipNativeUnifiedRel_start_of_iface_new driver address sources ports ipv4Ids dev dev' now s made
  have facts := iface_new_initial_facts driver address sources ports ipv4Ids dev dev' now s made
  obtain ⟨caps, _, _, _, _, _, _, _, capable, _, _, _, _, _, _, _, _, _, _, _, given, _⟩ :=
    facts.readback
  obtain rfl : loopback = caps.loopback := by
    obtain ⟨c, _, _, _, _, st, atStart⟩ := live
    have read : c.loopback = loopback := by
      rw [atStart.cfgBase]
      rfl
    rw [← read, ← atStart.inv.cfgEq]
    exact congrArg fictionet_layer_ip.Config.loopback given
  exact ⟨caps, mtu, _, capable, mtuEq, live, _, fun q is => by rw [is]; exact ⟨rfl, rfl, facts.ip_ring⟩⟩

/-- Every successful construction is a reached state, given UDP's part. -/
theorem public_net_start_reached_of_udp {state : p.State} (start : PublicNetStart p state)
    (udp : PublicUdpStart start) :
    ∃ m, p.InitialModel start m ∧ PublicReached p state m := by
  obtain ⟨limit, unlimited, ready, facts⟩ := new_iface_with_receive_policy start.ifaceNew start.stackLimited
  have whole : state.ifaceState = { start.fresh with stack := state.ifaceState.stack } := by rw [start.iface]
  have fresh : unlimitedStack state.ifaceState.stack = start.fresh.stack :=
    congrArg iface.InterfaceOf.stack unlimited
  obtain ⟨linkCfg, link, pack, linkMade, linkMtu, linkEq, _, form, related, events, silent, ticks⟩ :=
    made_link_log_pack_of_iface_new_ticks start.ifaceNew True
  obtain ⟨caps, mtu, ipStart, capable, mtuEq, ipLive, _, starts⟩ := made_ip_of_iface_new start.ifaceNew
  have linkLive : pack.Rel₁ start.fresh.stack.link events [] := by rw [linkEq]; exact silent.rel
  have linkKept := pack.m₁.kept linkLive
  obtain ⟨_, _, _, _, _, _, ipAt⟩ := ipLive
  have ipKept := ipAt.kept
  obtain ⟨tcpZero, tcpLive, tcpDials⟩ := initial_socket_set_tcp_at_mtu p.storage.tcpLayer start.tcpNew start.installed
    start.socketsNew (initial_iface_device_mtu_range facts)
  have tcpKept := tcpLive.1
  let base : PublicBase p :=
    { mtu := start.fresh.cx.device_ip_mtu, medium := start.fresh.stack.link.medium, freshLink := link
      linkCfg, linkMtu, linkHold := by
        obtain ⟨_, _, _, -, -, made⟩ := id linkMade
        rw [made]
        simp [_root_.Link.Calls.linkLayerConfig, LinkConstants.default_unreachable]
      link := pack, linkRfc := form, linkRel := related
      ipCfg := initStackIpConfig mtu caps.loopback start.ipv4Ids.seed, ipMtu := mtuEq.symm, ipStart
      ring := _, ipRing := fun q start => (starts q start).2.1
      refused := _, ipRefused := fun q start => (starts q start).1
      tcpCfg := TcpProtoSpec.HostCalls.tcpHostConfig p.tcp.fictionet_layer_tcpmemoryMemoryInst start.tcpCfg start.tcpArenas.rows
      tcpKey := start.tcpKey, cookieKey := start.cookieKey
      udpCfg := udp.udpCfg, udpFacts := udp.udpFacts, udpLayer := udp.udpLayer }
  let m : PublicModel p :=
    { base, applied := start.fresh.cx.asked, linkTarget := 0#u64, linkLog := events, linkEvents := []
      ipLog := [], ipEvents := [], tcpLog := [], tcpEvents := [], udpRows := udp.udpRows, udp := udp.history, accepted := [],
        ended := []
      owed := .start start.fresh.stack.ip }
  have udpReached := udp.reached m rfl rfl rfl rfl rfl rfl
  have udpKept := udpReached.aligned.choose_spec.choose_spec.1.kept.toKept
  have cxEq : state.ifaceState.cx = start.fresh.cx := by
    have read := congrArg iface.InterfaceOf.cx whole
    exact read
  have nowEq : state.ifaceState.now = start.fresh.now := by
    have read := congrArg iface.InterfaceOf.now whole
    exact read
  have clockEq : state.ifaceState.stack.last_now = start.fresh.stack.last_now := by
    have read := congrArg Stack.last_now fresh
    exact read
  have ipEq : state.ifaceState.stack.ip = start.fresh.stack.ip := by
    have read := congrArg Stack.ip fresh
    exact read
  have mediumEq : state.ifaceState.stack.link.medium = start.fresh.stack.link.medium := by
    have read := congrArg (fun s : stackOn! p.link p.ip => s.link.medium) fresh
    exact (LinkLayerTop.limited_medium ..).symm.trans read
  have valid := iface_new_udpSourcesValid start.ifaceNew
  obtain ⟨_, _, caps', capable', _, _, _, used⟩ := interface_new_some start.ifaceNew
  refine ⟨m, ?_, ?_⟩
  · exact
      { mtu := by rw [cxEq], usedMtu := ⟨caps', capable', used⟩
        now := nowEq.trans facts.nowEq, receiveLimit := limit, medium := mediumEq.symm, tcpCfg := rfl, tcpKey := rfl,
          cookieKey := rfl
        udpRows := udp.rows
        linkCfg := linkMade, ipCfg := ⟨caps, mtu, capable, mtuEq.symm, rfl⟩, udpMade := udp.made
        linkStart :=
          { below := silent.below, above := silent.above, up := silent.up, down := silent.down, ticks
            latest := by
              rw [clockEq]
              exact silent.latest.trans (by rw [← linkEq]; exact link_now_of_made facts) }
        link := rfl, ring := fun q start => (starts q start).2.2, ipLog := rfl, ip := rfl, tcpLog := rfl, tcp := rfl, udp := udp.log,
          udpOrdinary := udp.ordinary
        accepted := rfl, ended := rfl, owed := by rw [ipEq] }
  · refine ⟨?_, ⟨tcpLive, StackAccept.LeftOnly.nil _, rfl, tcpDials⟩, udpReached, ?_, ?_, StackAccept.LeftOnly.nil _⟩
    · exact
        { lower := by
            rw [fresh]
            exact .inr ⟨linkLive, ⟨_, _, _, _, _, _, ipAt⟩, by
              obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ipNow⟩ := facts.readback
              rw [ipNow]; exact Nat.zero_le _⟩
          ready := ready
          sources := by rw [← fresh] at valid; exact ⟨valid.1, valid.2, valid.3, valid.4⟩
          anyIpCopied := by
            have copied := iface_new_any_ip start.ifaceNew
            have read := congrArg Stack.addresses fresh
            rw [← read] at copied
            rw [ipEq]
            exact copied
          sizesCopied := by
            have copied := iface_new_sizes start.ifaceNew
              ((congrArg UScalar.val (IpNativeUnifiedRel.egressMtu ⟨_, _, _, _, _, _, ipAt⟩).device).trans base.ipMtu)
              (base.link_mtu linkLive)
            rw [← congrArg Stack.sizes fresh] at copied
            exact copied
          medium := mediumEq
          bare := fun _ => by
            rw [congrArg Stack.lookups fresh]; exact (StackEffect.iface_new_turns start.ifaceNew).1
          marked := by
            have read := congrArg Stack.config_gen fresh
            have marked := iface_new_config_gen_marked start.ifaceNew
            rw [← read] at marked
            exact marked
          deviceMtu := by rw [cxEq]
          maxTime := by rw [clockEq]; exact facts.ifaceInvariants.lastNowLeMax
          timeRead := by rw [clockEq, nowEq]; exact facts.ifaceInvariants.clockMicros
          installed := by
            have routes := installedContextRoutes_of_iface_new start.ifaceNew
            unfold InstalledRoutesFrom
            simp only [ipEq]
            exact routes
          owed := ⟨ipEq.symm⟩
          arp := by
            intro _ clock _
            have allowed := pack.m₁.kept linkLive |>.allowed
            rw [form] at allowed
            obtain ⟨cs, ran⟩ := allowed
            refine ⟨LinkLayerForm.LinkArpTableHeld.of_only_ticks ticks ran, cs, ran, ?_⟩
            intro row member at_ asked
            change row ∈ (unlimitedStack state.ifaceState.stack).link.neighbours.val at member
            rw [fresh] at member
            have empty := initial_iface_no_arp_request facts row member
            change row.asked = .At at_ at asked
            rw [empty] at asked
            cases asked
          called := start.linkCalled
          held := by
            have made := AppliedHeld.start start.ifaceNew
            rw [← facts.addressingNone, ← unlimited] at made
            rw [whole]
            exact AppliedHeld.any_limit.mp made }
    · refine ⟨⟨?_, ipKept, ⟨rfl, rfl⟩⟩, ipKept, tcpKept, ?_, ?_, [], [], ?_, List.Forall₂.nil, ⟨rfl, rfl⟩, .nil,
        trivial, trivial, trivial, .nil⟩
      · change Kept pack.r₁ _ events []
        exact linkKept
      · change Kept (retainedUdpForm udp.udpFacts udp.udpCfg) publicUdpReading udp.history.ordinary
          udp.history.log.model at udpKept ⊢
        exact udpKept
      · rintro pre e post st whole -
        cases pre <;> cases whole
      · change PublicUdpCrossing [] udp.history.log []
        rw [udp.log]
        exact .nil
    · exact .inr (by rw [(socket_set_new_fields start.socketsNew).configGen]; decide)

#print axioms public_net_start_reached_of_udp

end StackGlue.Poll
