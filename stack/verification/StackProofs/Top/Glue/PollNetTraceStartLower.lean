import StackProofs.Top.Glue.PollNetTraceStart
import StackProofs.Top.Glue.PollNetTraceStartTcp
import StackProofs.Top.Glue.PollNetTraceStartReceivePolicy
import StackProofs.Top.Glue.PollPublicRouteLifecycleRoutes

/-! # The reached state a public trace starts from

A network as its constructors made it, with the receive limit it was given, is a reached
state. Link, IP, TCP and what crosses between the layers come from the constructor runs;
what UDP starts from is `PublicUdpStart`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls
open FictionetSpec.Ip.Host IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- What the fresh socket set gives UDP: an empty history, with nothing accepted, that
holds in every model with these UDP settings. -/
structure PublicUdpStart (p : PublicProfile) (sockets : p.Sockets) where
  udpCfg : UdpLayerSim.Cfg
  udpFacts : Udp.Host.Facts
  udpLayer : LayerFactsOf udpCfg udpFacts
  udpRows : Usize
  history : PublicSourceHistory
  rows : (udpRowsOf p.udp).count sockets.udp.udp.rows = ok udpRows
  log : history.log = []
  ordinary : history.ordinary = []
  reached : ∀ m : PublicModel p, m.base.udpCfg = udpCfg → m.base.udpFacts = udpFacts →
    m.base.udpRows = udpRows → m.udp = history → m.accepted = [] → m.ended = [] →
    PublicUdpReached p sockets m

/-- A host with an empty log owes nothing, so its book is the empty one. -/
theorem ipOwedBook_start {R MB : Usize} {c₀ c : fictionet_layer_ip.Config} {e4₀ e4 : List fictionet_layer_ip.Cidr4}
    {e6 : List fictionet_layer_ip.Cidr6} {r4 : List fictionet_layer_ip.routes.Route4}
    {r6 : List fictionet_layer_ip.routes.Route6} {g4 : List U32} {g6 : List U128} {six₀ : Whole.Six}
    {ctor : Whole.State → Prop} {s : StackDriven.IpState R MB} {h : List IpEv} {st : IpEvolvedState}
    (at_ : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s [] h st) : IpOwedBook.empty.At s.host := by
  have routed := at_.inv.shadowRouted
  have none_ : st.q.owed = [] := by
    have runs := at_.runs
    generalize empty : ([] : List IpNativeRoutedEv) = log at runs
    cases runs with
    | nil start => exact start.2.2.2.2.1.2.1
    | snoc _ _ => exact (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _) empty.symm).elim
  refine ⟨?_, ?_, routed.icmpCountHalf, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨list, read, inside, _⟩ := routed.addr4
    obtain rfl := Library.ok_inj read
    have four : s.host.v4.val.length = 4 := s.host.v4.property
    simpa [withShadowSix, Slice.length, four] using inside
  · obtain ⟨list, read, inside, _⟩ := routed.addr6
    obtain rfl := Library.ok_inj read
    have four : s.host.v6.val.length = 4 := s.host.v6.property
    simpa [withShadowSix, Slice.length, four] using inside
  · have owes : IpLayerQueue.Owes (StackEffect.Tx.ipMem R MB) s.host.icmp st.q.owed := routed.owed
    rw [none_] at owes
    exact owes
  · exact .nil
  · exact .nil
  all_goals intro _ here; cases here

/-- Every successful construction is a reached state, given UDP's part. -/
theorem public_net_start_reached_of_udp {state : p.State} (start : PublicNetStart p state)
    (udp : PublicUdpStart p state.sockets) :
    ∃ m, p.InitialModel start m ∧ PublicReached p state m := by
  obtain ⟨_, unlimited, ready, facts⟩ := new_iface_with_receive_policy start.ifaceNew start.limited
  have whole : state.ifaceState = { start.fresh with stack := state.ifaceState.stack } := start.iface
  have fresh : unlimitedStack state.ifaceState.stack = start.fresh.stack :=
    congrArg iface.InterfaceOf.stack unlimited
  obtain ⟨linkCfg, link, pack, linkMtu, linkEq, _, form, related, events, silent⟩ :=
    configuredLinkBundlePack_of_iface_new start.ifaceNew
  obtain ⟨mtu, loopback, ipStart, mtuEq, ipLive⟩ : ∃ (mtu : Usize) (loopback : Bool) (ipStart : Whole.State → Prop),
      start.fresh.cx.device_ip_mtu.val = mtu.val ∧ IpNativeUnifiedRel (initStackIpConfig mtu loopback) [] [] []
        publicInitialSix ipStart start.fresh.stack.ip [] [] := by
    obtain ⟨mtu, loopback, mtuEq, _, _, _, _, _, live⟩ :=
      ipNativeUnifiedRel_start_of_iface_new p.driver start.address start.linkSources start.ports start.device
        state.dev start.now start.fresh start.ifaceNew
    exact ⟨mtu, loopback, _, mtuEq, live⟩
  have linkLive : pack.Rel₁ start.fresh.stack.link events [] := by rw [linkEq]; exact silent.rel
  have linkKept := pack.m₁.kept linkLive
  obtain ⟨_, _, _, _, _, _, ipAt⟩ := ipLive
  have ipKept := ipAt.kept
  obtain ⟨tcpZero, tcpLive⟩ := initial_socket_set_tcp_at_mtu p.storage.tcpLayer start.tcpNew start.installed
    start.socketsNew (initial_iface_device_mtu_range facts)
  have tcpKept := tcpLive.1
  let base : PublicBase p :=
    { mtu := start.fresh.cx.device_ip_mtu, medium := start.fresh.stack.link.medium, freshLink := link
      linkCfg, linkMtu, link := pack, linkRfc := form, linkRel := related
      ipCfg := initStackIpConfig mtu loopback, ipMtu := mtuEq.symm, ipStart
      tcpCfg := start.tcpCfg, tcpKey := start.tcpKey, cookieKey := start.cookieKey
      udpCfg := udp.udpCfg, udpFacts := udp.udpFacts, udpLayer := udp.udpLayer, udpRows := udp.udpRows }
  let m : PublicModel p :=
    { base, applied := start.fresh.cx.addressing, linkTarget := 0#u64, linkLog := events, linkEvents := []
      ipLog := [], ipEvents := [], tcpLog := [], tcpEvents := [], udp := udp.history, accepted := [], ended := []
      owed := .start start.fresh.stack.ip }
  have udpReached := udp.reached m rfl rfl rfl rfl rfl rfl
  have udpKept := udpReached.aligned.choose_spec.choose_spec.1.kept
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
    have read := congrArg (fun s : Stack p.R p.MB => s.link.medium) fresh
    exact read
  have valid := iface_new_udpSourcesValid start.ifaceNew
  refine ⟨m, ?_, ?_⟩
  · exact
      { mtu := by rw [cxEq], medium := mediumEq.symm, tcpCfg := rfl, tcpKey := rfl, cookieKey := rfl
        udpRows := udp.rows, link := rfl, ipLog := rfl, ip := rfl, tcp := rfl, udp := udp.log
        accepted := rfl, ended := rfl, owed := by rw [ipEq] }
  · refine ⟨?_, tcpLive, udpReached, ?_, ?_⟩
    · exact
        { lower := by
            rw [fresh]
            exact .inr ⟨linkLive, ⟨_, _, _, _, _, _, ipAt⟩, by
              obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ipNow⟩ := facts.readback
              rw [ipNow]; exact Nat.zero_le _⟩
          ready := ready
          sources := by rw [← fresh] at valid; exact ⟨valid.1, valid.2, valid.3, valid.4⟩
          anyIpCopied := by
            have copied : (addressListsOf start.fresh.stack.addresses).any_ip = false := valid.5
            have read := congrArg Stack.addresses fresh
            rw [← read] at copied
            have config := ipAt.inv.shadowRouted.cfgEq
            have off := ipAt.inv.shadowRouted.cfgOk.any_ip_off
            rw [← config] at off
            rw [ipEq]
            exact copied.trans off.symm
          medium := mediumEq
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
            unfold InstalledRoutesFrom InstalledContextRoutes
            simp only [ipEq]
            exact routes
          owed := by
            refine ⟨ipEq.symm, ?_, rfl⟩
            rw [ipEq]
            exact ipOwedBook_start ipAt }
    · refine ⟨⟨?_, ipKept, ⟨rfl, rfl⟩⟩, ipKept, tcpKept, ?_, [], [], ?_, List.Forall₂.nil, ⟨rfl, rfl⟩, .nil⟩
      · change Kept pack.r₁ _ events []
        exact linkKept
      · change Kept (retainedUdpForm udp.udpFacts udp.udpCfg) publicUdpReading udp.history.ordinary
          udp.history.log.model at udpKept ⊢
        exact udpKept
      · change PublicUdpCrossing udp.history.log []
        rw [udp.log]
        exact .nil
    · exact .inr (by rw [(socket_set_new_fields start.socketsNew).configGen]; decide)

#print axioms public_net_start_reached_of_udp

end StackGlue.Poll
