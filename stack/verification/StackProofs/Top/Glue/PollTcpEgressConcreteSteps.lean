import StackProofs.Top.Glue.PollTcpEgressConcreteAux

/-! Concrete active-TCP step dispatcher over native `InterfaceOf.tcp_step` for
both bare IP and Ethernet media, unifying `stepTcpExact`, `stepTcpFirstAfterIdle`,
and `stepTcpFallback` of `TcpEgressTurnSpec` without assuming `ChainInv`,
row-table extensionality, or any unchosen-UDP precondition. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_link
open fictionet_interface_datagrams (IpSend SendRefusal)
open fictionet_interface_packets (Frame)
open StackDriven.Prepare (chainPrepare ipLayer ipTakes linkTakes networkTakes)
open StackEffect.Tx (ipMem linkMem)
open StackGlue (tcpLayer udpLayer)
open Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "rowOps" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

private def concreteExactPoint (point : Point) : Point :=
  { point with joined := joinedView point.concrete.ifaceState point.concrete.sockets point.control }

/-! ## Section 1: Bundled static layer specs and per-state live inputs -/

/-- Static RFC specs, row law, join retry calls, and frame-size bounds shared
across all concrete active TCP step dispatches. -/
structure TcpStepSpecs
    (tcp : sockets.TcpMemory TM TE B G C O) (isIp : Bool)
    {TEv TF TU TW TN TQ TA : Type} (tcpApi : Api (fictionet_layer_tcp.Tcp TM B G C O) TQ TA)
    (tcpRfc : Machines.Rfc TEv TF TU TW TN)
    {tcpReading tcpBound tcpBack tcpBackUp tcpRel tcpSized tcpSizedDown tcpWait tcpArrival}
    {IE IF IU IW IN IQ IA : Type} (ipApi : Api (StackDriven.IpState R MB) IQ IA)
    (ipRfc : Machines.Rfc IE IF IU IW IN)
    {ipReading ipBound ipBack ipBackUp ipRel ipSizedDown ipWait ipArrival}
    {LE LF LU LW LN LQ LA : Type} (linkApi : Api StackDriven.LinkState LQ LA)
    (linkRfc : Machines.Rfc LE LF LU LW LN)
    {linkReading linkBound linkBack linkBackUp linkRel linkSized linkSizedDown} : Prop where
  rowsLaw :
    RowsLawful tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
  tcpSpec : MeetsRfc
    (fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple
      tcp.fictionet_layer_tcpmemoryMemoryInst)
    tcpApi tcpRfc tcpReading tcpBound tcpBack tcpBackUp tcpRel tcpSized tcpSizedDown tcpWait tcpArrival
  ipSpec : MeetsRfc (ipTakes R MB) ipApi ipRfc
    ipReading ipBound ipBack ipBackUp ipRel (fun request n => n = request.payload.val) ipSizedDown
    ipWait ipArrival
  linkSpec : MeetsRfc linkTakes linkApi linkRfc
    linkReading linkBound linkBack linkBackUp linkRel linkSized linkSizedDown
  retryCalls : JoinCalls linkTakes.LayerInst (ipLayer R MB)
    (fun state history => ∃ log, ipRel state log history)
  bound :
    if isIp then ipBound + tcpBound ≤ Usize.max ∧ HEADER.val + ipBound ≤ Usize.max
    else HEADER.val + ipBound + tcpBound ≤ Usize.max
  maxPayload : tcpBound ≤ 65535
  sizeBound : ipBound ≤ U32.max

/-- Per-state live layer facts needed to dispatch an active native `tcp_step`
from `state` (cleanly supplied by Lane 3's reach-to-layer extraction). -/
structure TcpStepLiveAt
    (driver : device.Device D) (now : time.Instant) (isIp : Bool)
    {tcpLogsTy tcpHistTy ipLogsTy ipHistTy linkLogsTy linkHistTy : Type}
    (tcpRel : fictionet_layer_tcp.Tcp TM B G C O → tcpLogsTy → tcpHistTy → Prop)
    (ipRel : StackDriven.IpState R MB → ipLogsTy → ipHistTy → Prop)
    (linkRel : StackDriven.LinkState → linkLogsTy → linkHistTy → Prop)
    (state : State) : Prop where
  medium : state.ifaceState.stack.link.medium = if isIp then .Ip else .Ethernet
  tcpLive : ∃ logs history, tcpRel state.sockets.tcp.host logs history
  ipLive : ∃ logs history, ipRel state.ifaceState.stack.ip logs history
  linkLive : ∃ logs history, linkRel state.ifaceState.stack.link logs history
  bareLive : isIp = true →
    StackDriven.Own (⟨state.ifaceState.stack,
      ⟨state.sockets.tcp.host, state.sockets.udp.udp⟩⟩ :
        StackDriven.State R MB TM B G C O UM U P Rows Addr) ∧
    ∃ ipCfg e4 e6 g4 g6 q,
      IpLayerSend.IpInv (ipMem R MB) ipCfg e4 e6 g4 g6 state.ifaceState.stack.ip q
  ethLive : isIp = false → LinkLayerArp.LinkCoherent state.ifaceState.stack.link
  deviceSize : ∀ {len : Usize} {buf : Slice U8} {back},
    driver.transmit state.dev now len = ok (some buf, back) → len ≤ buf.len → buf.len = len

/-- `TcpStepLiveAt` depends only on `ifaceState`, `dev`, and `sockets.tcp`
(never on `sockets.udp`), so fallback steps transfer directly from `readyPt`
even after an idle UDP writeback. -/
theorem TcpStepLiveAt.ofSameStackTcpDev
    {isIp : Bool}
    {tcpLogsTy tcpHistTy ipLogsTy ipHistTy linkLogsTy linkHistTy : Type}
    {tcpRel : fictionet_layer_tcp.Tcp TM B G C O → tcpLogsTy → tcpHistTy → Prop}
    {ipRel : StackDriven.IpState R MB → ipLogsTy → ipHistTy → Prop}
    {linkRel : StackDriven.LinkState → linkLogsTy → linkHistTy → Prop}
    {s1 s2 : State}
    (hIface : s1.ifaceState = s2.ifaceState)
    (hDev : s1.dev = s2.dev)
    (hTcp : s1.sockets.tcp = s2.sockets.tcp)
    (hLive : TcpStepLiveAt driver now isIp tcpRel ipRel linkRel s1) :
    TcpStepLiveAt driver now isIp tcpRel ipRel linkRel s2 where
  medium := hIface ▸ hLive.medium
  tcpLive := by
    have hHost : s1.sockets.tcp.host = s2.sockets.tcp.host := congrArg (·.host) hTcp
    exact hHost ▸ hLive.tcpLive
  ipLive := hIface ▸ hLive.ipLive
  linkLive := hIface ▸ hLive.linkLive
  bareLive := fun hIp => by
    obtain ⟨hOwn, hIpInv⟩ := hLive.bareLive hIp
    have hSt : s1.ifaceState.stack = s2.ifaceState.stack := congrArg (·.stack) hIface
    exact ⟨⟨hSt ▸ hOwn.link_due, hSt ▸ hOwn.link_clock, hSt ▸ hOwn.ip_fits_link, hSt ▸ hOwn.ip_clock⟩,
      hIface ▸ hIpInv⟩
  ethLive := fun hEth => hIface ▸ hLive.ethLive hEth
  deviceSize := hDev ▸ hLive.deviceSize

/-! ## Section 2: Master active-TCP dispatch and `TcpEgressTurnSpec` step builders -/

/-- Master active-TCP dispatch over an observed native `InterfaceOf.tcp_step`
returning `went ≠ .Nothing`. Covers both bare IP (`isIp = true`) and Ethernet
(`isIp = false`), all seven active outcomes (`Sent`/`Full` emit and all five
internal `Retry` causes), and replays onto `before.joined` via
`replay_turn_step_from_exact`. -/
theorem tcp_active_step_by_rows
    {isIp : Bool} {before : Point} {nativeStart out : State} {went : iface.Went}
    {networkPending : layer.Pending (Frame U32)}
    {idleUdp : fictionet_layer_udp.Udp UM U P Rows Addr}
    {TEv TF TU TW TN TQ TA : Type} {tcpApi : Api (fictionet_layer_tcp.Tcp TM B G C O) TQ TA}
    {tcpRfc : Machines.Rfc TEv TF TU TW TN}
    {tcpReading tcpBound tcpBack tcpBackUp tcpRel tcpSized tcpSizedDown tcpWait tcpArrival}
    {IE IF IU IW IN IQ IA : Type} {ipApi : Api (StackDriven.IpState R MB) IQ IA}
    {ipRfc : Machines.Rfc IE IF IU IW IN}
    {ipReading ipBound ipBack ipBackUp ipRel ipSizedDown ipWait ipArrival}
    {LE LF LU LW LN LQ LA : Type} {linkApi : Api StackDriven.LinkState LQ LA}
    {linkRfc : Machines.Rfc LE LF LU LW LN}
    {linkReading linkBound linkBack linkBackUp linkRel linkSized linkSizedDown}
    (specs : TcpStepSpecs (R := R) (MB := MB) tcp isIp tcpApi tcpRfc
      (tcpReading := tcpReading) (tcpBound := tcpBound) (tcpBack := tcpBack)
      (tcpBackUp := tcpBackUp) (tcpRel := tcpRel) (tcpSized := tcpSized)
      (tcpSizedDown := tcpSizedDown) (tcpWait := tcpWait) (tcpArrival := tcpArrival)
      ipApi ipRfc (ipReading := ipReading) (ipBound := ipBound) (ipBack := ipBack)
      (ipBackUp := ipBackUp) (ipRel := ipRel) (ipSizedDown := ipSizedDown)
      (ipWait := ipWait) (ipArrival := ipArrival)
      linkApi linkRfc (linkReading := linkReading) (linkBound := linkBound)
      (linkBack := linkBack) (linkBackUp := linkBackUp) (linkRel := linkRel)
      (linkSized := linkSized) (linkSizedDown := linkSizedDown))
    (live : TcpStepLiveAt driver now isIp tcpRel ipRel linkRel nativeStart)
    (beforeRelated : RelatedByRows rowOps before.concrete.ifaceState before.concrete.sockets
      before.control before.joined)
    (turnEq : nativeStart.ifaceState.stack.turn = before.concrete.ifaceState.stack.turn)
    (clockEq : nativeStart.ifaceState.stack.last_now = before.concrete.ifaceState.stack.last_now)
    (deviceEq : nativeStart.dev = before.concrete.dev)
    (facadeEq : nativeStart.ifaceState =
      { before.concrete.ifaceState with stack := nativeStart.ifaceState.stack })
    (tcpSame : nativeStart.sockets.tcp.host = before.concrete.sockets.tcp.host)
    (udpIdle : nativeStart.ifaceState.stack.turn = .Second →
      (udpLayer Udp).prepare before.concrete.sockets.udp.udp
        nativeStart.ifaceState.stack.last_now = ok (none, idleUdp))
    (udpWrite : nativeStart.sockets.udp.udp =
      udp_after_preference nativeStart.ifaceState.stack.turn before.concrete.sockets.udp.udp idleUdp)
    (quiet : (networkTakes R MB).LayerInst.prepare
      (joinedView before.concrete.ifaceState before.concrete.sockets before.control).lower
      nativeStart.ifaceState.stack.last_now =
      ok (none, ⟨nativeStart.ifaceState.stack.link, nativeStart.ifaceState.stack.ip,
        networkPending⟩))
    (active : went ≠ .Nothing)
    (returned : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp nativeStart.ifaceState now
      nativeStart.dev nativeStart.sockets = ok (went, out.toTuple)) :
    ∃ control joined ops,
      TurnStepJoinedByRows driver tcp udp now before.concrete.ifaceState before.concrete.dev
        before.concrete.sockets before.control before.joined went ops
        out.ifaceState out.dev out.sockets control joined := by
  obtain ⟨tcpLogs, tcpHist, tcpLive⟩ := live.tcpLive
  obtain ⟨ipLogs, ipHist, ipLive⟩ := live.ipLive
  obtain ⟨linkLogs, linkHist, linkLive⟩ := live.linkLive
  have hNetBound : HEADER.val + ipBound ≤ Usize.max := by
    cases isIp with
    | true => exact specs.bound.2
    | false =>
      have hB := specs.bound
      simp only [Bool.false_eq_true, ↓reduceIte] at hB
      omega
  have hDevSize : ∀ {len : Usize} {buf : Slice U8} {back},
      driver.transmit before.concrete.dev now len = ok (some buf, back) →
      len ≤ buf.len → buf.len = len := by
    rw [← deviceEq]; exact live.deviceSize
  have hRun := returned
  unfold iface.egress.InterfaceOf.tcp_step at hRun
  have hDispatch : ∀ {offer : layer.Header (IpSend U32 Unit)}
      {offered : fictionet_layer_tcp.Tcp TM B G C O}
      {carried : Bool} {ipAns : layer.Sending (Frame U32) SendRefusal},
      (tcpLayer Tcp).prepare nativeStart.sockets.tcp.host
        nativeStart.ifaceState.stack.last_now = ok (some offer, offered) →
      Link.supports_family linkMem nativeStart.ifaceState.stack.link
        offer.requested.destination = ok carried →
      (ipLayer R MB).header nativeStart.ifaceState.stack.ip offer.requested =
        ok (ipAns, nativeStart.ifaceState.stack.ip) →
      (isIp = false → carried = true → ∀ header, ipAns = .Now header →
        ∃ lh l, Link.prepare_header linkMem nativeStart.ifaceState.stack.link header.requested =
          ok (lh, l)) →
      ∃ control joined ops,
        TurnStepJoinedByRows driver tcp udp now before.concrete.ifaceState before.concrete.dev
          before.concrete.sockets before.control before.joined went ops
          out.ifaceState out.dev out.sockets control joined := by
    intro offer offered carried ipAns hTcpReady hCarried hIpAns hEthLink
    cases ipAns with
    | Never why =>
      obtain ⟨lowerOffer, finalNetwork, hLower⟩ := network_prepare_ok_of_live
        specs.linkSpec specs.ipSpec specs.retryCalls hNetBound linkLive ipLive
        networkPending nativeStart.ifaceState.stack.last_now
      obtain ⟨control, joined, ops, step⟩ := tcp_ip_refused_live (start := concreteExactPoint before)
        isIp (idleUdp := idleUdp) specs.tcpSpec tcpLive rfl turnEq clockEq deviceEq
        udpIdle udpWrite tcpSame quiet hTcpReady hIpAns hLower returned
      obtain ⟨joined', replayed⟩ := replay_turn_step_from_exact specs.rowsLaw beforeRelated step
      exact ⟨control, joined', ops, replayed⟩
    | Later =>
      obtain ⟨waitingIp, _, hWant, waitingIpLive, _⟩ := specs.ipSpec.want
        nativeStart.ifaceState.stack.last_now offer.requested ipLive
      have hNoRes := ip_want_keeps_resolving_v6_none (link := nativeStart.ifaceState.stack.link)
        (pending := networkPending) hIpAns hWant
      obtain ⟨lowerOffer, finalNetwork, hLower⟩ := network_prepare_ok_of_live
        specs.linkSpec specs.ipSpec specs.retryCalls hNetBound linkLive waitingIpLive
        networkPending nativeStart.ifaceState.stack.last_now
      obtain ⟨control, joined, ops, step⟩ := tcp_ip_wait_live (start := concreteExactPoint before)
        isIp (idleUdp := idleUdp) specs.ipSpec ipLive specs.tcpSpec tcpLive rfl turnEq clockEq
        deviceEq udpIdle udpWrite tcpSame quiet hTcpReady hIpAns hWant hNoRes hLower returned
      obtain ⟨joined', replayed⟩ := replay_turn_step_from_exact specs.rowsLaw beforeRelated step
      exact ⟨control, joined', ops, replayed⟩
    | Now header =>
      cases carried with
      | false =>
        obtain ⟨hDestDis, hHopDis⟩ := ip_ready_v6_next_hop_disabled hCarried hIpAns
        obtain ⟨ans', _, hIpSpecHdr, _, _, hIpOffers, _⟩ := specs.ipSpec.header offer.requested ipLive
        obtain ⟨rfl, _⟩ := Prod.mk.inj (Library.ok_inj (hIpSpecHdr.symm.trans hIpAns))
        have hHdrBound : header.len.val ≤ U32.max := (hIpOffers header rfl).1.trans specs.sizeBound
        obtain ⟨lowerOffer, finalNetwork, hLower⟩ := network_prepare_ok_of_live
          specs.linkSpec specs.ipSpec specs.retryCalls hNetBound linkLive ipLive
          networkPending nativeStart.ifaceState.stack.last_now
        obtain ⟨control, joined, ops, step⟩ := tcp_link_disabled_live
          (start := concreteExactPoint before) isIp (idleUdp := idleUdp) specs.tcpSpec tcpLive
          rfl turnEq clockEq deviceEq udpIdle udpWrite tcpSame quiet hTcpReady hIpAns
          hDestDis hHopDis hHdrBound hLower returned
        obtain ⟨joined', replayed⟩ := replay_turn_step_from_exact specs.rowsLaw beforeRelated step
        exact ⟨control, joined', ops, replayed⟩
      | true =>
        cases isIp with
        | true =>
          obtain ⟨hOwn, ipCfg, e4, e6, g4, g6, q, hIpInv⟩ := live.bareLive rfl
          have hMed : nativeStart.ifaceState.stack.link.medium = .Ip := live.medium
          obtain ⟨control, joined, ops, step⟩ := tcp_bare_ready_live
            (start := concreteExactPoint before) (idleUdp := idleUdp)
            specs.tcpSpec specs.ipSpec tcpLive ipLive rfl turnEq clockEq deviceEq facadeEq
            udpIdle udpWrite tcpSame hMed quiet hTcpReady hCarried hIpAns hOwn hIpInv
            specs.bound.1 specs.maxPayload hDevSize returned
          obtain ⟨joined', replayed⟩ := replay_turn_step_from_exact specs.rowsLaw beforeRelated step
          exact ⟨control, joined', ops, replayed⟩
        | false =>
          have hMed : nativeStart.ifaceState.stack.link.medium = .Ethernet := live.medium
          obtain ⟨lh, l, hLinkPrepHdr⟩ := hEthLink rfl rfl header rfl
          cases lh with
          | Now linkHdr =>
            have hHdrEq := link_prepare_header_ethernet_now hMed hLinkPrepHdr
            rw [hHdrEq] at hLinkPrepHdr
            have hCoh := live.ethLive rfl
            obtain ⟨control, joined, ops, step⟩ := tcp_ethernet_ready_live
              (start := concreteExactPoint before) (idleUdp := idleUdp)
              specs.tcpSpec specs.ipSpec tcpLive ipLive hCoh rfl turnEq clockEq deviceEq facadeEq
              udpIdle udpWrite tcpSame hMed quiet hTcpReady hCarried hIpAns hLinkPrepHdr
              specs.bound specs.maxPayload hDevSize returned
            obtain ⟨joined', replayed⟩ := replay_turn_step_from_exact specs.rowsLaw beforeRelated step
            exact ⟨control, joined', ops, replayed⟩
          | Never why =>
            have hSameLink := link_prepare_header_never_eq hLinkPrepHdr
            obtain ⟨lowerOffer, finalNetwork, hLower⟩ := network_prepare_ok_of_live
              specs.linkSpec specs.ipSpec specs.retryCalls hNetBound
              (hSameLink.symm ▸ linkLive) ipLive
              networkPending nativeStart.ifaceState.stack.last_now
            obtain ⟨control, joined, ops, step⟩ := tcp_ethernet_link_refused_live
              (start := concreteExactPoint before) (idleUdp := idleUdp)
              specs.ipSpec ipLive specs.tcpSpec tcpLive rfl turnEq clockEq deviceEq
              udpIdle udpWrite tcpSame quiet hTcpReady hCarried hIpAns hLinkPrepHdr
              specs.sizeBound hLower returned
            obtain ⟨joined', replayed⟩ := replay_turn_step_from_exact specs.rowsLaw beforeRelated step
            exact ⟨control, joined', ops, replayed⟩
          | Later =>
            have hSameLink := link_prepare_header_later_eq hLinkPrepHdr
            obtain ⟨waitingLink, _, hLinkWant, waitingLinkLive, _⟩ := specs.linkSpec.want
              nativeStart.ifaceState.stack.last_now header.requested linkLive
            have hFast : tx.Stack.tx_ip_header
                { nativeStart.ifaceState.stack with turn := .First } offer.requested =
                ok (.Now header) :=
              tx_ip_header_now nativeStart.ifaceState.stack offer.requested header hCarried hIpAns
            have hSendTo :=
              (LinkEffect.send_to_header linkMem nativeStart.ifaceState.stack.link
                header.requested .Later l hLinkPrepHdr).1
            unfold linkMem at hSendTo
            have hTcpRead :
                fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
                  Tcp nativeStart.sockets.tcp.host nativeStart.ifaceState.stack.last_now =
                ok (some offer, offered) := hTcpReady
            have hEthRun := returned
            unfold iface.egress.InterfaceOf.tcp_step at hEthRun
            simp only [Bool.false_eq_true, ↓reduceIte] at hEthRun
            obtain ⟨⟨tes, st1, t1⟩, hEthPrep, hEthTail⟩ := Library.bind_ok_inv hEthRun
            unfold tx.Stack.prepare_tcp_eth at hEthPrep
            simp only [hTcpRead, hFast, hSendTo, bind_ok, uncurry_apply_pair] at hEthPrep
            obtain ⟨⟨st2, t2⟩, hDefer, hDeferEq⟩ := Library.bind_ok_inv hEthPrep
            obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hDeferEq)
            simp only [uncurry_apply_pair, EgressState.toTuple, ok.injEq, Prod.mk.injEq] at hEthTail
            obtain ⟨_, hOutIface, _, _⟩ := hEthTail
            unfold tx.Stack.defer_tcp_eth at hDefer
            obtain ⟨wLink, hDeferWant, hDefer⟩ := Library.bind_ok_inv hDefer
            obtain ⟨⟨_, resLink⟩, hRes, hDefer⟩ := Library.bind_ok_inv hDefer
            obtain ⟨_, hResRead, _⟩ := LinkEffect.resolving_v6_read wLink header.requested
            have hResLinkEq : resLink = wLink :=
              (Prod.mk.inj (Library.ok_inj (hRes.symm.trans hResRead))).2
            obtain ⟨_, _, hDefer⟩ := Library.bind_ok_inv hDefer
            obtain ⟨stSync, hSync, hDefer⟩ := Library.bind_ok_inv hDefer
            obtain ⟨_, _, hDefer⟩ := Library.bind_ok_inv hDefer
            obtain ⟨hSt1Eq, _⟩ := Prod.mk.inj (Library.ok_inj hDefer)
            have hOutLinkIp : out.ifaceState.stack.link = waitingLink ∧
                out.ifaceState.stack.ip = nativeStart.ifaceState.stack.ip := by
              have hWLinkEq : wLink = waitingLink := by
                have hWant' : linkTakes.LayerInst.want nativeStart.ifaceState.stack.link
                    nativeStart.ifaceState.stack.last_now header.requested = ok wLink := by
                  rw [← hSameLink]; exact hDeferWant
                exact Library.ok_inj (hWant'.symm.trans hLinkWant)
              have hSyncFields : stSync.link = resLink ∧ stSync.ip = nativeStart.ifaceState.stack.ip := by
                unfold Stack.sync_link_due at hSync
                split at hSync <;>
                · have hEq := (Library.ok_inj hSync).symm
                  exact ⟨congrArg (·.link) hEq, congrArg (·.ip) hEq⟩
              have hOutStack : out.ifaceState.stack = st1 := congrArg (·.stack) hOutIface.symm
              rw [hOutStack, ← hSt1Eq]
              exact ⟨hSyncFields.1.trans (hResLinkEq.trans hWLinkEq), hSyncFields.2⟩
            obtain ⟨lowerOffer, finalNetwork, hLower⟩ := network_prepare_ok_of_live
              specs.linkSpec specs.ipSpec specs.retryCalls hNetBound waitingLinkLive ipLive
              networkPending nativeStart.ifaceState.stack.last_now
            have hLowerOut : (networkTakes R MB).LayerInst.prepare
                ⟨out.ifaceState.stack.link, out.ifaceState.stack.ip, networkPending⟩
                nativeStart.ifaceState.stack.last_now = ok (lowerOffer, finalNetwork) := by
              rw [hOutLinkIp.1, hOutLinkIp.2]; exact hLower
            obtain ⟨control, joined, ops, step⟩ := tcp_ethernet_link_wait_live
              (start := concreteExactPoint before) (idleUdp := idleUdp) rfl turnEq clockEq deviceEq
              udpIdle udpWrite tcpSame quiet hTcpReady hCarried hIpAns hLinkPrepHdr hLowerOut returned
            obtain ⟨joined', replayed⟩ := replay_turn_step_from_exact specs.rowsLaw beforeRelated step
            exact ⟨control, joined', ops, replayed⟩
  cases isIp with
  | true =>
    simp only [↓reduceIte] at hRun
    obtain ⟨⟨tis, _, _⟩, hPrep, hTail⟩ := Library.bind_ok_inv hRun
    unfold tx.Stack.prepare_tcp_ip at hPrep
    obtain ⟨⟨o, offered⟩, hTcpPrep, hPrep⟩ := Library.bind_ok_inv hPrep
    cases o with
    | none =>
      obtain ⟨rfl, _, _⟩ := Prod.mk.inj (Library.ok_inj hPrep)
      exact (active (Prod.mk.inj (Library.ok_inj hTail)).1.symm).elim
    | some offer =>
      obtain ⟨_, hTxHdr, _⟩ := Library.bind_ok_inv hPrep
      unfold tx.Stack.tx_ip_header at hTxHdr
      obtain ⟨carried, hCarried, hTxHdr⟩ := Library.bind_ok_inv hTxHdr
      obtain ⟨ipAns, hFor, _⟩ := Library.bind_ok_inv hTxHdr
      exact hDispatch hTcpPrep hCarried (ip_header_of_host_header_for hFor) (fun h => by cases h)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hRun
    obtain ⟨⟨tes, _, _⟩, hPrep, hTail⟩ := Library.bind_ok_inv hRun
    unfold tx.Stack.prepare_tcp_eth at hPrep
    obtain ⟨⟨o, offered⟩, hTcpPrep, hPrep⟩ := Library.bind_ok_inv hPrep
    cases o with
    | none =>
      obtain ⟨rfl, _, _⟩ := Prod.mk.inj (Library.ok_inj hPrep)
      exact (active (Prod.mk.inj (Library.ok_inj hTail)).1.symm).elim
    | some offer =>
      obtain ⟨sAns, hTxHdr, hPrep⟩ := Library.bind_ok_inv hPrep
      have hTxHdrUnf := hTxHdr
      unfold tx.Stack.tx_ip_header at hTxHdrUnf
      obtain ⟨carried, hCarried, hTxHdrUnf⟩ := Library.bind_ok_inv hTxHdrUnf
      obtain ⟨ipAns, hFor, hTxTail⟩ := Library.bind_ok_inv hTxHdrUnf
      refine hDispatch hTcpPrep hCarried (ip_header_of_host_header_for hFor) ?_
      intro _ hCarTrue header hIpNow
      subst hCarTrue hIpNow
      simp only [↓reduceIte, ok.injEq] at hTxTail
      subst hTxTail
      obtain ⟨⟨_, _⟩, hSendTo, _⟩ := Library.bind_ok_inv hPrep
      unfold Link.send_to at hSendTo
      obtain ⟨⟨lh, l⟩, hLinkPrepHdr, _⟩ := Library.bind_ok_inv hSendTo
      exact ⟨lh, l, hLinkPrepHdr⟩

/-- Concrete builder for `TcpEgressTurnSpec.stepTcpExact` (taking the quiet
lower prepare receipt explicitly so `PollTcpEgressConcrete` can supply
`exactLowerQuiet` or adapt if needed). -/
theorem stepTcpExact_concrete
    {isIp : Bool} {inv : Point → Prop}
    {TEv TF TU TW TN TQ TA : Type} {tcpApi : Api (fictionet_layer_tcp.Tcp TM B G C O) TQ TA}
    {tcpRfc : Machines.Rfc TEv TF TU TW TN}
    {tcpReading tcpBound tcpBack tcpBackUp tcpRel tcpSized tcpSizedDown tcpWait tcpArrival}
    {IE IF IU IW IN IQ IA : Type} {ipApi : Api (StackDriven.IpState R MB) IQ IA}
    {ipRfc : Machines.Rfc IE IF IU IW IN}
    {ipReading ipBound ipBack ipBackUp ipRel ipSizedDown ipWait ipArrival}
    {LE LF LU LW LN LQ LA : Type} {linkApi : Api StackDriven.LinkState LQ LA}
    {linkRfc : Machines.Rfc LE LF LU LW LN}
    {linkReading linkBound linkBack linkBackUp linkRel linkSized linkSizedDown}
    (specs : TcpStepSpecs (R := R) (MB := MB) tcp isIp tcpApi tcpRfc
      (tcpReading := tcpReading) (tcpBound := tcpBound) (tcpBack := tcpBack)
      (tcpBackUp := tcpBackUp) (tcpRel := tcpRel) (tcpSized := tcpSized)
      (tcpSizedDown := tcpSizedDown) (tcpWait := tcpWait) (tcpArrival := tcpArrival)
      ipApi ipRfc (ipReading := ipReading) (ipBound := ipBound) (ipBack := ipBack)
      (ipBackUp := ipBackUp) (ipRel := ipRel) (ipSizedDown := ipSizedDown)
      (ipWait := ipWait) (ipArrival := ipArrival)
      linkApi linkRfc (linkReading := linkReading) (linkBound := linkBound)
      (linkBack := linkBack) (linkBackUp := linkBackUp) (linkRel := linkRel)
      (linkSized := linkSized) (linkSizedDown := linkSizedDown))
    (liveAt : ∀ pt : Point, inv pt →
      RelatedByRows rowOps pt.concrete.ifaceState pt.concrete.sockets pt.control pt.joined ∧
      TcpStepLiveAt driver now isIp tcpRel ipRel linkRel pt.concrete)
    (invStep : ∀ {before : Point} {after : State} {went : iface.Went}
      {control : Control} {joined : Layers} {ops : List (FrameOp D)},
      inv before → went ≠ .Nothing →
      TurnStepJoinedByRows driver tcp udp now before.concrete.ifaceState before.concrete.dev
        before.concrete.sockets before.control before.joined went ops
        after.ifaceState after.dev after.sockets control joined →
      iface.egress.InterfaceOf.tcp_step isIp driver tcp udp before.concrete.ifaceState now
        before.concrete.dev before.concrete.sockets = ok (went, after.toTuple) →
      inv ⟨after, control, joined⟩)
    {before : Point} {after : State} {went : iface.Went}
    {networkPending : layer.Pending (Frame U32)}
    (hInv : inv before) (hActive : went ≠ .Nothing)
    (hTurnOrUdp : before.concrete.ifaceState.stack.turn = .First ∨
      (udpLayer Udp).prepare before.concrete.sockets.udp.udp
        before.concrete.ifaceState.stack.last_now = ok (none, before.concrete.sockets.udp.udp))
    (quiet : chainPrepare R MB
      (joinedView before.concrete.ifaceState before.concrete.sockets before.control).lower
      before.concrete.ifaceState.stack.last_now =
      ok (none, ⟨before.concrete.ifaceState.stack.link, before.concrete.ifaceState.stack.ip,
        networkPending⟩))
    (returned : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp before.concrete.ifaceState now
      before.concrete.dev before.concrete.sockets = ok (went, after.toTuple)) :
    ∃ control joined ops,
      TurnStepJoinedByRows driver tcp udp now before.concrete.ifaceState before.concrete.dev
        before.concrete.sockets before.control before.joined went ops
        after.ifaceState after.dev after.sockets control joined ∧
      inv ⟨after, control, joined⟩ := by
  obtain ⟨hRel, hLive⟩ := liveAt before hInv
  have hUdpIdle : before.concrete.ifaceState.stack.turn = .Second →
      (udpLayer Udp).prepare before.concrete.sockets.udp.udp
        before.concrete.ifaceState.stack.last_now = ok (none, before.concrete.sockets.udp.udp) := by
    intro hSec
    rcases hTurnOrUdp with hFirst | hIdle
    · rw [hFirst] at hSec; cases hSec
    · exact hIdle
  obtain ⟨control, joined, ops, step⟩ := tcp_active_step_by_rows
    (before := before) (nativeStart := before.concrete)
    (networkPending := networkPending) (idleUdp := before.concrete.sockets.udp.udp)
    specs hLive hRel rfl rfl rfl (by cases before.concrete.ifaceState; rfl) rfl hUdpIdle
    (by cases before.concrete.ifaceState.stack.turn <;> rfl) quiet hActive returned
  exact ⟨control, joined, ops, step, invStep hInv hActive step returned⟩

/-- Concrete builder for `TcpEgressTurnSpec.stepTcpFirstAfterIdle`. -/
theorem stepTcpFirstAfterIdle_concrete
    {isIp : Bool} {inv : Point → Prop}
    {TEv TF TU TW TN TQ TA : Type} {tcpApi : Api (fictionet_layer_tcp.Tcp TM B G C O) TQ TA}
    {tcpRfc : Machines.Rfc TEv TF TU TW TN}
    {tcpReading tcpBound tcpBack tcpBackUp tcpRel tcpSized tcpSizedDown tcpWait tcpArrival}
    {IE IF IU IW IN IQ IA : Type} {ipApi : Api (StackDriven.IpState R MB) IQ IA}
    {ipRfc : Machines.Rfc IE IF IU IW IN}
    {ipReading ipBound ipBack ipBackUp ipRel ipSizedDown ipWait ipArrival}
    {LE LF LU LW LN LQ LA : Type} {linkApi : Api StackDriven.LinkState LQ LA}
    {linkRfc : Machines.Rfc LE LF LU LW LN}
    {linkReading linkBound linkBack linkBackUp linkRel linkSized linkSizedDown}
    (specs : TcpStepSpecs (R := R) (MB := MB) tcp isIp tcpApi tcpRfc
      (tcpReading := tcpReading) (tcpBound := tcpBound) (tcpBack := tcpBack)
      (tcpBackUp := tcpBackUp) (tcpRel := tcpRel) (tcpSized := tcpSized)
      (tcpSizedDown := tcpSizedDown) (tcpWait := tcpWait) (tcpArrival := tcpArrival)
      ipApi ipRfc (ipReading := ipReading) (ipBound := ipBound) (ipBack := ipBack)
      (ipBackUp := ipBackUp) (ipRel := ipRel) (ipSizedDown := ipSizedDown)
      (ipWait := ipWait) (ipArrival := ipArrival)
      linkApi linkRfc (linkReading := linkReading) (linkBound := linkBound)
      (linkBack := linkBack) (linkBackUp := linkBackUp) (linkRel := linkRel)
      (linkSized := linkSized) (linkSizedDown := linkSizedDown))
    (liveAt : ∀ pt : Point, inv pt →
      RelatedByRows rowOps pt.concrete.ifaceState pt.concrete.sockets pt.control pt.joined ∧
      TcpStepLiveAt driver now isIp tcpRel ipRel linkRel pt.concrete)
    (invStep : ∀ {pre post : Point} {after : State} {went : iface.Went}
      {control : Control} {joined : Layers} {ops : List (FrameOp D)},
      inv pre → inv post → went ≠ .Nothing →
      TurnStepJoinedByRows driver tcp udp now pre.concrete.ifaceState pre.concrete.dev
        pre.concrete.sockets pre.control pre.joined went ops
        after.ifaceState after.dev after.sockets control joined →
      iface.egress.InterfaceOf.tcp_step isIp driver tcp udp post.concrete.ifaceState now
        post.concrete.dev post.concrete.sockets = ok (went, after.toTuple) →
      inv ⟨after, control, joined⟩)
    {pre post : Point} {after : State} {went : iface.Went}
    (lower : LowerCall driver now Tcp Udp pre .Nothing none post)
    (socketsEq : post.concrete.sockets = pre.concrete.sockets)
    (ifaceEq : post.concrete.ifaceState =
      { pre.concrete.ifaceState with stack := post.concrete.ifaceState.stack })
    (tcpFirst : post.concrete.ifaceState.stack.turn = .First)
    (hActive : went ≠ .Nothing) (preInv : inv pre) (postInv : inv post)
    (returned : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp post.concrete.ifaceState now
      post.concrete.dev post.concrete.sockets = ok (went, after.toTuple)) :
    ∃ control joined ops,
      TurnStepJoinedByRows driver tcp udp now pre.concrete.ifaceState pre.concrete.dev
        pre.concrete.sockets pre.control pre.joined went ops
        after.ifaceState after.dev after.sockets control joined ∧
      inv ⟨after, control, joined⟩ := by
  obtain ⟨preRel, _⟩ := liveAt pre preInv
  obtain ⟨postRel, postLive⟩ := liveAt post postInv
  obtain ⟨turnEq, clockEq, deviceEq, quiet⟩ := idle_lower_prepare_receipts preRel postRel lower
  obtain ⟨control, joined, ops, step⟩ := tcp_active_step_by_rows
    (before := pre) (nativeStart := post.concrete)
    (networkPending := post.control.networkPending) (idleUdp := pre.concrete.sockets.udp.udp)
    specs postLive preRel turnEq clockEq deviceEq ifaceEq
    (congrArg (fun ss => ss.tcp.host) socketsEq)
    (fun hSec => by rw [tcpFirst] at hSec; cases hSec)
    (by rw [tcpFirst, socketsEq]; rfl) quiet hActive returned
  exact ⟨control, joined, ops, step, invStep preInv postInv hActive step returned⟩

/-- Concrete builder for `TcpEgressTurnSpec.stepTcpFallback`. -/
theorem stepTcpFallback_concrete
    {isIp : Bool} {inv : Point → Prop}
    {TEv TF TU TW TN TQ TA : Type} {tcpApi : Api (fictionet_layer_tcp.Tcp TM B G C O) TQ TA}
    {tcpRfc : Machines.Rfc TEv TF TU TW TN}
    {tcpReading tcpBound tcpBack tcpBackUp tcpRel tcpSized tcpSizedDown tcpWait tcpArrival}
    {IE IF IU IW IN IQ IA : Type} {ipApi : Api (StackDriven.IpState R MB) IQ IA}
    {ipRfc : Machines.Rfc IE IF IU IW IN}
    {ipReading ipBound ipBack ipBackUp ipRel ipSizedDown ipWait ipArrival}
    {LE LF LU LW LN LQ LA : Type} {linkApi : Api StackDriven.LinkState LQ LA}
    {linkRfc : Machines.Rfc LE LF LU LW LN}
    {linkReading linkBound linkBack linkBackUp linkRel linkSized linkSizedDown}
    (specs : TcpStepSpecs (R := R) (MB := MB) tcp isIp tcpApi tcpRfc
      (tcpReading := tcpReading) (tcpBound := tcpBound) (tcpBack := tcpBack)
      (tcpBackUp := tcpBackUp) (tcpRel := tcpRel) (tcpSized := tcpSized)
      (tcpSizedDown := tcpSizedDown) (tcpWait := tcpWait) (tcpArrival := tcpArrival)
      ipApi ipRfc (ipReading := ipReading) (ipBound := ipBound) (ipBack := ipBack)
      (ipBackUp := ipBackUp) (ipRel := ipRel) (ipSizedDown := ipSizedDown)
      (ipWait := ipWait) (ipArrival := ipArrival)
      linkApi linkRfc (linkReading := linkReading) (linkBound := linkBound)
      (linkBack := linkBack) (linkBackUp := linkBackUp) (linkRel := linkRel)
      (linkSized := linkSized) (linkSizedDown := linkSizedDown))
    (liveAt : ∀ pt : Point, inv pt →
      RelatedByRows rowOps pt.concrete.ifaceState pt.concrete.sockets pt.control pt.joined ∧
      TcpStepLiveAt driver now isIp tcpRel ipRel linkRel pt.concrete)
    (invStep : ∀ {before readyPt : Point} {nativeStart after : State} {went : iface.Went}
      {control : Control} {joined : Layers} {ops : List (FrameOp D)},
      inv before → inv readyPt →
      readyPt.concrete.ifaceState = nativeStart.ifaceState →
      readyPt.concrete.dev = nativeStart.dev →
      readyPt.concrete.sockets.tcp = nativeStart.sockets.tcp →
      went ≠ .Nothing →
      TurnStepJoinedByRows driver tcp udp now before.concrete.ifaceState before.concrete.dev
        before.concrete.sockets before.control before.joined went ops
        after.ifaceState after.dev after.sockets control joined →
      iface.egress.InterfaceOf.tcp_step isIp driver tcp udp nativeStart.ifaceState now
        nativeStart.dev nativeStart.sockets = ok (went, after.toTuple) →
      inv ⟨after, control, joined⟩)
    {before : Point} {nativeStart after : State} {went : iface.Went}
    {networkPending : layer.Pending (Frame U32)}
    {idleUdp : fictionet_layer_udp.Udp UM U P Rows Addr}
    (prep : TcpFallbackPrep tcp udp before nativeStart networkPending idleUdp)
    (hActive : went ≠ .Nothing) (beforeInv : inv before)
    (hReady : ∃ readyPt : Point,
      readyPt.concrete.ifaceState = nativeStart.ifaceState ∧
      readyPt.concrete.dev = nativeStart.dev ∧
      readyPt.concrete.sockets.tcp = nativeStart.sockets.tcp ∧
      inv readyPt)
    (returned : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp nativeStart.ifaceState now
      nativeStart.dev nativeStart.sockets = ok (went, after.toTuple)) :
    ∃ control joined ops,
      TurnStepJoinedByRows driver tcp udp now before.concrete.ifaceState before.concrete.dev
        before.concrete.sockets before.control before.joined went ops
        after.ifaceState after.dev after.sockets control joined ∧
      inv ⟨after, control, joined⟩ := by
  obtain ⟨readyPt, hIface, hDev, hTcp, readyInv⟩ := hReady
  obtain ⟨_, readyLive⟩ := liveAt readyPt readyInv
  have nativeLive := readyLive.ofSameStackTcpDev hIface hDev hTcp
  obtain ⟨control, joined, ops, step⟩ := tcp_active_step_by_rows
    (before := before) (nativeStart := nativeStart)
    (networkPending := networkPending) (idleUdp := idleUdp)
    specs nativeLive prep.beforeRelated prep.turnEq prep.clockEq prep.deviceEq prep.facadeEq
    prep.tcpSame (fun _ => prep.udpIdle) (by rw [prep.udpFirst]; exact prep.udpWrite)
    prep.quiet hActive returned
  exact ⟨control, joined, ops, step,
    invStep beforeInv readyInv hIface hDev hTcp hActive step returned⟩

end StackGlue.Poll
