import LinkLayer.Top.SendTo
import LinkLayer.Effect.HeaderFrame
import StackProofs.Top.Glue.BareNetwork
import StackProofs.Top.Glue.PollIpHeader
import StackProofs.Top.Glue.PollLowerMatch
import StackProofs.Top.Glue.PollLowerStepReplay
import StackProofs.Top.Glue.PollTcpEgressConcreteAux
import StackProofs.Top.Glue.PollTxTrace
import StackProofs.Top.Glue.TcpPrepare
import FictionetStack.Groups.iface_InterfaceOf
import FictionetStack.Groups.sockets_ListenEndpoint
import FictionetStack.Groups.tx_EthPlan
import StackProofs.Effect.Iface.Stayed
import StackProofs.Effect.Tx.PrepareTcpIp
import StackProofs.Effect.Tx.SendTcpIp
import StackProofs.Effect.Tx.SendTcpEth
import StackProofs.Effect.Tx.PrepareTcpEth
import FictionetStack.Groups.iface_egress_InterfaceOf_send_tcp_eth

/-! Native operation extraction for every `.Full` `InterfaceOf.tcp_step` on
Bare IP and Ethernet, independent of Link medium and without any extra
same-tick lower prepare or quiet premise, together with joined network header
adapters for arbitrary pending lower work. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_link
open _root_.Ip.Calls (IpMemory)
open fictionet_interface_datagrams (IpSend)
open fictionet_interface_packets (Frame)
open StackDriven.Prepare (ipLayer ipTakes ipLearns linkTold networkTakes)
open StackGlue (tcpLayer)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

section TcpFullOperations

variable {im : IpMemory}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

private theorem header_add_zero : HEADER + 0#usize = ok HEADER := by
  obtain ⟨sum, added, hVal⟩ := Library.ok_of_spec
    (Usize.add_spec (x := HEADER) (y := 0#usize) (by scalar_tac))
  have same : sum = HEADER := by scalar_tac
  simpa only [same] using added

private theorem not_min_frame_lt_header : ¬ MIN_FRAME < HEADER := by
  intro h
  unfold MIN_FRAME HEADER at h
  scalar_tac

/-- Every native bare-IP `InterfaceOf.tcp_step` returning `.Full` decomposes into
its exact TCP prepare offer, IP header, unsigned total length, transmit denial
receipt (absent or short original grant returned untouched), zero-send device
trace, and exact state and socket writebacks preserving the prepared TCP state. -/
theorem tcp_ip_step_full_operations (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : ifaceOn! lm im} {ts : fictionet_core.Time} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (step : iface.egress.InterfaceOf.tcp_step true lm.mem im.mem driver tcp udp s ts dev set =
      ok (.Full, s', dev', set')) :
    StackEffect.Iface.TcpStayed tcp udp s set .Full s' set' ∧ dev' = dev ∨
    ∃ (unit : layer.Header (IpSend U32 fictionet_interface_datagrams.Leading))
      (header : layer.Header (Frame U32))
      (total : Usize) (prepared : fictionet_layer_tcp.Tcp TM B G C O)
      (lentBack : Option (Slice U8) → D)
      (raw : Option (Slice U8)) (rawBack : Option (Slice U8) → D),
      let staged : stackOn! lm im := { s.stack with turn := layer.Turn.First }
      let plan : tx.IpPlan := ⟨header.len, total, unit.requested⟩
      (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).prepare
        set.tcp.host s.stack.last_now = ok (some unit, prepared) ∧
      tx.Stack.tx_ip_header lm.mem im.mem staged unit.requested = ok (.Now header) ∧
      Link.supports_family lm.mem s.stack.link unit.requested.destination = ok true ∧
      (ipLayer im).header s.stack.ip unit.requested = ok (.Now header, s.stack.ip) ∧
      header.least = 0#usize ∧
      ¬ LinkEffect.v6DisabledHop s.stack.link header.requested.next_hop ∧
      header.len + unit.len = ok total ∧
      tx.Stack.prepare_tcp_ip lm.mem im.mem tcp.fictionet_layer_tcpmemoryMemoryInst s.stack set.tcp.host =
        ok (.Emit plan, staged, prepared) ∧
      iface.egress.lent driver dev ts total = ok (none, lentBack) ∧
      TransmitReceipt driver dev ts total none lentBack ∧
      driver.transmit dev ts total = ok (raw, rawBack) ∧
      (raw = none ∨ ∃ buf, raw = some buf ∧ buf.len < total) ∧
      lentBack = (fun _ => rawBack raw) ∧
      dev' = rawBack raw ∧
      LowerDeviceOutcome driver ts dev .Full none dev' ∧
      TxDeviceTrace driver ts dev [] dev' ∧
      s' = { s with stack := staged } ∧
      set' = { set with tcp := { set.tcp with host := prepared } } := by
  unfold iface.egress.InterfaceOf.tcp_step at step
  simp only [↓reduceIte] at step
  obtain ⟨⟨offer, staged, prepared⟩, ranPrepare, step⟩ := Library.bind_ok_inv step
  simp only [Std.uncurry_apply_pair] at step
  cases offer with
  | None | Retry => cases (Prod.mk.inj (Library.ok_inj step)).1
  | Local plan =>
    obtain ⟨⟨_, _, _⟩, turned, step⟩ := Library.bind_ok_inv step
    cases Library.ok_inj step
    exact .inl ⟨.of_prepare_ip ranPrepare turned, rfl⟩
  | Emit plan =>
    obtain ⟨⟨sent, s1, set1, dev1⟩, sentRun, step⟩ := Library.bind_ok_inv step
    simp only [Std.uncurry_apply_pair] at step
    cases sent with
    | true =>
      simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at step
      cases step.1
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at step
      obtain ⟨_, rfl, rfl, rfl⟩ := step
      have hPrepOrig := ranPrepare
      cases StackEffect.Tx.PrepareTcpIp.of_run ranPrepare with
      | @emit _ unit header total tcpOffer fastHeader hTotal =>
        cases StackEffect.Tx.SendTcpIp.of_run sentRun with
        | refused hLent =>
          have hReceipt := transmit_receipt_of_lent hLent
          cases hReceipt with
          | @denied raw rawBack hTransmit hUnavailable =>
            obtain ⟨hFamily, hIpHeader⟩ := StackGlue.tx_ip_header_now_inv fastHeader
            have hIpLeast := (ip_ready_header_state hIpHeader).2
            have hEnabled := ip_ready_next_hop_enabled hFamily hIpHeader
            exact .inr ⟨unit, header, total, prepared, (fun _ => rawBack raw), raw, rawBack,
              tcpOffer, fastHeader, hFamily, hIpHeader, hIpLeast, hEnabled, hTotal,
              hPrepOrig, hLent, .denied hTransmit hUnavailable, hTransmit, hUnavailable,
              rfl, rfl, .denied hTransmit hUnavailable,
              .denied hTransmit hUnavailable (.nil _), rfl, rfl⟩

/-- Every native Ethernet `InterfaceOf.tcp_step` returning `.Full` decomposes
into its exact TCP prepare offer, IP header, Link resolution and neighbour-hint
frame, unsigned plan lengths (`hdrLen`, `total`, `frameLen`), transmit denial
receipt (absent or short original grant returned untouched), zero-send device
trace, and exact state and socket writebacks preserving the prepared TCP state,
independently of Link medium. -/
theorem tcp_eth_step_full_operations (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : ifaceOn! lm im} {ts : fictionet_core.Time} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (step : iface.egress.InterfaceOf.tcp_step false lm.mem im.mem driver tcp udp s ts dev set =
      ok (.Full, s', dev', set')) :
    StackEffect.Iface.TcpStayed tcp udp s set .Full s' set' ∧ dev' = dev ∨
    ∃ (unit : layer.Header (IpSend U32 fictionet_interface_datagrams.Leading))
      (header : layer.Header (Frame U32))
      (mac : Std.Array U8 6#usize) (linkNext : lm.State)
      (linkLen linkLeast hdrLen total : Usize)
      (prepared : fictionet_layer_tcp.Tcp TM B G C O)
      (lentBack : Option (Slice U8) → D)
      (raw : Option (Slice U8)) (rawBack : Option (Slice U8) → D),
      let frameLen : Usize := if total < MIN_FRAME then MIN_FRAME else total
      let staged : stackOn! lm im := { s.stack with link := linkNext, turn := layer.Turn.First }
      let plan : tx.EthPlan := ⟨hdrLen, total, frameLen, mac, unit.requested, header.requested⟩
      (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).prepare
        set.tcp.host s.stack.last_now = ok (some unit, prepared) ∧
      tx.Stack.tx_ip_header lm.mem im.mem { s.stack with turn := layer.Turn.First } unit.requested =
        ok (.Now header) ∧
      Link.supports_family lm.mem s.stack.link unit.requested.destination = ok true ∧
      (ipLayer im).header s.stack.ip unit.requested = ok (.Now header, s.stack.ip) ∧
      header.least = 0#usize ∧
      ¬ LinkEffect.v6DisabledHop s.stack.link header.requested.next_hop ∧
      Link.send_to lm.mem s.stack.link header.requested = ok (.Now mac, linkNext) ∧
      Link.prepare_header lm.mem s.stack.link header.requested =
        ok (.Now ⟨linkLen, mac, linkLeast⟩, linkNext) ∧
      lm.takes.LayerInst.header s.stack.link header.requested =
        ok (.Now ⟨linkLen, (), linkLeast⟩, linkNext) ∧
      (s.stack.link = linkNext ∨
        ∃ slot, LinkEffect.RememberNeighbourRun lm.mem s.stack.link slot linkNext) ∧
      linkNext = { s.stack.link with neighbour_hint := linkNext.neighbour_hint } ∧
      HEADER + header.len = ok hdrLen ∧
      hdrLen + unit.len = ok total ∧
      tx.Stack.prepare_tcp_eth lm.mem im.mem tcp.fictionet_layer_tcpmemoryMemoryInst s.stack set.tcp.host =
        ok (.Emit plan, staged, prepared) ∧
      iface.egress.lent driver dev ts frameLen = ok (none, lentBack) ∧
      TransmitReceipt driver dev ts frameLen none lentBack ∧
      driver.transmit dev ts frameLen = ok (raw, rawBack) ∧
      (raw = none ∨ ∃ buf, raw = some buf ∧ buf.len < frameLen) ∧
      lentBack = (fun _ => rawBack raw) ∧
      dev' = rawBack raw ∧
      LowerDeviceOutcome driver ts dev .Full none dev' ∧
      TxDeviceTrace driver ts dev [] dev' ∧
      s' = { s with stack := staged } ∧
      set' = { set with tcp := { set.tcp with host := prepared } } := by
  unfold iface.egress.InterfaceOf.tcp_step at step
  simp only [Bool.false_eq_true, ↓reduceIte] at step
  obtain ⟨⟨offer, staged, prepared⟩, ranPrepare, step⟩ := Library.bind_ok_inv step
  simp only [Std.uncurry_apply_pair] at step
  cases offer with
  | None | Retry => cases (Prod.mk.inj (Library.ok_inj step)).1
  | Local plan =>
    obtain ⟨⟨_, _, _⟩, turned, step⟩ := Library.bind_ok_inv step
    cases Library.ok_inj step
    exact .inl ⟨.of_prepare_eth ranPrepare turned, rfl⟩
  | Emit plan =>
    obtain ⟨⟨sent, s1, set1, dev1⟩, sentRun, step⟩ := Library.bind_ok_inv step
    simp only [Std.uncurry_apply_pair] at step
    cases sent with
    | true =>
      simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at step
      cases step.1
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at step
      obtain ⟨_, rfl, rfl, rfl⟩ := step
      have hPrepOrig := ranPrepare
      cases StackEffect.Tx.PrepareTcpEth.of_run ranPrepare with
      | @emit _ unit header mac linkNext hdrLen total tcpOffer fastHeader hSendTo hHdrLen hTotal =>
        cases StackEffect.Tx.SendTcpEth.of_run sentRun with
        | refused hLent =>
          have hReceipt := transmit_receipt_of_lent hLent
          cases hReceipt with
          | @denied raw rawBack hTransmit hUnavailable =>
            obtain ⟨hFamily, hIpHeader⟩ := StackGlue.tx_ip_header_now_inv fastHeader
            have hIpLeast := (ip_ready_header_state hIpHeader).2
            have hEnabled := ip_ready_next_hop_enabled hFamily hIpHeader
            obtain ⟨linkLen, linkLeast, hPrepHdr, hLinkHdr⟩ := LinkLayerTop.send_to_prepared hSendTo
            have hLinkChange := LinkEffect.prepare_header_frame lm.mem _ _ _ _ hPrepHdr
            have hLinkFrame := LinkEffect.header_frame lm.mem hLinkHdr
            exact .inr ⟨unit, header, mac, linkNext, linkLen, linkLeast, hdrLen, total, prepared,
              (fun _ => rawBack raw), raw, rawBack,
              tcpOffer, fastHeader, hFamily, hIpHeader, hIpLeast, hEnabled,
              hSendTo, hPrepHdr, hLinkHdr, hLinkChange, hLinkFrame, hHdrLen, hTotal,
              hPrepOrig, hLent, .denied hTransmit hUnavailable, hTransmit, hUnavailable,
              rfl, rfl, .denied hTransmit hUnavailable,
              .denied hTransmit hUnavailable (.nil _), rfl, rfl⟩

/-- Exact native operation decomposition of a `.Full` `InterfaceOf.tcp_step` on
Bare IP (`isIp = true`) or Ethernet (`isIp = false`), independent of Link medium
and without any extra same-tick lower prepare or quiet premise. -/
inductive TcpFullOps (isIp : Bool) (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (s s' : ifaceOn! lm im) (ts : fictionet_core.Time) (dev dev' : D)
    (set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr) : Prop
  /-- The segment is for the host itself and waits for the next poll. -/
  | inside (stays : StackEffect.Iface.TcpStayed tcp udp s set .Full s' set') (same : dev' = dev) :
      TcpFullOps isIp driver tcp udp s s' ts dev dev' set set'
  | bareIp
      (hIsIp : isIp = true)
      (unit : layer.Header (IpSend U32 fictionet_interface_datagrams.Leading))
      (header : layer.Header (Frame U32))
      (total : Usize)
      (prepared : fictionet_layer_tcp.Tcp TM B G C O)
      (lentBack : Option (Slice U8) → D)
      (raw : Option (Slice U8))
      (rawBack : Option (Slice U8) → D)
      (hPrepare : (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).prepare
        set.tcp.host s.stack.last_now = ok (some unit, prepared))
      (hTxIpHeader : tx.Stack.tx_ip_header lm.mem im.mem { s.stack with turn := layer.Turn.First }
        unit.requested = ok (.Now header))
      (hFamily : Link.supports_family lm.mem s.stack.link unit.requested.destination = ok true)
      (hIpHeader : (ipLayer im).header s.stack.ip unit.requested = ok (.Now header, s.stack.ip))
      (hIpLeast : header.least = 0#usize)
      (hEnabled : ¬ LinkEffect.v6DisabledHop s.stack.link header.requested.next_hop)
      (hTotal : header.len + unit.len = ok total)
      (hPrepareStep : tx.Stack.prepare_tcp_ip lm.mem im.mem tcp.fictionet_layer_tcpmemoryMemoryInst
        s.stack set.tcp.host =
        ok (.Emit ⟨header.len, total, unit.requested⟩,
          { s.stack with turn := layer.Turn.First }, prepared))
      (hLent : iface.egress.lent driver dev ts total = ok (none, lentBack))
      (hReceipt : TransmitReceipt driver dev ts total none lentBack)
      (hTransmit : driver.transmit dev ts total = ok (raw, rawBack))
      (hUnavailable : raw = none ∨ ∃ buf, raw = some buf ∧ buf.len < total)
      (hBack : lentBack = (fun _ => rawBack raw))
      (hDev : dev' = rawBack raw)
      (hOutcome : LowerDeviceOutcome driver ts dev .Full none dev')
      (hTxTrace : TxDeviceTrace driver ts dev [] dev')
      (hState : s' = { s with stack := { s.stack with turn := layer.Turn.First } })
      (hSockets : set' = { set with tcp := { set.tcp with host := prepared } }) :
      TcpFullOps isIp driver tcp udp s s' ts dev dev' set set'
  | ethernet
      (hIsIp : isIp = false)
      (unit : layer.Header (IpSend U32 fictionet_interface_datagrams.Leading))
      (header : layer.Header (Frame U32))
      (mac : Std.Array U8 6#usize)
      (linkNext : lm.State)
      (linkLen linkLeast hdrLen total : Usize)
      (prepared : fictionet_layer_tcp.Tcp TM B G C O)
      (lentBack : Option (Slice U8) → D)
      (raw : Option (Slice U8))
      (rawBack : Option (Slice U8) → D)
      (hPrepare : (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).prepare
        set.tcp.host s.stack.last_now = ok (some unit, prepared))
      (hTxIpHeader : tx.Stack.tx_ip_header lm.mem im.mem { s.stack with turn := layer.Turn.First }
        unit.requested = ok (.Now header))
      (hFamily : Link.supports_family lm.mem s.stack.link unit.requested.destination = ok true)
      (hIpHeader : (ipLayer im).header s.stack.ip unit.requested = ok (.Now header, s.stack.ip))
      (hIpLeast : header.least = 0#usize)
      (hEnabled : ¬ LinkEffect.v6DisabledHop s.stack.link header.requested.next_hop)
      (hSendTo : Link.send_to lm.mem s.stack.link header.requested = ok (.Now mac, linkNext))
      (hPrepareHeader : Link.prepare_header lm.mem s.stack.link header.requested =
        ok (.Now ⟨linkLen, mac, linkLeast⟩, linkNext))
      (hLinkHeader : lm.takes.LayerInst.header s.stack.link header.requested =
        ok (.Now ⟨linkLen, (), linkLeast⟩, linkNext))
      (hLinkChange : s.stack.link = linkNext ∨
        ∃ slot, LinkEffect.RememberNeighbourRun lm.mem s.stack.link slot linkNext)
      (hLinkFrame : linkNext = { s.stack.link with neighbour_hint := linkNext.neighbour_hint })
      (hHdrLen : HEADER + header.len = ok hdrLen)
      (hTotal : hdrLen + unit.len = ok total)
      (hPrepareStep : tx.Stack.prepare_tcp_eth lm.mem im.mem tcp.fictionet_layer_tcpmemoryMemoryInst
        s.stack set.tcp.host =
        ok (.Emit ⟨hdrLen, total, if total < MIN_FRAME then MIN_FRAME else total,
          mac, unit.requested, header.requested⟩,
          { s.stack with link := linkNext, turn := layer.Turn.First }, prepared))
      (hLent : iface.egress.lent driver dev ts
        (if total < MIN_FRAME then MIN_FRAME else total) = ok (none, lentBack))
      (hReceipt : TransmitReceipt driver dev ts
        (if total < MIN_FRAME then MIN_FRAME else total) none lentBack)
      (hTransmit : driver.transmit dev ts
        (if total < MIN_FRAME then MIN_FRAME else total) = ok (raw, rawBack))
      (hUnavailable : raw = none ∨ ∃ buf, raw = some buf ∧
        buf.len < (if total < MIN_FRAME then MIN_FRAME else total))
      (hBack : lentBack = (fun _ => rawBack raw))
      (hDev : dev' = rawBack raw)
      (hOutcome : LowerDeviceOutcome driver ts dev .Full none dev')
      (hTxTrace : TxDeviceTrace driver ts dev [] dev')
      (hState : s' = { s with stack := { s.stack with link := linkNext, turn := layer.Turn.First } })
      (hSockets : set' = { set with tcp := { set.tcp with host := prepared } }) :
      TcpFullOps isIp driver tcp udp s s' ts dev dev' set set'

/-- Unified native operation decomposition for any `.Full` `InterfaceOf.tcp_step`
across Bare IP and Ethernet. -/
theorem tcp_step_full_operations (isIp : Bool) (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : ifaceOn! lm im} {ts : fictionet_core.Time} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (step : iface.egress.InterfaceOf.tcp_step isIp lm.mem im.mem driver tcp udp s ts dev set =
      ok (.Full, s', dev', set')) :
    TcpFullOps isIp driver tcp udp s s' ts dev dev' set set' := by
  cases isIp with
  | true =>
    obtain ⟨stays, same⟩ | ⟨unit, header, total, prepared, lentBack, raw, rawBack,
      hPrepare, hTxIpHeader, hFamily, hIpHeader, hIpLeast, hEnabled, hTotal,
      hPrepareStep, hLent, hReceipt, hTransmit, hUnavailable, hBack, hDev,
      hOutcome, hTxTrace, hState, hSockets⟩ :=
      tcp_ip_step_full_operations driver tcp udp step
    · exact .inside stays same
    exact .bareIp rfl unit header total prepared lentBack raw rawBack
      hPrepare hTxIpHeader hFamily hIpHeader hIpLeast hEnabled hTotal
      hPrepareStep hLent hReceipt hTransmit hUnavailable hBack hDev
      hOutcome hTxTrace hState hSockets
  | false =>
    obtain ⟨stays, same⟩ | ⟨unit, header, mac, linkNext, linkLen, linkLeast, hdrLen, total, prepared,
      lentBack, raw, rawBack, hPrepare, hTxIpHeader, hFamily, hIpHeader, hIpLeast, hEnabled,
      hSendTo, hPrepareHeader, hLinkHeader, hLinkChange, hLinkFrame, hHdrLen, hTotal,
      hPrepareStep, hLent, hReceipt, hTransmit, hUnavailable, hBack, hDev,
      hOutcome, hTxTrace, hState, hSockets⟩ :=
      tcp_eth_step_full_operations driver tcp udp step
    · exact .inside stays same
    exact .ethernet rfl unit header mac linkNext linkLen linkLeast hdrLen total prepared
      lentBack raw rawBack hPrepare hTxIpHeader hFamily hIpHeader hIpLeast hEnabled
      hSendTo hPrepareHeader hLinkHeader hLinkChange hLinkFrame hHdrLen hTotal
      hPrepareStep hLent hReceipt hTransmit hUnavailable hBack hDev
      hOutcome hTxTrace hState hSockets

/-- Joined network header for an extracted bare-IP `.Full` TCP offer on any
pending lower state `netPending`, using only the bare-IP Link medium and MTU
fit premises. -/
theorem tcp_ip_step_full_network_header
    {stack : stackOn! lm im} (netPending : layer.Pending (Frame U32))
    {request : IpSend U32 fictionet_interface_datagrams.Leading} {header : layer.Header (Frame U32)}
    (hMed : stack.link.medium = .Ip)
    (hIpHeader : (ipLayer im).header stack.ip request = ok (.Now header, stack.ip))
    (hIpLeast : header.least = 0#usize)
    (hEnabled : ¬ LinkEffect.v6DisabledHop stack.link header.requested.next_hop)
    (hFits : ¬ header.requested.bytes > LinkEffect.sendMtu stack.link header.requested.next_hop) :
    (networkTakes lm im).LayerInst.header ⟨stack.link, stack.ip, netPending⟩ request =
      ok (.Now ⟨header.len, (), 0#usize⟩, ⟨stack.link, stack.ip, netPending⟩) := by
  have hNet := StackGlue.bare_network_header stack netPending request header
    hMed hIpHeader hEnabled hFits
  simpa only [hIpLeast] using hNet

/-- Joined network header for an extracted Ethernet `.Full` TCP offer on any
pending lower state `netPending`, recovering `HEADER` and `MIN_FRAME` under
`stack.link.medium = .Ethernet`. -/
theorem tcp_eth_step_full_network_header
    {stack : stackOn! lm im} {linkNext : lm.State}
    (netPending : layer.Pending (Frame U32))
    {request : IpSend U32 fictionet_interface_datagrams.Leading} {header : layer.Header (Frame U32)}
    {mac : Std.Array U8 6#usize} {linkLen linkLeast hdrLen : Usize}
    (hMed : stack.link.medium = .Ethernet)
    (hIpHeader : (ipLayer im).header stack.ip request = ok (.Now header, stack.ip))
    (hIpLeast : header.least = 0#usize)
    (hPrepareHeader : Link.prepare_header lm.mem stack.link header.requested =
      ok (.Now ⟨linkLen, mac, linkLeast⟩, linkNext))
    (hHdrLen : HEADER + header.len = ok hdrLen) :
    linkLen = HEADER ∧
    linkLeast = MIN_FRAME ∧
    (networkTakes lm im).LayerInst.header ⟨stack.link, stack.ip, netPending⟩ request =
      ok (.Now ⟨hdrLen, (), MIN_FRAME⟩, ⟨linkNext, stack.ip, netPending⟩) := by
  have hLinkHdr :=
    (LinkEffect.send_to_header_now lm.mem stack.link linkNext header.requested
      linkLen linkLeast mac hPrepareHeader).2
  cases LinkLayerTop.header_ethernet hMed hLinkHdr
  refine ⟨rfl, rfl, ?_⟩
  change layer.Chain.Insts.Fictionet_coreLayerLayer.header (ipTakes im) (ipLayer im)
    lm.takes linkTold (ipLearns im) ⟨stack.link, stack.ip, netPending⟩ request = _
  unfold layer.Chain.Insts.Fictionet_coreLayerLayer.header layer.header_through
  rw [hIpHeader, bind_ok]
  simp only [hLinkHdr, hIpLeast, header_add_zero, hHdrLen, not_min_frame_lt_header,
    ↓reduceIte, bind_ok, Std.uncurry_apply_pair]

end TcpFullOperations

#print axioms tcp_ip_step_full_operations
#print axioms tcp_eth_step_full_operations
#print axioms tcp_step_full_operations
#print axioms tcp_ip_step_full_network_header
#print axioms tcp_eth_step_full_network_header
end StackGlue.Poll
