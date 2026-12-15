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

/-! Native operation extraction for every `.Full` `InterfaceOf.tcp_step` on
Bare IP and Ethernet, independent of Link medium and without any extra
same-tick lower prepare or quiet premise, together with joined network header
adapters for arbitrary pending lower work. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_link
open fictionet_interface_datagrams (IpSend)
open fictionet_interface_packets (Frame)
open StackDriven.Prepare (ipLayer ipTakes ipLearns linkTakes linkTold networkTakes)
open StackEffect.Tx (linkMem)
open StackGlue (tcpLayer)

set_option autoImplicit false

namespace StackGlue.Poll

section TcpFullOperations

variable {R MB : Usize}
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

private theorem link_send_to_now_inv
    {link linkNext : StackDriven.LinkState} {req : Frame U32} {mac : Std.Array U8 6#usize}
    (hSend : Link.send_to linkMem link req = ok (.Now mac, linkNext)) :
    ∃ linkLen linkLeast,
      Link.prepare_header linkMem link req = ok (.Now ⟨linkLen, mac, linkLeast⟩, linkNext) ∧
      linkTakes.LayerInst.header link req = ok (.Now ⟨linkLen, (), linkLeast⟩, linkNext) ∧
      (link = linkNext ∨ ∃ slot, LinkEffect.RememberNeighbourRun linkMem link slot linkNext) ∧
      linkNext = { link with neighbour_hint := linkNext.neighbour_hint } := by
  unfold Link.send_to at hSend
  obtain ⟨⟨ans, l1⟩, hPrep, hSend⟩ := Library.bind_ok_inv hSend
  simp only [Std.uncurry_apply_pair] at hSend
  cases ans with
  | Later | Never _ =>
    simp only [ok.injEq, Prod.mk.injEq] at hSend
    cases hSend.1
  | Now hdr =>
    cases hdr with
    | mk linkLen mac' linkLeast =>
      simp only [ok.injEq, Prod.mk.injEq] at hSend
      obtain ⟨hMac, hL⟩ := hSend
      cases hMac
      subst l1
      have hLinkHdr :
          linkTakes.LayerInst.header link req = ok (.Now ⟨linkLen, (), linkLeast⟩, linkNext) :=
        (LinkEffect.send_to_header_now linkMem link linkNext req linkLen linkLeast mac hPrep).2
      have hChange := LinkEffect.prepare_header_frame linkMem link linkNext req _ hPrep
      have hFrame : linkNext = { link with neighbour_hint := linkNext.neighbour_hint } := by
        rcases hChange with rfl | ⟨_, hRun⟩
        · rfl
        · exact hRun.frame
      exact ⟨linkLen, linkLeast, hPrep, hLinkHdr, hChange, hFrame⟩

/-- Every native bare-IP `InterfaceOf.tcp_step` returning `.Full` decomposes into
its exact TCP prepare offer, IP header, unsigned total length, transmit denial
receipt (absent or short original grant returned untouched), zero-send device
trace, and exact state and socket writebacks preserving the prepared TCP state. -/
theorem tcp_ip_step_full_operations (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (step : iface.egress.InterfaceOf.tcp_step true driver tcp udp s ts dev set =
      ok (.Full, s', dev', set')) :
    ∃ (unit : layer.Header (IpSend U32 Unit))
      (header : layer.Header (Frame U32))
      (total : Usize) (prepared : fictionet_layer_tcp.Tcp TM B G C O)
      (lentBack : Option (Slice U8) → D)
      (raw : Option (Slice U8)) (rawBack : Option (Slice U8) → D),
      let staged : Stack R MB := { s.stack with turn := layer.Turn.First }
      let plan : tx.IpPlan := ⟨header.len, total, unit.requested⟩
      (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).prepare
        set.tcp.host s.stack.last_now = ok (some unit, prepared) ∧
      tx.Stack.tx_ip_header staged unit.requested = ok (.Now header) ∧
      Link.supports_family linkMem s.stack.link unit.requested.destination = ok true ∧
      (ipLayer R MB).header s.stack.ip unit.requested = ok (.Now header, s.stack.ip) ∧
      header.least = 0#usize ∧
      ¬ LinkEffect.v6DisabledHop s.stack.link header.requested.next_hop ∧
      header.len + unit.len = ok total ∧
      tx.Stack.prepare_tcp_ip tcp.fictionet_layer_tcpmemoryMemoryInst s.stack set.tcp.host =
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
      unfold tx.Stack.prepare_tcp_ip at ranPrepare
      obtain ⟨⟨found, next⟩, tcpOffer, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
      simp only [Std.uncurry_apply_pair] at ranPrepare
      cases found with
      | none => cases (Prod.mk.inj (Library.ok_inj ranPrepare)).1
      | some unit =>
        obtain ⟨answer, fastHeader, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
        cases answer with
        | Later =>
          iterate 2 obtain ⟨_, _, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
          cases (Prod.mk.inj (Library.ok_inj ranPrepare)).1
        | Never _ =>
          obtain ⟨_, _, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
          cases (Prod.mk.inj (Library.ok_inj ranPrepare)).1
        | Now header =>
          obtain ⟨total, hTotal, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
          simp only [ok.injEq, Prod.mk.injEq] at ranPrepare
          obtain ⟨hPlan, rfl, rfl⟩ := ranPrepare
          cases hPlan
          unfold iface.egress.InterfaceOf.send_tcp_ip at sentRun
          obtain ⟨⟨loan, lentBack⟩, hLent, sentRun⟩ := Library.bind_ok_inv sentRun
          simp only [Std.uncurry_apply_pair] at sentRun
          cases loan with
          | some _ =>
            obtain ⟨⟨_, _, _⟩, _, sentRun⟩ := Library.bind_ok_inv sentRun
            simp only [Std.uncurry_apply_pair] at sentRun
            obtain ⟨_, _, sentRun⟩ := Library.bind_ok_inv sentRun
            cases (Prod.mk.inj (Library.ok_inj sentRun)).1
          | none =>
            simp only [ok.injEq, Prod.mk.injEq] at sentRun
            obtain ⟨_, rfl, rfl, rfl⟩ := sentRun
            have hReceipt := transmit_receipt_of_lent hLent
            cases hReceipt with
            | @denied raw rawBack hTransmit hUnavailable =>
              obtain ⟨hFamily, hIpHeader⟩ := StackGlue.tx_ip_header_now_inv fastHeader
              have hIpLeast := (ip_ready_header_state hIpHeader).2
              have hEnabled := ip_ready_next_hop_enabled hFamily hIpHeader
              exact ⟨unit, header, total, next, (fun _ => rawBack raw), raw, rawBack,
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
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (step : iface.egress.InterfaceOf.tcp_step false driver tcp udp s ts dev set =
      ok (.Full, s', dev', set')) :
    ∃ (unit : layer.Header (IpSend U32 Unit))
      (header : layer.Header (Frame U32))
      (mac : Std.Array U8 6#usize) (linkNext : StackDriven.LinkState)
      (linkLen linkLeast hdrLen total : Usize)
      (prepared : fictionet_layer_tcp.Tcp TM B G C O)
      (lentBack : Option (Slice U8) → D)
      (raw : Option (Slice U8)) (rawBack : Option (Slice U8) → D),
      let frameLen : Usize := if total < MIN_FRAME then MIN_FRAME else total
      let staged : Stack R MB := { s.stack with link := linkNext, turn := layer.Turn.First }
      let plan : tx.EthPlan := ⟨hdrLen, total, frameLen, mac, unit.requested, header.requested⟩
      (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).prepare
        set.tcp.host s.stack.last_now = ok (some unit, prepared) ∧
      tx.Stack.tx_ip_header { s.stack with turn := layer.Turn.First } unit.requested =
        ok (.Now header) ∧
      Link.supports_family linkMem s.stack.link unit.requested.destination = ok true ∧
      (ipLayer R MB).header s.stack.ip unit.requested = ok (.Now header, s.stack.ip) ∧
      header.least = 0#usize ∧
      ¬ LinkEffect.v6DisabledHop s.stack.link header.requested.next_hop ∧
      Link.send_to linkMem s.stack.link header.requested = ok (.Now mac, linkNext) ∧
      Link.prepare_header linkMem s.stack.link header.requested =
        ok (.Now ⟨linkLen, mac, linkLeast⟩, linkNext) ∧
      linkTakes.LayerInst.header s.stack.link header.requested =
        ok (.Now ⟨linkLen, (), linkLeast⟩, linkNext) ∧
      (s.stack.link = linkNext ∨
        ∃ slot, LinkEffect.RememberNeighbourRun linkMem s.stack.link slot linkNext) ∧
      linkNext = { s.stack.link with neighbour_hint := linkNext.neighbour_hint } ∧
      HEADER + header.len = ok hdrLen ∧
      hdrLen + unit.len = ok total ∧
      tx.Stack.prepare_tcp_eth tcp.fictionet_layer_tcpmemoryMemoryInst s.stack set.tcp.host =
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
      unfold tx.Stack.prepare_tcp_eth at ranPrepare
      obtain ⟨⟨found, next⟩, tcpOffer, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
      simp only [Std.uncurry_apply_pair] at ranPrepare
      cases found with
      | none => cases (Prod.mk.inj (Library.ok_inj ranPrepare)).1
      | some unit =>
        obtain ⟨answer, fastHeader, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
        cases answer with
        | Later =>
          iterate 2 obtain ⟨_, _, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
          cases (Prod.mk.inj (Library.ok_inj ranPrepare)).1
        | Never _ =>
          obtain ⟨_, _, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
          cases (Prod.mk.inj (Library.ok_inj ranPrepare)).1
        | Now header =>
          obtain ⟨⟨stLink, linkNext⟩, hSendTo, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
          simp only [Std.uncurry_apply_pair] at ranPrepare
          cases stLink with
          | Later =>
            obtain ⟨⟨_, _⟩, _, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
            simp only [Std.uncurry_apply_pair] at ranPrepare
            cases (Prod.mk.inj (Library.ok_inj ranPrepare)).1
          | Never _ =>
            iterate 2 obtain ⟨_, _, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
            cases (Prod.mk.inj (Library.ok_inj ranPrepare)).1
          | Now mac =>
            obtain ⟨hdrLen, hHdrLen, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
            obtain ⟨total, hTotal, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
            have hEmitEq :
                plan = ⟨hdrLen, total, if total < MIN_FRAME then MIN_FRAME else total,
                  mac, unit.requested, header.requested⟩ ∧
                staged = { s.stack with link := linkNext, turn := layer.Turn.First } ∧
                prepared = next := by
              by_cases hMin : total < MIN_FRAME
              · simp only [hMin, ↓reduceIte, ok.injEq, Prod.mk.injEq] at ranPrepare ⊢
                obtain ⟨hP, hS, hT⟩ := ranPrepare
                exact ⟨(tx.TcpEthStep.Emit.inj hP).symm, hS.symm, hT.symm⟩
              · simp only [hMin, ↓reduceIte, ok.injEq, Prod.mk.injEq] at ranPrepare ⊢
                obtain ⟨hP, hS, hT⟩ := ranPrepare
                exact ⟨(tx.TcpEthStep.Emit.inj hP).symm, hS.symm, hT.symm⟩
            obtain ⟨rfl, rfl, rfl⟩ := hEmitEq
            unfold iface.egress.InterfaceOf.send_tcp_eth at sentRun
            obtain ⟨⟨loan, lentBack⟩, hLent, sentRun⟩ := Library.bind_ok_inv sentRun
            simp only [Std.uncurry_apply_pair] at sentRun
            cases loan with
            | some _ =>
              obtain ⟨⟨_, _, _⟩, _, sentRun⟩ := Library.bind_ok_inv sentRun
              simp only [Std.uncurry_apply_pair] at sentRun
              obtain ⟨_, _, sentRun⟩ := Library.bind_ok_inv sentRun
              cases (Prod.mk.inj (Library.ok_inj sentRun)).1
            | none =>
              simp only [ok.injEq, Prod.mk.injEq] at sentRun
              obtain ⟨_, rfl, rfl, rfl⟩ := sentRun
              have hReceipt := transmit_receipt_of_lent hLent
              cases hReceipt with
              | @denied raw rawBack hTransmit hUnavailable =>
                obtain ⟨hFamily, hIpHeader⟩ := StackGlue.tx_ip_header_now_inv fastHeader
                have hIpLeast := (ip_ready_header_state hIpHeader).2
                have hEnabled := ip_ready_next_hop_enabled hFamily hIpHeader
                obtain ⟨linkLen, linkLeast, hPrepHdr, hLinkHdr, hLinkChange, hLinkFrame⟩ :=
                  link_send_to_now_inv hSendTo
                exact ⟨unit, header, mac, linkNext, linkLen, linkLeast, hdrLen, total, prepared,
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
    (tcp : sockets.TcpMemory TM TE B G C O)
    (s s' : iface.InterfaceOf R MB) (ts : time.Instant) (dev dev' : D)
    (set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr) : Prop
  | bareIp
      (hIsIp : isIp = true)
      (unit : layer.Header (IpSend U32 Unit))
      (header : layer.Header (Frame U32))
      (total : Usize)
      (prepared : fictionet_layer_tcp.Tcp TM B G C O)
      (lentBack : Option (Slice U8) → D)
      (raw : Option (Slice U8))
      (rawBack : Option (Slice U8) → D)
      (hPrepare : (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).prepare
        set.tcp.host s.stack.last_now = ok (some unit, prepared))
      (hTxIpHeader : tx.Stack.tx_ip_header { s.stack with turn := layer.Turn.First }
        unit.requested = ok (.Now header))
      (hFamily : Link.supports_family linkMem s.stack.link unit.requested.destination = ok true)
      (hIpHeader : (ipLayer R MB).header s.stack.ip unit.requested = ok (.Now header, s.stack.ip))
      (hIpLeast : header.least = 0#usize)
      (hEnabled : ¬ LinkEffect.v6DisabledHop s.stack.link header.requested.next_hop)
      (hTotal : header.len + unit.len = ok total)
      (hPrepareStep : tx.Stack.prepare_tcp_ip tcp.fictionet_layer_tcpmemoryMemoryInst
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
      TcpFullOps isIp driver tcp s s' ts dev dev' set set'
  | ethernet
      (hIsIp : isIp = false)
      (unit : layer.Header (IpSend U32 Unit))
      (header : layer.Header (Frame U32))
      (mac : Std.Array U8 6#usize)
      (linkNext : StackDriven.LinkState)
      (linkLen linkLeast hdrLen total : Usize)
      (prepared : fictionet_layer_tcp.Tcp TM B G C O)
      (lentBack : Option (Slice U8) → D)
      (raw : Option (Slice U8))
      (rawBack : Option (Slice U8) → D)
      (hPrepare : (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).prepare
        set.tcp.host s.stack.last_now = ok (some unit, prepared))
      (hTxIpHeader : tx.Stack.tx_ip_header { s.stack with turn := layer.Turn.First }
        unit.requested = ok (.Now header))
      (hFamily : Link.supports_family linkMem s.stack.link unit.requested.destination = ok true)
      (hIpHeader : (ipLayer R MB).header s.stack.ip unit.requested = ok (.Now header, s.stack.ip))
      (hIpLeast : header.least = 0#usize)
      (hEnabled : ¬ LinkEffect.v6DisabledHop s.stack.link header.requested.next_hop)
      (hSendTo : Link.send_to linkMem s.stack.link header.requested = ok (.Now mac, linkNext))
      (hPrepareHeader : Link.prepare_header linkMem s.stack.link header.requested =
        ok (.Now ⟨linkLen, mac, linkLeast⟩, linkNext))
      (hLinkHeader : linkTakes.LayerInst.header s.stack.link header.requested =
        ok (.Now ⟨linkLen, (), linkLeast⟩, linkNext))
      (hLinkChange : s.stack.link = linkNext ∨
        ∃ slot, LinkEffect.RememberNeighbourRun linkMem s.stack.link slot linkNext)
      (hLinkFrame : linkNext = { s.stack.link with neighbour_hint := linkNext.neighbour_hint })
      (hHdrLen : HEADER + header.len = ok hdrLen)
      (hTotal : hdrLen + unit.len = ok total)
      (hPrepareStep : tx.Stack.prepare_tcp_eth tcp.fictionet_layer_tcpmemoryMemoryInst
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
      TcpFullOps isIp driver tcp s s' ts dev dev' set set'

/-- Unified native operation decomposition for any `.Full` `InterfaceOf.tcp_step`
across Bare IP and Ethernet. -/
theorem tcp_step_full_operations (isIp : Bool) (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (step : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s ts dev set =
      ok (.Full, s', dev', set')) :
    TcpFullOps isIp driver tcp s s' ts dev dev' set set' := by
  cases isIp with
  | true =>
    obtain ⟨unit, header, total, prepared, lentBack, raw, rawBack,
      hPrepare, hTxIpHeader, hFamily, hIpHeader, hIpLeast, hEnabled, hTotal,
      hPrepareStep, hLent, hReceipt, hTransmit, hUnavailable, hBack, hDev,
      hOutcome, hTxTrace, hState, hSockets⟩ :=
      tcp_ip_step_full_operations driver tcp udp step
    exact .bareIp rfl unit header total prepared lentBack raw rawBack
      hPrepare hTxIpHeader hFamily hIpHeader hIpLeast hEnabled hTotal
      hPrepareStep hLent hReceipt hTransmit hUnavailable hBack hDev
      hOutcome hTxTrace hState hSockets
  | false =>
    obtain ⟨unit, header, mac, linkNext, linkLen, linkLeast, hdrLen, total, prepared,
      lentBack, raw, rawBack, hPrepare, hTxIpHeader, hFamily, hIpHeader, hIpLeast, hEnabled,
      hSendTo, hPrepareHeader, hLinkHeader, hLinkChange, hLinkFrame, hHdrLen, hTotal,
      hPrepareStep, hLent, hReceipt, hTransmit, hUnavailable, hBack, hDev,
      hOutcome, hTxTrace, hState, hSockets⟩ :=
      tcp_eth_step_full_operations driver tcp udp step
    exact .ethernet rfl unit header mac linkNext linkLen linkLeast hdrLen total prepared
      lentBack raw rawBack hPrepare hTxIpHeader hFamily hIpHeader hIpLeast hEnabled
      hSendTo hPrepareHeader hLinkHeader hLinkChange hLinkFrame hHdrLen hTotal
      hPrepareStep hLent hReceipt hTransmit hUnavailable hBack hDev
      hOutcome hTxTrace hState hSockets

/-- Joined network header for an extracted bare-IP `.Full` TCP offer on any
pending lower state `netPending`, using only the bare-IP Link medium and MTU
fit premises. -/
theorem tcp_ip_step_full_network_header
    {stack : Stack R MB} (netPending : layer.Pending (Frame U32))
    {request : IpSend U32 Unit} {header : layer.Header (Frame U32)}
    (hMed : stack.link.medium = .Ip)
    (hIpHeader : (ipLayer R MB).header stack.ip request = ok (.Now header, stack.ip))
    (hIpLeast : header.least = 0#usize)
    (hEnabled : ¬ LinkEffect.v6DisabledHop stack.link header.requested.next_hop)
    (hFits : ¬ header.requested.bytes > LinkEffect.sendMtu stack.link header.requested.next_hop) :
    (networkTakes R MB).LayerInst.header ⟨stack.link, stack.ip, netPending⟩ request =
      ok (.Now ⟨header.len, (), 0#usize⟩, ⟨stack.link, stack.ip, netPending⟩) := by
  have hNet := StackGlue.bare_network_header stack netPending request header
    hMed hIpHeader hEnabled hFits
  simpa only [hIpLeast] using hNet

/-- Joined network header for an extracted Ethernet `.Full` TCP offer on any
pending lower state `netPending`, recovering `HEADER` and `MIN_FRAME` under
`stack.link.medium = .Ethernet`. -/
theorem tcp_eth_step_full_network_header
    {stack : Stack R MB} {linkNext : StackDriven.LinkState}
    (netPending : layer.Pending (Frame U32))
    {request : IpSend U32 Unit} {header : layer.Header (Frame U32)}
    {mac : Std.Array U8 6#usize} {linkLen linkLeast hdrLen : Usize}
    (hMed : stack.link.medium = .Ethernet)
    (hIpHeader : (ipLayer R MB).header stack.ip request = ok (.Now header, stack.ip))
    (hIpLeast : header.least = 0#usize)
    (hPrepareHeader : Link.prepare_header linkMem stack.link header.requested =
      ok (.Now ⟨linkLen, mac, linkLeast⟩, linkNext))
    (hHdrLen : HEADER + header.len = ok hdrLen) :
    linkLen = HEADER ∧
    linkLeast = MIN_FRAME ∧
    (networkTakes R MB).LayerInst.header ⟨stack.link, stack.ip, netPending⟩ request =
      ok (.Now ⟨hdrLen, (), MIN_FRAME⟩, ⟨linkNext, stack.ip, netPending⟩) := by
  have hEth := link_prepare_header_ethernet_now hMed hPrepareHeader
  cases hEth
  have hLinkHdr :=
    (LinkEffect.send_to_header_now linkMem stack.link linkNext header.requested
      HEADER MIN_FRAME mac hPrepareHeader).2
  refine ⟨rfl, rfl, ?_⟩
  change layer.Chain.Insts.Fictionet_coreLayerLayer.header (ipTakes R MB) (ipLayer R MB)
    linkTakes linkTold (ipLearns R MB) ⟨stack.link, stack.ip, netPending⟩ request = _
  unfold layer.Chain.Insts.Fictionet_coreLayerLayer.header layer.header_through
  rw [hIpHeader, bind_ok]
  simp only [hLinkHdr, hIpLeast, header_add_zero, hHdrLen, not_min_frame_lt_header,
    ↓reduceIte, bind_ok, Std.uncurry_apply_pair]

/-- Concise both-media framing and zero-send device trace corollary for any
`.Full` `InterfaceOf.tcp_step`. -/
theorem tcp_step_full_frame_and_tx_trace (isIp : Bool) (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (step : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s ts dev set =
      ok (.Full, s', dev', set')) :
    ∃ (reqLen : Usize) (lentBack : Option (Slice U8) → D)
      (raw : Option (Slice U8)) (rawBack : Option (Slice U8) → D)
      (prepared : fictionet_layer_tcp.Tcp TM B G C O),
      iface.egress.lent driver dev ts reqLen = ok (none, lentBack) ∧
      TransmitReceipt driver dev ts reqLen none lentBack ∧
      driver.transmit dev ts reqLen = ok (raw, rawBack) ∧
      (raw = none ∨ ∃ buf, raw = some buf ∧ buf.len < reqLen) ∧
      lentBack = (fun _ => rawBack raw) ∧
      dev' = rawBack raw ∧
      LowerDeviceOutcome driver ts dev .Full none dev' ∧
      TxDeviceTrace driver ts dev [] dev' ∧
      s'.now = s.now ∧
      s'.cx = s.cx ∧
      s'.changed = s.changed ∧
      s'.stack.last_now = s.stack.last_now ∧
      s'.stack.ip = s.stack.ip ∧
      s'.stack.link_due = s.stack.link_due ∧
      s'.stack.turn = layer.Turn.First ∧
      s'.stack.link = { s.stack.link with neighbour_hint := s'.stack.link.neighbour_hint } ∧
      (isIp = true → s'.stack.link = s.stack.link) ∧
      set' = { set with tcp := { set.tcp with host := prepared } } := by
  cases tcp_step_full_operations isIp driver tcp udp step with
  | bareIp _ _ _ total prepared lentBack raw rawBack _ _ _ _ _ _ _ _
      hLent hReceipt hTransmit hUnavailable hBack hDev hOutcome hTxTrace hState hSockets =>
    subst hState
    exact ⟨total, lentBack, raw, rawBack, prepared,
      hLent, hReceipt, hTransmit, hUnavailable, hBack, hDev, hOutcome, hTxTrace,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, (fun _ => rfl), hSockets⟩
  | ethernet hIsIp _ _ _ linkNext _ _ _ total prepared lentBack raw rawBack _ _ _ _ _ _
      _ _ _ _ hLinkFrame _ _ _ hLent hReceipt hTransmit hUnavailable hBack hDev hOutcome
      hTxTrace hState hSockets =>
    subst hState
    exact ⟨if total < MIN_FRAME then MIN_FRAME else total, lentBack, raw, rawBack, prepared,
      hLent, hReceipt, hTransmit, hUnavailable, hBack, hDev, hOutcome, hTxTrace,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, hLinkFrame, (fun h => by cases hIsIp.symm.trans h),
      hSockets⟩

end TcpFullOperations

#print axioms tcp_ip_step_full_operations
#print axioms tcp_eth_step_full_operations
#print axioms tcp_step_full_operations
#print axioms tcp_ip_step_full_network_header
#print axioms tcp_eth_step_full_network_header
#print axioms tcp_step_full_frame_and_tx_trace

end StackGlue.Poll
