import LinkLayer.Top.SendTo
import StackProofs.Top.Glue.PollUdpSentOperationLeaves
import StackProofs.Top.Glue.PollLowerMatch
import StackProofs.Top.Glue.PollTxTrace
import StackProofs.Top.Glue.PollLowerStepReplay
import StackProofs.Top.Glue.BareNetwork
import StackProofs.Top.Glue.PollIpHeader
import StackProofs.Top.Glue.PollUdpStepDecision
import LinkLayer.Effect.Header
import UdpLayer.Top.Returns

/-! Exact native operation extraction for `InterfaceOf.udp_step` returning `.Full`
on both Bare IP (`isIp = true`) and Ethernet (`isIp = false`), derived directly
from the actual `.Full` branch result with zero extra same-tick lower prepare or
quiet premise.

Exposes the UDP `prepare` offer and pending writeback, ready IP and Link choices
and native plan (`tx.IpPlan` / `tx.EthPlan`), exact requested grant length
(`total` / `frameLen`), both `lent` denials (absent `none` and short original
grant), original buffer return (`dev' = rawBack raw`), absence of `driver.send`
(`TxDeviceTrace driver ts dev [] dev'`), `TransmitReceipt` / `LowerDeviceOutcome`,
post-device/stack/socket writebacks, joined `networkTakes` header adapters under
explicit medium premises, and Ethernet bootstrap-broadcast Link preservation. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_link
open _root_.Ip.Calls (IpMemory)
open fictionet_interface_datagrams (IpSend)
open fictionet_interface_packets (Frame)
open StackDriven.Prepare (ipLayer ipTakes ipLearns linkTold networkTakes)
open StackEffect.Tx (ipMem)
open StackGlue (udpLayer)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

section UdpFullOperations

variable {im : IpMemory}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

private abbrev UdpFullSockets (TM UM TE UE B G C O U P Rows Addr : Type) :=
  sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-! ## Section 1: Pending UDP prepare framing and native denial / Link helpers -/

private theorem lent_none_extract
    {driver : device.Device D} {dev : D} {ts : time.Instant} {reqLen : Usize}
    {lentBack : Option (Slice U8) → D}
    (hLent : iface.egress.lent driver dev ts reqLen = ok (none, lentBack)) :
    ∃ (raw : Option (Slice U8)) (rawBack : Option (Slice U8) → D),
      TransmitReceipt driver dev ts reqLen none lentBack ∧
      driver.transmit dev ts reqLen = ok (raw, rawBack) ∧
      (raw = none ∨ ∃ buf, raw = some buf ∧ buf.len < reqLen) ∧
      lentBack = (fun _ => rawBack raw) ∧
      TxDeviceTrace driver ts dev [] (lentBack none) ∧
      LowerDeviceOutcome driver ts dev .Full none (lentBack none) := by
  have hRec := transmit_receipt_of_lent hLent
  cases hRec with
  | denied transmit unavailable =>
    exact ⟨_, _, .denied transmit unavailable, transmit, unavailable, rfl,
      .denied transmit unavailable (.nil _), .denied transmit unavailable⟩

/-! ## Section 2: Bare IP and Ethernet exact `.Full` operation extractions -/

/-- Exact operation extraction for a native Bare IP `InterfaceOf.udp_step`
returning `.Full` (zero extra same-tick lower prepare, quiet, or
`DeviceTransmitExact` premise). -/
theorem udp_ip_step_full_operations
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : ifaceOn! lm im} {ts : time.Instant} {dev dev' : D}
    {set set' : UdpFullSockets TM UM TE UE B G C O U P Rows Addr}
    (step : iface.egress.InterfaceOf.udp_step true lm.mem im.mem driver tcp udp s ts dev set =
      ok (.Full, s', dev', set')) :
    ∃ (unit : layer.Header (IpSend U32 Unit))
      (header : layer.Header (Frame U32))
      (total : Usize)
      (prepared : fictionet_layer_udp.Udp UM U P Rows Addr)
      (lentBack : Option (Slice U8) → D)
      (raw : Option (Slice U8))
      (rawBack : Option (Slice U8) → D),
      let staged := { s.stack with turn := layer.Turn.Second }
      let plan : tx.IpPlan := ⟨header.len, total, unit.requested⟩
      (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).prepare
        set.udp.udp s.stack.last_now = ok (some unit, prepared) ∧
      unit.least = 0#usize ∧
      tx.Stack.tx_ip_header lm.mem im.mem staged unit.requested = ok (.Now header) ∧
      Link.supports_family lm.mem s.stack.link unit.requested.destination = ok true ∧
      (ipLayer im).header s.stack.ip unit.requested = ok (.Now header, s.stack.ip) ∧
      header.least = 0#usize ∧
      ¬ LinkEffect.v6DisabledHop s.stack.link header.requested.next_hop ∧
      header.len + unit.len = ok total ∧
      tx.Stack.prepare_udp_ip lm.mem im.mem udp.fictionet_layer_udpmemoryMemoryInst s.stack set.udp.udp =
        ok (.Emit plan, staged, prepared) ∧
      iface.egress.lent driver dev ts total = ok (none, lentBack) ∧
      TransmitReceipt driver dev ts total none lentBack ∧
      driver.transmit dev ts total = ok (raw, rawBack) ∧
      (raw = none ∨ ∃ buf, raw = some buf ∧ buf.len < total) ∧
      lentBack = (fun _ => rawBack raw) ∧
      dev' = rawBack raw ∧
      TxDeviceTrace driver ts dev [] dev' ∧
      LowerDeviceOutcome driver ts dev .Full none dev' ∧
      s' = { s with stack := staged } ∧
      set' = { set with udp := { set.udp with udp := prepared } } := by
  unfold iface.egress.InterfaceOf.udp_step at step
  simp only [↓reduceIte] at step
  obtain ⟨⟨offer, staged, prepared⟩, ranPrepare, step⟩ := Library.bind_ok_inv step
  simp only [uncurry_apply_pair] at step
  cases offer with
  | None | Retry => cases (Prod.mk.inj (Library.ok_inj step)).1
  | Emit plan =>
    obtain ⟨⟨sent, s1, set1, dev1⟩, sendRun, step⟩ := Library.bind_ok_inv step
    simp only [uncurry_apply_pair] at step
    cases sent with
    | true =>
      simp only [↓reduceIte] at step
      cases (Prod.mk.inj (Library.ok_inj step)).1
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at step
      obtain ⟨-, rfl, rfl, rfl⟩ := step
      have hPrepSave := ranPrepare
      unfold tx.Stack.prepare_udp_ip at ranPrepare
      obtain ⟨⟨found, next⟩, udpOffer, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
      simp only [uncurry_apply_pair] at ranPrepare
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
          obtain ⟨total, size, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
          simp only [ok.injEq, Prod.mk.injEq] at ranPrepare
          obtain ⟨planEq, rfl, rfl⟩ := ranPrepare
          cases planEq
          unfold iface.egress.InterfaceOf.send_udp_ip at sendRun
          obtain ⟨⟨loan, lentBack⟩, lent, sendRun⟩ := Library.bind_ok_inv sendRun
          simp only [uncurry_apply_pair] at sendRun
          cases loan with
          | some grant =>
            obtain ⟨⟨_, _, _⟩, _, sendRun⟩ := Library.bind_ok_inv sendRun
            simp only [uncurry_apply_pair] at sendRun
            obtain ⟨_, _, sendRun⟩ := Library.bind_ok_inv sendRun
            cases (Prod.mk.inj (Library.ok_inj sendRun)).1
          | none =>
            simp only [ok.injEq, Prod.mk.injEq] at sendRun
            obtain ⟨-, rfl, rfl, rfl⟩ := sendRun
            have hUdpLeast := UdpLayerTop.udp_prepare_least udpOffer
            obtain ⟨hCarried, hIpHdr⟩ := StackGlue.tx_ip_header_now_inv fastHeader
            have hLeast := (ip_ready_header_state hIpHdr).2
            have hEnabled := ip_ready_next_hop_enabled hCarried hIpHdr
            obtain ⟨raw, rawBack, hRec, hTx, hUnavail, hBackEq, hTrace, hOut⟩ :=
              lent_none_extract lent
            have hDevEq : lentBack none = rawBack raw := congrFun hBackEq none
            refine ⟨unit, header, total, next, lentBack, raw, rawBack,
              udpOffer, hUdpLeast, fastHeader, hCarried, hIpHdr, hLeast, hEnabled,
              size, hPrepSave, lent, hRec, hTx, hUnavail, hBackEq, hDevEq,
              hTrace, hOut, rfl, rfl⟩

/-- Exact operation extraction for a native Ethernet `InterfaceOf.udp_step`
returning `.Full` (zero extra same-tick lower prepare, quiet, Link medium, or
`DeviceTransmitExact` premise). Captures `prepare_udp_eth_unit`'s direct
`(ipLayer im).header` call followed by `Link.send_to`. -/
theorem udp_eth_step_full_operations
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : ifaceOn! lm im} {ts : time.Instant} {dev dev' : D}
    {set set' : UdpFullSockets TM UM TE UE B G C O U P Rows Addr}
    (step : iface.egress.InterfaceOf.udp_step false lm.mem im.mem driver tcp udp s ts dev set =
      ok (.Full, s', dev', set')) :
    ∃ (unit : layer.Header (IpSend U32 Unit))
      (header : layer.Header (Frame U32))
      (mac : Std.Array U8 6#usize)
      (linkNext : lm.State)
      (hdrLen total : Usize)
      (prepared : fictionet_layer_udp.Udp UM U P Rows Addr)
      (lentBack : Option (Slice U8) → D)
      (raw : Option (Slice U8))
      (rawBack : Option (Slice U8) → D)
      (linkLen linkLeast : Usize),
      let frameLen := if total < MIN_FRAME then MIN_FRAME else total
      let staged := { s.stack with link := linkNext, turn := layer.Turn.Second }
      let plan : tx.EthPlan := ⟨hdrLen, total, frameLen, mac, unit.requested, header.requested⟩
      (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).prepare
        set.udp.udp s.stack.last_now = ok (some unit, prepared) ∧
      unit.least = 0#usize ∧
      (ipLayer im).header s.stack.ip unit.requested = ok (.Now header, s.stack.ip) ∧
      header.least = 0#usize ∧
      Link.send_to lm.mem s.stack.link header.requested = ok (.Now mac, linkNext) ∧
      Link.prepare_header lm.mem s.stack.link header.requested =
        ok (.Now ⟨linkLen, mac, linkLeast⟩, linkNext) ∧
      lm.takes.LayerInst.header s.stack.link header.requested =
        ok (.Now ⟨linkLen, (), linkLeast⟩, linkNext) ∧
      (s.stack.link = linkNext ∨ ∃ slot, LinkEffect.RememberNeighbourRun lm.mem s.stack.link slot linkNext) ∧
      HEADER + header.len = ok hdrLen ∧
      hdrLen + unit.len = ok total ∧
      tx.Stack.prepare_udp_eth lm.mem im.mem udp.fictionet_layer_udpmemoryMemoryInst s.stack set.udp.udp =
        ok (.Emit plan, staged, prepared) ∧
      iface.egress.lent driver dev ts frameLen = ok (none, lentBack) ∧
      TransmitReceipt driver dev ts frameLen none lentBack ∧
      driver.transmit dev ts frameLen = ok (raw, rawBack) ∧
      (raw = none ∨ ∃ buf, raw = some buf ∧ buf.len < frameLen) ∧
      lentBack = (fun _ => rawBack raw) ∧
      dev' = rawBack raw ∧
      TxDeviceTrace driver ts dev [] dev' ∧
      LowerDeviceOutcome driver ts dev .Full none dev' ∧
      s' = { s with stack := staged } ∧
      set' = { set with udp := { set.udp with udp := prepared } } := by
  unfold iface.egress.InterfaceOf.udp_step at step
  simp only [Bool.false_eq_true, ↓reduceIte] at step
  obtain ⟨⟨offer, staged, prepared⟩, ranPrepare, step⟩ := Library.bind_ok_inv step
  simp only [uncurry_apply_pair] at step
  cases offer with
  | None | Retry => cases (Prod.mk.inj (Library.ok_inj step)).1
  | Emit plan =>
    obtain ⟨⟨sent, s1, set1, dev1⟩, sendRun, step⟩ := Library.bind_ok_inv step
    simp only [uncurry_apply_pair] at step
    cases sent with
    | true =>
      simp only [↓reduceIte] at step
      cases (Prod.mk.inj (Library.ok_inj step)).1
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at step
      obtain ⟨-, rfl, rfl, rfl⟩ := step
      have hPrepSave := ranPrepare
      unfold tx.Stack.prepare_udp_eth at ranPrepare
      obtain ⟨⟨found, next⟩, udpOffer, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
      simp only [uncurry_apply_pair] at ranPrepare
      cases found with
      | none => cases (Prod.mk.inj (Library.ok_inj ranPrepare)).1
      | some unit =>
        unfold tx.Stack.prepare_udp_eth_unit at ranPrepare
        obtain ⟨⟨ipAns, ip1⟩, ipHdrRun, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
        simp only [uncurry_apply_pair] at ranPrepare
        have hIpEq : ip1 = s.stack.ip := ip_header_eq_self ipHdrRun
        subst hIpEq
        cases ipAns with
        | Later =>
          iterate 2 obtain ⟨_, _, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
          cases (Prod.mk.inj (Library.ok_inj ranPrepare)).1
        | Never _ =>
          obtain ⟨_, _, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
          cases (Prod.mk.inj (Library.ok_inj ranPrepare)).1
        | Now header =>
          obtain ⟨⟨stLink, linkNext⟩, sendToRun, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
          simp only [uncurry_apply_pair] at ranPrepare
          cases stLink with
          | Later =>
            obtain ⟨⟨_, _⟩, _, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
            simp only [uncurry_apply_pair] at ranPrepare
            cases (Prod.mk.inj (Library.ok_inj ranPrepare)).1
          | Never _ =>
            iterate 2 obtain ⟨_, _, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
            cases (Prod.mk.inj (Library.ok_inj ranPrepare)).1
          | Now mac =>
            obtain ⟨hdrLen, hHdrSum, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
            obtain ⟨total, hTotSum, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
            let frameLen := if total < MIN_FRAME then MIN_FRAME else total
            have hPlanAndStaged :
                plan = ⟨hdrLen, total, frameLen, mac, unit.requested, header.requested⟩ ∧
                staged = { s.stack with link := linkNext, turn := layer.Turn.Second } ∧
                prepared = next := by
              by_cases hPad : total < MIN_FRAME
              · simp only [hPad, ↓reduceIte, ok.injEq, Prod.mk.injEq] at ranPrepare
                obtain ⟨hP, hS, hU⟩ := ranPrepare
                cases hP
                exact ⟨by simp only [frameLen, hPad, ↓reduceIte], hS.symm, hU.symm⟩
              · simp only [hPad, ↓reduceIte, ok.injEq, Prod.mk.injEq] at ranPrepare
                obtain ⟨hP, hS, hU⟩ := ranPrepare
                cases hP
                exact ⟨by simp only [frameLen, hPad, ↓reduceIte], hS.symm, hU.symm⟩
            obtain ⟨rfl, rfl, rfl⟩ := hPlanAndStaged
            unfold iface.egress.InterfaceOf.send_udp_eth at sendRun
            obtain ⟨⟨loan, lentBack⟩, lent, sendRun⟩ := Library.bind_ok_inv sendRun
            simp only [uncurry_apply_pair] at sendRun
            cases loan with
            | some grant =>
              obtain ⟨⟨_, _, _⟩, _, sendRun⟩ := Library.bind_ok_inv sendRun
              simp only [uncurry_apply_pair] at sendRun
              obtain ⟨_, _, sendRun⟩ := Library.bind_ok_inv sendRun
              cases (Prod.mk.inj (Library.ok_inj sendRun)).1
            | none =>
              simp only [ok.injEq, Prod.mk.injEq] at sendRun
              obtain ⟨-, rfl, rfl, rfl⟩ := sendRun
              have hUdpLeast := UdpLayerTop.udp_prepare_least udpOffer
              have hLeast := (ip_ready_header_state ipHdrRun).2
              obtain ⟨linkLen, linkLeast, hPrepHdr, hLinkHdr⟩ := LinkLayerTop.send_to_prepared sendToRun
              have hLinkFrame := LinkEffect.prepare_header_frame lm.mem _ _ _ _ hPrepHdr
              obtain ⟨raw, rawBack, hRec, hTx, hUnavail, hBackEq, hTrace, hOut⟩ :=
                lent_none_extract lent
              have hDevEq : lentBack none = rawBack raw := congrFun hBackEq none
              refine ⟨unit, header, mac, linkNext, hdrLen, total, prepared, lentBack, raw, rawBack,
                linkLen, linkLeast, udpOffer, hUdpLeast, ipHdrRun, hLeast, sendToRun, hPrepHdr,
                hLinkHdr, hLinkFrame, hHdrSum, hTotSum, hPrepSave, lent, hRec, hTx, hUnavail,
                hBackEq, hDevEq, hTrace, hOut, rfl, rfl⟩

/-! ## Section 3: Unified `UdpFullOps`, network-header adapters, bootstrap, and framing -/

/-- Exact native operation record for a `.Full` `InterfaceOf.udp_step`,
indexed by `isIp : Bool` with zero extra same-tick lower prepare or quiet premise. -/
inductive UdpFullOps
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp : Bool) (s s' : ifaceOn! lm im) (ts : time.Instant) (dev dev' : D)
    (set set' : UdpFullSockets TM UM TE UE B G C O U P Rows Addr) : Prop where
  | bareIp
      (hIsIp : isIp = true)
      (unit : layer.Header (IpSend U32 Unit))
      (header : layer.Header (Frame U32))
      (total : Usize)
      (prepared : fictionet_layer_udp.Udp UM U P Rows Addr)
      (lentBack : Option (Slice U8) → D)
      (raw : Option (Slice U8))
      (rawBack : Option (Slice U8) → D)
      (udpOffer : (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).prepare
        set.udp.udp s.stack.last_now = ok (some unit, prepared))
      (unitLeast : unit.least = 0#usize)
      (fastHeader : tx.Stack.tx_ip_header lm.mem im.mem { s.stack with turn := layer.Turn.Second }
        unit.requested = ok (.Now header))
      (carried : Link.supports_family lm.mem s.stack.link unit.requested.destination = ok true)
      (ipHeader : (ipLayer im).header s.stack.ip unit.requested = ok (.Now header, s.stack.ip))
      (ipLeast : header.least = 0#usize)
      (enabled : ¬ LinkEffect.v6DisabledHop s.stack.link header.requested.next_hop)
      (totalSum : header.len + unit.len = ok total)
      (nativePrep : tx.Stack.prepare_udp_ip lm.mem im.mem udp.fictionet_layer_udpmemoryMemoryInst s.stack set.udp.udp =
        ok (.Emit ⟨header.len, total, unit.requested⟩, { s.stack with turn := layer.Turn.Second }, prepared))
      (lent : iface.egress.lent driver dev ts total = ok (none, lentBack))
      (receipt : TransmitReceipt driver dev ts total none lentBack)
      (transmit : driver.transmit dev ts total = ok (raw, rawBack))
      (unavailable : raw = none ∨ ∃ buf, raw = some buf ∧ buf.len < total)
      (lentBackEq : lentBack = (fun _ => rawBack raw))
      (devWrite : dev' = rawBack raw)
      (txTrace : TxDeviceTrace driver ts dev [] dev')
      (outcome : LowerDeviceOutcome driver ts dev .Full none dev')
      (stateWrite : s' = { s with stack := { s.stack with turn := layer.Turn.Second } })
      (socketsWrite : set' = { set with udp := { set.udp with udp := prepared } }) :
      UdpFullOps driver tcp udp isIp s s' ts dev dev' set set'
  | ethernet
      (hIsIp : isIp = false)
      (unit : layer.Header (IpSend U32 Unit))
      (header : layer.Header (Frame U32))
      (mac : Std.Array U8 6#usize)
      (linkNext : lm.State)
      (hdrLen total : Usize)
      (prepared : fictionet_layer_udp.Udp UM U P Rows Addr)
      (lentBack : Option (Slice U8) → D)
      (raw : Option (Slice U8))
      (rawBack : Option (Slice U8) → D)
      (linkLen linkLeast : Usize)
      (udpOffer : (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).prepare
        set.udp.udp s.stack.last_now = ok (some unit, prepared))
      (unitLeast : unit.least = 0#usize)
      (ipHeader : (ipLayer im).header s.stack.ip unit.requested = ok (.Now header, s.stack.ip))
      (ipLeast : header.least = 0#usize)
      (sendTo : Link.send_to lm.mem s.stack.link header.requested = ok (.Now mac, linkNext))
      (linkPrepHdr : Link.prepare_header lm.mem s.stack.link header.requested =
        ok (.Now ⟨linkLen, mac, linkLeast⟩, linkNext))
      (linkHeader : lm.takes.LayerInst.header s.stack.link header.requested =
        ok (.Now ⟨linkLen, (), linkLeast⟩, linkNext))
      (linkFrame : s.stack.link = linkNext ∨
        ∃ slot, LinkEffect.RememberNeighbourRun lm.mem s.stack.link slot linkNext)
      (hdrSum : HEADER + header.len = ok hdrLen)
      (totalSum : hdrLen + unit.len = ok total)
      (nativePrep : tx.Stack.prepare_udp_eth lm.mem im.mem udp.fictionet_layer_udpmemoryMemoryInst s.stack set.udp.udp =
        ok (.Emit ⟨hdrLen, total, (if total < MIN_FRAME then MIN_FRAME else total), mac,
          unit.requested, header.requested⟩,
          { s.stack with link := linkNext, turn := layer.Turn.Second }, prepared))
      (lent : iface.egress.lent driver dev ts (if total < MIN_FRAME then MIN_FRAME else total) =
        ok (none, lentBack))
      (receipt : TransmitReceipt driver dev ts (if total < MIN_FRAME then MIN_FRAME else total)
        none lentBack)
      (transmit : driver.transmit dev ts (if total < MIN_FRAME then MIN_FRAME else total) =
        ok (raw, rawBack))
      (unavailable : raw = none ∨
        ∃ buf, raw = some buf ∧ buf.len < (if total < MIN_FRAME then MIN_FRAME else total))
      (lentBackEq : lentBack = (fun _ => rawBack raw))
      (devWrite : dev' = rawBack raw)
      (txTrace : TxDeviceTrace driver ts dev [] dev')
      (outcome : LowerDeviceOutcome driver ts dev .Full none dev')
      (stateWrite : s' = { s with stack := { s.stack with link := linkNext, turn := layer.Turn.Second } })
      (socketsWrite : set' = { set with udp := { set.udp with udp := prepared } }) :
      UdpFullOps driver tcp udp isIp s s' ts dev dev' set set'

/-- Unified extraction of `UdpFullOps` from any native `InterfaceOf.udp_step`
returning `.Full` across both media. -/
theorem udp_step_full_operations
    (isIp : Bool) (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : ifaceOn! lm im} {ts : time.Instant} {dev dev' : D}
    {set set' : UdpFullSockets TM UM TE UE B G C O U P Rows Addr}
    (step : iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem driver tcp udp s ts dev set =
      ok (.Full, s', dev', set')) :
    UdpFullOps driver tcp udp isIp s s' ts dev dev' set set' := by
  cases isIp with
  | true =>
    obtain ⟨unit, header, total, prepared, lentBack, raw, rawBack,
      udpOffer, unitLeast, fastHeader, carried, ipHeader, ipLeast, enabled, totalSum,
      nativePrep, lent, receipt, transmit, unavailable, lentBackEq, devWrite, txTrace,
      outcome, stateWrite, socketsWrite⟩ :=
      udp_ip_step_full_operations driver tcp udp step
    exact .bareIp rfl unit header total prepared lentBack raw rawBack
      udpOffer unitLeast fastHeader carried ipHeader ipLeast enabled totalSum
      nativePrep lent receipt transmit unavailable lentBackEq devWrite txTrace
      outcome stateWrite socketsWrite
  | false =>
    obtain ⟨unit, header, mac, linkNext, hdrLen, total, prepared, lentBack, raw, rawBack,
      linkLen, linkLeast, udpOffer, unitLeast, ipHeader, ipLeast, sendTo, linkPrepHdr,
      linkHeader, linkFrame, hdrSum, totalSum, nativePrep, lent, receipt, transmit,
      unavailable, lentBackEq, devWrite, txTrace, outcome, stateWrite, socketsWrite⟩ :=
      udp_eth_step_full_operations driver tcp udp step
    exact .ethernet rfl unit header mac linkNext hdrLen total prepared lentBack raw rawBack
      linkLen linkLeast udpOffer unitLeast ipHeader ipLeast sendTo linkPrepHdr
      linkHeader linkFrame hdrSum totalSum nativePrep lent receipt transmit
      unavailable lentBackEq devWrite txTrace outcome stateWrite socketsWrite

/-- Joined `networkTakes` header adapter for a Bare IP UDP `.Full` step under
`s.stack.link.medium = .Ip` and MTU fit, holding for arbitrary `netPending`
(preserving any retained IP work with zero lower-prepare or quiet premise). -/
theorem udp_ip_step_full_network_header
    {s : ifaceOn! lm im}
    {unit : layer.Header (IpSend U32 Unit)}
    {header : layer.Header (Frame U32)}
    (netPending : layer.Pending (Frame U32))
    (medium : s.stack.link.medium = .Ip)
    (ipHeader : (ipLayer im).header s.stack.ip unit.requested = ok (.Now header, s.stack.ip))
    (ipLeast : header.least = 0#usize)
    (enabled : ¬ LinkEffect.v6DisabledHop s.stack.link header.requested.next_hop)
    (fits : ¬ header.requested.bytes > LinkEffect.sendMtu s.stack.link header.requested.next_hop) :
    (networkTakes lm im).LayerInst.header ⟨s.stack.link, s.stack.ip, netPending⟩ unit.requested =
      ok (.Now ⟨header.len, (), 0#usize⟩, ⟨s.stack.link, s.stack.ip, netPending⟩) := by
  have hNet := StackGlue.bare_network_header s.stack netPending unit.requested header
    medium ipHeader enabled fits
  rwa [ipLeast] at hNet

/-- Joined `networkTakes` header adapter for an Ethernet UDP `.Full` step under
`s.stack.link.medium = .Ethernet`, fixing `linkLen = HEADER`, `linkLeast = MIN_FRAME`,
and the joined `networkTakes` header for arbitrary `netPending` (preserving any
retained IP work with zero lower-prepare or quiet premise). -/
theorem udp_eth_step_full_network_header
    {s : ifaceOn! lm im}
    {unit : layer.Header (IpSend U32 Unit)}
    {header : layer.Header (Frame U32)}
    {mac : Std.Array U8 6#usize}
    {linkNext : lm.State}
    {hdrLen linkLen linkLeast : Usize}
    (netPending : layer.Pending (Frame U32))
    (medium : s.stack.link.medium = .Ethernet)
    (ipHeader : (ipLayer im).header s.stack.ip unit.requested = ok (.Now header, s.stack.ip))
    (ipLeast : header.least = 0#usize)
    (linkPrepHdr : Link.prepare_header lm.mem s.stack.link header.requested =
      ok (.Now ⟨linkLen, mac, linkLeast⟩, linkNext))
    (hdrSum : HEADER + header.len = ok hdrLen) :
    linkLen = HEADER ∧ linkLeast = MIN_FRAME ∧
    (networkTakes lm im).LayerInst.header ⟨s.stack.link, s.stack.ip, netPending⟩ unit.requested =
      ok (.Now ⟨hdrLen, (), MIN_FRAME⟩, ⟨linkNext, s.stack.ip, netPending⟩) := by
  have hSize := udp_ethernet_link_offer_size medium linkPrepHdr
  have hLenEq : linkLen = HEADER := congrArg layer.Header.len hSize
  have hLeastEq : linkLeast = MIN_FRAME := congrArg layer.Header.least hSize
  subst hLenEq; subst hLeastEq
  have hLinkHdr := (LinkEffect.send_to_header_now lm.mem s.stack.link linkNext
    header.requested HEADER MIN_FRAME mac linkPrepHdr).2
  have hZero : (0#usize : Usize).val = 0 := rfl
  have hNoPad : HEADER + 0#usize = ok HEADER := by
    obtain ⟨sum, added, len⟩ := Library.ok_of_spec
      (Usize.add_spec (x := HEADER) (y := 0#usize) (by rw [hZero, Nat.add_zero]; unfold HEADER; scalar_tac))
    rw [added, show sum = HEADER from UScalar.eq_of_val_eq (len.trans (Nat.add_zero _))]
  have hMinFits : ¬ MIN_FRAME < HEADER := by rw [MIN_FRAME, HEADER]; decide
  refine ⟨rfl, rfl, ?_⟩
  change layer.Chain.Insts.Fictionet_coreLayerLayer.header (ipTakes im) (ipLayer im)
    lm.takes linkTold (ipLearns im) ⟨s.stack.link, s.stack.ip, netPending⟩ unit.requested = _
  unfold layer.Chain.Insts.Fictionet_coreLayerLayer.header layer.header_through
  rw [ipHeader, bind_ok]
  simp only [uncurry_apply_pair, hLinkHdr, bind_ok, ipLeast, hNoPad, hdrSum, hMinFits, ↓reduceIte]

end UdpFullOperations

#print axioms udp_ip_step_full_operations
#print axioms udp_eth_step_full_operations
#print axioms udp_step_full_operations
#print axioms udp_ip_step_full_network_header
#print axioms udp_eth_step_full_network_header
end StackGlue.Poll
