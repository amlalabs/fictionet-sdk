import StackProofs.Top.Glue.PollEgressState
import StackProofs.Top.Glue.PollTransportChoice
import StackProofs.Top.Glue.PollEntryLiveSocket
import StackProofs.Top.Glue.PollEgressTx
import StackProofs.Lemmas.IpLessons
import RfcFormIpReading

/-! Exact native `InterfaceOf.lower_step` replay into `LowerCall` +
`RelatedByRows`, ruling out `Retry`, exposing the exact byte-size and layer
readiness laws, and directly feeding `egressHistorySpec_of_socket_replay`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_link
open StackDriven.Prepare (chainPrepare ifacePrepare ifaceEmit ipLayer ipTakes linkTakes)
open StackEffect.Tx (linkMem)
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
local notation "TcpRows" => tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "UdpRows" => udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst
local notation "TcpState" => fictionet_layer_tcp.Tcp TM B G C O

/-! ## Section 1: Exposed byte-size and layer readiness laws -/

/-- The `Device::transmit` byte-size contract (`stack/src/device.rs:51`): every
adequate transmit grant has the exact requested length `len` (while short loans
are defensively denied as `.Full` without emitting). -/
def DeviceTransmitExact (driver : device.Device D) (dev : D) (now : time.Instant) : Prop :=
  ∀ {len : Usize} {buf : Slice U8} {back},
    driver.transmit dev now len = ok (some buf, back) → len ≤ buf.len → buf.len = len

/-- `ExactTxGrant` implies `DeviceTransmitExact` at every device state. -/
theorem deviceTransmitExact_of_exactTxGrant (dev : D) (h : ExactTxGrant driver now) :
    DeviceTransmitExact driver dev now :=
  fun transmit enough => h dev _ _ _ transmit enough

/-- Every `.Now` answer of Link's `header` adds at most `HEADER` (`14`) octets
(`0` on bare IP, `14` on Ethernet), unconditionally for every `device_mtu`. -/
theorem link_header_len_le_header {link headed : StackDriven.LinkState}
    {frame : fictionet_interface_packets.Frame U32}
    {offer : layer.Header fictionet_interface_frames.Device}
    (h : linkTakes.LayerInst.header link frame = ok (.Now offer, headed)) :
    offer.len.val ≤ HEADER.val := by
  have read := LinkEffect.header_answer_of_ok linkMem link headed frame (.Now offer) h
  have run := (LinkEffect.header_effect linkMem link frame (.Now offer)).mp read
  cases run with
  | bare _ _ _ => exact Nat.zero_le _
  | v4 _ _ _ hv4 => cases hv4; exact le_rfl
  | v6 _ _ _ _ hv6 => cases hv6; exact le_rfl

/-- `HEADER + ipMaxPacketLen = 14 + 65535 = 65549 ≤ Usize.max` unconditionally
on both 32-bit and 64-bit platforms. -/
theorem header_plus_ip_max_le_usize_max :
    HEADER.val + RfcFormIpReading.ipMaxPacketLen ≤ Usize.max := by
  have hHdr : HEADER.val = 14 := by unfold HEADER; rfl
  have hIp : RfcFormIpReading.ipMaxPacketLen = 65535 := rfl
  have hbits : 32 ≤ Usize.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> simp [Usize.numBits, h]
  have hpow : 2 ^ 32 ≤ 2 ^ Usize.numBits := Nat.pow_le_pow_right (by decide) hbits
  have hmax : 4294967295 ≤ Usize.max := by
    rw [Usize.max_def]
    have : 2 ^ 32 = 4294967296 := by decide
    omega
  omega

/-! ## Section 2: Outcome classification, ruling out `Retry`, and device reads -/

/-- Exact device-call classification of one returned `InterfaceOf.lower_step`:
- `idle` (`.Nothing`): zero device calls, device unchanged, no emitted slice;
- `denied` (`.Full`): one `transmit` returning `none` or a short buffer, with
  device updated to `back raw` and no `send`;
- `sent` (`.Sent`): one exact-length `transmit` grant, written bytes passed
  through `back (some bytes)`, followed by `driver.send`. -/
inductive LowerDeviceOutcome (driver : device.Device D) (now : time.Instant) (dev0 : D) :
    iface.Went → Option (Slice U8) → D → Prop
  | idle : LowerDeviceOutcome driver now dev0 .Nothing none dev0
  | denied {len : Usize} {raw : Option (Slice U8)} {back : Option (Slice U8) → D}
      (transmit : driver.transmit dev0 now len = ok (raw, back))
      (unavailable : raw = none ∨ ∃ buf, raw = some buf ∧ buf.len < len) :
      LowerDeviceOutcome driver now dev0 .Full none (back raw)
  | sent {len : Usize} {buf bytes : Slice U8} {back : Option (Slice U8) → D} {dev1 : D}
      (transmit : driver.transmit dev0 now len = ok (some buf, back))
      (exactLen : buf.len = len)
      (send : driver.send (back (some bytes)) = ok dev1) :
      LowerDeviceOutcome driver now dev0 .Sent (some bytes) dev1

/-- Unconditionally, `InterfaceOf.lower_step` never returns `Went.Retry`. -/
theorem lower_step_ne_retry {s out : Stack R MB} {dev deviceOut : D} {answer : iface.Went}
    (returned : iface.egress.InterfaceOf.lower_step driver s now dev = ok (answer, out, deviceOut)) :
    answer ≠ .Retry := by
  intro hRetry
  subst hRetry
  exact lower_step_not_retry driver now s out dev deviceOut returned

/-- Unconditionally, `InterfaceOf.lower_step` returns `.Nothing`, `.Sent`, or `.Full`. -/
theorem lower_step_outcomes {s out : Stack R MB} {dev deviceOut : D} {answer : iface.Went}
    (returned : iface.egress.InterfaceOf.lower_step driver s now dev = ok (answer, out, deviceOut)) :
    answer = .Nothing ∨ answer = .Sent ∨ answer = .Full := by
  cases answer with
  | Nothing => exact Or.inl rfl
  | Sent => exact Or.inr (Or.inl rfl)
  | Full => exact Or.inr (Or.inr rfl)
  | Retry => exact (lower_step_ne_retry returned rfl).elim

/-- Every `LowerCall` rules out `Retry`, exposes the exact `LowerDeviceOutcome`,
and yields the paired `TxDeviceTrace`. -/
theorem lowerCall_device_outcome {before next : Point} {answer : iface.Went} {output : Option (Slice U8)}
    (call : LowerCall driver now Tcp Udp before answer output next) :
    answer ≠ .Retry ∧
    LowerDeviceOutcome driver now before.concrete.dev answer output next.concrete.dev ∧
    ∃ ops,
      TxDeviceTrace driver now before.concrete.dev ops next.concrete.dev ∧
      (answer = .Nothing → ops = [] ∧ output = none) ∧
      (answer = .Full → ops = [] ∧ output = none) ∧
      (answer = .Sent → ∃ bytes, output = some bytes) := by
  cases call with
  | idle _ _ _ _ devEq =>
    rw [devEq]
    exact ⟨(fun h => by cases h), .idle, [], .nil _, (fun _ => ⟨rfl, rfl⟩),
      (fun h => by cases h), (fun h => by cases h)⟩
  | denied _ _ _ _ transmit unavailable writeback =>
    rw [writeback]
    exact ⟨(fun h => by cases h), .denied transmit unavailable, [], .denied transmit unavailable (.nil _),
      (fun h => by cases h), (fun _ => ⟨rfl, rfl⟩), (fun h => by cases h)⟩
  | sent _ _ _ _ transmit grant _ send =>
    exact ⟨(fun h => by cases h), .sent transmit grant send, _, .sent transmit grant send (.nil _),
      (fun h => by cases h), (fun h => by cases h), (fun _ => ⟨_, rfl⟩)⟩

/-! ## Section 3: Live lower-step replay under `RelatedByRows` -/

private theorem lower_step_replay_exact
    {before : Point} {out : Stack R MB} {deviceOut : D} {answer : iface.Went}
    {LE LF LU LW LN LQ LA : Type} {linkApi : Api StackDriven.LinkState LQ LA}
    {linkRfc : Machines.Rfc LE LF LU LW LN}
    {linkReading linkBound linkBack linkBackUp linkRel linkSized linkSizedDown linkLogs linkHistory}
    {IE IF IU IW IN IQ IA : Type} {ipApi : Api (StackDriven.IpState R MB) IQ IA}
    {ipRfc : Machines.Rfc IE IF IU IW IN}
    {ipReading ipBound ipBack ipBackUp ipRel ipSized ipSizedDown ipLogs ipHistory ipWait ipArrival}
    (linkSpec : MeetsRfc linkTakes linkApi linkRfc
      linkReading linkBound linkBack linkBackUp linkRel linkSized linkSizedDown)
    (ipSpec : MeetsRfc (ipTakes R MB) ipApi ipRfc
      ipReading ipBound ipBack ipBackUp ipRel ipSized ipSizedDown ipWait ipArrival)
    (retryCalls : JoinCalls linkTakes.LayerInst (ipLayer R MB)
      (fun state history => ∃ log, ipRel state log history))
    (linkLive : linkRel before.concrete.ifaceState.stack.link linkLogs linkHistory)
    (ipLive : ipRel before.concrete.ifaceState.stack.ip ipLogs ipHistory)
    (related : Related before.concrete.ifaceState before.concrete.sockets before.control before.joined)
    (ready : LowerStackReady before.concrete.ifaceState.stack)
    (ipSizeBound : HEADER.val + ipBound ≤ Usize.max)
    (deviceExact : DeviceTransmitExact driver before.concrete.dev now)
    (returned : iface.egress.InterfaceOf.lower_step driver before.concrete.ifaceState.stack now
      before.concrete.dev = ok (answer, out, deviceOut)) :
    ∃ control joined frame,
      let next : Point := ⟨{ before.concrete with
        ifaceState := { before.concrete.ifaceState with stack := out }, dev := deviceOut }, control, joined⟩
      LowerCall driver now Tcp Udp before answer frame next ∧
      Related next.concrete.ifaceState next.concrete.sockets next.control next.joined := by
  let tick := before.concrete.ifaceState.stack.last_now
  obtain ⟨linkOffer, nextLink, _, linkPrep, nextLive, _⟩ := linkSpec.prepare tick linkLive
  cases linkOffer with
  | some offer =>
    exact lower_live_link_ready_to_call linkSpec linkLive related ready.linkDue ready.linkClock
      linkPrep deviceExact returned
  | none =>
    obtain ⟨ipOffer, nextIp, _, ipPrep, _, _, ipOffers, _⟩ := ipSpec.prepare tick ipLive
    cases ipOffer with
    | none =>
      obtain ⟨control, joined, step, kept⟩ :=
        lower_both_idle_to_call related ready.linkDue ready.linkClock ready.ipClock linkPrep ipPrep returned
      exact ⟨control, joined, none, step, kept⟩
    | some unit =>
      obtain ⟨decision, headed, header, _, _, _, _⟩ := linkSpec.header unit.requested nextLive
      cases decision with
      | Now offer =>
        have linkFits := link_header_len_le_header header
        have ipFits := (ipOffers unit rfl).1
        obtain ⟨total, added, _⟩ := Library.ok_of_spec
          (Usize.add_spec (x := offer.len) (y := unit.len) (by omega))
        exact lower_ip_ready_to_call related ready.linkDue ready.linkClock ready.ipClock
          linkPrep ipPrep header added deviceExact returned
      | Never why =>
        exact lower_live_ip_refused_to_call linkSpec ipSpec linkLive ipLive related
          ready.linkDue ready.linkClock ready.ipClock linkPrep ipPrep header deviceExact returned
      | Later =>
        exact lower_live_ip_deferred_to_call linkSpec ipSpec retryCalls linkLive ipLive related
          ready.linkDue ready.linkClock ready.ipClock linkPrep ipPrep header deviceExact returned

/-- Full live replay of `InterfaceOf.lower_step` under `RelatedByRows`:
covers `.Nothing`, `.Sent`, and `.Full`, rules out `.Retry`, and needs only
`HEADER.val + ipBound ≤ Usize.max` (zero `deviceMtu` cap). Derived device
classification is provided separately by `lowerCall_device_outcome`. -/
theorem lower_step_replay_by_rows
    {point : Point} {stack : Stack R MB} {dev : D} {answer : iface.Went}
    {LE LF LU LW LN LQ LA : Type} {linkApi : Api StackDriven.LinkState LQ LA}
    {linkRfc : Machines.Rfc LE LF LU LW LN}
    {linkReading linkBound linkBack linkBackUp linkRel linkSized linkSizedDown linkLogs linkHistory}
    {IE IF IU IW IN IQ IA : Type} {ipApi : Api (StackDriven.IpState R MB) IQ IA}
    {ipRfc : Machines.Rfc IE IF IU IW IN}
    {ipReading ipBound ipBack ipBackUp ipRel ipSized ipSizedDown ipLogs ipHistory ipWait ipArrival}
    (linkSpec : MeetsRfc linkTakes linkApi linkRfc
      linkReading linkBound linkBack linkBackUp linkRel linkSized linkSizedDown)
    (ipSpec : MeetsRfc (ipTakes R MB) ipApi ipRfc
      ipReading ipBound ipBack ipBackUp ipRel ipSized ipSizedDown ipWait ipArrival)
    (retryCalls : JoinCalls linkTakes.LayerInst (ipLayer R MB)
      (fun state history => ∃ log, ipRel state log history))
    (linkLive : linkRel point.concrete.ifaceState.stack.link linkLogs linkHistory)
    (ipLive : ipRel point.concrete.ifaceState.stack.ip ipLogs ipHistory)
    (related : RelatedByRows TcpRows point.concrete.ifaceState point.concrete.sockets point.control point.joined)
    (ready : LowerStackReady point.concrete.ifaceState.stack)
    (ipSizeBound : HEADER.val + ipBound ≤ Usize.max)
    (deviceExact : DeviceTransmitExact driver point.concrete.dev now)
    (returned : iface.egress.InterfaceOf.lower_step driver point.concrete.ifaceState.stack now
      point.concrete.dev = ok (answer, stack, dev)) :
    ∃ control joined output,
      let concrete := { point.concrete with ifaceState := { point.concrete.ifaceState with stack }, dev }
      let next : Point := ⟨concrete, control, joined⟩
      LowerCall driver now Tcp Udp point answer output next ∧
      RelatedByRows TcpRows next.concrete.ifaceState next.concrete.sockets next.control next.joined := by
  let sockets : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr :=
    { point.concrete.sockets with tcp := { point.concrete.sockets.tcp with
      host := { point.concrete.sockets.tcp.host with rows := point.joined.upper.first.rows } } }
  let view : Point := { point with concrete := { point.concrete with sockets } }
  obtain ⟨control, joined, output, call, kept⟩ :=
    lower_step_replay_exact (tcp := tcp) (udp := udp) (before := view)
      linkSpec ipSpec retryCalls linkLive ipLive related.2 ready ipSizeBound deviceExact returned
  have layout := call.withSockets point.concrete.sockets
  have written : joined.upper.first.rows = point.joined.upper.first.rows :=
    congrArg (fun state => state.upper.first.rows) kept
  have call' : LowerCall driver now Tcp Udp point answer output
      ⟨{ point.concrete with ifaceState := { point.concrete.ifaceState with stack }, dev }, control, joined⟩ := by
    cases point; exact layout
  exact ⟨control, joined, output, call', ⟨by rw [written]; exact related.1, by rw [written]; exact kept⟩⟩

/-! ## Section 4: Per-outcome specializations (`Nothing`, `Full`, `Sent`) -/

/-- Exact idle-outcome (`.Nothing`) replay of `InterfaceOf.lower_step`:
zero device calls (`dev = point.concrete.dev`), `chainPrepare = ok (none, ...)`,
unchanged upper transports, and `RelatedByRows`. -/
theorem lower_step_replay_nothing
    {point : Point} {stack : Stack R MB} {dev : D}
    {LE LF LU LW LN LQ LA : Type} {linkApi : Api StackDriven.LinkState LQ LA}
    {linkRfc : Machines.Rfc LE LF LU LW LN}
    {linkReading linkBound linkBack linkBackUp linkRel linkSized linkSizedDown linkLogs linkHistory}
    {IE IF IU IW IN IQ IA : Type} {ipApi : Api (StackDriven.IpState R MB) IQ IA}
    {ipRfc : Machines.Rfc IE IF IU IW IN}
    {ipReading ipBound ipBack ipBackUp ipRel ipSized ipSizedDown ipLogs ipHistory ipWait}
    (linkSpec : MeetsRfc linkTakes linkApi linkRfc
      linkReading linkBound linkBack linkBackUp linkRel linkSized linkSizedDown)
    (ipSpec : MeetsRfc (ipTakes R MB) ipApi ipRfc
      ipReading ipBound ipBack ipBackUp ipRel ipSized ipSizedDown ipWait)
    (retryCalls : JoinCalls linkTakes.LayerInst (ipLayer R MB)
      (fun state history => ∃ log, ipRel state log history))
    (linkLive : linkRel point.concrete.ifaceState.stack.link linkLogs linkHistory)
    (ipLive : ipRel point.concrete.ifaceState.stack.ip ipLogs ipHistory)
    (related : RelatedByRows TcpRows point.concrete.ifaceState point.concrete.sockets point.control point.joined)
    (ready : LowerStackReady point.concrete.ifaceState.stack)
    (ipSizeBound : HEADER.val + ipBound ≤ Usize.max)
    (deviceExact : DeviceTransmitExact driver point.concrete.dev now)
    (returned : iface.egress.InterfaceOf.lower_step driver point.concrete.ifaceState.stack now
      point.concrete.dev = ok (.Nothing, stack, dev)) :
    ∃ control joined,
      let concrete := { point.concrete with ifaceState := { point.concrete.ifaceState with stack }, dev }
      let next : Point := ⟨concrete, control, joined⟩
      LowerCall driver now Tcp Udp point .Nothing none next ∧
      RelatedByRows TcpRows next.concrete.ifaceState next.concrete.sockets next.control next.joined ∧
      dev = point.concrete.dev ∧
      chainPrepare R MB point.joined.lower point.concrete.ifaceState.stack.last_now = ok (none, joined.lower) ∧
      joined.upper = point.joined.upper := by
  obtain ⟨control, joined, output, call, kept⟩ :=
    lower_step_replay_by_rows (udp := udp) linkSpec ipSpec retryCalls linkLive ipLive related ready ipSizeBound deviceExact returned
  cases call with
  | idle step prep upper pending devEq =>
    exact ⟨control, joined, .idle step prep upper pending devEq, kept, devEq, prep, upper⟩

/-- Exact denied-outcome (`.Full`) replay of `InterfaceOf.lower_step`:
exposes the exact `driver.transmit` denial (`none` or short buffer) and writeback
`dev = back raw`, `ifacePrepare = ok (some header, joined)`, and `RelatedByRows`. -/
theorem lower_step_replay_full
    {point : Point} {stack : Stack R MB} {dev : D}
    {LE LF LU LW LN LQ LA : Type} {linkApi : Api StackDriven.LinkState LQ LA}
    {linkRfc : Machines.Rfc LE LF LU LW LN}
    {linkReading linkBound linkBack linkBackUp linkRel linkSized linkSizedDown linkLogs linkHistory}
    {IE IF IU IW IN IQ IA : Type} {ipApi : Api (StackDriven.IpState R MB) IQ IA}
    {ipRfc : Machines.Rfc IE IF IU IW IN}
    {ipReading ipBound ipBack ipBackUp ipRel ipSized ipSizedDown ipLogs ipHistory ipWait}
    (linkSpec : MeetsRfc linkTakes linkApi linkRfc
      linkReading linkBound linkBack linkBackUp linkRel linkSized linkSizedDown)
    (ipSpec : MeetsRfc (ipTakes R MB) ipApi ipRfc
      ipReading ipBound ipBack ipBackUp ipRel ipSized ipSizedDown ipWait)
    (retryCalls : JoinCalls linkTakes.LayerInst (ipLayer R MB)
      (fun state history => ∃ log, ipRel state log history))
    (linkLive : linkRel point.concrete.ifaceState.stack.link linkLogs linkHistory)
    (ipLive : ipRel point.concrete.ifaceState.stack.ip ipLogs ipHistory)
    (related : RelatedByRows TcpRows point.concrete.ifaceState point.concrete.sockets point.control point.joined)
    (ready : LowerStackReady point.concrete.ifaceState.stack)
    (ipSizeBound : HEADER.val + ipBound ≤ Usize.max)
    (deviceExact : DeviceTransmitExact driver point.concrete.dev now)
    (returned : iface.egress.InterfaceOf.lower_step driver point.concrete.ifaceState.stack now
      point.concrete.dev = ok (.Full, stack, dev)) :
    ∃ control joined header raw back,
      let concrete := { point.concrete with ifaceState := { point.concrete.ifaceState with stack }, dev }
      let next : Point := ⟨concrete, control, joined⟩
      LowerCall driver now Tcp Udp point .Full none next ∧
      RelatedByRows TcpRows next.concrete.ifaceState next.concrete.sockets next.control next.joined ∧
      ifacePrepare Tcp Udp R MB point.joined point.concrete.ifaceState.stack.last_now = ok (some header, joined) ∧
      driver.transmit point.concrete.dev now header.len = ok (raw, back) ∧
      (raw = none ∨ ∃ buf, raw = some buf ∧ buf.len < header.len) ∧
      dev = back raw := by
  obtain ⟨control, joined, output, call, kept⟩ :=
    lower_step_replay_by_rows (udp := udp) linkSpec ipSpec retryCalls linkLive ipLive related ready ipSizeBound deviceExact returned
  cases call with
  | denied step net prep size transmit noBuf writeback =>
    subst size
    exact ⟨control, joined, _, _, _, .denied step net prep rfl transmit noBuf writeback,
      kept, prep, transmit, noBuf, writeback⟩

/-- Exact sent-outcome (`.Sent`) replay of `InterfaceOf.lower_step`:
exposes the exact `driver.transmit` grant (`buf.len = header.len`), `ifacePrepare`,
`ifaceEmit`, `driver.send (back (some bytes)) = ok dev`, and `RelatedByRows`. -/
theorem lower_step_replay_sent
    {point : Point} {stack : Stack R MB} {dev : D}
    {LE LF LU LW LN LQ LA : Type} {linkApi : Api StackDriven.LinkState LQ LA}
    {linkRfc : Machines.Rfc LE LF LU LW LN}
    {linkReading linkBound linkBack linkBackUp linkRel linkSized linkSizedDown linkLogs linkHistory}
    {IE IF IU IW IN IQ IA : Type} {ipApi : Api (StackDriven.IpState R MB) IQ IA}
    {ipRfc : Machines.Rfc IE IF IU IW IN}
    {ipReading ipBound ipBack ipBackUp ipRel ipSized ipSizedDown ipLogs ipHistory ipWait}
    (linkSpec : MeetsRfc linkTakes linkApi linkRfc
      linkReading linkBound linkBack linkBackUp linkRel linkSized linkSizedDown)
    (ipSpec : MeetsRfc (ipTakes R MB) ipApi ipRfc
      ipReading ipBound ipBack ipBackUp ipRel ipSized ipSizedDown ipWait)
    (retryCalls : JoinCalls linkTakes.LayerInst (ipLayer R MB)
      (fun state history => ∃ log, ipRel state log history))
    (linkLive : linkRel point.concrete.ifaceState.stack.link linkLogs linkHistory)
    (ipLive : ipRel point.concrete.ifaceState.stack.ip ipLogs ipHistory)
    (related : RelatedByRows TcpRows point.concrete.ifaceState point.concrete.sockets point.control point.joined)
    (ready : LowerStackReady point.concrete.ifaceState.stack)
    (ipSizeBound : HEADER.val + ipBound ≤ Usize.max)
    (deviceExact : DeviceTransmitExact driver point.concrete.dev now)
    (returned : iface.egress.InterfaceOf.lower_step driver point.concrete.ifaceState.stack now
      point.concrete.dev = ok (.Sent, stack, dev)) :
    ∃ control joined staged header buf bytes back,
      let concrete := { point.concrete with ifaceState := { point.concrete.ifaceState with stack }, dev }
      let next : Point := ⟨concrete, control, joined⟩
      LowerCall driver now Tcp Udp point .Sent (some bytes) next ∧
      RelatedByRows TcpRows next.concrete.ifaceState next.concrete.sockets next.control next.joined ∧
      ifacePrepare Tcp Udp R MB point.joined point.concrete.ifaceState.stack.last_now = ok (some header, staged) ∧
      driver.transmit point.concrete.dev now header.len = ok (some buf, back) ∧
      buf.len = header.len ∧
      ifaceEmit Tcp Udp R MB staged point.concrete.ifaceState.stack.last_now buf = ok (joined, bytes) ∧
      driver.send (back (some bytes)) = ok dev := by
  obtain ⟨control, joined, output, call, kept⟩ :=
    lower_step_replay_by_rows (udp := udp) linkSpec ipSpec retryCalls linkLive ipLive related ready ipSizeBound deviceExact returned
  cases call with
  | sent step net prep size transmit grant emitted send =>
    subst size
    exact ⟨control, joined, _, _, _, _, _, .sent step net prep rfl transmit grant emitted send,
      kept, prep, transmit, grant, emitted, send⟩

/-! ## Section 5: Real IP-bound specialization & `egressHistorySpec_of_socket_replay` bridge -/

/-- Specialization of `lower_step_replay_by_rows` to real IP's `ipMaxPacketLen`
(`65535`), discharging `HEADER.val + ipBound ≤ Usize.max` unconditionally. -/
theorem lower_step_replay_ip_max
    {point : Point} {stack : Stack R MB} {dev : D} {answer : iface.Went}
    {LE LF LU LW LN LQ LA : Type} {linkApi : Api StackDriven.LinkState LQ LA}
    {linkRfc : Machines.Rfc LE LF LU LW LN}
    {linkReading linkBound linkBack linkBackUp linkRel linkSized linkSizedDown linkLogs linkHistory}
    {IE IF IU IW IN IQ IA : Type} {ipApi : Api (StackDriven.IpState R MB) IQ IA}
    {ipRfc : Machines.Rfc IE IF IU IW IN}
    {ipReading ipBack ipBackUp ipRel ipSized ipSizedDown ipLogs ipHistory ipWait}
    (linkSpec : MeetsRfc linkTakes linkApi linkRfc
      linkReading linkBound linkBack linkBackUp linkRel linkSized linkSizedDown)
    (ipSpec : MeetsRfc (ipTakes R MB) ipApi ipRfc
      ipReading RfcFormIpReading.ipMaxPacketLen ipBack ipBackUp ipRel ipSized ipSizedDown ipWait)
    (retryCalls : JoinCalls linkTakes.LayerInst (ipLayer R MB)
      (fun state history => ∃ log, ipRel state log history))
    (linkLive : linkRel point.concrete.ifaceState.stack.link linkLogs linkHistory)
    (ipLive : ipRel point.concrete.ifaceState.stack.ip ipLogs ipHistory)
    (related : RelatedByRows TcpRows point.concrete.ifaceState point.concrete.sockets point.control point.joined)
    (ready : LowerStackReady point.concrete.ifaceState.stack)
    (deviceExact : DeviceTransmitExact driver point.concrete.dev now)
    (returned : iface.egress.InterfaceOf.lower_step driver point.concrete.ifaceState.stack now
      point.concrete.dev = ok (answer, stack, dev)) :
    ∃ control joined output,
      let concrete := { point.concrete with ifaceState := { point.concrete.ifaceState with stack }, dev }
      let next : Point := ⟨concrete, control, joined⟩
      LowerCall driver now Tcp Udp point answer output next ∧
      RelatedByRows TcpRows next.concrete.ifaceState next.concrete.sockets next.control next.joined :=
  lower_step_replay_by_rows linkSpec ipSpec retryCalls linkLive ipLive related ready
    header_plus_ip_max_le_usize_max deviceExact returned

/-- Direct discharge of the `lower` argument of
`egressHistorySpec_of_socket_replay` (`PollEgressSocketReplay.lean:142-151`). -/
theorem lower_step_replay_for_socket_replay
    {LE LF LU LW LN LQ LA : Type} {linkApi : Api StackDriven.LinkState LQ LA}
    {linkRfc : Machines.Rfc LE LF LU LW LN}
    {linkReading linkBound linkBack linkBackUp linkRel linkSized linkSizedDown}
    {IE IF IU IW IN IQ IA : Type} {ipApi : Api (StackDriven.IpState R MB) IQ IA}
    {ipRfc : Machines.Rfc IE IF IU IW IN}
    {ipReading ipBound ipBack ipBackUp ipRel ipSized ipSizedDown ipWait}
    (linkSpec : MeetsRfc linkTakes linkApi linkRfc
      linkReading linkBound linkBack linkBackUp linkRel linkSized linkSizedDown)
    (ipSpec : MeetsRfc (ipTakes R MB) ipApi ipRfc
      ipReading ipBound ipBack ipBackUp ipRel ipSized ipSizedDown ipWait)
    (retryCalls : JoinCalls linkTakes.LayerInst (ipLayer R MB)
      (fun state history => ∃ log, ipRel state log history))
    (ipSizeBound : HEADER.val + ipBound ≤ Usize.max)
    (liveReady : ∀ (point : Point),
      LiveEgressPoint tcp (fun state => PrefixSockets tcp udp state.ifaceState.stack.last_now state.sockets) point →
      (∃ logs history, linkRel point.concrete.ifaceState.stack.link logs history) ∧
      (∃ logs history, ipRel point.concrete.ifaceState.stack.ip logs history) ∧
      LowerStackReady point.concrete.ifaceState.stack ∧
      DeviceTransmitExact driver point.concrete.dev now)
    (point : Point) (answer : iface.Went) (stack : Stack R MB) (dev : D)
    (live : LiveEgressPoint tcp (fun state => PrefixSockets tcp udp state.ifaceState.stack.last_now state.sockets) point)
    (returned : iface.egress.InterfaceOf.lower_step driver point.concrete.ifaceState.stack now
      point.concrete.dev = ok (answer, stack, dev)) :
    ∃ control joined output,
      let concrete := { point.concrete with ifaceState := { point.concrete.ifaceState with stack }, dev }
      let next : Point := ⟨concrete, control, joined⟩
      LowerCall driver now Tcp Udp point answer output next ∧
      RelatedByRows TcpRows next.concrete.ifaceState next.concrete.sockets next.control next.joined := by
  obtain ⟨⟨_, _, linkLive⟩, ⟨_, _, ipLive⟩, ready, deviceExact⟩ := liveReady point live
  exact lower_step_replay_by_rows linkSpec ipSpec retryCalls linkLive ipLive live.1 ready ipSizeBound deviceExact returned

/-- Assemble `EgressHistorySpec` from `egressHistorySpec_of_socket_replay` with
its `lower` argument completely discharged by `lower_step_replay_for_socket_replay`. -/
theorem egressHistorySpec_of_lower_replay
    {Q A : Type} {tcpApi : Api TcpState Q A} {initial : Layers} {isIp udpEmpty tcpIdle : Bool}
    {LE LF LU LW LN LQ LA : Type} {linkApi : Api StackDriven.LinkState LQ LA}
    {linkRfc : Machines.Rfc LE LF LU LW LN}
    {linkReading linkBound linkBack linkBackUp linkRel linkSized linkSizedDown}
    {IE IF IU IW IN IQ IA : Type} {ipApi : Api (StackDriven.IpState R MB) IQ IA}
    {ipRfc : Machines.Rfc IE IF IU IW IN}
    {ipReading ipBound ipBack ipBackUp ipRel ipSized ipSizedDown ipWait}
    (tcpRows : RowsLawful TcpRows) (udpRows : RowsLawful UdpRows)
    (linkSpec : MeetsRfc linkTakes linkApi linkRfc
      linkReading linkBound linkBack linkBackUp linkRel linkSized linkSizedDown)
    (ipSpec : MeetsRfc (ipTakes R MB) ipApi ipRfc
      ipReading ipBound ipBack ipBackUp ipRel ipSized ipSizedDown ipWait)
    (retryCalls : JoinCalls linkTakes.LayerInst (ipLayer R MB)
      (fun state history => ∃ log, ipRel state log history))
    (ipSizeBound : HEADER.val + ipBound ≤ Usize.max)
    (liveReady : ∀ (point : Point),
      LiveEgressPoint tcp (fun state => PrefixSockets tcp udp state.ifaceState.stack.last_now state.sockets) point →
      (∃ logs history, linkRel point.concrete.ifaceState.stack.link logs history) ∧
      (∃ logs history, ipRel point.concrete.ifaceState.stack.ip logs history) ∧
      LowerStackReady point.concrete.ifaceState.stack ∧
      DeviceTransmitExact driver point.concrete.dev now)
    (clock : ∀ point : Point, LiveEgressPoint tcp (fun state => PrefixSockets tcp udp state.ifaceState.stack.last_now state.sockets) point →
      point.concrete.ifaceState.stack.ip.host.now.val ≤ Machines.callTime point.concrete.ifaceState.stack.last_now)
    (turn : ∀ {dev0 : D} {ready after : State} {due waits changed marked : Bool} {went : iface.Went},
      EgressCursor driver now tcp udp (chainTransportIdleApi tcp udp (pollTransportChoiceApi (pollSocketReplayApi tcp udp tcpApi))) initial
        (LiveEgressPoint tcp (fun state => PrefixSockets tcp udp state.ifaceState.stack.last_now state.sockets))
        dev0 ready →
      EgressEligibility tcp udp ready udpEmpty tcpIdle due waits →
      (due || waits) = true →
      iface.egress.InterfaceOf.turn isIp driver tcp udp ready.ifaceState now ready.dev ready.sockets
        (due, waits) changed = ok (went, after.ifaceState, after.dev, after.sockets, marked) →
      TurnHistoryOutcome driver now tcp udp (chainTransportIdleApi tcp udp (pollTransportChoiceApi (pollSocketReplayApi tcp udp tcpApi))) initial
        (LiveEgressPoint tcp (fun state => PrefixSockets tcp udp state.ifaceState.stack.last_now state.sockets))
        dev0 went after) :
    EgressHistorySpec driver now tcp udp isIp udpEmpty tcpIdle (chainTransportIdleApi tcp udp (pollTransportChoiceApi (pollSocketReplayApi tcp udp tcpApi))) initial
      (LiveEgressPoint tcp (fun state => PrefixSockets tcp udp state.ifaceState.stack.last_now state.sockets)) :=
  egressHistorySpec_of_socket_replay tcpRows udpRows clock
    (lower_step_replay_for_socket_replay linkSpec ipSpec retryCalls ipSizeBound liveReady) turn

#print axioms deviceTransmitExact_of_exactTxGrant
#print axioms link_header_len_le_header
#print axioms header_plus_ip_max_le_usize_max
#print axioms lower_step_ne_retry
#print axioms lower_step_outcomes
#print axioms lowerCall_device_outcome
#print axioms lower_step_replay_by_rows
#print axioms lower_step_replay_nothing
#print axioms lower_step_replay_full
#print axioms lower_step_replay_sent
#print axioms lower_step_replay_ip_max
#print axioms lower_step_replay_for_socket_replay
#print axioms egressHistorySpec_of_lower_replay

end StackGlue.Poll
