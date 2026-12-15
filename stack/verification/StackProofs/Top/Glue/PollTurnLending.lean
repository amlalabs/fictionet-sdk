import StackProofs.Top.Glue.PollTurnTrace
import StackProofs.Top.Glue.PollUdpFallback
import StackProofs.Top.Glue.TcpRetry

/-! # Device lending denials and retry handoffs for typed turns

Unfolds `iface.egress.lent` for exact `Device.transmit` grants, `none` denials,
and defensive short-buffer denials across all four `send_{tcp,udp}_{ip,eth}`
functions, and packages wait/refusal retries into `TurnStepJoined.retry` tied
to the returned pre-`lower_step` `Control`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack
open fictionet_interface_datagrams (IpSend)
open fictionet_interface_packets (Frame)

set_option autoImplicit false

namespace StackGlue.Poll

open StackDriven.Prepare (networkTakes)
open StackGlue (tcpLayer udpLayer tcp_after_preference udp_after_preference
  iface_prepare_tcp_wait iface_prepare_tcp_refused iface_prepare_udp_wait iface_prepare_udp_refused)

section DeviceLending

variable {D : Type} {R MB : Usize}
variable {TM UM TE UE B Runs Rows Owed Meta Payload UdpRows Addresses : Type}
variable (driver : device.Device D)
variable (tcpMem : sockets.TcpMemory TM TE B Runs Rows Owed)
variable (udpMem : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)

/-- Exact-length `Device.transmit` grant passes through `lent` with the slice
writeback closure routing written octets back to `transmit`'s callback. -/
theorem lent_exact_grant (dev : D) (ts : time.Instant) (len : Usize)
    (buf : Slice U8) (back : Option (Slice U8) → D)
    (grant : driver.transmit dev ts len = ok (some buf, back))
    (exact : buf.len = len) :
    iface.egress.lent driver dev ts len =
      ok (some buf, fun o => back (some (match o with | some s => s | none => buf))) := by
  have hGe : buf.len ≥ len := le_of_eq exact.symm
  unfold iface.egress.lent
  simp only [grant, bind_ok, uncurry_apply_pair, hGe, ↓reduceIte]
  congr 2
  funext o
  cases o <;> rfl

/-- Declined `Device.transmit` (`none`) yields `lent = ok (none, fun _ => back none)`. -/
theorem lent_denied_none (dev : D) (ts : time.Instant) (len : Usize)
    (back : Option (Slice U8) → D)
    (denied : driver.transmit dev ts len = ok (none, back)) :
    iface.egress.lent driver dev ts len = ok (none, fun _ => back none) := by
  unfold iface.egress.lent
  simp only [denied, bind_ok, uncurry_apply_pair]

/-- Defensive short-buffer `Device.transmit` (`buf.len < len`) yields TX denial
through `lent`, passing `some buf` back to the device writeback. -/
theorem lent_denied_short (dev : D) (ts : time.Instant) (len : Usize)
    (buf : Slice U8) (back : Option (Slice U8) → D)
    (short : driver.transmit dev ts len = ok (some buf, back))
    (tooShort : buf.len < len) :
    iface.egress.lent driver dev ts len = ok (none, fun _ => back (some buf)) := by
  have hNotGe : ¬ (buf.len ≥ len) := not_le.mpr tooShort
  unfold iface.egress.lent
  simp only [short, bind_ok, uncurry_apply_pair, hNotGe, ↓reduceIte]

/-- Bare-IP `send_tcp_ip` on `transmit = none` returns `false`, runs `back none`,
and preserves `Control` and `Related`. -/
theorem send_tcp_ip_denied_none_eq
    (s : iface.InterfaceOf R MB)
    (set : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (control : Control)
    (joined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses)
    (plan : tx.IpPlan) (ts : time.Instant) (dev : D)
    (back : Option (Slice U8) → D)
    (related : Related s set control joined)
    (denied : driver.transmit dev ts plan.total = ok (none, back)) :
    iface.egress.InterfaceOf.send_tcp_ip driver tcpMem udpMem s.stack set plan ts dev =
      ok (false, s.stack, set, back none) ∧
    Related s set control joined :=
  send_tcp_ip_denied_eq driver tcpMem udpMem s set control joined plan ts dev
    (fun _ => back none) related (lent_denied_none driver dev ts plan.total back denied)

/-- Bare-IP `send_tcp_ip` on short buffer `buf.len < plan.total` returns `false`,
runs `back (some buf)` without emitting or sending, and preserves `Control` and `Related`. -/
theorem send_tcp_ip_denied_short_eq
    (s : iface.InterfaceOf R MB)
    (set : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (control : Control)
    (joined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses)
    (plan : tx.IpPlan) (ts : time.Instant) (dev : D)
    (buf : Slice U8) (back : Option (Slice U8) → D)
    (related : Related s set control joined)
    (short : driver.transmit dev ts plan.total = ok (some buf, back))
    (tooShort : buf.len < plan.total) :
    iface.egress.InterfaceOf.send_tcp_ip driver tcpMem udpMem s.stack set plan ts dev =
      ok (false, s.stack, set, back (some buf)) ∧
    Related s set control joined :=
  send_tcp_ip_denied_eq driver tcpMem udpMem s set control joined plan ts dev
    (fun _ => back (some buf)) related
    (lent_denied_short driver dev ts plan.total buf back short tooShort)

/-- Ethernet `send_tcp_eth` on `transmit = none` returns `false`, runs `back none`,
and preserves `Control` and `Related`. -/
theorem send_tcp_eth_denied_none_eq
    (s : iface.InterfaceOf R MB)
    (set : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (control : Control)
    (joined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses)
    (plan : tx.EthPlan) (ts : time.Instant) (dev : D)
    (back : Option (Slice U8) → D)
    (related : Related s set control joined)
    (denied : driver.transmit dev ts plan.frame_len = ok (none, back)) :
    iface.egress.InterfaceOf.send_tcp_eth driver tcpMem udpMem s.stack set plan ts dev =
      ok (false, s.stack, set, back none) ∧
    Related s set control joined :=
  send_tcp_eth_denied_eq driver tcpMem udpMem s set control joined plan ts dev
    (fun _ => back none) related (lent_denied_none driver dev ts plan.frame_len back denied)

/-- Ethernet `send_tcp_eth` on short buffer `buf.len < plan.frame_len` returns `false`,
runs `back (some buf)` without emitting or sending, and preserves `Control` and `Related`. -/
theorem send_tcp_eth_denied_short_eq
    (s : iface.InterfaceOf R MB)
    (set : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (control : Control)
    (joined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses)
    (plan : tx.EthPlan) (ts : time.Instant) (dev : D)
    (buf : Slice U8) (back : Option (Slice U8) → D)
    (related : Related s set control joined)
    (short : driver.transmit dev ts plan.frame_len = ok (some buf, back))
    (tooShort : buf.len < plan.frame_len) :
    iface.egress.InterfaceOf.send_tcp_eth driver tcpMem udpMem s.stack set plan ts dev =
      ok (false, s.stack, set, back (some buf)) ∧
    Related s set control joined :=
  send_tcp_eth_denied_eq driver tcpMem udpMem s set control joined plan ts dev
    (fun _ => back (some buf)) related
    (lent_denied_short driver dev ts plan.frame_len buf back short tooShort)

/-- Bare-IP `send_udp_ip` on `transmit = none` returns `false`, runs `back none`,
and preserves `Control` and `Related`. -/
theorem send_udp_ip_denied_none_eq
    (s : iface.InterfaceOf R MB)
    (set : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (control : Control)
    (joined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses)
    (plan : tx.IpPlan) (ts : time.Instant) (dev : D)
    (back : Option (Slice U8) → D)
    (related : Related s set control joined)
    (denied : driver.transmit dev ts plan.total = ok (none, back)) :
    iface.egress.InterfaceOf.send_udp_ip driver tcpMem udpMem s.stack set plan ts dev =
      ok (false, s.stack, set, back none) ∧
    Related s set control joined :=
  send_udp_ip_denied_eq driver tcpMem udpMem s set control joined plan ts dev
    (fun _ => back none) related (lent_denied_none driver dev ts plan.total back denied)

/-- Bare-IP `send_udp_ip` on short buffer `buf.len < plan.total` returns `false`,
runs `back (some buf)` without emitting or sending, and preserves `Control` and `Related`. -/
theorem send_udp_ip_denied_short_eq
    (s : iface.InterfaceOf R MB)
    (set : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (control : Control)
    (joined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses)
    (plan : tx.IpPlan) (ts : time.Instant) (dev : D)
    (buf : Slice U8) (back : Option (Slice U8) → D)
    (related : Related s set control joined)
    (short : driver.transmit dev ts plan.total = ok (some buf, back))
    (tooShort : buf.len < plan.total) :
    iface.egress.InterfaceOf.send_udp_ip driver tcpMem udpMem s.stack set plan ts dev =
      ok (false, s.stack, set, back (some buf)) ∧
    Related s set control joined :=
  send_udp_ip_denied_eq driver tcpMem udpMem s set control joined plan ts dev
    (fun _ => back (some buf)) related
    (lent_denied_short driver dev ts plan.total buf back short tooShort)

/-- Ethernet `send_udp_eth` on `transmit = none` returns `false`, runs `back none`,
and preserves `Control` and `Related`. -/
theorem send_udp_eth_denied_none_eq
    (s : iface.InterfaceOf R MB)
    (set : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (control : Control)
    (joined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses)
    (plan : tx.EthPlan) (ts : time.Instant) (dev : D)
    (back : Option (Slice U8) → D)
    (related : Related s set control joined)
    (denied : driver.transmit dev ts plan.frame_len = ok (none, back)) :
    iface.egress.InterfaceOf.send_udp_eth driver tcpMem udpMem s.stack set plan ts dev =
      ok (false, s.stack, set, back none) ∧
    Related s set control joined :=
  send_udp_eth_denied_eq driver tcpMem udpMem s set control joined plan ts dev
    (fun _ => back none) related (lent_denied_none driver dev ts plan.frame_len back denied)

/-- Ethernet `send_udp_eth` on short buffer `buf.len < plan.frame_len` returns `false`,
runs `back (some buf)` without emitting or sending, and preserves `Control` and `Related`. -/
theorem send_udp_eth_denied_short_eq
    (s : iface.InterfaceOf R MB)
    (set : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (control : Control)
    (joined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses)
    (plan : tx.EthPlan) (ts : time.Instant) (dev : D)
    (buf : Slice U8) (back : Option (Slice U8) → D)
    (related : Related s set control joined)
    (short : driver.transmit dev ts plan.frame_len = ok (some buf, back))
    (tooShort : buf.len < plan.frame_len) :
    iface.egress.InterfaceOf.send_udp_eth driver tcpMem udpMem s.stack set plan ts dev =
      ok (false, s.stack, set, back (some buf)) ∧
    Related s set control joined :=
  send_udp_eth_denied_eq driver tcpMem udpMem s set control joined plan ts dev
    (fun _ => back (some buf)) related
    (lent_denied_short driver dev ts plan.frame_len buf back short tooShort)

end DeviceLending

section RetryHandoffs

variable {D : Type} {R MB : Usize}
variable {TM UM TE UE B Runs Rows Owed Meta Payload UdpRows Addresses : Type}

/-- Package a TCP wait retry (`iface_prepare_tcp_wait`) into `TurnStepJoined.retry`,
tying the split stack's returned `Control` directly to the pre-`lower_step` state. -/
theorem turn_step_retry_tcp_wait
    (driver : device.Device D)
    (tcpMem : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udpMem : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (ts : time.Instant) (dev : D)
    (s : iface.InterfaceOf R MB)
    (set : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (control : Control)
    (joined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses)
    (offered marked nextTcp : fictionet_layer_tcp.Tcp TM B Runs Rows Owed)
    (uIdle : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses)
    (offer : layer.Header (IpSend U32 Unit))
    (initial headerState waiting finalNetwork : Network R MB)
    (lowerOffer : Option (layer.Header fictionet_interface_frames.Device))
    (linkDue : U64) (token : Option U64)
    (related : Related s set control joined)
    (tcpReady : (tcpLayer tcpMem.fictionet_layer_tcpmemoryMemoryInst).prepare
      set.tcp.host s.stack.last_now = ok (some offer, offered))
    (udpIdle : s.stack.turn = .Second →
      (udpLayer udpMem.fictionet_layer_udpmemoryMemoryInst).prepare
        set.udp.udp s.stack.last_now = ok (none, uIdle))
    (quiet : (networkTakes R MB).LayerInst.prepare
      ⟨s.stack.link, s.stack.ip, control.networkPending⟩ s.stack.last_now = ok (none, initial))
    (header : (networkTakes R MB).LayerInst.header initial offer.requested = ok (.Later, headerState))
    (want : (networkTakes R MB).LayerInst.want headerState s.stack.last_now offer.requested = ok waiting)
    (resolving : (networkTakes R MB).LayerInst.resolving_v6 waiting offer.requested = ok (token, waiting))
    (recorded : (match (generalizing := false) token with
      | none => ok offered
      | some resolution =>
        (tcpLayer tcpMem.fictionet_layer_tcpmemoryMemoryInst).waiting_for_v6 offered resolution) =
      ok marked)
    (deferred : (tcpLayer tcpMem.fictionet_layer_tcpmemoryMemoryInst).deferred marked s.stack.last_now =
      ok nextTcp)
    (lower : (networkTakes R MB).LayerInst.prepare waiting s.stack.last_now =
      ok (lowerOffer, finalNetwork)) :
    let stack' : Stack R MB :=
      { s.stack with link := waiting.lower, ip := waiting.upper, link_due := linkDue, turn := .Second }
    let s' := { s with stack := stack' }
    let set' := { set with
      tcp := { set.tcp with host := nextTcp },
      udp := { set.udp with udp := udp_after_preference s.stack.turn set.udp.udp uIdle } }
    let control' : Control := { control with networkPending := waiting.pending, transportPending := .Nothing }
    TurnStepJoined driver tcpMem udpMem ts s dev set control joined
      .Retry [] s' dev set' control' (joinedView s' set' control') := by
  dsimp only []
  have hPrep := iface_prepare_tcp_wait tcpMem.fictionet_layer_tcpmemoryMemoryInst
    udpMem.fictionet_layer_udpmemoryMemoryInst s.stack set.tcp.host offered marked nextTcp
    set.udp.udp uIdle control.holder control.networkPending control.transportPending offer
    initial headerState waiting finalNetwork lowerOffer tcpReady udpIdle quiet header want
    token resolving recorded deferred lower
  rw [← joinedView, ← related] at hPrep
  refine TurnStepJoined.retry related hPrep rfl ?_ rfl rfl rfl
  simpa only [] using lower

/-- Package a UDP wait retry (`iface_prepare_udp_wait`) into `TurnStepJoined.retry`,
tying the split stack's returned `Control` directly to the pre-`lower_step` state. -/
theorem turn_step_retry_udp_wait
    (driver : device.Device D)
    (tcpMem : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udpMem : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (ts : time.Instant) (dev : D)
    (s : iface.InterfaceOf R MB)
    (set : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (control : Control)
    (joined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses)
    (tIdle : fictionet_layer_tcp.Tcp TM B Runs Rows Owed)
    (offered marked nextUdp : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses)
    (offer : layer.Header (IpSend U32 Unit))
    (initial headerState waiting finalNetwork : Network R MB)
    (lowerOffer : Option (layer.Header fictionet_interface_frames.Device))
    (linkDue : U64) (token : Option U64)
    (related : Related s set control joined)
    (udpReady : (udpLayer udpMem.fictionet_layer_udpmemoryMemoryInst).prepare
      set.udp.udp s.stack.last_now = ok (some offer, offered))
    (tcpIdle : s.stack.turn = .First →
      (tcpLayer tcpMem.fictionet_layer_tcpmemoryMemoryInst).prepare
        set.tcp.host s.stack.last_now = ok (none, tIdle))
    (quiet : (networkTakes R MB).LayerInst.prepare
      ⟨s.stack.link, s.stack.ip, control.networkPending⟩ s.stack.last_now = ok (none, initial))
    (header : (networkTakes R MB).LayerInst.header initial offer.requested = ok (.Later, headerState))
    (want : (networkTakes R MB).LayerInst.want headerState s.stack.last_now offer.requested = ok waiting)
    (resolving : (networkTakes R MB).LayerInst.resolving_v6 waiting offer.requested = ok (token, waiting))
    (recorded : (match (generalizing := false) token with
      | none => ok offered
      | some resolution =>
        (udpLayer udpMem.fictionet_layer_udpmemoryMemoryInst).waiting_for_v6 offered resolution) =
      ok marked)
    (deferred : (udpLayer udpMem.fictionet_layer_udpmemoryMemoryInst).deferred marked s.stack.last_now =
      ok nextUdp)
    (lower : (networkTakes R MB).LayerInst.prepare waiting s.stack.last_now =
      ok (lowerOffer, finalNetwork)) :
    let stack' : Stack R MB :=
      { s.stack with link := waiting.lower, ip := waiting.upper, link_due := linkDue, turn := .First }
    let s' := { s with stack := stack' }
    let set' := { set with
      tcp := { set.tcp with host := tcp_after_preference s.stack.turn set.tcp.host tIdle },
      udp := { set.udp with udp := nextUdp } }
    let control' : Control := { control with networkPending := waiting.pending, transportPending := .Nothing }
    TurnStepJoined driver tcpMem udpMem ts s dev set control joined
      .Retry [] s' dev set' control' (joinedView s' set' control') := by
  dsimp only []
  have hPrep := iface_prepare_udp_wait tcpMem.fictionet_layer_tcpmemoryMemoryInst
    udpMem.fictionet_layer_udpmemoryMemoryInst s.stack set.tcp.host tIdle set.udp.udp offered
    marked nextUdp control.holder control.networkPending control.transportPending offer
    initial headerState waiting finalNetwork lowerOffer udpReady tcpIdle quiet header want
    token resolving recorded deferred lower
  rw [← joinedView, ← related] at hPrep
  refine TurnStepJoined.retry related hPrep rfl ?_ rfl rfl rfl
  simpa only [] using lower

/-- Package a TCP refusal retry (`iface_prepare_tcp_refused`) into `TurnStepJoined.retry`,
tying the split stack's returned `Control` directly to the pre-`lower_step` state. -/
theorem turn_step_retry_tcp_refused
    (driver : device.Device D)
    (tcpMem : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udpMem : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (ts : time.Instant) (dev : D)
    (s : iface.InterfaceOf R MB)
    (set : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (control : Control)
    (joined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses)
    (offered nextTcp : fictionet_layer_tcp.Tcp TM B Runs Rows Owed)
    (uIdle : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses)
    (offer : layer.Header (IpSend U32 Unit))
    (why : fictionet_interface_datagrams.SendRefusal)
    (initial headerState finalNetwork : Network R MB)
    (lowerOffer : Option (layer.Header fictionet_interface_frames.Device))
    (linkDue : U64)
    (related : Related s set control joined)
    (tcpReady : (tcpLayer tcpMem.fictionet_layer_tcpmemoryMemoryInst).prepare
      set.tcp.host s.stack.last_now = ok (some offer, offered))
    (udpIdle : s.stack.turn = .Second →
      (udpLayer udpMem.fictionet_layer_udpmemoryMemoryInst).prepare
        set.udp.udp s.stack.last_now = ok (none, uIdle))
    (quiet : (networkTakes R MB).LayerInst.prepare
      ⟨s.stack.link, s.stack.ip, control.networkPending⟩ s.stack.last_now = ok (none, initial))
    (header : (networkTakes R MB).LayerInst.header initial offer.requested = ok (.Never why, headerState))
    (refused : (tcpLayer tcpMem.fictionet_layer_tcpmemoryMemoryInst).unsent
      offered s.stack.last_now why = ok nextTcp)
    (lower : (networkTakes R MB).LayerInst.prepare headerState s.stack.last_now =
      ok (lowerOffer, finalNetwork)) :
    let stack' : Stack R MB :=
      { s.stack with link := headerState.lower, ip := headerState.upper, link_due := linkDue, turn := .Second }
    let s' := { s with stack := stack' }
    let set' := { set with
      tcp := { set.tcp with host := nextTcp },
      udp := { set.udp with udp := udp_after_preference s.stack.turn set.udp.udp uIdle } }
    let control' : Control := { control with networkPending := headerState.pending, transportPending := .Nothing }
    TurnStepJoined driver tcpMem udpMem ts s dev set control joined
      .Retry [] s' dev set' control' (joinedView s' set' control') := by
  dsimp only []
  have hPrep := iface_prepare_tcp_refused tcpMem.fictionet_layer_tcpmemoryMemoryInst
    udpMem.fictionet_layer_udpmemoryMemoryInst s.stack set.tcp.host offered nextTcp
    set.udp.udp uIdle control.holder control.networkPending control.transportPending offer why
    initial headerState finalNetwork lowerOffer tcpReady udpIdle quiet header refused lower
  rw [← joinedView, ← related] at hPrep
  refine TurnStepJoined.retry related hPrep rfl ?_ rfl rfl rfl
  simpa only [] using lower

/-- Package a UDP refusal retry (`iface_prepare_udp_refused`) into `TurnStepJoined.retry`,
tying the split stack's returned `Control` directly to the pre-`lower_step` state. -/
theorem turn_step_retry_udp_refused
    (driver : device.Device D)
    (tcpMem : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udpMem : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (ts : time.Instant) (dev : D)
    (s : iface.InterfaceOf R MB)
    (set : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (control : Control)
    (joined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses)
    (tIdle : fictionet_layer_tcp.Tcp TM B Runs Rows Owed)
    (offered nextUdp : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses)
    (offer : layer.Header (IpSend U32 Unit))
    (why : fictionet_interface_datagrams.SendRefusal)
    (initial headerState finalNetwork : Network R MB)
    (lowerOffer : Option (layer.Header fictionet_interface_frames.Device))
    (linkDue : U64)
    (related : Related s set control joined)
    (udpReady : (udpLayer udpMem.fictionet_layer_udpmemoryMemoryInst).prepare
      set.udp.udp s.stack.last_now = ok (some offer, offered))
    (tcpIdle : s.stack.turn = .First →
      (tcpLayer tcpMem.fictionet_layer_tcpmemoryMemoryInst).prepare
        set.tcp.host s.stack.last_now = ok (none, tIdle))
    (quiet : (networkTakes R MB).LayerInst.prepare
      ⟨s.stack.link, s.stack.ip, control.networkPending⟩ s.stack.last_now = ok (none, initial))
    (header : (networkTakes R MB).LayerInst.header initial offer.requested = ok (.Never why, headerState))
    (refused : (udpLayer udpMem.fictionet_layer_udpmemoryMemoryInst).unsent
      offered s.stack.last_now why = ok nextUdp)
    (lower : (networkTakes R MB).LayerInst.prepare headerState s.stack.last_now =
      ok (lowerOffer, finalNetwork)) :
    let stack' : Stack R MB :=
      { s.stack with link := headerState.lower, ip := headerState.upper, link_due := linkDue, turn := .First }
    let s' := { s with stack := stack' }
    let set' := { set with
      tcp := { set.tcp with host := tcp_after_preference s.stack.turn set.tcp.host tIdle },
      udp := { set.udp with udp := nextUdp } }
    let control' : Control := { control with networkPending := headerState.pending, transportPending := .Nothing }
    TurnStepJoined driver tcpMem udpMem ts s dev set control joined
      .Retry [] s' dev set' control' (joinedView s' set' control') := by
  dsimp only []
  have hPrep := iface_prepare_udp_refused tcpMem.fictionet_layer_tcpmemoryMemoryInst
    udpMem.fictionet_layer_udpmemoryMemoryInst s.stack set.tcp.host tIdle set.udp.udp offered
    nextUdp control.holder control.networkPending control.transportPending offer why
    initial headerState finalNetwork lowerOffer udpReady tcpIdle quiet header refused lower
  rw [← joinedView, ← related] at hPrep
  refine TurnStepJoined.retry related hPrep rfl ?_ rfl rfl rfl
  simpa only [] using lower

end RetryHandoffs

#print axioms lent_exact_grant
#print axioms lent_denied_none
#print axioms lent_denied_short
#print axioms send_tcp_ip_denied_none_eq
#print axioms send_tcp_ip_denied_short_eq
#print axioms send_tcp_eth_denied_none_eq
#print axioms send_tcp_eth_denied_short_eq
#print axioms send_udp_ip_denied_none_eq
#print axioms send_udp_ip_denied_short_eq
#print axioms send_udp_eth_denied_none_eq
#print axioms send_udp_eth_denied_short_eq
#print axioms turn_step_retry_tcp_wait
#print axioms turn_step_retry_tcp_refused
#print axioms turn_step_retry_udp_wait
#print axioms turn_step_retry_udp_refused

end StackGlue.Poll
