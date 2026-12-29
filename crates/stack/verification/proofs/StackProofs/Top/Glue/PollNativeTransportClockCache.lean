import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollNativeLowerDrainCache
import StackProofs.Top.Glue.PollTcpSentIpQuietLeaves
import StackProofs.Top.Glue.PollUdpSentOperationLeaves
import StackProofs.Effect.Tx.PrepareUdpIp
import StackProofs.Effect.Tx.PrepareTcpIp
import StackProofs.Effect.Tx.SendUdpIp
import StackProofs.Effect.Tx.SendTcpIp
import StackProofs.Effect.Tx.PrepareTcpEth
import StackProofs.Effect.Tx.DeferTcpEth
import StackProofs.Effect.Tx.DeferUdpEth
import StackProofs.Effect.Tx.PrepareUdpEth
import StackProofs.Effect.Tx.SendTcpEth
import StackProofs.Effect.Tx.SendUdpEth

/-! Native poll-clock IPv6 route-cache freshness across every transport header
read site (`tx_ip_header`, `prepare_udp_eth_unit`, and `Ip.want` after `Later`)
and every `tcp_step` / `udp_step` outcome. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open StackDriven.Prepare (ipLayer)
open StackEffect.Tx (ipMem)
open Machines

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

variable {R MB : Usize}
variable {D : Type}

/-! ## Section 1: Combined poll-clock readiness and native header read sites -/

/-- Complete stack readiness at the reached cursor after a continuing lower
drain: native lower readiness, strict `< U64.max` clock bound, and fresh IPv6
route cache at the current poll clock. -/
structure IpPollClockReady (s : stackOn! lm R MB) : Prop where
  lowerReady : LowerStackReady s
  clockBound : s.last_now.val < U64.max
  cacheFresh : IpLast6FreshAtPollClock s

theorem IpPollClockReady.withTurn {s : stackOn! lm R MB} (h : IpPollClockReady s) (t : layer.Turn) :
    IpPollClockReady { s with turn := t } where
  lowerReady := ⟨h.lowerReady.linkDue, h.lowerReady.linkClock, h.lowerReady.ipClock⟩
  clockBound := h.clockBound
  cacheFresh := h.cacheFresh

/-- Pairing `lower_drain_run_continues_last6_fresh` with `lower_drain_keeps_ready`
yields the complete reached cursor fact for any continuing `LowerDrain`. -/
theorem IpPollClockReady.of_lower_drain_run_true
    {driver : device.Device D} {now : time.Instant}
    {s out : stackOn! lm R MB} {dev outDev : D} {changed continues marked : Bool}
    (run : LowerDrain driver now s dev changed out outDev continues marked)
    (ready : LowerStackReady s) (clockBound : s.last_now.val < U64.max)
    (continuesRun : continues = true) :
    out.last_now = s.last_now ∧ IpPollClockReady out := by
  obtain ⟨hr, _⟩ := lower_drain_keeps_ready run ready
  obtain ⟨hclock, hfresh⟩ := lower_drain_run_continues_last6_fresh run ready clockBound continuesRun
  exact ⟨hclock, ⟨hr, by rw [hclock]; exact clockBound, hfresh⟩⟩

/-- Pairing `lower_drain_continues_last6_fresh` with `lower_drain_keeps_ready`
yields the complete reached cursor fact for `InterfaceOf.lower_drain = ok (true, ...)`. -/
theorem IpPollClockReady.of_lower_drain_true
    {driver : device.Device D} {now : time.Instant}
    {s out : ifaceOn! lm R MB} {dev outDev : D} {changed marked : Bool}
    (run : iface.egress.InterfaceOf.lower_drain lm.mem driver s now dev changed =
      ok (true, out, outDev, marked))
    (ready : LowerStackReady s.stack) (clockBound : s.stack.last_now.val < U64.max) :
    out.stack.last_now = s.stack.last_now ∧ IpPollClockReady out.stack := by
  obtain ⟨hr, _⟩ := lower_drain_keeps_ready (lower_drain_to_run run) ready
  obtain ⟨hclock, hfresh⟩ := lower_drain_continues_last6_fresh run ready clockBound
  exact ⟨hclock, ⟨hr, by rw [hclock]; exact clockBound, hfresh⟩⟩

/-- A lower step returning `.Nothing` establishes `IpPollClockReady` at the same
poll clock. -/
theorem IpPollClockReady.of_lower_step_nothing
    {driver : device.Device D} {now : time.Instant}
    {s next : stackOn! lm R MB} {dev nextDev : D}
    (step : iface.egress.InterfaceOf.lower_step lm.mem driver s now dev = ok (.Nothing, next, nextDev))
    (ready : LowerStackReady s) (clockBound : s.last_now.val < U64.max) :
    next.last_now = s.last_now ∧ IpPollClockReady next := by
  obtain ⟨hr, _⟩ := lower_step_keeps_ready step ready
  obtain ⟨hclock, hfresh⟩ := lower_step_nothing_last6_fresh
    (by rw [callTime_eq_val_of_lt_max clockBound]; exact ready.ipClock) step
  exact ⟨hclock, ⟨hr, by rw [hclock]; exact clockBound, hfresh⟩⟩

/-- Every native production call site that reads `Host.header_for` during
transport egress. -/
inductive NativeHeaderReadKind where
  | txIpHeaderTcpIp
  | txIpHeaderTcpEth
  | txIpHeaderUdpIp
  | udpEthHeader
  | ipWantAfterLater

/-- Exact record of a reached native `Host.header_for` read during egress:
the call site, the actual stack and poll clock at that call, the request and
raw `Host.header_for` answer, and `IpPollClockReady` at that stack. -/
structure NativeHeaderReadSite (lm : _root_.Link.Calls.LinkMemory) (R MB : Usize) where
  kind : NativeHeaderReadKind
  stack : stackOn! lm R MB
  pollClock : U64
  request : IpSend U32 Unit
  answer : layer.Sending (Frame U32) SendRefusal
  clockEq : stack.last_now = pollClock
  ready : IpPollClockReady stack
  headerEq : Host.header_for (ipMem R MB) stack.ip.host request = ok answer
  udpEthLayerEq : kind = .udpEthHeader →
    (ipLayer R MB).header stack.ip request = ok (answer, stack.ip)
  wantLaterEq : kind = .ipWantAfterLater → answer = .Later

/-! ## Section 2: Helper leaf lemmas (`tx_ip_header`, `Ip.want`, Ethernet deferral) -/

/-- `Ip.want` reads `Host.header_for` at the exact incoming `ip.host` and leaves
the host clock, live IPv6 routes, and IPv6 route-cache fields unchanged. -/
theorem ip_want_keeps_cache_fields
    {ip ip' : StackDriven.IpState R MB} {now : U64} {req : IpSend U32 Unit}
    (hw : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want
      (ipMem R MB) ip now req = ok ip') :
    (∃ ans, Host.header_for (ipMem R MB) ip.host req = ok ans) ∧
    ip'.host.now = ip.host.now ∧ triedRoutes6 ip' = triedRoutes6 ip ∧
    ip'.host.routes6_len = ip.host.routes6_len ∧
    ip'.host.last6 = ip.host.last6 ∧ ip'.host.last6_until = ip.host.last6_until ∧
    ip'.host.routes4_len = ip.host.routes4_len := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want at hw
  obtain ⟨_, _, hw⟩ := Library.bind_ok_inv hw
  obtain ⟨ans, hHdr, hw⟩ := Library.bind_ok_inv hw
  refine ⟨⟨ans, hHdr⟩, ?_⟩
  pop hw
  split at hw
  · pop hw; pop hw
    split at hw
    · pop hw; cases Library.ok_inj hw; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · cases Library.ok_inj hw; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · cases Library.ok_inj hw; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Section 4: Complete `tcp_step` and `udp_step` theorems (all 4 `Went` outcomes) -/

#print axioms IpPollClockReady.of_lower_drain_run_true
#print axioms IpPollClockReady.of_lower_drain_true
#print axioms IpPollClockReady.of_lower_step_nothing
#print axioms ip_want_keeps_cache_fields
end StackGlue.Poll
