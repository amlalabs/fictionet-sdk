import StackProofs.Top.Glue.PollTcpPublicEgressRetry
import StackProofs.Top.Glue.PollLinkDeviceFramesLower

/-! # The lower calls that follow a TCP `.Retry`

The egress round runs `lower_step` on the stack the `.Retry` returned, and
drains on after a frame was sent. Those calls start from the histories of the
returned stack, and every device write belongs to them. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls IpLayerTop
open FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr E : Type}
variable {linkBase : StackDriven.LinkState} {mtu : U32}
variable {cfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
variable {g4 : List U32} {g6 : List U128} {six : StartSix} {ctor : Whole.State → Prop}

theorem tcp_step_retry_then_lower_step {isIp : Bool} {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s s' : iface.InterfaceOf R MB} {after : Stack R MB} {now : time.Instant} {dev dev' dev'' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {went : iface.Went}
    {pack : LinkBundlePack linkBase mtu E} {laws : LinkStagedClockLaws R MB pack.Rel₁} {target : U64}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    (wants : isIp = false → LinkStagedWant laws)
    (step : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s now dev set = ok (.Retry, s', dev', set'))
    (next : iface.egress.InterfaceOf.lower_step driver s'.stack now dev' = ok (went, after, dev''))
    (lower : ColdWildcardLowerAt pack laws cfg e4 g4 g6 six ctor s.stack target ll lh il ih)
    (ready : LowerStackReady s.stack) (valid : StackUdpSourcesValid s.stack)
    (cache : IpLast6FreshAtPollClock s.stack) :
    ∃ rq le le' lhe ie ihe frames ops,
      TcpRetryReturn pack s.stack s'.stack rq ll le ∧
      ColdWildcardLowerAt pack laws cfg e4 g4 g6 six ctor s'.stack target (ll ++ le) lh il ih ∧
      ColdWildcardLowerCrossed driver now s'.stack after dev' dev'' went lhe ihe frames ∧
      ColdWildcardLowerReturn pack cfg e4 g4 g6 six ctor s'.stack after (ll ++ le) lh il ih le' lhe ie ihe ∧
      LinkDeviceTransmitTrace driver now dev dev'' lhe ops ∧
      ops.map (fun op => op.operation.emitted.val) = frames ∧
      StackUdpSourcesValid after ∧ (went = .Nothing → IpLast6FreshAtPollClock after) := by
  obtain ⟨unit, _, le, _, _, returned, reached, _, _, same, _⟩ :=
    tcp_step_retry_lower_at_of_run wants step lower ready valid cache
  subst same
  have extract : ∃ le' lhe ie ihe frames ops,
      ColdWildcardLowerCrossed driver now s'.stack after dev' dev'' went lhe ihe frames ∧
      ColdWildcardLowerReturn pack cfg e4 g4 g6 six ctor s'.stack after (ll ++ le) lh il ih le' lhe ie ihe ∧
      LinkDeviceTransmitTrace driver now dev' dev'' lhe ops ∧
      ops.map (fun op => op.operation.emitted.val) = frames := by
    rcases reached with staged | aligned
    · exact coldWildcardStaged_lower_step_device_transmit staged returned.ready next
    · exact coldWildcardMany_lower_step_device_transmit aligned returned.ready next
  have clock : s'.stack.ip.host.now.val ≤ callTime s'.stack.last_now := by
    rcases reached with staged | aligned
    · exact staged.clock
    · exact aligned.clock
  obtain ⟨le', lhe, ie, ihe, frames, ops, crossed, after', device, octets⟩ := extract
  obtain ⟨sources, addresses, _⟩ := lower_step_keeps_udp_source_fields next
  refine ⟨unit.requested, le, le', lhe, ie, ihe, frames, ops, returned, reached, crossed, after', device, octets,
    returned.sources.of_cache_eq sources addresses, ?_⟩
  rintro rfl
  exact (lower_step_nothing_last6_fresh clock next).2

theorem tcp_step_retry_then_lower_drain {isIp : Bool} {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s s' : iface.InterfaceOf R MB} {after : Stack R MB} {now : time.Instant} {dev dev' dev'' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {changed continues marked : Bool}
    {pack : LinkBundlePack linkBase mtu E} {laws : LinkStagedClockLaws R MB pack.Rel₁} {target : U64}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    (wants : isIp = false → LinkStagedWant laws)
    (step : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s now dev set = ok (.Retry, s', dev', set'))
    (drain : LowerDrain driver now s'.stack dev' changed after dev'' continues marked)
    (lower : ColdWildcardLowerAt pack laws cfg e4 g4 g6 six ctor s.stack target ll lh il ih)
    (ready : LowerStackReady s.stack) (valid : StackUdpSourcesValid s.stack)
    (cache : IpLast6FreshAtPollClock s.stack) :
    ∃ rq le le' lhe ie ihe frames ops,
      TcpRetryReturn pack s.stack s'.stack rq ll le ∧
      ColdWildcardLowerSteps driver now s'.stack dev' after dev'' continues lhe ihe frames ∧
      ColdWildcardLowerReturn pack cfg e4 g4 g6 six ctor s'.stack after (ll ++ le) lh il ih le' lhe ie ihe ∧
      marked = (changed || !frames.isEmpty) ∧
      LinkDeviceTransmitTrace driver now dev dev'' lhe ops ∧
      ops.map (fun op => op.operation.emitted.val) = frames ∧
      StackUdpSourcesValid after ∧ (continues = true → IpLast6FreshAtPollClock after) := by
  obtain ⟨unit, _, le, _, _, returned, reached, _, _, same, _⟩ :=
    tcp_step_retry_lower_at_of_run wants step lower ready valid cache
  subst same
  have extract : ∃ le' lhe ie ihe frames ops,
      ColdWildcardLowerSteps driver now s'.stack dev' after dev'' continues lhe ihe frames ∧
      ColdWildcardLowerReturn pack cfg e4 g4 g6 six ctor s'.stack after (ll ++ le) lh il ih le' lhe ie ihe ∧
      marked = (changed || !frames.isEmpty) ∧ (continues = true → IpLast6FreshAtPollClock after) ∧
      LinkDeviceTransmitTrace driver now dev' dev'' lhe ops ∧
      ops.map (fun op => op.operation.emitted.val) = frames := by
    rcases reached with staged | aligned
    · exact coldWildcardStaged_lower_drain_device_transmit staged returned.ready drain
    · exact coldWildcardMany_lower_drain_device_transmit aligned returned.ready drain
  obtain ⟨le', lhe, ie, ihe, frames, ops, steps, after', flag, fresh, device, octets⟩ := extract
  obtain ⟨sources, addresses, _⟩ := lower_drain_keeps_udp_source_fields drain
  exact ⟨unit.requested, le, le', lhe, ie, ihe, frames, ops, returned, steps, after', flag, device, octets,
    returned.sources.of_cache_eq sources addresses, fresh⟩

#print axioms tcp_step_retry_then_lower_step
#print axioms tcp_step_retry_then_lower_drain

end StackGlue.Poll
