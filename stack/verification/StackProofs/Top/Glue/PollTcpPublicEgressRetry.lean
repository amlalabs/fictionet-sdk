import StackProofs.Top.Glue.PollTcpPublicEgressRetryEffect
import StackProofs.Top.Glue.PollTcpPublicEgressRetryIp
import StackProofs.Top.Glue.PollTcpPublicEgressRetryLink
import StackProofs.Top.Glue.PollUdpColdWildcardManyStagedPull
import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressTcpLowerUnsent
import LinkLayer.Lemmas.Arp.Hint.Entry

/-! # The reached lower state after a native TCP `.Retry`

From the literal run of `tcp_step`: the native calls of the branch it took,
Link's and IP's histories on the returned stack, and what the next call
needs. The device is not asked, and nothing crosses Link or IP. Only Link's
log can grow, by what its `want` did at the poll clock. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_datagrams (IpSend)
open Machines Machines.Calls IpLayerTop
open FictionetSpec.Ip.Host
open StackGlue (tcpLayer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr E : Type}
variable {linkBase : StackDriven.LinkState} {mtu : U32}
variable {cfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
variable {g4 : List U32} {g6 : List U128} {six : Whole.Six} {ctor : Whole.State → Prop}

/-- The returned stack, and Link's new events `linkEvents`. -/
structure TcpRetryReturn (pack : LinkBundlePack linkBase mtu E) (s s' : Stack R MB)
    (rq : IpSend U32 Unit) (linkLog linkEvents : List E) : Prop where
  effect : TcpRetryEffect s s' rq
  /-- Link's log is unchanged unless Link was asked to wait for a next hop. -/
  linkWrite : (s'.link = s.link ∧ linkEvents = []) ∨
    ∃ hop, StackDriven.Prepare.linkTakes.LayerInst.want s.link s.last_now hop = ok s'.link
  linkAt : pack.r₁.At (pack.r₁.clock linkLog s.last_now) linkEvents
  linkOnTime : OnTime pack.r₁ linkLog linkEvents
    (pack.r₁.clock linkLog s.last_now) (pack.r₁.clock linkLog s.last_now)
  coherent : LinkLayerArp.LinkCoherent s.link → LinkLayerArp.LinkCoherent s'.link
  ready : LowerStackReady s'
  sources : StackUdpSourcesValid s'
  cache : IpLast6FreshAtPollClock s'

private theorem quiet_on_time {E B U W D : Type} {r : Rfc E B U W D} (l : List E) (a : Nat) :
    r.At a [] ∧ OnTime r l [] a a :=
  ⟨(fun _ member => by cases member), (fun recoverable => by simpa using recoverable)⟩

/-- Link's relation after the write, with the events of `want` if it was asked. -/
private theorem TcpRetryEffect.link_return {pack : LinkBundlePack linkBase mtu E} {s s' : Stack R MB}
    {rq : IpSend U32 Unit} (effect : TcpRetryEffect s s' rq) {ll : List E} {lh : List PollLinkEv}
    (link : pack.Rel₁ s.link ll lh) :
    ∃ le, pack.Rel₁ s'.link (ll ++ le) lh ∧
      pack.r₁.At (pack.r₁.clock ll s.last_now) le ∧
      OnTime pack.r₁ ll le (pack.r₁.clock ll s.last_now) (pack.r₁.clock ll s.last_now) ∧
      ((s'.link = s.link ∧ le = []) ∨
        ∃ hop, StackDriven.Prepare.linkTakes.LayerInst.want s.link s.last_now hop = ok s'.link) := by
  rcases effect.linkWrite with kept | ⟨hop, wanted⟩
  · exact ⟨[], by rw [kept, List.append_nil]; exact link, (quiet_on_time ll _).1, (quiet_on_time ll _).2, .inl ⟨kept, rfl⟩⟩
  · obtain ⟨_, le, ran, reached, linkAt, onTime⟩ := pack.m₁.want s.last_now hop link
    cases Library.ok_inj (ran.symm.trans wanted)
    exact ⟨le, reached, linkAt, onTime, .inr ⟨hop, wanted⟩⟩

private theorem TcpRetryEffect.link_return_staged {pack : LinkBundlePack linkBase mtu E}
    {laws : LinkStagedClockLaws R MB pack.Rel₁} {s s' : Stack R MB} {target : U64}
    {rq : IpSend U32 Unit} (effect : TcpRetryEffect s s' rq) {ll : List E} {lh : List PollLinkEv}
    (wants : s'.link ≠ s.link → LinkStagedWant laws)
    (stage : laws.Stage s.link target ll lh) (time : target.val ≤ (Machines.callNow s.last_now).val) :
    ∃ le, (laws.Stage s'.link target (ll ++ le) lh ∨ pack.Rel₁ s'.link (ll ++ le) lh) ∧
      pack.r₁.At (pack.r₁.clock ll s.last_now) le ∧
      OnTime pack.r₁ ll le (pack.r₁.clock ll s.last_now) (pack.r₁.clock ll s.last_now) ∧
      ((s'.link = s.link ∧ le = []) ∨
        ∃ hop, StackDriven.Prepare.linkTakes.LayerInst.want s.link s.last_now hop = ok s'.link) := by
  by_cases kept : s'.link = s.link
  · exact ⟨[], .inl (by rw [kept, List.append_nil]; exact stage),
      (quiet_on_time ll _).1, (quiet_on_time ll _).2, .inl ⟨kept, rfl⟩⟩
  · obtain ⟨hop, wanted⟩ := effect.linkWrite.resolve_left kept
    obtain ⟨_, le, ran, reached, linkAt, onTime⟩ := pack.m₁.want s.last_now hop (laws.at_target stage)
    rw [← wants kept hop stage time, wanted] at ran
    cases Library.ok_inj ran
    exact ⟨le, .inr reached, linkAt, onTime, .inr ⟨hop, wanted⟩⟩

private theorem TcpRetryEffect.returned {pack : LinkBundlePack linkBase mtu E} {s s' : Stack R MB}
    {rq : IpSend U32 Unit} (effect : TcpRetryEffect s s' rq)
    {ll le : List E} {il : List IpNativeRoutedEv} {ih : List IpEv}
    (ready : LowerStackReady s') (valid : StackUdpSourcesValid s) (cache : IpLast6FreshAtPollClock s)
    (ip : IpNativeUnifiedRel cfg e4 g4 g6 six ctor s.ip il ih)
    (clock : s.ip.host.now.val ≤ callTime s.last_now)
    (linkAt : pack.r₁.At (pack.r₁.clock ll s.last_now) le)
    (onTime : OnTime pack.r₁ ll le (pack.r₁.clock ll s.last_now) (pack.r₁.clock ll s.last_now))
    (write : (s'.link = s.link ∧ le = []) ∨
      ∃ hop, StackDriven.Prepare.linkTakes.LayerInst.want s.link s.last_now hop = ok s'.link) :
    TcpRetryReturn pack s s' rq ll le ∧ IpNativeUnifiedRel cfg e4 g4 g6 six ctor s'.ip il ih ∧
      s'.ip.host.now.val ≤ callTime s'.last_now := by
  obtain ⟨lastNow, _, ipNow, _, _, _, sources, addresses, fresh⟩ := effect.cache
  refine ⟨{ effect, linkWrite := write, linkAt, linkOnTime := onTime, ready
            sources := valid.of_cache_eq sources addresses, cache := fresh cache
            coherent := fun coherent => ?_ }, ?_, by rw [ipNow, lastNow]; exact clock⟩
  · rcases write with ⟨kept, _⟩ | ⟨_, wanted⟩
    · rw [kept]; exact coherent
    · exact LinkLayerArp.want_preserves_coherent coherent wanted
  · cases effect with
    | ipWait _ wanted _ _ => exact ip.want_keeps wanted
    | ipRefused _ stack | familyDisabled _ _ stack | linkRefused _ _ stack | linkWait _ _ _ stack =>
      have same : s'.ip = s.ip := (congrArg (fun t : Stack R MB => t.ip) stack :)
      rw [same]; exact ip

/-- From a Link at the time of its history. -/
theorem tcp_step_retry_lower_of_run {isIp : Bool} {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s s' : iface.InterfaceOf R MB} {now : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {pack : LinkBundlePack linkBase mtu E}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    (step : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s now dev set = ok (.Retry, s', dev', set'))
    (lower : ColdWildcardIngressLower pack cfg e4 g4 g6 six ctor s.stack ll lh il ih)
    (ready : LowerStackReady s.stack) (valid : StackUdpSourcesValid s.stack)
    (cache : IpLast6FreshAtPollClock s.stack) :
    ∃ unit offered le,
      (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).prepare set.tcp.host s.stack.last_now =
        ok (some unit, offered) ∧
      TcpRetryOps driver tcp udp isIp s s' now dev dev' set set' ∧
      TcpRetryReturn pack s.stack s'.stack unit.requested ll le ∧
      ColdWildcardIngressLower pack cfg e4 g4 g6 six ctor s'.stack (ll ++ le) lh il ih ∧
      s' = { s with stack := s'.stack } ∧
      set' = { set with tcp := { set.tcp with host := set'.tcp.host } } ∧
      dev' = dev ∧ LinkDeviceTransmitTrace driver now dev dev' [] [] := by
  have ops := tcp_step_retry_operations step
  obtain ⟨unit, offered, prepared, effect, _⟩ := ops.effect
  obtain ⟨le, link, linkAt, onTime, write⟩ := effect.link_return lower.link
  obtain ⟨returned, ip, clock⟩ := effect.returned (tcp_step_retry_ready isIp driver tcp udp step ready).1
    valid cache lower.ip lower.clock linkAt onTime write
  obtain ⟨_, _, _, iface, _, _, _, sockets, _, _⟩ := tcp_step_retry_frame_and_handoff_state step
  obtain ⟨dev, trace⟩ := tcp_step_unasked_device_of_run isIp driver tcp udp step (.inr rfl)
  exact ⟨unit, offered, le, prepared, ops, returned, ⟨link, ip, clock⟩, iface, sockets, dev, trace⟩

/-- From a Link whose clock may be behind its history. On bare IP Link is not
asked, so `wants` is needed on Ethernet only. -/
theorem tcp_step_retry_lower_at_of_run {isIp : Bool} {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s s' : iface.InterfaceOf R MB} {now : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {pack : LinkBundlePack linkBase mtu E} {laws : LinkStagedClockLaws R MB pack.Rel₁} {target : U64}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    (wants : isIp = false → LinkStagedWant laws)
    (step : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s now dev set = ok (.Retry, s', dev', set'))
    (lower : ColdWildcardLowerAt pack laws cfg e4 g4 g6 six ctor s.stack target ll lh il ih)
    (ready : LowerStackReady s.stack) (valid : StackUdpSourcesValid s.stack)
    (cache : IpLast6FreshAtPollClock s.stack) :
    ∃ unit offered le,
      (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).prepare set.tcp.host s.stack.last_now =
        ok (some unit, offered) ∧
      TcpRetryOps driver tcp udp isIp s s' now dev dev' set set' ∧
      TcpRetryReturn pack s.stack s'.stack unit.requested ll le ∧
      ColdWildcardLowerAt pack laws cfg e4 g4 g6 six ctor s'.stack target (ll ++ le) lh il ih ∧
      s' = { s with stack := s'.stack } ∧
      set' = { set with tcp := { set.tcp with host := set'.tcp.host } } ∧
      dev' = dev ∧ LinkDeviceTransmitTrace driver now dev dev' [] [] := by
  rcases lower with staged | aligned
  · have ops := tcp_step_retry_operations step
    obtain ⟨unit, offered, prepared, effect, bare⟩ := ops.effect
    obtain ⟨le, link, linkAt, onTime, write⟩ := effect.link_return_staged
      (fun asked => wants (by
        cases isIp with
        | false => rfl
        | true => exact (asked (bare rfl)).elim)) staged.link staged.targetTime
    obtain ⟨returned, ip, clock⟩ := effect.returned (tcp_step_retry_ready isIp driver tcp udp step ready).1
      valid cache staged.ip staged.clock linkAt onTime write
    obtain ⟨_, _, _, iface, _, _, _, sockets, _, _⟩ := tcp_step_retry_frame_and_handoff_state step
    obtain ⟨dev, trace⟩ := tcp_step_unasked_device_of_run isIp driver tcp udp step (.inr rfl)
    refine ⟨unit, offered, le, prepared, ops, returned, ?_, iface, sockets, dev, trace⟩
    rcases link with stage | reached
    · exact .inl ⟨stage, effect.cache.1.symm ▸ staged.targetTime, ip, clock⟩
    · exact .inr ⟨reached, ip, clock⟩
  · obtain ⟨unit, offered, le, prepared, ops, returned, reached, rest⟩ :=
      tcp_step_retry_lower_of_run step aligned ready valid cache
    exact ⟨unit, offered, le, prepared, ops, returned, .inr reached, rest⟩

#print axioms tcp_step_retry_lower_of_run
#print axioms tcp_step_retry_lower_at_of_run

end StackGlue.Poll
