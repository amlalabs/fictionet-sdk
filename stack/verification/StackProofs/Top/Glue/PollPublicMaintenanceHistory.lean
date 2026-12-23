import StackProofs.Top.Glue.PollPublicMaintenanceLower
import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingPublicIngress

/-! # A public `poll_maintenance` call between other calls

The call takes no device and no socket set. Around it, both stay as they were.
A socket that waits for a lookup the call discarded still waits. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls Machines.Storage
open StackEffect
open IpLayerTop FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {E : Type} {linkBase : StackDriven.LinkState} {mtu : U32}
variable {cfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
variable {g4 : List U32} {g6 : List U128} {six : StartSix} {ctor : Whole.State → Prop}
variable {pack : LinkBundlePack linkBase mtu E} {laws : LinkStagedClockLaws R MB pack.Rel₁}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr

/-- Every history at the one state the call returns. The socket history, with
its waits and its logs, is the one from before the call, and the joined layers
differ in Link and IP alone. -/
theorem public_maintenance_history
    (hands : HandsOff (fun link h => ∃ l, pack.Rel₁ link l h) (evidenceOk (some (linkSixNoticeMtuOk mtu))))
    (ipMtu : cfg.mtu.val = mtu.val)
    {tcp : sockets.TcpMemory TM TE B G C O}
    {start : State} {final : iface.InterfaceOf R MB}
    {finalSockets : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {timestamp : time.Instant} {target : U64}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {history : ColdWildcardResolvingHistory}
    {control : Control} {joined : Joined R MB TM UM B G C O U P Rows Addr}
    (live : ColdWildcardLowerAt pack laws cfg e4 g4 g6 six ctor start.ifaceState.stack target ll lh il ih)
    (linkTime : start.ifaceState.stack.link.now.val ≤ callTime start.ifaceState.stack.last_now)
    (valid : StackUdpSourcesValid start.ifaceState.stack)
    (maxTime : start.ifaceState.stack.last_now ≤ facade.MAX_INSTANT_MS)
    (timeRead : fictionet_core.clock.micros_to_ms start.ifaceState.now.micros = ok start.ifaceState.stack.last_now)
    (sockets : history.At udp c₀ facts₀ n start.sockets)
    (related : Related start.ifaceState start.sockets control joined)
    (run : iface.InterfaceOf.poll_maintenance tcp udp start.ifaceState timestamp start.sockets =
      ok (final, finalSockets)) :
    ∃ timed configured records lower changed target' le ie ihe,
      PublicMaintenanceRun start.ifaceState timestamp timed configured records lower changed final ∧
      ColdWildcardLowerAt pack laws cfg e4 g4 g6 six ctor (start.maintained final finalSockets).ifaceState.stack target'
        (ll ++ le) (lh ++ maintenanceLinkEvents records) (il ++ ie) (ih ++ ihe) ∧
      MaintenanceIpEvents records ihe ∧
      (start.maintained final finalSockets).dev = start.dev ∧
      (start.maintained final finalSockets).sockets = clockedSockets start.sockets timed.stack.last_now ∧
      history.At udp c₀ facts₀ n (start.maintained final finalSockets).sockets ∧
      Related (start.maintained final finalSockets).ifaceState (start.maintained final finalSockets).sockets control
        { joined with lower := { joined.lower with lower := final.stack.link, upper := final.stack.ip } } := by
  obtain ⟨timed, configured, records, lower, changed, target', le, ie, ihe, stages, reached, events, _⟩ :=
    public_maintenance_lower hands ipMtu live linkTime valid maxTime timeRead run
  have clockedEq : finalSockets = clockedSockets start.sockets timed.stack.last_now := by
    obtain ⟨_, _, _, _, _, stages₁, hss⟩ := public_maintenance_iff.mp run
    rw [hss, ← stages₁.fields.2.2.2.1, stages.fields.2.2.2.1]
  subst clockedEq
  refine ⟨timed, configured, records, lower, changed, target', le, ie, ihe, stages, reached, events, rfl, rfl,
    sockets, ?_⟩
  obtain ⟨_, _, _, _, turn, _⟩ := stages.fields
  refine Related.frame related
    (fun view => { view with lower := { view.lower with lower := final.stack.link, upper := final.stack.ip } }) ?_
  simp only [joinedView, EgressState.maintained, turn]

#print axioms public_maintenance_history

end StackGlue.Poll
