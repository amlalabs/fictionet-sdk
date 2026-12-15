import LayerRfc.Calls
import LayerJoin.Pair.Merge
import StackProofs.Top.Glue.PollLowerRun
import StackProofs.Top.Glue.PollTxTrace
import StackProofs.Top.Glue.PollWake
import StackProofs.Top.Glue.PollPublicRun

/-! Connect completed poll calls to the reachability used by the composed RFC theorem. -/

open Aeneas Aeneas.Std Result fictionet_stack
open Machines Machines.Calls
open fictionet_core
open StackDriven.Prepare (transportsTakes transportsLearns networkTakes networkTold)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst

/-- The joined layer reached by native poll, with the caller's socket API. -/
abbrev pollTakes
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (R MB : Usize) :=
  let t := tcp.fictionet_layer_tcpmemoryMemoryInst
  let u := udp.fictionet_layer_udpmemoryMemoryInst
  layer.Chain.Insts.Fictionet_coreLayerTakes
    (transportsTakes t u) (transportsTakes t u).LayerInst
    (networkTakes R MB) (networkTold R MB) (transportsLearns t u)

abbrev PollReach
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {Q A : Type} (api : Api Layers Q A) (initial current : Layers) :=
  Reach (pollTakes tcp udp R MB) api
    (pairBackUp (fun _ _ => True) (fun _ _ => True)) initial
    (pairSized (fun _ _ => True) (fun _ _ => True)) current

/-- TX denial retains the prepared state. A granted lower frame extends
the joined history with the prepare and its exact-length emit. -/
theorem lower_transmit_reaches {before after : Point} {initial : Layers}
    {Q A : Type} {api : Api Layers Q A} {went : iface.Went} {frame : Option (Slice U8)}
    (run : PollReach tcp udp api initial before.joined)
    (step : LowerCall driver now Tcp Udp before went frame after)
    (transmitted : went ≠ .Nothing) :
    PollReach tcp udp api initial after.joined := by
  cases step with
  | idle => exact (transmitted rfl).elim
  | denied _ prepared => exact Reach.prepare run prepared
  | sent _ prepared size _ grant emitted =>
    refine Reach.emit run prepared ?_ emitted
    exact congrArg (fun len : Usize => len.val) (grant.trans size.symm)

/-- A transport device call advances the joined history through the
matched prepare and, on grant, an emit at that prepare's exact length. -/
theorem turn_transmit_reaches
    {before after : Point} {initial : Layers}
    {Q A : Type} {api : Api Layers Q A} {went : iface.Went} {frames : List (FrameOp D)}
    (run : PollReach tcp udp api initial before.joined)
    (step : TurnStepJoined driver tcp udp now before.concrete.ifaceState before.concrete.dev
      before.concrete.sockets before.control before.joined went frames
      after.concrete.ifaceState after.concrete.dev after.concrete.sockets after.control after.joined)
    (attempted : went = .Sent ∨ went = .Full) :
    PollReach tcp udp api initial after.joined ∧
      TxDeviceTrace driver now before.concrete.dev frames after.concrete.dev := by
  refine ⟨?_, turn_step_tx_trace step⟩
  rcases before with ⟨⟨state, dev, sockets⟩, control, joined⟩
  rcases after with ⟨⟨stateOut, devOut, socketsOut⟩, controlOut, joinedOut⟩
  cases step with
  | sent _ prepared _ _ _ grant emitted _ _ _ =>
    exact Reach.emit run prepared (congrArg (fun len : Usize => len.val) grant) emitted
  | fullNone _ prepared _ _ _ _ | fullShort _ prepared _ _ _ _ _ =>
    exact Reach.prepare run prepared
  | retry | nothingJoined | nothingHalf =>
    rcases attempted with impossible | impossible <;> cases impossible

#print axioms turn_transmit_reaches

/-- Post-poll wake at the no-wake sentinel, read from the returned joined
state after the closing socket sweep. -/
theorem public_poll_no_wake
    {start out : State} {timestamp : time.Instant} {answer : iface.PollResult}
    {control : Control} {joined : Layers}
    (returned : iface.InterfaceOf.poll driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple))
    (related : Related out.ifaceState out.sockets control joined)
    (tcpIdle : out.sockets.tcp.count = 0#usize → out.sockets.tcp.pending = false →
      fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
        Tcp out.sockets.tcp.host = ok core.num.U64.MAX)
    (udpIdle : out.sockets.udp.count = 0#usize →
      fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
        Udp out.sockets.udp.udp = ok core.num.U64.MAX)
    (wake : ifaceWake Tcp Udp R MB joined = ok core.num.U64.MAX) :
    iface.InterfaceOf.poll driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple) ∧
    iface.InterfaceOf.poll_at tcp udp out.ifaceState timestamp out.sockets = ok (none, out.ifaceState) ∧
    iface.InterfaceOf.poll_delay tcp udp out.ifaceState timestamp out.sockets = ok (none, out.ifaceState) :=
  ⟨returned, poll_at_none_of_joined_max tcp udp _ _ _ _ _ related tcpIdle udpIdle wake,
    poll_delay_none_of_joined_max tcp udp _ _ _ _ _ related tcpIdle udpIdle wake⟩

/-- Append the joined calls of one poll to an earlier open-API run. -/
theorem PollReach.append {Q A : Type} {api : Api Layers Q A}
    {initial start out : Layers}
    (earlier : PollReach tcp udp api initial start)
    (calls : PollReach tcp udp api start out) :
    PollReach tcp udp api initial out := by
  refine Reach.oneCall calls earlier ?_
  intro before after tick kind reached call
  cases call with
  | arrive ran released => exact .arrive reached ran released
  | refused ran back refused => exact .refused reached ran back refused
  | release ran released => exact .release reached ran released
  | heldRefused ran held backed refused released => exact .heldRefused reached ran held backed refused released
  | call admitted ran => exact .call reached admitted ran
  | pull ran => exact .pull reached ran
  | pulledRefused ran backed refused => exact .pulledRefused reached ran backed refused
  | want ran => exact .want reached ran
  | prepare ran => exact .prepare reached ran
  | emit prepared size emitted => exact .emit reached prepared size emitted
  | unsent prepared refused => exact .unsent reached prepared refused
  | deferred prepared postponed => exact .deferred reached prepared postponed
  | wrap header size fits wrapped => exact .wrap reached header size fits wrapped

/-- Apply the composed RFC theorem to a matched public poll. The matching
premise is the outstanding correspondence from the staged native calls
to the joined call history. -/
theorem public_poll_rfc_of_joined_calls
    {Q A : Type} {api : Api Layers Q A} {rfc : Layers → Prop}
    {initial joined : Layers} {start out : State}
    {timestamp : time.Instant} {answer : iface.PollResult}
    (prior : PollReach tcp udp api initial joined)
    (headline : ∀ final, PollReach tcp udp api initial final → rfc final)
    (returned : iface.InterfaceOf.poll driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple))
    (matched : ∀ input mid changed swept,
      pollBeforeEgress driver tcp udp start timestamp = ok input →
      EgressLoopRun driver input.now tcp udp input.isIp input.udpEmpty input.state mid input.received changed →
      sockets.upper.SocketSet.finish_egress_poll tcp udp mid.sockets = ok (swept, out.sockets) →
      mid.ifaceState = out.ifaceState → mid.dev = out.dev →
      ∃ control final, PollReach tcp udp api joined final ∧
        Related out.ifaceState out.sockets control final) :
    ∃ input frames control final,
      pollBeforeEgress driver tcp udp start timestamp = ok input ∧
      RxDeviceTrace driver input.now start.dev frames input.state.dev ∧
      input.received = !frames.isEmpty ∧ Related out.ifaceState out.sockets control final ∧ rfc final := by
  obtain ⟨input, mid, changed, swept, prepared, egress, sweep, _, ifaceEq, devEq⟩ :=
    (public_poll_run_iff driver tcp udp start out timestamp answer).1 returned
  obtain ⟨frames, received, observed⟩ := poll_before_egress_observes_rx driver tcp udp prepared
  obtain ⟨control, final, reached, related⟩ := matched input mid changed swept prepared egress sweep ifaceEq devEq
  exact ⟨input, frames, control, final, prepared, received, observed, related, headline final (PollReach.append prior reached)⟩

#print axioms public_poll_rfc_of_joined_calls

#print axioms lower_transmit_reaches
#print axioms public_poll_no_wake

end StackGlue.Poll
