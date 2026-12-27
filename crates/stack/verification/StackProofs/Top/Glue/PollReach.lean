import LayerRfc.Calls
import LayerJoin.Pair.Merge
import LayerJoin.ChainIdle
import StackProofs.Top.Glue.PollLowerRun
import StackProofs.Top.Glue.PollQuietRows
import StackProofs.Top.Glue.PollTxTrace
import StackProofs.Top.Glue.PollWake
import StackProofs.Top.Glue.PollPublicRun

/-! Connect completed poll calls to the reachability used by the composed RFC theorem. -/

open Aeneas Aeneas.Std Result fictionet_stack
open Machines Machines.Calls
open fictionet_core
open StackDriven.Prepare (chainPrepare ifacePrepare prepare_network_first transportsTakes transportsLearns networkTakes networkTold)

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
local notation "rowOps" => tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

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

/-- A transport-only send advances the poll reach using the offered room and
actual assembled payload, even when the lower layers still have work. -/
theorem scheduled_upper_send_reaches
    {Q A : Type} {api : Api Layers Q A} {initial before after : Layers} {tick : U64}
    {room assembled : Slice U8} {bytes : List U8}
    (reach : PollReach tcp udp (chainScheduleApi (networkTakes R MB)
      (transportsTakes Tcp Udp).LayerInst api) initial before)
    (send : scheduledUpperSend (networkTakes R MB).LayerInst (transportsTakes Tcp Udp).LayerInst
      before tick room assembled = ok (some (after, bytes))) :
    PollReach tcp udp (chainScheduleApi (networkTakes R MB) (transportsTakes Tcp Udp).LayerInst api) initial after :=
  Reach.call (now := tick) (q := .inr (.sendUpper tick room assembled)) (x := .inr true)
    reach ⟨after, bytes, send⟩ (chainScheduleApi.call_send_upper send)

#print axioms scheduled_upper_send_reaches

/-- Record the upper reservation when the device did not lend a usable frame. -/
theorem scheduled_upper_reservation_reaches
    {Q A : Type} {api : Api Layers Q A} {initial before after : Layers} {tick : U64} {grant : Usize}
    (reach : PollReach tcp udp (chainScheduleApi (networkTakes R MB)
      (transportsTakes Tcp Udp).LayerInst api) initial before)
    (reserved : scheduledUpperReserve (networkTakes R MB).LayerInst (transportsTakes Tcp Udp).LayerInst
      before tick = ok (some (after, grant))) :
    PollReach tcp udp (chainScheduleApi (networkTakes R MB) (transportsTakes Tcp Udp).LayerInst api) initial after :=
  Reach.call (now := tick) (q := .inr (.reserveUpper tick)) (x := .inr true)
    reach ⟨after, grant, reserved⟩ (chainScheduleApi.call_reserve_upper reserved)

#print axioms scheduled_upper_reservation_reaches

/-- Record the transport writeback before replaying the following lower call. -/
theorem scheduled_upper_retry_reaches
    {Q A : Type} {api : Api Layers Q A} {initial before after : Layers} {tick : U64}
    (reach : PollReach tcp udp (chainScheduleApi (networkTakes R MB)
      (transportsTakes Tcp Udp).LayerInst api) initial before)
    (retry : scheduledUpperRetry (networkTakes R MB).LayerInst (transportsTakes Tcp Udp).LayerInst
      before tick = ok (some after)) :
    PollReach tcp udp (chainScheduleApi (networkTakes R MB) (transportsTakes Tcp Udp).LayerInst api) initial after :=
  Reach.call (now := tick) (q := .inr (.retryUpper tick)) (x := .inr true)
    reach ⟨after, retry⟩ (chainScheduleApi.call_retry_upper retry)

#print axioms scheduled_upper_retry_reaches

/-- The staged transport emitter supplies the room and assembled packet for
a scheduled send, including padding in the transmitted frame. -/
theorem scheduled_upper_send_of_iface_emit
    {before : Layers} {tick : U64} {total : Usize}
    {upperPrepared upperWritten : TransportPair TM UM B G C O U P Rows Addr}
    {lowerPrepared lowerWritten : Network R MB}
    {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {outer : layer.Header fictionet_interface_frames.Device}
    {input frame : Slice U8}
    (prepared : (transportsTakes Tcp Udp).LayerInst.prepare before.upper tick =
      ok (some unit, upperPrepared))
    (header : (networkTakes R MB).LayerInst.header before.lower unit.requested =
      ok (.Now outer, lowerPrepared))
    (totalLen : total.val = outer.len.val + unit.len.val)
    (inputLen : input.length = max total.val outer.least.val)
    (emitLength : ∀ {room payload state},
      room.length = unit.len.val →
      (transportsTakes Tcp Udp).LayerInst.emit upperPrepared tick room = ok (state, payload) →
      payload.length = room.length)
    (wrapLength : ∀ {assembled wrapped state},
      assembled.length = total.val →
      (networkTakes R MB).LayerInst.wrap lowerPrepared tick unit.requested assembled = ok (state, wrapped) →
      wrapped.length = assembled.length)
    (emitted : StackDriven.Prepare.ifaceEmit Tcp Udp R MB
      ⟨lowerPrepared, upperPrepared, .Upper outer.len unit.requested total⟩ tick input =
        ok (⟨lowerWritten, upperWritten, .Nothing⟩, frame)) :
    ∃ room assembled,
      scheduledUpperSend (networkTakes R MB).LayerInst (transportsTakes Tcp Udp).LayerInst
        before tick room assembled = ok (some (⟨lowerWritten, upperWritten, .Nothing⟩, frame.val)) := by
  unfold StackDriven.Prepare.ifaceEmit layer.Chain.Insts.Fictionet_coreLayerLayer.emit at emitted
  obtain ⟨⟨lower, upper, pending, bytes⟩, ran, result⟩ := Library.bind_ok_inv emitted
  have equal := Library.ok_inj result
  have chain := congrArg Prod.fst equal
  have frameEq := congrArg Prod.snd equal
  have lowerEq := congrArg (fun s : Layers => s.lower) chain
  have upperEq := congrArg (fun s : Layers => s.upper) chain
  have pendingEq := congrArg (fun s : Layers => s.pending) chain
  dsimp only at lowerEq upperEq pendingEq frameEq
  rw [lowerEq, upperEq, pendingEq, frameEq] at ran
  exact scheduledUpperSend.of_emit_through prepared header totalLen inputLen emitLength wrapLength ran

#print axioms scheduled_upper_send_of_iface_emit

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
  | denied _ _ prepared => exact Reach.prepare run prepared
  | sent _ _ prepared size _ grant emitted =>
    refine Reach.emit run prepared ?_ emitted
    exact congrArg (fun len : Usize => len.val) (grant.trans size.symm)

/-- A cached TCP wake and an empty UDP prepare extend the history with
one quiet prepare that includes the network and both transport writebacks. -/
theorem skipped_tcp_prepare_reaches
    {before after : Point} {initial : Layers}
    {Q A : Type} {api : Api Layers Q A} {wake : U64}
    {nextUdp : fictionet_layer_udp.Udp UM U P Rows Addr}
    (rowsLaw : Machines.Storage.RowsLawful rowOps)
    (run : PollReach tcp udp api initial before.joined)
    (related : RelatedByRows rowOps before.concrete.ifaceState before.concrete.sockets
      before.control before.joined)
    (lower : LowerCall driver now Tcp Udp before .Nothing none after)
    (afterRelated : RelatedByRows rowOps after.concrete.ifaceState after.concrete.sockets
      after.control after.joined)
    (fast : fictionet_layer_tcp.Tcp.single_row_idle_wake Tcp before.concrete.sockets.tcp.host = ok wake)
    (nonzero : wake ≠ 0#u64) (early : before.concrete.ifaceState.stack.last_now < wake)
    (hostEarly : before.concrete.sockets.tcp.host.clock < wake)
    (noReservation : before.concrete.sockets.tcp.host.prepared = .Nothing)
    (udpIdle : (udpLayer Udp).prepare before.concrete.sockets.udp.udp
      before.concrete.ifaceState.stack.last_now = ok (none, nextUdp)) :
    ∃ joined, PollReach tcp udp api initial joined ∧
      RelatedByRows rowOps after.concrete.ifaceState
        { before.concrete.sockets with udp := { before.concrete.sockets.udp with udp := nextUdp } }
        { before.control with networkPending := after.control.networkPending, transportPending := .Nothing }
        joined := by
  cases lower with
  | idle _ prepare upper _ _ =>
    have nextLower : after.joined.lower = ⟨after.concrete.ifaceState.stack.link,
        after.concrete.ifaceState.stack.ip, after.control.networkPending⟩ :=
      congrArg (fun state : Layers => state.lower) afterRelated.2
    rw [nextLower] at prepare
    have firstTurn : before.joined.upper.turn = before.concrete.ifaceState.stack.turn :=
      congrArg (fun state : Layers => state.upper.turn) related.2
    have lastTurn : after.joined.upper.turn = after.concrete.ifaceState.stack.turn :=
      congrArg (fun state : Layers => state.upper.turn) afterRelated.2
    have turn := lastTurn.symm.trans
      ((congrArg (fun pair => pair.turn) upper).trans firstTurn)
    obtain ⟨joined, prepared, kept⟩ := prepare_after_skipped_tcp rowsLaw related prepare turn
      fast nonzero early hostEarly noReservation udpIdle
    exact ⟨joined, Reach.prepare run prepared, kept⟩

#print axioms skipped_tcp_prepare_reaches

/-- A transport device call advances the joined history through the
matched prepare and, on grant, an emit at that prepare's exact length. -/
theorem turn_transmit_reaches
    {before after : Point} {initial : Layers}
    {Q A : Type} {api : Api Layers Q A} {went : iface.Went} {frames : List (FrameOp D)}
    (run : PollReach tcp udp api initial before.joined)
    {relatedState : TurnRelation R MB TM UM TE UE B G C O U P Rows Addr}
    (step : TransportStep driver tcp udp now relatedState before.concrete.ifaceState before.concrete.dev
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

private theorem joined_eq_of_calls {left right : Joined R MB TM UM B G C O U P Rows Addr}
    (lower : left.lower = right.lower) (upper : left.upper = right.upper)
    (pending : left.pending = right.pending) : left = right := by
  cases left
  cases right
  cases lower
  cases upper
  cases pending
  rfl

/-- A transport retry already includes the second network prepare in
its joined answer. When native egress next attempts that lower frame,
extend the joined history using the existing prepare at the same tick. -/
theorem retry_then_lower_transmit_reaches
    {before mid after : Point} {initial : Layers}
    {Q A : Type} {api : Api Layers Q A} {went : iface.Went} {frame : Option (Slice U8)}
    (run : PollReach tcp udp api initial before.joined)
    (retry : TurnStepJoinedByRows driver tcp udp now before.concrete.ifaceState before.concrete.dev
      before.concrete.sockets before.control before.joined .Retry []
      mid.concrete.ifaceState mid.concrete.dev mid.concrete.sockets mid.control mid.joined)
    (clock : mid.concrete.ifaceState.stack.last_now = before.concrete.ifaceState.stack.last_now)
    (lower : LowerCall driver now Tcp Udp mid went frame after)
    (attempted : went ≠ .Nothing) :
    ∃ ops, PollReach tcp udp api initial after.joined ∧
      TxDeviceTrace driver now before.concrete.dev ops after.concrete.dev ∧
      ops.map FrameOp.bytes = frame.toList := by
  obtain ⟨header, network, ready⟩ := lower_attempted_network_prepare lower attempted
  obtain ⟨ops, observed, bytes⟩ := lower_call_tx_trace lower
  refine ⟨ops, ?_, by simpa only [List.nil_append] using (turn_step_tx_trace retry).append observed, bytes⟩
  rcases before with ⟨⟨s, dev, sockets⟩, control, joined⟩
  rcases mid with ⟨⟨sMid, devMid, socketsMid⟩, controlMid, joinedMid⟩
  cases retry with
  | retry _ first related split upper pending _ =>
    have networkState : joinedMid.lower = ⟨sMid.stack.link, sMid.stack.ip, controlMid.networkPending⟩ :=
      congrArg (fun state : Layers => state.lower) related.2
    rw [← networkState, ← clock] at split
    obtain ⟨rfl, sameNetwork⟩ := Prod.mk.inj (Library.ok_inj (ready.symm.trans split))
    have restarted : ifacePrepare Tcp Udp R MB joinedMid sMid.stack.last_now =
        ok (some header, ⟨network, joinedMid.upper, .Lower⟩) := by
      cases joinedMid
      exact prepare_network_first Tcp Udp R MB _ _ _ _ _ _ ready
    have first : ifacePrepare Tcp Udp R MB joined s.stack.last_now =
        ok (some header, ⟨network, joinedMid.upper, .Lower⟩) := by
      rw [first]
      exact congrArg (fun state : Layers => ok (some header, state))
        (joined_eq_of_calls sameNetwork.symm upper pending)
    cases lower with
    | idle => exact (attempted rfl).elim
    | denied _ _ prepared =>
      have same := Library.ok_inj (restarted.symm.trans prepared)
      obtain ⟨_, sameState⟩ := Prod.mk.inj same
      rw [← sameState]
      exact Reach.prepare run first
    | sent _ _ prepared size _ grant emitted =>
      have same := Library.ok_inj (restarted.symm.trans prepared)
      obtain ⟨sameHeader, sameState⟩ := Prod.mk.inj same
      cases sameHeader
      rw [← sameState, clock] at emitted
      exact Reach.emit run first (congrArg (fun len : Usize => len.val) (grant.trans size.symm)) emitted

#print axioms retry_then_lower_transmit_reaches

/-- A transport retry followed by a quiet lower prepare is one joined
prepare. Its lower writeback and cleared outer reservation are both kept. -/
theorem retry_then_lower_idle_reaches
    {before mid after : Point} {initial : Layers}
    {Q A : Type} {api : Api Layers Q A}
    (run : PollReach tcp udp api initial before.joined)
    (retry : TurnStepJoinedByRows driver tcp udp now before.concrete.ifaceState before.concrete.dev
      before.concrete.sockets before.control before.joined .Retry []
      mid.concrete.ifaceState mid.concrete.dev mid.concrete.sockets mid.control mid.joined)
    (clock : mid.concrete.ifaceState.stack.last_now = before.concrete.ifaceState.stack.last_now)
    (lower : LowerCall driver now Tcp Udp mid .Nothing none after) :
    PollReach tcp udp api initial after.joined ∧
      TxDeviceTrace driver now before.concrete.dev [] after.concrete.dev := by
  obtain ⟨ops, observed, bytes⟩ := lower_call_tx_trace lower
  have noFrames : ops = [] := by
    cases ops with
    | nil => rfl
    | cons _ _ => cases bytes
  subst ops
  refine ⟨?_, (turn_step_tx_trace retry).append observed⟩
  rcases before with ⟨⟨s, dev, sockets⟩, control, joined⟩
  rcases mid with ⟨⟨sMid, devMid, socketsMid⟩, controlMid, joinedMid⟩
  cases retry with
  | retry _ first related split upper pending cleared =>
    cases lower with
    | idle _ chain upperIdle pendingIdle _ =>
      have networkState : joinedMid.lower = ⟨sMid.stack.link, sMid.stack.ip, controlMid.networkPending⟩ :=
        congrArg (fun state : Layers => state.lower) related.2
      rw [← networkState, ← clock] at split
      obtain ⟨rfl, sameNetwork⟩ := Prod.mk.inj (Library.ok_inj (chain.symm.trans split))
      have pendingMid : joinedMid.pending = .Nothing :=
        (congrArg (fun state : Layers => state.pending) related.2).trans cleared
      have same := joined_eq_of_calls sameNetwork.symm (upper.trans upperIdle.symm)
        (pending.trans (pendingIdle.trans pendingMid).symm)
      exact Reach.prepare run (first.trans (congrArg (fun state : Layers => ok (none, state)) same))

#print axioms retry_then_lower_idle_reaches

/-- Post-poll wake at the no-wake sentinel, read from the returned joined
state after the closing socket sweep. -/
theorem public_poll_no_wake
    {start out : State} {timestamp : time.Instant} {answer : iface.PollResult}
    {control : Control} {joined : Layers}
    (returned : iface.InterfaceOf.poll driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple))
    (related : RelatedByRows rowOps out.ifaceState out.sockets control joined)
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
      sockets.upper.SocketSet.end_egress_poll tcp udp mid.sockets mid.ifaceState.stack.last_now = ok (swept, out.sockets) →
      mid.ifaceState = out.ifaceState → mid.dev = out.dev →
      ∃ control final, PollReach tcp udp api joined final ∧
        RelatedByRows rowOps out.ifaceState out.sockets control final) :
    ∃ input frames control final,
      pollBeforeEgress driver tcp udp start timestamp = ok input ∧
      RxDeviceTrace driver input.now start.dev frames input.state.dev ∧
      input.received = !frames.isEmpty ∧ RelatedByRows rowOps out.ifaceState out.sockets control final ∧ rfc final := by
  obtain ⟨input, mid, changed, swept, prepared, egress, sweep, _, ifaceEq, devEq⟩ :=
    (public_poll_run_iff driver tcp udp start out timestamp answer).1 returned
  obtain ⟨frames, received, observed⟩ := poll_before_egress_observes_rx driver tcp udp prepared
  obtain ⟨control, final, reached, related⟩ := matched input mid changed swept prepared egress sweep ifaceEq devEq
  exact ⟨input, frames, control, final, prepared, received, observed, related, headline final (PollReach.append prior reached)⟩

#print axioms public_poll_rfc_of_joined_calls

#print axioms lower_transmit_reaches
#print axioms public_poll_no_wake

end StackGlue.Poll
