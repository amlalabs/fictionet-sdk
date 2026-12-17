import StackProofs.Top.Glue.PollRelation
import StackProofs.Top.Glue.PollReceiveLoopMedium
import StackProofs.Top.Glue.PollReceiveLoopQuiet
import StackProofs.Top.Glue.IpHeld
import StackProofs.Top.Glue.IpUp
import StackProofs.Top.Glue.Ingress
import LinkLayer.Effect.ArriveOutcomes
import LinkLayer.Effect.Refused
import StackProofs.Effect.Stack.SyncLinkDue

/-! # Typed `receive_frames` loop simulation against the joined layers

Every frame received from the device goes through `Stack.deliver_frame` (or the
bare-IP / Ethernet fast entrances, which agree with `deliver_frame` on their
medium), matching one `Chain (Chain Link Ip) (Pair Tcp Udp)` arrival step under
`Poll.Related`, followed by `Device.release`. When `Device.receive` answers
`none`, the loop stops immediately without calling `Device.release`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

open StackDriven.Prepare (linkTakes linkTold ipTakes ipLayer ipLearns
  transportsTakes transportsLearns networkTakes networkTold)

variable {R MB : Usize}
variable {TM UM TE UE B Runs Rows Owed Meta Payload UdpRows Addresses : Type}

/-- The translated `Upper` instance on the typed `SocketSet`. -/
abbrev socketUpper
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses) :
    Upper (sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses) :=
  sockets.SocketSet.Insts.Fictionet_stackUpper tcp udp

/-- Projection of the typed `SocketSet` to its two native transport layer states. -/
abbrev socketTransports
    (ss : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses) :
    upper.Transports TM UM B Runs Rows Owed Meta Payload UdpRows Addresses :=
  ⟨ss.tcp.host, ss.udp.udp⟩

/-! ## Unconditional stack field preservation across `deliver_frame` -/

/-- `Stack.deliver_frame` keeps `last_now`, `turn`, and `link.medium` for any `Upper`. -/
theorem deliver_frame_keeps_fields {U : Type} (upper : Upper U)
    {st st' : Stack R MB} {u u' : U} {frame : Slice U8}
    (run : Stack.deliver_frame upper st u frame = ok (st', u')) :
    st'.last_now = st.last_now ∧ st'.turn = st.turn ∧ st'.link.medium = st.link.medium := by
  unfold Stack.deliver_frame at run
  obtain ⟨⟨a, l⟩, hlink, run⟩ := Library.bind_ok_inv run
  have hmed : l.medium = st.link.medium := link_arrive_keeps_medium hlink
  obtain ⟨⟨st1, u1⟩, hstep, hsync⟩ := Library.bind_ok_inv run
  have h1 : st1.last_now = st.last_now ∧ st1.turn = st.turn ∧ st1.link.medium = st.link.medium := by
    cases a with
    | Done =>
      unfold Stack.link_took at hstep
      obtain ⟨_, -, hstep⟩ := Library.bind_ok_inv hstep
      obtain ⟨_, -, hstep⟩ := Library.bind_ok_inv hstep
      cases Library.ok_inj hstep
      exact ⟨rfl, rfl, hmed⟩
    | Up packet =>
      obtain ⟨⟨o, i, u2⟩, -, hstep⟩ := Library.bind_ok_inv hstep
      cases o with
      | none =>
        cases Library.ok_inj hstep
        exact ⟨rfl, rfl, hmed⟩
      | some why =>
        unfold Stack.ip_refused at hstep
        simp only [uncurry_apply_pair] at hstep
        rw [LinkEffect.refused_eq, Std.bind_ok] at hstep
        obtain ⟨_, -, hstep⟩ := Library.bind_ok_inv hstep
        cases Library.ok_inj hstep
        exact ⟨rfl, rfl, hmed⟩
    | Held =>
      obtain ⟨_, -, hstep⟩ := Library.bind_ok_inv hstep
      cases Library.ok_inj hstep
      exact ⟨rfl, rfl, hmed⟩
    | Refused _ =>
      cases Library.ok_inj hstep
      exact ⟨rfl, rfl, hmed⟩
  obtain ⟨st2, hdue, hret⟩ := Library.bind_ok_inv hsync
  cases Library.ok_inj hret
  rw [StackEffect.sync_link_due_eq] at hdue
  split at hdue <;> (cases Library.ok_inj hdue; exact h1)

/-! ## Single-frame typed delivery hypotheses and equivalence -/

/-- Hypotheses for one frame delivery at `(s, ss, control, frame)`, matching
the projection equations proved by `SocketDispatch` / `SocketUdpArrival`. -/
structure FrameStepHyp
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (s : iface.InterfaceOf R MB)
    (ss : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (control : Control) (frame : Slice U8) : Prop where
  unblockedEq :
    (do
      let next ← (socketUpper tcp udp).unblocked ss
      ok (socketTransports next)) =
    (do
      let pair ← (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst
        udp.fictionet_layer_udpmemoryMemoryInst).LayerInst.unblocked
        ⟨ss.tcp.host, fictionet_layer_tcp.PROTOCOL, ss.udp.udp, fictionet_layer_udp.PROTOCOL,
          s.stack.turn, control.holder⟩
      ok ⟨pair.first, pair.second⟩)
  arriveEq : ∀ record answer pair,
    (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst
      udp.fictionet_layer_udpmemoryMemoryInst).arrive
      ⟨ss.tcp.host, fictionet_layer_tcp.PROTOCOL, ss.udp.udp, fictionet_layer_udp.PROTOCOL,
        s.stack.turn, control.holder⟩ s.stack.last_now record = ok (answer, pair) →
    (do
      let (refusal, next) ← (socketUpper tcp udp).arrive ss s.stack.last_now record
      ok (refusal, socketTransports next)) =
    ok (StackGlue.arrivalRefusal answer, ⟨pair.first, pair.second⟩)
  tooBigEq : ∀ ss1 holder1,
    (do
      let (lesson, next) ← (socketUpper tcp udp).too_big_taken ss1
      ok (lesson, socketTransports next)) =
    (do
      let (lesson, pair) ← (transportsLearns tcp.fictionet_layer_tcpmemoryMemoryInst
        udp.fictionet_layer_udpmemoryMemoryInst).learned
        ⟨ss1.tcp.host, fictionet_layer_tcp.PROTOCOL, ss1.udp.udp, fictionet_layer_udp.PROTOCOL,
          s.stack.turn, holder1⟩
      ok (lesson, ⟨pair.first, pair.second⟩))
  linkReady :
    ∃ answer link, linkTakes.arrive s.stack.link s.stack.last_now { bytes := frame } = ok (answer, link)
  ipReady : ∀ packet link,
    linkTakes.arrive s.stack.link s.stack.last_now { bytes := frame } = ok (.Up packet, link) →
    ∃ answer ip, (ipTakes R MB).arrive s.stack.ip s.stack.last_now packet = ok (answer, ip)
  heldRecord : ∀ packet link ip,
    linkTakes.arrive s.stack.link s.stack.last_now { bytes := frame } = ok (.Up packet, link) →
    (ipTakes R MB).arrive s.stack.ip s.stack.last_now packet = ok (.Held, ip) →
    ∃ record, (ipTakes R MB).held ip = ok (some record)
  transportReady : ∀ packet link ip record,
    linkTakes.arrive s.stack.link s.stack.last_now { bytes := frame } = ok (.Up packet, link) →
    ((ipTakes R MB).arrive s.stack.ip s.stack.last_now packet = ok (.Up record, ip) ∨
      ((ipTakes R MB).arrive s.stack.ip s.stack.last_now packet = ok (.Held, ip) ∧
        (ipTakes R MB).held ip = ok (some record))) →
    ∃ answer pair, (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst
      udp.fictionet_layer_udpmemoryMemoryInst).arrive
      ⟨ss.tcp.host, fictionet_layer_tcp.PROTOCOL, ss.udp.udp, fictionet_layer_udp.PROTOCOL,
        s.stack.turn, control.holder⟩ s.stack.last_now record = ok (answer, pair)
  quiet : ss.tcp.host.too_big = none ∧ ss.udp.udp.too_big = none

private theorem unblocked_sync_proj_eq
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (st : Stack R MB)
    (ss : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (turn holder : layer.Turn)
    (hUnb :
      (do
        let next ← (socketUpper tcp udp).unblocked ss
        ok (socketTransports next)) =
      (do
        let pair ← (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst
          udp.fictionet_layer_udpmemoryMemoryInst).LayerInst.unblocked
          ⟨ss.tcp.host, fictionet_layer_tcp.PROTOCOL, ss.udp.udp, fictionet_layer_udp.PROTOCOL,
            turn, holder⟩
        ok ⟨pair.first, pair.second⟩)) :
    Std.bind (sockets.SocketSet.Insts.Fictionet_stackUpper.unblocked tcp udp ss)
      (fun next => Std.bind (Stack.sync_link_due st) (fun st' => ok (st', socketTransports next))) =
    Std.bind ((transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst
      udp.fictionet_layer_udpmemoryMemoryInst).LayerInst.unblocked
      ⟨ss.tcp.host, fictionet_layer_tcp.PROTOCOL, ss.udp.udp, fictionet_layer_udp.PROTOCOL,
        turn, holder⟩)
      (fun pair => Std.bind (Stack.sync_link_due st) (fun st' => ok (st', { tcp := pair.first, udp := pair.second }))) := by
  have hUnb' :
      Std.bind (sockets.SocketSet.Insts.Fictionet_stackUpper.unblocked tcp udp ss)
        (fun next => ok (socketTransports next)) =
      Std.bind ((transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst
        udp.fictionet_layer_udpmemoryMemoryInst).LayerInst.unblocked
        ⟨ss.tcp.host, fictionet_layer_tcp.PROTOCOL, ss.udp.udp, fictionet_layer_udp.PROTOCOL,
          turn, holder⟩)
        (fun pair => ok { tcp := pair.first, udp := pair.second }) := by
    simpa only [Std.bind_tc_eq] using hUnb
  have h1 :
      Std.bind (sockets.SocketSet.Insts.Fictionet_stackUpper.unblocked tcp udp ss)
        (fun next => Std.bind (Stack.sync_link_due st) (fun st' => ok (st', socketTransports next))) =
      Std.bind
        (Std.bind (sockets.SocketSet.Insts.Fictionet_stackUpper.unblocked tcp udp ss)
          (fun next => ok (socketTransports next)))
        (fun tr => Std.bind (Stack.sync_link_due st) (fun st' => ok (st', tr))) := by
    simp only [Std.bind_assoc, Std.bind_ok]
  rw [h1, hUnb']
  simp only [Std.bind_assoc, Std.bind_ok]

theorem error_taken_typed_proj_eq
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (ip : StackDriven.IpState R MB)
    (ss : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (link : StackDriven.LinkState) (turn holder : layer.Turn)
    (inner : layer.Pending (fictionet_interface_packets.Frame U32)) (now : U64)
    (tooBigEq :
      (do
        let (lesson, next) ← (socketUpper tcp udp).too_big_taken ss
        ok (lesson, socketTransports next)) =
      (do
        let (lesson, pair) ← (transportsLearns tcp.fictionet_layer_tcpmemoryMemoryInst
          udp.fictionet_layer_udpmemoryMemoryInst).learned
          ⟨ss.tcp.host, fictionet_layer_tcp.PROTOCOL, ss.udp.udp, fictionet_layer_udp.PROTOCOL,
            turn, holder⟩
        ok (lesson, ⟨pair.first, pair.second⟩))) :
    Std.bind (error_taken (socketUpper tcp udp) ip ss now)
      (fun r => ok (r.1, socketTransports r.2)) =
    Std.bind (layer.teach
        (transportsLearns tcp.fictionet_layer_tcpmemoryMemoryInst
          udp.fictionet_layer_udpmemoryMemoryInst)
        (networkTold R MB) ⟨link, ip, inner⟩
        ⟨ss.tcp.host, fictionet_layer_tcp.PROTOCOL, ss.udp.udp, fictionet_layer_udp.PROTOCOL,
          turn, holder⟩ now)
      (fun r => ok (r.1.upper, { tcp := r.2.first, udp := r.2.second })) := by
  have tooBigEq' :
      Std.bind ((socketUpper tcp udp).too_big_taken ss)
        (fun r => ok (r.1, socketTransports r.2)) =
      Std.bind ((transportsLearns tcp.fictionet_layer_tcpmemoryMemoryInst
        udp.fictionet_layer_udpmemoryMemoryInst).learned
        ⟨ss.tcp.host, fictionet_layer_tcp.PROTOCOL, ss.udp.udp, fictionet_layer_udp.PROTOCOL,
          turn, holder⟩)
        (fun r => ok (r.1, { tcp := r.2.first, udp := r.2.second })) := by
    refine Eq.trans ?_ (Eq.trans tooBigEq ?_)
    · simp only [Std.bind_tc_eq]
    · congr 1
  have lhs :
      Std.bind (error_taken (socketUpper tcp udp) ip ss now)
        (fun r => ok (r.1, socketTransports r.2)) =
      Std.bind
        (Std.bind ((socketUpper tcp udp).too_big_taken ss)
          (fun r => ok (r.1, socketTransports r.2)))
        (fun r =>
          match r.1 with
          | none => ok (ip, r.2)
          | some tb =>
            Std.bind (fictionet_layer_ip.Ip.path_too_big (StackEffect.Tx.ipMem R MB) ip now tb)
              (fun ip' => ok (ip', r.2))) := by
    unfold error_taken
    simp only [Std.bind_assoc]
    congr 1
    funext result
    obtain ⟨lesson, next⟩ := result
    cases lesson
    · simp only [Std.bind_ok, uncurry_apply_pair]
    · simp only [Std.bind_assoc, Std.bind_ok, uncurry_apply_pair]
  rw [lhs, tooBigEq']
  unfold layer.teach
  simp only [Std.bind_assoc]
  congr 1
  funext result
  obtain ⟨lesson, pair⟩ := result
  cases lesson
  · simp only [Std.bind_ok, uncurry_apply_pair]
  · simp only [layer.Chain.Insts.Fictionet_coreLayerTold.told,
      fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerToldTooBig.told,
      Std.bind_assoc, Std.bind_ok, uncurry_apply_pair]

private theorem pair_release_none_eq
    (tcpMem : fictionet_layer_tcp.memory.Memory TM B Runs Rows Owed)
    (udpMem : fictionet_layer_udp.memory.Memory UM Meta Payload UdpRows Addresses)
    (pair : TransportPair TM UM B Runs Rows Owed Meta Payload UdpRows Addresses) (now : U64) :
    (transportsTakes tcpMem udpMem).HoldsInst.release pair now none = ok pair := by
  unfold transportsTakes
  dsimp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither,
    layer.Pair.Insts.Fictionet_coreLayerHoldsEither]
  unfold layer.Pair.Insts.Fictionet_coreLayerHoldsEither.release
  cases pair
  rename_i holder
  cases holder <;>
    simp only [fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerHoldsTuple.release,
      fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerHoldsTuple.release, Std.bind_ok]

/-- Projecting `Stack.deliver_frame` over the typed `SocketSet` gives the exact
`joinedDelivery` result of `Chain (Chain Link Ip) (Pair Tcp Udp)`. -/
theorem deliver_frame_typed_proj_eq
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (s : iface.InterfaceOf R MB)
    (ss : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (control : Control) (frame : Slice U8)
    (hyp : FrameStepHyp tcp udp s ss control frame) :
    (do
      let (st', ss') ← Stack.deliver_frame (socketUpper tcp udp) s.stack ss frame
      ok (st', socketTransports ss')) =
    StackGlue.joinedDelivery tcp.fictionet_layer_tcpmemoryMemoryInst
      udp.fictionet_layer_udpmemoryMemoryInst s.stack (socketTransports ss)
      s.stack.turn control.holder control.networkPending control.transportPending frame := by
  let tcpMem := tcp.fictionet_layer_tcpmemoryMemoryInst
  let udpMem := udp.fictionet_layer_udpmemoryMemoryInst
  obtain ⟨arrival, link, linkRun⟩ := hyp.linkReady
  have linkRun' :
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
        StackEffect.Tx.linkMem s.stack.link s.stack.last_now { bytes := frame } = ok (arrival, link) :=
    linkRun
  cases arrival with
  | Held => exact (LinkEffect.arrive_ne_held _ _ _ _ _ linkRun).elim
  | Refused why =>
    unfold Stack.deliver_frame StackGlue.joinedDelivery StackGlue.ifaceArrive
    rw [linkRun', Std.bind_ok]
    unfold layer.Chain.Insts.Fictionet_coreLayerTakes.arrive layer.arrive_through
    unfold networkTakes
    dsimp only [layer.Chain.Insts.Fictionet_coreLayerTakes]
    unfold layer.Chain.Insts.Fictionet_coreLayerTakes.arrive layer.arrive_through
    simp only [linkRun', Std.bind_ok, Std.bind_assoc, uncurry_apply_pair]
  | Done =>
    have network :
        (networkTakes R MB).arrive ⟨s.stack.link, s.stack.ip, control.networkPending⟩
          s.stack.last_now { bytes := frame } =
        (do let ip ← (ipLayer R MB).unblocked s.stack.ip
            ok (.Done, ⟨link, ip, control.networkPending⟩)) := by
      unfold networkTakes
      dsimp only [layer.Chain.Insts.Fictionet_coreLayerTakes]
      unfold layer.Chain.Insts.Fictionet_coreLayerTakes.arrive layer.arrive_through
      dsimp only
      rw [linkRun', Std.bind_ok]
      simp only [uncurry_apply_pair, Std.bind_assoc, Std.bind_ok]
    unfold Stack.deliver_frame StackGlue.joinedDelivery StackGlue.ifaceArrive
    rw [linkRun', Std.bind_ok]
    unfold layer.Chain.Insts.Fictionet_coreLayerTakes.arrive layer.arrive_through
    rw [network]
    simp only [Stack.link_took, Std.bind_assoc, Std.bind_ok, uncurry_apply_pair]
    congr 1
    funext ip
    exact unblocked_sync_proj_eq tcp udp { s.stack with link := link, ip := ip } ss
      s.stack.turn control.holder hyp.unblockedEq
  | Up packet =>
    obtain ⟨ipAns, ip, ipRun⟩ := hyp.ipReady packet link linkRun
    have ipRun' :
        fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
          (StackEffect.Tx.ipMem R MB) s.stack.ip s.stack.last_now packet = ok (ipAns, ip) := ipRun
    cases ipAns with
    | Done =>
      unfold Stack.deliver_frame StackGlue.joinedDelivery StackGlue.ifaceArrive
      rw [linkRun', Std.bind_ok]
      unfold layer.Chain.Insts.Fictionet_coreLayerTakes.arrive layer.arrive_through
      unfold networkTakes
      dsimp only [layer.Chain.Insts.Fictionet_coreLayerTakes]
      unfold layer.Chain.Insts.Fictionet_coreLayerTakes.arrive layer.arrive_through layer.up_through
      simp only [linkRun', ipRun', deliver_ip_packet, layer.teach, ipLearns,
        fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLearnsNoLesson,
        fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLearnsNoLesson.learned,
        Std.bind_assoc, Std.bind_ok, uncurry_apply_pair]
      exact unblocked_sync_proj_eq tcp udp { s.stack with link := link, ip := ip } ss
        s.stack.turn control.holder hyp.unblockedEq
    | Refused why =>
      unfold Stack.deliver_frame StackGlue.joinedDelivery StackGlue.ifaceArrive
      rw [linkRun', Std.bind_ok]
      unfold layer.Chain.Insts.Fictionet_coreLayerTakes.arrive layer.arrive_through
      unfold networkTakes
      dsimp only [layer.Chain.Insts.Fictionet_coreLayerTakes]
      unfold layer.Chain.Insts.Fictionet_coreLayerTakes.arrive layer.arrive_through layer.up_through
      simp only [linkRun', ipRun', deliver_ip_packet, Stack.ip_refused, layer.teach, ipLearns,
        fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLearnsNoLesson,
        fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLearnsNoLesson.learned,
        LinkEffect.refused_eq, Std.bind_assoc, Std.bind_ok, uncurry_apply_pair]
      exact unblocked_sync_proj_eq tcp udp { s.stack with link := link, ip := ip } ss
        s.stack.turn control.holder hyp.unblockedEq
    | Up record =>
      have isErrRet : ∃ b, is_error record = ok b := by
        cases record with
        | Upward u => cases u <;> exact ⟨_, rfl⟩
        | ProbeDue _ _ => exact ⟨_, rfl⟩
      obtain ⟨isErr, hErr⟩ := isErrRet
      obtain ⟨uAns, pair, uArr⟩ := hyp.transportReady packet link ip record linkRun (Or.inl ipRun)
      have hArrProj := hyp.arriveEq record uAns pair uArr
      obtain ⟨⟨refusal, ss1⟩, hSockArr, hSockProj⟩ := Library.bind_ok_inv hArrProj
      obtain ⟨hRefEq, hTransEq⟩ := Library.ok_pair_inj hSockProj
      have hHostTcp : ss1.tcp.host = pair.first := congrArg upper.Transports.tcp hTransEq
      have hHostUdp : ss1.udp.udp = pair.second := congrArg upper.Transports.udp hTransEq
      dsimp only [socketUpper, sockets.SocketSet.Insts.Fictionet_stackUpper] at hSockArr
      have lower : (networkTakes R MB).arrive ⟨s.stack.link, s.stack.ip, control.networkPending⟩
          s.stack.last_now { bytes := frame } = ok (.Up record, ⟨link, ip, control.networkPending⟩) := by
        unfold networkTakes
        dsimp only [layer.Chain.Insts.Fictionet_coreLayerTakes]
        unfold layer.Chain.Insts.Fictionet_coreLayerTakes.arrive layer.arrive_through layer.up_through
        simp only [linkRun', ipRun', Std.bind_ok, uncurry_apply_pair, layer.teach, ipLearns,
          fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLearnsNoLesson,
          fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLearnsNoLesson.learned]
      have hPairEq :
          (⟨ss1.tcp.host, fictionet_layer_tcp.PROTOCOL, ss1.udp.udp, fictionet_layer_udp.PROTOCOL,
            s.stack.turn, pair.holder⟩ :
            TransportPair TM UM B Runs Rows Owed Meta Payload UdpRows Addresses) = pair := by
        obtain ⟨h1, h2, h3⟩ := pair_arrive_keeps_control tcpMem udpMem uArr
        cases pair
        simp only [hHostTcp, hHostUdp] at *
        simp only [h1, h2, h3]
      unfold Stack.deliver_frame StackGlue.joinedDelivery StackGlue.ifaceArrive
      rw [linkRun', Std.bind_ok]
      unfold layer.Chain.Insts.Fictionet_coreLayerTakes.arrive layer.arrive_through
      rw [lower, Std.bind_ok]
      unfold layer.up_through deliver_ip_packet
      have uArr' := uArr
      dsimp only [transportsTakes,
        layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither] at uArr'
      simp only [ipRun', hErr, hSockArr, hRefEq, uArr', Std.bind_assoc,
        Std.bind_ok, uncurry_apply_pair]
      cases isErr with
      | false =>
        obtain ⟨htQuiet, huQuiet⟩ := pair_arrive_non_error_keeps_too_big tcpMem udpMem hErr uArr
        have hTcpNone : pair.first.too_big = none := htQuiet.trans hyp.quiet.1
        have hUdpNone : pair.second.too_big = none := huQuiet.trans hyp.quiet.2
        have teachEmpty (afterIp : StackDriven.IpState R MB) :
            layer.teach
              (transportsLearns tcp.fictionet_layer_tcpmemoryMemoryInst
                udp.fictionet_layer_udpmemoryMemoryInst)
              (networkTold R MB)
              ⟨link, afterIp, control.networkPending⟩ pair s.stack.last_now =
              ok (⟨link, afterIp, control.networkPending⟩, pair) := by
          rw [StackGlue.teach_eq tcp.fictionet_layer_tcpmemoryMemoryInst
            udp.fictionet_layer_udpmemoryMemoryInst { s.stack with link := link, ip := afterIp }
            pair control.networkPending s.stack.last_now,
            StackGlue.error_taken_empty tcp.fictionet_layer_tcpmemoryMemoryInst
              udp.fictionet_layer_udpmemoryMemoryInst { s.stack with ip := afterIp }
              ⟨pair.first, pair.second⟩ s.stack.last_now hTcpNone hUdpNone,
            Std.bind_ok]
        cases uAns <;>
          simp only [Bool.false_eq_true, ↓reduceIte, StackGlue.arrivalRefusal, answer_ip_refusal,
            layer.Chain.Insts.Fictionet_coreLayerTakes.refused, Std.bind_assoc,
            Std.bind_ok, uncurry_apply_pair, teachEmpty, socketTransports, hHostTcp, hHostUdp]
      | true =>
        have teachStep (afterIp : StackDriven.IpState R MB) :
            Std.bind (error_taken (socketUpper tcp udp) afterIp ss1 s.stack.last_now)
              (fun r => Std.bind (Stack.sync_link_due { s.stack with link := link, ip := r.1 })
                (fun st2 => ok (st2, socketTransports r.2))) =
            Std.bind
              (layer.teach
                (transportsLearns tcp.fictionet_layer_tcpmemoryMemoryInst
                  udp.fictionet_layer_udpmemoryMemoryInst)
                (networkTold R MB)
                ⟨link, afterIp, control.networkPending⟩ pair s.stack.last_now)
              (fun r => Std.bind (Stack.sync_link_due { s.stack with link := r.1.lower, ip := r.1.upper })
                (fun st2 => ok (st2, { tcp := r.2.first, udp := r.2.second }))) := by
          have herr := error_taken_typed_proj_eq tcp udp afterIp ss1 link s.stack.turn pair.holder
            control.networkPending s.stack.last_now (hyp.tooBigEq ss1 pair.holder)
          rw [hPairEq] at herr
          have hlift :
              Std.bind (error_taken (socketUpper tcp udp) afterIp ss1 s.stack.last_now)
                (fun r => Std.bind (Stack.sync_link_due { s.stack with link := link, ip := r.1 })
                  (fun st2 => ok (st2, socketTransports r.2))) =
              Std.bind
                (Std.bind (error_taken (socketUpper tcp udp) afterIp ss1 s.stack.last_now)
                  (fun r => ok (r.1, socketTransports r.2)))
                (fun r => Std.bind (Stack.sync_link_due { s.stack with link := link, ip := r.1 })
                  (fun st2 => ok (st2, r.2))) := by
            simp only [Std.bind_assoc, Std.bind_ok]
          rw [hlift, herr]
          unfold layer.teach
          simp only [Std.bind_assoc]
          congr 1; funext x; obtain ⟨lesson, p'⟩ := x
          cases lesson
          · simp only [Std.bind_ok, uncurry_apply_pair]
          · simp only [layer.Chain.Insts.Fictionet_coreLayerTold.told,
              fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerToldTooBig.told,
              Std.bind_assoc, Std.bind_ok, uncurry_apply_pair]
        cases uAns with
        | Done | Up _ | Held =>
          simp only [↓reduceIte, StackGlue.arrivalRefusal, answer_ip_refusal,
            Std.bind_assoc, Std.bind_ok, uncurry_apply_pair]
          refine Eq.trans ?_ (Eq.trans (teachStep ip) ?_)
          · congr 1; funext ⟨_, _⟩; simp only [Std.bind_assoc, Std.bind_ok, uncurry_apply_pair]
          · congr 1; funext ⟨_, _⟩; simp only [Std.bind_ok, uncurry_apply_pair]
        | Refused why =>
          simp only [↓reduceIte, StackGlue.arrivalRefusal, answer_ip_refusal,
            layer.Chain.Insts.Fictionet_coreLayerTakes.refused, Std.bind_assoc,
            Std.bind_ok, uncurry_apply_pair]
          congr 1; funext ip2
          refine Eq.trans ?_ (Eq.trans (teachStep ip2) ?_)
          · congr 1; funext ⟨_, _⟩; simp only [Std.bind_assoc, Std.bind_ok, uncurry_apply_pair]
          · congr 1; funext ⟨_, _⟩; simp only [Std.bind_ok, uncurry_apply_pair]
    | Held =>
      obtain ⟨record, hHeld⟩ := hyp.heldRecord packet link ip linkRun ipRun
      obtain ⟨uAns, pair, uArr⟩ := hyp.transportReady packet link ip record linkRun (Or.inr ⟨ipRun, hHeld⟩)
      have hArrProj := hyp.arriveEq record uAns pair uArr
      obtain ⟨⟨refusal, ss1⟩, hSockArr, hSockProj⟩ := Library.bind_ok_inv hArrProj
      obtain ⟨hRefEq, hTransEq⟩ := Library.ok_pair_inj hSockProj
      have hHostTcp : ss1.tcp.host = pair.first := congrArg upper.Transports.tcp hTransEq
      have hHostUdp : ss1.udp.udp = pair.second := congrArg upper.Transports.udp hTransEq
      dsimp only [socketUpper, sockets.SocketSet.Insts.Fictionet_stackUpper] at hSockArr
      have hPairEq :
          (⟨ss1.tcp.host, fictionet_layer_tcp.PROTOCOL, ss1.udp.udp, fictionet_layer_udp.PROTOCOL,
            s.stack.turn, pair.holder⟩ :
            TransportPair TM UM B Runs Rows Owed Meta Payload UdpRows Addresses) = pair := by
        obtain ⟨h1, h2, h3⟩ := pair_arrive_keeps_control tcpMem udpMem uArr
        cases pair
        simp only [hHostTcp, hHostUdp] at *
        simp only [h1, h2, h3]
      have lower : (networkTakes R MB).arrive ⟨s.stack.link, s.stack.ip, control.networkPending⟩
          s.stack.last_now { bytes := frame } = ok (.Held, ⟨link, ip, control.networkPending⟩) := by
        unfold networkTakes
        dsimp only [layer.Chain.Insts.Fictionet_coreLayerTakes]
        unfold layer.Chain.Insts.Fictionet_coreLayerTakes.arrive layer.arrive_through layer.up_through
        simp only [linkRun', ipRun', Std.bind_ok, uncurry_apply_pair, layer.teach, ipLearns,
          fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLearnsNoLesson,
          fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLearnsNoLesson.learned]
      have lowerHeld : (networkTakes R MB).held ⟨link, ip, control.networkPending⟩ = ok (some record) := hHeld
      have hHeld' :
          fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held
            (StackEffect.Tx.ipMem R MB) ip = ok (some record) := hHeld
      have hRel := pair_release_none_eq tcp.fictionet_layer_tcpmemoryMemoryInst
        udp.fictionet_layer_udpmemoryMemoryInst pair s.stack.last_now
      have herr := error_taken_typed_proj_eq tcp udp ip ss1 link s.stack.turn pair.holder
        control.networkPending s.stack.last_now (hyp.tooBigEq ss1 pair.holder)
      rw [hPairEq] at herr
      have hChainAfter (ref : Option (Option fictionet_layer_ip.Refused)) :
          Std.bind (error_taken (socketUpper tcp udp) ip ss1 s.stack.last_now)
            (fun r => Std.bind
              (fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release
                (StackEffect.Tx.ipMem R MB) r.1 s.stack.last_now ref)
              (fun ip3 => Std.bind (Stack.sync_link_due { s.stack with link := link, ip := ip3 })
                (fun st2 => ok (st2, socketTransports r.2)))) =
          Std.bind
            (layer.teach
              (transportsLearns tcp.fictionet_layer_tcpmemoryMemoryInst
                udp.fictionet_layer_udpmemoryMemoryInst)
              (networkTold R MB)
              ⟨link, ip, control.networkPending⟩ pair s.stack.last_now)
            (fun r => Std.bind
              (layer.Chain.Insts.Fictionet_coreLayerHolds.release
                (ipTakes R MB) (ipLayer R MB) linkTakes linkTold (ipLearns R MB)
                r.1 s.stack.last_now ref)
              (fun net2 => Std.bind (Stack.sync_link_due { s.stack with link := net2.lower, ip := net2.upper })
                (fun st2 => ok (st2, { tcp := r.2.first, udp := r.2.second })))) := by
        have hlift :
            Std.bind (error_taken (socketUpper tcp udp) ip ss1 s.stack.last_now)
              (fun r => Std.bind
                (fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release
                  (StackEffect.Tx.ipMem R MB) r.1 s.stack.last_now ref)
                (fun ip3 => Std.bind (Stack.sync_link_due { s.stack with link := link, ip := ip3 })
                  (fun st2 => ok (st2, socketTransports r.2)))) =
            Std.bind
              (Std.bind (error_taken (socketUpper tcp udp) ip ss1 s.stack.last_now)
                (fun r => ok (r.1, socketTransports r.2)))
              (fun r => Std.bind
                (fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release
                  (StackEffect.Tx.ipMem R MB) r.1 s.stack.last_now ref)
                (fun ip3 => Std.bind (Stack.sync_link_due { s.stack with link := link, ip := ip3 })
                  (fun st2 => ok (st2, r.2)))) := by
          simp only [Std.bind_assoc, Std.bind_ok]
        rw [hlift, herr]
        unfold layer.teach
        simp only [Std.bind_assoc]
        congr 1; funext x; obtain ⟨lesson, p'⟩ := x
        cases lesson
        · simp only [layer.Chain.Insts.Fictionet_coreLayerHolds.release,
            Std.bind_assoc, Std.bind_ok, uncurry_apply_pair]
        · simp only [layer.Chain.Insts.Fictionet_coreLayerTold.told,
            fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerToldTooBig.told,
            layer.Chain.Insts.Fictionet_coreLayerHolds.release,
            Std.bind_assoc, Std.bind_ok, uncurry_apply_pair]
      unfold Stack.deliver_frame StackGlue.joinedDelivery StackGlue.ifaceArrive
      rw [linkRun', Std.bind_ok]
      unfold layer.Chain.Insts.Fictionet_coreLayerTakes.arrive layer.arrive_through
      rw [lower, Std.bind_ok]
      unfold deliver_ip_packet deliver_ip_held layer.held_through
      dsimp only [networkTakes, transportsTakes,
        layer.Chain.Insts.Fictionet_coreLayerTakes,
        layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither,
        layer.Pair.Insts.Fictionet_coreLayerHoldsEither] at lowerHeld uArr hRel
      simp only [ipRun', lowerHeld, hHeld', hSockArr, hRefEq, uArr, hRel,
        Std.bind_assoc, Std.bind_ok, uncurry_apply_pair]
      cases uAns with
      | Done | Up _ | Held =>
        simp only [StackGlue.arrivalRefusal, Std.bind_assoc, Std.bind_ok, uncurry_apply_pair]
        refine Eq.trans ?_ (Eq.trans (hChainAfter none) ?_)
        · congr 1; funext ⟨_, _⟩; simp only [Std.bind_assoc, Std.bind_ok, uncurry_apply_pair]
        · congr 1; funext ⟨_, _⟩; simp only [Std.bind_assoc, Std.bind_ok, uncurry_apply_pair]
      | Refused why =>
        simp only [StackGlue.arrivalRefusal, layer.Chain.Insts.Fictionet_coreLayerTakes.held_refused,
          Std.bind_assoc, Std.bind_ok, uncurry_apply_pair]
        congr 1; funext ref
        refine Eq.trans ?_ (Eq.trans (hChainAfter (some ref)) ?_)
        · congr 1; funext ⟨_, _⟩; simp only [Std.bind_assoc, Std.bind_ok, uncurry_apply_pair]
        · congr 1; funext ⟨_, _⟩; simp only [Std.bind_assoc, Std.bind_ok, uncurry_apply_pair]

/-- One frame through `Stack.deliver_frame` matches `ifaceArrive` and preserves
`Poll.Related` (framed by `Related.frame`), updating only `control.holder`
while keeping `networkPending`, `transportPending`, `last_now`, `turn`, and `medium`. -/
theorem deliver_frame_typed_related
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    {s : iface.InterfaceOf R MB}
    {ss : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
    {control : Control}
    {joined joined' : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
    {frame : Slice U8} {answer : _}
    (related : Related s ss control joined)
    (hyp : FrameStepHyp tcp udp s ss control frame)
    (step : StackGlue.ifaceArrive tcp.fictionet_layer_tcpmemoryMemoryInst
      udp.fictionet_layer_udpmemoryMemoryInst R MB joined s.stack.last_now { bytes := frame } =
      ok (answer, joined')) :
    ∃ st' ss',
      Stack.deliver_frame (socketUpper tcp udp) s.stack ss frame = ok (st', ss') ∧
      Stack.sync_link_due { s.stack with link := joined'.lower.lower, ip := joined'.lower.upper } = ok st' ∧
      Related { s with stack := st' } ss' { control with holder := joined'.upper.holder } joined' ∧
      st'.last_now = s.stack.last_now ∧
      st'.turn = s.stack.turn ∧
      st'.link.medium = s.stack.link.medium := by
  have hproj := deliver_frame_typed_proj_eq tcp udp s ss control frame hyp
  have stepView :
      StackGlue.ifaceArrive tcp.fictionet_layer_tcpmemoryMemoryInst
        udp.fictionet_layer_udpmemoryMemoryInst R MB (joinedView s ss control)
        s.stack.last_now { bytes := frame } = ok (answer, joined') := related ▸ step
  obtain ⟨hnp, htp, hf, hs, ht⟩ :=
    ifaceArrive_control_eq tcp.fictionet_layer_tcpmemoryMemoryInst
      udp.fictionet_layer_udpmemoryMemoryInst stepView
  have hsync : ∃ st', Stack.sync_link_due
      { s.stack with link := joined'.lower.lower, ip := joined'.lower.upper } = ok st' := by
    rw [StackEffect.sync_link_due_eq]
    split <;> exact ⟨_, rfl⟩
  obtain ⟨st', hst'⟩ := hsync
  have hjoined :
      StackGlue.joinedDelivery tcp.fictionet_layer_tcpmemoryMemoryInst
        udp.fictionet_layer_udpmemoryMemoryInst s.stack (socketTransports ss)
        s.stack.turn control.holder control.networkPending control.transportPending frame =
      ok (st', { tcp := joined'.upper.first, udp := joined'.upper.second }) := by
    unfold StackGlue.joinedDelivery
    change Std.bind (StackGlue.ifaceArrive tcp.fictionet_layer_tcpmemoryMemoryInst
      udp.fictionet_layer_udpmemoryMemoryInst R MB (joinedView s ss control)
      s.stack.last_now { bytes := frame }) _ = _
    rw [stepView, Std.bind_ok]
    simp only [uncurry_apply_pair, hst', Std.bind_ok]
  rw [hjoined] at hproj
  obtain ⟨⟨st'', ss'⟩, hdeliv, hok⟩ := Library.bind_ok_inv hproj
  obtain ⟨hstEq, htrEq⟩ := Library.ok_pair_inj hok
  subst st''
  obtain ⟨hnow, hturn, hmed⟩ := deliver_frame_keeps_fields (socketUpper tcp udp) hdeliv
  have hTcp : ss'.tcp.host = joined'.upper.first := congrArg upper.Transports.tcp htrEq
  have hUdp : ss'.udp.udp = joined'.upper.second := congrArg upper.Transports.udp htrEq
  have hLink : st'.link = joined'.lower.lower := by
    rw [StackEffect.sync_link_due_eq] at hst'
    split at hst' <;> (cases Library.ok_inj hst'; rfl)
  have hIp : st'.ip = joined'.lower.upper := by
    rw [StackEffect.sync_link_due_eq] at hst'
    split at hst' <;> (cases Library.ok_inj hst'; rfl)
  refine ⟨st', ss', hdeliv, hst', ?_, hnow, hturn, hmed⟩
  refine Related.frame related (fun _ => joined') ?_
  unfold joinedView
  rcases joined' with ⟨⟨jl, ji, jnp⟩, ⟨jf, jfn, js, jsn, jturn, jhold⟩, jtp⟩
  simp only [joinedView] at hnp htp hf hs ht
  simp only [hnp, htp, hf, hs, ht, hTcp, hUdp, hLink, hIp, hturn]

/-- Converse direction: if `Stack.deliver_frame` returns `ok (st', ss')` under
`FrameStepHyp`, then `ifaceArrive` returns `ok (answer, joined')` preserving
`Poll.Related`. -/
theorem deliver_frame_typed_of_ok
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    {s : iface.InterfaceOf R MB}
    {ss ss' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
    {st' : Stack R MB} {control : Control}
    {joined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
    {frame : Slice U8}
    (related : Related s ss control joined)
    (hyp : FrameStepHyp tcp udp s ss control frame)
    (deliv : Stack.deliver_frame (socketUpper tcp udp) s.stack ss frame = ok (st', ss')) :
    ∃ answer joined',
      StackGlue.ifaceArrive tcp.fictionet_layer_tcpmemoryMemoryInst
        udp.fictionet_layer_udpmemoryMemoryInst R MB joined s.stack.last_now { bytes := frame } =
        ok (answer, joined') ∧
      Stack.sync_link_due { s.stack with link := joined'.lower.lower, ip := joined'.lower.upper } = ok st' ∧
      Related { s with stack := st' } ss' { control with holder := joined'.upper.holder } joined' ∧
      st'.last_now = s.stack.last_now ∧
      st'.turn = s.stack.turn ∧
      st'.link.medium = s.stack.link.medium := by
  have hproj := deliver_frame_typed_proj_eq tcp udp s ss control frame hyp
  rw [deliv, Std.bind_ok] at hproj
  unfold StackGlue.joinedDelivery at hproj
  obtain ⟨⟨answer, joined'⟩, harr, hrest⟩ := Library.bind_ok_inv hproj.symm
  obtain ⟨st'', hsync, hret⟩ := Library.bind_ok_inv hrest
  obtain ⟨hstEq, htrEq⟩ := Library.ok_pair_inj hret
  subst st''
  have step : StackGlue.ifaceArrive tcp.fictionet_layer_tcpmemoryMemoryInst
      udp.fictionet_layer_udpmemoryMemoryInst R MB joined s.stack.last_now { bytes := frame } =
      ok (answer, joined') := related.symm ▸ harr
  obtain ⟨hnp, htp, hf, hs, ht⟩ :=
    ifaceArrive_control_eq tcp.fictionet_layer_tcpmemoryMemoryInst
      udp.fictionet_layer_udpmemoryMemoryInst harr
  obtain ⟨hnow, hturn, hmed⟩ := deliver_frame_keeps_fields (socketUpper tcp udp) deliv
  have hTcp : ss'.tcp.host = joined'.upper.first := (congrArg upper.Transports.tcp htrEq).symm
  have hUdp : ss'.udp.udp = joined'.upper.second := (congrArg upper.Transports.udp htrEq).symm
  have hLink : st'.link = joined'.lower.lower := by
    rw [StackEffect.sync_link_due_eq] at hsync
    split at hsync <;> (cases Library.ok_inj hsync; rfl)
  have hIp : st'.ip = joined'.lower.upper := by
    rw [StackEffect.sync_link_due_eq] at hsync
    split at hsync <;> (cases Library.ok_inj hsync; rfl)
  refine ⟨answer, joined', step, hsync, ?_, hnow, hturn, hmed⟩
  refine Related.frame related (fun _ => joined') ?_
  unfold joinedView
  rcases joined' with ⟨⟨jl, ji, jnp⟩, ⟨jf, jfn, js, jsn, jturn, jhold⟩, jtp⟩
  dsimp only at hnp htp hf hs ht hTcp hUdp hLink hIp
  simp only [hnp, htp, hf, hs, ht, hTcp, hUdp, hLink, hIp, hturn]

/-- Every `Stack.deliver_frame` step preserves `too_big = none` on both
transports inductively, across both error frames (where `error_taken` drains
the single transport's lesson slot) and non-error frames. -/
theorem deliver_frame_preserves_quiet
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    {s : iface.InterfaceOf R MB}
    {ss ss' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
    {st' : Stack R MB} {control : Control}
    {joined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
    {frame : Slice U8}
    (related : Related s ss control joined)
    (hyp : FrameStepHyp tcp udp s ss control frame)
    (deliv : Stack.deliver_frame (socketUpper tcp udp) s.stack ss frame = ok (st', ss')) :
    ss'.tcp.host.too_big = none ∧ ss'.udp.udp.too_big = none := by
  obtain ⟨answer, joined', step, -, rel', -, -, -⟩ :=
    deliver_frame_typed_of_ok tcp udp related hyp deliv
  have hq : joined.upper.first.too_big = none ∧ joined.upper.second.too_big = none := by
    rw [related]; exact hyp.quiet
  have hq' := ifaceArrive_preserves_too_big_none tcp.fictionet_layer_tcpmemoryMemoryInst
    udp.fictionet_layer_udpmemoryMemoryInst hq step
  rw [rel'] at hq'
  exact hq'

#print axioms deliver_frame_keeps_fields
#print axioms deliver_frame_typed_proj_eq
#print axioms deliver_frame_typed_related
#print axioms deliver_frame_typed_of_ok
#print axioms deliver_frame_preserves_quiet

end StackGlue.Poll
