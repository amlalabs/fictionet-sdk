import StackProofs.Top.Glue.PollReceiveLoopFrame
import StackProofs.Top.Glue.BareIngress
import StackProofs.Top.Glue.EthernetIngress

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

/-! ## Medium fast-entrance dispatch and zero-readiness refinement -/

/-- Bare-IP medium fast entrance matches `ifaceArrive` via zero-gap `deliver_frame_ip_eq`. -/
theorem deliver_frame_ip_typed_related
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    {s : iface.InterfaceOf R MB}
    {ss : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
    {control : Control}
    {joined joined' : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
    {frame : Slice U8} {answer : _}
    (medium : s.stack.link.medium = .Ip)
    (related : Related s ss control joined)
    (hyp : FrameStepHyp tcp udp s ss control frame)
    (step : StackGlue.ifaceArrive tcp.fictionet_layer_tcpmemoryMemoryInst
      udp.fictionet_layer_udpmemoryMemoryInst R MB joined s.stack.last_now { bytes := frame } =
      ok (answer, joined')) :
    ∃ st' ss',
      Stack.deliver_frame_ip (socketUpper tcp udp) s.stack ss frame = ok (st', ss') ∧
      Stack.sync_link_due { s.stack with link := joined'.lower.lower, ip := joined'.lower.upper } = ok st' ∧
      Related { s with stack := st' } ss' { control with holder := joined'.upper.holder } joined' ∧
      st'.last_now = s.stack.last_now ∧
      st'.turn = s.stack.turn ∧
      st'.link.medium = s.stack.link.medium := by
  rw [StackGlue.deliver_frame_ip_eq (socketUpper tcp udp) s.stack ss frame medium]
  exact deliver_frame_typed_related tcp udp related hyp step

/-- Ethernet medium fast entrance matches `ifaceArrive` via zero-gap `deliver_frame_eth_eq`. -/
theorem deliver_frame_eth_typed_related
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    {s : iface.InterfaceOf R MB}
    {ss : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
    {control : Control}
    {joined joined' : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
    {frame : Slice U8} {answer : _}
    (medium : s.stack.link.medium = .Ethernet)
    (related : Related s ss control joined)
    (hyp : FrameStepHyp tcp udp s ss control frame)
    (step : StackGlue.ifaceArrive tcp.fictionet_layer_tcpmemoryMemoryInst
      udp.fictionet_layer_udpmemoryMemoryInst R MB joined s.stack.last_now { bytes := frame } =
      ok (answer, joined')) :
    ∃ st' ss',
      Stack.deliver_frame_eth (socketUpper tcp udp) s.stack ss frame = ok (st', ss') ∧
      Stack.sync_link_due { s.stack with link := joined'.lower.lower, ip := joined'.lower.upper } = ok st' ∧
      Related { s with stack := st' } ss' { control with holder := joined'.upper.holder } joined' ∧
      st'.last_now = s.stack.last_now ∧
      st'.turn = s.stack.turn ∧
      st'.link.medium = s.stack.link.medium := by
  rw [StackGlue.deliver_frame_eth_eq (socketUpper tcp udp) s.stack ss frame medium]
  exact deliver_frame_typed_related tcp udp related hyp step

/-- The exact frame delivery helper selected inside `receive_frames_loop`. -/
def deliverForBranch (IS_IP ACQUIRING : Bool)
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (st : Stack R MB)
    (ss : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (frame : Slice U8) :
    Result (Stack R MB ×
      sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses) :=
  if ACQUIRING then Stack.deliver_frame (socketUpper tcp udp) st ss frame
  else if IS_IP then Stack.deliver_frame_ip (socketUpper tcp udp) st ss frame
  else Stack.deliver_frame_eth (socketUpper tcp udp) st ss frame

/-- On any `(IS_IP, ACQUIRING)` branch, `deliverForBranch` equals `Stack.deliver_frame`
once non-acquiring calls match `s.stack.link.medium`. -/
theorem deliver_branch_eq (IS_IP ACQUIRING : Bool)
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (st : Stack R MB)
    (ss : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (frame : Slice U8)
    (mediumOk : ACQUIRING = false →
      (IS_IP = true → st.link.medium = .Ip) ∧ (IS_IP = false → st.link.medium = .Ethernet)) :
    deliverForBranch IS_IP ACQUIRING tcp udp st ss frame =
      Stack.deliver_frame (socketUpper tcp udp) st ss frame := by
  unfold deliverForBranch
  cases ACQUIRING with
  | true => rfl
  | false =>
    obtain ⟨hIp, hEth⟩ := mediumOk rfl
    cases IS_IP with
    | true => exact StackGlue.deliver_frame_ip_eq (socketUpper tcp udp) st ss frame (hIp rfl)
    | false => exact StackGlue.deliver_frame_eth_eq (socketUpper tcp udp) st ss frame (hEth rfl)

/-- Single-step correspondence for the exact `(IS_IP, ACQUIRING)` dispatch in
`receive_frames_loop`. -/
theorem deliver_branch_related (IS_IP ACQUIRING : Bool)
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    {s : iface.InterfaceOf R MB}
    {ss : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
    {control : Control}
    {joined joined' : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
    {frame : Slice U8} {answer : _}
    (mediumOk : ACQUIRING = false →
      (IS_IP = true → s.stack.link.medium = .Ip) ∧ (IS_IP = false → s.stack.link.medium = .Ethernet))
    (related : Related s ss control joined)
    (hyp : FrameStepHyp tcp udp s ss control frame)
    (step : StackGlue.ifaceArrive tcp.fictionet_layer_tcpmemoryMemoryInst
      udp.fictionet_layer_udpmemoryMemoryInst R MB joined s.stack.last_now { bytes := frame } =
      ok (answer, joined')) :
    ∃ st' ss',
      deliverForBranch IS_IP ACQUIRING tcp udp s.stack ss frame = ok (st', ss') ∧
      Stack.sync_link_due { s.stack with link := joined'.lower.lower, ip := joined'.lower.upper } = ok st' ∧
      Related { s with stack := st' } ss' { control with holder := joined'.upper.holder } joined' ∧
      st'.last_now = s.stack.last_now ∧
      st'.turn = s.stack.turn ∧
      st'.link.medium = s.stack.link.medium := by
  rw [deliver_branch_eq IS_IP ACQUIRING tcp udp s.stack ss frame mediumOk]
  exact deliver_frame_typed_related tcp udp related hyp step

/-- Pure socket-set dispatch equations (matching `SocketDispatch` /
`SocketUdpArrival`), without any caller-supplied readiness assumptions. -/
structure SocketDispatchHyp
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (s : iface.InterfaceOf R MB)
    (ss : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (control : Control) : Prop where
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
  arriveEq : ∀ record,
    (do
      let (refusal, next) ← (socketUpper tcp udp).arrive ss s.stack.last_now record
      ok (refusal, socketTransports next)) =
    (do
      let (answer, pair) ← (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst
        udp.fictionet_layer_udpmemoryMemoryInst).arrive
        ⟨ss.tcp.host, fictionet_layer_tcp.PROTOCOL, ss.udp.udp, fictionet_layer_udp.PROTOCOL,
          s.stack.turn, control.holder⟩ s.stack.last_now record
      ok (StackGlue.arrivalRefusal answer, ⟨pair.first, pair.second⟩))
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

/-- Single-frame refinement from a successful `Stack.deliver_frame`: extracts all
layer readiness directly from the `ok` run, requires only `SocketDispatchHyp`
and pre-step `too_big = none`, and proves `too_big = none` is inductively
preserved across both error and non-error frames. -/
theorem deliver_frame_of_ok_sim
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    {s : iface.InterfaceOf R MB}
    {ss ss' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
    {st' : Stack R MB} {control : Control}
    {joined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
    {frame : Slice U8}
    (related : Related s ss control joined)
    (dispatch : SocketDispatchHyp tcp udp s ss control)
    (quiet : ss.tcp.host.too_big = none ∧ ss.udp.udp.too_big = none)
    (deliv : Stack.deliver_frame (socketUpper tcp udp) s.stack ss frame = ok (st', ss')) :
    ∃ answer joined',
      StackGlue.ifaceArrive tcp.fictionet_layer_tcpmemoryMemoryInst
        udp.fictionet_layer_udpmemoryMemoryInst R MB joined s.stack.last_now { bytes := frame } =
        ok (answer, joined') ∧
      Stack.sync_link_due { s.stack with link := joined'.lower.lower, ip := joined'.lower.upper } = ok st' ∧
      Related { s with stack := st' } ss' { control with holder := joined'.upper.holder } joined' ∧
      st'.last_now = s.stack.last_now ∧
      st'.turn = s.stack.turn ∧
      st'.link.medium = s.stack.link.medium ∧
      ss'.tcp.host.too_big = none ∧ ss'.udp.udp.too_big = none := by
  have arriveOfOk : ∀ record answer pair,
      (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst
        udp.fictionet_layer_udpmemoryMemoryInst).arrive
        ⟨ss.tcp.host, fictionet_layer_tcp.PROTOCOL, ss.udp.udp, fictionet_layer_udp.PROTOCOL,
          s.stack.turn, control.holder⟩ s.stack.last_now record = ok (answer, pair) →
      (do
        let (refusal, next) ← (socketUpper tcp udp).arrive ss s.stack.last_now record
        ok (refusal, socketTransports next)) =
      ok (StackGlue.arrivalRefusal answer, ⟨pair.first, pair.second⟩) := by
    intro record answer pair hArr
    have hEq := dispatch.arriveEq record
    rw [hArr, Std.bind_ok] at hEq
    refine Eq.trans ?_ hEq
    simp only [Std.bind_tc_eq]
    congr 1
  have ofFrameHyp : FrameStepHyp tcp udp s ss control frame →
      ∃ answer joined',
        StackGlue.ifaceArrive tcp.fictionet_layer_tcpmemoryMemoryInst
          udp.fictionet_layer_udpmemoryMemoryInst R MB joined s.stack.last_now { bytes := frame } =
          ok (answer, joined') ∧
        Stack.sync_link_due { s.stack with link := joined'.lower.lower, ip := joined'.lower.upper } = ok st' ∧
        Related { s with stack := st' } ss' { control with holder := joined'.upper.holder } joined' ∧
        st'.last_now = s.stack.last_now ∧
        st'.turn = s.stack.turn ∧
        st'.link.medium = s.stack.link.medium ∧
        ss'.tcp.host.too_big = none ∧ ss'.udp.udp.too_big = none := by
    intro hyp
    obtain ⟨answer, joined', step, hsync, rel', hnow, hturn, hmed⟩ :=
      deliver_frame_typed_of_ok tcp udp related hyp deliv
    have hq : joined.upper.first.too_big = none ∧ joined.upper.second.too_big = none := by
      rw [related]; exact quiet
    have hq' := ifaceArrive_preserves_too_big_none tcp.fictionet_layer_tcpmemoryMemoryInst
      udp.fictionet_layer_udpmemoryMemoryInst hq step
    rw [rel'] at hq'
    exact ⟨answer, joined', step, hsync, rel', hnow, hturn, hmed, hq'.1, hq'.2⟩
  have deliv0 := deliv
  unfold Stack.deliver_frame at deliv0
  obtain ⟨⟨a, link⟩, hlink', hrest⟩ := Library.bind_ok_inv deliv0
  have hlink : linkTakes.arrive s.stack.link s.stack.last_now { bytes := frame } = ok (a, link) := hlink'
  cases a with
  | Done | Held | Refused _ =>
    refine ofFrameHyp ⟨dispatch.unblockedEq, arriveOfOk, dispatch.tooBigEq, ⟨_, _, hlink⟩, ?_, ?_, ?_, quiet⟩
    · intro _ _ h; rw [hlink] at h; cases Library.ok_inj h
    · intro _ _ _ h; rw [hlink] at h; cases Library.ok_inj h
    · intro _ _ _ _ h; rw [hlink] at h; cases Library.ok_inj h
  | Up packet =>
    obtain ⟨⟨st1, ss1⟩, hstep, hsync⟩ := Library.bind_ok_inv hrest
    dsimp only at hstep
    obtain ⟨⟨o, ip0, ssMid⟩, hIpDeliv, -⟩ := Library.bind_ok_inv hstep
    unfold deliver_ip_packet at hIpDeliv
    obtain ⟨⟨ipAns, ip⟩, hip', hIpRest⟩ := Library.bind_ok_inv hIpDeliv
    have hip : (ipTakes R MB).arrive s.stack.ip s.stack.last_now packet = ok (ipAns, ip) := hip'
    cases ipAns with
    | Done | Refused _ =>
      refine ofFrameHyp ⟨dispatch.unblockedEq, arriveOfOk, dispatch.tooBigEq, ⟨_, _, hlink⟩, ?_, ?_, ?_, quiet⟩
      · intro p l h; rw [hlink] at h
        obtain ⟨hp, -⟩ := Library.ok_pair_inj h
        cases hp; exact ⟨_, _, hip⟩
      · intro p l i h1 h2; rw [hlink] at h1
        obtain ⟨hp, -⟩ := Library.ok_pair_inj h1
        cases hp; rw [hip] at h2; cases Library.ok_inj h2
      · intro p l i r h1 h2; rw [hlink] at h1
        obtain ⟨hp, -⟩ := Library.ok_pair_inj h1
        cases hp
        rcases h2 with h2 | ⟨h2, -⟩ <;> (rw [hip] at h2; cases Library.ok_inj h2)
    | Up record =>
      dsimp only at hIpRest
      obtain ⟨_, -, hIpRest⟩ := Library.bind_ok_inv hIpRest
      obtain ⟨⟨refusal, ss2⟩, hSockArr, -⟩ := Library.bind_ok_inv hIpRest
      have htr := dispatch.arriveEq record
      simp only [Std.bind_tc_eq, hSockArr, Std.bind_ok] at htr
      obtain ⟨⟨uAns, pair⟩, huArr, -⟩ := Library.bind_ok_inv htr.symm
      refine ofFrameHyp ⟨dispatch.unblockedEq, arriveOfOk, dispatch.tooBigEq, ⟨_, _, hlink⟩, ?_, ?_, ?_, quiet⟩
      · intro p l h; rw [hlink] at h
        obtain ⟨hp, -⟩ := Library.ok_pair_inj h
        cases hp; exact ⟨_, _, hip⟩
      · intro p l i h1 h2; rw [hlink] at h1
        obtain ⟨hp, -⟩ := Library.ok_pair_inj h1
        cases hp; rw [hip] at h2; cases Library.ok_inj h2
      · intro p l i r h1 h2; rw [hlink] at h1
        obtain ⟨hp, -⟩ := Library.ok_pair_inj h1
        cases hp
        rcases h2 with h2 | ⟨h2, -⟩
        · rw [hip] at h2
          obtain ⟨hr, -⟩ := Library.ok_pair_inj h2
          cases hr; exact ⟨uAns, pair, huArr⟩
        · rw [hip] at h2; cases Library.ok_inj h2
    | Held =>
      dsimp only at hIpRest
      obtain ⟨⟨ip2, ss2⟩, hHeldDeliv, -⟩ := Library.bind_ok_inv hIpRest
      unfold deliver_ip_held at hHeldDeliv
      obtain ⟨oHeld, hHeld', hHeldRest⟩ := Library.bind_ok_inv hHeldDeliv
      have hHeld : (ipTakes R MB).held ip = ok oHeld := hHeld'
      cases oHeld with
      | some record =>
        dsimp only at hHeldRest
        obtain ⟨⟨_, _⟩, hArm, -⟩ := Library.bind_ok_inv hHeldRest
        obtain ⟨⟨refusal, ss3⟩, hSockArr, -⟩ := Library.bind_ok_inv hArm
        have htr := dispatch.arriveEq record
        simp only [Std.bind_tc_eq, hSockArr, Std.bind_ok] at htr
        obtain ⟨⟨uAns, pair⟩, huArr, -⟩ := Library.bind_ok_inv htr.symm
        refine ofFrameHyp ⟨dispatch.unblockedEq, arriveOfOk, dispatch.tooBigEq, ⟨_, _, hlink⟩, ?_, ?_, ?_, quiet⟩
        · intro p l h; rw [hlink] at h
          obtain ⟨hp, -⟩ := Library.ok_pair_inj h
          cases hp; exact ⟨_, _, hip⟩
        · intro p l i h1 h2; rw [hlink] at h1
          obtain ⟨hp, -⟩ := Library.ok_pair_inj h1
          cases hp; rw [hip] at h2
          obtain ⟨-, rfl⟩ := Library.ok_pair_inj h2
          exact ⟨record, hHeld⟩
        · intro p l i r h1 h2; rw [hlink] at h1
          obtain ⟨hp, -⟩ := Library.ok_pair_inj h1
          cases hp
          rcases h2 with h2 | ⟨h2, h3⟩
          · rw [hip] at h2; cases Library.ok_inj h2
          · rw [hip] at h2
            obtain ⟨-, rfl⟩ := Library.ok_pair_inj h2
            rw [hHeld] at h3
            cases Library.ok_inj h3
            exact ⟨uAns, pair, huArr⟩
      | none =>
        have lower : (networkTakes R MB).arrive ⟨s.stack.link, s.stack.ip, control.networkPending⟩
            s.stack.last_now { bytes := frame } = ok (.Held, ⟨link, ip, control.networkPending⟩) := by
          unfold networkTakes
          dsimp only [layer.Chain.Insts.Fictionet_coreLayerTakes]
          unfold layer.Chain.Insts.Fictionet_coreLayerTakes.arrive layer.arrive_through layer.up_through
          simp only [hlink', hip', Std.bind_ok, uncurry_apply_pair, layer.teach, ipLearns,
            fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLearnsNoLesson,
            fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLearnsNoLesson.learned]
        have lowerHeld : (networkTakes R MB).held ⟨link, ip, control.networkPending⟩ = ok none := hHeld
        have herr := error_taken_typed_proj_eq tcp udp ip ss link s.stack.turn control.holder
          control.networkPending s.stack.last_now (dispatch.tooBigEq ss control.holder)
        have hproj :
            (do
              let (st1, ss1) ← Stack.deliver_frame (socketUpper tcp udp) s.stack ss frame
              ok (st1, socketTransports ss1)) =
            StackGlue.joinedDelivery tcp.fictionet_layer_tcpmemoryMemoryInst
              udp.fictionet_layer_udpmemoryMemoryInst s.stack (socketTransports ss)
              s.stack.turn control.holder control.networkPending control.transportPending frame := by
          unfold Stack.deliver_frame StackGlue.joinedDelivery StackGlue.ifaceArrive
          rw [hlink', Std.bind_ok]
          unfold layer.Chain.Insts.Fictionet_coreLayerTakes.arrive layer.arrive_through
          rw [lower, Std.bind_ok]
          unfold deliver_ip_packet deliver_ip_held layer.held_through
          dsimp only [networkTakes, layer.Chain.Insts.Fictionet_coreLayerTakes] at lowerHeld
          simp only [hip', lowerHeld, hHeld', Std.bind_assoc, Std.bind_ok, uncurry_apply_pair]
          have hChainNone :
              Std.bind (error_taken (socketUpper tcp udp) ip ss s.stack.last_now)
                (fun r => Std.bind
                  (fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release
                    (StackEffect.Tx.ipMem R MB) r.1 s.stack.last_now none)
                  (fun ip3 => Std.bind (Stack.sync_link_due { s.stack with link := link, ip := ip3 })
                    (fun st2 => ok (st2, socketTransports r.2)))) =
              Std.bind
                (layer.teach
                  (transportsLearns tcp.fictionet_layer_tcpmemoryMemoryInst
                    udp.fictionet_layer_udpmemoryMemoryInst)
                  (networkTold R MB)
                  ⟨link, ip, control.networkPending⟩
                  ⟨ss.tcp.host, fictionet_layer_tcp.PROTOCOL, ss.udp.udp, fictionet_layer_udp.PROTOCOL,
                    s.stack.turn, control.holder⟩ s.stack.last_now)
                (fun r => Std.bind
                  (layer.Chain.Insts.Fictionet_coreLayerHolds.release
                    (ipTakes R MB) (ipLayer R MB) linkTakes linkTold (ipLearns R MB)
                    r.1 s.stack.last_now none)
                  (fun net2 => Std.bind (Stack.sync_link_due { s.stack with link := net2.lower, ip := net2.upper })
                    (fun st2 => ok (st2, { tcp := r.2.first, udp := r.2.second })))) := by
            have hlift :
                Std.bind (error_taken (socketUpper tcp udp) ip ss s.stack.last_now)
                  (fun r => Std.bind
                    (fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release
                      (StackEffect.Tx.ipMem R MB) r.1 s.stack.last_now none)
                    (fun ip3 => Std.bind (Stack.sync_link_due { s.stack with link := link, ip := ip3 })
                      (fun st2 => ok (st2, socketTransports r.2)))) =
                Std.bind
                  (Std.bind (error_taken (socketUpper tcp udp) ip ss s.stack.last_now)
                    (fun r => ok (r.1, socketTransports r.2)))
                  (fun r => Std.bind
                    (fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release
                      (StackEffect.Tx.ipMem R MB) r.1 s.stack.last_now none)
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
          refine Eq.trans ?_ (Eq.trans hChainNone ?_)
          · congr 1; funext ⟨_, _⟩; simp only [Std.bind_assoc, Std.bind_ok, uncurry_apply_pair]
          · congr 1; funext ⟨_, _⟩; simp only [Std.bind_assoc, Std.bind_ok, uncurry_apply_pair]
        rw [deliv, Std.bind_ok] at hproj
        unfold StackGlue.joinedDelivery at hproj
        obtain ⟨⟨answer, joined'⟩, harr, hjoinRest⟩ := Library.bind_ok_inv hproj.symm
        obtain ⟨st'', hsync', hret⟩ := Library.bind_ok_inv hjoinRest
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
          rw [StackEffect.sync_link_due_eq] at hsync'
          split at hsync' <;> (cases Library.ok_inj hsync'; rfl)
        have hIp : st'.ip = joined'.lower.upper := by
          rw [StackEffect.sync_link_due_eq] at hsync'
          split at hsync' <;> (cases Library.ok_inj hsync'; rfl)
        have rel' : Related { s with stack := st' } ss' { control with holder := joined'.upper.holder } joined' := by
          refine Related.frame related (fun _ => joined') ?_
          unfold joinedView
          rcases joined' with ⟨⟨jl, ji, jnp⟩, ⟨jf, jfn, js, jsn, jturn, jhold⟩, jtp⟩
          dsimp only at hnp htp hf hs ht hTcp hUdp hLink hIp
          simp only [hnp, htp, hf, hs, ht, hTcp, hUdp, hLink, hIp, hturn]
        have hq : joined.upper.first.too_big = none ∧ joined.upper.second.too_big = none := by
          rw [related]; exact quiet
        have hq' := ifaceArrive_preserves_too_big_none tcp.fictionet_layer_tcpmemoryMemoryInst
          udp.fictionet_layer_udpmemoryMemoryInst hq step
        rw [rel'] at hq'
        exact ⟨answer, joined', step, hsync', rel', hnow, hturn, hmed, hq'.1, hq'.2⟩

#print axioms deliver_branch_related
#print axioms deliver_frame_of_ok_sim

end StackGlue.Poll
