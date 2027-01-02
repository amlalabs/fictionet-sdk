import StackProofs.Top.Glue.PollNativeRefuseInside
import StackProofs.Top.Glue.PollPublicPollJoinInside
import StackProofs.Top.Glue.PollPublicPollJoinInsideSendIp
import StackProofs.Top.Glue.PollPublicPollJoinTurnPassed

/-! # A transport's turn whose packet for the host itself IP refuses

IP takes the request and answers that it cannot be sent; the transport hears so. Link does nothing. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerTop Machines Machines.Calls
open StackHeadlineJoin StackIpTold StackIpLessons
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes networkTakes)
open fictionet_interface_datagrams (IpSend)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {m : PublicModel p} {T : U64} {finds : Prop}

/-- The layers below, when IP refused the request `rq` for the host itself. -/
private theorem PublicPollAt.lower_refused (at_ : PublicPollAt p before m) (ready : PublicTurnReady p before m finds)
    (clock : IpEgressClockReadyAt before.ifaceState.stack.last_now before.ifaceState.stack.ip) (control : Control)
    {rq : IpSend U32 fictionet_interface_datagrams.Leading} {why}
    (headed : fictionet_layer_ip.Ip.header_inside (ipMem p.ip) before.ifaceState.stack.ip rq = ok (.Never why))
    (home : tx.Stack.turns_back p.link.mem p.ip.mem (unlimitedStack before.ifaceState.stack) rq.destination = ok true) :
    Unlessoned ipLessonCall ipLessonAnswer
        (ChainInv (sending p.link.takes) (ipStill p.ip) (PublicLinkTurn m before.ifaceState.stack.last_now)
          (PublicIpPassed m before.ifaceState.stack.last_now fun _ => True))
        (publicView before control).lower [.above (.request rq), .up (.never why)] ∧
      ∀ most, why = .TooLarge most → OverMost m.base.ipCfg.mtu.val rq most := by
  obtain ⟨_, _, _, _, _, st, atSt⟩ := ready.lower.ip
  obtain ⟨⟨ev, taken, record, onTime⟩, most⟩ := atSt.refuses_inside
    (callNow_eq_of_le_max_instant_ms at_.lower.maxTime).2 clock headed (ipAddrOf_eq _ ▸ turns_back_self atSt.routedAt home)
  have time := (callTime_eq_val_of_le_max_instant at_.lower.maxTime).2.2
  have timed : PublicIpAt m before.ifaceState.stack.last_now
      (m.ipLog ++ [.inHost before.ifaceState.stack.last_now.val ev taken]) := .call (time ▸ at_inHost) (time ▸ onTime)
  refine ⟨⟨[.above (.request rq), .up (.never why)], ⟨[], _, link_start at_ ready,
    ⟨⟨_, ⟨⟨⟨_, _, _, _, _, _, record⟩, .snoc .refl (by simp)⟩, ?_⟩, timed,
      fun was => was.still at_.ip_at timed (fun _ _ _ => ⟨at_.takes_inside ((turns_back_at_any_limit ..).symm.trans home),
        fun _ here => ?_⟩) (by simp), trivial⟩, clock⟩,
    ⟨rfl, rfl, rfl, List.nil_subset _⟩, rfl, rfl, rfl, rfl, rfl, .inl rfl, by simp⟩, rfl⟩, most⟩
  · rw [ipOffTurn_append]; exact List.append_nil _
  · cases List.mem_singleton.mp here; exact .inl rfl

/-- What passed in the turn: the request and its refusal. -/
theorem PublicPollAt.refused_passed (at_ : PublicPollAt p before m) (udpLaws : PublicUdpLawfulSince p)
    (synced : PublicSynced p before m) (ready : PublicTurnReady p before m finds)
    (clock : IpEgressClockReadyAt before.ifaceState.stack.last_now before.ifaceState.stack.ip) {turn : layer.Turn}
        {control : Control}
    (refused : TurnRefusedInside p.tcp p.udp turn (publicUnlimited before) (publicUnlimited after)) :
    StepPassed m (tcpAtMtu before.sockets.tcp.host m.base.mtu) before.ifaceState.stack.last_now turn none []
      (publicView after control).lower after.sockets.tcp.host after.sockets.udp.udp := by
  obtain ⟨-, tcpLive, udpLive⟩ := step_start at_ synced ready clock control
  cases turn with
  | First =>
    change TcpRefusedInside p.tcp _ _ _ _ at refused
    generalize iface_ : (publicUnlimited after).ifaceState = i, sockets_ : (publicUnlimited after).sockets = set at refused
    obtain ⟨prepared, headed, home, unsent⟩ := refused
    obtain ⟨below, over⟩ := at_.lower_refused ready clock control headed home
    obtain ⟨_, _, _, ran, grew, -, outputs⟩ := publicTcp_lawful.prepare _ rfl tcpLive
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans prepared)
    obtain ⟨_, _, _, refused, _⟩ := outputs _ rfl
    obtain ⟨_, ran, kept⟩ := refused _
    cases Library.ok_inj (ran.symm.trans unsent)
    obtain rfl := grew.eq_of_not id
    rw [show publicView after control = joinedView (publicUnlimited after).ifaceState (publicUnlimited after).sockets control from
        rfl,
      iface_, show after.sockets = (publicUnlimited after).sockets from rfl, sockets_]
    exact ⟨_, _, _, _, below, kept.passed, kept_of_on udpLive.1, Merge.first _ .nil (fun _ no => nomatch no), ⟨rfl, rfl⟩, rfl,
        rfl, rfl,
        rfl,
      rfl, nofun, rfl, rfl, ⟨Nat.le_refl _, fun most here => ⟨_, List.mem_cons_self, over most (by simpa [Ev.lift, eq_comm] using here)⟩⟩, trivial, trivial⟩
  | Second =>
    change UdpRefusedInside p.udp _ _ _ _ at refused
    generalize iface_ : (publicUnlimited after).ifaceState = i, sockets_ : (publicUnlimited after).sockets = set at refused
    obtain ⟨prepared, headed, home, unsent⟩ := refused
    obtain ⟨below, over⟩ := at_.lower_refused ready clock control headed home
    obtain ⟨_, _, _, ran, grew, -, outputs⟩ := (udpLaws m).1.prepare _ trivial udpLive
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans prepared)
    obtain ⟨_, _, _, refused, _⟩ := outputs _ rfl
    obtain ⟨_, ran, kept⟩ := refused _
    cases Library.ok_inj (ran.symm.trans unsent)
    obtain rfl := grew.eq_of_not id
    rw [show publicView after control = joinedView (publicUnlimited after).ifaceState (publicUnlimited after).sockets control from
        rfl,
      iface_, show after.sockets = (publicUnlimited after).sockets from rfl, sockets_]
    exact ⟨_, _, _, _, below, tcpLive.passed, kept_of_on kept.1, Merge.second _ .nil (fun _ no => nomatch no), ⟨rfl, rfl⟩, rfl,
        rfl, rfl,
        rfl,
      rfl, nofun, rfl, rfl, ⟨Nat.le_refl _, fun most here => ⟨_, List.mem_cons_self, over most (by simpa [Ev.lift, eq_comm] using here)⟩⟩, trivial, trivial⟩

#print axioms PublicPollAt.refused_passed

end StackGlue.Poll
