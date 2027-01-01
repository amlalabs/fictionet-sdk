import StackProofs.Top.Glue.InsideSockets
import StackProofs.Top.Glue.LowerDrain
import StackProofs.Top.Glue.PollNetTraceInsideSent
import StackProofs.Top.Glue.PollNetTraceIpStill
import StackProofs.Top.Glue.PollNetTraceIpTransportRan
import StackProofs.Top.Glue.PollNetTraceIpOwnCalls
import StackProofs.Top.Glue.PollNetTraceWriteProducerMedium
import StackProofs.Top.Glue.PollPublicPollJoinSteps
import StackProofs.Top.Glue.PollPublicPollJoinTurnRan
import StackProofs.Top.Glue.PollDeadlineIp
import StackProofs.Top.Glue.PollPublicReachedSettingsLinkSend

/-! # What goes out on the link leaves nothing owed to the host itself -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {now : fictionet_core.Time}

/-- The calls of IP in a turn whose packet does not stay inside the host. -/
private theorem turn_asks {before after : p.State} {turn : layer.Turn} {isIp : Bool} {went : iface.Went}
    (step : PublicTurnStep turn isIp p.driver now before after went)
    (framed : ∀ calls, turnStepCalls p turn isIp now before = ok calls → ∀ call ∈ ipCallsWriting calls, call.op.frames = true) :
    ∃ calls, IpCallsRan calls before.ifaceState.stack.ip after.ifaceState.stack.ip ∧
      ∀ call ∈ calls, call.now = before.ifaceState.stack.last_now ∧ call.op.asks := by
  obtain ⟨calls, listed, ran, asks⟩ : ∃ calls, turnStepCalls p turn isIp now before = ok calls ∧
      IpCallsRan calls before.ifaceState.stack.ip after.ifaceState.stack.ip ∧
      ∀ call ∈ calls, call.Asks before.ifaceState.stack.last_now := by
    cases turn with
    | First => obtain ⟨calls, listed, ran⟩ := tcpStepCalls_ran step; exact ⟨calls, listed, ran, tcpStepCalls_asks listed⟩
    | Second => obtain ⟨calls, listed, ran⟩ := udpStepCalls_ran step; exact ⟨calls, listed, ran, udpStepCalls_asks listed⟩
  refine ⟨calls, ran, fun call here => ?_⟩
  have framed (writes : call.op.writes = true) := framed calls listed call (List.mem_filter.mpr ⟨here, writes⟩)
  obtain ⟨tick, kind⟩ := asks call here
  obtain ⟨op, _, _, _⟩ := call
  cases op with
  | header | want | wrap => exact ⟨tick, trivial⟩
  | crosses => cases framed rfl
  | _ => exact kind.elim

/-- Such a turn keeps the routing, the messages IP owes and what paths take, and IP's clock does not go back. -/
theorem turn_asks_kept {before after : p.State} {turn : layer.Turn} {isIp : Bool} {went : iface.Went}
    (step : PublicTurnStep turn isIp p.driver now before after went)
    (framed : ∀ calls, turnStepCalls p turn isIp now before = ok calls → ∀ call ∈ ipCallsWriting calls, call.op.frames = true) :
    AsksKept before.ifaceState.stack.ip after.ifaceState.stack.ip :=
  have ⟨_, ran, asks⟩ := turn_asks step framed
  ran.asks_kept fun call here => (asks call here).2

/-- Such a turn of UDP leaves TCP alone. -/
theorem udp_turn_beside_tcp {before after : p.State} {isIp : Bool} {went : iface.Went}
    (step : PublicTurnStep .Second isIp p.driver now before after went)
    (framed : ∀ calls, turnStepCalls p .Second isIp now before = ok calls → ∀ call ∈ ipCallsWriting calls, call.op.frames = true) :
    after.sockets.tcp = before.sockets.tcp := by
  obtain ⟨_, same⟩ | ⟨rfl, turned⟩ := udp_step_turns step
  · rw [same]
  · obtain ⟨_, listed, -⟩ := udpStepCalls_ran step
    generalize after.ifaceState = face, after.sockets = set at turned
    cases turned.sent listed with
    | mk _ _ _ _ _ _ _ _ _ _ one =>
      have all_ := framed _ listed
      rw [one] at all_
      cases all_ _ (.head _)

/-- A turn of a transport, but for one whose packet stays inside the host. -/
theorem InsideSettled.turn {before after : p.State} {turn : layer.Turn} {isIp : Bool} {went : iface.Went} {m : PublicModel p} {l h}
    (settled : InsideSettled before.ifaceState.stack) (at_ : PublicPollAt p before m)
    (after_ : IpNativeUnifiedRel m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart after.ifaceState.stack.ip l h)
    (step : PublicTurnStep turn isIp p.driver now before after went)
    (clock : after.ifaceState.stack.last_now = before.ifaceState.stack.last_now)
    (medium : after.ifaceState.stack.link.medium = before.ifaceState.stack.link.medium)
    (framed : ∀ calls, turnStepCalls p turn isIp now before = ok calls → ∀ call ∈ ipCallsWriting calls, call.op.frames = true) :
    InsideSettled after.ifaceState.stack :=
  have ⟨_, ran, asks⟩ := turn_asks step framed
  settled.kept at_.ipRel.1 after_ clock medium ran fun call here => (asks call here).imp_right .inr

variable (laws : PublicPollStepLaws p) {stack : stackOn! p.link p.ip} {dev : p.D}

include laws

/-- One step of Link and IP. -/
theorem PublicPollStepLaws.lower_settled {before : p.State} {went : iface.Went} {m : PublicModel p}
    (run : iface.egress.InterfaceOf.lower_step p.link.mem p.ip.mem p.driver before.ifaceState.stack now before.dev = ok
        (went, stack, dev))
    (at_ : PublicPollAt p before m) (settled : InsideSettled before.ifaceState.stack) : InsideSettled stack := by
  obtain ⟨next, _, follows, _, _, _, _, _, _, _, _, there, _⟩ := laws.lowerStep run settled m at_
  obtain ⟨calls, made, ran⟩ := lowerStepCalls_ran run
  exact settled.kept at_.ipRel.1 (by rw [← follows.base]; exact there.ipRel.1) (lower_step_keeps_last_now run)
      (lower_step_keeps_medium run) ran
    fun call here => (lowerStepCalls_own made call here).imp_right .inl

#print axioms InsideSettled.turn
#print axioms PublicPollStepLaws.lower_settled

end StackGlue.Poll
