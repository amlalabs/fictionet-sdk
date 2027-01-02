import StackProofs.Top.Accept.OwedTurnStep
import StackProofs.Top.Accept.RunDevice
import StackProofs.Top.Glue.BareOwesSettled
import StackProofs.Top.Glue.LowerStepOwn
import StackProofs.Top.Glue.OneGiven
import StackProofs.Top.Glue.PollBareSilent
import StackProofs.Top.Glue.PollEgressBareLinkKept
import StackProofs.Top.Glue.PollInterfaceApart
import StackProofs.Top.Glue.PollPublicPollJoinDeviceOrderModel
import StackProofs.Top.Glue.PollRankUdpFrame
import StackProofs.Top.Glue.PollReturnsEgressStands
import StackProofs.Top.Glue.PollUdpRetryClock

/-! # While messages of IP wait, the frames of TCP and UDP take turns with them

`Owing` is what stands in a poll on bare IP that has sent some of the messages IP owed. Each step of the poll keeps it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

section Calls

variable {D : Type} {driver : device.Device D} {rest left last : List StackBoundary.Frame} {a b : List (PublicDeviceCall D)}

/-- `calls` are what the device was asked from `dev` to `dev'`. -/
def Asked (driver : device.Device D) (dev : D) (calls : List (PublicDeviceCall D)) (dev' : D) : Prop :=
  ∃ entries, PublicDeviceOrder driver dev entries calls dev'

private theorem Asked.append {dev mid dev' : D} (one : Asked driver dev a mid) (two : Asked driver mid b dev') :
    Asked driver dev (a ++ b) dev' := by
  obtain ⟨_, one⟩ := one
  obtain ⟨_, two⟩ := two
  exact ⟨_, one.append two⟩

private theorem SendsOwed.append (one : SendsOwed rest a left) (two : SendsOwed left b last) : SendsOwed rest (a ++ b) last := by
  obtain ⟨sent, rfl, wrote⟩ := one
  obtain ⟨more, rfl, wrote'⟩ := two
  exact ⟨sent ++ more, (List.append_assoc ..).symm, by
    rw [wroteIn_append, List.filter_append, List.map_append, wrote, wrote', List.map_append]⟩

private theorem RefusedNext.after (a : List (PublicDeviceCall D)) (refused : RefusedNext b left) : RefusedNext (a ++ b) left :=
  refused.imp_right fun ⟨f, first, here⟩ => ⟨f, first, by
    rw [refusedIn_append]; exact List.mem_append_right _ here⟩

end Calls

/-- The frames of TCP and UDP in `went` are at most one more than the others, and no more than those when the last frame was one
of the others (`own`). -/
def InTurns (own : Bool) (went : List (List U8)) : Prop :=
  went.countP isTransport4 + own.toNat ≤ went.countP (! isTransport4 ·) + 1

private theorem InTurns.own {own : Bool} {went : List (List U8)} {frame : List U8} (turns : InTurns own went)
    (not_ : isTransport4 frame = false) : InTurns true (went ++ [frame]) := by
  simp only [InTurns, List.countP_append, List.countP_singleton, not_, Bool.not_false, Bool.toNat_true] at *
  grind

private theorem InTurns.gave {went more : List (List U8)} (turns : InTurns true went) (one : more.length ≤ 1) :
    InTurns false (went ++ more) := by
  have most := List.countP_le_length (p := isTransport4) (l := more)
  simp only [InTurns, List.countP_append, Bool.toNat_true, Bool.toNat_false] at *
  omega

variable {p : PublicProfile} {start s after : p.State} {rest left : List StackBoundary.Frame}
  {calls more : List (PublicDeviceCall p.D)} {own : Bool} {now : fictionet_core.Time} {went : iface.Went}

/-- Since `start` the device was asked `calls`, and of the messages `rest` IP still owes `left`. While it owes any, the frames that
went are in turns, with all those before them that were (`past`). -/
structure Owing (start : p.State) (rest : List StackBoundary.Frame) (calls : List (PublicDeviceCall p.D))
    (left : List StackBoundary.Frame) (own : Bool) (s : p.State) : Prop where
  asked : Asked p.driver start.dev calls s.dev
  sends : SendsOwed rest calls left
  owes : BareOwes left s.ifaceState.stack
  turns : left = [] ∨ ∀ past, InTurns start.ifaceState.stack.own_last past → InTurns own (past ++ wroteIn calls)
  beside : apart s.ifaceState = apart start.ifaceState

namespace Owing

/-- Before the first step. -/
theorem begun (owes : BareOwes rest s.ifaceState.stack) : Owing s rest [] rest s.ifaceState.stack.own_last s :=
  ⟨⟨[], .done _⟩, ⟨[], rfl, rfl⟩, owes, .inr fun past turns => (List.append_nil past).symm ▸ turns, rfl⟩

theorem fewer (owing : Owing start rest calls left own s) : left <:+ rest :=
  have ⟨_, all, _⟩ := owing.sends
  all ▸ List.suffix_append ..

/-- A step that asks the device nothing. -/
theorem at_ (owing : Owing start rest calls left own s) (owes : BareOwes left after.ifaceState.stack) (dev : after.dev = s.dev)
    (beside : apart after.ifaceState = apart s.ifaceState) : Owing start rest calls left own after :=
  { owing with asked := dev ▸ owing.asked, owes, beside := beside.trans owing.beside }

/-- When nothing is owed any more it doesn't matter whose the last frame was. -/
theorem any {own' : Bool} (owing : Owing start rest calls [] own s) : Owing start rest calls [] own' s :=
  { owing with turns := .inl rfl }

/-- A step below the transports. -/
theorem lower {i : p.Iface} {dev dev' : p.D} {set : p.Sockets} {stack : stackOn! p.link p.ip}
    (owing : Owing start rest calls left i.stack.own_last ⟨i, dev, set⟩) (reached : IpReached i.stack.ip i.stack.last_now)
    (ready : LowerStackReady i.stack)
    (ran : iface.egress.InterfaceOf.lower_step p.link.mem p.ip.mem p.driver i.stack now dev = ok (went, stack, dev')) :
    ∃ more left', left' <:+ left ∧ Owing start rest (calls ++ more) left' stack.own_last ⟨{ i with stack }, dev', set⟩ ∧
      (went = .Nothing → left' = []) ∧ (went ≠ .Sent → left' = [] ∨ went = .Full ∧ RefusedNext (calls ++ more) left') := by
  obtain ⟨_, more, left', order, sends, owes, done⟩ := owed_lower_step owing.owes reached ran
  have fewer : left' <:+ left := by obtain ⟨_, rfl, -⟩ := sends; exact List.suffix_append ..
  have none_ (all : left = []) : left' = [] := List.suffix_nil.mp (all ▸ fewer)
  have made (turns : left' = [] ∨ ∀ past, InTurns start.ifaceState.stack.own_last past →
      InTurns stack.own_last (past ++ (wroteIn calls ++ wroteIn more))) :
      Owing start rest (calls ++ more) left' stack.own_last ⟨{ i with stack }, dev', set⟩ :=
    ⟨owing.asked.append ⟨_, order⟩, owing.sends.append sends, owes, by rw [wroteIn_append]; exact turns, owing.beside⟩
  refine ⟨more, left', fewer, ?_⟩
  cases went with
  | Nothing | Retry => exact ⟨made (.inl done), fun _ => done, fun _ => .inl done⟩
  | Sent =>
    obtain ⟨_, one, not_⟩ := done
    rw [one, lower_step_sent_own ran] at made
    exact ⟨by rw [lower_step_sent_own ran]; exact made (owing.turns.imp none_ fun turns past before =>
      List.append_assoc .. ▸ (turns past before).own not_), nofun, fun unsent => absurd rfl unsent⟩
  | Full =>
    rw [done.2, List.append_nil, lower_step_unsent_own ready ran nofun] at made
    exact ⟨by rw [lower_step_unsent_own ready ran nofun]; exact made (owing.turns.imp_left none_), nofun, fun _ => .inr ⟨rfl, done.1.after calls⟩⟩

/-- A step of a transport, where it has the turn. -/
private theorem transport (owing : Owing start rest calls left true s) (order : Asked p.driver s.dev more after.dev)
    (quiet : NoIcmp4 more) (one : OneWrite went more) (owes : BareOwes left after.ifaceState.stack)
    (beside : apart after.ifaceState = apart s.ifaceState) :
    (went ≠ .Sent → Owing start rest (calls ++ more) left true after) ∧
      (went = .Sent → Owing start rest (calls ++ more) left false after) := by
  have made {own : Bool} (turns : left = [] ∨ ∀ past, InTurns start.ifaceState.stack.own_last past →
      InTurns own (past ++ wroteIn (calls ++ more))) : Owing start rest (calls ++ more) left own after :=
    ⟨owing.asked.append order, owing.sends.append ⟨[], rfl, congrArg (List.map RfcFormIpReading.ipWire) quiet⟩, owes, turns, beside.trans owing.beside⟩
  constructor
  · exact fun unsent => made (by rw [wroteIn_append, one.unsent unsent, List.append_nil]; exact owing.turns)
  · exact fun _ => made (owing.turns.imp_right fun turns past before => by
      rw [wroteIn_append, ← List.append_assoc]; exact (turns past before).gave one.one)

theorem tcp {isIp : Bool} (owing : Owing start rest calls left true s) (here : PublicTurnState p isIp s)
    (ran : iface.egress.InterfaceOf.tcp_step isIp p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets =
      ok (went, after.toTuple)) :
    ∃ more, (went ≠ .Sent → Owing start rest (calls ++ more) left true after) ∧
      (went = .Sent → Owing start rest (calls ++ more) left false after) := by
  obtain ⟨⟨m, reached, turn⟩, -⟩ := here
  obtain rfl := turn.medium.trans (congrArg isIpMediumBool (reached.lower.medium.symm.trans owing.owes.link.medium))
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, there, _, _, _, _, _, _, _, native⟩ :=
    (public_poll_step_laws p).tcpStep (turn.medium.trans (by rw [reached.lower.medium])) ran m reached turn.synced turn.ready
  obtain ⟨_, more, order, quiet, one⟩ := owed_tcp_step owing.owes reached.ipRead ran
  exact ⟨more, owing.transport ⟨_, order⟩ quiet one (owing.owes.turned turn.ready.settled native there (tcp_step_bare_link ran)
    fun keep => (tcp_step_keeps_ip_property keep _ _ _ _ ran).1) (tcp_step_keeps_apart ran)⟩

theorem udp {isIp : Bool} (owing : Owing start rest calls left true s) (here : PublicTurnState p isIp s)
    (ran : iface.egress.InterfaceOf.udp_step isIp p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets =
      ok (went, after.toTuple)) :
    ∃ more, (went ≠ .Sent → Owing start rest (calls ++ more) left true after) ∧
      (went = .Sent → Owing start rest (calls ++ more) left false after) := by
  obtain ⟨⟨m, reached, turn⟩, -⟩ := here
  obtain rfl := turn.medium.trans (congrArg isIpMediumBool (reached.lower.medium.symm.trans owing.owes.link.medium))
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, there, _, _, _, _, _, _, _, native⟩ :=
    (public_poll_step_laws p).udpStep (turn.medium.trans (by rw [reached.lower.medium])) ran m reached turn.synced turn.ready
  obtain ⟨_, more, order, quiet, one⟩ := owed_udp_step owing.owes reached.ipRead ran
  exact ⟨more, owing.transport ⟨_, order⟩ quiet one (owing.owes.turned turn.ready.settled native there (udp_step_bare_link ran)
    fun keep => (udp_step_keeps_ip_property keep _ _ _ _ ran).1) (udp_step_keeps_apart ran)⟩

/-- The clocks before the transports' turn. -/
theorem clocks {m : PublicModel p} (owing : Owing start rest calls left own s) (reached : PublicLowerReached p s.ifaceState m)
    (clocked : BetweenClocked s after) :
    Owing start rest calls left own after :=
  owing.at_ (owing.owes.clocks reached.ip_reached reached.time_small clocked) (by cases clocked; rfl) (by cases clocked; rfl)

/-- What IP owes the host itself is settled. -/
theorem inside {isIp : Bool} (owing : Owing start rest calls left own s) (here : PublicLoopState p isIp s)
    (goes : ∀ f ∈ left, ToNeighbour s.ifaceState.stack.ip.host f) (run : PhaseSettles p.tcp p.udp s after) :
    Owing start rest calls left own after ∧ after.ifaceState.stack.own_last = s.ifaceState.stack.own_last := by
  have owes := owing.owes.settles here goes run
  obtain ⟨call⟩ := run
  have beside := (StackEffect.Tx.SettlesInside.of_due call).beside
  exact ⟨owing.at_ owes rfl rfl, congrArg (·.own_last) beside⟩

/-- The end of a phase. -/
theorem settle {isIp : Bool} {ended : EgressEnd} {marked : Bool} {answer : Bool × Bool}
    (owing : Owing start rest calls left own s) (here : PublicLoopState p isIp s)
    (run : ended.settle p.tcp p.udp s marked = ok (answer, after)) :
    Owing start rest calls left own after ∧ after.ifaceState.stack.own_last = s.ifaceState.stack.own_last := by
  obtain ⟨_, taken, -, _, _, same, heard⟩ := EgressEnd.settle_iface run
  have ⟨link, silent, ip, fits⟩ := owing.owes
  cases taken with
  | asked off => obtain ⟨⟨_, at_, _⟩, _⟩ := here; rw [at_.lower.bare link.medium] at off; cases off
  | none =>
  exact ⟨owing.at_ (by rw [same]; exact ⟨link, silent, heard.elim (· ▸ ip) ip.unblocked, fits⟩) (EgressEnd.settle_beside run).1
    (by rw [same]; rfl), by rw [same]⟩

/-- The pull phase before a phase that is taken again. -/
theorem pull {quiet : Bool} {face : p.Iface} {set : p.Sockets} (owing : Owing start rest calls left own s)
    (run : iface.InterfaceOf.pull_phase p.link.mem p.ip.mem p.tcp p.udp s.ifaceState s.sockets = ok (quiet, face, set)) :
    Owing start rest calls left own ⟨face, s.dev, set⟩ ∧ face.stack.own_last = s.ifaceState.stack.own_last := by
  obtain ⟨ip, -, link, silent, mtu, own⟩ := pull_phase_silent owing.owes.link owing.owes.silent run
  obtain ⟨_, same⟩ := pull_phase_beside run
  exact ⟨owing.at_ ⟨link, silent, ip ▸ owing.owes.ip, by rw [mtu]; exact owing.owes.fits⟩ rfl (by rw [same]; rfl), own⟩

/-- A turn of one packet: before it the last frame was one of the layers below. -/
theorem given (start : p.State) (rest : List StackBoundary.Frame) :
    OneGiven p (fun s => s.ifaceState.stack.own_last = true ∧ ∃ calls left, Owing start rest calls left true s)
      (fun s => ∃ calls left, Owing start rest calls left false s) where
  tcp here held ran := by
    obtain ⟨last, _, _, owing⟩ := held
    obtain ⟨_, unsent, sent⟩ := owing.tcp here ran
    exact ⟨fun no => ⟨(congrArg Prod.snd (tcp_step_leaves ran)).trans last, _, _, unsent no⟩, fun is => ⟨_, _, sent is⟩⟩
  udp here held ran := by
    obtain ⟨last, _, _, owing⟩ := held
    obtain ⟨_, unsent, sent⟩ := owing.udp here ran
    exact ⟨fun no => ⟨(congrArg Prod.snd (udp_step_leaves ran)).trans last, _, _, unsent no⟩, fun is => ⟨_, _, sent is⟩⟩
  withTcp held _ := ⟨held.1, _, _, held.2.choose_spec.choose_spec.at_ held.2.choose_spec.choose_spec.owes rfl rfl⟩
  gaveTcp held _ := ⟨_, _, held.choose_spec.choose_spec.at_ held.choose_spec.choose_spec.owes rfl rfl⟩

end Owing

end StackAccept
