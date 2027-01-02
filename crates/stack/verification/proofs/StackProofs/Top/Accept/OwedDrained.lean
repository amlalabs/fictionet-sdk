import StackProofs.Top.Accept.OwedTurnStep
import StackProofs.Top.Accept.RecordedOrder
import StackProofs.Top.Glue.BareOwesSettled
import StackProofs.Top.Glue.PollBareSilent
import StackProofs.Top.Glue.PollEgressBareLinkKept
import StackProofs.Top.Glue.PollKept
import StackProofs.Top.Glue.PollPublicPollJoinDeviceOrderModel
import StackProofs.Top.Glue.PollReturnsEgressDrain
import StackProofs.Top.Glue.WaitsKept

/-! # A poll on bare IP sends the messages IP owes, in order

The first drain of the egress loop sends them one after the other. It ends when none is left, or when the device
refuses the length of the next one, and then the loop ends too. No step after the drain writes an ICMPv4 packet. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open StackGlue.Poll

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackAccept

variable {im : IpMemory} {D : Type} {rest : List StackBoundary.Frame} {driver : device.Device D}
  {now : fictionet_core.Time} {udpEmpty before changed : Bool}

/-- `calls` are what the device was asked from `dev` to `dev'`. -/
def Asked (driver : device.Device D) (dev : D) (calls : List (PublicDeviceCall D)) (dev' : D) : Prop :=
  ∃ entries, PublicDeviceOrder driver dev entries calls dev'

private theorem Asked.append {dev mid dev' : D} {calls more : List (PublicDeviceCall D)}
    (one : Asked driver dev calls mid) (two : Asked driver mid more dev') : Asked driver dev (calls ++ more) dev' := by
  obtain ⟨_, one⟩ := one
  obtain ⟨_, two⟩ := two
  exact ⟨_, one.append two⟩

private theorem wroteIn_append (a b : List (PublicDeviceCall D)) : wroteIn (a ++ b) = wroteIn a ++ wroteIn b :=
  List.filterMap_append ..

private theorem refusedIn_append (a b : List (PublicDeviceCall D)) : refusedIn (a ++ b) = refusedIn a ++ refusedIn b :=
  List.filterMap_append ..

private theorem NoIcmp4.append {a b : List (PublicDeviceCall D)} (one : NoIcmp4 a) (two : NoIcmp4 b) : NoIcmp4 (a ++ b) := by
  rw [NoIcmp4, wroteIn_append, List.filter_append, one, two, List.append_nil]

private theorem SendsOwed.append {left last : List StackBoundary.Frame} {a b : List (PublicDeviceCall D)}
    (one : SendsOwed rest a left) (two : SendsOwed left b last) : SendsOwed rest (a ++ b) last := by
  obtain ⟨sent, rfl, wrote⟩ := one
  obtain ⟨more, rfl, wrote'⟩ := two
  exact ⟨sent ++ more, (List.append_assoc ..).symm, by
    rw [wroteIn_append, List.filter_append, List.map_append, wrote, wrote', List.map_append]⟩

private theorem RefusedNext.after {left : List StackBoundary.Frame} (a : List (PublicDeviceCall D))
    {b : List (PublicDeviceCall D)} (refused : RefusedNext b left) : RefusedNext (a ++ b) left := by
  refine refused.imp_right fun ⟨f, first, here⟩ => ⟨f, first, ?_⟩
  rw [refusedIn_append]
  exact List.mem_append_right _ here

variable {p : PublicProfile} {start out : p.State}

/-- The first drain. When the loop goes on after it, nothing is owed any more. -/
private theorem owed_drain {isIp : Bool} {i : p.Iface} {set : p.Sockets} {s s' : stackOn! p.link p.ip} {dev dev' : p.D}
    {continues : Bool} (run : StackGlue.LowerDrain p.driver now s dev before s' dev' continues changed)
    (here : PublicLowerState p isIp ⟨{ i with stack := s }, dev, set⟩) (owes : BareOwes rest s) :
    ∃ calls left, Asked p.driver dev calls dev' ∧ SendsOwed rest calls left ∧ BareOwes left s' ∧
      RefusedNext calls left ∧ (continues = true → left = []) := by
  have reached {s dev} : PublicLowerState p isIp ⟨{ i with stack := s }, dev, set⟩ → IpReached s.ip s.last_now :=
    fun ⟨⟨_, at_, _⟩, _⟩ => at_.lower.ip_reached
  induction run generalizing rest with
  | idle step | retry step =>
    obtain ⟨_, calls, left, order, sends, owes, done⟩ := owed_lower_step owes (reached here) step
    exact ⟨calls, left, ⟨_, order⟩, sends, owes, .inl done, fun _ => done⟩
  | blocked step =>
    obtain ⟨_, calls, left, order, sends, owes, refused⟩ := owed_lower_step owes (reached here) step
    exact ⟨calls, left, ⟨_, order⟩, sends, owes, refused, nofun⟩
  | sent step _ ih | dropped step _ _ ih =>
    obtain ⟨_, calls, left, order, sends, owes, -⟩ := owed_lower_step owes (reached here) step
    obtain ⟨more, last, order', sends', owes, refused, done⟩ :=
      ih (here.lower_step (public_poll_step_laws p) (s := { i with stack := _ }) step) owes
    exact ⟨_, last, .append ⟨_, order⟩ order', sends.append sends', owes, refused.after calls, done⟩

/-- Nothing is owed, and what the device was asked since `dev₀` wrote no ICMPv4 packet. -/
private def Silent (dev₀ : p.D) (s : p.State) : Prop :=
  BareOwes [] s.ifaceState.stack ∧ ∃ calls, Asked p.driver dev₀ calls s.dev ∧ NoIcmp4 calls

private theorem silent_kept (dev₀ : p.D) : PhaseKept p .Ip LowerRest (Silent dev₀) where
  rest := lower_rest_kept
  lower _ reached held ran := by
    obtain ⟨owes, _, asked, none_⟩ := held
    obtain ⟨_, _, _, order, ⟨_, all, wrote⟩, owes, -⟩ := owed_lower_step owes reached.ip_reached ran
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp all.symm
    exact ⟨owes, _, asked.append ⟨_, order⟩, none_.append (List.map_eq_nil_iff.mp wrote)⟩
  tcp here _ held ran := by
    obtain ⟨owes, _, asked, none_⟩ := held
    obtain ⟨m, at_, turn⟩ := here
    obtain rfl := turn.medium.trans (congrArg isIpMediumBool (at_.lower.medium.symm.trans owes.link.medium))
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, there, _, _, _, _, _, _, _, native⟩ :=
      (public_poll_step_laws p).tcpStep (turn.medium.trans (by rw [at_.lower.medium])) ran m at_ turn.synced turn.ready
    obtain ⟨_, _, order, quiet⟩ := owed_tcp_step owes at_.ipRead ran
    exact ⟨owes.turned turn.ready.settled native there (tcp_step_bare_link ran) fun keep =>
        (tcp_step_keeps_ip_property keep _ _ _ _ ran).1,
      _, asked.append ⟨_, order⟩, none_.append quiet⟩
  udp here _ held ran := by
    obtain ⟨owes, _, asked, none_⟩ := held
    obtain ⟨m, at_, turn⟩ := here
    obtain rfl := turn.medium.trans (congrArg isIpMediumBool (at_.lower.medium.symm.trans owes.link.medium))
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, there, _, _, _, _, _, _, _, native⟩ :=
      (public_poll_step_laws p).udpStep (turn.medium.trans (by rw [at_.lower.medium])) ran m at_ turn.synced turn.ready
    obtain ⟨_, _, order, quiet⟩ := owed_udp_step owes at_.ipRead ran
    exact ⟨owes.turned turn.ready.settled native there (udp_step_bare_link ran) fun keep =>
        (udp_step_keeps_ip_property keep _ _ _ _ ran).1,
      _, asked.append ⟨_, order⟩, none_.append quiet⟩
  withTcp held _ := held
  inside here held run := ⟨held.1.settles here nofun run, by cases run; exact held.2⟩
  pulled held _ := held

private theorem silent_carried (dev₀ : p.D) :
    LoopCarries p true now (fun _ => Silent dev₀) (fun _ s => Silent dev₀ s ∧ LowerRest s.ifaceState.stack) where
  phase _ _ := (silent_kept dev₀).loop rfl
  ended _ held run := EgressEnd.settle_keeps {
    lookups := fun turn ⟨owes, asked⟩ => by
      cases turn with
      | turn => exact ⟨⟨owes.link, owes.silent, owes.ip, nofun⟩, asked⟩
      | told _ heard => exact ⟨⟨owes.link, owes.silent, owes.ip.unblocked heard, nofun⟩, asked⟩
    textWaits := fun _ held => held
    runTimers := fun _ held => held } run held
  again _ held pulled :=
    have ⟨ip, _, link, silent⟩ := pull_phase_silent held.1.link held.1.silent pulled
    ⟨⟨link, silent, ip ▸ held.1.ip, nofun⟩, held.2⟩

/-- The first phase: a device that refuses a length ends the loop, or all is sent and what follows writes no ICMPv4 packet. -/
private theorem owed_phase {tcpIdle resume noFull : Bool}
    (phase : EgressPhaseAnswered p.driver now p.tcp p.udp true udpEmpty tcpIdle start before out changed resume noFull)
    (here : PublicLoopState p true start) (owes : BareOwes rest start.ifaceState.stack)
    (goes : ∀ f ∈ rest, ToNeighbour start.ifaceState.stack.ip.host f) :
    (resume = false ∧ ∃ calls left, Asked p.driver start.dev calls out.dev ∧ SendsOwed rest calls left ∧ RefusedNext calls left) ∨
      ∃ calls dev, Asked p.driver start.dev calls dev ∧ SendsOwed rest calls [] ∧ PublicLoopState p true out ∧ Silent dev out := by
  have laws := public_poll_step_laws p
  cases phase with
  | full inside lower settled =>
    obtain ⟨calls, left, asked, sends, -, refused, -⟩ := owed_drain lower (here.inside laws inside) (owes.settles here goes inside)
    rw [EgressEnd.settle_dev settled]
    exact .inl ⟨rfl, calls, left, by cases inside; exact asked, sends, refused⟩
  | ready inside lower turns settled =>
    have begun := here.inside laws inside
    obtain ⟨calls, left, asked, sends, owes, -, done⟩ := owed_drain lower begun (owes.settles here goes inside)
    cases done rfl
    obtain ⟨there, silent, -⟩ := rounds_kept laws ((silent_carried _).phase udpEmpty tcpIdle) turns (begun.drained laws lower)
      ⟨⟨owes, [], ⟨_, .done _⟩, rfl⟩, drained_rests lower_rest_kept laws lower rfl begun⟩
    exact .inr ⟨calls, _, by cases inside; exact asked, sends, there.settle laws settled,
      (silent_carried (now := now) _).ended (tcpIdle := tcpIdle) there silent settled⟩

private theorem owed_loop_on (run : EgressLoopRun p.driver now p.tcp p.udp true udpEmpty start out before changed)
    (here : PublicLoopState p true start) (owes : BareOwes rest start.ifaceState.stack)
    (goes : ∀ f ∈ rest, ToNeighbour start.ifaceState.stack.ip.host f) :
    ∃ calls left, Asked p.driver start.dev calls out.dev ∧ SendsOwed rest calls left ∧ RefusedNext calls left := by
  have finish {calls dev} (asked : Asked p.driver start.dev calls dev) (sends : SendsOwed rest calls []) (silent : Silent dev out) :
      ∃ calls left, Asked p.driver start.dev calls out.dev ∧ SendsOwed rest calls left ∧ RefusedNext calls left :=
    have ⟨_, _, asked', none_⟩ := silent
    ⟨_, [], asked.append asked', sends.append ⟨[], rfl, by rw [none_]; rfl⟩, .inl rfl⟩
  obtain ⟨_, answered, _⟩ := egress_loop_answered run
  cases answered with
  | once _ phase =>
    obtain ⟨-, ends⟩ | ⟨_, _, asked, sends, -, silent⟩ := owed_phase phase here.begun owes goes
    · exact ends
    · exact finish asked sends silent
  | resumed _ phase tail =>
    obtain ⟨no, -⟩ | ⟨_, dev, asked, sends, there, silent⟩ := owed_phase phase here.begun owes goes
    · cases no
    · exact finish asked sends (tail.keeps (public_poll_step_laws p) (silent_carried dev) there silent).2.1

/-- **The egress loop on bare IP**, for the entries that the recording device leaves. -/
theorem owed_loop {m : PublicModel p} (run : EgressLoopRun p.driver now p.tcp p.udp true udpEmpty start out before changed)
    (reached : PublicPollAt p start m) (synced : PublicSynced p start m) (owes : BareOwes rest start.ifaceState.stack)
    (goes : ∀ f ∈ rest, ToNeighbour start.ifaceState.stack.ip.host f) :
    ∃ entries calls, PublicDeviceOrder p.driver start.dev entries calls out.dev ∧
      (∀ l, EgressLoopRun (recordingDevice p.driver) now p.tcp p.udp true udpEmpty (start.recorded l)
        (out.recorded (l ++ entries)) before changed) ∧
      ∃ left, SendsOwed rest calls left ∧ RefusedNext calls left := by
  obtain ⟨entries, _, _, -, again⟩ := egress_loop_recorded run
  have here : PublicLoopState p.recording true (start.recorded []) :=
    ⟨m.recording, reached.recording [], synced, congrArg isIpMediumBool (owes.link.medium.symm.trans reached.lower.medium)⟩
  obtain ⟨calls, left, ⟨_, order⟩, ⟨sent, all, wrote⟩, refused⟩ :=
    owed_loop_on (p := p.recording) (start := start.recorded []) (again []) here owes goes
  obtain ⟨_, plain, same, order, -, writes, refusals⟩ := recorded_order order
  cases same
  exact ⟨entries, plain, order, again, left, ⟨sent, all, writes ▸ wrote⟩,
    refused.imp_right fun ⟨f, first, here⟩ => ⟨f, first, refusals ▸ here⟩⟩

#print axioms owed_loop

end StackAccept
