import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Accept.OwedTurnStep
import StackProofs.Top.Accept.RecordedOrder
import StackProofs.Top.Glue.LowerDrain
import StackProofs.Top.Glue.PollBareSilent
import StackProofs.Top.Glue.PollEgressStepsKeep
import StackProofs.Top.Glue.PollPublicPollJoinDeviceOrderLoop

/-! # A poll on bare IP sends the messages IP owes, in order

The first drain of the egress loop sends them one after the other. It ends when none is left, or when the device
refuses the length of the next one, and then the loop ends too. No step after the drain writes an ICMPv4 packet. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackAccept

variable {R MB : Usize} {D TM UM TE UE B G C O P Q Rows Addr : Type} {rest : List StackBoundary.Frame}
  {driver : device.Device D} {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE P Q Rows Addr}
  {now : time.Instant} {udpEmpty before changed : Bool}

local notation "State" => EgressState lm R MB D TM UM TE UE B G C O P Q Rows Addr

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

/-- The first drain. When the loop goes on after it, nothing is owed any more. -/
private theorem owed_drain {s s' : stackOn! lm R MB} {dev dev' : D} {continues : Bool}
    (run : StackGlue.LowerDrain driver now s dev before s' dev' continues changed) (owes : BareOwes rest s) :
    ∃ calls left, Asked driver dev calls dev' ∧ SendsOwed rest calls left ∧ BareOwes left s' ∧
      RefusedNext calls left ∧ (continues = true → left = []) := by
  induction run generalizing rest with
  | idle step | retry step =>
    obtain ⟨_, calls, left, order, sends, owes, done⟩ := owed_lower_step owes step
    exact ⟨calls, left, ⟨_, order⟩, sends, owes, .inl done, fun _ => done⟩
  | blocked step =>
    obtain ⟨_, calls, left, order, sends, owes, refused⟩ := owed_lower_step owes step
    exact ⟨calls, left, ⟨_, order⟩, sends, owes, refused, nofun⟩
  | sent step _ ih =>
    obtain ⟨_, calls, left, order, sends, owes, -⟩ := owed_lower_step owes step
    obtain ⟨more, last, order', sends', owes, refused, done⟩ := ih owes
    exact ⟨_, last, .append ⟨_, order⟩ order', sends.append sends', owes, refused.after calls, done⟩

/-- Nothing is owed, and what the device was asked since `dev₀` wrote no ICMPv4 packet. -/
private def Silent (driver : device.Device D) (dev₀ : D) (s : ifaceOn! lm R MB) (dev : D) : Prop :=
  BareOwes [] s.stack ∧ ∃ calls, Asked driver dev₀ calls dev ∧ NoIcmp4 calls

private theorem silent_kept (dev₀ : D) :
    EgressPhaseKeep (R := R) (MB := MB) (Silent driver dev₀) true driver now tcp udp where
  lower_step ran := fun ⟨owes, calls, asked, none_⟩ => by
    obtain ⟨_, more, left, order, ⟨sent, all, wrote⟩, owes, -⟩ := owed_lower_step owes ran
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp all.symm
    exact ⟨owes, _, asked.append ⟨_, order⟩, none_.append (List.map_eq_nil_iff.mp wrote)⟩
  tcp_step ran := fun ⟨owes, calls, asked, none_⟩ => by
    obtain ⟨owes, _, more, order, quiet⟩ := owed_tcp_step owes ran
    exact ⟨owes, _, asked.append ⟨_, order⟩, none_.append quiet⟩
  udp_step ran := fun ⟨owes, calls, asked, none_⟩ => by
    obtain ⟨owes, _, more, order, quiet⟩ := owed_udp_step owes ran
    exact ⟨owes, _, asked.append ⟨_, order⟩, none_.append quiet⟩
  lookups := by
    rintro _ _ _ ⟨_, _, rfl, heard⟩ ⟨owes, asked⟩
    exact ⟨⟨owes.link, owes.silent, heard.elim (· ▸ owes.ip) owes.ip.unblocked, nofun⟩, asked⟩

private theorem silent_pulled {s s' : ifaceOn! lm R MB} {set set' : sockets.SocketSet TM UM TE B G C O UE P Q Rows Addr}
    {quiet : Bool} {dev₀ dev : D} (ran : iface.InterfaceOf.pull_phase lm.mem tcp udp s set = ok (quiet, s', set')) :
    Silent driver dev₀ s dev → Silent driver dev₀ s' dev := fun ⟨owes, asked⟩ =>
  have ⟨ip, _, link, silent⟩ := pull_phase_silent owes.link owes.silent ran
  ⟨⟨link, silent, ip ▸ owes.ip, nofun⟩, asked⟩

private theorem owed_loop_on {start out : State}
    (run : EgressLoopRun driver now tcp udp true udpEmpty start out before changed)
    (owes : BareOwes rest start.ifaceState.stack) :
    ∃ calls left, Asked driver start.dev calls out.dev ∧ SendsOwed rest calls left ∧ RefusedNext calls left := by
  obtain ⟨tcpIdle, mid, resume, -, ⟨_, _, _, blocking, settled⟩, tail⟩ := run
  have device := EgressEnd.settle_dev settled
  cases blocking with
  | full lower _ =>
    obtain rfl := EgressEnd.full_stops settled
    cases tail
    rw [device]
    obtain ⟨calls, left, asked, sends, -, refused, -⟩ := owed_drain lower owes
    exact ⟨calls, left, asked, sends, refused⟩
  | @ready _ _ dev _ _ _ _ lower turns =>
    obtain ⟨calls, left, asked, sends, owes, -, done⟩ := owed_drain lower owes
    cases done rfl
    have ⟨more, asked', none_⟩ : ∃ calls, Asked driver dev calls out.dev ∧ NoIcmp4 calls := by
      have kept := silent_kept (R := R) (MB := MB) (driver := driver) (now := now) (tcp := tcp) (udp := udp) dev
      have first := kept.lookups (EgressEnd.settle_iface settled) (kept.rounds turns ⟨owes, [], ⟨_, .done _⟩, rfl⟩)
      rw [← device] at first
      cases resume with
      | false => cases tail; exact first.2
      | true => rcases kept.resume silent_pulled tail first with silent | ⟨_, _, silent, -, -⟩ <;> exact silent.2
    exact ⟨_, [], asked.append asked', sends.append ⟨[], rfl, by rw [none_]; rfl⟩, .inl rfl⟩

/-- **The egress loop on bare IP**, for the entries that the recording device leaves. -/
theorem owed_loop {start out : State} (run : EgressLoopRun driver now tcp udp true udpEmpty start out before changed)
    (owes : BareOwes rest start.ifaceState.stack) :
    ∃ entries calls, PublicDeviceOrder driver start.dev entries calls out.dev ∧
      (∀ l, EgressLoopRun (recordingDevice driver) now tcp udp true udpEmpty (start.recorded l)
        (out.recorded (l ++ entries)) before changed) ∧
      ∃ left, SendsOwed rest calls left ∧ RefusedNext calls left := by
  obtain ⟨entries, _, _, -, again⟩ := egress_loop_recorded run
  obtain ⟨calls, left, ⟨_, order⟩, ⟨sent, all, wrote⟩, refused⟩ := owed_loop_on (again []) owes
  obtain ⟨_, plain, same, order, -, writes, refusals⟩ := recorded_order order
  cases same
  exact ⟨entries, plain, order, again, left, ⟨sent, all, writes ▸ wrote⟩,
    refused.imp_right fun ⟨f, first, here⟩ => ⟨f, first, refusals ▸ here⟩⟩

#print axioms owed_loop

end StackAccept
