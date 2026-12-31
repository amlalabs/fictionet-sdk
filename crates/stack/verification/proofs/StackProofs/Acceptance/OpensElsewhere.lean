import StackProofs.Acceptance.OneAddress
import StackProofs.OnePair.CallOctets
import StackProofs.Top.Accept.TellsOpens
import TcpLayer.Top.Calls.OpenedNames
import TcpLayer.Top.Join.UndialledPeer

/-! # A program that opens connections to other hosts alone leaves no OPEN to its own

`Replay.undialled`: no passive OPEN stands on TCP's log, and no active one to 192.0.2.1. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopJoin (project project_append subLog_hostLog_append Undialled)

set_option autoImplicit false

namespace StackAccept

variable {o : Offsets} {s : Settings} {steps : List Step} {g : Program} {r : Records}

theorem Elsewhere.away {address : addresses.Address} (away : Elsewhere address) : tcpToAddr address ≠ .v4 3221225985#32 := by
  cases address with
  | V4 octets => exact fun is => away.2 (congrArg BitVec.toNat (AddressesRoutes.Address.v4.inj is))
  | V6 _ => cases away.1

/-- An OPEN that a step left on TCP's log is a call of the program in it, with the name it was answered with, which is
that of the log. -/
theorem Replay.open_told {told : Program} {more : Records} {step : Step} (before : Replay o s steps g r)
    (after : RecordsHold o s (r.and more)) (shown : setsTcpClock step.call = false → CallsOnly more)
    (tells : Tells o s r more g told step) {id t : Nat} {pair opens} {user : TcpProtoSpec.UserCall}
    (inside : ⟨pair, opens, .entry (.user t user)⟩ ∈ subLog id (toHostLog (project more.tcpLog)))
    (isOpen : (Ev.entry (.user t user) : Ev fictionet_interface_datagrams.IcmpMessage).isOpen = true) :
    ∃ c, ∃ data : Slice U8, ∃ nm, .opened c nm ∈ userCalls more.tcpEvents ∧ id = tcpNameId nm ∧
      tcpReading.above [] (.call (c, data)) = opens.elim (.call id user.toAsk) (.opens · user.toAsk) := by
  obtain ⟨-, above, up, -⟩ := (OnePair.kept_of_replay before).step after.crossed.tcp
  by_cases sets : setsTcpClock step.call = true
  · refine absurd (TcpTop.no_open (fun q here => userCalls_ne_nil here (OnePair.quiet_of_sets _ sets tells.1.1).1) above inside) ?_
    rw [isOpen]; decide
  obtain ⟨before, after, c, data, nm, out, crossed, named, opens, reads⟩ := TcpTop.open_crossed
    (OnePair.calls_octets ⟨0#usize, 0#u64⟩ (shown (Bool.eq_false_of_not_eq_true sets)) (OnePair.TellsSockets.moved tells.1).answered).1
    above up inside isOpen
  refine ⟨c, data, nm, ?_, named, reads⟩
  rw [crossed, userCalls_append_of_start (by rintro _ ⟨⟩)]
  obtain ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ := opens <;> exact List.mem_append_right _ (List.mem_cons_self ..)

/-- **No OPEN of such a program is passive or for 192.0.2.1.** -/
theorem Replay.undialled (replay : Replay o s steps g r) (each : ∀ step ∈ steps, Outward s.medium step) :
    Undialled (toHostLog (project r.tcpLog)) (.v4 3221225985#32) := by
  induction replay with
  | nil => exact fun _ _ inside => nomatch inside
  | @next steps _ r before step more told _ hold shown tells _ ih =>
    have ih := ih fun step inside => each step (List.mem_append_left _ inside)
    have out := (each step (List.mem_append_right _ (.head _))).1
    intro id x inside t
    rw [show (r.and more).tcpLog = r.tcpLog ++ more.tcpLog from rfl, project_append, subLog_hostLog_append] at inside
    rcases List.mem_append.mp inside with old | new
    · exact ih id x old t
    obtain ⟨_, opens, ev⟩ := x
    have told_ {user} (is : ev = Ev.entry (.user t user)) (isOpen) :=
      before.open_told hold shown.calls tells (is ▸ new) (user := user) isOpen
    have asks {c : fictionet_interface_streams.tcp.TcpHostCall} {nm} (opened : .opened c nm ∈ userCalls more.tcpEvents) :
        ∃ row la lp remote port, c = .OpenActive row la lp remote port ∧ Elsewhere remote := by
      obtain ⟨_, _, _, _, _, _, call, rfl⟩ | ⟨_, waits, -⟩ := tells.opens opened
      · exact ⟨_, _, _, _, _, rfl, by rwa [call] at out⟩
      · generalize step.call = call at waits out
        cases call <;> first | exact out.elim | exact waits.elim
    refine ⟨fun w is => ?_, fun here b route port remote is active => ?_⟩
    · obtain ⟨_, _, _, opened, -, reads⟩ := told_ is rfl
      obtain ⟨_, _, _, _, _, rfl, -⟩ := asks opened
      cases opens <;> cases reads
    · obtain ⟨_, _, _, opened, -, reads⟩ := told_ is rfl
      obtain ⟨_, _, _, _, _, rfl, away⟩ := asks opened
      cases active
      cases reads
      exact away.away

end StackAccept
