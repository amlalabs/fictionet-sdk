import StackProofs.Acceptance.OpensElsewhere
import StackProofs.Top.Accept.DialsLeft

/-! # A stack that says an OPEN was refused and keeps it on TCP's log

Where only calls and answers pass between the program and TCP (`CallShows.calls`), and no call stands without its answer behind it
(`AroundOpen`), an OPEN on TCP's log is a call that was answered with its name. A refused `connect` has no such call, and a
refused `listen` or `accept` of a listener for one client at a time has none. So a stack that opens, says that it was refused and
takes the connection back with an ABORT is refused, whether the ABORT is a call or a notice. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopJoin (project)

set_option autoImplicit false

namespace StackAccept

/-- The call was to open, and is refused. A listener is opened for one client at a time: of the places of a larger one, those that
were had listen until the call gives them up again, and those of a refused `accept` may listen again
(`refused_listener_leaves_nothing`, `refused_accept_keeps_listening`). -/
def RefusedOne : ProgramCall → Prop
  | .listenerOpen _ backlog _ _ (.Err why) => why = .Full → backlog.val ≤ 1
  | .tcpAccept listener (.Err _) _ => listener.held.val ≤ 1
  | call => OpenRefused call

/-- Where it passes over one socket at most and can't make it listen again, it opened nothing. -/
private theorem PassesOver.one_refused {o : Offsets} {s : Settings} {r now : Records} {step : Step} {at_ calls g list left ready}
    (passes : PassesOver o s r step now at_ calls g list left ready) (one : list.length ≤ 1)
    (refused : list = [] ∨ ready = false) : ∀ c ∈ calls, ∃ old, AroundOpen old .none c := by
  cases passes with
  | none => simp
  | waits _ _ more =>
    obtain rfl := List.length_eq_zero_iff.mp (Nat.le_zero.mp (Nat.le_of_succ_le_succ one))
    cases more
    simp at refused
  | @again _ _ _ _ _ _ _ _ answer _ _ listen more =>
    obtain rfl := List.length_eq_zero_iff.mp (Nat.le_zero.mp (Nat.le_of_succ_le_succ one))
    cases more
    cases answer with
    | Ok => simp at refused
    | Err => exact fun c inside => ⟨_, listen.1 c (by simpa using inside)⟩

private theorem socketsFrom_length_le (g : Program) (first : Option sockets.TcpHandle) (most : Nat) :
    (g.socketsFrom first most).length ≤ most := by
  induction most generalizing first with
  | zero => simp [Program.socketsFrom]
  | succ _ ih => cases first <;> simp [Program.socketsFrom, ih]

private theorem Fills.held_more {o : Offsets} {s : Settings} {r : Records} {step : Step} {calls g listener g' kept}
    (fills : Fills o s r step calls g listener g' kept) : listener.held.val ≤ kept.held.val := by
  induction fills with
  | socket _ one _ _ _ _ ih => exact (Nat.le_succ _).trans (one.ge.trans ih)
  | _ => rfl

/-- A call for one place that was refused opened nothing. -/
private theorem TellsUser.refused {o : Offsets} {s : Settings} {r now : Records} {step : Step} {calls g told call}
    (tells : TellsUser o s r step now calls g told call) (refused : RefusedOne call) :
    ∀ c ∈ calls, ∃ old, AroundOpen old none c := by
  cases call <;> try exact refused.elim
  case tcpListen _ _ out | tcpConnect _ _ _ out =>
    cases out with
    | Ok => exact refused.elim
    | Err => exact fun c inside => ⟨_, tells.1 c inside⟩
  case tcpAccept listener out _ =>
    cases out with
    | Ok => exact refused.elim
    | Err why =>
      obtain ⟨passed, rest, first, last, _, _, sockets, rfl, passes, ends⟩ := tells
      have few : passed.length + rest.length ≤ 1 := by
        rw [← List.length_append, ← sockets]; exact (socketsFrom_length_le ..).trans refused
      cases why with
      | InvalidHandle =>
        obtain ⟨⟨_, head, -⟩, rfl, -⟩ := ends
        have : rest ≠ [] := by rintro rfl; cases head
        have := List.length_pos_iff.mpr this
        simpa using passes.one_refused (by omega) (.inl (List.length_eq_zero_iff.mp (by omega)))
      | InvalidState =>
        obtain ⟨rfl, ready, rfl, -⟩ := ends
        simpa using passes.one_refused (by simpa using few) (.inr ready)
  case listenerOpen backlog _ _ out =>
    cases out with
    | Ok => exact refused.elim
    | Err why =>
      cases why with
      | Full =>
        obtain ⟨-, -, _, _, _, _, rfl, fills, short, -, gives⟩ := tells
        have few := refused rfl
        cases fills with
        | socket _ one _ _ _ more => have := more.held_more; simp only [joinedBy] at this; scalar_tac
        | _ => cases gives; simp
      | _ => simp [tells.2.1]

/-- **With the field, a refused `connect` leaves no OPEN on TCP's log**, whatever the records are, and neither does a refused
`listen` or `accept` of a listener for one client at a time (`RefusedOne`). -/
theorem refused_opens_nothing {o : Offsets} {s : Settings} {steps : List Step} {r more : Records} {g told : Program} {step : Step}
    {now : Nat}
    (before : Replay o s steps g r) (after : RecordsHold o s (r.and more)) (shown : CallShows o s g told r more step now)
    (tells : Tells o s r more g told step) (refused : RefusedOne step.call)
    {id t : Nat} {pair opens} {user : TcpProtoSpec.UserCall}
    (inside : ⟨pair, opens, .entry (.user t user)⟩ ∈ subLog id (toHostLog (project more.tcpLog))) :
    (Ev.entry (.user t user) : Ev fictionet_interface_datagrams.IcmpMessage).isOpen = false := by
  by_contra isOpen
  obtain ⟨_, _, _, opened, -⟩ := before.open_told after shown.calls tells inside (Bool.eq_true_of_not_eq_false isOpen)
  exact (tells.1.1.refused refused _ opened).choose_spec

end StackAccept
