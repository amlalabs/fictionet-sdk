import StackProofs.OnePair.CallOctets
import StackProofs.Top.Accept.DialsLeft
import StackProofs.Top.Accept.UserCalls
import TcpLayer.Top.Calls.OpenedNames

/-! # A stack that says an OPEN was refused and keeps it on TCP's log

Where only calls and answers pass between the program and TCP (`CallShows.calls`), and no call stands without its answer behind it
(`AroundOpen`), an OPEN on TCP's log is a call that was answered with its name. A refused `listen`, `connect` or `accept` has no
such call. So a stack that opens, says that it was refused and takes the connection back with an ABORT is refused, whether the ABORT
is a call or a notice. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopJoin (project LayerEvSettle)

set_option autoImplicit false

namespace StackAccept

/-- Calls that each have an answer in `userCalls` have it right behind them. -/
theorem answered_of_calls {xs : List LayerEvSettle}
    (bare : ∀ x ∈ xs, (∃ call, x = .above (.call call)) ∨ ∃ answer, x = .up (.answer answer))
    (answered : ∀ q, .unanswered q ∉ userCalls xs) : TcpTop.CallsAnswered xs := by
  fun_induction userCalls xs with
  | case1 call data answer out rest ih =>
    exact .call (ih (fun x here => bare x (by simp [here])) fun q here => answered q (by simp [here]))
  | case2 call data rest _ ih => exact (answered call List.mem_cons_self).elim
  | case3 e rest _ noCall ih =>
    refine .other (fun q is => noCall q.1 q.2 is) (fun why is => ?_) (ih (fun x here => bare x (by simp [here])) answered)
    rcases bare e List.mem_cons_self with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases is
  | case4 => exact .nil

/-- An OPEN with its name behind it is one of the user's calls. -/
theorem opened_mem {before rest : List LayerEvSettle} {c out nm} {data : Slice U8} :
    .opened c nm ∈ userCalls (before ++ .above (.call (.inl (c, data))) :: .up (.answer (.inl (.Named nm, out))) :: rest) ∨
      ¬ ((∃ row la lp ra rp, c = .OpenActive row la lp ra rp) ∨ ∃ row port bound, c = .OpenPassive row port bound) := by
  by_cases is : (∃ row la lp ra rp, c = .OpenActive row la lp ra rp) ∨ ∃ row port bound, c = .OpenPassive row port bound
  · refine .inl ?_
    rw [userCalls_append_of_start (by rintro _ ⟨⟩)]
    obtain ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ := is <;> exact List.mem_append_right _ (List.mem_cons_self ..)
  · exact .inr is

/-- **With the field, a refused `listen`, `connect` or `accept` leaves no OPEN on TCP's log**, whatever the records are. -/
theorem refused_opens_nothing {o : Offsets} {s : Settings} {steps : List Step} {r more : Records} {g told : Program} {step : Step}
    {now : Nat}
    (before : Replay o s steps g r) (after : RecordsHold o s (r.and more)) (shown : CallShows o s g r more step now)
    (tells : Tells o s (r.and more) more g told step) (refused : OpenRefused step.call)
    {id t : Nat} {pair opens} {user : TcpProtoSpec.UserCall}
    (inside : ⟨pair, opens, .entry (.user t user)⟩ ∈ subLog id (toHostLog (project more.tcpLog))) :
    (Ev.entry (.user t user) : Ev fictionet_interface_datagrams.IcmpMessage).isOpen = false := by
  by_contra isOpen
  obtain ⟨-, above, up, -⟩ := (OnePair.kept_of_replay before).step after.crossed.tcp
  obtain ⟨quiet, old, around⟩ : setsTcpClock step.call = false ∧ ∃ old, ∀ c ∈ userCalls more.tcpEvents, AroundOpen old none c := by
    have around := tells.1
    revert refused around
    cases step.call <;> try exact False.elim
    case tcpListen _ _ out | tcpConnect _ _ _ out | tcpAccept _ out _ =>
      cases out with
      | Ok _ => exact False.elim
      | Err _ => exact fun _ around => ⟨rfl, _, around.1⟩
  obtain ⟨_, _, c, _, nm, _, crossed, _, open_, _⟩ := TcpTop.open_crossed
    (answered_of_calls (shown.calls quiet) fun q here => around _ here) above up inside (Bool.eq_true_of_not_eq_false isOpen)
  exact around _ (crossed ▸ opened_mem.resolve_right (not_not_intro open_))

end StackAccept
