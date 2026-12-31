import StackProofs.Acceptance.WholeStack
import StackProofs.Top.Accept.TcpPlacesNow
import StackProofs.Top.Accept.TellsTcpRows

/-! # The places that a call on a listener makes

A call on a listener is made of calls on its sockets, and may open several. `ListenerPlaces` is what holds after each of
them: a place is made only when all others are taken, by a socket from before the whole call or by one it opened. A listener
that is turned down gives its sockets up again, so their places are read from the rows given, not from those still taken. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

variable {s : Settings} {r more later : Records} {g now told : Program} {call : ProgramCall}

/-- In a call on a listener so far, `more` came, and the program `g` became `now`. -/
def ListenerPlaces (s : Settings) (r : Records) (g : Program) (more : Records) (now : Program) : Prop :=
  ∃ new, TcpRowsGiven g now new ∧ (tcpPlacesNow s (r.and more) = tcpPlacesNow s r ∨
    ∀ row : U32, row.val < tcpPlacesNow s (r.and more) → TcpPlaceTaken g row ∨ row ∈ new)

theorem ListenerPlaces.start : ListenerPlaces s r g {} g :=
  ⟨[], ⟨rfl, fun _ => .inl⟩, .inl (by simp [Records.and])⟩

/-- One call on a socket more. -/
theorem ListenerPlaces.step (places : ListenerPlaces s r g more now) (gives : ∃ new, TcpRowsGiven now told new)
    (made : MakesTcpPlace s (r.and more) later now told call) : ListenerPlaces s r g (more.and later) told := by
  obtain ⟨old, before, all⟩ := places
  obtain ⟨new, one⟩ := gives
  have from_ {row : U32} (has : TcpPlaceTaken now row ∨ row ∈ new) : TcpPlaceTaken g row ∨ row ∈ new ++ old := by
    grind [before.taken row]
  refine ⟨new ++ old, ⟨by rw [one.rows, before.rows, List.append_assoc], fun row has => from_ (one.taken row has)⟩, ?_⟩
  rw [show r.and (more.and later) = (r.and more).and later by simp [Records.and, List.append_assoc]]
  rcases made with same | ⟨-, ⟨_, rows, taken⟩, -⟩
  · rw [same]
    exact all.imp_right fun all row inside => (all row inside).imp_right (List.mem_append_right _)
  · obtain rfl := List.append_cancel_right (rows.symm.trans one.rows)
    exact .inr fun row inside => from_ (taken row inside)

/-- **`CallShows.tcpPlaces` for a call on a listener that may open sockets.** -/
theorem ListenerPlaces.makes (places : ListenerPlaces s r g more told)
    (opens : (∃ listener answer kept, call = .tcpAccept listener answer kept) ∨
      ∃ at_ backlog buffers options answer, call = .listenerOpen at_ backlog buffers options answer) :
    MakesTcpPlace s r more g told call := by
  obtain ⟨new, gives, same | all⟩ := places
  · exact .inl same
  · refine tcpPlacesNow_mono.eq_or_lt.imp Eq.symm fun more => ⟨more, ⟨new, gives.rows, all⟩, ?_⟩
    obtain ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ := opens <;> trivial

end StackAccept
