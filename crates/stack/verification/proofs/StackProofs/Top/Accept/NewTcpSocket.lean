import StackProofs.Top.Accept.TellsOne
import StackProofs.Top.Glue.PollTcpMemoryCame

/-! # The TCP socket that a call makes or gives up, in the ledger

A call makes one TCP socket at most (`ProgramCall.newTcp`), and gives one up at most (`ProgramCall.goneTcp`).

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
set_option autoImplicit false

namespace StackAccept

variable {o : Offsets} {s : Settings}
  {g told : Program} {r more : Records} {step : Step} {h : sockets.TcpHandle}

theorem TellsOne.new_tcp (tells : TellsOne o s r more g told step) :
    step.call.newTcp = some h ↔ h ∈ told.tcps ∧ h ∉ g.tcps := by
  obtain ⟨tcp, udp, interface⟩ := tells
  generalize step.call = call at tcp udp interface
  cases call <;> try (obtain rfl := interface rfl; simp [ProgramCall.newTcp])
  case tcpAdd _ answer => cases answer with
    | Err _ => simp [ProgramCall.newTcp, tcp.2.1]
    | Ok new =>
      obtain ⟨-, fresh, -, -, _, -, rfl⟩ := tcp
      simp only [ProgramCall.newTcp, Option.some.injEq, List.mem_cons]
      grind
  all_goals
    simp only [ProgramCall.newTcp, reduceCtorEq, false_iff, not_and, not_not]
    suffices told.tcps ⊆ g.tcps from fun has => this has
  case tcpClose h answer => cases answer <;> grind [TellsTcp, Program.ending]
  all_goals
    rename_i answer
    rcases answer with answer | answer
    all_goals
      simp only [TellsTcp, TellsUdp] at tcp udp
      grind [Program.opened, Program.ending, Program.withoutTcp, Program.withoutUdp]

/-- The place of the new socket is given out in the call. -/
theorem TellsTcp.new_row {calls : List UserCall} {call : ProgramCall} (tells : TellsTcp o s r step calls g told call)
    (made : call.newTcp = some h) : told.tcpRows = [h.row] ++ g.tcpRows := by
  unfold ProgramCall.newTcp at made
  split at made <;> cases made
  obtain ⟨-, -, -, -, _, -, rfl⟩ := tells
  rfl

theorem TellsOne.gone_tcp (tells : TellsOne o s r more g told step) (gone : step.call.goneTcp = some h) :
    h ∈ g.tcps ∧ ∀ k ∈ told.tcps, k ∈ g.tcps ∧ k ≠ h := by
  obtain ⟨tcp, -⟩ := tells
  generalize step.call = call at tcp gone
  unfold ProgramCall.goneTcp at gone
  split at gone <;> cases gone
  · exact ⟨tcp.1, by rw [tcp.2.2]; simp [Program.withoutTcp]⟩
  · exact ⟨tcp.1, by rw [tcp.2.1]; simp [Program.withoutTcp]⟩

end StackAccept
