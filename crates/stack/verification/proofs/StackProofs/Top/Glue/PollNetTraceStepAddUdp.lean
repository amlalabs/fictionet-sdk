import StackProofs.Top.Glue.PollNetTraceSaw
import StackProofs.Top.Glue.PollNetTraceUdpSendRoomsKept
import StackProofs.Top.Glue.PollNetTraceUdpRan
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceFacade

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `addUdp` moves a reached state to a reached state. -/
theorem PublicCall.addUdp_stepsSaw {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {answer : core.result.Result sockets.UdpHandle sockets.Full} {next : p.Sockets}
      (ran : sockets.SocketSet.add_udp p.tcp p.udp before.sockets = ok (answer, next)) :
    (PublicCall.addUdp (p := p) (before := before) answer next ran : PublicCall p before
    (before.withSockets next)).StepsSaw model := by
  have rows := p.storage.udpLayer.rows
  have entries := p.storage.udpEntries
  obtain ⟨more, add, table, frame⟩ :=
    socketSet_add_udp_native_exact rows entries p.storage.udpGrow reached.udp.carrier.table ran
  obtain ⟨_, added⟩ := add.added rows entries
  have made : UdpRowsMade model.udpRows (UdpLayerTop.rowsMade (udpGrowRun (more ≠ model.udpRows))) more := by
    cases add with
    | free | full => exact .same
    | made _ _ _ one _ _ named =>
      obtain ⟨row, named⟩ := named
      have grew : more ≠ model.udpRows := fun same => by simp [same] at one
      have number := congrArg UScalar.val (row_u32_cast_back named)
      rw [U32.cast_Usize_val_eq] at number
      have few : row.val < 2 ^ 32 := row.hBounds
      exact ⟨by simp [udpGrowRun, grew, UdpLayerTop.rowsMade, one], by omega⟩
  obtain ⟨us, rfl⟩ : ∃ us, next = { before.sockets with udp := us } := ⟨_, frame⟩
  obtain ⟨valid, there⟩ := reached.udpRanExact (run := udpGrowRun (more ≠ model.udpRows)) (items := [])
    (fun _ here => nomatch here) table made (reached.udp.rooms.added entries added)
    ⟨by rw [added.layer], by rw [added.layer], by rw [added.layer], added.sizes⟩
    fun _ _ st => by simpa using add.source_state rows entries table reached.udp.queues st
  refine ⟨_, _, .udp _ model _ ⟨more, table.rowCount, rfl⟩, ?_⟩
  by_cases same : more = model.udpRows
  · subst same
    rw [show udpGrowRun (model.udpRows ≠ model.udpRows) = [] by simp [udpGrowRun]] at valid there
    rw [ite_eq_left rfl]
    exact ⟨valid (.addUdp _ _ ran) rfl rfl, there⟩
  · rw [show udpGrowRun (more ≠ model.udpRows) = [.configured .grow] by simp [udpGrowRun, same]] at valid there
    rw [ite_eq_right same]
    exact ⟨valid (.addUdp _ _ ran) rfl rfl, there⟩

#print axioms PublicCall.addUdp_stepsSaw
end StackGlue.Poll
