import StackProofs.Top.Glue.PollEgressState
import StackProofs.Top.Glue.PollPublicSocketObservationsUdpPeek
import StackProofs.Top.Glue.PollPublicSocketObservationsUdpStatus

/-! # The public reads of a UDP socket at a public state, in both storage forms -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpQueue Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section
variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr

/-- One public read of a UDP socket, with its arguments, its answer and the native
call that gave it. It has one state: the native calls return no other. -/
inductive NativeUdpObservation (udp : sockets.UdpMemory UM UE U P Rows Addr) (state : State) : Type where
  | options (handle : sockets.UdpHandle) (answer : core.result.Result sockets.udp.UdpOptions sockets.InvalidHandle)
      (ran : sockets.udp_calls.UdpSockets.options udp state.sockets.udp handle = ok answer) :
      NativeUdpObservation udp state
  | status (handle : sockets.UdpHandle) (answer : core.result.Result sockets.udp.UdpStatus sockets.InvalidHandle)
      (ran : sockets.udp_calls.UdpSockets.status udp state.sockets.udp handle = ok answer) :
      NativeUdpObservation udp state
  | peek (handle : sockets.UdpHandle)
      (answer : core.result.Result (Slice U8 × sockets.udp.UdpTo) sockets.udp.UdpRecvError)
      (ran : sockets.udp_calls.UdpSockets.peek udp state.sockets.udp handle = ok answer) :
      NativeUdpObservation udp state
  | peekSlice (handle : sockets.UdpHandle) (out : Slice U8)
      (answer : core.result.Result (Usize × sockets.udp.UdpTo) sockets.udp.UdpRecvError) (written : Slice U8)
      (ran : sockets.udp_calls.UdpSockets.peek_slice udp state.sockets.udp handle out = ok (answer, written)) :
      NativeUdpObservation udp state

/-- What the read answered, and the caller's buffer. -/
def NativeUdpObservation.Observation {udp : sockets.UdpMemory UM UE U P Rows Addr} {state : State}
    (call : NativeUdpObservation udp state) : Prop :=
  match call with
  | .options handle answer _ => UdpOptionsObserved udp state.sockets.udp handle answer
  | .status handle answer _ => UdpStatusObserved udp state.sockets.udp handle answer
  | .peek handle answer _ => UdpPeekRead udp state.sockets.udp handle answer
  | .peekSlice handle out answer written _ => UdpPeekSliceRead udp state.sockets.udp handle out answer written

theorem NativeUdpObservation.observe {udp : sockets.UdpMemory UM UE U P Rows Addr} {state : State}
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (queues : UdpQueuesRead udp state.sockets.udp) (call : NativeUdpObservation udp state) :
    call.Observation := by
  cases call with
  | options handle answer ran => exact .of_run entriesLaw ran
  | status handle answer ran => exact .of_run entriesLaw storage queues ran
  | peek handle answer ran => exact .of_run entriesLaw storage queues ran
  | peekSlice handle out answer written ran => exact .of_run entriesLaw storage queues ran

end

section
variable {UM UE U P Rows Addr : Type}

/-- All four reads return on every table whose queues read back, for every handle
and buffer. -/
def UdpObservationsReturn (udp : sockets.UdpMemory UM UE U P Rows Addr) : Prop :=
  ∀ (table : sockets.udp.UdpSockets UM UE U P Rows Addr) (handle : sockets.UdpHandle) (out : Slice U8),
    UdpQueuesRead udp table →
    (∃ answer, sockets.udp_calls.UdpSockets.options udp table handle = ok answer ∧
      UdpOptionsObserved udp table handle answer) ∧
    (∃ answer, sockets.udp_calls.UdpSockets.status udp table handle = ok answer ∧
      UdpStatusObserved udp table handle answer) ∧
    (∃ answer, sockets.udp_calls.UdpSockets.peek udp table handle = ok answer ∧
      UdpPeekRead udp table handle answer) ∧
    ∃ answer written, sockets.udp_calls.UdpSockets.peek_slice udp table handle out = ok (answer, written) ∧
      UdpPeekSliceRead udp table handle out answer written

theorem udpSockets_observations_return {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst) : UdpObservationsReturn udp :=
  fun table handle out queues => ⟨udpSockets_options_returns entriesLaw table handle,
    udpSockets_status_returns entriesLaw storage queues handle,
    udpSockets_peek_returns entriesLaw storage queues handle,
    udpSockets_peek_slice_returns entriesLaw storage queues handle out⟩

theorem vecUdpSockets_observations_return (boot : Bootstrap) :
    UdpObservationsReturn (vecUdpSocketsMemory boot) :=
  udpSockets_observations_return (vecUdpEntriesLawful boot) (vecUdpStorageLaws boot)

theorem borrowUdpSockets_observations_return (boot : Bootstrap) :
    UdpObservationsReturn (borrowUdpSocketsMemory boot) :=
  udpSockets_observations_return (borrowUdpEntriesLawful boot) (borrowUdpStorageLaws boot)

/-- A handle the table does not know, such as a removed socket's, is refused by all
four, and the buffer is as it was. Nothing is asked of the rows. -/
theorem udpSockets_observations_refused {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {table : sockets.udp.UdpSockets UM UE U P Rows Addr} {handle : sockets.UdpHandle} (out : Slice U8)
    (refused : sockets.udp.UdpSockets.row_of udp table handle = ok (.Err ())) :
    sockets.udp_calls.UdpSockets.options udp table handle = ok (.Err ()) ∧
    sockets.udp_calls.UdpSockets.status udp table handle = ok (.Err ()) ∧
    sockets.udp_calls.UdpSockets.peek udp table handle = ok (.Err .InvalidHandle) ∧
    sockets.udp_calls.UdpSockets.peek_slice udp table handle out = ok (.Err .InvalidHandle, out) := by
  have peek : sockets.udp_calls.UdpSockets.peek udp table handle = ok (.Err .InvalidHandle) := by
    unfold sockets.udp_calls.UdpSockets.peek
    simp only [refused, Std.bind_ok]
  refine ⟨?_, ?_, peek, ?_⟩
  · unfold sockets.udp_calls.UdpSockets.options
    simp [refused, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  · unfold sockets.udp_calls.UdpSockets.status
    simp [refused, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  · unfold sockets.udp_calls.UdpSockets.peek_slice
    simp [peek, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]

end

end StackGlue.Poll
