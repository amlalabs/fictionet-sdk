import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryFrame
import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingApplicationNative
import StackProofs.Top.Glue.PollPublicRoutedUdpFacade

/-! # Public UDP calls that leave every row as it was

The same history describes the returned sockets: the same run, log, entries,
lookups and owed report. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

/-- A row with neither of its own checks made, as `close` leaves it. A bind ends in a
source check (`socketCheckSource_checks`). -/
theorem udpRowChecksTrue_unchecked {U P : Type} {c : Cfg} {sock : Socket U P}
    (four : sock.checked4 = .Unchecked) (six : sock.checked6 = .Unchecked)
    (allowed : sock.bootstrap = .Acquiring → c.boot = .Acquiring) : UdpRowChecksTrue c sock := by
  refine ⟨allowed, ?_⟩
  split
  · exact ⟨.inl four, .inl six⟩
  · exact ⟨.inl four, six⟩
  · exact ⟨four, .inl six⟩

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

theorem PublicSourceHistory.OnRows.same_rows {udp : sockets.UdpMemory UM UE U P Rows Addr} {c₀ : Cfg}
    {facts₀ : Udp.Host.Facts} {n : Usize} {history : PublicSourceHistory} {set : Sockets} {us' : UdpSocks}
    (initial : history.OnRows udp c₀ facts₀ n set) (same_ : UdpRowsExtEq (udpMemOf udp) set.udp.udp us'.udp) :
    history.OnRows udp c₀ facts₀ n { set with udp := us' } := by
  obtain ⟨logged, q, tagged, st⟩ := initial
  have error : us'.udp.send_error = set.udp.udp.send_error ∧ us'.udp.send_error_at = set.udp.udp.send_error_at := by
    rw [same_.sameFields]; exact ⟨rfl, rfl⟩
  exact ⟨logged, q, tagged, st.run, st.kept, by rw [error.1, error.2]; exact st.notUnfit, st.body.same_rows same_,
    fun free => st.slotSound (error.1.symm.trans free), fun free => st.lookupSound (error.1.symm.trans free),
    fun i sock read => st.checks i sock ((same_.rowEq i).symm.trans read)⟩

/-- A refused `send_slice`, whatever the reason. Nothing is logged. -/
theorem publicSource_send_refused_of_run {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (udpMemOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {history : PublicSourceHistory} {set : Sockets}
    {us' : UdpSocks} {handle : sockets.UdpHandle} {data : Slice U8} {to_ : sockets.udp.UdpTo}
    {why : sockets.udp.UdpSendError} (initial : history.OnRows udp c₀ facts₀ n set)
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (ran : sockets.udp_calls.UdpSockets.send_slice udp set.udp st handle data to_ = ok (.Err why, us')) :
    UdpSendSliceCall udp set.udp st handle data to_ (.Err why) us' ∧ us'.count = set.udp.count ∧
      history.OnRows udp c₀ facts₀ n { set with udp := us' } := by
  obtain ⟨refused, same_, fields⟩ := udp_send_slice_refused_of_run storage entriesLaw ran
  exact ⟨refused, by rw [fields], initial.same_rows same_⟩

/-- `set_options`, `take_error`, and a refused `bind`, `send_slice` or
`send_written`. -/
theorem NativeUdpFacadeCall.preserves_public {udp : sockets.UdpMemory UM UE U P Rows Addr} {c₀ : Cfg}
    {facts₀ : Udp.Host.Facts} {n : Usize} {history : PublicSourceHistory} {set : Sockets} {us' : UdpSocks}
    (storage : UdpStorageLaws (udpMemOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (call : NativeUdpFacadeCall udp set.udp us') (table : UdpSocketTableInv udp set.udp)
    (tag : call.handle.tag ≠ 0#u64) (initial : history.OnRows udp c₀ facts₀ n set) :
    UdpSocketTableInv udp us' ∧ history.OnRows udp c₀ facts₀ n { set with udp := us' } := by
  obtain ⟨table', same_⟩ := call.rows_of_run storage entriesLaw table tag
  exact ⟨table', initial.same_rows same_⟩

#print axioms PublicSourceHistory.OnRows.same_rows
#print axioms publicSource_send_refused_of_run
#print axioms NativeUdpFacadeCall.preserves_public

end StackGlue.Poll
