import StackProofs.Top.Glue.PollPublicSocketObservationsTcpLiveLookup
import StackProofs.Top.Glue.PollCopyRuns
import FictionetStack.Groups.sockets_tcp_RecvError
import StackProofs.Effect.Sockets.TcpPeekSlice
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_peek
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_recv_empty

/-! # The native results of `peek` and `peek_slice` on a connection, CLOSED or not -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopDataRing Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

private theorem is_empty_of {first : Slice U8} {len : Usize} (none_ : len = 0#usize ↔ first.length = 0) :
    core.slice.Slice.is_empty first = ok (decide (len = 0#usize)) := by
  unfold core.slice.Slice.is_empty
  simp [none_]

theorem tcpSockets_peek_live (laws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    {table : TcpSocks} {handle : sockets.TcpHandle} {slot : Usize} {entry : sockets.TcpEntry} {row : conn.Conn B G}
    (at_ : TcpLiveAt tcp table handle slot entry row) (received : RingWf (bufLaw laws) row.recv_buffer) (max : Usize) :
    ∃ answer, sockets.tcp_data.TcpSockets.peek tcp table handle max = ok answer ∧
      TcpLivePeek (bufLaw laws) row max answer := by
  obtain ⟨first, second, run, runs⟩ := at_.readable laws received
  have isEmpty := is_empty_of (runs.none_iff received)
  unfold sockets.tcp_data.TcpSockets.peek
  simp only [at_.selected, at_.recv_name, core.result.Result.Insts.CoreOpsTry.branch, run, isEmpty, Std.bind_ok,
    uncurry_apply_pair, decide_eq_true_eq]
  by_cases none_ : row.recv_buffer.len = 0#usize
  · obtain ⟨answer, emptyRun, why⟩ := at_.recv_empty none_
    exact ⟨_, by rw [ite_eq_left none_, emptyRun, Std.bind_ok], .refused answer none_ why⟩
  · rw [ite_eq_right none_]
    have size : (Slice.len first).val = first.length := Slice.len_val first
    by_cases cut : max < Slice.len first
    · have fits : max.val ≤ first.length := by
        have : max.val < (Slice.len first).val := cut
        omega
      obtain ⟨data, take_, value, _⟩ := Library.ok_of_spec
        (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
          ({ «end» := max } : core.ops.range.RangeTo Usize) first fits)
      refine ⟨.Ok data, ?_, .octets first second data none_ runs (by rw [value]; simp [List.slice])⟩
      rw [ite_eq_left cut, Slice.index_SliceIndexRangeToUsizeSliceInst, take_, Std.bind_ok]
    · refine ⟨_, ite_eq_right cut, .octets first second first none_ runs (List.take_of_length_le ?_).symm⟩
      have : ¬ max.val < (Slice.len first).val := cut
      change first.length ≤ max.val
      omega

theorem tcpSockets_peek_slice_live (laws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    (entries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {table : TcpSocks} {handle : sockets.TcpHandle} {slot : Usize} {entry : sockets.TcpEntry} {row : conn.Conn B G}
    (at_ : TcpLiveAt tcp table handle slot entry row) (received : RingWf (bufLaw laws) row.recv_buffer) (out : Slice U8) :
    ∃ answer after written, sockets.tcp_data.TcpSockets.peek_slice tcp table handle out = ok (answer, after, written) ∧
      StackEffect.TcpShownMoved tcp slot table after ∧ TcpLivePeekSlice (bufLaw laws) row out answer written := by
  obtain ⟨first, second, run, runs⟩ := at_.readable laws received
  have empty_iff := runs.none_iff received
  by_cases none_ : row.recv_buffer.len = 0#usize
  · obtain ⟨answer, ended, why⟩ := at_.recv_empty none_
    exact ⟨_, table, out, StackEffect.tcpSockets_peek_slice_effect.mpr
      (.noneReady at_.selected at_.recv_name run (empty_iff.mp none_) ended), .inl rfl, .refused answer none_ why⟩
  · obtain ⟨count, written, copy, counted, bytes⟩ := observed_copy_runs first second out
    obtain ⟨after, run'⟩ := StackEffect.TcpPeekSliceRun.copied_returns entries at_.selected at_.recv_name run
      (fun zero => none_ (empty_iff.mpr zero)) copy
    refine ⟨_, after, written, StackEffect.tcpSockets_peek_slice_effect.mpr run', ?_,
      .copied count written none_ (by rw [counted, runs.total]) (by rw [bytes, runs.octets])⟩
    obtain rfl | ⟨_, at', less⟩ := run'.moved
    · exact .inl rfl
    · cases Library.ok_inj (at_.selected.symm.trans at'); exact less.moved

end StackGlue.Poll
