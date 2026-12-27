import StackProofs.Top.Glue.PollPublicSocketObservationsTcpLiveLookup
import StackProofs.Top.Glue.PollCopyRuns
import FictionetStack.Groups.sockets_tcp_RecvError
import StackProofs.Effect.Sockets.TcpPeekSlice
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_readable
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_peek
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_recv_empty
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_recv_name

/-! # The native results of `readable`, `peek` and `peek_slice` on a connection, CLOSED or not -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopDataRing Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

private theorem runs_empty {refB : core.convert.AsRef B (Slice U8)} {mutB : core.convert.AsMut B (Slice U8)}
    {law : PoolProofs.Lawful refB mutB} {buffer : ring.Ring B} {first second : Slice U8} (wf : RingWf law buffer)
    (runs : TcpUnreadRuns law buffer first second) :
    core.slice.Slice.is_empty first = ok (decide (buffer.len = 0#usize)) ∧ (buffer.len = 0#usize ↔ first.length = 0) := by
  obtain ⟨_, held, start, zero⟩ := wf
  have firstRun := runs.firstRun
  have none_ : buffer.len = 0#usize ↔ first.length = 0 := by
    constructor
    · intro h
      have : buffer.len.val = 0 := by rw [h]; rfl
      omega
    · intro h
      apply UScalar.eq_of_val_eq
      change buffer.len.val = 0
      by_cases cap : (law.view buffer.storage).length = 0
      · exact (zero cap).2
      · have := start (Nat.pos_of_ne_zero cap)
        omega
  refine ⟨?_, none_⟩
  unfold core.slice.Slice.is_empty
  simp [none_]

theorem tcpSockets_readable_live (laws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    {table : TcpSocks} {handle : sockets.TcpHandle} {slot : Usize} {entry : sockets.TcpEntry} {row : conn.Conn B G}
    (at_ : TcpLiveAt tcp table handle slot entry row) (received : RingWf (bufLaw laws) row.recv_buffer) :
    ∃ answer, sockets.tcp_data.TcpSockets.readable tcp table handle = ok answer ∧
      TcpLiveReadable (bufLaw laws) row answer := by
  obtain ⟨first, second, run, runs⟩ := at_.readable laws received
  obtain ⟨isEmpty, _⟩ := runs_empty received runs
  unfold sockets.tcp_data.TcpSockets.readable
  simp only [at_.selected, at_.recv_name, core.result.Result.Insts.CoreOpsTry.branch, run, isEmpty, Std.bind_ok,
    uncurry_apply_pair, decide_eq_true_eq]
  by_cases none_ : row.recv_buffer.len = 0#usize
  · obtain ⟨answer, emptyRun, why⟩ := at_.recv_empty none_
    rw [ite_eq_left none_, emptyRun, Std.bind_ok]
    cases answer with
    | Ok _ => exact ⟨.Err .WouldBlock, by simp, .wouldBlock none_ why⟩
    | Err error =>
      exact ⟨.Err error, by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from],
        .refused error none_ why⟩
  · exact ⟨_, ite_eq_right none_, .octets first second none_ runs⟩

theorem tcpSockets_peek_live (laws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    {table : TcpSocks} {handle : sockets.TcpHandle} {slot : Usize} {entry : sockets.TcpEntry} {row : conn.Conn B G}
    (at_ : TcpLiveAt tcp table handle slot entry row) (received : RingWf (bufLaw laws) row.recv_buffer) (max : Usize) :
    ∃ answer, sockets.tcp_data.TcpSockets.peek tcp table handle max = ok answer ∧
      TcpLivePeek (bufLaw laws) row max answer := by
  obtain ⟨first, second, run, runs⟩ := at_.readable laws received
  obtain ⟨isEmpty, empty_iff⟩ := runs_empty received runs
  unfold sockets.tcp_data.TcpSockets.peek
  simp only [at_.selected, at_.recv_name, core.result.Result.Insts.CoreOpsTry.branch, run, isEmpty, Std.bind_ok,
    uncurry_apply_pair, decide_eq_true_eq]
  by_cases none_ : row.recv_buffer.len = 0#usize
  · obtain ⟨answer, emptyRun, why⟩ := at_.recv_empty none_
    rw [ite_eq_left none_, emptyRun, Std.bind_ok]
    cases answer with
    | Ok _ => exact ⟨.Ok first, by simp, .nothing first none_ why (List.eq_nil_of_length_eq_zero (empty_iff.mp none_))⟩
    | Err error =>
      exact ⟨.Err error, by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from],
        .refused error none_ why⟩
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
  obtain ⟨_, empty_iff⟩ := runs_empty received runs
  by_cases none_ : row.recv_buffer.len = 0#usize
  · obtain ⟨answer, ended, why⟩ := at_.recv_empty none_
    refine ⟨_, table, out, StackEffect.tcpSockets_peek_slice_effect.mpr
      (.noneReady at_.selected at_.recv_name run (empty_iff.mp none_) ended), .inl rfl, ?_⟩
    cases answer with
    | Ok _ => exact .nothing none_ why
    | Err error => exact .refused error none_ why
  · obtain ⟨count, written, copy, counted, bytes⟩ := observed_copy_runs first second out
    obtain ⟨after, run'⟩ := StackEffect.TcpPeekSliceRun.copied_returns entries at_.selected at_.recv_name run
      (fun zero => none_ (empty_iff.mpr zero)) copy
    refine ⟨_, after, written, StackEffect.tcpSockets_peek_slice_effect.mpr run', ?_,
      .copied count written none_ (by rw [counted, runs.total]) (by rw [bytes, runs.octets])⟩
    obtain rfl | ⟨_, at', less⟩ := run'.moved
    · exact .inl rfl
    · cases Library.ok_inj (at_.selected.symm.trans at'); exact less.moved

/-- The buffer keeps its length, whatever the answer. -/
theorem TcpLivePeekSlice.length {refB : core.convert.AsRef B (Slice U8)} {mutB : core.convert.AsMut B (Slice U8)}
    {law : PoolProofs.Lawful refB mutB} {row : conn.Conn B G} (wf : RingWf law row.recv_buffer)
    {out written : Slice U8} {answer} (read : TcpLivePeekSlice law row out answer written) :
    written.length = out.length := by
  cases read with
  | nothing => rfl
  | refused => rfl
  | copied count written unread counted bytes =>
    have positive : 0 < (law.view row.recv_buffer.storage).val.length := by
      by_contra none_
      exact unread (UScalar.eq_of_val_eq (wf.2.2.2 (Nat.eq_zero_of_not_pos none_)).2)
    have size : (ringBytes law row.recv_buffer).length = row.recv_buffer.len.val := ringSlice_length _ _ _ positive
    change written.val.length = out.val.length
    have : out.val.length = out.length := rfl
    rw [bytes, List.length_append, List.length_take, List.length_drop, size]
    omega

end StackGlue.Poll
