import StackProofs.Effect.Sockets.TcpConsume
import StackProofs.Effect.Sockets.TcpPeekSlice
import StackProofs.Top.Glue.PollCopyRuns
import StackProofs.Top.Glue.PollPublicTcpReportReadsAgain
import StackProofs.Top.Glue.PollPublicTcpSplitSendRoom
import TcpLayer.Lemmas.Data.User.TcpHostReceiveSpec
import TcpLayer.Top.Calls.Readable

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open fictionet_interface_streams.tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O}

local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst

private theorem tcp_copy_prefix_fitting {src dst : Slice U8}
    (positive : 0 < src.length) (fits : src.length ≤ dst.length) :
    ∃ out,
      sockets.tcp_calls.copy_prefix dst src = ok (src.len, out) ∧
      out.val = src.val ++ dst.val.drop src.length ∧ out.length = dst.length := by
  have hChoose : (if src.len < dst.len then ok src.len else ok dst.len) = ok src.len := by
    split
    · rfl
    · rename_i h
      congr 1
      apply UScalar.eq_of_val_eq
      change ¬ src.length < dst.length at h
      change dst.length = src.length
      omega
  have hPos : src.len > 0#usize := by
    change 0 < src.length
    exact positive
  obtain ⟨⟨dstPrefix, back⟩, hDst, _, dstLen, hBack⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
      ({ «end» := src.len } : core.ops.range.RangeTo Usize) dst fits)
  obtain ⟨srcPrefix, hSrc, hSrcVal⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
      ({ «end» := src.len } : core.ops.range.RangeTo Usize) src (by simp))
  have eqSrc : srcPrefix = src := by
    apply Slice.ext
    rw [hSrcVal.1]
    simp [List.slice]
  subst srcPrefix
  obtain ⟨copied, hCopy, copyEq⟩ := Library.ok_of_spec
    (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 dstPrefix src dstLen)
  rw [copyEq] at hCopy
  refine ⟨back src, ?_, ?_, ?_⟩
  · unfold sockets.tcp_calls.copy_prefix
    dsimp only
    rw [hChoose, Std.bind_ok, ite_eq_left hPos, Slice.index_mut_SliceIndexRangeToUsizeSliceInst,
      hDst, Std.bind_ok, Std.uncurry_apply_pair, Slice.index_SliceIndexRangeToUsizeSliceInst,
      hSrc, Std.bind_ok, hCopy, Std.bind_ok]
  · rw [hBack]
    simp [List.setSlice!, Slice.length, min_eq_left (show src.val.length ≤ dst.val.length from fits)]
  · change (back src).val.length = dst.val.length
    rw [hBack]
    simp [List.setSlice!, List.length_drop]

/-- Peek the contiguous ready payload of the selected socket. The native
read leaves the receive ring alone, overwrites exactly the prefix of
the caller's scratch slice, and counts the octets as shown. -/
theorem tcpSockets_peek_slice_single_run
    {ts after : TcpSocks} {handle : sockets.TcpHandle} {row shown : Usize} {nm : TcpName}
    {first second scratch : Slice U8}
    (lookup : sockets.tcp.TcpSockets.row_of tcp ts handle = ok (.Ok row))
    (named : sockets.tcp_data.TcpSockets.recv_name tcp ts row = ok (.Ok nm))
    (readable : stream.Tcp.readable TcpMem ts.host nm = ok (first, second))
    (positive : 0 < first.length) (oneRun : second.length = 0)
    (fits : first.length ≤ scratch.length)
    (showed : sockets.tcp_data.TcpSockets.shown_at tcp ts row = ok shown) (more : shown.val < first.len.val)
    (written : StackEffect.TcpShownWritten tcp row first.len ts after) :
    ∃ out,
      sockets.tcp_data.TcpSockets.peek_slice tcp ts handle scratch = ok (.Ok first.len, after, out) ∧
      out.val = first.val ++ scratch.val.drop first.length ∧ out.length = scratch.length := by
  obtain ⟨out, copy, bytes, len⟩ := tcp_copy_prefix_fitting positive fits
  have hSecond : core.slice.Slice.is_empty second = ok true := by
    unfold core.slice.Slice.is_empty
    simp [oneRun]
  refine ⟨out, ?_, bytes, len⟩
  refine StackEffect.tcpSockets_peek_slice_effect.mpr
    (.copied lookup named readable (by omega) ?_ showed (by rw [ite_eq_left more]; exact written))
  unfold sockets.tcp_calls.copy_runs
  rw [copy, Std.bind_ok, Std.uncurry_apply_pair, hSecond, Std.bind_ok]
  simp

#print axioms tcpSockets_peek_slice_single_run
end StackGlue.Poll
