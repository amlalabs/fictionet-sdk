module
public import StreamsProofs.Top.Over
import all Aeneas.Std.Primitives
import all FictionetCore.Groups.byte_stream_octets_Octets_bytes
import all FictionetCore.Groups.byte_stream_octets_Octets_new
import all FictionetCore.Groups.piece_Piece_Insts_CoreConvertAsRefSliceU8_as_ref
import all FictionetCore.Groups.piece_Piece_new
import all FictionetInterfaceStreams.Groups.over_Over_cut
import all FictionetInterfaceStreams.Groups.over_Over_down_loop
import all FictionetInterfaceStreams.Groups.over_Over_next_command
import all FictionetInterfaceStreams.Groups.over_Over_piece
import all FictionetInterfaceStreams.Groups.over_Over_up
import all FictionetInterfaceStreams.Groups.pipe_Pipe_Insts_Fictionet_interface_streamsCallsEndTupleTupleStatusError_call
import all FictionetInterfaceStreams.Groups.pipe_Pipe_Insts_Fictionet_interface_streamsInPlaceEndStatus_readable
import all FictionetInterfaceStreams.Groups.pipe_Pipe_Insts_Fictionet_interface_streamsInPlaceEndStatus_status
import all FictionetInterfaceStreams.Groups.pipe_Pipe_aborted
import all FictionetInterfaceStreams.Groups.pipe_Pipe_info
import all FictionetInterfaceStreams.Groups.pipe_Pipe_serve
import all FictionetInterfaceStreams.Groups.pipe_Ring_readable
import all FictionetInterfaceStreams.Groups.pipe_Ring_receive
import all FictionetInterfaceStreams.Groups.pipe_incoming
import all FictionetInterfaceStreams.Groups.pipe_outgoing
@[expose] public section

/-! # The hypotheses of `up_run` and `down_run` hold: calls over the in-memory pipe

Over the in-memory pipe (`crates/interfaces/streams/src/pipe.rs`) with the octet
`G` ready at end `B`: `MakeLaw` holds, the pipe's state is reached, an `up`
returns `ok` handing `G` up, and `up_run` then says the provider RECEIVEd
exactly `G`; a `down` with a closure that gives nothing returns `ok`, and
`down_run` applies to it. -/

open Aeneas Aeneas.Std Aeneas.Data.Coinductive Result
open fictionet_interface_streams
open fictionet_interface_byte_stream (Event Command Control ReceiveEnd Failure)
open Machines.Streams

namespace Streams.Over

namespace Example

/-- The user's events. -/
abbrev Ev := fictionet_interface_byte_stream.Event (Slice U8)

/-- The user's buffers are slices, read as they are. -/
def asRefS : core.convert.AsRef (Slice U8) (Slice U8) := { as_ref := fun s => ok s }

/-- A command closure that gives nothing. -/
def cmds : core.ops.function.FnMut Unit Unit (Option (Command (Slice U8))) where
  FnOnceInst := { call_once := fun _ _ => ok none }
  call_mut := fun u _ => ok (none, u)

/-- The world makes a slice of the two parts, when it fits. -/
def world : over.Make Unit (Slice U8) where
  make := fun m a b =>
    if h : a.val.length + b.val.length ≤ Usize.max then
      ok (some (Slice.from (a.val ++ b.val) (by simpa using h)), m)
    else ok (none, m)

/-- The ring toward end `B`, holding the octet `G` (71). -/
def ring₀ : pipe.Ring 1#usize :=
  { octets := Array.make 1#usize [71#u8], start := 0#usize, held := 1#usize, writing := .Open }

/-- The ring toward end `A`, empty. -/
def ring₁ : pipe.Ring 1#usize :=
  { octets := Array.make 1#usize [0#u8], start := 0#usize, held := 0#usize, writing := .Open }

/-- A pipe of one octet with `G` ready at end `B`. -/
def pipe₀ : pipe.Pipe 1#usize := { rings := Array.make 2#usize [ring₀, ring₁], life := .Open }

/-- The adapter on end `B`, pieces of at most four octets. -/
def over₀ : over.Over pipe.End (Slice U8) :=
  { slot := .B, out := none, control := none, done := 0#usize, segment := 4#usize, sending := .Open,
    told := .Nothing, finish := .Untold }

abbrev inPl := pipe.Pipe.Insts.Fictionet_interface_streamsInPlaceEndStatus 1#usize
abbrev cls := pipe.Pipe.Insts.Fictionet_interface_streamsCallsEndTupleTupleStatusError 1#usize
abbrev ending := pipe.Status.Insts.Fictionet_interface_streamsOverEnding

theorem lit_sub_1_0 : (1#usize - 0#usize) = ok 1#usize := usub_eq (by simp)
theorem lit_add_0_1 : (0#usize + 1#usize) = ok 1#usize := uadd_eq (by simp)
theorem lit_add_1_0 : (1#usize + 0#usize) = ok 1#usize := uadd_eq (by simp)

/-- The octet `G`, ready. -/
def sG : Slice U8 := Slice.from [71#u8] (by simp; scalar_tac)
/-- No octet. -/
def sE : Slice U8 := Slice.from [] (by simp)

theorem readable₀ :
    pipe.Pipe.Insts.Fictionet_interface_streamsInPlaceEndStatus.readable pipe₀ .B = ok (sG, sE) := by
  simp [pipe.Pipe.Insts.Fictionet_interface_streamsInPlaceEndStatus.readable,
    pipe.Pipe.aborted, pipe₀, pipe.incoming, Array.index_usize, pipe.Ring.readable, ring₀,
    lit_sub_1_0, lit_add_0_1, core.slice.index.SliceIndexRangeUsizeSlice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice.index, Array.to_slice, sG, sE]

theorem len_sG : sG.len = 1#usize := UScalar.eq_of_val_eq (by simp [sG])

theorem len_sE : sE.len = 0#usize := UScalar.eq_of_val_eq (by simp [sE])

theorem idx_sG : core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := 1#usize } sG = ok sG := by
  simp [core.slice.index.SliceIndexRangeToUsizeSlice.index, sG]

theorem idx_sE : core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := 0#usize } sE = ok sE := by
  simp [core.slice.index.SliceIndexRangeToUsizeSlice.index, sE]

theorem make_sG : world.make () sG sE = ok (some sG, ()) := by
  have fits : sG.val.length + sE.val.length ≤ Usize.max := by simp [sG, sE]; scalar_tac
  simp only [world, fits, _root_.dite_true]
  simp [sG, sE]

theorem cut₀ : over.Over.cut asRefS (BuiltinClone _) inPl world over₀ pipe₀ () =
    ok (some (sG, 1#usize), ()) := by
  unfold over.Over.cut
  simp only [over₀, readable₀, bind_ok, uncurry_apply_pair, len_sG, len_sE, lit_add_1_0]
  simp [idx_sG, idx_sE, make_sG]

/-- The ring toward `B` once `G` was taken. -/
def ring₀' : pipe.Ring 1#usize := { ring₀ with start := 0#usize, held := 0#usize }

/-- The pipe once `B` took `G`. -/
def pipe₁ : pipe.Pipe 1#usize := { rings := Array.make 2#usize [ring₀', ring₁], life := .Open }

/-- The time of the poll. -/
def now₀ : fictionet_core.Time := (0#u64 : U64)

theorem lit_sub_1_1 : (1#usize - 1#usize) = ok 0#usize := usub_eq (by simp)

theorem cast_1_u64 : UScalar.cast .U64 (1#usize) = 1#u64 := UScalar.eq_of_val_eq (by
  rw [cast_u64]; simp)

theorem cast_0_u64 : UScalar.cast .U64 (0#usize) = 0#u64 := UScalar.eq_of_val_eq (by
  rw [cast_u64]; simp)

theorem cast_1_usize : UScalar.cast .Usize (1#u64) = 1#usize := UScalar.eq_of_val_eq (by
  rw [UScalar.cast_val_eq]; simp)

theorem idx_first {A : Type} (a b : A) :
    Array.index_usize (Array.make 2#usize [a, b]) 0#usize = ok a := by
  simp [Array.index_usize]

theorem mut₀ {A : Type} (a b : A) :
    Array.index_mut_usize (Array.make 2#usize [a, b]) 0#usize =
      ok (a, fun x => Array.make 2#usize [x, b]) := by
  simp only [Array.index_mut_usize, idx_first, bind_tc_ok, Result.ok.injEq, Prod.mk.injEq, true_and]
  funext x
  apply Std.Array.ext
  simp [Array.set_val_eq]

theorem receive₀ : pipe.Ring.receive ring₀ 1#u64 = ok (none, ring₀') := by
  simp [pipe.Ring.receive, ring₀, ring₀', lift, cast_1_u64, cast_1_usize, lit_sub_1_0, lit_sub_1_1]

theorem slot₀ : over₀.slot = .B := rfl

theorem call₀ : pipe.Pipe.Insts.Fictionet_interface_streamsCallsEndTupleTupleStatusError.call
    pipe₀ now₀ .B (Call.Receive 1#u64) = ok (Called.Taken, pipe₁) := by
  simp [pipe.Pipe.Insts.Fictionet_interface_streamsCallsEndTupleTupleStatusError.call,
    pipe.Pipe.aborted, pipe₀, pipe.Pipe.serve, pipe.incoming, mut₀, receive₀, pipe₁]

/-- The span handed up: `G`, in the world's buffer. -/
def o₁ : fictionet_core.byte_stream.octets.Octets (Slice U8) :=
  .Range { bytes := sG, start := 0#usize, «end» := 1#usize }

theorem new₀ : fictionet_core.byte_stream.octets.Octets.new asRefS sG = ok o₁ := by
  simp [fictionet_core.byte_stream.octets.Octets.new, fictionet_core.piece.Piece.new, asRefS, o₁,
    len_sG]

theorem lit_add_0_0 : (0#usize + 0#usize) = ok 0#usize := uadd_eq (by simp)
theorem lit_add64_0_1 : (0#u64 + 1#u64) = ok 1#u64 := uadd_eq (by simp)
theorem lit_add64_1_0 : (1#u64 + 0#u64) = ok 1#u64 := uadd_eq (by simp)

theorem readable₁ :
    pipe.Pipe.Insts.Fictionet_interface_streamsInPlaceEndStatus.readable pipe₁ .B = ok (sE, sE) := by
  simp [pipe.Pipe.Insts.Fictionet_interface_streamsInPlaceEndStatus.readable,
    pipe.Pipe.aborted, pipe₁, pipe.incoming, Array.index_usize, pipe.Ring.readable, ring₀', ring₀,
    lit_sub_1_0, lit_add_0_0, core.slice.index.SliceIndexRangeUsizeSlice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice.index, Array.to_slice, sE]

theorem cut₁ : over.Over.cut asRefS (BuiltinClone _) inPl world over₀ pipe₁ () = ok (none, ()) := by
  unfold over.Over.cut
  simp [over₀, readable₁, len_sE, lit_add_0_0]


theorem idx_second {A : Type} (a b : A) :
    Array.index_usize (Array.make 2#usize [a, b]) 1#usize = ok b := by
  simp [Array.index_usize]

/-- STATUS at `B` once `G` was taken: nothing ready, nothing queued, open. -/
def info₁ : pipe.Status := { ready := 0#u64, queued := 0#u64, ending := .Open }

theorem status₁ :
    pipe.Pipe.Insts.Fictionet_interface_streamsInPlaceEndStatus.status pipe₁ .B = ok (some info₁) := by
  simp [pipe.Pipe.Insts.Fictionet_interface_streamsInPlaceEndStatus.status, pipe.Pipe.aborted,
    pipe₁, pipe.Pipe.info, pipe.incoming, pipe.outgoing, idx_first, idx_second, ring₀', ring₀, ring₁,
    lift, cast_0_u64, info₁]

theorem piece₁ : over.Over.piece asRefS (BuiltinClone _) inPl cls world over₀ pipe₀ () now₀ =
    ok (some (.Data o₁), pipe₁, ()) := by
  unfold over.Over.piece
  simp only [bind_ok, cut₀, lift, cast_1_u64, uncurry_apply_pair, slot₀, call₀, new₀, ite_true]

/-- `up`: `G` goes up. -/
theorem up₀ : over.Over.up asRefS (BuiltinClone _) inPl cls ending world over₀ pipe₀ () now₀ =
    ok (some (.Data o₁), over₀, pipe₁, ()) := by
  unfold over.Over.up
  simp only [piece₁, bind_ok, uncurry_apply_pair]

theorem down₁ : over.Over.down asRefS (BuiltinClone _) inPl cls cmds over₀ pipe₁ now₀ () =
    ok (over₀, pipe₁, ()) := by
  simp only [over.Over.down]
  rw [over.Over.down_loop.eq_1]
  simp [over₀, over.Over.next_command, cmds]
  rw [over.Over.down_loop.eq_1]
  simp

/-- The pipe's ends as the stream's. -/
def sideP : pipe.End → Side
  | .A => .a
  | .B => .b

/-- The world's buffer reads as the two parts. -/
theorem makeLaw : MakeLaw asRefS world := by
  intro m a b buf m' h
  simp only [world] at h
  split at h
  · obtain ⟨h1, -⟩ := Prod.mk.inj (Result.ok_injective h)
    cases h1
    exact ⟨_, rfl, by simp⟩
  · obtain ⟨h1, -⟩ := Prod.mk.inj (Result.ok_injective h)
    cases h1

theorem reads_o₁ : Reads asRefS o₁ [71#u8] := by
  refine ⟨sG, ?_, by simp [sG]⟩
  simp [o₁, fictionet_core.byte_stream.octets.Octets.bytes,
    fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref, asRefS, core.slice.Slice.get,
    core.slice.index.SliceIndexRangeUsizeSlice.get, sG]

/-- **`up_run` is not vacuous.** Over the in-memory pipe, with `G` ready at
end `B`: the law holds, the pipe's state is reached, the `up` returns `ok`
having handed `G` up as `Data`, and `up_run` then says the provider
RECEIVEd exactly `G` at `B`. -/
theorem up_pipe :
    MakeLaw asRefS world ∧
    Reached inPl cls sideP (Ends ending) pipe₀ pipe₀ [] ∧
    over.Over.up asRefS (BuiltinClone _) inPl cls ending world over₀ pipe₀ () now₀ =
      ok (some (.Data o₁), over₀, pipe₁, ()) ∧
    ∃ Δ, Reached inPl cls sideP (Ends ending) pipe₀ pipe₁ Δ ∧
      DataOf asRefS [.fed (.Data o₁)] (received (atEnd .b Δ)) ∧ received (atEnd .b Δ) = [71#u8] := by
  have hr : Reached inPl cls sideP (Ends ending) pipe₀ pipe₀ [] := .start
  refine ⟨makeLaw, hr, up₀, ?_⟩
  obtain ⟨-, -, -, -, Δ, hΔ, -, hdata, -⟩ := up_run makeLaw hr up₀
  have hdata' : DataOf asRefS [.fed (.Data o₁)] (received (atEnd .b Δ)) := by simpa [slot₀, sideP] using hdata
  refine ⟨Δ, by simpa using hΔ, hdata', ?_⟩
  have := hdata'.unique (DataOf.data reads_o₁ .nil)
  simpa using this

/-- **`down_run` is not vacuous.** Over the pipe once `G` was taken (a
state the provider reached), with nothing held and a closure that gives
nothing: the send side starts in `SendInv`, and the `down` returns `ok`, so
`down_run` applies to it. -/
theorem down_pipe :
    (∃ Δ, Reached inPl cls sideP (Ends ending) pipe₀ pipe₁ Δ) ∧
    SendInv asRefS over₀ (sent (atEnd (sideP over₀.slot) [])) [] false ∧
    over.Over.down asRefS (BuiltinClone _) inPl cls cmds over₀ pipe₁ now₀ () =
      ok (over₀, pipe₁, ()) := by
  obtain ⟨-, -, -, Δ, hΔ, -⟩ := up_pipe
  exact ⟨⟨Δ, hΔ⟩, SendInv.start over₀ rfl, down₁⟩

end Example

end Streams.Over

#print axioms Streams.Over.Example.up_pipe
#print axioms Streams.Over.Example.down_pipe
