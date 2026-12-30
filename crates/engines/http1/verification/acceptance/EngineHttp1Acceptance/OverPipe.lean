import EngineHttp1Acceptance.Fixture
import Http1Engine.Top.OverPipe
import Http1BridgeEncoderState

/-! A fresh server and client connected by a four-octet pipe. -/

open Aeneas Aeneas.Std Result fictionet_engine_http1

namespace Http1OverPipeAcceptance

open Http1EngineAcceptance fictionet_interface_streams

/-- A world that makes no buffer: its `Make` law holds with nothing to read. -/
def mkU : over.Make Unit Unit := { make := fun m _ _ => ok (none, m) }

theorem mkU_law : ∀ (m : Unit) (first second : Slice U8) (buf : Unit) (m' : Unit),
    mkU.make m first second = ok (some buf, m') →
    ∃ s, aRU.as_ref buf = ok s ∧ s.val = first.val ++ second.val := by
  intro m first second buf m' h
  simp [mkU] at h

/-- The engine at each end: a client at `A`, a server at `B`. -/
def isServer : pipe.End → Bool
  | .A => false
  | .B => true

def overAt (e : pipe.End) : over.Over pipe.End Unit :=
  { slot := e, out := none, control := none, done := 0#usize, segment := 64#usize,
    sending := .Open, told := .Nothing, finish := .Untold }

theorem over_new (e : pipe.End) : over.Over.new aRU cBU e 64#usize = ok (overAt e) := rfl

/-- The fresh engine's queue fields. -/
structure Fresh {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
    (s : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  front : s.front = none
  user : s.user.len = 0#usize

theorem server_fresh : ∃ s0 : Http1 Unit Unit Unit NoClock 1024#usize 270#usize 1#usize 6#usize 6#usize,
    Http1.new 1024#usize 270#usize 1#usize 6#usize 6#usize aRU aMU cBU hHU kKU
      NoClock.Insts.Fictionet_engine_http1Clock 0#u64 cfg true () () = ok (some s0) ∧ Fresh s0 := by
  obtain ⟨d, hd⟩ := server_ok
  obtain ⟨e, he, -⟩ := Http1Bridge.Encoder.new_spec (LINES := 270#usize) kKU () cfg.decoder.limits
  obtain ⟨t, ht⟩ := table_new_ok U64 (Exchange Unit) 1#usize
  obtain ⟨q, hq⟩ := queue_new_ok (Wire Unit) 6#usize
  obtain ⟨u, hu⟩ := queue_new_ok (Event Unit) 6#usize
  unfold Http1.new
  rw [fits_ok]
  simp only [bind_ok, ↓reduceIte, hd, he, ht, hq, hu, connection.Rules.new]
  exact ⟨_, rfl, rfl, rfl⟩

theorem client_fresh : ∃ s0 : Http1 Unit Unit Unit NoClock 1024#usize 270#usize 1#usize 6#usize 6#usize,
    Http1.new 1024#usize 270#usize 1#usize 6#usize 6#usize aRU aMU cBU hHU kKU
      NoClock.Insts.Fictionet_engine_http1Clock 0#u64 cfg false () () = ok (some s0) ∧ Fresh s0 := by
  obtain ⟨d, hd⟩ := client_ok
  obtain ⟨e, he, -⟩ := Http1Bridge.Encoder.new_spec (LINES := 270#usize) kKU () cfg.decoder.limits
  obtain ⟨t, ht⟩ := table_new_ok U64 (Exchange Unit) 1#usize
  obtain ⟨q, hq⟩ := queue_new_ok (Wire Unit) 6#usize
  obtain ⟨u, hu⟩ := queue_new_ok (Event Unit) 6#usize
  unfold Http1.new
  rw [fits_ok]
  simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, hd, he, ht, hq, hu, connection.Rules.new]
  exact ⟨_, rfl, rfl, rfl⟩

abbrev E := Http1 Unit Unit Unit NoClock 1024#usize 270#usize 1#usize 6#usize 6#usize

/-- The ring of a new pipe of four octets. -/
def ringE : pipe.Ring 4#usize :=
  { octets := Array.repeat 4#usize 0#u8, start := 0#usize, held := 0#usize, writing := .Open }

/-- The pipe `Pipe::new` makes. -/
def pipeE : pipe.Pipe 4#usize := { rings := Array.make 2#usize [ringE, ringE], life := .Open }

theorem pipeE_new : pipe.Pipe.new 4#usize = ok pipeE := by
  simp [pipe.Pipe.new, pipe.Ring.new, pipeE, ringE]

theorem lit_sub_4_0 : (4#usize - 0#usize) = ok 4#usize := Streams.Over.usub_eq (by simp)
theorem lit_add_0_0 : (0#usize + 0#usize) = ok 0#usize := Streams.Over.uadd_eq (by simp)

def sE : Slice U8 := Slice.from [] (by simp)

theorem readableE (e : pipe.End) :
    pipe.Pipe.Insts.Fictionet_interface_streamsInPlaceEndStatus.readable pipeE e = ok (sE, sE) := by
  cases e <;> simp [pipe.Pipe.Insts.Fictionet_interface_streamsInPlaceEndStatus.readable,
    pipe.Pipe.aborted, pipeE, pipe.incoming, Array.index_usize, pipe.Ring.readable, ringE,
    core.slice.index.SliceIndexRangeUsizeSlice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice.index, Array.to_slice, sE, lit_sub_4_0, lit_add_0_0]

def infoE : pipe.Status := { ready := 0#u64, queued := 0#u64, ending := .Open }

private theorem cast_empty_length :
    UScalar.cast .U64 (0#usize) = 0#u64 :=
  UScalar.eq_of_val_eq (by rw [Streams.Over.cast_u64]; rfl)

theorem statusE (e : pipe.End) :
    pipe.Pipe.Insts.Fictionet_interface_streamsInPlaceEndStatus.status pipeE e = ok (some infoE) := by
  cases e <;> simp [pipe.Pipe.Insts.Fictionet_interface_streamsInPlaceEndStatus.status,
    pipe.Pipe.aborted, pipeE, pipe.Pipe.info, pipe.incoming, pipe.outgoing, Array.index_usize, ringE,
    lift, infoE, cast_empty_length]

theorem stream_command_fresh {s : E} (h : Fresh s) :
    Http1.give_below aRU aMU cBU hHU kKU NoClock.Insts.Fictionet_engine_http1Clock s =
      ok (none, s) := by
  simp [Http1.give_below, rules.Http1.give_down, h.front, core.option.Option.take]
  rw [← h.front]

theorem pull_fresh {s : E} (h : Fresh s) :
    Http1.give_above aRU aMU cBU hHU kKU NoClock.Insts.Fictionet_engine_http1Clock s =
      ok (none, s) := by
  simp [Http1.give_above, fictionet_core.queue.Queue.pop, h.user]

abbrev inPl := Streams.Pipe.inPlace 4#usize
abbrev cls := Streams.Pipe.calls 4#usize
abbrev ending := pipe.Status.Insts.Fictionet_interface_streamsOverEnding

theorem len_sE : sE.len = 0#usize := UScalar.eq_of_val_eq (by rfl)

theorem cutE (e : pipe.End) : over.Over.cut aRU cBU inPl mkU (overAt e) pipeE () = ok (none, ()) := by
  unfold over.Over.cut
  simp [overAt, readableE, len_sE, lit_add_0_0]

theorem pieceE (e : pipe.End) :
    over.Over.piece aRU cBU inPl cls mkU (overAt e) pipeE () 0#u64 = ok (none, pipeE, ()) := by
  unfold over.Over.piece
  simp only [cutE, bind_ok, uncurry_apply_pair]

theorem endE (e : pipe.End) :
    over.Over.end aRU cBU inPl ending (overAt e) pipeE = ok (none, overAt e) := by
  unfold over.Over.end
  simp [overAt, statusE, pipe.Status.Insts.Fictionet_interface_streamsOverEnding.ended, infoE]

theorem reportE (e : pipe.End) :
    over.Over.report aRU cBU inPl ending (overAt e) pipeE = ok (none, overAt e) := by
  unfold over.Over.report over.Over.report_finish
  simp [overAt, statusE, pipe.Status.Insts.Fictionet_interface_streamsOverEnding.queued, infoE]

theorem upE (e : pipe.End) :
    over.Over.up aRU cBU inPl cls ending mkU (overAt e) pipeE () 0#u64 =
      ok (none, overAt e, pipeE, ()) := by
  unfold over.Over.up
  simp only [pieceE, endE, reportE, bind_ok, uncurry_apply_pair]

theorem downE {s : E} (h : Fresh s) (e : pipe.End) :
    over.Over.down aRU cBU inPl cls
        (Http1EngineOverPipe.streamCommands aRU aMU cBU hHU kKU NoClock.Insts.Fictionet_engine_http1Clock)
        (overAt e) pipeE 0#u64 s = ok (overAt e, pipeE, s) := by
  simp only [over.Over.down]
  rw [over.Over.down_loop.eq_1]
  simp [overAt, over.Over.next_command, Http1EngineOverPipe.streamCommands, stream_command_fresh h]
  rw [over.Over.down_loop.eq_1]
  simp

end Http1OverPipeAcceptance
