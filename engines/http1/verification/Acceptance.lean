import RfcAcceptance
import Http1EngineLengthBodyRfc
import Http1BridgeDecoder
import Http1BridgeEncoderState
import Http1EngineOverPipe

/-! # HTTP/1.1 engine: the RFC acceptance test

`Http1EngineLengthBody.length_body_rfc` checked by `#rfc_acceptance` against
`rfc/http1` (`Http1Spec`): a server engine made by `Http1::new` with the
configuration of the engine's own tests is the satisfiability witness, and an
`advance` that completes a message declaring a 3-octet body with none of its
octets is the mutant the statement refutes (RFC 9112 6.3 item 6). -/

open Aeneas Aeneas.Std Result fictionet_engine_http1

namespace Http1EngineAcceptance

/-! ## The mutant of `rules.Http1.advance` -/

/-- The mutant's one step: from `Head`, a head declaring a 3-octet body
queued as message 0 and the message read as complete at the next step; from
`Body`, the end of the message with none of its octets. -/
def mutStep {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
    (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Bool × Http1 B H K C HEAD LINES PENDING USER WIRE :=
  match s.read with
  | .Head =>
    (true, { s with
      read := .Body ⟨0#u64, false, false, false, ⟨false, false, false⟩⟩,
      decoder := { s.decoder with request := { s.decoder.request with kind := .Length 3#u64 } },
      user := ⟨s.user.slots.set 0#usize (some (Event.RequestHead 0#u64)), 0#usize, 1#usize⟩,
      connection := { s.connection with live := false } })
  | .Body rd =>
    (true, { s with
      read := .Head,
      user := ⟨s.user.slots.set 1#usize (some (Event.EndMessage rd.number 0#usize)),
        s.user.head, 2#usize⟩ })
  | _ => (false, s)

/-- `advance` replaced by `mutStep`: a recipient that takes a message whose
Content-Length is 3 as complete after 0 octets. -/
def mutAdvance {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
    (_aR : core.convert.AsRef B (Slice U8)) (_aM : core.convert.AsMut B (Slice U8))
    (_cB : core.clone.Clone B) (_hH : fields.Head H)
    (_kK : fictionet_proto_http1.http1.send.Knowledge K) (_cC : Clock C)
    (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Result (Bool × Http1 B H K C HEAD LINES PENDING USER WIRE) :=
  ok (mutStep s)

/-! ## Fixtures: a server over `Unit` buffers and heads -/

def aRU : core.convert.AsRef Unit (Slice U8) := ⟨fun _ => ok (Slice.new U8)⟩
def aMU : core.convert.AsMut Unit (Slice U8) := ⟨fun _ => ok (Slice.new U8, fun _ => ())⟩
def cBU : core.clone.Clone Unit := { clone := ok }
def hHU : fields.Head Unit := ⟨fun _ => ok (Slice.new U8), fun _ => ok 0#usize, fun _ _ => ok none⟩
def kKU : fictionet_proto_http1.http1.send.Knowledge Unit :=
  ⟨fun _ _ => ok false, fun _ _ => ok false, fun _ _ => ok false, fun _ _ => ok false,
    fun _ _ _ => ok false, fun _ _ => ok none, fun _ _ _ => ok false, fun _ _ _ => ok false,
    fun _ _ => ok false⟩

/-- The configuration of the engine's own tests (`engines/http1/src/tests.rs`). -/
def cfg : Config where
  decoder :=
    { limits := { max_target := 256#usize, max_header := 512#usize, max_method := 16#usize,
                  max_trailer := 256#usize, max_field_line := 256#usize,
                  max_status_line := 282#usize },
      max_content := 1048576#u64 }
  idle_timeout := none
  continue_wait := 1000#u64
  peer_known_11 := true
  user_octets := 48#usize
  transport_octets := 128#usize
  piece := 64#usize
  stream_segment := 256#usize
  stream_backing := 4096#usize
  failed_pipeline := false

theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

theorem queue_new_ok (T : Type) (N : Usize) :
    ∃ a, fictionet_core.queue.Queue.new T N = ok { slots := a, head := 0#usize, len := 0#usize } := by
  have hfn := core.array.from_fn.spec_stateless N
    (fictionet_core.queue.Queue.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOption T N)
    () (post := fun _ r => r.2 = ())
    (fun i _ => by
      simp [fictionet_core.queue.Queue.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOption.call_mut])
    (fun _ _ h => h)
  obtain ⟨a, ha, -⟩ := ok_of_spec hfn
  exact ⟨a, by unfold fictionet_core.queue.Queue.new; simp [ha]⟩

theorem table_new_ok (K V : Type) (N : Usize) :
    ∃ t, fictionet_core.table.Table.new K V N = ok t := by
  have hfn := core.array.from_fn.spec_stateless N
    (fictionet_core.table.Table.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOptionPair K V N)
    () (post := fun _ r => r.2 = ())
    (fun i _ => by
      simp [fictionet_core.table.Table.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOptionPair.call_mut])
    (fun _ _ h => h)
  obtain ⟨a, ha, -⟩ := ok_of_spec hfn
  exact ⟨{ rows := a }, by unfold fictionet_core.table.Table.new; simp [ha]⟩

theorem usize_add_eq (a b c : Usize) (h : a.val + b.val = c.val) : a + b = ok c := by
  obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := b) (by scalar_tac))
  have : z = c := UScalar.eq_of_val_eq (by omega)
  rwa [this] at hz

theorem usize_sub_eq (a b c : Usize) (h : b.val ≤ a.val) (hc : a.val - b.val = c.val) :
    a - b = ok c := by
  obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.sub_spec (x := a) (y := b) (by scalar_tac))
  have : z = c := UScalar.eq_of_val_eq (by omega)
  rwa [this] at hz

theorem fits_ok :
    Http1.fits (B := Unit) (H := Unit) (K := Unit) (C := NoClock) 1024#usize 270#usize 1#usize 6#usize 6#usize
      aRU aMU cBU hHU kKU NoClock.Insts.Fictionet_engine_http1Clock cfg = ok true := by
  simp [Http1.fits, cfg, rules.RULE_WRITES, rules.READ_WRITES,
    usize_add_eq 4#usize 2#usize 6#usize (by simp), usize_sub_eq 6#usize 5#usize 1#usize (by simp) (by simp)]

theorem server_ok :
    ∃ d, fictionet_proto_http1.http1.decoder.Decoder.impl.server 1024#usize 270#usize cfg.decoder
      = ok (some d) := by
  unfold fictionet_proto_http1.http1.decoder.Decoder.impl.server
    fictionet_proto_http1.http1.decoder.Decoder.new
  rw [Http1BridgeDecoder.fits_spec]
  have : Http1BridgeDecoder.Fits cfg.decoder.limits true 1024 270 := by
    simp [Http1BridgeDecoder.Fits, Http1BridgeDecoder.headLimit, Http1BridgeDecoder.respNeed, cfg]
    scalar_tac
  simp [this, fictionet_proto_http1.http1.lines.Scanner.new,
    fictionet_proto_http1.http1.chunk_line.ChunkLine.new,
    fictionet_proto_http1.http1.numeral.Numeral.new, fictionet_proto_http1.http1.decoder.bounds]

/-- `Http1::new` of the test configuration makes a server engine, reading a
head, with an empty application queue at slot 0. -/
theorem new_ok : ∃ s0 : Http1 Unit Unit Unit NoClock 1024#usize 270#usize 1#usize 6#usize 6#usize,
    Http1.new 1024#usize 270#usize 1#usize 6#usize 6#usize aRU aMU cBU hHU kKU
      NoClock.Insts.Fictionet_engine_http1Clock cfg true () () = ok (some s0) ∧
    s0.read = .Head ∧ s0.user.head.val = 0 ∧ s0.user.len.val = 0 := by
  obtain ⟨d, hd⟩ := server_ok
  obtain ⟨e, he, -⟩ := Http1Bridge.Encoder.new_spec (LINES := 270#usize) kKU () cfg.decoder.limits
  obtain ⟨t, ht⟩ := table_new_ok U64 (Exchange Unit) 1#usize
  obtain ⟨q, hq⟩ := queue_new_ok (Wire Unit) 6#usize
  obtain ⟨u, hu⟩ := queue_new_ok (Event Unit) 6#usize
  unfold Http1.new
  rw [fits_ok]
  simp only [bind_ok, ↓reduceIte, hd, he, ht, hq, hu, connection.Rules.new]
  exact ⟨_, rfl, rfl, by simp, by simp⟩

end Http1EngineAcceptance

open Http1EngineAcceptance

#rfc_acceptance Http1EngineLengthBody.length_body_rfc
  (witness :=
    let ⟨s0, hnew, _⟩ := new_ok
    ⟨Unit, Unit, Unit, NoClock, 1024#usize, 270#usize, 1#usize, 6#usize, 6#usize,
      aRU, aMU, cBU, hHU, kKU, NoClock.Insts.Fictionet_engine_http1Clock, cfg, true, (), (),
      s0, hnew, trivial⟩)
  (mutant rules.Http1.advance := @mutAdvance)
  (refutes := fun claim => by
    obtain ⟨s0, hnew, hread, hhead, hlen⟩ := new_ok
    have e0 : mutStep s0 = (true, (mutStep s0).2) := by
      unfold mutStep; rw [hread]
    have e1 : mutStep (mutStep s0).2 = (true, (mutStep (mutStep s0).2).2) := by
      unfold mutStep; rw [hread]
    -- Two `advance` steps of the mutant: the head of message 0 declaring 3
    -- octets, then the end of message 0 with none of them.
    have hrun := (claim aRU aMU cBU hHU kKU NoClock.Insts.Fictionet_engine_http1Clock cfg true () ()
      s0 hnew).1 2
      (fun i => if i = 0 then s0 else if i = 1 then (mutStep s0).2 else (mutStep (mutStep s0).2).2)
      (fun _ => 2) (fun _ => 0#u64) (fun _ => .Closed) (fun _ => .Close) (fun _ => true)
      (fun _ => none) (fun _ => none) rfl
      (by
        intro i hi
        match i, hi with
        | 0, _ => show ok (mutStep s0) = ok (true, (mutStep s0).2); exact congrArg ok e0
        | 1, _ =>
          show ok (mutStep (mutStep s0).2) = ok (true, (mutStep (mutStep s0).2).2)
          exact congrArg ok e1)
      0 0#u64 3#u64 (by decide) (by decide)
      (Or.inl ⟨by simp [mutStep, hread, hhead, hlen], ⟨_, rfl, by simp [mutStep, hread]⟩⟩)
    -- The trace read off the run is `[declared 3, complete]`.
    simp [mutStep, hread, hhead, hlen, List.range_succ] at hrun
    -- `complete` after 0 of the 3 declared octets.
    exact absurd ((hrun.2 [.declared 3] .complete [] rfl).1 rfl)
      (by simp [Http1Spec.LengthBodyEvent.received])
  )
  (pin := 6309858215661672121)

/-! ## HTTP/1 over the in-memory pipe

`Http1EngineOverPipe.http1_over_pipe` checked the same way. The witness is a
joint run from `Pipe::new` (four octets), two `Over::new` and two engines
from `Http1::new` with the configuration of the engine's own tests (a client
at end `A`, a server at end `B`), over a world whose `Make` makes no buffer:
`Over::poll` at `A`, `Over::poll` at `B`, then the server's application
pulls; nothing is ready, so nothing moves. The mutant is the `advance`
above, refuted on the server engine. -/

namespace Http1OverPipeAcceptance

open Http1EngineAcceptance fictionet_interface_streams

/-- A world that makes no buffer: its `Make` law holds with nothing to read. -/
def mkU : over.Make Unit Unit := { make := fun m _ _ => ok (none, m) }

theorem mkU_law : ∀ (m : Unit) (first second : Slice U8) (buf : Unit) (m' : Unit),
    mkU.make m first second = ok (some buf, m') →
    ∃ s, aRU.as_ref buf = ok s ∧ s.val = first.val ++ second.val := by
  intro m first second buf m' h
  simp [mkU] at h

/-- An application with no commands. -/
def appU : fictionet_codec.machine.Source Unit (fictionet_codec.machine.Down (Command Unit Unit)) :=
  { next := fun u => ok (none, u), ready := fun _ => ok (Slice.new _), skip := fun u _ => ok u,
    front := fun _ => ok none, discard := fun u => ok u,
    octets := fun _ => ok (Slice.new _, Slice.new _) }

theorem client_ok :
    ∃ d, fictionet_proto_http1.http1.decoder.Decoder.client 1024#usize 270#usize cfg.decoder
      = ok (some d) := by
  unfold fictionet_proto_http1.http1.decoder.Decoder.client
    fictionet_proto_http1.http1.decoder.Decoder.new
  rw [Http1BridgeDecoder.fits_spec]
  have : Http1BridgeDecoder.Fits cfg.decoder.limits false 1024 270 := by
    simp [Http1BridgeDecoder.Fits, Http1BridgeDecoder.headLimit, Http1BridgeDecoder.respLimit,
      Http1BridgeDecoder.respNeed, cfg]
    scalar_tac
  obtain ⟨r, hr, -⟩ := Http1BridgeDecoder.max_response_spec cfg.decoder.limits
  simp [this, hr, fictionet_proto_http1.http1.lines.Scanner.new,
    fictionet_proto_http1.http1.chunk_line.ChunkLine.new,
    fictionet_proto_http1.http1.numeral.Numeral.new, fictionet_proto_http1.http1.decoder.bounds]

/-- The engine at each end: a client at `A`, a server at `B`. -/
def isServer : pipe.End → Bool
  | .A => false
  | .B => true

def overAt (e : pipe.End) : over.Over pipe.End Unit :=
  { slot := e, out := none, control := none, done := 0#usize, segment := 64#usize,
    sending := .Open, told := .Nothing, finish := .Untold }

theorem over_new (e : pipe.End) : over.Over.new aRU cBU e 64#usize = ok (overAt e) := rfl

/-- The fresh engine's parts a quiet poll and pull read. -/
structure Fresh {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
    (s : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  handed : s.handed = false
  segment : s.segment = none
  front : s.front = none
  user : s.user.len = 0#usize

theorem server_fresh : ∃ s0 : Http1 Unit Unit Unit NoClock 1024#usize 270#usize 1#usize 6#usize 6#usize,
    Http1.new 1024#usize 270#usize 1#usize 6#usize 6#usize aRU aMU cBU hHU kKU
      NoClock.Insts.Fictionet_engine_http1Clock cfg true () () = ok (some s0) ∧ Fresh s0 := by
  obtain ⟨d, hd⟩ := server_ok
  obtain ⟨e, he, -⟩ := Http1Bridge.Encoder.new_spec (LINES := 270#usize) kKU () cfg.decoder.limits
  obtain ⟨t, ht⟩ := table_new_ok U64 (Exchange Unit) 1#usize
  obtain ⟨q, hq⟩ := queue_new_ok (Wire Unit) 6#usize
  obtain ⟨u, hu⟩ := queue_new_ok (Event Unit) 6#usize
  unfold Http1.new
  rw [fits_ok]
  simp only [bind_ok, ↓reduceIte, hd, he, ht, hq, hu, connection.Rules.new]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩

theorem client_fresh : ∃ s0 : Http1 Unit Unit Unit NoClock 1024#usize 270#usize 1#usize 6#usize 6#usize,
    Http1.new 1024#usize 270#usize 1#usize 6#usize 6#usize aRU aMU cBU hHU kKU
      NoClock.Insts.Fictionet_engine_http1Clock cfg false () () = ok (some s0) ∧ Fresh s0 := by
  obtain ⟨d, hd⟩ := client_ok
  obtain ⟨e, he, -⟩ := Http1Bridge.Encoder.new_spec (LINES := 270#usize) kKU () cfg.decoder.limits
  obtain ⟨t, ht⟩ := table_new_ok U64 (Exchange Unit) 1#usize
  obtain ⟨q, hq⟩ := queue_new_ok (Wire Unit) 6#usize
  obtain ⟨u, hu⟩ := queue_new_ok (Event Unit) 6#usize
  unfold Http1.new
  rw [fits_ok]
  simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, hd, he, ht, hq, hu, connection.Rules.new]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩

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

theorem statusE (e : pipe.End) :
    pipe.Pipe.Insts.Fictionet_interface_streamsInPlaceEndStatus.status pipeE e = ok (some infoE) := by
  cases e <;> simp [pipe.Pipe.Insts.Fictionet_interface_streamsInPlaceEndStatus.status,
    pipe.Pipe.aborted, pipeE, pipe.Pipe.info, pipe.incoming, pipe.outgoing, Array.index_usize, ringE,
    lift, infoE, Streams.Over.Example.cast_0_u64]

theorem room_fresh {s : E} (h : Fresh s) :
    rules.Http1.room_below aRU aMU cBU hHU kKU NoClock.Insts.Fictionet_engine_http1Clock s = ok true := by
  simp [rules.Http1.room_below, h.handed, h.segment, core.option.Option.is_none]

theorem give_down_fresh {s : E} (h : Fresh s) :
    rules.Http1.give_down aRU aMU cBU hHU kKU NoClock.Insts.Fictionet_engine_http1Clock s = ok (none, s) := by
  simp [rules.Http1.give_down, h.front, core.option.Option.take]
  rw [← h.front]

theorem pull_fresh {s : E} (h : Fresh s) :
    Http1.Insts.Fictionet_codecMachineSourceUpEvent.next aRU aMU cBU hHU kKU
      NoClock.Insts.Fictionet_engine_http1Clock s = ok (none, s) := by
  simp [Http1.Insts.Fictionet_codecMachineSourceUpEvent.next, fictionet_core.queue.Queue.pop, h.user]

abbrev smE := Http1.Insts.Fictionet_codecMachineSMUpEvent 1024#usize 270#usize 1#usize 6#usize 6#usize aRU aMU
  cBU hHU kKU NoClock.Insts.Fictionet_engine_http1Clock
abbrev rmE := Http1.Insts.Fictionet_codecMachineRoomUpEvent 1024#usize 270#usize 1#usize 6#usize 6#usize aRU aMU
  cBU hHU kKU NoClock.Insts.Fictionet_engine_http1Clock
abbrev srcE := Http1.Insts.Fictionet_codecMachineSourceDownCommand 1024#usize 270#usize 1#usize 6#usize 6#usize
  aRU aMU cBU hHU kKU NoClock.Insts.Fictionet_engine_http1Clock
abbrev inPl := pipe.Pipe.Insts.Fictionet_interface_streamsInPlaceEndStatus 4#usize
abbrev cls := pipe.Pipe.Insts.Fictionet_interface_streamsCallsEndTupleTupleStatusError 4#usize
abbrev ending := pipe.Status.Insts.Fictionet_interface_streamsOverEnding

theorem len_sE : sE.len = 0#usize := UScalar.eq_of_val_eq (by simp [sE])
theorem lit_add64_0_0 : (0#u64 + 0#u64) = ok 0#u64 := Streams.Over.uadd_eq (by simp)

theorem cutE (e : pipe.End) : over.Over.cut aRU cBU inPl mkU (overAt e) pipeE () = ok (none, ()) := by
  unfold over.Over.cut
  simp [overAt, readableE, len_sE, lit_add_0_0]

theorem pieceE {s : E} (h : Fresh s) (e : pipe.End) :
    over.Over.piece aRU cBU smE rmE inPl cls mkU (overAt e) s pipeE () 0#u64 = ok (0#u64, s, pipeE, ()) := by
  unfold over.Over.piece
  simp only [Http1.Insts.Fictionet_codecMachineRoomUpEvent.room, room_fresh h, bind_ok, ite_true, cutE,
    uncurry_apply_pair]

theorem upE {s : E} (h : Fresh s) (e : pipe.End) :
    over.Over.up aRU cBU smE rmE inPl cls mkU (overAt e) s pipeE () 0#u64 = ok (0#u64, s, pipeE, ()) := by
  simp only [over.Over.up]
  rw [over.Over.up_loop.eq_1]
  simp only [ite_true, pieceE h, bind_ok, uncurry_apply_pair, lit_add64_0_0]
  rw [over.Over.up_loop.eq_1]
  simp

theorem endE (s : E) (e : pipe.End) :
    over.Over.end aRU cBU smE rmE inPl ending (overAt e) s pipeE 0#u64 = ok (overAt e, s) := by
  unfold over.Over.end
  simp [overAt, statusE, pipe.Status.Insts.Fictionet_interface_streamsOverEnding.ended, infoE]

theorem reportE (s : E) (e : pipe.End) :
    over.Over.report aRU cBU smE rmE inPl ending (overAt e) s pipeE 0#u64 = ok (overAt e, s) := by
  unfold over.Over.report over.Over.report_finish
  simp [overAt, statusE, pipe.Status.Insts.Fictionet_interface_streamsOverEnding.queued, infoE]

theorem downE {s : E} (h : Fresh s) (e : pipe.End) :
    over.Over.down aRU cBU srcE inPl cls (overAt e) s pipeE 0#u64 = ok (overAt e, s, pipeE) := by
  simp only [over.Over.down]
  rw [over.Over.down_loop.eq_1]
  simp [overAt, over.Over.next_command, srcE, Http1.Insts.Fictionet_codecMachineSourceDownCommand,
    Http1.Insts.Fictionet_codecMachineSourceDownCommand.next, give_down_fresh h]
  rw [over.Over.down_loop.eq_1]
  simp

theorem poll_fresh {s : E} (h : Fresh s) (e : pipe.End) :
    over.Over.poll aRU cBU smE rmE srcE inPl cls ending mkU (overAt e) s pipeE () 0#u64 =
      ok (0#u64, overAt e, s, pipeE, ()) := by
  simp only [over.Over.poll, upE h, endE, reportE, downE h, bind_ok, uncurry_apply_pair]

end Http1OverPipeAcceptance

open Http1OverPipeAcceptance

#rfc_acceptance Http1EngineOverPipe.http1_over_pipe
  (witness :=
    let ⟨sA, hA, fA⟩ := client_fresh
    let ⟨sB, hB, fB⟩ := server_fresh
    ⟨Unit, Unit, Unit, NoClock, Unit, 1024#usize, 270#usize, 1#usize, 6#usize, 6#usize, 4#usize,
      aRU, aMU, cBU, hHU, kKU, NoClock.Insts.Fictionet_engine_http1Clock,
      fun _ => cfg, isServer, fun _ => (), fun _ => (), fun _ => 64#usize, mkU, mkU_law,
      Unit, appU, 3, fun _ => pipeE, fun _ e => overAt e,
      fun _ e => match e with | .A => sA | .B => sB,
      fun _ => (), fun i => if i = 0 then .A else .B, fun i => if i = 2 then 2 else 0,
      fun _ => 0#u64, fun _ => 0#u64, fun _ => (), fun _ => (), fun _ => none, fun _ => none,
      pipeE_new, fun e => over_new e,
      fun e => match e with | .A => hA | .B => hB,
      fun i hi => by
        match i, hi with
        | 0, _ => exact ⟨fun _ _ => ⟨rfl, rfl⟩, poll_fresh fA .A⟩
        | 1, _ => exact ⟨fun _ _ => ⟨rfl, rfl⟩, poll_fresh fB .B⟩
        | 2, _ => exact ⟨fun _ _ => ⟨rfl, rfl⟩, pull_fresh fB, rfl, rfl, rfl⟩,
      trivial⟩)
  (mutant rules.Http1.advance := @mutAdvance)
  (refutes := fun claim => by
    obtain ⟨sA, hA, -⟩ := client_fresh
    obtain ⟨s0, hnew, hread, hhead, hlen⟩ := new_ok
    have e0 : mutStep s0 = (true, (mutStep s0).2) := by
      unfold mutStep; rw [hread]
    have e1 : mutStep (mutStep s0).2 = (true, (mutStep (mutStep s0).2).2) := by
      unfold mutStep; rw [hread]
    -- The server engine of a joint run from `Http1::new`: two `advance` steps of the
    -- mutant, the head of message 0 declaring 3 octets, then the end of message 0
    -- with none of them.
    have hrun := (claim aRU aMU cBU hHU kKU NoClock.Insts.Fictionet_engine_http1Clock
      (fun _ => cfg) isServer (fun _ => ()) (fun _ => ()) (fun _ => 64#usize) mkU mkU_law appU 0
      (fun _ => pipeE) (fun _ e => overAt e) (fun _ e => match e with | .A => sA | .B => s0)
      (fun _ => ()) (fun _ => .A) (fun _ => 0) (fun _ => 0#u64) (fun _ => 0#u64) (fun _ => ())
      (fun _ => ()) (fun _ => none) (fun _ => none) pipeE_new (fun e => over_new e)
      (fun e => match e with | .A => hA | .B => hnew)
      (fun i hi => absurd hi (Nat.not_lt_zero i))).1 .B 2
      (fun i => if i = 0 then s0 else if i = 1 then (mutStep s0).2 else (mutStep (mutStep s0).2).2)
      (fun _ => 2) (fun _ => 0#u64) (fun _ => .Closed) (fun _ => .Close) (fun _ => true)
      (fun _ => none) (fun _ => none) rfl
      (by
        intro i hi
        match i, hi with
        | 0, _ => show ok (mutStep s0) = ok (true, (mutStep s0).2); exact congrArg ok e0
        | 1, _ =>
          show ok (mutStep (mutStep s0).2) = ok (true, (mutStep (mutStep s0).2).2)
          exact congrArg ok e1)
      0 0#u64 3#u64 (by decide) (by decide)
      (Or.inl ⟨by simp [mutStep, hread, hhead, hlen], ⟨_, rfl, by simp [mutStep, hread]⟩⟩)
    simp [mutStep, hread, hhead, hlen, List.range_succ] at hrun
    exact absurd ((hrun.2 [.declared 3] .complete [] rfl).1 rfl)
      (by simp [Http1Spec.LengthBodyEvent.received])
  )
  (pin := 557836364422085394)

#rfc_coverage (spec := Http1Connection)
  Http1Spec.LengthBodyTraceOk => Http1EngineLengthBody.length_body_rfc
  Http1Spec.LengthBodyStopOk => not covered
