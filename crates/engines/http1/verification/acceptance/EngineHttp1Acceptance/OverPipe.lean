import Millis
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

theorem fixtureOps : Http1EngineReturns.Supplied aRU aMU cBU hHU kKU
    NoClock.Insts.Fictionet_engine_http1Clock := by
  constructor <;> intros <;> repeat' first | exact ⟨_,rfl⟩ | constructor | intro

structure Fresh {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
    (s : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  front : s.front = none
  user : s.user.len = 0#usize

theorem server_fresh : ∃ s0 : Http1 Unit Unit Unit NoClock 1024#usize 270#usize 1#usize 6#usize 6#usize,
    Http1.new 1024#usize 270#usize 1#usize 6#usize 6#usize aRU aMU cBU hHU kKU
      NoClock.Insts.Fictionet_engine_http1Clock ⟨0#u64⟩ cfg true () () = ok (some s0) ∧ Fresh s0 := by
  obtain ⟨d, hd⟩ := server_ok
  obtain ⟨e, he, -⟩ := Http1Bridge.Encoder.new_spec (LINES := 270#usize) kKU () cfg.decoder.limits
  obtain ⟨t, ht⟩ := table_new_ok U64 (Exchange Unit) 1#usize
  obtain ⟨q, hq⟩ := queue_new_ok (Wire Unit) 6#usize
  obtain ⟨u, hu⟩ := queue_new_ok (Event Unit) 6#usize
  unfold Http1.new
  rw [fits_ok]
  simp only [bind_ok, ↓reduceIte, hd, he, ht, hq, hu, connection.Rules.new,
    Machines.as_micros_eq]
  exact ⟨_, rfl, rfl, rfl⟩

theorem client_fresh : ∃ s0 : Http1 Unit Unit Unit NoClock 1024#usize 270#usize 1#usize 6#usize 6#usize,
    Http1.new 1024#usize 270#usize 1#usize 6#usize 6#usize aRU aMU cBU hHU kKU
      NoClock.Insts.Fictionet_engine_http1Clock ⟨0#u64⟩ cfg false () () = ok (some s0) ∧ Fresh s0 := by
  obtain ⟨d, hd⟩ := client_ok
  obtain ⟨e, he, -⟩ := Http1Bridge.Encoder.new_spec (LINES := 270#usize) kKU () cfg.decoder.limits
  obtain ⟨t, ht⟩ := table_new_ok U64 (Exchange Unit) 1#usize
  obtain ⟨q, hq⟩ := queue_new_ok (Wire Unit) 6#usize
  obtain ⟨u, hu⟩ := queue_new_ok (Event Unit) 6#usize
  unfold Http1.new
  rw [fits_ok]
  simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, hd, he, ht, hq, hu, connection.Rules.new,
    Machines.as_micros_eq]
  exact ⟨_, rfl, rfl, rfl⟩

abbrev E := Http1 Unit Unit Unit NoClock 1024#usize 270#usize 1#usize 6#usize 6#usize

/-- The ring of a new pipe of four octets. -/
def ringE : pipe.Ring 4#usize :=
  { octets := Array.repeat 4#usize 0#u8, start := 0#usize, held := 0#usize, writing := .Open }

/-- The pipe `Pipe::new` makes. -/
def pipeE : pipe.Pipe 4#usize := { rings := Array.make 2#usize [ringE, ringE], life := .Open }

theorem pipeE_new : pipe.Pipe.new 4#usize = ok pipeE := by
  simp [pipe.Pipe.new, pipe.Ring.new, pipeE, ringE]

theorem pull_fresh {s : E} (h : Fresh s) :
    Http1.give_above aRU aMU cBU hHU kKU NoClock.Insts.Fictionet_engine_http1Clock s =
      ok (none, s) := by
  simp [Http1.give_above, fictionet_core.queue.Queue.pop, h.user]

end Http1OverPipeAcceptance
