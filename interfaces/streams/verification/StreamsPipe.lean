module
public import StreamsReach
@[expose] public section

/-! # The in-memory pipe keeps the stream promises

`interfaces/streams/src/pipe.rs` is a provider of both ends of one stream.
`pipe_keeps`: from the pipe `Pipe::new` makes, every state the calls of the
users at its two ends reach (`Streams.Reached`) has a log that delivers
both ways (`Machines.Streams.Keeps`): in order, nothing lost, nothing
twice, the end shown only after every octet was taken, nothing sent after a
CLOSE. `pipe_run`: a run in which end `A` sends three octets and end `B`
takes them. `broken_keeps_not`: a pipe whose RECEIVE frees nothing hands the
same octets twice and keeps no promise. -/

open Aeneas Aeneas.Std Result
open fictionet_interface_streams
open Machines.Streams

namespace Streams.Pipe

/-- The end of the stream an end of the pipe is. -/
def side : pipe.End → Side
  | .A => .a
  | .B => .b

/-- STATUS's answer says the direction toward this end ended. -/
def Ends (st : pipe.Status) : Prop := st.ending = .Ended

/-- The pipe's `InPlace`. -/
abbrev inPlace (N : Usize) := pipe.Pipe.Insts.Fictionet_interface_streamsInPlaceEndStatus N

/-- The pipe's `Calls`. -/
abbrev calls (N : Usize) := pipe.Pipe.Insts.Fictionet_interface_streamsCallsEndTupleTupleStatusError N

/-- The pipe keeps the stream promises in every state its users reach. -/
theorem pipe_keeps (N : Usize) (p₀ : pipe.Pipe N) (h : pipe.Pipe.new N = ok p₀) :
    Keeps (Reached (inPlace N) (calls N) side Ends p₀) := by
  sorry

/-- A run of a pipe of four octets: end `A` writes `GET` in the free room and
SENDs it, end `B` reads it and RECEIVEs it. -/
theorem pipe_run :
    ∃ p₀, pipe.Pipe.new 4#usize = ok p₀ ∧ ∃ p log,
      Reached (inPlace 4#usize) (calls 4#usize) side Ends p₀ p log ∧
      sent (atEnd .a log) = [71#u8, 69#u8, 84#u8] ∧
      received (atEnd .b log) = [71#u8, 69#u8, 84#u8] := by
  sorry

/-- A pipe whose RECEIVE frees nothing. -/
def brokenCalls (N : Usize) : Calls (pipe.Pipe N) pipe.End Unit Unit pipe.Status pipe.Error :=
  { calls N with
    call := fun p now s c => match c with
      | .Receive _ => ok (.Taken, p)
      | c => (calls N).call p now s c }

/-- It hands the same octets twice: it keeps no promise. -/
theorem broken_keeps_not (p₀ : pipe.Pipe 4#usize) (h : pipe.Pipe.new 4#usize = ok p₀) :
    ¬ Keeps (Reached (inPlace 4#usize) (brokenCalls 4#usize) side Ends p₀) := by
  sorry

end Streams.Pipe
