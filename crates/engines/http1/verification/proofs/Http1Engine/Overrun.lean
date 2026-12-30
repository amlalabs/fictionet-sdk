import Http1Engine.TimeoutSpec

/-! # What was reserved is enough

The engine makes room before it acts and has no way to undo an event or
a write that finds none. It reports such a failure in `overrun`. A caller
that offers a command or a stream event without room gets it back, so a
run needs no premise about room. What the engine cannot refuse is the
content of what the caller gives it. -/

open Aeneas Aeneas.Std Result fictionet_engine_http1

set_option autoImplicit false

namespace Http1Timeout

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}

/-- A received range keeps to the sizes agreed in the configuration, and
all the octets it announces can be read. -/
def Agreed (storage : core.convert.AsRef B (Slice U8)) (cfg : Config) :
    fictionet_interface_byte_stream.Event B → Prop
  | .Data span => ∃ bytes backing,
      fictionet_core.byte_stream.octets.Octets.bytes storage span = ok bytes ∧
      fictionet_core.byte_stream.octets.Octets.len storage span = ok bytes.len ∧
      fictionet_core.byte_stream.octets.Octets.backing_len storage span = ok backing ∧
      bytes.len ≤ cfg.stream_segment ∧ backing ≤ cfg.stream_backing
  | _ => True

/-- Every engine the constructor makes, after every sequence of public
calls, refused ones included, in which the stream's ranges are as agreed. -/
def NeverOverruns (calls : Calls (Http1 B H K C HEAD LINES PENDING USER WIRE) B H K C) : Prop :=
  ∀ cfg opened turns s, Run calls cfg opened turns s →
    (∀ before t ev, (before, .below t ev) ∈ turns → Agreed calls.storage cfg ev) →
    s.overrun = false

end Http1Timeout
