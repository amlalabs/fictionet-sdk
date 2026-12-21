import FictionetLayerTcp
import TcpLayer.Effect.Arrive.SampleFromAck

/-! # A congestion state changed only by HyStart++ (`HyStartOnly`)

An ACK's RTT sample runs HyStart++ (RFC 9406 section 4.2) on the congestion
state before the ACK grows cwnd: the round may end, and after `CSS_ROUNDS`
rounds of Conservative Slow Start ssthresh becomes cwnd. Nothing else
changes. `HyStartOnly c d` says `d` is `c` with at most ssthresh and the
HyStart++ state changed; the projections of every other field are those of
`c` by `rfl` (`congrArg (·.recovery) h`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerCongestionHyStartOnly

/-- `d` is `c` but for ssthresh and HyStart++'s state. -/
abbrev HyStartOnly (c d : congestion.Congestion) : Prop :=
  d = { c with ssthresh := d.ssthresh, hystart := d.hystart }

theorem HyStartOnly.refl (c : congestion.Congestion) : HyStartOnly c c := rfl

theorem HyStartOnly.of_eq {c d : congestion.Congestion} (h : d = c) : HyStartOnly c d := by
  subst h; rfl

theorem HyStartOnly.trans {c d e : congestion.Congestion} (h1 : HyStartOnly c d)
    (h2 : HyStartOnly d e) : HyStartOnly c e := by
  unfold HyStartOnly at *
  calc e = { d with ssthresh := e.ssthresh, hystart := e.hystart } := h2
    _ = { c with ssthresh := e.ssthresh, hystart := e.hystart } := by rw [h1]

/-- HyStart++'s round changes only ssthresh and its state. -/
theorem hyRound (c : congestion.Congestion) (ack next : U64) :
    HyStartOnly c (TcpEffect.Congestion.hyRound c ack next) :=
  TcpEffect.Congestion.hyRound_frame c ack next

/-- An RTT sample changes only HyStart++'s state. -/
theorem hySampled (c : congestion.Congestion) (rtt : U64) :
    HyStartOnly c (TcpEffect.Congestion.hySampled c rtt) := by
  unfold HyStartOnly
  rw [TcpEffect.Congestion.hySampled_frame]

/-- HyStart++'s round and the ACK's sample change only ssthresh and its state. -/
theorem hyAcked (c : congestion.Congestion) (ack next : U64) (pass : Bool) (r : Option U64) :
    HyStartOnly c (TcpEffect.hyAcked c ack next pass r) :=
  (TcpEffect.hyAcked_frame c ack next pass r).1

end TcpLayerCongestionHyStartOnly
