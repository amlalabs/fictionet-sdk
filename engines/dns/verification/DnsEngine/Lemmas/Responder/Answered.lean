import DnsEngine.Lemmas.Responder.FrameDef

/-! # What one `answer` call did

`Answered … serves`: the call answered outcome `outcome` into `out'`, left
the server `server`, changed only the frame (`Frame`) and kept `out`'s
length, and `serves outcome out'` holds. The branch lemmas of `answer` state
their result in this form, so callers read it by field name. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResponderBare

variable {M Z R B O S X : Type}

/-- One `answer` call on `s`: its outcome, server and output, read by name. -/
structure Answered (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (on : responder.Transport) (query out : Slice U8) (ask : responder.Ask)
    (serves : responder.Outcome → Slice U8 → Prop) : Type where
  outcome : responder.Outcome
  server : responder.Server M Z R B O S X
  out' : Slice U8
  run : responder.resolve.Server.answer MI s on query out ask = ok (outcome, server, out')
  frame : Frame MI s server
  out_len : out'.length = out.length
  serves : serves outcome out'

end DnsResponderBare
