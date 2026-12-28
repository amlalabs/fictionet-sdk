import TcpProtoSpec.Endpoint.TimeoutClose

namespace TcpProtoSpec

variable {Message : Type}

/-! ## RFC 9293 §3.8.4: keep-alives -/

/- RFC 9293 §3.8.4, verbatim:

  3.8.4.  TCP Keep-Alives

     A TCP connection is said to be "idle" if for some long amount of time
     there have been no incoming segments received and there is no new or
     unacknowledged data to be sent.

     Implementers MAY include "keep-alives" in their TCP implementations
     (MAY-5), although this practice is not universally accepted.  Some
     TCP implementations, however, have included a keep-alive mechanism.
     To confirm that an idle connection is still active, these
     implementations send a probe segment designed to elicit a response
     from the TCP peer.  Such a segment generally contains SEG.SEQ =
     SND.NXT-1 and may or may not contain one garbage octet of data.  If
     keep-alives are included, the application MUST be able to turn them
     on or off for each TCP connection (MUST-24), and they MUST default to
     off (MUST-25).

     Keep-alive packets MUST only be sent when no sent data is
     outstanding, and no data or acknowledgment packets have been received
     for the connection within an interval (MUST-26).  This interval MUST
     be configurable (MUST-27) and MUST default to no less than two hours
     (MUST-28).

     It is extremely important to remember that ACK segments that contain
     no data are not reliably transmitted by TCP.  Consequently, if a
     keep-alive mechanism is implemented it MUST NOT interpret failure to
     respond to any specific probe as a dead connection (MUST-29).

     An implementation SHOULD send a keep-alive segment with no data
     (SHLD-12); however, it MAY be configurable to send a keep-alive
     segment containing one garbage octet (MAY-6), for compatibility with
     erroneous TCP implementations.
-/

/-- RFC 9293 §3.8.4: "If keep-alives are included, the application MUST be
able to turn them on or off for each TCP connection (MUST-24), and they
MUST default to off (MUST-25). Keep-alive packets MUST only be sent when no
sent data is outstanding, and no data or acknowledgment packets have been
received for the connection within an interval (MUST-26). This interval
MUST be configurable (MUST-27) and MUST default to no less than two hours
(MUST-28)." A keep-alive (`keepAliveForm`, which also requires SND.UNA =
SND.NXT) is sent only with keep-alives on, and no segment arrived within the
interval in force. -/
def KeepAliveOk (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry Message)) : Prop :=
  ∀ pe ∈ prefixes tr, match pe.2 with
    | .sent x _ =>
      let p := proj pe.1
      keepAliveForm (sndState a p) x.seg = true → isWindowProbe a pe.1 x.seg = false →
        (keepAliveNow cfg pe.1).1 = true ∧
        (∀ r, ((rxs p).filter (fun r => r.d.action == .process)).getLast? = some r →
          r.t + (keepAliveNow cfg pe.1).2 ≤ x.t) ∧
        (∀ tk, lastKeepAliveTime a pe.1 = some tk →
          (tk : Rat) + (rtoAfter cfg.rto a pe.1).rto ≤ (x.t : Rat))
    | _ => True

end TcpProtoSpec
