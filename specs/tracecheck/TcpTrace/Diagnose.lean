import TcpTrace.Relation

namespace TcpTrace
open TcpProtoSpec

inductive Failure where
  | decode (e : DecodeError)
  | encoding
  | ports
  | handshake
  | sequence
  | acknowledgment
  | options
  | unfinished
deriving DecidableEq, Repr

/-- Report the first undecodable segment. For decoded segments, report
every failing clause with a zero-based packet index. -/
def runFailures (c : Capture) : Nat → History → List Packet → List (Nat × Failure)
  | i, h, [] => if Finished h then [] else [(i, .unfinished)]
  | i, h, p :: rest =>
    let b := p.segmentBytes c.net
    match decodeFinite c.net b with
    | .error e => [(i, .decode e)]
    | .ok s =>
      let fromClient := s.header.srcPort == c.clientPort
      let clauses := [
        (Failure.encoding, decide (Encodes c.net s b)),
        (.ports, decide (PortsOk c fromClient s)),
        (.handshake, decide (HandshakeOk h fromClient s)),
        (.sequence, decide (SequenceOk h fromClient s)),
        (.acknowledgment, decide (AckOk h fromClient s)),
        (.options, decide (OptionsOk h fromClient s))]
      clauses.filterMap (fun (clause, ok) => if ok then none else some (i, clause)) ++
        runFailures c (i + 1) (h.record fromClient b s) rest

def failures (c : Capture) : List (Nat × Failure) := runFailures c 0 {} c.packets

end TcpTrace
