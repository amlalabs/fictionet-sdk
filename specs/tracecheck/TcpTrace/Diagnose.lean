import TcpTrace.Fast

namespace TcpTrace
open TcpProtoSpec

inductive Failure where
  | decode (e : DecodeError)
  | encoding
  | ports
  /-- An <RST>: `HandshakeOk` admits none (graceful closes only). -/
  | reset
  | handshake
  /-- Not at SND.NXT (a retransmission, or a segment the network reordered
  before the tap): the checker's in-order scope clause of `SequenceOk`. -/
  | inOrder
  /-- `SendSequenceOk`, the protocol spec's own clause. -/
  | sequence
  | acknowledgment
  | options
  | unfinished
deriving DecidableEq, Repr

/-- Report the first undecodable segment. For decoded segments, report
every failing clause with a zero-based packet index. The clauses are decided
with the kept values of `TcpTrace.Fast`, equal to the ones `Conforms` reads
(`seqFast_iff`, `segmentOkFast_iff`). -/
def runFailures (c : Capture) : Nat → History → Side → Side → List Packet → List (Nat × Failure)
  | i, h, _, _, [] => if Finished h then [] else [(i, .unfinished)]
  | i, h, xc, xs, p :: rest =>
    let b := p.segmentBytes c.net
    match decodeFinite c.net b with
    | .error e => [(i, .decode e)]
    | .ok s =>
      let fromClient := s.header.srcPort == c.clientPort
      let (own, peer) := sidesFor fromClient xc xs
      let st := own.snd
      let clauses := [
        (Failure.encoding, decide (Encodes c.net s b)),
        (.ports, decide (PortsOk c fromClient s)),
        (.reset, !s.header.flags.rst),
        (.handshake, s.header.flags.rst || decide (HandshakeOk h fromClient s)),
        (.inOrder, decide (InOrder st s)),
        (.sequence, decide (SendFast st own.segs own.fin s)),
        (.acknowledgment, decide (AckFast h peer.snd s)),
        (.options, decide (OptionsOk h fromClient s))]
      clauses.filterMap (fun (clause, ok) => if ok then none else some (i, clause)) ++
        runFailures c (i + 1) (h.record fromClient b s)
          (if fromClient then xc.record b s else xc)
          (if fromClient then xs else xs.record b s) rest

def failures (c : Capture) : List (Nat × Failure) :=
  runFailures c 0 {} Side.init Side.init c.packets

end TcpTrace
