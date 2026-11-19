import TcpTrace.Fast

namespace TcpTrace
open TcpProtoSpec

inductive Failure where
  | decode (e : DecodeError)
  /-- A segment of an end on the tapped host is not its `Encodes` encoding. -/
  | encoding
  | ports
  | handshake
  /-- `SequenceOk`: for an end on the tapped host, `SendSequenceOk` and
  `SendRules`' ISS and SND.NXT bounds; for a remote end, `ConsistentOk`. -/
  | sequence
  | acknowledgment
  | options
  /-- An <RST> that is neither an abort (`AbortOk`) nor, from a remote end,
  the reply `RstFormOk` prescribes (`ReplyResetOk`). -/
  | reset
  /-- After the reset that ended the run, a segment other than a remote end's
  <RST> that `ResetOk` admits. -/
  | afterReset
  | unfinished
deriving DecidableEq, Repr

/-- The segments after the reset that ended the run (`TrailOk`). -/
def trailFailures (c : Capture) (h : History) (xc xs : Side) :
    Nat → List Packet → List (Nat × Failure)
  | _, [] => []
  | i, p :: rest =>
    let b := p.segmentBytes c.net
    match decodeFinite c.net b with
    | .error e => [(i, .decode e)]
    | .ok s =>
      let fromClient := s.header.srcPort == c.clientPort
      let (own, peer) := sidesFor fromClient xc xs
      let ok := decide (c.role fromClient = .peer) && s.header.flags.rst &&
        decide (ResetOkFast c h own peer b s)
      (if ok then [] else [(i, .afterReset)]) ++ trailFailures c h xc xs (i + 1) rest

/-- Report the first undecodable segment. For decoded segments, report
every failing clause with a zero-based packet index. The clauses are decided
with the kept values of `TcpTrace.Fast`, equal to the ones `Conforms` reads
(`seqFast_iff`, `segmentOkFast_iff`, `resetOkFast_iff`). -/
def runFailures (c : Capture) : Nat → History → Side → Side → List Packet → List (Nat × Failure)
  | i, h, _, _, [] => if Finished h then [] else [(i, .unfinished)]
  | i, h, xc, xs, p :: rest =>
    let b := p.segmentBytes c.net
    match decodeFinite c.net b with
    | .error e => [(i, .decode e)]
    | .ok s =>
      let fromClient := s.header.srcPort == c.clientPort
      let role := c.role fromClient
      let (own, peer) := sidesFor fromClient xc xs
      let report := fun (clauses : List (Failure × Bool)) =>
        clauses.filterMap (fun (clause, ok) => if ok then none else some (i, clause))
      if s.header.flags.rst then
        report [
          (Failure.encoding, decide (WireOk role c.net s b)),
          (.ports, decide (PortsOk c fromClient s)),
          (.acknowledgment, decide (AckFast h peer.snd s)),
          (.options, decide (OptionsOk h fromClient s)),
          (.reset, decide (AbortFast role h fromClient own peer s ∨
            (role = .peer ∧ ReplyResetOk h fromClient s)))] ++
          trailFailures c h xc xs (i + 1) rest
      else
        report [
          (Failure.encoding, decide (WireOk role c.net s b)),
          (.ports, decide (PortsOk c fromClient s)),
          (.handshake, decide (HandshakeOk role h fromClient s)),
          (.sequence, decide (SeqFast role own.snd own.segs own.fin s)),
          (.acknowledgment, decide (AckFast h peer.snd s)),
          (.options, decide (OptionsOk h fromClient s))] ++
          runFailures c (i + 1) (h.record fromClient b s)
            (if fromClient then xc.record b s else xc)
            (if fromClient then xs else xs.record b s) rest

def failures (c : Capture) : List (Nat × Failure) :=
  runFailures c 0 {} Side.init Side.init c.packets

end TcpTrace
