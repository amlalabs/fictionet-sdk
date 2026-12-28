import TcpLayer.Effect.Flight.New
import TcpProtoSpec.Endpoint
import FictionetCore.Groups.rtt_Interval
import FictionetLayerTcp.Groups.assemble_Runs
import FictionetLayerTcp.Groups.conn_Ends
import FictionetLayerTcp.Groups.assemble_Run

open Aeneas Aeneas.Std fictionet_layer_tcp

namespace TcpLayerAcceptance

deriving instance Inhabited for fictionet_core.rtt.Interval, fictionet_core.rtt.Estimate,
  fictionet_core.rtt.TcpConfig, fictionet_core.rtt.Tcp, fictionet_proto_tcp.segment.Network,
  conn.State, conn.Opened, conn.Isn, conn.Ends, conn.Bound, conn.Reset, ring.Ring, conn.Fin,
  conn.Sending, assemble.Run, assemble.Runs, conn.Receiving, conn.Scaling, conn.Stamps, conn.Sack, conn.Ecn,
  conn.Agreed, conn.Timers, congestion.Recovery,
  congestion.Repair, congestion.HyStart, congestion.Congestion, conn.Nagle, conn.KeepAlive, conn.Answered, conn.Idle, conn.Resend,
  conn.FirstHandoff, conn.Probe, conn.RetransLimits, conn.KarnRtt, conn.ReportSwitch, conn.CloseReport, conn.IcmpReport,
  conn.Reports, conn.ChallengeLimit, conn.EcnState, conn.PartialAck, conn.SynTimestampOffer, conn.Crossing,
  conn.FirstSynAck, conn.SendCold, conn.RecvCold, congestion.Algorithm, congestion.Cubic, conn.Cc,
  conn.Settings, conn.Incarnation, conn.ReopenState

private def emptyUserRow : conn.Conn Unit Unit where
  incarnation := default
  recovery_exit := none
  settings := default
  next_rtt_config := default
  orphaned := false
  owes := false
  changed := false
  now := 0#u64
  bound := default
  listener_port := none
  reset := default
  generation := 0#u64
  reports := default
  reopen := default
  sacked := default
  flight := TcpEffect.flightNew none
  send_buffer := default
  recv_buffer := default
  early := default

/-- A row in ESTABLISHED, no CLOSE. -/
def heldRow : conn.Conn Unit Unit :=
  { emptyUserRow with
    incarnation :=
      { (default : conn.Incarnation) with
        state := .Established,
        send := { (default : conn.Incarnation).send with fin := .None } } }

/-- A CLOSED row. -/
def closedRow : conn.Conn Unit Unit :=
  { emptyUserRow with
    incarnation :=
      { (default : conn.Incarnation) with
        state := .Closed,
        send := { (default : conn.Incarnation).send with fin := .None } } }

/-- A row in FIN-WAIT-1 after CLOSE. -/
def closingRow : conn.Conn Unit Unit :=
  { emptyUserRow with
    incarnation :=
      { (default : conn.Incarnation) with
        state := .FinWait1,
        send := { (default : conn.Incarnation).send with fin := .Queued } } }

/-- An active OPEN to the multicast group 224.0.0.1 (MUST-46's example
class) from 0.0.0.1, port 80. -/
def groupEnds : conn.Ends :=
  { network := .V4 1#u32 3758096385#u32, local_port := 1#u16, remote_port := 80#u16 }

def testAgreed : TcpProtoSpec.Agreed where
  sendMss := 536
  rcvShift := 0
  sndShift := 0
  tsOk := false

theorem no_refusals (net : TcpProtoSpec.Network) (a : TcpProtoSpec.Agreed) :
    TcpProtoSpec.RefusedOk (Message := Unit) net a [] := by
  intro pe h; simp [TcpProtoSpec.prefixes, TcpProtoSpec.prefixesAux] at h

end TcpLayerAcceptance
