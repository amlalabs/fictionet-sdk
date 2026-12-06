import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerSackInv (boardOf RunsInv)

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynRecvGoOpen

/-- **M9, the kept FIN**: a SYN-RECEIVED row keeps no FIN ahead of RCV.NXT
(`RowReads.syn_recv_fresh`, `SynRecvCong.early_far`: `early_fin` is FAR, past every
receive edge). -/
theorem synRecv_noKept {B E : Type} {c : conn.Conn B E} {inc : Inc Msg}
    (reads : TcpLayerTopRowReads.RowReads c inc) (hst : c.state = .SynReceived) :
    ¬ TcpLayerArrive.KeptFin c := by
  rintro ⟨-, hi⟩
  have hfar : seq.FAR.val = 18446744073709551615 := by
    simp only [seq.FAR_eq, core.num.U64.MAX, UScalar.val]; decide
  have hb : c.incarnation.recv.edge.val < 18446744073709551616 := c.incarnation.recv.edge.hBounds
  have he : c.incarnation.recv_cold.early_fin = seq.FAR := (reads.syn_recv_fresh hst).early_far
  rw [he, hfar] at hi
  omega

#print axioms synRecv_noKept

end TcpLayerTopHandshakeSynRecvGoOpen
