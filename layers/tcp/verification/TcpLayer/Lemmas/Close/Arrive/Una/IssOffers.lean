import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Close.Arrive.Closing.LastAck.DecodeReceivedSegFacts
import TcpLayer.Lemmas.Data.General.Env.Trace.Syn
import TcpLayer.Lemmas.Scoreboard

/-! # The crossing SYN offers of a CLOSING or FIN-WAIT-1 row with SND.UNA = ISS

A simultaneous open (RFC 9293 section 3.5, figure 8) followed by CLOSE before
our SYN is acknowledged leaves a FIN-WAIT-1 row (CLOSE in SYN-RECEIVED, RFC
9293 section 3.10.4), and a peer FIN then a CLOSING row, with SND.UNA = ISS,
crossed initial SYNs and options not yet settled. There every SYN we sent
offered window scaling, and with timestamps agreed both SYNs offered them (RFC
7323 sections 2.2 and 3.2): `TcpLayerTopDataGeneralEnvTrace.CrossingOffers`.

`unaIssCrossingOffers_live` is exactly the `unaIssCrossingOffers` input of
`TcpLayerTopAssemblyDischarges.closeInputs_live` (and of
`tcp_meets_rfc_discharged`), read off the row match's `crossing_offers` field
at the arrival clock.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopCloseArriveUnaIssOffers

variable {M Bf Rn Rw Ow : Type}

/-- The `unaIssCrossingOffers` input of `TcpLayerTopAssemblyDischarges.closeInputs_live`. -/
theorem unaIssCrossingOffers_live {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} :
    ∀ {s : Tcp M Bf Rn Rw Ow} (now : U64) (row : conn.Conn Bf Rn)
      (L : List (CallsEv Msg)) (nm : Nat) (inc : Inc Msg),
      (row.state = .Closing ∨ row.state = .FinWait1) →
      row.send.una = row.send.iss →
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm
        { row with now := TcpLayerTopCloseArriveClosingLastAck.arrivalClock s now } inc →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers
        { row with now := TcpLayerTopCloseArriveClosingLastAck.arrivalClock s now }
        inc.agreed inc.proto := by
  intro s now row L nm inc state _ matched
  have four : HasFourTuple
      ({ row with now := TcpLayerTopCloseArriveClosingLastAck.arrivalClock s now } :
        conn.Conn Bf Rn).state := by
    show HasFourTuple row.state
    rcases state with h | h <;> rw [h] <;> trivial
  exact matched.crossing_offers four

end TcpLayerTopCloseArriveUnaIssOffers

#print axioms TcpLayerTopCloseArriveUnaIssOffers.unaIssCrossingOffers_live
