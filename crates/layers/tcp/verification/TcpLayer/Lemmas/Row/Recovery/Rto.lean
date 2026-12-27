import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Row.Iw.Count
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.FastGate
import TcpLayer.Lemmas.Row.Recovery.R1
import TcpLayer.Lemmas.Row.Recovery.RetransOriginSyncSame
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickUnheldRetransmitShape

/-! # `RowRecovery` after a retransmission timeout (`RowRecovery.of_rto`)

Every retransmission timeout with data outstanding builds the new row's `RowRecovery` here,
from the old record and the backoff's host fields (`BackoffHostFields`). A new field that the
backoff fixes (for example from what `BackoffHostFields` says about the new row) is proved once,
in this theorem.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopRowRecovery

/-- **A retransmission timeout with data outstanding**, as `RowRecovery.backoff`, with the
resend owed after the backoff read from `BackoffHostFields` (`resend_none`: no `Lost` resend). -/
theorem RowRecovery.of_rto {Bf Rn : Type} {row0 row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {t : Nat} {now : U64} {es : List (Entry Msg)} (h : RowRecovery row inc)
    (fields : TcpLayerTopTimersTickRtoShape.BackoffHostFields row0 row' now)
    (four' : HasFourTuple row'.state → HasFourTuple row.state)
    (hout : earliestOutstanding inc.agreed inc.proto = some (UInt32.ofNat row.send.una.val))
    (hnxt : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat row.send.max.val)
    (iss : row'.send.iss = row.send.iss)
    (una : row'.send.una = row.send.una) (smax : row'.send.max = row.send.max)
    (flightLe : row.send.max.val - row.send.una.val ≤ 1073741826)
    (recover : row'.congestion.recover.val + 1 = row.send.max.val)
    (since : row'.retrans.retry_since = row.retrans.retry_since)
    (count : row'.retrans.retransmissions.val =
      min (retransmissionTimeouts inc.agreed (entries inc.log ++ [.timerExpired t])
        (UInt32.ofNat row.send.una.val)) U8.max)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ .timerExpired t :: es)
    (quiet : ∀ e ∈ es, Quiet e) (flight : row.send.una.val < row.send.max.val)
    (rewind : row'.send.next.val = row'.send.una.val)
    (timeout : row'.state = .SynSent → row'.congestion.recovery = .Timeout)
    (rtoEst : RtoEst row inc → RtoEst row' inc')
    (lastSend : LastSendLe row inc → LastSendLe row' inc')
    (origin : DeferredOriginRowInv row inc → DeferredOriginRowInv row' inc')
    (sinceFar : UnaSinceFar row → UnaSinceFar row')
    (timerStart : TimerStart row inc → TimerStart row' inc')
    (holdStart : HoldStart row inc → HoldStart row' inc')
    (flightCover : FlightCover row inc → FlightCover row' inc')
    (resent : ResentSync row inc → ResentSync row' inc')
    (fastGate : FastGate row inc → FastGate row' inc') (r1 : R1Row row' inc')
    (iwCount : TcpLayerTopRowIwCount.IwCount row inc → TcpLayerTopRowIwCount.IwCount row' inc')
    (ltCredit : TcpLayerTopRowIwCount.LtCredit row inc → TcpLayerTopRowIwCount.LtCredit row' inc') :
    RowRecovery row' inc' :=
  h.backoff four' hout hnxt iss una smax flightLe recover since count agreed log quiet flight rewind
    timeout rtoEst lastSend origin sinceFar timerStart holdStart flightCover resent fastGate (fun l => by
      rcases fields.resend_none with h0 | ⟨h0, -⟩ <;>
        exact absurd (h0.symm.trans l) (by nofun)) r1 iwCount ltCredit

#print axioms RowRecovery.of_rto

end TcpLayerTopRowRecovery
