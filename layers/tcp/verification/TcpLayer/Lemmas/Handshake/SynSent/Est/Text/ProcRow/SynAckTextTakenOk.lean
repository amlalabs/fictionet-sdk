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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.Reads
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Handshake.EstRxTrace.AnyAbortCallEstBurst
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base
import TcpLayer.Lemmas.Handshake.SynSent.Est.Arrive
import TcpLayer.Lemmas.Handshake.SynSent.Est.Kept
import TcpLayer.Lemmas.Handshake.SynSent.Est.ProcRow.OfferWindowRoom
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.Arrive.SynAckTextProcRowOk
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.Compose
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.ProcRow.SynAckTextProcRowOk
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.SynAckOfferedReady
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.Urg.ArriveSynSentSynAckUrgFinIn
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.Urg.SynAckTextArriveOkOfLeaves
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopFrame
open TcpLayerTopDataGeneralProcRow
open TcpLayerTopHandshakeSynSentAgreedBase (NoProc)
open TcpLayerTopHandshakeEstRxTrace (estBurst estTail)
open TcpLayerTopHandshakeSynSentEstKept (synAckInc)
open TcpLayerArrive (bind_ok_inv ok_inj)
open TcpLayerTopHandshakeSynSentEstText (TextShape note_urgent_early_fin)
open TcpLayerTopCloseArriveSpec (keepAliveVal userTimeoutVal)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentEstTextProcRow

variable {cookieKey : Option TcpCookieKey}

/-! ## The two named inputs -/

/-- `SynAckTextProcRowOk`: the record without an urgent report, the reactions
after the arrival. -/
theorem synAckTextProcRowOk [noCookie : NoCookieKey cookieKey] : (TcpLayerTopHandshakeSynSentEstTextArrive.SynAckTextProcRowOk cookieKey) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  intro M Bf Rn Rw Ow mem laws config key s s' cs l at_ row after init inc clock a' x m rtt cg mss
    ws sack seg bytes shift ack rep dataRtt hR hRows hNB hslot hcs hm hsack hst far hhold hclock ackSet
    lifted good echoOk accepts noRst synSet room hshift hlt hfit hrun htextual hdata hobs hnp staleOffer handedOff htr hmatch'
  exact synAck_text_procRowOk hR hRows hNB hslot hcs hm hsack hst far hhold hclock ackSet lifted good
    echoOk accepts noRst synSet room hshift hlt hfit hrun htextual hdata hobs hnp htr
    (fun n hn => by
      rw [TcpLayerTopDataGeneralGoReact.toHostLog_reactCalls] at hn
      exact TcpLayerTopHandshakeSynSentEstProcRow.names_map_conn _ _ _ _ hn)
    hmatch'

#print axioms synAckTextProcRowOk

/-- `SynAckUrgProcRowOk`: the record with the urgent report `urg` the run
queued, the reactions then the report after the arrival. -/
theorem synAckUrgProcRowOk [noCookie : NoCookieKey cookieKey] : (TcpLayerTopHandshakeSynSentEstTextUrg.SynAckUrgProcRowOk cookieKey) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  intro M Bf Rn Rw Ow mem laws config key s s' cs l at_ row after init inc clock a' x m rtt cg mss
    ws sack seg bytes shift ack rep dataRtt urg hR hRows hNB hslot hcs hm hsack hst far hhold hclock ackSet
    lifted good echoOk accepts noRst synSet room hshift hlt hfit hrun htextual _hrepNone _hrepSome hdata
    hobs hnp staleOffer handedOff htr hmatch'
  exact synAck_text_procRowOk hR hRows hNB hslot hcs hm hsack hst far hhold hclock ackSet lifted good
    echoOk accepts noRst synSet room hshift hlt hfit hrun htextual hdata hobs hnp htr
    (fun n hn => by
      rw [TcpLayerTopHandshakeSynSentEstTextUrg.toHostLog_synAckUrgRest] at hn
      exact TcpLayerTopHandshakeSynSentEstProcRow.names_map_conn _ _ _ _ hn)
    hmatch'

#print axioms synAckUrgProcRowOk

/-- `SynAckTextArriveOk` from the shared SYN-SENT facts and reactions: every
leaf of the `<SYN,ACK>` with URG, text or FIN
(`TcpLayerTopHandshakeSynSentEstTextUrg.synAckTextArriveOk_of_leaves`), with
the window of our SYN (`synWindowOk`) and the two `ProcRowOk` inputs above. -/
theorem synAckTextTakenOk [noCookie : NoCookieKey cookieKey] (facts : (TcpLayerTopHandshakeSynSentEstArrive.SynSentFactsOk cookieKey))
    (react : (TcpLayerTopHandshakeSynSentEstArrive.SynAckReactOk cookieKey)) :
    (TcpLayerTopHandshakeSynSentEstTextCompose.SynAckTextTakenOk cookieKey) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  exact (TcpLayerTopHandshakeSynSentEstTextUrg.synAckTextArriveOk_of_leaves facts react
    TcpLayerTopHandshakeSynSentEstTextArrive.synWindowOk synAckTextProcRowOk synAckUrgProcRowOk)

#print axioms synAckTextTakenOk
end TcpLayerTopHandshakeSynSentEstTextProcRow
