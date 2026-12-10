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
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Handshake.SynSent.Est.Arrive
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.Arrive.SynAckTextProcRowOk
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.Compose
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.Urg.ArriveSynSentSynAckUrgFinIn
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.Urg.LeafArriveOkSplit
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopDataGeneralProcRow
open TcpLayerTopHandshakeSynSentAgreedBase
open TcpLayerArrive (ok_inj ofNat32 le32_nat)
open TcpLayerAcceptable (lift_seq_spec ok_of_spec)
open TcpLayerTopHandshakeEstRxTrace (estBurst estTail)
open TcpLayerTopHandshakeSynSentEstKept (synAckInc synAckInc_proto synAckInc_agreed)
open TcpLayerTopHandshakeSynSentEstFacts (SynAckRowFacts)
open TcpLayerTopHandshakeSynSentEstFields (synAckSpecAgreed SynSentSnd)
open TcpLayerTopHandshakeSynSentCrossingArrive (crossingRx)
open TcpLayerTopDataGeneralGoReact (reactCall toHostLog_reactCalls)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentEstTextUrg

variable {cookieKey : Option TcpCookieKey}

open TcpLayerTopHandshakeSynSentEstArrive (SynSentFacts SynSentFactsOk SynAckReactOk congOf
  withSample synAckSample synAck_tsOkNow synAck_rttmOk recvOk_synAck_rttm)
open TcpLayerTopHandshakeSynSentEstTextArrive (SynWindowOk SynAckTextProcRowOk wire_bit
  localAddress_of_network peerSendMss_default)
open TcpLayerTopHandshakeSynSentEstTextCompose (SynSentSynAckLeafGuard SynAckLeafArriveOk
  urgTextLeaf urgZeroLeaf urgFinLeaf)

/-- `arrive_synSent_synAck_urgPast` as the arrival of a leaf inside
`urgPastLeaf`. -/
theorem urgPast_arriveOk_of [noCookie : NoCookieKey cookieKey] {P : Nat → arrive.Seg → Prop}
    (sub : ∀ win sg, P win sg → urgPastLeaf win sg)
    (facts : (SynSentFactsOk cookieKey)) (react : (SynAckReactOk cookieKey)) (synw : (SynWindowOk cookieKey))
    (procRow : (SynAckUrgProcRowOk cookieKey)) : (SynAckLeafArriveOk cookieKey) P := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  exact (fun rel target state sent quiet controls =>
    arrive_synSent_synAck_urgPast rel target state sent quiet
      (fun hb ha hn hd hdec => by
        obtain ⟨g1, g2, g3, g4, g5, g6⟩ := controls hb ha hn hd hdec
        exact ⟨g1, g2, g3, g4, g5, fun sg hsg => sub _ sg (g6 sg hsg)⟩)
      facts react synw procRow)

/-- The `<SYN,ACK>` with URG, text and no FIN. -/
theorem urgText_arriveOk [noCookie : NoCookieKey cookieKey] (facts : (SynSentFactsOk cookieKey)) (react : (SynAckReactOk cookieKey)) (synw : (SynWindowOk cookieKey))
    (procRow : (SynAckUrgProcRowOk cookieKey)) : (SynAckLeafArriveOk cookieKey) urgTextLeaf := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  exact (urgPast_arriveOk_of (fun _ _ h => ⟨h.1, Or.inl h.2.1⟩) facts react synw procRow)

/-- The `<SYN,ACK>` with URG, no text and no FIN. -/
theorem urgZero_arriveOk [noCookie : NoCookieKey cookieKey] (facts : (SynSentFactsOk cookieKey)) (react : (SynAckReactOk cookieKey)) (synw : (SynWindowOk cookieKey))
    (procRow : (SynAckUrgProcRowOk cookieKey)) : (SynAckLeafArriveOk cookieKey) urgZeroLeaf := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  exact (urgPast_arriveOk_of (fun _ _ h => ⟨h.1, Or.inl h.2.1⟩) facts react synw procRow)

/-- The `<SYN,ACK>` with URG and a FIN at or past the window: the FIN is not
taken. -/
theorem urgFinPast_arriveOk [noCookie : NoCookieKey cookieKey] (facts : (SynSentFactsOk cookieKey)) (react : (SynAckReactOk cookieKey))
    (synw : (SynWindowOk cookieKey)) (procRow : (SynAckUrgProcRowOk cookieKey)) :
    (SynAckLeafArriveOk cookieKey) (fun win sg => urgFinLeaf win sg ∧ win ≤ sg.text.val) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  exact (urgPast_arriveOk_of (P := fun win sg => urgFinLeaf win sg ∧ win ≤ sg.text.val)
    (fun _ _ h => ⟨h.1.1, Or.inr h.2⟩) facts react synw procRow)

/-- `arrive_synSent_synAck_urgFinIn` as the arrival of its leaf. -/
theorem urgFinIn_arriveOk [noCookie : NoCookieKey cookieKey] (facts : (SynSentFactsOk cookieKey)) (react : (SynAckReactOk cookieKey)) (synw : (SynWindowOk cookieKey))
    (procRow : (SynAckUrgProcRowOk cookieKey)) :
    (SynAckLeafArriveOk cookieKey) (fun win sg => urgFinLeaf win sg ∧ sg.text.val < win) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  exact (fun rel target state sent quiet controls =>
    arrive_synSent_synAck_urgFinIn rel target state sent quiet
      (fun hb ha hn hd hdec => by
        obtain ⟨g1, g2, g3, g4, g5, g6⟩ := controls hb ha hn hd hdec
        exact ⟨g1, g2, g3, g4, g5, fun sg hsg => by
          obtain ⟨⟨hu, hf⟩, hlt⟩ := g6 sg hsg
          exact ⟨hu, hf, hlt⟩⟩)
      facts react synw procRow)

/-- `SynAckTextArriveOk` with the leaves proved so far: only the URG and FIN
leaf remains an input. -/
theorem synAckTextArriveOk_of_urgFin [noCookie : NoCookieKey cookieKey] (facts : (SynSentFactsOk cookieKey)) (react : (SynAckReactOk cookieKey))
    (synw : (SynWindowOk cookieKey)) (procRow : (SynAckTextProcRowOk cookieKey)) (urgProcRow : (SynAckUrgProcRowOk cookieKey))
    (urgFin : (SynAckLeafArriveOk cookieKey) urgFinLeaf) :
    (TcpLayerTopHandshakeSynSentEstTextCompose.SynAckTextTakenOk cookieKey) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  exact (TcpLayerTopHandshakeSynSentEstTextCompose.synAckTextArriveOk_of facts react procRow
    (TcpLayerTopHandshakeSynSentEstTextCompose.finZero_arriveOk facts react synw procRow)
    (urgText_arriveOk facts react synw urgProcRow) (urgZero_arriveOk facts react synw urgProcRow)
    urgFin)

/-- `SynAckTextArriveOk` with the one leaf not yet proved as its input: URG and
a FIN inside the window (`text < win`, the row to CLOSE-WAIT). -/
theorem synAckTextArriveOk_of_urgFinIn [noCookie : NoCookieKey cookieKey] (facts : (SynSentFactsOk cookieKey)) (react : (SynAckReactOk cookieKey))
    (synw : (SynWindowOk cookieKey)) (procRow : (SynAckTextProcRowOk cookieKey)) (urgProcRow : (SynAckUrgProcRowOk cookieKey))
    (urgFinIn : (SynAckLeafArriveOk cookieKey) (fun win sg => urgFinLeaf win sg ∧ sg.text.val < win)) :
    (TcpLayerTopHandshakeSynSentEstTextCompose.SynAckTextTakenOk cookieKey) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  exact (synAckTextArriveOk_of_urgFin facts react synw procRow urgProcRow
    (leafArriveOk_split (Q := fun win sg => win ≤ sg.text.val)
      (urgFinPast_arriveOk facts react synw urgProcRow)
      (fun rel target state sent quiet controls =>
        urgFinIn rel target state sent quiet (fun hb ha hn hd hdec => by
          obtain ⟨g1, g2, g3, g4, g5, g6⟩ := controls hb ha hn hd hdec
          exact ⟨g1, g2, g3, g4, g5, fun sg hsg => by
            obtain ⟨hl, hq⟩ := g6 sg hsg
            exact ⟨hl, by omega⟩⟩))))

/-- `SynAckTextArriveOk` from the arrivals of all six leaves, the named inputs
`facts`, `react`, `synw`, `procRow` (no URG) and `urgProcRow` (URG). -/
theorem synAckTextArriveOk_of_leaves [noCookie : NoCookieKey cookieKey] (facts : (SynSentFactsOk cookieKey)) (react : (SynAckReactOk cookieKey))
    (synw : (SynWindowOk cookieKey)) (procRow : (SynAckTextProcRowOk cookieKey)) (urgProcRow : (SynAckUrgProcRowOk cookieKey)) :
    (TcpLayerTopHandshakeSynSentEstTextCompose.SynAckTextTakenOk cookieKey) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  exact (synAckTextArriveOk_of_urgFinIn facts react synw procRow urgProcRow
    (urgFinIn_arriveOk facts react synw urgProcRow))

end TcpLayerTopHandshakeSynSentEstTextUrg

#print axioms TcpLayerTopHandshakeSynSentEstTextUrg.urgPast_arriveOk_of
#print axioms TcpLayerTopHandshakeSynSentEstTextUrg.urgText_arriveOk
#print axioms TcpLayerTopHandshakeSynSentEstTextUrg.urgZero_arriveOk
#print axioms TcpLayerTopHandshakeSynSentEstTextUrg.urgFinPast_arriveOk
#print axioms TcpLayerTopHandshakeSynSentEstTextUrg.synAckTextArriveOk_of_urgFin
#print axioms TcpLayerTopHandshakeSynSentEstTextUrg.synAckTextArriveOk_of_urgFinIn
#print axioms TcpLayerTopHandshakeSynSentEstTextUrg.urgFinIn_arriveOk
#print axioms TcpLayerTopHandshakeSynSentEstTextUrg.synAckTextArriveOk_of_leaves
