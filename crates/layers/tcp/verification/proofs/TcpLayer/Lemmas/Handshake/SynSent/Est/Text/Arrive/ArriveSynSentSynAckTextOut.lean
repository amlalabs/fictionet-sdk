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
import TcpLayer.Lemmas.Data.PhaseSelect.Plus
import TcpLayer.Lemmas.Handshake.SynSent.Est.Arrive
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.Arrive.ArriveSynSentSynAckPast
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.Arrive.SynAckTextProcRowOk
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
open TcpLayerArrive (ok_inj)
open TcpLayerAcceptable (lift_seq_spec ok_of_spec)
open TcpLayerTopHandshakeEstRxTrace (estBurst estTail)
open TcpLayerTopHandshakeSynSentEstKept (synAckInc)
open TcpLayerTopHandshakeSynSentEstFacts (SynAckRowFacts)
open TcpLayerTopHandshakeSynSentEstFields (synAckSpecAgreed SynSentSnd)
open TcpLayerTopHandshakeSynSentCrossingArrive (crossingRx)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentEstTextArrive

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerTopHandshakeSynSentEstArrive (SynSentFacts SynSentFactsOk SynAckReactOk congOf
  withSample synAckSample synAck_tsOkNow synAck_rttmOk recvOk_synAck_rttm)

variable {M Bf Rn Rw Ow : Type}

/-- A quiet SYN-SENT row whose SYN was sent takes a `<SYN,ACK>` that
acknowledges it and carries text, no URG, and no FIN or a FIN at or past the
window our SYN offered (the FIN is then outside it and not taken) (RFC 9293 section
3.10.7.3, first, second and fourth checks, then section 3.10.7.4, seventh
check): the row moves to ESTABLISHED with the text queued and no reply, and
the record's log takes the processed arrival and its reactions. `facts`,
`react`, `synw` and `procRow` are the named inputs. -/
theorem arrive_synSent_synAck_textOut
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} {at_ : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (H : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (target : TargetsRow mem s b at_ row hasFin)
    (state : row.state = .SynSent) (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now ∧
      row.timers.wake < seq.FAR))
    (controls : ∀ {proto dg src dst net bytes decoded},
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      SynSentSynAckTextOutGuard mem ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) row
        decoded bytes (min ((bufLaw laws).view row.recv_buffer.storage).length 65535))
    (facts : (SynSentFactsOk cookieKey deviceMtu)) (react : (SynAckReactOk cookieKey deviceMtu)) (synw : (SynWindowOk cookieKey deviceMtu))
    (procRow : (SynAckTextProcRowOk cookieKey deviceMtu)) :
    TcpLayerTopRowsInvPlusArriveSynSent.TakenArriveOblPlus mem laws config key cookieKey deviceMtu s l h now b :=
  arrive_synSent_synAck_past H target state sent quiet
    (fun hb ha hn hd hdec => by
      obtain ⟨g1, g2, g3, g4, g5, g6⟩ := controls hb ha hn hd hdec
      exact ⟨g1, g2, g3, g4, g5, fun sg hsg => by
        obtain ⟨u, f, t⟩ := g6 sg hsg
        exact ⟨u, f, Or.inl t⟩⟩)
    facts react synw procRow

#print axioms arrive_synSent_synAck_textOut

end TcpLayerTopHandshakeSynSentEstTextArrive
