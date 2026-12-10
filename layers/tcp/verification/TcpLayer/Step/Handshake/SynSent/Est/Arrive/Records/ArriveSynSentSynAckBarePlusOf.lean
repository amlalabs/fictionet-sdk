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
import TcpLayer.Lemmas.Arrive.Over
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Handshake.SynSent.Est.Arrive
import TcpLayer.Lemmas.Handshake.SynSent.Est.Arrive.Records.ArriveSynSentSynAckBareOf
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
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentEstArriveRecords

variable {cookieKey : Option TcpCookieKey}

open TcpLayerTopDataHostBurst TcpLayerTopDataGeneralProcEvs TcpLayerTopDataRelOnTime

variable {M Bf Rn Rw Ow : Type}

/-- The same over the carried relation: every state the arrival relates is reached by
a records step from the witness, whose records carry to it. -/
theorem arriveOblPlus_of_records_at
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    (H : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key cookieKey s l h)
    (step : ∀ cs,
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
      RowsInv mem laws config key cookieKey s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
      TcpLayerTopRowsInvPlus.RecordsInv laws s cs →
      TcpLayerTopRowsInvPlus.ArriveOblRecords mem laws config key cookieKey s cs l h now b)
    [noCookie : NoCookieKey cookieKey] :
    TcpLayerTopRowsInvPlus.ArriveOblPlus mem laws config key cookieKey s l h now b := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  obtain ⟨cs, reads, rows, notBefore, due, records⟩ := H.witness_records
  exact TcpLayerTopArriveOver.ArriveOblOver.mono
    (fun _ _ _ hr => TcpLayerTopRowsInvPlus.TcpTopInvPlus.of_step hr.1 hr.2 records)
    (step cs reads rows notBefore due records)

#print axioms arriveOblPlus_of_records_at

end TcpLayerTopHandshakeSynSentEstArriveRecords

namespace TcpLayerTopHandshakeSynSentEstArrive

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type}

/-- **The bare `<SYN,ACK>` arrival, carried.** `arrive_synSent_synAck_bare_records_of` at
the carried relation's witness, its records step carrying the relation. -/
theorem arrive_synSent_synAck_bare_plus_of
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} {at_ : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (H : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key cookieKey s l h)
    (target : TargetsRow mem s b at_ row hasFin)
    (state : row.state = .SynSent) (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now ∧
      row.timers.wake < seq.FAR))
    (controls : ∀ {proto dg src dst net bytes decoded},
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      SynSentSynAckBareGuard mem ((tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now) row decoded bytes)
    (R : conn.Conn Bf Rn → Inc Msg → Prop)
    (Rbump : ∀ {r : conn.Conn Bf Rn} {inc : Inc Msg} (t : U64), r.now.val ≤ t.val → R r inc →
      R { r with now := t } inc)
    (facts : SynSentFactsAt mem laws config key cookieKey R) (react : SynAckBareReact mem laws config key cookieKey R)
    [noCookie : NoCookieKey cookieKey] :
    TcpLayerTopRowsInvPlus.ArriveOblPlus mem laws config key cookieKey s l h now b := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  exact (TcpLayerTopHandshakeSynSentEstArriveRecords.arriveOblPlus_of_records_at H
    fun _ reads rows notBefore due records =>
      arrive_synSent_synAck_bare_records_of H.toRel reads rows notBefore due records target state
        sent quiet controls R Rbump facts react)

#print axioms arrive_synSent_synAck_bare_plus_of

end TcpLayerTopHandshakeSynSentEstArrive
