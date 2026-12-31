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
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Classes.ClassAEcn
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Classes.ClassBAdvOut
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Classes.ClassFCong
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Classes.NonadvFinKept
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Step
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.BurstLists
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Data.General.Go.Adv.React.AdvSettle
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.RttInputs.RttInputsCore
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.IdleExpiry
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralOpenBranch
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep)
open TcpLayerTopDataGeneralGoAdvReact (AdvReactionOk burstEs advRest)
open TcpLayerTopDataGeneralGoRttInputs (sampOf rttOf)
open TcpLayerTopDataGeneralGoSameAckFields (eceCut)
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArriveClosingGoClasses

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section Classes

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState}
  {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
  {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
  {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
  {ack : U64} {tv : U32}

set_option hygiene false in
local notation "CTX" => Ctx mem laws config key cookieKey deviceMtu s s' cs l h now at_ c c2 c' init inc rs net bts arv
  m sg bytes netR decoded sack sack_len ce ack tv

set_option hygiene false in
local notation "OUT" => Out mem laws (config.places (slotRecordId at_ c)) key cookieKey deviceMtu s' l at_ c c' inc net bts arv m sg ack tv

set_option hygiene false in
local notation "X" => xOf (runsLaw laws) c bts arv sg ack tv

set_option hygiene false in
local notation "NM" => slotRecordId at_ c

open TcpLayerTopDataGeneralGoReact (lossSuffix lossSuffix_reaction lossSuffix_nortt) in
/-- **Class E3 at a third duplicate ACK**: no RTT sample, no congestion record or window cut in
the receive's own reactions, and the loss reaction `lossSuffix` after them
(`classE3_third_step`), assembled by `out_of_parts` with the reaction of an ACK of nothing new
(`nonadv_reaction`), `classE3_third_cong` and `classE3_third_ecn`. -/
theorem classE3_third_out (H : CTX) (hE3 : ClassE3 c c2 sg ack) (hT : Third c sg ack)
    (hretx : RetxArmed c' s'.clock) :
    ∃ optCong emit rr, OUT (rttOf (runsLaw laws) c sg.stamps ack tv) optCong emit rr :=
  ⟨_, _, _, out_of_parts H hE3.1 hretx none false (lossSuffix c c2 c.now.val (ecnOn c))
    (lossSuffix_reaction c c2 c.now.val (ecnOn c)) (lossSuffix_nortt c c2 c.now.val (ecnOn c))
    (fun _ _ h => by
      obtain ⟨seg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
        (by rw [← H.bts_eq]; exact H.recv) H.rep
      obtain ⟨ack', lift, una, -⟩ :=
        TcpLayerTopCloseArriveClosingGoStep.close_go_una_agreed (bufLaw laws) (runsLaw laws)
          H.env H.st (ctx_recv_fin H) seg H.rst H.syn H.ackf (ctx_verd H) H.go H.run
      rw [H.lift] at lift
      obtain rfl := TcpLayerArrive.ok_inj lift
      rw [una, ite_eq_right (by rw [classE3_ack_una H hE3]; exact Nat.lt_irrefl _)]
      exact TcpLayerTopDataGeneralGoReact.lossSuffix_loss_una c c2 _ _ h)
    (fun _ => TcpLayerTopCloseArrivePeerFinResidual.burst_single (Or.inl ⟨rfl, by
      cases ecnOn c <;> exact Nat.le_refl _⟩))
    (classE3_third_step H hE3 hT) (fun _ _ _ _ => ⟨none, ecnOn c, rfl⟩)
    (nonadv_reaction H hE3.1 (Nat.le_of_eq (congrArg UScalar.val hT.1))) (classE3_third_cong H hE3 hT)
    (fun _ => classE3_third_ecn H hE3 hT)
    (by
      by_cases hcut : eceCut c sg
      · exact sc_rx_cut_loss H hE3.1 (Nat.le_of_eq (congrArg UScalar.val hT.1)) hcut _
      · exact sc_rx_noCut H hE3.1 hcut _)
    (loss_es_closed H _ _)⟩

open TcpLayerTopDataGeneralGoReact (lossSuffix lossSuffix_reaction lossSuffix_nortt) in
/-- **Class E3 at a SACK entry** on an ACK of nothing new that is no third duplicate ACK (RFC 6675
section 5): as `classE3_third_out`, with the entry's loss reaction (`classE3_sack_step`,
`classE3_sack_cong`, `classE3_sack_ecn`) and the SACK arguments of the run (`hsack`). -/
theorem classE3_sack_out (H : CTX) (hE3 : ClassE3 c c2 sg ack) (hT : ¬ Third c sg ack)
    (hsack : SackArg c decoded sack sack_len) (hretx : RetxArmed c' s'.clock) :
    ∃ optCong emit rr, OUT (rttOf (runsLaw laws) c sg.stamps ack tv) optCong emit rr :=
  ⟨_, _, _, out_of_parts H hE3.1 hretx none false (lossSuffix c c2 c.now.val (ecnOn c))
    (lossSuffix_reaction c c2 c.now.val (ecnOn c)) (lossSuffix_nortt c c2 c.now.val (ecnOn c))
    (fun _ _ h => by
      obtain ⟨seg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
        (by rw [← H.bts_eq]; exact H.recv) H.rep
      obtain ⟨ack', lift, una, -⟩ :=
        TcpLayerTopCloseArriveClosingGoStep.close_go_una_agreed (bufLaw laws) (runsLaw laws)
          H.env H.st (ctx_recv_fin H) seg H.rst H.syn H.ackf (ctx_verd H) H.go H.run
      rw [H.lift] at lift
      obtain rfl := TcpLayerArrive.ok_inj lift
      rw [una, ite_eq_right (by rw [classE3_ack_una H hE3]; exact Nat.lt_irrefl _)]
      exact TcpLayerTopDataGeneralGoReact.lossSuffix_loss_una c c2 _ _ h)
    (fun _ => TcpLayerTopCloseArrivePeerFinResidual.burst_single (Or.inl ⟨rfl, by
      cases ecnOn c <;> exact Nat.le_refl _⟩))
    (classE3_sack_step H hE3 hT hsack) (fun _ _ _ _ => ⟨none, ecnOn c, rfl⟩)
    (nonadv_reaction H hE3.1 (Nat.le_of_eq (congrArg UScalar.val (classE3_ack_una H hE3))))
    (classE3_sack_cong H hE3 hT) (fun _ => classE3_sack_ecn H hE3 hT)
    (by
      by_cases hcut : eceCut c sg
      · exact sc_rx_cut_loss H hE3.1
          (Nat.le_of_eq (congrArg UScalar.val (classE3_ack_una H hE3))) hcut _
      · exact sc_rx_noCut H hE3.1 hcut _)
    (loss_es_closed H _ _)⟩

#print axioms classE3_sack_out

end Classes
end TcpLayerTopCloseArriveClosingGoClasses
