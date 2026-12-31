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
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Entry
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.Pin
import TcpLayer.Lemmas.Data.Arrive.OtherGo.EceCut.EstAdvCutReactionOk
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.TailAckKeepOfGeometry
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Entry.SameAckEntryFacts
import TcpLayer.Lemmas.Data.General.Go.Adv.React.ProcOutOfAdv
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.RttInputs.RttInputsCore
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.ReducedWindowCut
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

/-! # `AdvReactionOk` of every advancing ACK at the pinned witnesses (`TcpLayerTopAdvReactionPinned`)

On any open-data, CLOSING or LAST-ACK row past our SYN (`OpenEnv`, ISS < SND.UNA), an ACK above
SND.UNA meets `AdvReactionOk` at the burst the peer-`<FIN>` leaves pin (`pinCong`, `pinCwndRed`),
for the decision of any CE mark and queue:

* the SACK entry (`advEntered`, RFC 6675 section 5): the pre-entry record `exitCong`, no
  `cwndReduced` (`adv_entry_reaction_ok_any`);
* fast recovery without the entry (RFC 6582 section 3.2): `adv_fast_reaction_ok_any` (an
  ECN-Echo is no cut there, `not_eceCut_of_fast`);
* the ECN-Echo cut (RFC 3168 section 6.1.2): `adv_cut_reaction_ok_any`, with `cwndReduced`,
  the log not in LAST-ACK after the receive (`hlast`, the caller's);
* otherwise the ACK check's record, Reno or CUBIC (`adv_open_reaction_ok_any`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoAdvReact (AdvReactionOk)
open TcpLayerTopDataGeneralGoRttInputs (sampOf rttOf)
open TcpLayerTopDataGeneralGoSameAckFields (eceCut)
open TcpLayerTopCloseArrivePeerFinResidual (pinCong pinCwndRed pin_facts)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopAdvReactionPinned

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- **`AdvReactionOk` of an advancing ACK at the pinned witnesses** (`pinCong`, `pinCwndRed`), on
any open-data, CLOSING or LAST-ACK row past our SYN, for the decision of any CE mark and queue:
the SACK entry, fast recovery, the ECN-Echo cut, or the ACK check's record (see the module
comment). -/
theorem adv_reaction_ok_pinned_any
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ack : U64} {tv : U32} {ceHon : Bool} {q : List UInt32} {optUrg : Option Nat}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : TcpLayerTopRowsInvPlus.LiveRecords deviceMtu (runsLaw laws) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hseg : SegRel sg arv.segment)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hnet : network inc.pair = some net)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hrr : arv.returnRoute = none)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (htailCong : c'.congestion = c2.congestion) (htailSend : c'.send = c2.send)
    (hiu : c.send.iss.val < c.send.una.val)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (htv : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv)
    (hlast : eceCut c sg → lastAck inc.agreed (inc.proto ++ [.received
      (openRx c c.now.val bts arv .process ceHon q (sampOf (runsLaw laws) c sg.stamps ack tv))]) = false) :
    AdvReactionOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) net inc.agreed (entries inc.log)
      (openRx c c.now.val bts arv .process ceHon q (sampOf (runsLaw laws) c sg.stamps ack tv)) m
      (rttOf (runsLaw laws) c sg.stamps ack tv) optUrg (pinCong c c2 c' ack) (pinCwndRed c c2 ack sg) (inc.own.any Ev.isRebuilt) := by
  by_cases hE : TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack
  · obtain ⟨hcg, hcr, -⟩ := (pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg)
      (t := c.now.val)).2.2.1 hE
    rw [hcg hadv, hcr]
    exact TcpLayerTopCloseArriveClosingGoEntry.adv_entry_reaction_ok_any hrel hR hRows hslot hcs_nm
      hmatch0 hrec env hnow hseg hsyn hack hnet hdst hsrc hrr hgo htailSend hiu hlift hadv htv hE
  obtain ⟨hcg, hcr, -⟩ := (pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg)
    (t := c.now.val)).2.1 hadv hE
  rw [hcg, hcr]
  have hft : HasFourTuple c.state := by
    rcases env.state with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> trivial
  by_cases hf : c.congestion.recovery = .Fast
  · rw [decide_eq_false (TcpLayerTopReducedWindowCut.not_eceCut_of_fast hrec.records.2.1 hft hf)]
    exact TcpLayerTopDataArriveQuietResidual.adv_fast_reaction_ok_any hrel hR hRows hslot hcs_nm
      hmatch0 hrec env hnow hseg hsyn hack hnet hdst hsrc hrr hgo htailCong htailSend hiu hlift
      hadv htv hf hE
  by_cases hcut : eceCut c sg
  · exact TcpLayerTopDataArriveOtherGoEceCut.adv_cut_reaction_ok_any optUrg hrel hR hRows hslot hcs_nm
      hmatch0 hrec env hnow hseg hsyn hack hnet hdst hsrc hrr hgo htailCong htailSend hiu hlift
      hadv htv hf hE hcut (hlast hcut)
  · rw [decide_eq_false hcut]
    exact TcpLayerTopDataArriveQuietResidual.adv_open_reaction_ok_any optUrg hrel hR hRows hslot
      hcs_nm hmatch0 hrec env hnow hseg hsyn hack hnet hdst hsrc hrr hgo htailCong htailSend hiu
      hlift hadv htv hf hE hcut

end TcpLayerTopAdvReactionPinned
