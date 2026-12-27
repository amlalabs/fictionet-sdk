import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Handshake.SynSent.Recv
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.SynSent.ArriveSynSentRfc
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Handshake.SynSent.MmsSAtOpen

/-! # Phase 1 (`Handshake`), SYN-SENT arrival: which RFC 9293 §3.10.7.3 branch the row takes

`classify_synSent`: for a row in SYN-SENT whose SYN was sent
(`row.incarnation.send.iss < row.incarnation.send.max`) and its incarnation (`RowMatchesInc`), the
result of `arrive.Conn.arrive_syn_sent` is one of the §3.10.7.3 actions that
`ActionOk` allows for the log (`TcpLayerSynSent.arrive_syn_sent_rfc`, under
the layer's `LocalConfig`): the unacceptable-ACK drop or reset, the reset that
closes the connection, the reset reply when an admitted SYN leaves no send
room, or the processing of a SYN (ESTABLISHED, or SYN-RECEIVED with the
<SYN,ACK> owed).

The row facts come from the invariant: the phase and the send variables from
`RowMatchesInc` (`phase_eq`, `snd_sync`), `SND.UNA = ISS` from
`syn_una_iss_sync`, the bounds from `slot_wf`, and `SND.NXT = ISS + 1` and the
empty out-of-order queue (`hearly`) from `pre_sync_clean`
(`TcpLayerTopInv.synSent_early_empty_of_rowsInv`). The spec's network `net`
is the connection's IP version (`hver`), so MMS_S is at most the receive MSS,
the device MSS, plus the TCP header (`pathLimit_le_deviceMss`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopHandshakeSynSentClassify

theorem classify_synSent {net : TcpProtoSpec.Network} {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row c' : conn.Conn Bf Rn} {inc : Inc Msg}
    (rb : Usize) (key : Std.Array U8 32#usize)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (d : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg) (bytes : Slice U8) (shift : U8)
    (rep : arrive.Reply) (x : Rx)
    (hst : row.incarnation.state = .SynSent)
    (hsent : row.incarnation.send.iss.val < row.incarnation.send.max.val)
    (hmax_le : row.incarnation.send.max.val ≤ row.incarnation.send.iss.val + 1)
    (hiss_ge : seq.CYCLE.val ≤ row.incarnation.send.iss.val)
    (hmax_lt : row.incarnation.send.max.val < seq.LIMIT.val)
    (huna : row.incarnation.send.una = row.incarnation.send.iss)
    (hfin0 : row.incarnation.recv.fin = false)
    (hearly : row.early.len = 0#usize)
    (hseq : x.seg.header.seq = UInt32.ofNat sg.seq.val)
    (hack : x.seg.header.ack = UInt32.ofNat sg.ack.val)
    (hf : x.seg.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val)
    (htext : sg.text.val = x.seg.data.length)
    (hlt : sg.text.val < 4294967296)
    (len : Usize)
    (hoptions : TcpSegmentRfc.Rep d.options x.seg.options)
    (hseg : arrive.seg_of d len = ok sg)
    (hpath : 12 < row.incarnation.send_cold.path_mss.val)
    (hver : net.version = TcpLayerDeviceMms.nativeVersion row.ends.network)
    (htimestamps : TcpLayerUser.connSynTimestampOffer row = true → ourTsOffered inc.proto = true)
    (hechoUnsent : x.seg.header.flags.ack = true →
      TcpEffect.echoesUnsent row sg.stamps =
        synSentUnsentEcho (tcpLocalConfigOf rb deviceMtu key) inc.proto x)
    (h : arrive.Conn.arrive_syn_sent bR bM eR eM row d.options.mss d.options.window_scale
      d.options.sack_permitted sg bytes shift = ok (rep, c')) :
    ∃ act : RxAction,
      ActionOk net (tcpLocalConfigOf rb deviceMtu key) inc.agreed inc.proto
        { x with d := { x.d with action := act } } ∧
      (act = .dropSilent → rep = .None ∧ c' = { row with owes := true }) ∧
      (act = .replyRst → arrive.reset_for sg = ok rep ∧
        (c' = { row with owes := true } ∨
          (c'.incarnation.state = .Closed ∧
            synSentNoRoomAbort net (tcpLocalConfigOf rb deviceMtu key) inc.agreed inc.proto { x with d := { x.d with action := .replyRst } }))) ∧
      (act = .reset → rep = .None ∧ c'.incarnation.state = .Closed) ∧
      (act = .process →
        rep = .None ∧
        c'.incarnation.ack_owed = true ∧
        c'.incarnation.send.window.val = sg.window.val ∧
        (x.seg.header.flags.ack = true →
          c'.incarnation.state = .Established ∨ (x.seg.header.flags.fin = true ∧ c'.incarnation.state = .CloseWait)) ∧
        (x.seg.header.flags.ack = false →
          c'.incarnation.state = .SynReceived ∧
          c'.incarnation.send.next = row.incarnation.send.iss ∧
          demandedReply inc.agreed inc.proto { x with d := { x.d with action := act } } =
            some .synAck)) := by
  have hft : HasFourTuple row.incarnation.state := by rw [hst]; trivial
  have hphase : phase inc.agreed inc.proto = .synSent := by
    rw [hm.phase_eq]
    simp only [rowPhase, conn.Conn.state, conn.Conn.send, hst, hsent, ↓reduceIte]
  obtain ⟨hiss_w, -, hnxt_w, -⟩ := hm.snd_sync hft hsent
  have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  exact TcpLayerSynSent.arrive_syn_sent_rfc bR bM eR eM row c' d sg bytes shift rep
    (tcpLocalConfigOf rb deviceMtu key) inc.agreed inc.proto x hphase
    (TcpLayerTopHandshakeSynSentRecv.rstEchoAccepted_tcp rb key _ _ _) hst hearly hfin0
    (by omega) (by omega) huna (by omega) hiss_w hnxt_w hseq hack hf htext hlt
    len ⟨hoptions.mss, hoptions.ws, hoptions.ts, hoptions.sp, hoptions.len, hoptions.sack⟩
    hseg
    (by
      rw [show row.incarnation.agreed.receive_mss = TcpEffect.deviceMss row.ends.network deviceMtu from
        hm.receive_mss_ok hft, hver]
      exact TcpLayerTopHandshakeSynSentMms.pathLimit_le_deviceMss rb deviceMtu key _ _)
    hpath
    (fun offered => htimestamps (by
      rw [TcpLayerUser.syn_timestamp_offer_readback] at offered
      exact TcpLayerArrive.ok_inj offered))
    (fun hack' => by
      rw [TcpEffect.echoes_unsent_eq]
      exact congrArg ok (by simpa [tcpLocalConfigOf] using hechoUnsent hack')) h

#print axioms classify_synSent

end TcpLayerTopHandshakeSynSentClassify
