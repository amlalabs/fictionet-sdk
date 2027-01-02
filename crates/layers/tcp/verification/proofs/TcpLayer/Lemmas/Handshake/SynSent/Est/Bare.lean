import TcpLayer.Lemmas.Handshake.SynSent.WindowOffered
import TcpLayer.Lemmas.Row.Reads.ProbeClockAtIss
import TcpLayer.Lemmas.Handshake.SynSent.Est.Fields.SynAckDeviceMssSync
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
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Handshake.EstRxTrace.AnyAbortCallEstBurst
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Event.Common
import TcpLayer.Lemmas.Handshake.SynSent.Est.Facts.SynAckOfferedRowFacts
import TcpLayer.Lemmas.Handshake.SynSent.Est.Fields.SynAckAgreedSackSync
import TcpLayer.Lemmas.Handshake.SynSent.Est.Fields.SynAckEcnSync
import TcpLayer.Lemmas.Handshake.SynSent.Est.Fields.SynAckRxUrgentFloor
import TcpLayer.Lemmas.Handshake.SynSent.Est.Kept
import TcpLayer.Lemmas.Handshake.SynSent.Est.Log
import TcpLayer.Lemmas.Handshake.SynSent.Est.Match
import TcpLayer.Lemmas.Handshake.SynSent.Est.Step
import TcpLayer.Lemmas.Sack.Newest
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.IdleExpiry
import TcpLayer.Lemmas.Handshake.SynSent.Est.Fields.SynAckCongestionMss
import TcpLayer.Lemmas.Frame.SmssLeSendMss
import TcpLayer.Lemmas.Handshake.ReplyWithheld
import TcpLayer.Lemmas.Handshake.SynSent.Est.Fields.SynAckWindowProbe

/-! # SYN-SENT `<SYN,ACK>` to ESTABLISHED: the match of the bare row

RFC 9293 section 3.10.7.3, SYN-SENT, fourth check: a `<SYN,ACK>` whose ACK
acknowledges our SYN, carrying no URG, text or FIN, leaves the row
ESTABLISHED (`SynAckRowFacts`, the receive side set to RCV.NXT = SEG.SEQ + 1),
and its record's log takes the arrival under the `Agreed` the `<SYN,ACK>`
fixes (`synAckInc`).

`synAck_bare_rowMatchesInc`: the new row matches the new log
(`synAck_rowMatchesInc`): the kept parts (`synAck_parts_kept`), the kept log
reads (`synAck_fieldKept`), our acknowledged SYN (`synAck_acked`), the 21
fields of `TcpLayerTopHandshakeSynSentEstFields` and the 10 fields
`synAckTen` lists, which are named inputs here.
The SYN-SENT row facts no `RowMatchesInc` clause gives (the delayed-ACK
timer off, nothing unacknowledged, no urgent signal, no owed reply, no kept
peer FIN) are named inputs too (`SynSentFresh`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopFrame
open TcpLayerTopHandshakeSynSentAgreedBase (NoProc)
open TcpLayerTopHandshakeSynSentEstKept (synAckInc)
open TcpLayerTopHandshakeSynSentEstFacts (SynAckRowFacts)
open TcpLayerTopHandshakeSynSentEstFields

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentEstBare

/-- The fields of `synAckNeeds_bare` proved in `TcpLayerTopHandshakeSynSentEstFields`. -/
def synAckTen : List Fld :=
  [.no_pending_obl, .agreed_scaling_sync, .agreed_sack_sync, .agreed_sync, .ts_sync, .cong_sync,
    .ecn_sync, .alive_sync, .rto_sync, .karn_sync, .rcv_sync]

section
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- The match of the ESTABLISHED row a bare `<SYN,ACK>` leaves. `c` is the
SYN-SENT row the native steps start from (whose SYN is the only octet sent),
`row` the row they leave, with its receive side `recv` from
`synAck_offered_facts`; `x` is the processed `<SYN,ACK>` with SEG.SEQ `irs`,
SEG.ACK `ack` and SEG.WND the native window. -/
theorem synAck_bare_rowMatchesInc {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {net : Network}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l es : List (CallsEv Msg)} {nm : Nat} {c row : conn.Conn Bf Rn} {inc : Inc Msg}
    {a' : Agreed} {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars}
    {urg : Option Nat}
    {mss : Option U16} {ws : Option U8} {sack : fictionet_proto_tcp.segment.Permitted}
    {seg : arrive.Seg} {shift : U8} {ack irs nxt ours smss edge : U64}
    {cgN : congestion.Congestion} {rttN : fictionet_core.rtt.Tcp} {kact : Bool}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hst : c.state = .SynSent)
    (hsent : c.send.iss.val < c.send.max.val) (hmax1 : c.send.max.val ≤ c.send.iss.val + 1)
    (huna0 : c.send.una = c.send.iss) (maxLim : c.send.max.val < seq.LIMIT.val)
    (hearly0 : c.early.len = 0#usize) (hrbuf0 : c.recv_buffer.len = 0#usize)
    (hrfin0 : c.recv.fin = false)
    (h : SynAckRowFacts bR bM eR eM c mss ws sack seg shift ack irs nxt ours smss cgN rttN kact row)
    (good : ((ack <= c.incarnation.send.iss) || (ack > c.incarnation.send.max)) = false)
    (hrecv : row.incarnation.recv = { c.incarnation.recv with
      next := nxt, edge := edge, irs := irs, urgent := nxt })
    (hearly : row.early = c.early) (hrbuf : row.recv_buffer = c.recv_buffer)
    (hnxt : nxt.val = irs.val + 1)
    (hedge : row.recv.edge.val ≤ nxt.val + min c.recv_buffer.size.val 65535)
    -- the log before the `<SYN,ACK>`
    (hnp : NoProc inc.proto)
    (hph : phase inc.agreed inc.proto = .synSent)
    (hfin0 : ourFinSeq inc.proto = none)
    (hrs : receivedStream (entries inc.log) = [])
    (hnoCong : ∀ j, congestionNow ((entries inc.log).take j) = none)
    -- the processed `<SYN,ACK>`
    (hact : x.d.action = .process) (hackf : x.seg.header.flags.ack = true)
    (hsyn : x.seg.isSyn = true) (hurg : x.seg.header.flags.urg = false)
    (htaken : x.taken = true) (hlen : x.seg.segLen = 1)
    (hackw : x.seg.header.ack = UInt32.ofNat ack.val)
    (hseqw : x.seg.header.seq = UInt32.ofNat irs.val)
    (hw : peerWindow x.seg 0 = (core.convert.num.FromU64U16.from seg.window).val)
    (hwin : UInt16.ofNat seg.window.val = x.seg.header.window)
    (hv : ValidTraceUntimed cfgOf secret net 0 a' (inc.proto ++ [.received x]))
    (hest : established a' (inc.proto ++ [.received x]) = true)
    -- SYN-SENT row facts (`SynSentFresh`), named
    (hackFar : c.timers.ack = seq.FAR)
    (hunack : c.recv.unacknowledged = 0#u8)
    (hsig : c.recv_cold.urgent_signaled = false)
    (hnoOwed : owedReplies inc.agreed inc.proto = [])
    (hkf : keptPeerFin row = none)
    -- the 10 fields of `synAckTen`, named
    (hten : ∀ f ∈ synAckTen, f.holds deviceMtu lwB lwE (l ++ es) nm row (synAckInc inc a' x m rtt cg urg))
    (hres0 : c.incarnation.resend = conn.Resend.No) (hnext0 : c.send.next.val ≤ c.send.max.val) :
    RowMatchesInc deviceMtu lwB lwE (l ++ es) nm row (synAckInc inc a' x m rtt cg urg) := by
  have hft : HasFourTuple c.state := by rw [hst]; trivial
  have hgood := good
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hgood
  have hmaxEq : c.send.max.val = c.send.iss.val + 1 := by omega
  have hackv : ack.val = c.send.iss.val + 1 := by
    have h1 : c.send.iss.val < ack.val := Nat.lt_of_not_le hgood.1
    have h2 : ack.val ≤ c.send.max.val := Nat.le_of_not_lt hgood.2
    omega
  have hs : SynSentSnd c inc := synSentSnd_of_match hm hst hsent hmax1 huna0
  have hmw : c.send.max_window.val = 0 := by
    rw [← hs.maxWnd]; exact maxWnd_noProc _ _ hnp
  have hsend := h.send
  have huna : row.send.una = ack := by
    show row.incarnation.send.una = ack; rw [hsend]
  have hmx : row.send.max = c.send.max := by
    show row.incarnation.send.max = c.incarnation.send.max; rw [hsend]
  have hiss : row.send.iss = c.send.iss := by
    show row.incarnation.send.iss = c.incarnation.send.iss; rw [hsend]
  have hfinr : row.send.fin = c.send.fin := by
    show row.incarnation.send.fin = c.incarnation.send.fin; rw [hsend]
  have hunamax : row.send.una = row.send.max := by
    rw [huna, hmx]
    apply UScalar.eq_of_val_eq
    rw [hackv, hmaxEq]
  have hst' : row.state = .Established ∨ row.state = .CloseWait := Or.inl h.state
  have hstc : c.incarnation.state = .SynSent := hst
  have hlisten : listens inc.log = false := (hm.live_sync hft).2 hst
  have hpf : peerFinSeq a' (inc.proto ++ [.received x]) = none := by
    unfold peerFinSeq
    rw [TcpLayerTopHandshakeSynSentEstLog.receiveState_synAck_bare hnp htaken hlen]
    rfl
  have hak : x.seg.header.ack = (sndState inc.agreed inc.proto).una + 1 := by
    rw [hackw, hs.una, hackv, ofNat_succ]
  have hoff := TcpLayerTopHandshakeSynSentEstKept.ackedStreamOffset_synAck (a' := a') hnp hact hackf
    (by rw [hs.iss, hs.una]) hs.synAcked (by rw [hs.nxt, hs.una]) hak
  have hkept := TcpLayerTopHandshakeSynSentEstKept.synAck_fieldKept (deviceMtu := deviceMtu) (nm := nm) (l := l)
    (es := es) (m := m) (rtt := rtt) (cg := cg) (urg := urg) hnp hact hlisten hfin0
    (Or.inl hpf) hoff
  have hrecvNext : row.recv.next.val = row.recv.irs.val + 1 := by
    show row.incarnation.recv.next.val = row.incarnation.recv.irs.val + 1
    rw [hrecv]; exact hnxt
  have hrecvUrg : row.recv.urgent = row.recv.next := by
    show row.incarnation.recv.urgent = row.incarnation.recv.next
    rw [hrecv]
  have hcold : row.recv_cold.urgent_signaled = c.recv_cold.urgent_signaled := by
    have hr := h.recv_cold_rest
    show row.incarnation.recv_cold.urgent_signaled = c.incarnation.recv_cold.urgent_signaled
    rw [← hr]
  have unprobed := TcpLayerTopRowReads.no_probes_of_una_le_iss hm hft (by rw [hst]; nofun)
    (congrArg UScalar.val huna0).le
  refine TcpLayerTopHandshakeSynSentEstStep.synAck_rowMatchesInc hm hst hst'
    (TcpLayerTopHandshakeSynSentEstMatch.synAck_parts_kept h) ⟨rfl, rfl⟩ hkept
    (TcpLayerTopHandshakeSynSentEstMatch.synAck_acked h good) ?_
  intro f hf
  rw [TcpLayerTopHandshakeSynSentEstStep.synAckNeeds_bare] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact synAck_no_owed_rst hm hnp hact
  · exact hten _ (by simp [synAckTen])
  · exact synAck_phase_eq hst' hest
  · exact hten _ (by simp [synAckTen])
  · exact hten _ (by simp [synAckTen])
  · exact fun _ => h.repair_sack_sync
  · exact synAck_live_sync hm hst hst' hact hest
  · exact synAck_snd_sync hs hnp hact hackf hmaxEq hackv hackw hseqw hw
      (by rw [hmw]; exact Nat.zero_le _) hsend
  · exact synAck_edge_sync hs hnp hact hackf hackv (by omega) hackw hw
      (by rw [TcpLayerTopHandshakeConnOps.fromU64U16_val]
          exact Nat.le_of_lt_succ (show seg.window.val < 65536 from seg.window.hBounds)) hsend
  · exact hten _ (by simp [synAckTen])
  · exact TcpLayerTopHandshakeSynSentWindow.syn_window_offered hm hst hnp hact hsyn
      TcpLayerTopHandshakeSynSentEstKept.synAckInc_proto hv hseqw hnxt (hten _ (by simp [synAckTen]))
      (congrArg (·.next.val) hrecv).ge hedge
  · exact synAck_rx_ack_window_sync hact hackf h.has_rx_ack_window
      (by show UInt16.ofNat row.incarnation.last_rx_ack_window.val = _
          rw [h.last_rx_ack_window]; exact hwin)
  · exact synAck_rx_urgent_sync hnp hurg (by rw [hcold]; exact hsig)
      (by rw [hrecvUrg]; omega)
  · exact hten _ (by simp [synAckTen])
  · exact hten _ (by simp [synAckTen])
  · exact hten _ (by simp [synAckTen])
  · intro _ _ active
    have oldEpoch : c.cc.cubic.epoch_active = true := by
      change row.incarnation.cc.cubic.epoch_active = true at active
      rwa [h.cc] at active
    have previous := (hm.cubic_sync hft (by rw [hst]; intro impossible; cases impossible) oldEpoch).2.2.2.1
    rw [huna0] at previous
    exfalso
    omega
  · exact hten _ (by simp [synAckTen])
  · exact synAck_owed_sync hnp hact hph hnoOwed hackf h.ack_owed
      (synAck_send_arm h good hsent hmax1 hres0 hnext0)
  · exact synAck_receive_mss_ok h (hm.receive_mss_ok hft)
  · exact synAck_device_mss_sync h (hm.receive_mss_ok hft)
  · exact TcpLayerTopFrame.smss_le_send_mss_of_eq (synAck_congestion_mss h)
  · exact hten _ (by simp [synAckTen])
  · exact synAck_ack_allowance_sync
      (by show row.incarnation.recv.unacknowledged = 0#u8; rw [hrecv]; exact hunack)
      (TcpLayerReplyWithheld.answered_of_taken htaken)
  · exact synAck_ack_owed_read (TcpLayerReplyWithheld.answered_of_taken htaken)
  · exact synAck_ack_timer_unacked
      (by show row.incarnation.timers.ack = seq.FAR; rw [h.ack_timer]; exact hackFar)
  · exact synAck_retrans_sync hunamax
  · show WindowProbeSync row _ _
    rw [TcpLayerTopHandshakeSynSentEstKept.synAckInc_agreed,
      TcpLayerTopHandshakeSynSentEstKept.synAckInc_entries]
    exact TcpLayerTopHandshakeSynSentEstFields.synAck_window_probe_sync hnp hackf hact h.retrans unprobed
  · exact hten _ (by simp [synAckTen])
  · exact synAck_retrans_timer_ge_lastSend hunamax
  · exact synAck_last_send_rto hs hnp hact hackf hackv hackw
  · exact hten _ (by simp [synAckTen])
  · exact synAck_sent_before hs hnp hact hackf hmaxEq hackv hackw hv huna hmx hiss
  · exact synAck_written_eq hm hst hnp huna0 hackv huna hmx hiss h.send_buffer
  · exact synAck_send_buf_bytes hm hst hfin0 huna0 hackv huna hiss hfinr h.send_buffer
  · exact synAck_recv_buf_bytes hnp htaken hlen hrs (by rw [hrbuf]; exact hrbuf0)
      (by show row.incarnation.recv.fin = false; rw [hrecv]; exact hrfin0) hrecvNext
      (by rw [hcold]; exact hsig)
  · exact synAck_recv_early_bytes (by rw [hearly]; exact hearly0)
  · exact synAck_early_above_next (by rw [hearly]; exact hearly0)
  · exact synAck_kept_fin_backed hkf
  · exact synAck_rx_urgent_floor hnp hurg (by rw [hrecvUrg]; omega)
  · exact synAck_crossing_offers hest
  · apply synAck_early_fin_below_edge
    have e : row.incarnation.recv_cold.early_fin = c.incarnation.recv_cold.early_fin :=
      congrArg (·.early_fin) h.recv_cold_rest
    exact e.trans (synAck_early_fin_far hm hst hrfin0)
  · exact TcpLayerTopHandshakeSynSentEstKept.synAck_syn_ack_ts_stamps hm hst
  · show TcpLayerTopInv.UnackedRxLe row.state row.recv.next.val row.recv.edge.val
      (synAckInc inc a' x m rtt cg urg).agreed (synAckInc inc a' x m rtt cg urg).proto
    rw [TcpLayerTopHandshakeSynSentEstKept.synAckInc_proto]
    exact TcpLayerTopHandshakeSynSentEstLog.unackedRxLe_noProc_syn hnp
      (TcpLayerTopHandshakeSynSentEstLog.receiveState_synAck_bare hnp htaken hlen)
      (by rcases hst' with e | e <;> rw [e] <;> intro h <;> cases h)
  · show StreamClosed deviceMtu _ _ _
    rw [TcpLayerTopHandshakeSynSentEstKept.synAckInc_entries]
    exact StreamClosed.estBurst hnoCong
      (by unfold twLive; simp only [show proj (entries inc.log) = inc.proto from rfl, TcpLayerTopHandshakeSynSentAgreedEventCommon.timeWait_false _ hnp, Bool.false_and])
      (TcpLayerTopHandshakeSynSentAgreedEventCommon.established_false _ hnp)
  · exact TcpLayerTopSackNewest.earlyLastNewest_of_len_zero
      (by rw [hearly, hearly0]; rfl)
  · intro hft' _ _ hp
    have ha := ((hten .alive_sync (by simp [synAckTen])) hft').1
    rw [TcpLayerTopHandshakeSynSentEstKept.synAckInc_agreed,
      TcpLayerTopHandshakeSynSentEstKept.synAckInc_entries,
      TcpLayerTopHandshakeSynSentEstFields.keepAlivesUnanswered_estBurst _ _ _ hact] at ha
    omega


end

end TcpLayerTopHandshakeSynSentEstBare

#print axioms TcpLayerTopHandshakeSynSentEstBare.synAck_bare_rowMatchesInc
