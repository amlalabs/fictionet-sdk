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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Handshake.EstRxTrace.AnyAbortCallEstBurst
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Event.Common
import TcpLayer.Lemmas.Handshake.SynSent.Est.Facts.SynAckOfferedRowFacts
import TcpLayer.Lemmas.Handshake.SynSent.Est.Fields.SynAckAgreedSackSync
import TcpLayer.Lemmas.Handshake.SynSent.Est.Fields.SynAckEcnSync
import TcpLayer.Lemmas.Handshake.SynSent.Est.Fields.SynAckRxUrgentFloor
import TcpLayer.Lemmas.Handshake.SynSent.Est.Kept
import TcpLayer.Lemmas.Handshake.SynSent.Est.Match
import TcpLayer.Lemmas.Handshake.SynSent.Est.Step
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.Recv.PeerOctetsSynText
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.Row.SynAckUnackedRxLe
import TcpLayer.Lemmas.Sack.Newest
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.IdleExpiry
import TcpLayer.Lemmas.Handshake.SynSent.Est.Fields.SynAckCongestionMss
import TcpLayer.Lemmas.Frame.SmssLeSendMss
import TcpLayer.Lemmas.Handshake.ReplyWithheld
import TcpLayer.Lemmas.Handshake.SynSent.Est.Fields.SynAckWindowProbe

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopFrame
open TcpLayerTopHandshakeSynSentAgreedBase (NoProc)
open TcpLayerTopHandshakeSynSentEstKept (synAckInc synAckInc_proto synAckInc_agreed
  synAckInc_entries)
open TcpLayerTopHandshakeSynSentEstFacts (SynAckRowFacts)
open TcpLayerTopHandshakeSynSentEstFields
open TcpLayerTopHandshakeSynSentEstTextRecv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentEstTextRow

section
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- The match of the ESTABLISHED row `after` that `arrive_text` leaves for a
`<SYN,ACK>` with text and neither URG nor FIN, on the row `offered` of the
steps before the text (`SynAckRowFacts`, its receive side `hrecv`). `after`
writes at most `plainChanged` (`hA`, `hrt`), took the first `k` octets of the
text (`hnext'`, `hlen'`, `hbytes'`), counted at most the segment
unacknowledged, and owes the ACK. `hpos` is the log's reading of the same `k`
octets. -/
theorem synAck_plain_rowMatchesInc {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {net : Network}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l es : List (CallsEv Msg)} {nm : Nat} {c offered after : conn.Conn Bf Rn} {inc : Inc Msg}
    {a' : Agreed} {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars}
    {urg : Option Nat}
    {mss : Option U16} {ws : Option U8} {sack : fictionet_proto_tcp.segment.Permitted}
    {seg : arrive.Seg} {shift : U8} {ack irs nxt ours smss edge : U64}
    {cgN : congestion.Congestion} {rttN : fictionet_core.rtt.Tcp} {kact : Bool}
    {bytes : Slice U8} {k : Nat}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hst : c.state = .SynSent)
    (hsent : c.send.iss.val < c.send.max.val) (hmax1 : c.send.max.val ≤ c.send.iss.val + 1)
    (huna0 : c.send.una = c.send.iss) (maxLim : c.send.max.val < seq.LIMIT.val)
    (hearly0 : c.early.len = 0#usize)
    (hrfin0 : c.recv.fin = false)
    (h : SynAckRowFacts bR bM eR eM c mss ws sack seg shift ack irs nxt ours smss cgN rttN kact
      offered)
    (good : ((ack <= c.incarnation.send.iss) || (ack > c.incarnation.send.max)) = false)
    (hrecv : offered.incarnation.recv = { c.incarnation.recv with
      next := nxt, edge := edge, irs := irs, urgent := nxt })
    (hearly : offered.early = c.early)
    (hnxt : nxt.val = irs.val + 1)
    (hedgeN : offered.recv.edge.val ≤ nxt.val + min c.recv_buffer.size.val 65535)
    -- the text stage
    (hA : after = { offered with
      changed := after.changed
      incarnation.ack_owed := after.ack_owed
      incarnation.timers := after.timers
      incarnation.recv := { offered.recv with
        next := after.recv.next, unacknowledged := after.recv.unacknowledged }
      recv_buffer := after.recv_buffer })
    (hrt : after.timers.retransmit = offered.timers.retransmit)
    (hnext' : after.recv.next.val = nxt.val + k)
    (hlen' : after.recv_buffer.len.val = k)
    (hbytes' : ∀ j, j < k →
      ringByteAt lwB after.recv_buffer j = UInt8.ofNat (bytes.val.getD (seg.at.val + j) 0#u8).val)
    (hunack' : after.recv.unacknowledged.val ≤ 1)
    (hackt' : after.timers.ack = seq.FAR ∨ 0 < after.recv.unacknowledged.val)
    (hao' : after.ack_owed = true)
    (hkf : keptPeerFin after = none)
    -- the log before the `<SYN,ACK>`
    (hnp : NoProc inc.proto)
    (hph : phase inc.agreed inc.proto = .synSent)
    (hfin0 : ourFinSeq inc.proto = none)
    (hrs : receivedStream (entries inc.log) = [])
    (hnoCong : ∀ j, congestionNow ((entries inc.log).take j) = none)
    (hsa0 : sentAcks inc.agreed inc.proto = [])
    -- the processed `<SYN,ACK>`
    (hact : x.d.action = .process) (hackf : x.seg.header.flags.ack = true)
    (hurg : x.seg.header.flags.urg = false)
    (hsyn : x.seg.header.flags.syn = true) (hfinx : x.seg.header.flags.fin = false)
    (htaken : x.taken = true) (hq : x.d.queued = [])
    (hpos : receivePositions a' inc.proto x = synTextPositions x.seg.header.seq k)
    (hk : k < 2147483648) (hkd : k ≤ x.seg.data.length)
    (hd : x.seg.data.length < 4294967296)
    (hdata : ∀ j, j < k →
      x.seg.data.getD j 0 = UInt8.ofNat (bytes.val.getD (seg.at.val + j) 0#u8).val)
    (hackw : x.seg.header.ack = UInt32.ofNat ack.val)
    (hseqw : x.seg.header.seq = UInt32.ofNat irs.val)
    (hw : peerWindow x.seg 0 = (core.convert.num.FromU64U16.from seg.window).val)
    (hwin : UInt16.ofNat seg.window.val = x.seg.header.window)
    (hv : ValidTraceUntimed cfgOf secret net 0 a' (inc.proto ++ [.received x]))
    (hest : established a' (inc.proto ++ [.received x]) = true)
    -- SYN-SENT row facts (`SynSentFresh`), named
    (hsig : c.recv_cold.urgent_signaled = false)
    (hnoOwed : owedReplies inc.agreed inc.proto = [])
    -- the nine fields of `synAckNine`, of the row before the text
    (hnine : ∀ f ∈ synAckNine,
      f.holds deviceMtu lwB lwE (l ++ es) nm offered (synAckInc inc a' x m rtt cg urg))
    (hres0 : c.incarnation.resend = conn.Resend.No) (hnext0 : c.send.next.val ≤ c.send.max.val) :
    RowMatchesInc deviceMtu lwB lwE (l ++ es) nm after (synAckInc inc a' x m rtt cg urg) := by
  have hsame := plain_part_same hA hrt
  have fr : ∀ f : Fld, (∀ p ∈ f.rowReads, p ∉ plainChanged) →
      f.holds deviceMtu lwB lwE (l ++ es) nm offered (synAckInc inc a' x m rtt cg urg) →
      f.holds deviceMtu lwB lwE (l ++ es) nm after (synAckInc inc a' x m rtt cg urg) :=
    fun f hdj hf => Fld.row_frame f (fun p hp => hsame p (hdj p hp)) hf
  have hstA : after.state = .Established := by rw [hA]; exact h.state
  have hsendA : after.incarnation.send = offered.incarnation.send := by rw [hA]
  have hrecvA : after.incarnation.recv = { offered.incarnation.recv with
      next := after.recv.next, unacknowledged := after.recv.unacknowledged } := by rw [hA]
  have hcoldA : after.incarnation.recv_cold = offered.incarnation.recv_cold := by rw [hA]
  have hearlyA : after.early = offered.early := by rw [hA]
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
  have huna : offered.send.una = ack := by
    show offered.incarnation.send.una = ack; rw [hsend]
  have hmx : offered.send.max = c.send.max := by
    show offered.incarnation.send.max = c.incarnation.send.max; rw [hsend]
  have hiss : offered.send.iss = c.send.iss := by
    show offered.incarnation.send.iss = c.incarnation.send.iss; rw [hsend]
  have hfinr : offered.send.fin = c.send.fin := by
    show offered.incarnation.send.fin = c.incarnation.send.fin; rw [hsend]
  have hunamax : offered.send.una = offered.send.max := by
    rw [huna, hmx]
    apply UScalar.eq_of_val_eq
    rw [hackv, hmaxEq]
  have hst' : after.state = .Established ∨ after.state = .CloseWait := Or.inl hstA
  have hlisten : listens inc.log = false := (hm.live_sync hft).2 hst
  have hpf : peerFinSeq a' (inc.proto ++ [.received x]) = none :=
    peerFinSeq_synText hnp htaken hfinx hpos hk hest
  have hak : x.seg.header.ack = (sndState inc.agreed inc.proto).una + 1 := by
    rw [hackw, hs.una, hackv, ofNat_succ]
  have hoff := TcpLayerTopHandshakeSynSentEstKept.ackedStreamOffset_synAck (a' := a') hnp hact hackf
    (by rw [hs.iss, hs.una]) hs.synAcked (by rw [hs.nxt, hs.una]) hak
  have hkept := TcpLayerTopHandshakeSynSentEstKept.synAck_fieldKept (deviceMtu := deviceMtu) (nm := nm) (l := l)
    (es := es) (m := m) (rtt := rtt) (cg := cg) (urg := urg) hnp hact hlisten hfin0
    (Or.inl hpf) hoff
  have hirsA : after.recv.irs = irs := by
    show after.incarnation.recv.irs = irs; rw [hrecvA, hrecv]
  have hfinA : after.recv.fin = false := by
    show after.incarnation.recv.fin = false; rw [hrecvA, hrecv]; exact hrfin0
  have hnextA : after.recv.next.val = after.recv.irs.val + 1 + k := by
    rw [hirsA, hnext', hnxt]
  have hrecvUrg : offered.recv.urgent = offered.recv.next := by
    show offered.incarnation.recv.urgent = offered.incarnation.recv.next
    rw [hrecv]
  have hcold : offered.recv_cold.urgent_signaled = c.recv_cold.urgent_signaled := by
    have hr := h.recv_cold_rest
    show offered.incarnation.recv_cold.urgent_signaled = c.incarnation.recv_cold.urgent_signaled
    rw [← hr]
  have hsigA : after.recv_cold.urgent_signaled = false := by
    show after.incarnation.recv_cold.urgent_signaled = false
    rw [hcoldA]
    exact hcold.trans hsig
  have hrecvNext : offered.recv.next.val = offered.recv.irs.val + 1 := by
    show offered.incarnation.recv.next.val = offered.incarnation.recv.irs.val + 1
    rw [hrecv]; exact hnxt
  have hnextLe : offered.recv.next.val ≤ after.recv.next.val := by
    rw [hnext']
    show offered.incarnation.recv.next.val ≤ _
    rw [hrecv]; exact Nat.le_add_right _ _
  have hrow : ∀ p, p ∉ TcpLayerTopHandshakeSynSentEstStep.synAckTextChanged → p.Same c after :=
    fun p hp => Part.same_trans p (TcpLayerTopHandshakeSynSentEstMatch.synAck_parts_kept h p hp)
      (hsame p (fun hmem => hp (plainChanged_sub p hmem)))
  have hackA : after.send.iss.val < after.send.una.val ∧ after.send.una.val ≤ after.send.max.val := by
    have := TcpLayerTopHandshakeSynSentEstMatch.synAck_acked h good
    show after.incarnation.send.iss.val < after.incarnation.send.una.val ∧
      after.incarnation.send.una.val ≤ after.incarnation.send.max.val
    rw [hsendA]; exact this
  have unprobed := TcpLayerTopRowReads.no_probes_of_una_le_iss hm hft (by rw [hst]; nofun)
    (congrArg UScalar.val huna0).le
  have sync : Fld.rcv_sync.holds deviceMtu lwB lwE (l ++ es) nm after
      (synAckInc inc a' x m rtt cg urg) :=
    synAck_text_rcv_sync hnp htaken hfinx hpos hk hest hq hsa0 (by rw [hirsA]; exact hseqw)
      hnextA hfinA hkf
  refine TcpLayerTopHandshakeSynSentEstStep.synAck_rowMatchesInc hm hst hst' hrow ⟨rfl, rfl⟩ hkept
    hackA ?_
  intro f hf
  rw [TcpLayerTopHandshakeSynSentEstStep.synAckNeeds_bare] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact synAck_no_owed_rst hm hnp hact
  · exact fr _ (by decide) (hnine _ (by simp [synAckNine]))
  · exact synAck_phase_eq hst' hest
  · exact fr _ (by decide) (hnine _ (by simp [synAckNine]))
  · exact fr _ (by decide) (hnine _ (by simp [synAckNine]))
  · exact fr .repair_sack_sync (by decide) (fun _ => h.repair_sack_sync)
  · exact synAck_live_sync hm hst hst' hact hest
  · exact fr _ (by decide) (synAck_snd_sync hs hnp hact hackf hmaxEq hackv hackw hseqw hw
      (by rw [hmw]; exact Nat.zero_le _) hsend)
  · exact fr _ (by decide) (synAck_edge_sync hs hnp hact hackf hackv (by omega) hackw hw
      (by rw [TcpLayerTopHandshakeConnOps.fromU64U16_val]
          exact Nat.le_of_lt_succ (show seg.window.val < 65536 from seg.window.hBounds)) hsend)
  · exact sync
  · exact TcpLayerTopHandshakeSynSentWindow.syn_window_offered hm hst hnp hact hsyn synAckInc_proto hv hseqw hnxt sync
      (by show nxt.val ≤ after.recv.next.val; omega)
      (by show after.recv.edge.val ≤ _; rw [show after.recv.edge = offered.recv.edge by rw [hA]]; exact hedgeN)
  · exact fr _ (by decide) (synAck_rx_ack_window_sync hact hackf h.has_rx_ack_window
      (by show UInt16.ofNat offered.incarnation.last_rx_ack_window.val = _
          rw [h.last_rx_ack_window]; exact hwin))
  · exact fr _ (by decide) (synAck_rx_urgent_sync hnp hurg (by rw [hcold]; exact hsig)
      (by rw [hrecvUrg]; omega))
  · exact fr _ (by decide) (hnine _ (by simp [synAckNine]))
  · exact ts_sync_of_next_le (fun p hp hne => hsame p (by
        revert hp hne
        cases p <;> decide)) hnextLe (hnine _ (by simp [synAckNine]))
  · exact fr _ (by decide) (hnine _ (by simp [synAckNine]))
  · intro _ _ active
    have oldEpoch : c.cc.cubic.epoch_active = true := by
      have kept := hrow .cubic (by decide)
      change _ = c.cc.cubic at kept
      rw [← kept]
      exact active
    have previous := (hm.cubic_sync hft (by rw [hst]; intro impossible; cases impossible) oldEpoch).2.2.2.1
    rw [huna0] at previous
    exfalso
    omega
  · exact fr _ (by decide) (hnine _ (by simp [synAckNine]))
  · exact synAck_owed_sync hnp hact hph hnoOwed hackf hao'
      (sendArm_of_eq (hsame .sendNext (by decide)) (hsame .sendUna (by decide))
        (hsame .sendMax (by decide)) (hsame .sendIss (by decide)) (hsame .resend (by decide))
        (synAck_send_arm h good hsent hmax1 hres0 hnext0))
  · exact fr _ (by decide) (synAck_receive_mss_ok h (hm.receive_mss_ok hft))
  · exact fr _ (by decide) (synAck_device_mss_sync h (hm.receive_mss_ok hft))
  · exact fr _ (by decide) (TcpLayerTopFrame.smss_le_send_mss_of_eq (synAck_congestion_mss h))
  · exact fr _ (by decide) (hnine _ (by simp [synAckNine]))
  · exact synAck_text_ack_allowance_sync hunack' (TcpLayerReplyWithheld.answered_of_taken htaken)
  · exact synAck_ack_owed_read (TcpLayerReplyWithheld.answered_of_taken htaken)
  · exact synAck_text_ack_timer_unacked hackt'
  · exact fr _ (by decide) (synAck_retrans_sync hunamax)
  · exact fr _ (by decide) (by
      show WindowProbeSync offered _ _
      rw [TcpLayerTopHandshakeSynSentEstKept.synAckInc_agreed, TcpLayerTopHandshakeSynSentEstKept.synAckInc_entries]
      exact TcpLayerTopHandshakeSynSentEstFields.synAck_window_probe_sync hnp hackf hact h.retrans unprobed)
  · exact fr _ (by decide) (hnine _ (by simp [synAckNine]))
  · exact fr _ (by decide) (synAck_retrans_timer_ge_lastSend hunamax)
  · exact synAck_last_send_rto hs hnp hact hackf hackv hackw
  · exact fr _ (by decide) (hnine _ (by simp [synAckNine]))
  · exact fr _ (by decide) (synAck_sent_before hs hnp hact hackf hmaxEq hackv hackw hv huna hmx
      hiss)
  · exact fr _ (by decide) (synAck_written_eq hm hst hnp huna0 hackv huna hmx hiss h.send_buffer)
  · exact fr _ (by decide) (synAck_send_buf_bytes hm hst hfin0 huna0 hackv huna hiss hfinr
      h.send_buffer)
  · exact synAck_text_recv_buf_bytes hnp htaken hsyn hfinx hpos hk hkd hd hest hrs hdata hlen'
      hbytes' hfinA hnextA hsigA
  · exact synAck_recv_early_bytes (by rw [hearlyA, hearly]; exact hearly0)
  · exact synAck_early_above_next (by rw [hearlyA, hearly]; exact hearly0)
  · exact synAck_kept_fin_backed hkf
  · exact fr _ (by decide) (synAck_rx_urgent_floor hnp hurg (by rw [hrecvUrg]; omega))
  · exact synAck_crossing_offers hest
  · apply synAck_early_fin_below_edge
    have e : offered.incarnation.recv_cold.early_fin = c.incarnation.recv_cold.early_fin :=
      congrArg (·.early_fin) h.recv_cold_rest
    rw [hA]; exact e.trans (synAck_early_fin_far hm hst hrfin0)
  · exact TcpLayerTopHandshakeSynSentEstKept.synAck_syn_ack_ts_stamps hm hst
  · have e : after.recv.edge = offered.recv.edge := by rw [hA]
    exact synAck_unacked_rx_le hm hst (by rw [hstA]; intro h0; cases h0)
      sync
      (by rw [e]; omega)
  · show StreamClosed deviceMtu _ _ _
    rw [TcpLayerTopHandshakeSynSentEstKept.synAckInc_entries]
    exact StreamClosed.estBurst hnoCong
      (by unfold twLive; simp only [show proj (entries inc.log) = inc.proto from rfl, TcpLayerTopHandshakeSynSentAgreedEventCommon.timeWait_false _ hnp, Bool.false_and])
      (TcpLayerTopHandshakeSynSentAgreedEventCommon.established_false _ hnp)
  · exact TcpLayerTopSackNewest.earlyLastNewest_of_len_zero (by simp [hearlyA, hearly, hearly0])
  · intro hft' _ _ hp
    have ha := (fr .alive_sync (by decide) (hnine .alive_sync (by simp [synAckNine])) hft').1
    rw [TcpLayerTopHandshakeSynSentEstKept.synAckInc_agreed,
      TcpLayerTopHandshakeSynSentEstKept.synAckInc_entries,
      TcpLayerTopHandshakeSynSentEstFields.keepAlivesUnanswered_estBurst _ _ _ hact] at ha
    omega

end

section
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- The match of the ESTABLISHED row `after` that `arrive_text` leaves for a
`<SYN,ACK>` with URG whose FIN, if any, lies outside the positions the log takes
(`hfinx`), text or not, as `synAck_plain_rowMatchesInc`, with RCV.UP `v` octets past SEG.SEQ + 1 (`hupv`, `hurgA`), the user signaled
exactly past offset 0 (`hsigA`) and the consumed mark at SEG.SEQ + 1. -/
theorem synAck_urg_rowMatchesInc {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {net : Network}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l es : List (CallsEv Msg)} {nm : Nat} {c offered after : conn.Conn Bf Rn} {inc : Inc Msg}
    {a' : Agreed} {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars}
    {urg : Option Nat}
    {mss : Option U16} {ws : Option U8} {sack : fictionet_proto_tcp.segment.Permitted}
    {seg : arrive.Seg} {shift : U8} {ack irs nxt ours smss edge : U64}
    {cgN : congestion.Congestion} {rttN : fictionet_core.rtt.Tcp} {kact : Bool}
    {bytes : Slice U8} {k : Nat}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hst : c.state = .SynSent)
    (hsent : c.send.iss.val < c.send.max.val) (hmax1 : c.send.max.val ≤ c.send.iss.val + 1)
    (huna0 : c.send.una = c.send.iss) (maxLim : c.send.max.val < seq.LIMIT.val)
    (hearly0 : c.early.len = 0#usize)
    (hrfin0 : c.recv.fin = false)
    (h : SynAckRowFacts bR bM eR eM c mss ws sack seg shift ack irs nxt ours smss cgN rttN kact
      offered)
    (good : ((ack <= c.incarnation.send.iss) || (ack > c.incarnation.send.max)) = false)
    (hrecv : offered.incarnation.recv = { c.incarnation.recv with
      next := nxt, edge := edge, irs := irs, urgent := nxt })
    (hearly : offered.early = c.early)
    (hnxt : nxt.val = irs.val + 1)
    (hedgeN : offered.recv.edge.val ≤ nxt.val + min c.recv_buffer.size.val 65535)
    -- the text stage
    (hA : after = { offered with
      changed := after.changed
      incarnation.ack_owed := after.ack_owed
      incarnation.timers := after.timers
      incarnation.cold_mask := after.cold_mask
      incarnation.recv := { offered.recv with
        next := after.recv.next, unacknowledged := after.recv.unacknowledged,
        urgent := after.recv.urgent }
      incarnation.recv_cold := after.recv_cold
      recv_buffer := after.recv_buffer
      reports := after.reports })
    (hrt : after.timers.retransmit = offered.timers.retransmit)
    (hts : after.recv_cold.ts_recent_at = offered.recv_cold.ts_recent_at)
    (hef : after.recv_cold.early_fin = offered.recv_cold.early_fin)
    (hinv : after.recv_cold.invalid_ack_at = offered.recv_cold.invalid_ack_at)
    -- the urgent pointer (`v` octets past SEG.SEQ + 1)
    {v : Nat}
    (hupv : rcvUpOffset a' (inc.proto ++ [.received x]) = some v)
    (hurgA : after.recv.urgent.val = irs.val + 1 + v)
    (hsigA : after.recv_cold.urgent_signaled = true ↔ 0 < v)
    (hconsA : after.recv_cold.consumed.val = irs.val + 1)
    (hnext' : after.recv.next.val = nxt.val + k)
    (hlen' : after.recv_buffer.len.val = k)
    (hbytes' : ∀ j, j < k →
      ringByteAt lwB after.recv_buffer j = UInt8.ofNat (bytes.val.getD (seg.at.val + j) 0#u8).val)
    (hunack' : after.recv.unacknowledged.val ≤ 1)
    (hackt' : after.timers.ack = seq.FAR ∨ 0 < after.recv.unacknowledged.val)
    (hao' : after.ack_owed = true)
    (hkf : keptPeerFin after = none)
    -- the log before the `<SYN,ACK>`
    (hnp : NoProc inc.proto)
    (hph : phase inc.agreed inc.proto = .synSent)
    (hfin0 : ourFinSeq inc.proto = none)
    (hrs : receivedStream (entries inc.log) = [])
    (hnoCong : ∀ j, congestionNow ((entries inc.log).take j) = none)
    (hsa0 : sentAcks inc.agreed inc.proto = [])
    -- the processed `<SYN,ACK>`
    (hact : x.d.action = .process) (hackf : x.seg.header.flags.ack = true)
    (hsyn : x.seg.header.flags.syn = true)
    (hfinx : (x.seg.header.flags.fin &&
      (synTextPositions x.seg.header.seq k).contains
        (x.seg.header.seq + UInt32.ofNat (x.seg.segLen - 1))) = false)
    (htaken : x.taken = true) (hq : x.d.queued = [])
    (hpos : receivePositions a' inc.proto x = synTextPositions x.seg.header.seq k)
    (hk : k < 2147483648) (hkd : k ≤ x.seg.data.length)
    (hd : x.seg.data.length < 4294967296)
    (hdata : ∀ j, j < k →
      x.seg.data.getD j 0 = UInt8.ofNat (bytes.val.getD (seg.at.val + j) 0#u8).val)
    (hackw : x.seg.header.ack = UInt32.ofNat ack.val)
    (hseqw : x.seg.header.seq = UInt32.ofNat irs.val)
    (hw : peerWindow x.seg 0 = (core.convert.num.FromU64U16.from seg.window).val)
    (hwin : UInt16.ofNat seg.window.val = x.seg.header.window)
    (hv : ValidTraceUntimed cfgOf secret net 0 a' (inc.proto ++ [.received x]))
    (hest : established a' (inc.proto ++ [.received x]) = true)
    -- SYN-SENT row facts (`SynSentFresh`), named
    (hnoOwed : owedReplies inc.agreed inc.proto = [])
    -- the nine fields of `synAckNine`, of the row before the text
    (hnine : ∀ f ∈ synAckNine,
      f.holds deviceMtu lwB lwE (l ++ es) nm offered (synAckInc inc a' x m rtt cg urg))
    (hres0 : c.incarnation.resend = conn.Resend.No) (hnext0 : c.send.next.val ≤ c.send.max.val) :
    RowMatchesInc deviceMtu lwB lwE (l ++ es) nm after (synAckInc inc a' x m rtt cg urg) := by
  have hsame := urg_part_same hA hrt hts hef hinv
  have fr : ∀ f : Fld, (∀ p ∈ f.rowReads, p ∉ urgChanged) →
      f.holds deviceMtu lwB lwE (l ++ es) nm offered (synAckInc inc a' x m rtt cg urg) →
      f.holds deviceMtu lwB lwE (l ++ es) nm after (synAckInc inc a' x m rtt cg urg) :=
    fun f hdj hf => Fld.row_frame f (fun p hp => hsame p (hdj p hp)) hf
  have hstA : after.state = .Established := by rw [hA]; exact h.state
  have hsendA : after.incarnation.send = offered.incarnation.send := by rw [hA]
  have hrecvA : after.incarnation.recv = { offered.incarnation.recv with
      next := after.recv.next, unacknowledged := after.recv.unacknowledged,
      urgent := after.recv.urgent } := by rw [hA]
  have hearlyA : after.early = offered.early := by rw [hA]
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
  have huna : offered.send.una = ack := by
    show offered.incarnation.send.una = ack; rw [hsend]
  have hmx : offered.send.max = c.send.max := by
    show offered.incarnation.send.max = c.incarnation.send.max; rw [hsend]
  have hiss : offered.send.iss = c.send.iss := by
    show offered.incarnation.send.iss = c.incarnation.send.iss; rw [hsend]
  have hfinr : offered.send.fin = c.send.fin := by
    show offered.incarnation.send.fin = c.incarnation.send.fin; rw [hsend]
  have hunamax : offered.send.una = offered.send.max := by
    rw [huna, hmx]
    apply UScalar.eq_of_val_eq
    rw [hackv, hmaxEq]
  have hst' : after.state = .Established ∨ after.state = .CloseWait := Or.inl hstA
  have hlisten : listens inc.log = false := (hm.live_sync hft).2 hst
  have hpf : peerFinSeq a' (inc.proto ++ [.received x]) = none :=
    peerFinSeq_synText' hnp htaken hfinx hpos hk hest
  have hak : x.seg.header.ack = (sndState inc.agreed inc.proto).una + 1 := by
    rw [hackw, hs.una, hackv, ofNat_succ]
  have hoff := TcpLayerTopHandshakeSynSentEstKept.ackedStreamOffset_synAck (a' := a') hnp hact hackf
    (by rw [hs.iss, hs.una]) hs.synAcked (by rw [hs.nxt, hs.una]) hak
  have hkept := TcpLayerTopHandshakeSynSentEstKept.synAck_fieldKept (deviceMtu := deviceMtu) (nm := nm) (l := l)
    (es := es) (m := m) (rtt := rtt) (cg := cg) (urg := urg) hnp hact hlisten hfin0
    (Or.inl hpf) hoff
  have hirsA : after.recv.irs = irs := by
    show after.incarnation.recv.irs = irs; rw [hrecvA, hrecv]
  have hfinA : after.recv.fin = false := by
    show after.incarnation.recv.fin = false; rw [hrecvA, hrecv]; exact hrfin0
  have hnextA : after.recv.next.val = after.recv.irs.val + 1 + k := by
    rw [hirsA, hnext', hnxt]
  have hrecvNext : offered.recv.next.val = offered.recv.irs.val + 1 := by
    show offered.incarnation.recv.next.val = offered.incarnation.recv.irs.val + 1
    rw [hrecv]; exact hnxt
  have hnextLe : offered.recv.next.val ≤ after.recv.next.val := by
    rw [hnext']
    show offered.incarnation.recv.next.val ≤ _
    rw [hrecv]; exact Nat.le_add_right _ _
  have hrow : ∀ p, p ∉ TcpLayerTopHandshakeSynSentEstStep.synAckTextChanged → p.Same c after :=
    fun p hp => Part.same_trans p (TcpLayerTopHandshakeSynSentEstMatch.synAck_parts_kept h p hp)
      (hsame p (fun hmem => hp (urgChanged_sub p hmem)))
  have hackA : after.send.iss.val < after.send.una.val ∧ after.send.una.val ≤ after.send.max.val := by
    have := TcpLayerTopHandshakeSynSentEstMatch.synAck_acked h good
    show after.incarnation.send.iss.val < after.incarnation.send.una.val ∧
      after.incarnation.send.una.val ≤ after.incarnation.send.max.val
    rw [hsendA]; exact this
  have unprobed := TcpLayerTopRowReads.no_probes_of_una_le_iss hm hft (by rw [hst]; nofun)
    (congrArg UScalar.val huna0).le
  have sync : Fld.rcv_sync.holds deviceMtu lwB lwE (l ++ es) nm after
      (synAckInc inc a' x m rtt cg urg) :=
    synAck_textOff_rcv_sync hnp htaken hfinx hpos hk hest hq hsa0 (by rw [hirsA]; exact hseqw)
      hnextA hfinA hkf
  refine TcpLayerTopHandshakeSynSentEstStep.synAck_rowMatchesInc hm hst hst' hrow ⟨rfl, rfl⟩ hkept
    hackA ?_
  intro f hf
  rw [TcpLayerTopHandshakeSynSentEstStep.synAckNeeds_bare] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact synAck_no_owed_rst hm hnp hact
  · exact fr _ (by decide) (hnine _ (by simp [synAckNine]))
  · exact synAck_phase_eq hst' hest
  · exact fr _ (by decide) (hnine _ (by simp [synAckNine]))
  · exact fr _ (by decide) (hnine _ (by simp [synAckNine]))
  · exact fr .repair_sack_sync (by decide) (fun _ => h.repair_sack_sync)
  · exact synAck_live_sync hm hst hst' hact hest
  · exact fr _ (by decide) (synAck_snd_sync hs hnp hact hackf hmaxEq hackv hackw hseqw hw
      (by rw [hmw]; exact Nat.zero_le _) hsend)
  · exact fr _ (by decide) (synAck_edge_sync hs hnp hact hackf hackv (by omega) hackw hw
      (by rw [TcpLayerTopHandshakeConnOps.fromU64U16_val]
          exact Nat.le_of_lt_succ (show seg.window.val < 65536 from seg.window.hBounds)) hsend)
  · exact sync
  · exact TcpLayerTopHandshakeSynSentWindow.syn_window_offered hm hst hnp hact hsyn synAckInc_proto hv hseqw hnxt sync
      (by show nxt.val ≤ after.recv.next.val; omega)
      (by show after.recv.edge.val ≤ _; rw [show after.recv.edge = offered.recv.edge by rw [hA]]; exact hedgeN)
  · exact fr _ (by decide) (synAck_rx_ack_window_sync hact hackf h.has_rx_ack_window
      (by show UInt16.ofNat offered.incarnation.last_rx_ack_window.val = _
          rw [h.last_rx_ack_window]; exact hwin))
  · exact synAck_text_rx_urgent_sync hrs hupv (by rw [hirsA]; exact hurgA) hsigA
  · exact fr _ (by decide) (hnine _ (by simp [synAckNine]))
  · exact ts_sync_of_next_le (fun p hp hne => hsame p (by
        revert hp hne
        cases p <;> decide)) hnextLe (hnine _ (by simp [synAckNine]))
  · exact fr _ (by decide) (hnine _ (by simp [synAckNine]))
  · intro _ _ active
    have oldEpoch : c.cc.cubic.epoch_active = true := by
      have kept := hrow .cubic (by decide)
      change _ = c.cc.cubic at kept
      rw [← kept]
      exact active
    have previous := (hm.cubic_sync hft (by rw [hst]; intro impossible; cases impossible) oldEpoch).2.2.2.1
    rw [huna0] at previous
    exfalso
    omega
  · exact fr _ (by decide) (hnine _ (by simp [synAckNine]))
  · exact synAck_owed_sync hnp hact hph hnoOwed hackf hao'
      (sendArm_of_eq (hsame .sendNext (by decide)) (hsame .sendUna (by decide))
        (hsame .sendMax (by decide)) (hsame .sendIss (by decide)) (hsame .resend (by decide))
        (synAck_send_arm h good hsent hmax1 hres0 hnext0))
  · exact fr _ (by decide) (synAck_receive_mss_ok h (hm.receive_mss_ok hft))
  · exact fr _ (by decide) (synAck_device_mss_sync h (hm.receive_mss_ok hft))
  · exact fr _ (by decide) (TcpLayerTopFrame.smss_le_send_mss_of_eq (synAck_congestion_mss h))
  · exact fr _ (by decide) (hnine _ (by simp [synAckNine]))
  · exact synAck_text_ack_allowance_sync hunack' (TcpLayerReplyWithheld.answered_of_taken htaken)
  · exact synAck_ack_owed_read (TcpLayerReplyWithheld.answered_of_taken htaken)
  · exact synAck_text_ack_timer_unacked hackt'
  · exact fr _ (by decide) (synAck_retrans_sync hunamax)
  · exact fr _ (by decide) (by
      show WindowProbeSync offered _ _
      rw [TcpLayerTopHandshakeSynSentEstKept.synAckInc_agreed, TcpLayerTopHandshakeSynSentEstKept.synAckInc_entries]
      exact TcpLayerTopHandshakeSynSentEstFields.synAck_window_probe_sync hnp hackf hact h.retrans unprobed)
  · exact fr _ (by decide) (hnine _ (by simp [synAckNine]))
  · exact fr _ (by decide) (synAck_retrans_timer_ge_lastSend hunamax)
  · exact synAck_last_send_rto hs hnp hact hackf hackv hackw
  · exact fr _ (by decide) (hnine _ (by simp [synAckNine]))
  · exact fr _ (by decide) (synAck_sent_before hs hnp hact hackf hmaxEq hackv hackw hv huna hmx
      hiss)
  · exact fr _ (by decide) (synAck_written_eq hm hst hnp huna0 hackv huna hmx hiss h.send_buffer)
  · exact fr _ (by decide) (synAck_send_buf_bytes hm hst hfin0 huna0 hackv huna hiss hfinr
      h.send_buffer)
  · exact synAck_textOff_recv_buf_bytes' hnp htaken hsyn hfinx hpos hk hkd hd hest hrs hdata hlen'
      hbytes' hfinA hnextA (fun _ => by rw [hirsA]; exact hconsA)
  · exact synAck_recv_early_bytes (by rw [hearlyA, hearly]; exact hearly0)
  · exact synAck_early_above_next (by rw [hearlyA, hearly]; exact hearly0)
  · exact synAck_kept_fin_backed hkf
  · exact synAck_text_rx_urgent_floor hrs hupv (by rw [hirsA]; omega) hsigA
  · exact synAck_crossing_offers hest
  · apply synAck_early_fin_below_edge
    have e : offered.incarnation.recv_cold.early_fin = c.incarnation.recv_cold.early_fin :=
      congrArg (·.early_fin) h.recv_cold_rest
    rw [hef]; exact e.trans (synAck_early_fin_far hm hst hrfin0)
  · exact TcpLayerTopHandshakeSynSentEstKept.synAck_syn_ack_ts_stamps hm hst
  · have e : after.recv.edge = offered.recv.edge := by rw [hA]
    exact synAck_unacked_rx_le hm hst (by rw [hstA]; intro h0; cases h0)
      sync
      (by rw [e]; omega)
  · show StreamClosed deviceMtu _ _ _
    rw [TcpLayerTopHandshakeSynSentEstKept.synAckInc_entries]
    exact StreamClosed.estBurst hnoCong
      (by unfold twLive; simp only [show proj (entries inc.log) = inc.proto from rfl, TcpLayerTopHandshakeSynSentAgreedEventCommon.timeWait_false _ hnp, Bool.false_and])
      (TcpLayerTopHandshakeSynSentAgreedEventCommon.established_false _ hnp)
  · exact TcpLayerTopSackNewest.earlyLastNewest_of_len_zero (by simp [hearlyA, hearly, hearly0])
  · intro hft' _ _ hp
    have ha := (fr .alive_sync (by decide) (hnine .alive_sync (by simp [synAckNine])) hft').1
    rw [TcpLayerTopHandshakeSynSentEstKept.synAckInc_agreed,
      TcpLayerTopHandshakeSynSentEstKept.synAckInc_entries,
      TcpLayerTopHandshakeSynSentEstFields.keepAlivesUnanswered_estBurst _ _ _ hact] at ha
    omega

end

end TcpLayerTopHandshakeSynSentEstTextRow

#print axioms TcpLayerTopHandshakeSynSentEstTextRow.synAck_plain_rowMatchesInc
#print axioms TcpLayerTopHandshakeSynSentEstTextRow.synAck_urg_rowMatchesInc
