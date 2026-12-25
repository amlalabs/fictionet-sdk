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
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.Text.Gate
import TcpLayer.Lemmas.Arrive.Text.Iw
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynSpec
import TcpLayer.Lemmas.Handshake.EstRxTrace.AnyAbortCallEstBurst
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base
import TcpLayer.Lemmas.Handshake.SynSent.Est.Facts.ArmIdleResult
import TcpLayer.Lemmas.Handshake.SynSent.Est.Facts.SynAckOfferedRowFacts
import TcpLayer.Lemmas.Handshake.SynSent.Est.Fields.SynAckAgreedSackSync
import TcpLayer.Lemmas.Handshake.SynSent.Est.Fields.SynAckEcnSync
import TcpLayer.Lemmas.Handshake.SynSent.Est.Fields.SynAckRxUrgentFloor
import TcpLayer.Lemmas.Handshake.SynSent.Est.Kept
import TcpLayer.Lemmas.Handshake.SynSent.Est.Row.SynAckedKept
import TcpLayer.Lemmas.Handshake.SynSent.Est.Row.TakeGeneralSynSentSynAckBare
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.Native.ArriveFinCloseWait
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.Native.ArriveTextSynAckFinIn
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.Recv.PeerOctetsSynText
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.Row.SynAckFinRowMatchesInc
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.Row.SynAckUnackedRxLe
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.SynAckOfferedReady
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.TakeGeneralSynSentSynAckText
import TcpLayer.Lemmas.Handshake.SynSent.Take
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Lemmas.Cookie.NoRebuilt

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopFrame
open TcpLayerArrive (bind_ok_inv ok_inj)
open TcpLayerTopHandshakeSynSentAgreedBase (NoProc)
open TcpLayerTopHandshakeSynSentEstKept (synAckInc)
open TcpLayerTopHandshakeSynSentEstFacts (SynAckRowFacts)
open TcpLayerTopHandshakeSynSentEstFields
open TcpLayerTopHandshakeSynSentEstTextRow (synAckNine)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentEstTextRun

section
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-! # SYN-SENT `<SYN,ACK>` carrying text: the row from the native run (`TcpLayerTopHandshakeSynSentEstTextRun`)

RFC 9293 section 3.10.7.3, SYN-SENT, fourth check, for a `<SYN,ACK>` with
text and neither URG nor FIN: "continue processing at the sixth step under
Section 3.10.7.4". `synAck_plain_run_rowMatchesInc` takes a run of
`arrive.Conn.arrive_syn_sent` through `synAck_after_facts` (the steps and the
row `offered` before the text), `arrive_text_synAck_plain` (the text taken from
RCV.NXT = SEG.SEQ + 1) and `synAck_plain_rowMatchesInc`.

The window: the row offers min(C >> s, 65535) << s before the text
(`offer_window_fresh` on the row `synAck_window_row` describes), the log trims
the text to the window our last SYN offered (`receivePositions_synText`), and
the two take the same octets when our SYN offered min(C, 65535)
(`synText_window`). That window is a named input (`hsynw`, the clause asked
for on the board).

`synAck_nine` gives the nine fields of `synAckNine` of the row before the
text, from the field lemmas of `TcpLayerTopHandshakeSynSentEstFields`.
-/

/-- The row `syn_acked` leaves in the steps of a `<SYN,ACK>`: RCV.NXT, the edge
and RCV.UP at SEG.SEQ + 1, IRS = SEG.SEQ, and the SYN-SENT row's receive
buffer. -/
theorem synAck_window_row (c : conn.Conn Bf Rn) (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (shift : U8)
    {heardRow agreedRow masked acked : conn.Conn Bf Rn} {irs nxt ack1 nx : U64}
    (shiftOk : shift.val ≤ 14)
    (hheard : alive.Conn.heard bR bM eR eM { c with owes := true } c.now = ok heardRow)
    (hagree : arrive.Conn.agree bR bM eR eM
        { heardRow with
          incarnation :=
            { heardRow.incarnation with
              last_ack_sent := nxt,
              recv := { heardRow.incarnation.recv with
                next := nxt, edge := nxt, irs := irs, urgent := nxt },
              recv_cold := { heardRow.incarnation.recv_cold with consumed := nxt } } }
        mss ws seg.stamps sack_perm shift = ok agreedRow)
    (hmasked : conn.Conn.refresh_cold_mask bR bM eR eM
        { agreedRow with
          incarnation :=
            { agreedRow.incarnation with
              agreed := TcpLayerTopHandshakeSynSentEstRow.synAckAgreed agreedRow.incarnation.agreed
                agreedRow.incarnation.ecn.enabled seg.flags } } = ok masked)
    (hacked : arrive.Conn.syn_acked bR bM eR eM
        { masked with
          incarnation :=
            { masked.incarnation with
              state := conn.State.Established,
              has_rx_ack_window := true,
              last_rx_ack_window := seg.window,
              send := { masked.incarnation.send with
                una := ack1,
                next := nx,
                window := core.convert.num.FromU64U16.from seg.window,
                wl1 := masked.incarnation.recv.irs,
                wl2 := ack1,
                max_window := core.convert.num.FromU64U16.from seg.window,
                taken := core.convert.num.FromU64U16.from seg.window,
                edge := core.num.U64.saturating_add ack1 (core.convert.num.FromU64U16.from seg.window) } } } seg = ok acked) :
    acked.incarnation.recv = { c.incarnation.recv with
      next := nxt, edge := nxt, irs := irs, urgent := nxt } ∧
    acked.recv_buffer = c.recv_buffer := by
  have k0 : TcpLayerTopHandshakeSynSentEstRow.Kept { c with owes := true } heardRow :=
    TcpLayerTopHandshakeSynSentEstRow.heard_kept bR bM eR eM _ _ _ hheard
  obtain ⟨a, ha, -, -, -, -, -, -, -, -, -, -, -, -, -, -, a_recv, -, -, -, -, -, -, -, -, -, -, -, -,
      -, a_rbuf, -⟩ :=
    TcpLayerTopHandshakeConnOps.agree_spec bR bM eR eM _ mss ws seg.stamps sack_perm shift shiftOk
  rw [hagree] at ha
  obtain rfl := ok_inj ha
  obtain ⟨mask, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result bR bM eR eM _ masked hmasked
  have k3 := TcpLayerTopHandshakeSynSentEstRow.syn_acked_kept bR bM eR eM _ _ seg hacked
  have recvA : agreedRow.incarnation.recv = { c.incarnation.recv with
      next := nxt, edge := nxt, irs := irs, urgent := nxt } := by
    have hr : heardRow.incarnation.recv = c.incarnation.recv := k0.recv
    refine a_recv.trans ?_
    dsimp only
    rw [hr]
  refine ⟨?_, k3.recv_buffer.trans (a_rbuf.trans k0.recv_buffer)⟩
  rw [k3.recv]
  exact recvA

/-- The nine fields of `synAckNine` of the ESTABLISHED row `row` a `<SYN,ACK>`
leaves before its text (`SynAckRowFacts`), against the record after it: the
premises of `TcpLayerTopHandshakeSynSentEstTen.synAck_ten` without those only
`rcv_sync` reads (which are about the text). -/
theorem synAck_nine {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg} {a' : Agreed}
    {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars} {urg : Option Nat}
    {c : conn.Conn Bf Rn} {mss : Option U16} {ws : Option U8}
    {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {shift : U8}
    {ack irs nxt ours smss : U64} {cg' : congestion.Congestion}
    {rtt' : fictionet_core.rtt.Tcp} {kact : Bool} {row : conn.Conn Bf Rn}
    {dataRtt : fictionet_core.rtt.Tcp}
    -- the SYN-SENT row and its match
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (hst : c.state = .SynSent)
    (hs : SynSentSnd c inc)
    (hmax : c.send.max.val = c.send.iss.val + 1) (huna0 : c.send.una = c.send.iss)
    (htsb : c.send_cold.ts_bytes.val = 0)
    (htsat : c.send_cold.ts_bytes_at.val ≤ c.now.val)
    (hprev : c.send_cold.prev_loss_end = 0#u64)
    (hece : c.ecn.ece_owed = false) (hhold : c.ecn.timer_hold = false)
    (hdata : fictionet_core.rtt.Tcp.begin_data c.incarnation.rtt = ok dataRtt)
    (hcfg : c.incarnation.rtt_config =
      { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64,
        maximum := some 60000#u64 })
    -- the native steps
    (h : SynAckRowFacts bR bM eR eM c mss ws sack seg shift ack irs nxt ours smss cg' rtt' kact row)
    (hack : ack.val = c.send.iss.val + 1)
    (hle : nxt.val ≤ row.recv.next.val)
    (hedge : row.recv.edge.val - nxt.val ≤ 1073741824)
    (heq : row.send.una = row.send.max)
    (hcgv : cg.cwnd = row.congestion.cwnd.val ∧ cg.ssthresh = row.congestion.ssthresh.val ∧
      cg.smss = row.congestion.mss.val)
    (hobs : (rtt = none ∧ row.rtt = dataRtt) ∨
      ∃ (r : Nat) (obs : RttSpec.Tcp.Sample)
        (valid : (RttProofs.config c.incarnation.rtt_config).Valid),
        rtt = some r ∧ obs.Eligible ∧ obs.acknowledgedAt - obs.sentAt = r ∧
        RttProofs.tcp row.rtt = RttSpec.FiniteTcp.observe
          ⟨RttProofs.config c.incarnation.rtt_config, valid⟩ (RttProofs.tcp dataRtt) obs)
    -- the log before the `<SYN,ACK>`
    (hnp : NoProc inc.proto)
    (hbytes : ∀ t, bytesSent inc.proto t = 0)
    (hno_loss : ∀ e ∈ entries inc.log, ∀ ti y, e ≠ Entry.lossDetected ti y)
    (hrp : ∀ rp, rtoRecoveryPoint inc.agreed (entries inc.log) = some rp →
      rp = UInt32.ofNat (c.send.iss.val + 1))
    (hcn : congestionNow (entries inc.log) = none)
    (hcont : RttSpec.Precision.ContainsEstimate (RttProofs.tcp c.incarnation.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate)
    -- the log after it
    (ha : a' = synAckSpecAgreed c mss ws shift seg)
    (hno : NoPendingEndpointObligations tcpEndpointConfig a'
      (entries inc.log ++ TcpLayerTopHandshakeEstRxTrace.estBurst Msg x m rtt cg urg)
      inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt))
    (hest : established a' (inc.proto ++ [.received x]) = true)
    (hacks : acksNew a' inc.proto x = true)
    -- the processed `<SYN,ACK>`
    (hact : x.d.action = .process) (hackf : x.seg.header.flags.ack = true)
    (hsyn : x.seg.isSyn = true)
    (hce : x.d.ceHonored = false)
    (hxt : x.t = c.now.val)
    (hws : OptionChoice x.seg.wsValues (ws.map (·.val)))
    (hsp : TcpSegmentRfc.isYes sack = x.seg.hasSackPermitted)
    (htsv : x.d.tsVal = seg.stamps.map (fun p => UInt32.ofNat p.1.val))
    (hlas : UInt32.ofNat nxt.val = x.seg.header.seq + 1)
    (hackw : x.seg.header.ack = UInt32.ofNat ack.val)
    (hwin : x.seg.header.window.toNat = seg.window.val)
    (hflags : x.seg.isEcnSetupSynAck =
      (((seg.flags &&& arrive.ECE) != 0#u8) && !((seg.flags &&& arrive.CWR) != 0#u8)))
    (hts : seg.stamps.isSome = true → x.seg.tsValues ≠ []) :
    ∀ f ∈ synAckNine, f.holds deviceMtu lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
  intro f hf
  simp only [synAckNine, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact synAck_no_pending_obl (by exact_flag hno)
  · exact synAck_agreed_scaling_sync h hnp hact hsyn hws hts
  · exact synAck_agreed_sack_sync h hnp hact hsyn hsp
      (fun s hs => (hm.syn_sent_syns hst s hs).2.2.2.2.2)
  · exact synAck_agreed_sync h (hm.receive_mss_ok (by rw [hst]; trivial)) ha hnp hackf
  · exact synAck_ts_sync h hnp hact hsyn htsv hlas hxt hbytes htsb htsat hle hedge
  · exact synAck_cong_sync h (hm.receive_mss_ok (by rw [hst]; trivial)) ha hs hnp hact hackf hack hackw hacks hno_loss hrp hcgv hprev hwin heq
  · exact synAck_ecn_sync hm hst h hs hnp hact hackf hsyn hmax hack hackw hcn hce hece hhold hflags
  · exact synAck_alive_sync hm hst h hnp hact huna0 hxt
  · exact (synAck_rto_sync hm hst hnp hest hdata hcfg hcont hobs).1
  · exact synAck_karn_sync (synAck_karn_off hm hst h hmax hack) heq

/-- As `synAck_plain_run_rowMatchesInc`, for a `<SYN,ACK>` with FIN and no URG
whose text and FIN fit the window our SYN offered (`hfinIn`; RFC 9293 section
3.10.7.4, eighth check): the row `after` is CLOSE-WAIT. `hac`: no CLOSE was
called and no FIN of ours sent before the `<SYN,ACK>`. Also: the text and the
FIN change only the receive side, the receive buffer, the timers and the ACK
owed of the row before the text (`offered`), and owe the ACK. -/
theorem synAck_fin_run_rowMatchesInc {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {net : Network}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c after : conn.Conn Bf Rn} {inc : Inc Msg}
    {a' : Agreed} {x : Rx} {m : RecvMore}
    {urg : Option Nat}
    {mss : Option U16} {ws : Option U8} {sack : fictionet_proto_tcp.segment.Permitted}
    {seg : arrive.Seg} {bytes : Slice U8} {shift : U8} {ack : U64} {rep : arrive.Reply}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hst : c.state = .SynSent)
    (hsent : c.send.iss.val < c.send.max.val) (hmax1 : c.send.max.val ≤ c.send.iss.val + 1)
    (huna0 : c.send.una = c.send.iss) (maxLim : c.send.max.val < seq.LIMIT.val)
    (hearly0 : c.early.len = 0#usize) (hrbuf0 : c.recv_buffer.len = 0#usize)
    (hrfin0 : c.recv.fin = false)
    (far : c.incarnation.recv_cold.early_fin = seq.FAR)
    (hwf : RingWf lwB c.recv_buffer)
    (hvalid : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hbnd : (RttProofs.tcp c.incarnation.rtt).Bounded)
    (ackSet : ((seg.flags &&& arrive.ACK) != 0#u8) = true)
    (lifted : seq.lift_seq c.send.una seg.ack = ok ack)
    (good : ((ack <= c.send.iss) || (ack > c.send.max)) = false)
    (echoOk : TcpEffect.echoesUnsent c seg.stamps = false)
    (accepts : ((c.send.una < ack) && (ack <= c.send.max)) = true)
    (noRst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (room : ∀ v, arrive.Conn.send_mss_for bR bM eR eM { c with owes := true } mss
      (core.option.Option.is_some seg.stamps) = ok v → v ≠ 0#u64)
    (shiftOk : shift.val ≤ 14)
    (hshiftC : shift.val = tcpShiftFor (lwB.view c.recv_buffer.storage).length)
    (hfit : seg.at.val + seg.text.val ≤ bytes.length)
    (hrun : arrive.Conn.arrive_syn_sent bR bM eR eM c mss ws sack seg bytes shift = ok (rep, after))
    (urgClear : ((seg.flags &&& arrive.URG) != 0#u8) = false)
    (finSet : ((seg.flags &&& arrive.FIN) != 0#u8) = true)
    (htext65 : seg.text.val < 65535)
    (hfinIn : seg.text.val < min (lwB.view c.recv_buffer.storage).length 65535)
    -- the log before the `<SYN,ACK>`
    (hnp : NoProc inc.proto)
    (hph : phase inc.agreed inc.proto = .synSent)
    (hfin0 : ourFinSeq inc.proto = none)
    (hrs : receivedStream (entries inc.log) = [])
    (hnoCong : ∀ j, congestionNow ((entries inc.log).take j) = none)
    (hsa0 : sentAcks inc.agreed inc.proto = [])
    (hac : activeClose a' (inc.proto ++ [.received x]) = false)
    (hsynw : ∃ syn, (ourSyns inc.proto).getLast? = some syn ∧
      syn.header.window.toNat = min (lwB.view c.recv_buffer.storage).length 65535)
    -- the processed `<SYN,ACK>`
    (hact : x.d.action = .process) (hackf : x.seg.header.flags.ack = true)
    (hsyn : x.seg.header.flags.syn = true) (hfinx : x.seg.header.flags.fin = true)
    (htaken : x.taken = true) (hq : x.d.queued = [])
    (hdlen : x.seg.data.length = seg.text.val)
    (hdata : ∀ j, j < seg.text.val →
      x.seg.data.getD j 0 = UInt8.ofNat (bytes.val.getD (seg.at.val + j) 0#u8).val)
    (hackw : x.seg.header.ack = UInt32.ofNat ack.val)
    (hseq : x.seg.header.seq = UInt32.ofNat seg.seq.val)
    (hw : peerWindow x.seg 0 = (core.convert.num.FromU64U16.from seg.window).val)
    (hwin : UInt16.ofNat seg.window.val = x.seg.header.window)
    (hv : ValidTraceUntimed cfgOf secret net 0 a' (inc.proto ++ [.received x]))
    (hest : established a' (inc.proto ++ [.received x]) = true)
    -- SYN-SENT row facts (`SynSentFresh`), named
    (hackFar : c.timers.ack = seq.FAR)
    (hunack : c.recv.unacknowledged = 0#u8)
    (hnoOwed : owedReplies inc.agreed inc.proto = [])
    (hres0 : c.incarnation.resend = conn.Resend.No) (hnext0 : c.send.next.val ≤ c.send.max.val) :
    rep = .None ∧ after.state = .CloseWait ∧ after.recv.fin = true ∧
      ∃ (offered : conn.Conn Bf Rn) (irs nxt ours smss : U64) (cgN : congestion.Congestion)
        (rttN : fictionet_core.rtt.Tcp) (kact : Bool),
        SynAckRowFacts bR bM eR eM c mss ws sack seg shift ack irs nxt ours smss cgN rttN kact
          offered ∧
        irs.val = seq.CYCLE.val + seg.seq.val ∧ nxt.val = irs.val + 1 ∧
        offered.recv.next = nxt ∧ offered.recv.edge.val - nxt.val ≤ 1073741824 ∧
        after.incarnation.congestion = offered.incarnation.congestion ∧
        after.incarnation.rtt = offered.incarnation.rtt ∧
        after.generation = offered.generation ∧ after.ends = offered.ends ∧
        after.now = offered.now ∧ after.reports = offered.reports ∧
        after.retrans = offered.retrans ∧
        (after.cold_mask.val &&& conn.COLD_DEFERRED.val) =
          (offered.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
        (after.cold_mask.val &&& conn.COLD_LIMITED.val) =
          (offered.cold_mask.val &&& conn.COLD_LIMITED.val) ∧
        (after.cold_mask.val &&& conn.COLD_IW.val) =
          (offered.cold_mask.val &&& conn.COLD_IW.val) ∧
        after.send_buffer = offered.send_buffer ∧ smss.val ≤ 65535 ∧
        offered.recv.fin = false ∧
        after.send = offered.send ∧ after.send_cold = offered.send_cold ∧
        after.agreed = offered.agreed ∧ after.keep_alive_ms = offered.keep_alive_ms ∧
        after.probes_unanswered = offered.probes_unanswered ∧ after.ecn = offered.ecn ∧
        after.challenge = offered.challenge ∧ after.probe_answered = offered.probe_answered ∧
        after.karn = offered.karn ∧
        after.incarnation.last_send = offered.incarnation.last_send ∧
        after.sacked = offered.sacked ∧ after.ack_owed = true ∧
        after.isn = offered.isn ∧ after.timers.retransmit = offered.timers.retransmit ∧
        after.incarnation.resend = offered.incarnation.resend ∧
        after.settings.reports = offered.settings.reports ∧
        after.flight = offered.flight ∧
        (∀ {es : List (CallsEv Msg)} {rtt : Option Nat} {cg : CongestionVars},
          (∀ f ∈ synAckNine,
            f.holds deviceMtu lwB lwE (l ++ es) nm offered (synAckInc inc a' x m rtt cg urg)) →
          RowMatchesInc deviceMtu lwB lwE (l ++ es) nm after (synAckInc inc a' x m rtt cg urg)) := by
  obtain ⟨rfl, heardRow, agreedRow, masked, acked, offered, irs, nxt, hheard, hirsv, hnxtv, hagree,
    hmasked, hack1, hacked, hoffered, -, -, lower, upper, stage, -⟩ :=
    TcpLayerTopHandshakeSynSentEstText.synAck_after_facts bR bM eR eM lwB lwE c mss ws sack seg
      bytes shift ack ackSet lifted good echoOk accepts noRst synSet room shiftOk hrfin0 hearly0 far hwf
      (by omega) hfit hrun
  have htextual : TcpLayerTopHandshakeSynSentEstText.Textual seg = true := by
    unfold TcpLayerTopHandshakeSynSentEstText.Textual
    simp [finSet]
  have htextRun : arrive.Conn.arrive_text bR bM eR eM offered seg bytes = ok after := by
    unfold TcpLayerTopHandshakeSynSentEstText.SynAckTextStage at stage
    rw [htextual] at stage
    exact stage
  obtain ⟨ours, smss, cgN, rttN, kact, hf, -⟩ :=
    TcpLayerTopHandshakeSynSentEstFacts.synAck_offered_rowFacts bR bM eR eM c mss ws sack seg
      shift ack hst hmax1 good shiftOk hvalid hbnd lifted hheard hagree hmasked hack1 rfl hacked
      hoffered
      (fun v hv => room v (by rw [TcpEffect.send_mss_for_eq] at hv ⊢; exact hv))
  obtain ⟨-, edge, o_st, -, o_recv, o_ackow, -, -, -, -, -, o_mss, -, o_rs, -, o_early, o_rbuf, -⟩ :=
    TcpLayerTopHandshakeSynSentEstRow.synAck_offered_facts bR bM eR eM c mss ws sack seg shift ack
      shiftOk lifted hheard hagree hmasked hack1 rfl hacked hoffered
  have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  have hlim : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  have hseqb : seg.seq.val < 4294967296 := by have := seg.seq.hBounds; simpa using this
  have nxtBound : nxt.val < 2 ^ 34 := by omega
  -- The window the row offers before the text.
  obtain ⟨yrecv, ybuf⟩ := synAck_window_row c mss ws sack seg shift shiftOk hheard hagree hmasked
    hacked
  set Y := { acked with
      incarnation := { acked.incarnation with
        ack_owed := true, timers := TcpEffect.waitTimers acked },
      changed := true }
    with hY
  obtain ⟨e0, hshape⟩ := TcpLayerTopHandshakeSynSentEstRow.offer_window_shape bR bM eR eM _ _ hoffered
  have hYagreed : Y.agreed = offered.agreed := by rw [hshape]
  obtain ⟨e', hwrun, he'⟩ := TcpLayerTopHandshakeSynSentEstTextNative.offer_window_fresh lwB Y
    (by show RingWf lwB acked.recv_buffer; rw [ybuf]; exact hwf)
    (by show acked.recv_buffer.len = 0#usize; rw [ybuf]; exact hrbuf0)
    (by show acked.incarnation.recv.edge = acked.incarnation.recv.next; rw [yrecv])
    (by show acked.incarnation.recv.next.val < 2 ^ 34; rw [yrecv]; exact nxtBound)
    (by rw [hYagreed]; exact o_rs)
  rw [hwrun] at hoffered
  have hoff := ok_inj hoffered
  have hedgeEq : offered.recv.edge = e' := by rw [← hoff]
  have hnextO : offered.recv.next = nxt := by
    show offered.incarnation.recv.next = nxt; rw [o_recv]
  set C := (lwB.view c.recv_buffer.storage).length with hC
  have hYcap : (lwB.view Y.recv_buffer.storage).length = C := by
    show (lwB.view acked.recv_buffer.storage).length = _; rw [ybuf]
  have hYnext : Y.recv.next = nxt := by
    show acked.incarnation.recv.next = nxt; rw [yrecv]
  -- The receive shift after `agree`: 0, or the one `shift_for` picks.
  have hshiftO : offered.agreed.receive_shift =
      (TcpLayerTopHandshakeSynSentEstFacts.agreeWs ws shift).2.1 := by
    show offered.incarnation.agreed.receive_shift = _
    rw [hf.agreed, TcpLayerTopHandshakeSynSentEstRow.synAckAgreed_receive_shift]
  set s := offered.agreed.receive_shift.val with hs_def
  have hsCases : s = 0 ∨ s = tcpShiftFor C := by
    rw [hs_def, hshiftO]
    unfold TcpLayerTopHandshakeSynSentEstFacts.agreeWs
    cases ws with
    | none => exact Or.inl rfl
    | some _ => exact Or.inr hshiftC
  have hW : offered.recv.edge.val - offered.recv.next.val = min (C / 2 ^ s) 65535 * 2 ^ s := by
    rw [hedgeEq, he', hYcap, hYnext, hnextO, hYagreed, ← hs_def]
    omega
  have hWC : min (C / 2 ^ s) 65535 * 2 ^ s ≤ C :=
    le_trans (Nat.mul_le_mul_right _ (Nat.min_le_left _ _)) (Nat.div_mul_le_self _ _)
  -- The text stage.
  have synFlag : (TcpProtoSpec.Flags.ofNat seg.flags.val).syn = true := by
    have h1 := TcpLayerArrive.has_syn seg.flags
    rw [TcpLayerHas.has_eq] at h1
    rw [← ok_inj h1]; exact synSet
  have urgFlag : (TcpProtoSpec.Flags.ofNat seg.flags.val).urg = false := by
    have h1 := TcpLayerArrive.has_urg seg.flags
    rw [TcpLayerHas.has_eq] at h1
    rw [← ok_inj h1]; exact urgClear
  have finFlag : (TcpProtoSpec.Flags.ofNat seg.flags.val).fin = true := by
    have h1 := TcpLayerArrive.has_fin seg.flags
    rw [TcpLayerHas.has_eq] at h1
    rw [← ok_inj h1]; exact finSet
  have hbufO : offered.recv_buffer = c.recv_buffer := o_rbuf
  have hlenO : offered.recv_buffer.len.val = 0 := by rw [hbufO, hrbuf0]; rfl
  have hinW : seg.text.val < offered.recv.edge.val - offered.recv.next.val := by
    rw [hW]
    exact (TcpLayerTopHandshakeSynSentEstTextNative.synText_window C s seg.text.val hsCases
      htext65).2.mpr hfinIn
  obtain ⟨hA, hnextA, hlenA, -, -, hnewA, hunackA, hrtA, hdefA⟩ :=
    TcpLayerTopHandshakeSynSentEstTextNative.arrive_text_synAck_finIn lwB o_st
      (by rw [o_early]; exact hearly0)
      (by show offered.incarnation.recv.fin = false; rw [o_recv]; exact hrfin0)
      (by show offered.incarnation.recv.next.val = _; rw [o_recv]; dsimp only; omega)
      synFlag urgFlag finFlag (by rw [hbufO]; exact hwf)
      (by rw [hW, hbufO, hrbuf0]; show _ ≤ C - 0; omega) hinW
      (by show offered.incarnation.recv.edge.val < seq.LIMIT.val; rw [hlim]; omega) hfit htextRun
  -- The log's reading: the text and the FIN, all in the window our SYN offered.
  obtain ⟨syn, hlast, hsynwin⟩ := hsynw
  have hlenx : x.seg.segLen = seg.text.val + 2 := by
    unfold Segment.segLen; rw [hsyn, hfinx, hdlen]; rfl
  have hpos : receivePositions a' inc.proto x =
      TcpLayerTopHandshakeSynSentEstTextRecv.synTextPositions x.seg.header.seq (seg.text.val + 1) := by
    rw [TcpLayerTopHandshakeSynSentEstTextRecv.receivePositions_synSeg (n := seg.text.val + 1) hnp
      hlenx hlast (by omega), hsynwin]
    congr 1
    omega
  have hunackO : offered.recv.unacknowledged = 0#u8 := by
    show offered.incarnation.recv.unacknowledged = _; rw [o_recv]; exact hunack
  have hsat : (core.num.U8.saturating_add (0#u8 : U8) 1#u8).val = 1 := by
    rw [core.num.U8.saturating_add_val_eq]
    simp only [U8.max, UScalar.max, UScalar.cMax, U8.numBits, UScalarTy.numBits]
    rfl
  have hun1 : after.recv.unacknowledged.val ≤ 1 := by
    rcases hunackA with ⟨h1, -⟩ | h1
    · rw [h1, hunackO]; decide
    · rw [h1, hunackO, hsat]
  have hackt : after.timers.ack = seq.FAR ∨ 0 < after.recv.unacknowledged.val := by
    rcases hunackA with ⟨-, h1⟩ | h1
    · left
      rw [h1]
      show offered.incarnation.timers.ack = _
      rw [hf.ack_timer]; exact hackFar
    · right; rw [h1, hunackO, hsat]; decide
  have hseqw : x.seg.header.seq = UInt32.ofNat irs.val := by
    rw [hseq, hirsv, hcyc]
    apply UInt32.toNat_inj.mp
    simp only [UInt32.toNat_ofNat']
    omega
  set mid : conn.Conn Bf Rn := { offered with
      changed := true
      incarnation.ack_owed := true
      incarnation.timers := after.timers
      incarnation.cold_mask := after.cold_mask
      incarnation.recv := { offered.recv with
        next := after.recv.next, unacknowledged := after.recv.unacknowledged, fin := true }
      incarnation.keep_alive_at := after.keep_alive_at
      incarnation.user_timeout_at := after.user_timeout_at
      recv_buffer := after.recv_buffer
      early := { offered.early with len := 0#usize, dropped := 0#u64 } } with hmid
  have hAM : after = { mid with incarnation.state := .CloseWait } := by rw [hA]
  refine ⟨rfl, by rw [hAM], by rw [hAM, hmid], offered, irs, nxt, ours, smss, cgN, rttN, kact, hf,
    hirsv, hnxtv, hnextO,
    by have hpow : (65535 * 2 ^ 14 : Nat) = 1073725440 := rfl
       show offered.incarnation.recv.edge.val - nxt.val ≤ _; omega,
    by rw [hA], by rw [hA], by rw [hA], by rw [hA], by rw [hA], by rw [hA], by rw [hA], hdefA,
    TcpLayerTopArriveTextGate.arrive_text_bit bR bM eR eM offered after seg bytes
      (by rw [hf.state]; intro e; cases e) htextRun,
    (TcpLayerTopArriveTextIw.arrive_text_iw_buf bR bM eR eM offered after seg bytes
      (by rw [hf.state]; intro e; cases e) htextRun (by rw [hAM]; trivial)).1,
    (TcpLayerTopArriveTextIw.arrive_text_iw_buf bR bM eR eM offered after seg bytes
      (by rw [hf.state]; intro e; cases e) htextRun (by rw [hAM]; trivial)).2,
    by rw [hf.agreed, (TcpLayerTopHandshakeSynSentEstFields.synAckAgreed_fields _ _ _).1] at o_mss
       exact o_mss,
    by show offered.incarnation.recv.fin = false; rw [o_recv]; exact hrfin0,
    by rw [hA], by rw [hA], by rw [hA], by rw [hA],
    by rw [hA], by rw [hA], by rw [hA], by rw [hA],
    by rw [hA], by rw [hA], by rw [hA], by rw [hA],
    by rw [hA], hrtA, by rw [hA], by rw [hA], by rw [hA],
    fun hnine => ?_⟩
  rw [hAM]
  exact TcpLayerTopHandshakeSynSentEstTextRow.synAck_fin_rowMatchesInc (hnoCong := hnoCong) (bytes := bytes) (mid := mid)
    hm hst hsent hmax1 huna0 maxLim hf good o_recv hnxtv
    (by have hpow : (65535 * 2 ^ 14 : Nat) = 1073725440 := rfl; show offered.incarnation.recv.edge.val - nxt.val ≤ _; omega) rfl hrtA
    (by show after.recv.next.val = _; rw [hnextA, hnextO])
    (by show after.recv_buffer.len.val = _; rw [hlenA, hlenO]; omega)
    (fun j hj => by
      have := hnewA j hj
      rw [hlenO, Nat.zero_add] at this
      exact this)
    hun1 hackt hnp hph hfin0 hrs hsa0 hac hact hackf hsyn hfinx htaken hq hdlen hlenx
    hpos (by omega)
    (fun j hj => hdata j hj) hackw hseqw hw hwin hv hest hnoOwed hnine (hres0 := hres0) (hnext0 := hnext0)

end

end TcpLayerTopHandshakeSynSentEstTextRun

#print axioms TcpLayerTopHandshakeSynSentEstTextRun.synAck_window_row
#print axioms TcpLayerTopHandshakeSynSentEstTextRun.synAck_nine
#print axioms TcpLayerTopHandshakeSynSentEstTextRun.synAck_fin_run_rowMatchesInc
