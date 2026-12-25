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
import TcpLayer.Effect.Arrive.ArriveText
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Event.Common
import TcpLayer.Lemmas.Handshake.SynSent.Est.Facts.ArmIdleResult
import TcpLayer.Lemmas.Handshake.SynSent.Est.Facts.SynAckOfferedRowFacts
import TcpLayer.Lemmas.Handshake.SynSent.Est.Fields.SynAckRxUrgentFloor
import TcpLayer.Lemmas.Handshake.SynSent.Est.Kept
import TcpLayer.Lemmas.Handshake.SynSent.Est.Row.SynAckedKept
import TcpLayer.Lemmas.Handshake.SynSent.Est.Row.TakeGeneralSynSentSynAckBare
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.Native.ArriveFinCloseWait
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.Native.ArriveTextSynAckFinIn
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.Recv.PeerOctetsSynText
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.Row.SynAckPlainRowMatchesInc
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.Row.SynAckUnackedRxLe
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.Run.SynAckFinRunRowMatchesInc
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.SynAckOfferedReady
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.TakeGeneralSynSentSynAckText
import TcpLayer.Lemmas.Handshake.SynSent.Take
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has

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

/-- As `synAck_plain_run_rowMatchesInc`, for a `<SYN,ACK>` with URG and no FIN
or a FIN at or past the window our SYN offered (`finOk`; the FIN is not taken),
with text or none (RFC 9293 section 3.10.7.4, sixth check: RCV.UP := max(RCV.UP,
SEG.UP), the user signaled when the urgent data is not yet consumed); the
segment's urgent field is `hurgw`. Also: the IRS and RCV.NXT, the text run on
the row before the text, and the urgent report queued (with SEG.UP - 1 octets
of urgent data when SEG.UP is at least 2, none otherwise). -/
theorem synAck_urg_run_rowMatchesInc {Secret : Type} {cfgOf : Secret → LocalConfig}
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
    (urgSet : ((seg.flags &&& arrive.URG) != 0#u8) = true)
    (finOk : (((seg.flags &&& arrive.FIN) != 0#u8) = false ∧ x.seg.header.flags.fin = false) ∨
      (((seg.flags &&& arrive.FIN) != 0#u8) = true ∧ x.seg.header.flags.fin = true ∧
        min (lwB.view c.recv_buffer.storage).length 65535 ≤ seg.text.val))
    (htext65 : seg.text.val < 65535)
    -- the log before the `<SYN,ACK>`
    (hnp : NoProc inc.proto)
    (hph : phase inc.agreed inc.proto = .synSent)
    (hfin0 : ourFinSeq inc.proto = none)
    (hrs : receivedStream (entries inc.log) = [])
    (hnoCong : ∀ j, congestionNow ((entries inc.log).take j) = none)
    (hsa0 : sentAcks inc.agreed inc.proto = [])
    (hsynw : ∃ syn, (ourSyns inc.proto).getLast? = some syn ∧
      syn.header.window.toNat = min (lwB.view c.recv_buffer.storage).length 65535)
    -- the processed `<SYN,ACK>`
    (hact : x.d.action = .process) (hackf : x.seg.header.flags.ack = true)
    (hurg : x.seg.header.flags.urg = true)
    (hurgw : x.seg.header.urgent.toNat = seg.urgent.val)
    (hsyn : x.seg.header.flags.syn = true)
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
    (hsig : c.recv_cold.urgent_signaled = false)
    (hnoOwed : owedReplies inc.agreed inc.proto = [])
    (hres0 : c.incarnation.resend = conn.Resend.No) (hnext0 : c.send.next.val ≤ c.send.max.val) :
    rep = .None ∧ after.state = .Established ∧
      ∃ (offered : conn.Conn Bf Rn) (irs nxt ours smss : U64) (cgN : congestion.Congestion)
        (rttN : fictionet_core.rtt.Tcp) (kact : Bool),
        SynAckRowFacts bR bM eR eM c mss ws sack seg shift ack irs nxt ours smss cgN rttN kact
          offered ∧
        irs.val = seq.CYCLE.val + seg.seq.val ∧ nxt.val = irs.val + 1 ∧
        offered.recv.next = nxt ∧ offered.recv.edge.val - nxt.val ≤ 1073741824 ∧
        after.incarnation.congestion = offered.incarnation.congestion ∧
        after.incarnation.rtt = offered.incarnation.rtt ∧
        arrive.Conn.arrive_text bR bM eR eM offered seg bytes = ok after ∧
        after.recv.next.val < seq.LIMIT.val ∧
        (2 ≤ seg.urgent.val →
          after.reports =
            { c.reports with
              urgent := true, urgent_remaining := after.reports.urgent_remaining, pending := true } ∧
          after.reports.urgent_remaining.val = seg.urgent.val - 1) ∧
        (seg.urgent.val < 2 → after.reports = c.reports) ∧ smss.val ≤ 65535 ∧
        offered.recv.fin = false ∧
        after.send = offered.send ∧ after.send_cold = offered.send_cold ∧
        after.agreed = offered.agreed ∧ after.keep_alive_ms = offered.keep_alive_ms ∧
        after.probes_unanswered = offered.probes_unanswered ∧ after.ecn = offered.ecn ∧
        after.challenge = offered.challenge ∧ after.probe_answered = offered.probe_answered ∧
        after.karn = offered.karn ∧
        after.incarnation.last_send = offered.incarnation.last_send ∧
        after.sacked = offered.sacked ∧ after.ends = offered.ends ∧ after.now = offered.now ∧
        after.retrans = offered.retrans ∧ after.recv.fin = false ∧
        after.isn = offered.isn ∧ after.timers.retransmit = offered.timers.retransmit ∧
        after.incarnation.resend = offered.incarnation.resend ∧
        after.settings.reports = offered.settings.reports ∧
        after.flight = offered.flight ∧
        (∀ {es : List (CallsEv Msg)} {rtt : Option Nat} {cg : CongestionVars},
          (∀ f ∈ synAckNine,
            f.holds deviceMtu lwB lwE (l ++ es) nm offered (synAckInc inc a' x m rtt cg urg)) →
          RowMatchesInc deviceMtu lwB lwE (l ++ es) nm after (synAckInc inc a' x m rtt cg urg)) := by
  obtain ⟨rfl, heardRow, agreedRow, masked, acked, offered, irs, nxt, hheard, hirsv, hnxtv, hagree,
    hmasked, hack1, hacked, hoffered, -, markerKept, lower, upper, stage, -⟩ :=
    TcpLayerTopHandshakeSynSentEstText.synAck_after_facts bR bM eR eM lwB lwE c mss ws sack seg
      bytes shift ack ackSet lifted good echoOk accepts noRst synSet room shiftOk hrfin0 hearly0 far hwf
      (by omega) hfit hrun
  have htextual : TcpLayerTopHandshakeSynSentEstText.Textual seg = true := by
    unfold TcpLayerTopHandshakeSynSentEstText.Textual
    simp [urgSet]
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
  have urgFlag : (TcpProtoSpec.Flags.ofNat seg.flags.val).urg = true := by
    have h1 := TcpLayerArrive.has_urg seg.flags
    rw [TcpLayerHas.has_eq] at h1
    rw [← ok_inj h1]; exact urgSet
  -- No FIN, or a FIN at or past the window (none of it, or the FIN alone, inside).
  have finNat : (TcpProtoSpec.Flags.ofNat seg.flags.val).fin = false ∨
      ((TcpProtoSpec.Flags.ofNat seg.flags.val).fin = true ∧
        offered.recv.edge.val - offered.recv.next.val ≤ seg.text.val ∧
        (0 < seg.text.val ∨ offered.recv.edge.val = offered.recv.next.val)) := by
    have h1 := TcpLayerArrive.has_fin seg.flags
    rw [TcpLayerHas.has_eq] at h1
    rcases finOk with ⟨finClear, -⟩ | ⟨finSet, -, finOut⟩
    · left; rw [← ok_inj h1]; exact finClear
    · right
      refine ⟨by rw [← ok_inj h1]; exact finSet, ?_, ?_⟩
      · rw [hW]
        have hiff := (TcpLayerTopHandshakeSynSentEstTextNative.synText_window C s seg.text.val
          hsCases htext65).2
        exact Nat.le_of_not_lt (fun hlt => (Nat.not_lt.mpr finOut) (hiff.mp hlt))
      · by_cases ht : 0 < seg.text.val
        · exact Or.inl ht
        · right
          have hle0 : offered.recv.next.val ≤ offered.recv.edge.val := by rw [hnextO]; exact lower
          omega
  have hbufO : offered.recv_buffer = c.recv_buffer := o_rbuf
  have hlenO : offered.recv_buffer.len.val = 0 := by rw [hbufO, hrbuf0]; rfl
  obtain ⟨hA, hurgv, hconsv, hsigv, htsv, hefv, hnextA, hlenA, -, -, hnewA, hunackA, haoA, hrtA,
      -, hrepT, hrepF⟩ :=
    TcpLayerTopHandshakeSynSentEstTextNative.arrive_text_synAck_urg lwB o_st
      (by rw [o_early]; exact hearly0)
      (by show offered.incarnation.recv.fin = false; rw [o_recv]; exact hrfin0)
      (by rw [hbufO]; exact hrbuf0)
      (by show offered.incarnation.recv.next.val = _; rw [o_recv]; dsimp only; omega)
      synFlag urgFlag finNat (by rw [hbufO]; exact hwf)
      (by rw [hW, hbufO, hrbuf0]; show _ ≤ C - 0; omega)
      (by rw [hnextO]; exact lower)
      (by show offered.incarnation.recv.edge.val < seq.LIMIT.val; rw [hlim]; omega) hfit htextRun
  set k := min seg.text.val (offered.recv.edge.val - offered.recv.next.val) with hk_def
  -- The log's reading of the same octets.
  obtain ⟨syn, hlast, hsynwin⟩ := hsynw
  have hkEq : k = min x.seg.data.length syn.header.window.toNat := by
    rw [hk_def, hW, hdlen, hsynwin]
    exact (TcpLayerTopHandshakeSynSentEstTextNative.synText_window C s seg.text.val hsCases
      htext65).1
  have hkle : k ≤ seg.text.val := Nat.min_le_left _ _
  have hposOff : receivePositions a' inc.proto x =
      TcpLayerTopHandshakeSynSentEstTextRecv.synTextPositions x.seg.header.seq k ∧
      (x.seg.header.flags.fin &&
        (TcpLayerTopHandshakeSynSentEstTextRecv.synTextPositions x.seg.header.seq k).contains
          (x.seg.header.seq + UInt32.ofNat (x.seg.segLen - 1))) = false := by
    rcases finOk with ⟨-, hfinx⟩ | ⟨-, hfinx, finOut⟩
    · refine ⟨?_, by rw [hfinx]; rfl⟩
      rw [hkEq]
      exact TcpLayerTopHandshakeSynSentEstTextRecv.receivePositions_synText hnp hsyn hfinx hlast
        (by omega)
    · have hlenx : x.seg.segLen = seg.text.val + 2 := by
        show x.seg.data.length + (if x.seg.header.flags.syn then 1 else 0) +
          (if x.seg.header.flags.fin then 1 else 0) = _
        rw [hdlen, hsyn, hfinx]
        rfl
      refine ⟨?_, ?_⟩
      · rw [hkEq]
        have hmin : min x.seg.data.length syn.header.window.toNat =
            min (seg.text.val + 1) syn.header.window.toNat := by
          rw [hdlen, hsynwin]; omega
        rw [hmin]
        exact TcpLayerTopHandshakeSynSentEstTextRecv.receivePositions_synSeg (n := seg.text.val + 1)
          hnp hlenx hlast (by omega)
      · rw [hfinx, Bool.true_and, TcpLayerTopHandshakeSynSentEstTextRecv.finPosition_synText hlenx]
        exact TcpLayerTopHandshakeSynSentEstTextRecv.contains_synTextPositions_end _ hkle (by omega)
  obtain ⟨hpos, hnofin⟩ := hposOff
  -- The kept FIN marker stays FAR, above the edge.
  have hkf : keptPeerFin after = none := by
    have hef : after.recv_cold.early_fin.val = 18446744073709551615 := by
      show after.incarnation.recv_cold.early_fin.val = _
      rw [show after.incarnation.recv_cold.early_fin = offered.incarnation.recv_cold.early_fin
        from hefv, markerKept, far]; rewrite [seq.FAR_eq]; rfl
    have hed : after.recv.edge.val ≤ nxt.val + 65535 * 2 ^ 14 := by
      have : after.incarnation.recv.edge = offered.incarnation.recv.edge := by rw [hA]
      show after.incarnation.recv.edge.val ≤ _
      rw [this]; exact upper
    have hpow : (65535 * 2 ^ 14 : Nat) = 1073725440 := rfl
    unfold keptPeerFin
    split
    · rename_i hc
      exfalso
      obtain ⟨-, -, h3⟩ := hc
      omega
    · rfl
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
  -- The urgent pointer: SEG.SEQ + SEG.UP, `v` octets past RCV.NXT = SEG.SEQ + 1.
  have hU := x.seg.header.urgent.toNat_lt
  have hph' : phase a' inc.proto = .synSent := by
    rw [← TcpLayerTopHandshakeSynSentAgreedEventCommon.phase_agreed inc.agreed a' hnp, hph]
  have hupv := TcpLayerTopHandshakeSynSentEstTextRecv.rcvUpOffset_synText_urg hnp hact hest hph' hurg
  have hnextOv : offered.recv.next.val = 4294967296 + seg.seq.val + 1 := by
    rw [hnextO, hnxtv, hirsv, hcyc]
  have hupval : TcpLayerAcceptable.lifted offered.recv.next.val
      ((seg.seq.val + seg.urgent.val) % 4294967296) = 4294967296 + seg.seq.val + seg.urgent.val := by
    rw [hnextOv]
    unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist
    split <;> omega
  have hurgO : offered.recv.urgent.val = nxt.val := by
    show offered.incarnation.recv.urgent.val = _; rw [o_recv]
  have hsigO : offered.recv_cold.urgent_signaled = false := by
    have hr := hf.recv_cold_rest
    show offered.incarnation.recv_cold.urgent_signaled = false
    rw [← hsig]
    show offered.incarnation.recv_cold.urgent_signaled = c.incarnation.recv_cold.urgent_signaled
    rw [← hr]
  have hurgA : after.recv.urgent.val = irs.val + 1 + (x.seg.header.urgent.toNat - 1) := by
    rw [hurgv, hupval, hurgO, hnxtv, hirsv, hcyc, hurgw]
    omega
  have hsigA : after.recv_cold.urgent_signaled = true ↔ 0 < x.seg.header.urgent.toNat - 1 := by
    rw [hsigv, hsigO, hupval, hurgO, hnextOv, hnxtv, hirsv, hcyc, hurgw]
    simp only [Bool.not_false, Bool.true_or, Bool.and_true, Bool.or_false, decide_eq_true_eq]
    omega
  have hconsA : after.recv_cold.consumed.val = irs.val + 1 := by
    rw [hconsv, hnextO, hnxtv]
  -- The urgent report: `note_urgent` signals when SEG.UP passes RCV.NXT = SEG.SEQ + 1.
  have hrepO : offered.reports = c.reports := hf.reports
  rw [hupval, hsigO, hurgO, hnextOv, hrepO] at hrepT hrepF
  have hrepA : (2 ≤ seg.urgent.val →
        after.reports =
          { c.reports with
            urgent := true, urgent_remaining := after.reports.urgent_remaining, pending := true } ∧
        after.reports.urgent_remaining.val = seg.urgent.val - 1) ∧
      (seg.urgent.val < 2 → after.reports = c.reports) := by
    constructor
    · intro h2
      obtain ⟨r1, r2⟩ := hrepT (by
        simp only [Bool.not_false, Bool.true_or, Bool.and_true, decide_eq_true_eq]
        omega)
      refine ⟨r1, ?_⟩
      rw [r2]
      omega
    · intro h2
      exact hrepF (by
        simp only [Bool.not_false, Bool.true_or, Bool.and_true, decide_eq_false_iff_not]
        omega)
  have hsmss : smss.val ≤ 65535 := by
    rw [hf.agreed, (TcpLayerTopHandshakeSynSentEstFields.synAckAgreed_fields _ _ _).1] at o_mss
    exact o_mss
  have hnextLim : after.recv.next.val < seq.LIMIT.val := by
    rw [hnextA, hlim]
    have hkle' : min seg.text.val (offered.recv.edge.val - offered.recv.next.val) ≤ seg.text.val :=
      Nat.min_le_left _ _
    omega
  refine ⟨rfl, by rw [hA]; exact hf.state, offered, irs, nxt, ours, smss, cgN, rttN, kact, hf, hirsv,
    hnxtv, hnextO,
    by have hpow : (65535 * 2 ^ 14 : Nat) = 1073725440 := rfl
       show offered.incarnation.recv.edge.val - nxt.val ≤ _; omega,
    by rw [hA], by rw [hA], htextRun, hnextLim, hrepA.1, hrepA.2, hsmss,
    by show offered.incarnation.recv.fin = false; rw [o_recv]; exact hrfin0,
    by rw [hA], by rw [hA], by rw [hA], by rw [hA],
    by rw [hA], by rw [hA], by rw [hA], by rw [hA],
    by rw [hA], by rw [hA], by rw [hA], by rw [hA],
    by rw [hA], by rw [hA],
    by rw [hA]; show offered.incarnation.recv.fin = false; rw [o_recv]; exact hrfin0,
    by rw [hA], hrtA, by rw [hA], by rw [hA], by rw [hA],
    fun hnine => ?_⟩
  exact TcpLayerTopHandshakeSynSentEstTextRow.synAck_urg_rowMatchesInc (hnoCong := hnoCong) (bytes := bytes) hm hst
    hsent hmax1 huna0 maxLim hearly0 hrfin0 hf good o_recv o_early hnxtv
    (by have hpow : (65535 * 2 ^ 14 : Nat) = 1073725440 := rfl; show offered.incarnation.recv.edge.val - nxt.val ≤ _; omega) hA hrtA htsv hefv
    (TcpEffect.arrive_text_invalid_ack_at bR bM eR eM (by rw [o_st]; intro h; cases h) htextRun) hupv hurgA
    hsigA hconsA
    (by rw [hnextA, hnextO]) hlenA hnewA
    hun1 hackt (haoA o_ackow) hkf hnp hph hfin0 hrs hsa0 hact hackf hsyn hnofin htaken hq
    hpos (by omega) (by omega) (by omega)
    (fun j hj => hdata j (by omega)) hackw hseqw hw hwin hv hest hnoOwed hnine (hres0 := hres0) (hnext0 := hnext0)

end

end TcpLayerTopHandshakeSynSentEstTextRun

#print axioms TcpLayerTopHandshakeSynSentEstTextRun.synAck_urg_run_rowMatchesInc
