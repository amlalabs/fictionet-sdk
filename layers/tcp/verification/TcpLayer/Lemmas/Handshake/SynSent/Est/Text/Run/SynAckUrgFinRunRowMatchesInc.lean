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
import TcpLayer.Lemmas.Handshake.SynSent.Est.Facts.ArmIdleResult
import TcpLayer.Lemmas.Handshake.SynSent.Est.Facts.SynAckOfferedRowFacts
import TcpLayer.Lemmas.Handshake.SynSent.Est.Fields.SynAckRxUrgentFloor
import TcpLayer.Lemmas.Handshake.SynSent.Est.Kept
import TcpLayer.Lemmas.Handshake.SynSent.Est.Row.SynAckedKept
import TcpLayer.Lemmas.Handshake.SynSent.Est.Row.TakeGeneralSynSentSynAckBare
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.Native.ArriveFinCloseWait
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.Native.ArriveTextSynAckUrgFinIn
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.Recv.PeerOctetsSynText
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.Row.SynAckFinRowMatchesInc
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

/-- `synAck_plain_after` for a `<SYN,ACK>` with no URG, and either no FIN
or a FIN at or past the window our SYN offered (`finOk`), the text nonempty
or, for a FIN, a receive buffer of size zero (`htext`, so the window is
zero): the FIN is not taken (RFC 9293 section 3.10.7.4, eighth check, holds
for a FIN in the window), the row stays ESTABLISHED. -/
theorem synAck_plainPast_after
    {lwB : PoolProofs.Lawful bR bM} (lwE : PoolProofs.Lawful eR eM)
    {c after : conn.Conn Bf Rn}
    {mss : Option U16} {ws : Option U8} {sack : fictionet_proto_tcp.segment.Permitted}
    {seg : arrive.Seg} {bytes : Slice U8} {shift : U8} {ack : U64} {rep : arrive.Reply}
    (hst : c.state = .SynSent)
    (hmax1 : c.send.max.val ≤ c.send.iss.val + 1)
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
    (finOk : ((seg.flags &&& arrive.FIN) != 0#u8) = false ∨
      min (lwB.view c.recv_buffer.storage).length 65535 ≤ seg.text.val)
    (htext : 0 < seg.text.val ∨
      (((seg.flags &&& arrive.FIN) != 0#u8) = true ∧ (lwB.view c.recv_buffer.storage).length = 0))
    (htext65 : seg.text.val < 65535)
    (hackFar : c.timers.ack = seq.FAR)
    (hunack : c.recv.unacknowledged = 0#u8) :
    rep = .None ∧
      ∃ (offered : conn.Conn Bf Rn) (irs nxt edge ours smss : U64) (cgN : congestion.Congestion)
        (rttN : fictionet_core.rtt.Tcp) (kact : Bool),
        SynAckRowFacts bR bM eR eM c mss ws sack seg shift ack irs nxt ours smss cgN rttN kact
          offered ∧
        offered.incarnation.recv = { c.incarnation.recv with
          next := nxt, edge := edge, irs := irs, urgent := nxt } ∧
        offered.early = c.early ∧ offered.recv_buffer = c.recv_buffer ∧
        irs.val = seq.CYCLE.val + seg.seq.val ∧ nxt.val = irs.val + 1 ∧
        nxt.val ≤ edge.val ∧ edge.val - nxt.val ≤ 1073741824 ∧
        after = { offered with
          changed := after.changed
          incarnation.ack_owed := after.ack_owed
          incarnation.timers := after.timers
          incarnation.recv := { offered.recv with
            next := after.recv.next, unacknowledged := after.recv.unacknowledged }
          recv_buffer := after.recv_buffer } ∧
        after.timers.retransmit = offered.timers.retransmit ∧
        after.recv.next.val =
          nxt.val + min seg.text.val (min (lwB.view c.recv_buffer.storage).length 65535) ∧
        after.recv_buffer.len.val =
          min seg.text.val (min (lwB.view c.recv_buffer.storage).length 65535) ∧
        (∀ j, j < min seg.text.val (min (lwB.view c.recv_buffer.storage).length 65535) →
          ringByteAt lwB after.recv_buffer j =
            UInt8.ofNat (bytes.val.getD (seg.at.val + j) 0#u8).val) ∧
        after.recv.unacknowledged.val ≤ 1 ∧
        (after.timers.ack = seq.FAR ∨ 0 < after.recv.unacknowledged.val) ∧
        after.ack_owed = true ∧ keptPeerFin after = none ∧ smss.val ≤ 65535 := by
  obtain ⟨rfl, heardRow, agreedRow, masked, acked, offered, irs, nxt, hheard, hirsv, hnxtv, hagree,
    hmasked, hack1, hacked, hoffered, -, markerKept, lower, upper, stage, -⟩ :=
    TcpLayerTopHandshakeSynSentEstText.synAck_after_facts bR bM eR eM lwB lwE c mss ws sack seg
      bytes shift ack ackSet lifted good echoOk accepts noRst synSet room shiftOk hrfin0 hearly0 far hwf
      (by omega) hfit hrun
  have htextual : TcpLayerTopHandshakeSynSentEstText.Textual seg = true := by
    unfold TcpLayerTopHandshakeSynSentEstText.Textual
    rcases htext with htx | ⟨finSet, -⟩
    · have h0 : seg.text > 0#usize := htx
      simp [h0]
    · simp [finSet]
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
  -- Nonempty text, or a window of zero.
  have htextE : 0 < seg.text.val ∨ offered.recv.edge.val = offered.recv.next.val := by
    rcases htext with htx | ⟨-, hC0⟩
    · exact Or.inl htx
    · right
      have hle0 : offered.recv.next.val ≤ offered.recv.edge.val := by rw [hnextO]; exact lower
      omega
  -- The text stage.
  have synFlag : (TcpProtoSpec.Flags.ofNat seg.flags.val).syn = true := by
    have h1 := TcpLayerArrive.has_syn seg.flags
    rw [TcpLayerHas.has_eq] at h1
    rw [← ok_inj h1]; exact synSet
  have urgFlag : (TcpProtoSpec.Flags.ofNat seg.flags.val).urg = false := by
    have h1 := TcpLayerArrive.has_urg seg.flags
    rw [TcpLayerHas.has_eq] at h1
    rw [← ok_inj h1]; exact urgClear
  have hbufO : offered.recv_buffer = c.recv_buffer := o_rbuf
  have hlenO : offered.recv_buffer.len.val = 0 := by rw [hbufO, hrbuf0]; rfl
  have hnative : after = { offered with
        changed := after.changed
        incarnation.ack_owed := after.ack_owed
        incarnation.timers := after.timers
        incarnation.recv := { offered.recv with
          next := after.recv.next, unacknowledged := after.recv.unacknowledged }
        recv_buffer := after.recv_buffer } ∧
      after.recv.next.val =
        offered.recv.next.val + min seg.text.val (offered.recv.edge.val - offered.recv.next.val) ∧
      after.recv_buffer.len.val =
        offered.recv_buffer.len.val + min seg.text.val (offered.recv.edge.val - offered.recv.next.val) ∧
      (∀ j, j < min seg.text.val (offered.recv.edge.val - offered.recv.next.val) →
        ringByteAt lwB after.recv_buffer (offered.recv_buffer.len.val + j) =
          UInt8.ofNat (bytes.val.getD (seg.at.val + j) 0#u8).val) ∧
      ((after.recv.unacknowledged = offered.recv.unacknowledged ∧
          after.timers.ack = offered.timers.ack) ∨
        after.recv.unacknowledged = core.num.U8.saturating_add offered.recv.unacknowledged 1#u8) ∧
      (offered.ack_owed = true → after.ack_owed = true) ∧
      after.timers.retransmit = offered.timers.retransmit := by
    rcases finOk with finClear | finOut
    · have finFlag : (TcpProtoSpec.Flags.ofNat seg.flags.val).fin = false := by
        have h1 := TcpLayerArrive.has_fin seg.flags
        rw [TcpLayerHas.has_eq] at h1
        rw [← ok_inj h1]; exact finClear
      obtain ⟨hA, hnextA, hlenA, -, -, -, hnewA, hunackA, haoA, hrtA, -⟩ :=
        TcpLayerTopHandshakeSynSentEstTextNative.arrive_text_synAck_plain lwB o_st
          (by rw [o_early]; exact hearly0)
          (by show offered.incarnation.recv.next.val = _; rw [o_recv]; dsimp only; omega)
          synFlag urgFlag finFlag (by rw [hbufO]; exact hwf)
          (by rw [hW, hbufO, hrbuf0]; show _ ≤ C - 0; omega)
          (by rw [hnextO]; exact lower)
          (by show offered.incarnation.recv.edge.val < seq.LIMIT.val; rw [hlim]; omega) hfit htextRun
      exact ⟨hA, hnextA, hlenA, hnewA, hunackA, haoA, hrtA⟩
    · by_cases finClear : ((seg.flags &&& arrive.FIN) != 0#u8) = false
      · have finFlag : (TcpProtoSpec.Flags.ofNat seg.flags.val).fin = false := by
          have h1 := TcpLayerArrive.has_fin seg.flags
          rw [TcpLayerHas.has_eq] at h1
          rw [← ok_inj h1]; exact finClear
        obtain ⟨hA, hnextA, hlenA, -, -, -, hnewA, hunackA, haoA, hrtA, -⟩ :=
          TcpLayerTopHandshakeSynSentEstTextNative.arrive_text_synAck_plain lwB o_st
            (by rw [o_early]; exact hearly0)
            (by show offered.incarnation.recv.next.val = _; rw [o_recv]; dsimp only; omega)
            synFlag urgFlag finFlag (by rw [hbufO]; exact hwf)
            (by rw [hW, hbufO, hrbuf0]; show _ ≤ C - 0; omega)
            (by rw [hnextO]; exact lower)
            (by show offered.incarnation.recv.edge.val < seq.LIMIT.val; rw [hlim]; omega) hfit
            htextRun
        exact ⟨hA, hnextA, hlenA, hnewA, hunackA, haoA, hrtA⟩
      · have finSet : ((seg.flags &&& arrive.FIN) != 0#u8) = true := by
          cases hb : ((seg.flags &&& arrive.FIN) != 0#u8)
          · exact absurd hb finClear
          · rfl
        have finFlag : (TcpProtoSpec.Flags.ofNat seg.flags.val).fin = true := by
          have h1 := TcpLayerArrive.has_fin seg.flags
          rw [TcpLayerHas.has_eq] at h1
          rw [← ok_inj h1]; exact finSet
        have hout : offered.recv.edge.val - offered.recv.next.val ≤ seg.text.val := by
          rw [hW]
          have hiff := (TcpLayerTopHandshakeSynSentEstTextNative.synText_window C s seg.text.val
            hsCases htext65).2
          exact Nat.le_of_not_lt (fun hlt => (Nat.not_lt.mpr finOut) (hiff.mp hlt))
        obtain ⟨hA, hnextA, hlenA, -, -, -, hnewA, hunackA, haoA, hrtA, -⟩ :=
          TcpLayerTopHandshakeSynSentEstTextNative.arrive_text_synAck_finPast lwB o_st
            (by rw [o_early]; exact hearly0)
            (by show offered.incarnation.recv.fin = false; rw [o_recv]; exact hrfin0)
            (by show offered.incarnation.recv.next.val = _; rw [o_recv]; dsimp only; omega)
            synFlag urgFlag finFlag (by rw [hbufO]; exact hwf)
            (by rw [hW, hbufO, hrbuf0]; show _ ≤ C - 0; omega)
            (by rw [hnextO]; exact lower)
            (by show offered.incarnation.recv.edge.val < seq.LIMIT.val; rw [hlim]; omega) hout hfit
            htextE htextRun
        exact ⟨hA, hnextA, hlenA, hnewA, hunackA, haoA, hrtA⟩
  obtain ⟨hA, hnextA, hlenA, hnewA, hunackA, haoA, hrtA⟩ := hnative
  -- The kept FIN marker stays FAR, above the edge.
  have hkf : keptPeerFin after = none := by
    have hef : after.recv_cold.early_fin.val = 18446744073709551615 := by
      have hcold : after.incarnation.recv_cold = offered.incarnation.recv_cold := by rw [hA]
      show after.incarnation.recv_cold.early_fin.val = _
      rw [hcold, markerKept, far]; rewrite [seq.FAR_eq]; rfl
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
  have hkC : min seg.text.val (offered.recv.edge.val - offered.recv.next.val) =
      min seg.text.val (min C 65535) := by
    rw [hW]
    exact (TcpLayerTopHandshakeSynSentEstTextNative.synText_window C s seg.text.val hsCases
      htext65).1
  refine ⟨rfl, offered, irs, nxt, edge, ours, smss, cgN, rttN, kact, hf, o_recv, o_early, o_rbuf,
    hirsv, hnxtv, ?_, ?_, hA, hrtA, ?_, ?_, ?_, hun1, hackt, haoA o_ackow, hkf, ?_⟩
  · have := lower
    rw [show offered.incarnation.recv.edge = edge by rw [o_recv]] at this
    exact this
  · have hpow : (65535 * 2 ^ 14 : Nat) = 1073725440 := rfl
    have := upper
    rw [show offered.incarnation.recv.edge = edge by rw [o_recv]] at this
    omega
  · rw [hnextA, hkC, hnextO]
  · rw [hlenA, hlenO, Nat.zero_add, hkC]
  · intro j hj
    have := hnewA j (by rw [hkC]; exact hj)
    rw [hlenO, Nat.zero_add] at this
    exact this
  · rw [hf.agreed, (TcpLayerTopHandshakeSynSentEstFields.synAckAgreed_fields _ _ _).1] at o_mss
    exact o_mss

/-- `synAck_fin_run_rowMatchesInc` for a `<SYN,ACK>` with URG as well (RFC 9293
section 3.10.7.4, sixth check: RCV.UP := max(RCV.UP, SEG.UP), the user signalled
of SEG.UP - 1 octets when SEG.UP is at least 2): the row `after` is CLOSE-WAIT;
also the text run on the row before the text and the urgent report queued. -/
theorem synAck_urgFin_run_rowMatchesInc {Secret : Type} {cfgOf : Secret → LocalConfig}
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
    (hsig : c.recv_cold.urgent_signaled = false)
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
        after.retrans = offered.retrans ∧ after.ack_owed = true ∧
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
  obtain ⟨hA, hurgv, hconsv, hsigv, htsv, hefv, hnextA, hlenA, -, -, hnewA, hunackA, hrtA, hrepT,
      hrepF⟩ :=
    TcpLayerTopHandshakeSynSentEstTextNative.arrive_text_synAck_urgFinIn lwB o_st
      (by rw [o_early]; exact hearly0)
      (by show offered.incarnation.recv.fin = false; rw [o_recv]; exact hrfin0)
      (by rw [hbufO]; exact hrbuf0)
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
  -- The urgent report: `note_urgent` signals when SEG.UP passes RCV.NXT = SEG.SEQ + 1.
  have hnextOv : offered.recv.next.val = 4294967296 + seg.seq.val + 1 := by
    rw [hnextO, hnxtv, hirsv, hcyc]
  have hU : seg.urgent.val < 65536 := by have := seg.urgent.hBounds; simpa using this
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
  have hnextLim : after.recv.next.val < seq.LIMIT.val := by
    rw [hnextA, hlim]
    omega
  set mid : conn.Conn Bf Rn := { offered with
      changed := true
      incarnation.ack_owed := true
      incarnation.timers := after.timers
      incarnation.cold_mask := after.cold_mask
      incarnation.recv := { offered.recv with
        next := after.recv.next, unacknowledged := after.recv.unacknowledged, fin := true,
        urgent := after.recv.urgent }
      incarnation.recv_cold := after.recv_cold
      incarnation.keep_alive_at := after.keep_alive_at
      incarnation.user_timeout_at := after.user_timeout_at
      recv_buffer := after.recv_buffer
      reports := after.reports
      early := { offered.early with len := 0#usize, dropped := 0#u64 } } with hmid
  have hAM : after = { mid with incarnation.state := .CloseWait } := by rw [hA]
  refine ⟨rfl, by rw [hAM], by rw [hAM, hmid], offered, irs, nxt, ours, smss, cgN, rttN, kact, hf,
    hirsv, hnxtv, hnextO,
    by have hpow : (65535 * 2 ^ 14 : Nat) = 1073725440 := rfl
       show offered.incarnation.recv.edge.val - nxt.val ≤ _; omega,
    by rw [hA], by rw [hA], htextRun, hnextLim, hrepA.1, hrepA.2,
    by rw [hf.agreed, (TcpLayerTopHandshakeSynSentEstFields.synAckAgreed_fields _ _ _).1] at o_mss
       exact o_mss,
    by show offered.incarnation.recv.fin = false; rw [o_recv]; exact hrfin0,
    by rw [hA], by rw [hA], by rw [hA], by rw [hA],
    by rw [hA], by rw [hA], by rw [hA], by rw [hA],
    by rw [hA], by rw [hA], by rw [hA], by rw [hA],
    by rw [hA], by rw [hA],
    by rw [hA],
    by rw [hA], hrtA, by rw [hA], by rw [hA], by rw [hA],
    fun hnine => ?_⟩
  rw [hAM]
  exact TcpLayerTopHandshakeSynSentEstTextRow.synAck_finUrg_rowMatchesInc (hnoCong := hnoCong) (bytes := bytes) (mid := mid)
    hm hst hsent hmax1 huna0 maxLim hf good o_recv hnxtv
    (by have hpow : (65535 * 2 ^ 14 : Nat) = 1073725440 := rfl; show offered.incarnation.recv.edge.val - nxt.val ≤ _; omega) rfl hrtA htsv hefv
    (by have hinv := TcpEffect.arrive_text_invalid_ack_at bR bM eR eM (by rw [o_st]; intro h; cases h) htextRun; rwa [hAM] at hinv)
    (by show after.recv.next.val = _; rw [hnextA, hnextO])
    (by show after.recv_buffer.len.val = _; rw [hlenA])
    (fun j hj => hnewA j hj)
    hun1 hackt hnp hph hfin0 hrs hsa0 hac hact hackf hsyn hfinx htaken hq hdlen hlenx
    hpos (by omega)
    (fun j hj => hdata j hj) hackw hseqw hw hwin hv hest hnoOwed hnine (hres0 := hres0) (hnext0 := hnext0)

end

end TcpLayerTopHandshakeSynSentEstTextRun

#print axioms TcpLayerTopHandshakeSynSentEstTextRun.synAck_plainPast_after
#print axioms TcpLayerTopHandshakeSynSentEstTextRun.synAck_urgFin_run_rowMatchesInc
