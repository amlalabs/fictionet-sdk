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
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base
import TcpLayer.Lemmas.Handshake.SynSent.Est.Facts.ArmIdleResult
import TcpLayer.Lemmas.Handshake.SynSent.Est.Facts.SynAckOfferedRowFacts
import TcpLayer.Lemmas.Handshake.SynSent.Est.Fields.SynAckRxUrgentFloor
import TcpLayer.Lemmas.Handshake.SynSent.Est.Kept
import TcpLayer.Lemmas.Handshake.SynSent.Est.Row.SynAckedKept
import TcpLayer.Lemmas.Handshake.SynSent.Est.Row.TakeGeneralSynSentSynAckBare
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.Native.ArriveFinCloseWait
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.Recv.PeerOctetsSynText
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.Row.SynAckPlainRowMatchesInc
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.Row.SynAckUnackedRxLe
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.Run.SynAckFinRunRowMatchesInc
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.Run.SynAckUrgFinRunRowMatchesInc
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
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentEstTextRun

section
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- The native half of `synAck_plain_run_facts`: the row `after` a run of
`arrive_syn_sent` leaves for a `<SYN,ACK>` with text and neither URG nor FIN,
against the row `offered` before the text, with the first
min(text, min(C, 65535)) octets of the text taken (`synText_window`). -/
theorem synAck_plain_after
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
    (finClear : ((seg.flags &&& arrive.FIN) != 0#u8) = false)
    (htext : 0 < seg.text.val) (htext65 : seg.text.val < 65535)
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
    have h0 : seg.text > 0#usize := htext
    unfold TcpLayerTopHandshakeSynSentEstText.Textual
    simp [h0]
  have htextRun : arrive.Conn.arrive_text bR bM eR eM offered seg bytes = ok after := by
    unfold TcpLayerTopHandshakeSynSentEstText.SynAckTextStage at stage
    rw [htextual] at stage
    exact stage
  obtain ⟨ours, smss, cgN, rttN, kact, hf, -⟩ :=
    TcpLayerTopHandshakeSynSentEstFacts.synAck_offered_rowFacts bR bM eR eM c mss ws sack seg
      shift ack hst hmax1 good shiftOk hvalid hbnd lifted hheard hagree hmasked hack1 rfl hacked
      hoffered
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
  set Y := { acked with incarnation := { acked.incarnation with ack_owed := true }, changed := true }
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
  have finFlag : (TcpProtoSpec.Flags.ofNat seg.flags.val).fin = false := by
    have h1 := TcpLayerArrive.has_fin seg.flags
    rw [TcpLayerHas.has_eq] at h1
    rw [← ok_inj h1]; exact finClear
  have hbufO : offered.recv_buffer = c.recv_buffer := o_rbuf
  have hlenO : offered.recv_buffer.len.val = 0 := by rw [hbufO, hrbuf0]; rfl
  obtain ⟨hA, hnextA, hlenA, -, -, -, hnewA, hunackA, haoA, hrtA, -⟩ :=
    TcpLayerTopHandshakeSynSentEstTextNative.arrive_text_synAck_plain lwB o_st
      (by rw [o_early]; exact hearly0)
      (by show offered.incarnation.recv.next.val = _; rw [o_recv]; dsimp only; omega)
      synFlag urgFlag finFlag (by rw [hbufO]; exact hwf)
      (by rw [hW, hbufO, hrbuf0]; show _ ≤ C - 0; omega)
      (by rw [hnextO]; exact lower)
      (by show offered.incarnation.recv.edge.val < seq.LIMIT.val; rw [hlim]; omega) hfit htextRun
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

/-- `synAck_plainPast_after` for nonempty text. -/
theorem synAck_plainOut_after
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
    (htext : 0 < seg.text.val) (htext65 : seg.text.val < 65535)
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
        after.ack_owed = true ∧ keptPeerFin after = none ∧ smss.val ≤ 65535 :=
  synAck_plainPast_after lwE hst hmax1 hearly0 hrbuf0 hrfin0 far hwf hvalid hbnd ackSet lifted good
    echoOk accepts noRst synSet room shiftOk hshiftC hfit hrun urgClear finOk (Or.inl htext) htext65 hackFar
    hunack

/-- `synAck_plain_run_rowMatchesInc` with the row before the text named and
`after`'s shape against it (`arrive_text_synAck_plain`): the facts the host
step reads of `after`. -/
theorem synAck_plain_run_facts {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {net : Network}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l es : List (CallsEv Msg)} {nm : Nat} {c after : conn.Conn Bf Rn} {inc : Inc Msg}
    {a' : Agreed} {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars}
    {urg : Option Nat}
    {mss : Option U16} {ws : Option U8} {sack : fictionet_proto_tcp.segment.Permitted}
    {seg : arrive.Seg} {bytes : Slice U8} {shift : U8} {ack : U64} {rep : arrive.Reply}
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hst : c.state = .SynSent)
    (hsent : c.send.iss.val < c.send.max.val) (hmax1 : c.send.max.val ≤ c.send.iss.val + 1)
    (huna0 : c.send.una = c.send.iss)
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
    (finClear : ((seg.flags &&& arrive.FIN) != 0#u8) = false)
    (htext : 0 < seg.text.val) (htext65 : seg.text.val < 65535)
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
    (hurg : x.seg.header.flags.urg = false)
    (hsyn : x.seg.header.flags.syn = true) (hfinx : x.seg.header.flags.fin = false)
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
    rep = .None ∧
      ∃ (offered : conn.Conn Bf Rn) (irs nxt ours smss : U64) (cgN : congestion.Congestion)
        (rttN : fictionet_core.rtt.Tcp) (kact : Bool),
        SynAckRowFacts bR bM eR eM c mss ws sack seg shift ack irs nxt ours smss cgN rttN kact
          offered ∧
        offered.recv.next = nxt ∧ offered.recv.edge.val - nxt.val ≤ 1073741824 ∧
        after = { offered with
          changed := after.changed
          incarnation.ack_owed := after.ack_owed
          incarnation.timers := after.timers
          incarnation.recv := { offered.recv with
            next := after.recv.next, unacknowledged := after.recv.unacknowledged }
          recv_buffer := after.recv_buffer } ∧
        ((∀ f ∈ synAckNine,
            f.holds lwB lwE (l ++ es) nm offered (synAckInc inc a' x m rtt cg urg)) →
          RowMatchesInc lwB lwE (l ++ es) nm after (synAckInc inc a' x m rtt cg urg)) := by
  obtain ⟨rfl, heardRow, agreedRow, masked, acked, offered, irs, nxt, hheard, hirsv, hnxtv, hagree,
    hmasked, hack1, hacked, hoffered, -, markerKept, lower, upper, stage, -⟩ :=
    TcpLayerTopHandshakeSynSentEstText.synAck_after_facts bR bM eR eM lwB lwE c mss ws sack seg
      bytes shift ack ackSet lifted good echoOk accepts noRst synSet room shiftOk hrfin0 hearly0 far hwf
      (by omega) hfit hrun
  have htextual : TcpLayerTopHandshakeSynSentEstText.Textual seg = true := by
    have h0 : seg.text > 0#usize := htext
    unfold TcpLayerTopHandshakeSynSentEstText.Textual
    simp [h0]
  have htextRun : arrive.Conn.arrive_text bR bM eR eM offered seg bytes = ok after := by
    unfold TcpLayerTopHandshakeSynSentEstText.SynAckTextStage at stage
    rw [htextual] at stage
    exact stage
  obtain ⟨ours, smss, cgN, rttN, kact, hf, -⟩ :=
    TcpLayerTopHandshakeSynSentEstFacts.synAck_offered_rowFacts bR bM eR eM c mss ws sack seg
      shift ack hst hmax1 good shiftOk hvalid hbnd lifted hheard hagree hmasked hack1 rfl hacked
      hoffered
  obtain ⟨-, edge, o_st, -, o_recv, o_ackow, -, -, -, -, -, -, -, o_rs, -, o_early, o_rbuf, -⟩ :=
    TcpLayerTopHandshakeSynSentEstRow.synAck_offered_facts bR bM eR eM c mss ws sack seg shift ack
      shiftOk lifted hheard hagree hmasked hack1 rfl hacked hoffered
  have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  have hlim : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  have hseqb : seg.seq.val < 4294967296 := by have := seg.seq.hBounds; simpa using this
  have nxtBound : nxt.val < 2 ^ 34 := by omega
  -- The window the row offers before the text.
  obtain ⟨yrecv, ybuf⟩ := synAck_window_row c mss ws sack seg shift shiftOk hheard hagree hmasked
    hacked
  set Y := { acked with incarnation := { acked.incarnation with ack_owed := true }, changed := true }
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
  have finFlag : (TcpProtoSpec.Flags.ofNat seg.flags.val).fin = false := by
    have h1 := TcpLayerArrive.has_fin seg.flags
    rw [TcpLayerHas.has_eq] at h1
    rw [← ok_inj h1]; exact finClear
  have hbufO : offered.recv_buffer = c.recv_buffer := o_rbuf
  have hlenO : offered.recv_buffer.len.val = 0 := by rw [hbufO, hrbuf0]; rfl
  obtain ⟨hA, hnextA, hlenA, -, -, -, hnewA, hunackA, haoA, hrtA, -⟩ :=
    TcpLayerTopHandshakeSynSentEstTextNative.arrive_text_synAck_plain lwB o_st
      (by rw [o_early]; exact hearly0)
      (by show offered.incarnation.recv.next.val = _; rw [o_recv]; dsimp only; omega)
      synFlag urgFlag finFlag (by rw [hbufO]; exact hwf)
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
  have hpos : receivePositions a' inc.proto x = TcpLayerTopHandshakeSynSentEstTextRecv.synTextPositions
      x.seg.header.seq k := by
    rw [hkEq]
    exact TcpLayerTopHandshakeSynSentEstTextRecv.receivePositions_synText hnp hsyn hfinx hlast
      (by omega)
  have hkle : k ≤ seg.text.val := Nat.min_le_left _ _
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
  have hseqw : x.seg.header.seq = UInt32.ofNat irs.val := by
    rw [hseq, hirsv, hcyc]
    apply UInt32.toNat_inj.mp
    simp only [UInt32.toNat_ofNat']
    omega
  refine ⟨rfl, offered, irs, nxt, ours, smss, cgN, rttN, kact, hf, hnextO,
    by have hpow : (65535 * 2 ^ 14 : Nat) = 1073725440 := rfl
       show offered.incarnation.recv.edge.val - nxt.val ≤ _; omega,
    hA, fun hnine => ?_⟩
  exact TcpLayerTopHandshakeSynSentEstTextRow.synAck_plain_rowMatchesInc (hnoCong := hnoCong) (bytes := bytes) hm hst
    hsent hmax1 huna0 hearly0 hrfin0 hf good o_recv o_early hnxtv
    (by have hpow : (65535 * 2 ^ 14 : Nat) = 1073725440 := rfl; show offered.incarnation.recv.edge.val - nxt.val ≤ _; omega) hA hrtA
    (by rw [hnextA, hnextO]) (by rw [hlenA, hlenO]; omega)
    (fun j hj => by
      have := hnewA j hj
      rw [hlenO, Nat.zero_add] at this
      exact this)
    hun1 hackt (haoA o_ackow) hkf hnp hph hfin0 hrs hsa0 hact hackf hurg hsyn hfinx htaken hq
    hpos (by omega) (by omega) (by omega)
    (fun j hj => hdata j (by omega)) hackw hseqw hw hwin hv hest hsig hnoOwed hnine (hres0 := hres0) (hnext0 := hnext0)

/-- From a run of `arrive_syn_sent` on the SYN-SENT row `c` (its SYN the only
octet sent, no peer FIN, no held runs, an empty receive buffer, the early FIN
marker at `FAR`) for a `<SYN,ACK>` with an acceptable ACK, no RST, a nonzero
effective send MSS, text and neither URG nor FIN: no reply, the row `after` is
ESTABLISHED and matches the record's log after the `<SYN,ACK>`, the text
taken as one event with the SYN (RFC 9293 sections 3.10.7.3 and 3.10.7.4,
seventh check). `hsynw`: our last SYN offered min(C, 65535), C the receive
buffer (output.rs `window_field` on a SYN; the clause asked for on the
board); `hshiftC`: the shift `agree` reads is the one `shift_for` picks for C
(`RowsInv.pre_sync_clean` and `rx_shift_eq`). -/
theorem synAck_plain_run_rowMatchesInc {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {net : Network}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l es : List (CallsEv Msg)} {nm : Nat} {c after : conn.Conn Bf Rn} {inc : Inc Msg}
    {a' : Agreed} {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars}
    {urg : Option Nat}
    {mss : Option U16} {ws : Option U8} {sack : fictionet_proto_tcp.segment.Permitted}
    {seg : arrive.Seg} {bytes : Slice U8} {shift : U8} {ack : U64} {rep : arrive.Reply}
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hst : c.state = .SynSent)
    (hsent : c.send.iss.val < c.send.max.val) (hmax1 : c.send.max.val ≤ c.send.iss.val + 1)
    (huna0 : c.send.una = c.send.iss)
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
    (finClear : ((seg.flags &&& arrive.FIN) != 0#u8) = false)
    (htext : 0 < seg.text.val) (htext65 : seg.text.val < 65535)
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
    (hurg : x.seg.header.flags.urg = false)
    (hsyn : x.seg.header.flags.syn = true) (hfinx : x.seg.header.flags.fin = false)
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
        offered.recv.next = nxt ∧ offered.recv.edge.val - nxt.val ≤ 1073741824 ∧
        after.incarnation.congestion = offered.incarnation.congestion ∧
        after.incarnation.rtt = offered.incarnation.rtt ∧
        ((∀ f ∈ synAckNine,
            f.holds lwB lwE (l ++ es) nm offered (synAckInc inc a' x m rtt cg urg)) →
          RowMatchesInc lwB lwE (l ++ es) nm after (synAckInc inc a' x m rtt cg urg)) := by
  obtain ⟨hrep, offered, irs, nxt, ours, smss, cgN, rttN, kact, hf, hn, he, hA, hmatch⟩ :=
    synAck_plain_run_facts (hnoCong := hnoCong) (es := es) hm hst hsent hmax1 huna0 hearly0 hrbuf0 hrfin0 far hwf hvalid
      hbnd ackSet lifted good echoOk accepts noRst synSet room shiftOk hshiftC hfit hrun urgClear finClear
      htext htext65 hnp hph hfin0 hrs hsa0 hsynw hact hackf hurg hsyn hfinx htaken hq hdlen hdata
      hackw hseq hw hwin hv hest hackFar hunack hsig hnoOwed (hres0 := hres0) (hnext0 := hnext0)
  exact ⟨hrep, by rw [hA]; exact hf.state, offered, irs, nxt, ours, smss, cgN, rttN, kact, hf, hn,
    he, by rw [hA], by rw [hA], hmatch⟩

end

end TcpLayerTopHandshakeSynSentEstTextRun

#print axioms TcpLayerTopHandshakeSynSentEstTextRun.synAck_plain_run_facts
#print axioms TcpLayerTopHandshakeSynSentEstTextRun.synAck_plain_after
#print axioms TcpLayerTopHandshakeSynSentEstTextRun.synAck_plainOut_after
#print axioms TcpLayerTopHandshakeSynSentEstTextRun.synAck_plain_run_rowMatchesInc
