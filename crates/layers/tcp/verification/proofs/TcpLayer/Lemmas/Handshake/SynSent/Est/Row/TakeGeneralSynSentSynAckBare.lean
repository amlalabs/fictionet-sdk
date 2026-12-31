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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynFirstHandoffNone
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynSpec
import TcpLayer.Lemmas.Handshake.Conn.Specs.OpenPassiveSpec
import TcpLayer.Lemmas.Handshake.SynSent.Est.Row.SynAckedKept
import TcpLayer.Lemmas.Handshake.SynSent.Process.Step
import TcpLayer.Lemmas.Handshake.SynSent.Specs
import TcpLayer.Lemmas.Handshake.SynSent.Take
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Arrive.ArriveSynSent
import TcpLayer.Lemmas.Cookie.NoKeyTactic

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines (callTime)
open TcpLayerArrive (bind_ok_inv ok_inj)
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopInv TcpLayerTopAssembly

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynSentEstRow


/-! # SYN-SENT `<SYN,ACK>` with an acceptable ACK: the native steps to ESTABLISHED

RFC 9293 section 3.10.7.3, SYN-SENT, fourth check: a SYN whose ACK is
acceptable, without RST, sets RCV.NXT to SEG.SEQ+1 and IRS to SEG.SEQ,
advances SND.UNA to SEG.ACK, enters ESTABLISHED and owes
`<SEQ=SND.NXT><ACK=RCV.NXT><CTL=ACK>`; other text or controls are processed
from the sixth step on. `arrive.Conn.arrive_syn_sent` does this, when the
segment leaves a nonzero effective send MSS (section 3.7.1), in seven native
steps:

1. `alive.Conn.heard` on the row marked as owing a pull;
2. `arrive.Conn.agree` on the row with IRS, RCV.NXT, RCV.UP, the receive
   edge, the consumed point and Last.ACK.sent set from SEG.SEQ;
3. the ECN agreement (RFC 3168 section 6.1.1: an ECN-setup `<SYN,ACK>` has
   ECE set and CWR clear);
4. `conn.Conn.refresh_cold_mask`;
5. `arrive.Conn.syn_acked` on the row in ESTABLISHED with SND.UNA, SND.NXT,
   SND.WND (unscaled, RFC 7323 section 2.2), SND.WL1, SND.WL2 and the
   largest window set;
6. `arrive.Conn.offer_window` on the row owing an ACK;
7. `arrive.Conn.arrive_text` when the segment carries URG, text or FIN.

`arrive_syn_sent_synAck_steps` gives these steps from a run of
`arrive_syn_sent`, with the reply `Reply.None`.
-/

/-- The ECN agreement of a `<SYN,ACK>` whose ACK is acceptable: ECN is agreed
when the row offered it and the segment is an ECN-setup `<SYN,ACK>` (ECE set,
CWR clear, RFC 3168 section 6.1.1). -/
def synAckAgreed (a : conn.Agreed) (enabled : conn.Ecn) (flags : U8) : conn.Agreed :=
  if (match enabled with | .On => true | .Off => false) &&
      (((flags &&& arrive.ECE) != 0#u8) && !((flags &&& arrive.CWR) != 0#u8))
  then { a with ecn := conn.Ecn.On } else a

theorem synAckAgreed_receive_shift (a : conn.Agreed) (e : conn.Ecn) (f : U8) :
    (synAckAgreed a e f).receive_shift = a.receive_shift := by
  unfold synAckAgreed
  exact (ite_ecn_fields _ _).2.2

/-- The native steps of `arrive_syn_sent` for a `<SYN,ACK>` with an acceptable
ACK, no RST and a nonzero effective send MSS. -/
theorem arrive_syn_sent_synAck_steps {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (bytes : Slice U8) (shift : U8) (ack : U64)
    {rep : arrive.Reply} {after : conn.Conn B E}
    (ackSet : ((seg.flags &&& arrive.ACK) != 0#u8) = true)
    (lifted : seq.lift_seq c.send.una seg.ack = ok ack)
    (good : ((ack <= c.send.iss) || (ack > c.send.max)) = false)
    (echoOk : TcpEffect.echoesUnsent c seg.stamps = false)
    (accepts : ((c.send.una < ack) && (ack <= c.send.max)) = true)
    (noRst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (room : ∀ v, arrive.Conn.send_mss_for bR bM eR eM { c with owes := true } mss
      (core.option.Option.is_some seg.stamps) = ok v → v ≠ 0#u64)
    (h : arrive.Conn.arrive_syn_sent bR bM eR eM c mss ws sack_perm seg bytes shift =
      ok (rep, after)) :
    rep = .None ∧
    ∃ (heardRow agreedRow masked acked offered : conn.Conn B E) (irs nxt ack1 next : U64),
      alive.Conn.heard bR bM eR eM { c with owes := true } c.now = ok heardRow ∧
      irs.val = seq.CYCLE.val + seg.seq.val ∧ nxt.val = irs.val + 1 ∧
      arrive.Conn.agree bR bM eR eM
        { heardRow with
          incarnation :=
            { heardRow.incarnation with
              last_ack_sent := nxt,
              recv := { heardRow.incarnation.recv with
                next := nxt, edge := nxt, irs := irs, urgent := nxt },
              recv_cold := { heardRow.incarnation.recv_cold with consumed := nxt } } }
        mss ws seg.stamps sack_perm shift = ok agreedRow ∧
      conn.Conn.refresh_cold_mask bR bM eR eM
        { agreedRow with
          incarnation :=
            { agreedRow.incarnation with
              agreed := synAckAgreed agreedRow.incarnation.agreed
                agreedRow.incarnation.ecn.enabled seg.flags } } = ok masked ∧
      seq.lift_seq masked.incarnation.send.una seg.ack = ok ack1 ∧
      next = (if masked.incarnation.send.next < ack1 then ack1 else masked.incarnation.send.next) ∧
      arrive.Conn.syn_acked bR bM eR eM
        { masked with
          incarnation :=
            { masked.incarnation with
              state := conn.State.Established,
              has_rx_ack_window := true,
              last_rx_ack_window := seg.window,
              send := { masked.incarnation.send with
                una := ack1,
                next := next,
                window := core.convert.num.FromU64U16.from seg.window,
                wl1 := masked.incarnation.recv.irs,
                wl2 := ack1,
                max_window := core.convert.num.FromU64U16.from seg.window,
                taken := core.convert.num.FromU64U16.from seg.window,
                edge := core.num.U64.saturating_add ack1 (core.convert.num.FromU64U16.from seg.window) } } } seg = ok acked ∧
      arrive.Conn.offer_window bR bM eR eM
        { acked with
            incarnation := { acked.incarnation with
              ack_owed := true },
            changed := true } =
        ok offered ∧
      (if (((seg.flags &&& arrive.URG) != 0#u8) || (seg.text > 0#usize)) ||
          ((seg.flags &&& arrive.FIN) != 0#u8)
        then arrive.Conn.arrive_text bR bM eR eM offered seg bytes = ok after
        else after = offered) := by
  have hack0 : (seg.flags &&& arrive.ACK) ≠ 0#u8 := bne_iff_ne.mp ackSet
  have hnoRst0 : (seg.flags &&& arrive.RST) = 0#u8 := by simpa [bne_eq_false_iff_eq] using noRst
  have hsyn0 : (seg.flags &&& arrive.SYN) ≠ 0#u8 := bne_iff_ne.mp synSet
  have hbounds : c.incarnation.send.iss < ack ∧ ack ≤ c.incarnation.send.max := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, gt_iff_lt] at good
    exact ⟨Nat.lt_of_not_le good.1, Nat.le_of_not_lt good.2⟩
  have huna : decide (c.incarnation.send.una < ack) = true := (Bool.and_eq_true _ _).mp accepts |>.1
  have hstatus : TcpEffect.SynSentAckStatus c seg.flags seg.ack seg.stamps true := by
    rw [← huna]
    exact .ack hack0 lifted hbounds.1 hbounds.2 echoOk
  have hecn_eq : ∀ (agreedRow : conn.Conn B E),
      TcpEffect.synSentEcnInput agreedRow seg.flags true =
        { agreedRow with
          incarnation :=
            { agreedRow.incarnation with
              agreed := synAckAgreed agreedRow.incarnation.agreed
                agreedRow.incarnation.ecn.enabled seg.flags } } := by
    intro agreedRow
    unfold TcpEffect.synSentEcnInput synAckAgreed
    cases agreedRow.incarnation.ecn.enabled <;>
      cases ((seg.flags &&& arrive.ECE) != 0#u8) <;>
      cases ((seg.flags &&& arrive.CWR) != 0#u8) <;>
      simp
  match (TcpEffect.arrive_syn_sent_effect bR bM eR eM c mss ws sack_perm seg bytes shift
      (rep, after)).mp h with
  | .unacceptable_ack (lift_ok := lift_ok) (out_of_range := out_of_range) .. =>
    obtain rfl := ok_inj (lift_ok.symm.trans lifted)
    rcases out_of_range with h1 | h2
    · exact absurd h1 (Nat.not_le.mpr hbounds.1)
    · exact absurd h2 (Nat.not_lt.mpr hbounds.2)
  | .unsent_echo (unsent := unsent) .. => rw [echoOk] at unsent; cases unsent
  | .rst_reset (is_rst := is_rst) .. => exact absurd hnoRst0 is_rst
  | .rst_ignored (is_rst := is_rst) .. => exact absurd hnoRst0 is_rst
  | .no_syn (no_syn := no_syn) .. => exact absurd no_syn hsyn0
  | .zero_mss_reset (mss_ok := mss_ok) .. =>
    exact absurd rfl (room 0#u64 (by rwa [Library.option_is_some]))
  | .zero_mss_keep (ack_status := ack_status) .. => cases ack_status.det hstatus
  | .syn_received (ack_status := ack_status) .. => cases ack_status.det hstatus
  | .established (self4 := masked) (ack1 := ack1) (self5 := acked)
      (handshake := handshake) (ack1_ok := hack1) (syn_acked_ok := hacked)
      (offer_window_ok := hoffered) (no_urg := no_urg) (no_text := no_text) (no_fin := no_fin) .. =>
    match handshake with
    | .intro (self1 := heardRow) (irs := irs) (rcv_next := nxt) (self2 := agreedRow)
        (heard_ok := hheard) (irs_ok := hirs) (next_ok := hnxt) (agree_ok := hagree)
        (refresh_ok := hmasked) =>
      have hirs_val : irs.val = seq.CYCLE.val + seg.seq.val := by
        rw [TcpLayerArrive.add_ok _ _ _ hirs, core.convert.num.FromU64U32.from_val_eq]
      have hnxt_val : nxt.val = irs.val + 1 := TcpLayerArrive.add_ok _ _ _ hnxt
      have hafter : TcpEffect.synSentAfterAgree heardRow agreedRow true = agreedRow := by
        simp [TcpEffect.synSentAfterAgree]
      rw [hafter, hecn_eq] at hmasked
      have hurg : ((seg.flags &&& arrive.URG) != 0#u8) = false := by simp [no_urg]
      have hfin : ((seg.flags &&& arrive.FIN) != 0#u8) = false := by simp [no_fin]
      have hlen : ¬ (seg.text > 0#usize) := by rw [no_text]; exact Nat.lt_irrefl _
      refine ⟨rfl, heardRow, agreedRow, masked, acked, after, irs, nxt, ack1,
        (if masked.incarnation.send.next < ack1 then ack1 else masked.incarnation.send.next),
        hheard, hirs_val, hnxt_val, hagree, hmasked, hack1, rfl, hacked, hoffered, ?_⟩
      simp [hurg, hfin, hlen]
  | .established_text (self4 := masked) (ack1 := ack1) (self5 := acked) (self6 := offered)
      (handshake := handshake) (ack1_ok := hack1) (syn_acked_ok := hacked)
      (offer_window_ok := hoffered) (has_text_or_ctrl := has_ctrl) (arrive_text_ok := htext) .. =>
    match handshake with
    | .intro (self1 := heardRow) (irs := irs) (rcv_next := nxt) (self2 := agreedRow)
        (heard_ok := hheard) (irs_ok := hirs) (next_ok := hnxt) (agree_ok := hagree)
        (refresh_ok := hmasked) =>
      have hirs_val : irs.val = seq.CYCLE.val + seg.seq.val := by
        rw [TcpLayerArrive.add_ok _ _ _ hirs, core.convert.num.FromU64U32.from_val_eq]
      have hnxt_val : nxt.val = irs.val + 1 := TcpLayerArrive.add_ok _ _ _ hnxt
      have hafter : TcpEffect.synSentAfterAgree heardRow agreedRow true = agreedRow := by
        simp [TcpEffect.synSentAfterAgree]
      rw [hafter, hecn_eq] at hmasked
      have hctrl : ((((seg.flags &&& arrive.URG) != 0#u8) || decide (seg.text > 0#usize)) ||
          ((seg.flags &&& arrive.FIN) != 0#u8)) = true := by
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, gt_iff_lt]
        rcases has_ctrl with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      refine ⟨rfl, heardRow, agreedRow, masked, acked, offered, irs, nxt, ack1,
        (if masked.incarnation.send.next < ack1 then ack1 else masked.incarnation.send.next),
        hheard, hirs_val, hnxt_val, hagree, hmasked, hack1, rfl, hacked, hoffered, ?_⟩
      simpa only [hctrl, ↓reduceIte] using htext

#print axioms arrive_syn_sent_synAck_steps

/-- The row the steps of `arrive_syn_sent_synAck_steps` leave before the
segment's text is processed: ESTABLISHED, with SND.UNA = SEG.ACK,
SND.NXT = max(SND.NXT, SEG.ACK), SND.WND the unscaled SEG.WND, SND.WL1 = IRS,
SND.WL2 = SEG.ACK, IRS = SEG.SEQ and RCV.NXT = RCV.UP = SEG.SEQ+1, an ACK
owed, and the options `agree` read with the ECN agreement of the
`<SYN,ACK>`. -/
theorem synAck_offered_facts {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (shift : U8) (ack : U64)
    {heardRow agreedRow masked acked offered : conn.Conn B E} {irs nxt ack1 next : U64}
    (shiftOk : shift.val ≤ 14)
    (lifted : seq.lift_seq c.send.una seg.ack = ok ack)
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
              agreed := synAckAgreed agreedRow.incarnation.agreed
                agreedRow.incarnation.ecn.enabled seg.flags } } = ok masked)
    (hack1 : seq.lift_seq masked.incarnation.send.una seg.ack = ok ack1)
    (hnext : next = (if masked.incarnation.send.next < ack1 then ack1
      else masked.incarnation.send.next))
    (hacked : arrive.Conn.syn_acked bR bM eR eM
        { masked with
          incarnation :=
            { masked.incarnation with
              state := conn.State.Established,
              has_rx_ack_window := true,
              last_rx_ack_window := seg.window,
              send := { masked.incarnation.send with
                una := ack1,
                next := next,
                window := core.convert.num.FromU64U16.from seg.window,
                wl1 := masked.incarnation.recv.irs,
                wl2 := ack1,
                max_window := core.convert.num.FromU64U16.from seg.window,
                taken := core.convert.num.FromU64U16.from seg.window,
                edge := core.num.U64.saturating_add ack1 (core.convert.num.FromU64U16.from seg.window) } } } seg = ok acked)
    (hoffered : arrive.Conn.offer_window bR bM eR eM
        { acked with
            incarnation := { acked.incarnation with
              ack_owed := true },
            changed := true } =
        ok offered) :
    ack1 = ack ∧
    ∃ edge : U64,
      offered.incarnation.state = .Established ∧
      offered.incarnation.send = { c.incarnation.send with
        una := ack,
        next := (if c.incarnation.send.next < ack then ack else c.incarnation.send.next),
        window := core.convert.num.FromU64U16.from seg.window,
        wl1 := irs,
        wl2 := ack,
        max_window := core.convert.num.FromU64U16.from seg.window,
        taken := core.convert.num.FromU64U16.from seg.window,
        edge := core.num.U64.saturating_add ack (core.convert.num.FromU64U16.from seg.window) } ∧
      offered.incarnation.recv = { c.incarnation.recv with
        next := nxt, edge := edge, irs := irs, urgent := nxt } ∧
      offered.incarnation.ack_owed = true ∧
      offered.changed = true ∧
      offered.owes = true ∧
      offered.incarnation.has_rx_ack_window = true ∧
      offered.incarnation.last_rx_ack_window = seg.window ∧
      offered.incarnation.agreed = synAckAgreed agreedRow.incarnation.agreed
        agreedRow.incarnation.ecn.enabled seg.flags ∧
      offered.incarnation.agreed.send_mss.val ≤ 65535 ∧
      offered.incarnation.agreed.send_shift.val ≤ 14 ∧
      offered.incarnation.agreed.receive_shift.val ≤ 14 ∧
      offered.incarnation.ends = c.incarnation.ends ∧
      offered.early = c.early ∧
      offered.recv_buffer = c.recv_buffer ∧
      offered.send_buffer = c.send_buffer ∧
      offered.generation = c.generation ∧
      offered.bound = c.bound ∧
      offered.reset = c.reset ∧
      offered.reports = c.reports := by
  have k0 : Kept { c with owes := true } heardRow := heard_kept bR bM eR eM _ _ _ hheard
  obtain ⟨a, ha, a_st, a_gen, a_ends, a_bound, -, -, -, a_owes, -, -, a_ackow, -, a_reset,
      a_send, a_recv, -, -, a_reports, -, a_mss, -, a_ss, a_rs, -, -, -, -, a_sbuf, a_rbuf,
      a_early⟩ :=
    TcpLayerTopHandshakeConnOps.agree_spec bR bM eR eM _ mss ws seg.stamps sack_perm shift shiftOk
  rw [hagree] at ha
  obtain rfl := ok_inj ha
  obtain ⟨mask, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result bR bM eR eM _ masked hmasked
  have sendEq : agreedRow.incarnation.send = c.incarnation.send := a_send.trans k0.send
  have ackEq : ack1 = ack := by
    have : seq.lift_seq c.send.una seg.ack = ok ack1 := by
      rw [← hack1]; exact congrArg (fun u => seq.lift_seq u seg.ack) (congrArg conn.Sending.una sendEq).symm
    exact ok_inj (this.symm.trans lifted)
  subst ackEq
  have k3 := syn_acked_kept bR bM eR eM _ _ seg hacked
  obtain ⟨edge, rfl⟩ := offer_window_shape bR bM eR eM _ _ hoffered
  have recvA : agreedRow.incarnation.recv = { c.incarnation.recv with
      next := nxt, edge := nxt, irs := irs, urgent := nxt } := by
    have hr : heardRow.incarnation.recv = c.incarnation.recv := k0.recv
    refine a_recv.trans ?_
    dsimp only
    rw [hr]
  have agreedEq : acked.incarnation.agreed = synAckAgreed agreedRow.incarnation.agreed
      agreedRow.incarnation.ecn.enabled seg.flags := k3.agreed
  have agreedBounds : (synAckAgreed agreedRow.incarnation.agreed
      agreedRow.incarnation.ecn.enabled seg.flags).send_mss = agreedRow.incarnation.agreed.send_mss ∧
      (synAckAgreed agreedRow.incarnation.agreed
      agreedRow.incarnation.ecn.enabled seg.flags).send_shift = agreedRow.incarnation.agreed.send_shift ∧
      (synAckAgreed agreedRow.incarnation.agreed
      agreedRow.incarnation.ecn.enabled seg.flags).receive_shift =
        agreedRow.incarnation.agreed.receive_shift := by
    exact ite_ecn_fields _ _
  refine ⟨rfl, edge, k3.state, ?_, ?_, rfl, rfl, k3.owes.trans (a_owes.trans k0.owes),
    k3.has_rx_ack_window, k3.last_rx_ack_window, agreedEq,
    by rw [agreedEq, agreedBounds.1]; exact a_mss,
    by rw [agreedEq, agreedBounds.2.1]; exact a_ss,
    by rw [agreedEq, agreedBounds.2.2]; exact a_rs,
    k3.ends.trans (a_ends.trans k0.ends), k3.early.trans (a_early.trans k0.early),
    k3.recv_buffer.trans (a_rbuf.trans k0.recv_buffer),
    k3.send_buffer.trans (a_sbuf.trans k0.send_buffer),
    k3.generation.trans (a_gen.trans k0.generation),
    k3.bound.trans (a_bound.trans k0.bound), k3.reset.trans (a_reset.trans k0.reset),
    k3.reports.trans (a_reports.trans k0.reports)⟩
  · show acked.incarnation.send = _
    rw [k3.send]
    show ({ agreedRow.incarnation.send with
      una := ack1, next := next, window := core.convert.num.FromU64U16.from seg.window,
      wl1 := agreedRow.incarnation.recv.irs, wl2 := ack1,
      max_window := core.convert.num.FromU64U16.from seg.window,
      taken := core.convert.num.FromU64U16.from seg.window,
      edge := core.num.U64.saturating_add ack1 (core.convert.num.FromU64U16.from seg.window) } : conn.Sending) = _
    rw [hnext, recvA]
    simp only [sendEq]
  · show ({ acked.incarnation.recv with edge := edge } : conn.Receiving) = _
    rw [k3.recv]
    show ({ agreedRow.incarnation.recv with edge := edge } : conn.Receiving) = _
    rw [recvA]

#print axioms synAck_offered_facts

private theorem bind_eq_of_ok {α β : Type} {m : Result α} {f : α → Result β} {v : α}
    (h : m = ok v) : (do let x ← m; f x) = f v := by
  rw [h, bind_ok]

/-- `arrive_syn_sent` runs for a `<SYN,ACK>` with an acceptable ACK, no RST and
a nonzero effective send MSS, through the native steps, up to the text of the
segment: the result is `Reply.None` with the row `offered`, or with what
`arrive_text` makes of it when the segment carries URG, text or FIN. -/
theorem arrive_syn_sent_synAck_run {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM)
    (c : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (bytes : Slice U8) (shift : U8) (ack v : U64)
    (ackSet : ((seg.flags &&& arrive.ACK) != 0#u8) = true)
    (lifted : seq.lift_seq c.send.una seg.ack = ok ack)
    (good : ((ack <= c.send.iss) || (ack > c.send.max)) = false)
    (echoOk : TcpEffect.echoesUnsent c seg.stamps = false)
    (accepts : ((c.send.una < ack) && (ack <= c.send.max)) = true)
    (noRst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (mssv : arrive.Conn.send_mss_for bR bM eR eM { c with owes := true } mss
      (core.option.Option.is_some seg.stamps) = ok v)
    (nonzero : v ≠ 0#u64)
    (shiftOk : shift.val ≤ 14)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbnd : (RttProofs.tcp c.rtt).Bounded)
    (table : ∀ una ack, TcpLayerTopCloseArriveAckSpec.TableAnswers eR eM c una ack)
    (bufLe : c.recv_buffer.len.val ≤ (lw.view c.recv_buffer.storage).length) :
    ∃ offered : conn.Conn B E,
      arrive.Conn.arrive_syn_sent bR bM eR eM c mss ws sack_perm seg bytes shift =
        (if (((seg.flags &&& arrive.URG) != 0#u8) || (seg.text > 0#usize)) ||
            ((seg.flags &&& arrive.FIN) != 0#u8)
          then (do
            let final ← arrive.Conn.arrive_text bR bM eR eM offered seg bytes
            ok (arrive.Reply.None, final))
          else ok (arrive.Reply.None, offered)) := by
  obtain ⟨heardRow, hheard, -⟩ := TcpLayerTopHandshakeConnSpecs.heard_spec bR bM eR eM
    { c with owes := true } c.now
  have k0 : Kept { c with owes := true } heardRow := heard_kept bR bM eR eM _ _ _ hheard
  have r0 := heard_rtt bR bM eR eM _ _ _ hheard
  have hcast : (core.convert.num.FromU64U32.from seg.seq).val = seg.seq.val :=
    core.convert.num.FromU64U32.from_val_eq seg.seq
  have hseqb : seg.seq.val < 4294967296 := by have := seg.seq.hBounds; simpa using this
  have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  obtain ⟨irs, hirs, hirsv⟩ := ok_of_spec
    (UScalar.add_spec (x := seq.CYCLE) (y := core.convert.num.FromU64U32.from seg.seq)
      (by rw [hcast, hcyc]; simp only [UScalar.max, UScalarTy.numBits]; omega))
  obtain ⟨nxt, hnxt, hnxtv⟩ := ok_of_spec
    (UScalar.add_spec (x := irs) (y := 1#u64)
      (by rw [hirsv, hcast, hcyc]; simp only [UScalar.max, UScalarTy.numBits]; scalar_tac))
  obtain ⟨agreedRow, hagree, -, -, -, -, -, -, -, -, -, -, -, -, -, a_send, a_recv, -, -, -, -,
      -, -, -, a_rs, -, -, -, -, -, a_rbuf, -⟩ :=
    TcpLayerTopHandshakeConnOps.agree_spec bR bM eR eM
      { heardRow with
        incarnation :=
          { heardRow.incarnation with
            last_ack_sent := nxt,
            recv := { heardRow.incarnation.recv with
              next := nxt, edge := nxt, irs := irs, urgent := nxt },
            recv_cold := { heardRow.incarnation.recv_cold with consumed := nxt } } }
      mss ws seg.stamps sack_perm shift shiftOk
  have r1 := agree_rtt bR bM eR eM _ _ _ _ _ _ _ hagree
  obtain ⟨mask, hmasked, -⟩ := TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_spec bR bM eR eM
    { agreedRow with
      incarnation :=
        { agreedRow.incarnation with
          agreed := synAckAgreed agreedRow.incarnation.agreed
            agreedRow.incarnation.ecn.enabled seg.flags,
          ecn := { agreedRow.incarnation.ecn with enabled := agreedRow.incarnation.ecn.enabled } } }
  have sendEq : agreedRow.incarnation.send = c.incarnation.send := a_send.trans k0.send
  have hack1 : seq.lift_seq agreedRow.incarnation.send.una seg.ack = ok ack := by
    rw [sendEq]; exact lifted
  let next : U64 := if agreedRow.incarnation.send.next < ack then ack
    else agreedRow.incarnation.send.next
  let synRow : conn.Conn B E :=
    { agreedRow with
      incarnation :=
        { agreedRow.incarnation with
          agreed := synAckAgreed agreedRow.incarnation.agreed
            agreedRow.incarnation.ecn.enabled seg.flags,
          cold_mask := mask,
          state := conn.State.Established,
          has_rx_ack_window := true,
          last_rx_ack_window := seg.window,
          send := { agreedRow.incarnation.send with
            una := ack,
            next := next,
            window := core.convert.num.FromU64U16.from seg.window,
            wl1 := agreedRow.incarnation.recv.irs,
            wl2 := ack,
            max_window := core.convert.num.FromU64U16.from seg.window,
            taken := core.convert.num.FromU64U16.from seg.window,
            edge := core.num.U64.saturating_add ack (core.convert.num.FromU64U16.from seg.window) } } }
  have cfgEq : synRow.incarnation.rtt_config = c.incarnation.rtt_config := r1.2.trans r0.2
  have rttEq : synRow.incarnation.rtt = c.incarnation.rtt := r1.1.trans r0.1
  obtain ⟨acked, hacked, -⟩ := TcpLayerTopHandshakeSynSentSpecs.syn_acked_spec bR bM eR eM
    synRow seg
    (by show (RttProofs.config synRow.incarnation.rtt_config).Valid; rw [cfgEq]; exact hvalid)
    (by show (RttProofs.tcp synRow.incarnation.rtt).Bounded; rw [rttEq]; exact hbnd)
    (by
      have hgood : ¬ ack.val ≤ c.incarnation.send.iss.val := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at good
        exact good.1
      have hbound : ack.val ≤ U64.max := by scalar_tac
      show synRow.incarnation.send.iss.val + 1 ≤ U64.max
      show agreedRow.incarnation.send.iss.val + 1 ≤ U64.max
      rw [sendEq]; omega)
    (by
      have agreedTable : agreedRow.flight = heardRow.flight :=
        (agree_flight bR bM eR eM _ _ _ _ _ _ _ hagree :)
      have heardTable : heardRow.flight = c.flight := (heard_flight bR bM eR eM _ _ _ hheard :)
      change ∃ sentAt, flight.Flight.sent_once eR eM agreedRow.flight _ _
        (TcpEffect.sendingFinAt agreedRow.incarnation.send.fin) = ok sentAt
      rw [agreedTable, heardTable, sendEq]
      exact table _ _)
  have k3 := syn_acked_kept bR bM eR eM _ _ seg hacked
  have recvA : acked.incarnation.recv = { c.incarnation.recv with
      next := nxt, edge := nxt, irs := irs, urgent := nxt } := by
    refine k3.recv.trans (a_recv.trans ?_)
    dsimp only
    rw [k0.recv]
  have rsA : acked.incarnation.agreed.receive_shift.val ≤ 14 := by
    rw [k3.agreed]
    show (synAckAgreed agreedRow.incarnation.agreed agreedRow.incarnation.ecn.enabled
      seg.flags).receive_shift.val ≤ 14
    rw [synAckAgreed_receive_shift]
    exact a_rs
  have one : (1#u64 : U64).val = 1 := rfl
  have nxtBound : nxt.val < 2 ^ 34 := by rw [hnxtv, hirsv, hcast, hcyc, one]; omega
  obtain ⟨edge, hoffered, -⟩ := TcpLayerTopHandshakeConnOps.offer_window_spec bR bM eR eM lw
    { acked with
        incarnation := { acked.incarnation with
          ack_owed := true },
        changed := true }
    (by
      show acked.recv_buffer.len.val ≤ (lw.view acked.recv_buffer.storage).length
      rw [k3.recv_buffer, a_rbuf, k0.recv_buffer]; exact bufLe)
    rsA
    (by
      show (acked.incarnation.recv.edge.val - acked.incarnation.recv.next.val) +
        acked.incarnation.agreed.send_mss.val ≤ U64.max
      rw [recvA]
      have := acked.incarnation.agreed.send_mss.hBounds
      simp only [Nat.sub_self, Nat.zero_add]
      scalar_tac)
    (by
      show acked.incarnation.recv.next.val + 65535 * 2 ^ 14 ≤ U64.max
      rw [recvA]; scalar_tac)
    (by
      show acked.incarnation.recv.next.val ≤ seq.LIMIT.val - 2
      rw [recvA]
      have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
      dsimp only
      omega)
  refine ⟨{ acked with
    incarnation := { acked.incarnation with
      ack_owed := true
      recv := { acked.incarnation.recv with edge := edge } },
    changed := true }, ?_⟩
  have hbounds : c.incarnation.send.iss < ack ∧ ack ≤ c.incarnation.send.max := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, gt_iff_lt] at good
    exact ⟨Nat.lt_of_not_le good.1, Nat.le_of_not_lt good.2⟩
  have huna : decide (c.incarnation.send.una < ack) = true := (Bool.and_eq_true _ _).mp accepts |>.1
  have hstatus : TcpEffect.SynSentAckStatus c seg.flags seg.ack seg.stamps true := by
    rw [← huna]
    exact .ack (bne_iff_ne.mp ackSet) lifted hbounds.1 hbounds.2 echoOk
  have hnoRst0 : (seg.flags &&& arrive.RST) = 0#u8 := by simpa [bne_eq_false_iff_eq] using noRst
  have hmms' : arrive.Conn.send_mss_for bR bM eR eM { c with owes := true } mss
      seg.stamps.isSome = ok v := by rwa [Library.option_is_some] at mssv
  have hecn : TcpEffect.synSentEcnInput (TcpEffect.synSentAfterAgree heardRow agreedRow true)
      seg.flags true =
      { agreedRow with
        incarnation :=
          { agreedRow.incarnation with
            agreed := synAckAgreed agreedRow.incarnation.agreed
              agreedRow.incarnation.ecn.enabled seg.flags } } := by
    unfold TcpEffect.synSentEcnInput TcpEffect.synSentAfterAgree synAckAgreed
    cases h : agreedRow.incarnation.ecn.enabled <;>
      cases ((seg.flags &&& arrive.ECE) != 0#u8) <;>
      cases ((seg.flags &&& arrive.CWR) != 0#u8) <;>
      simp [h]
  have hhs : TcpEffect.SynSentHandshake bR bM eR eM c mss ws sack_perm seg shift true _ :=
    .intro hheard hirs hnxt hagree (by rw [hecn]; exact hmasked)
  exact TcpEffect.arrive_syn_sent_synAck_eq bR bM eR eM hstatus hnoRst0 (bne_iff_ne.mp synSet)
    hmms' nonzero hhs hack1 hacked hoffered

#print axioms arrive_syn_sent_synAck_run

/-! ## The host step for a bare `<SYN,ACK>` -/

variable {M Bf Rn Rw Ow : Type}

/-- The host's `takeGeneral` for a quiet SYN-SENT row with a sent SYN and a
`<SYN,ACK>` with an acceptable ACK, no RST, a nonzero effective send MSS, and
no URG, text or FIN: the row `arrive_syn_sent` returns (in ESTABLISHED, by
`arrive_syn_sent_synAck_steps` and `synAck_offered_facts`) is written back
with no reply. -/
theorem take_general_synSent_synAck_bare {mtu : U32}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (sy : Syns) (traffic : U8) (now : U64)
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {i : Usize} {row : conn.Conn Bf Rn} {clock ack v : U64}
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hfind : Tcp.find_for mem { s with clock := clock } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i))
    (hslot : SlotSome mem s i row) (hst : row.state = .SynSent)
    (sent : row.send.iss.val < row.send.max.val)
    (hnow : clock.val = max (callTime now) s.clock.val) (oldClock : row.now.val ≤ clock.val)
    (hwake : ¬ (row.timers.wake ≤ clock ∧ row.timers.wake < seq.FAR))
    (htw : ¬ (clock = seq.FAR ∧ row.incarnation.tw_at_far = true))
    (huna : row.send.una.val < 2 ^ 62)
    (ackSet : ((sg.flags &&& arrive.ACK) != 0#u8) = true)
    (lifted : seq.lift_seq row.send.una sg.ack = ok ack)
    (good : ((ack <= row.send.iss) || (ack > row.send.max)) = false)
    (echoOk : TcpEffect.echoesUnsent { row with now := clock } sg.stamps = false)
    (accepts : ((row.send.una < ack) && (ack <= row.send.max)) = true)
    (noRst : ((sg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((sg.flags &&& arrive.SYN) != 0#u8) = true)
    (mssv : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := clock, owes := true }
      decoded.options.mss (core.option.Option.is_some sg.stamps) = ok v)
    (nonzero : v ≠ 0#u64)
    (shiftOk : row.agreed.receive_shift.val ≤ 14)
    (hvalid : (RttProofs.config row.rtt_config).Valid)
    (hbnd : (RttProofs.tcp row.rtt).Bounded)
    (table : ∀ una ack, TcpLayerTopCloseArriveAckSpec.TableAnswers
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row una ack)
    (bufLe : row.recv_buffer.len.val ≤ (lw.view row.recv_buffer.storage).length)
    (bare : ((((sg.flags &&& arrive.URG) != 0#u8) || (sg.text > 0#usize)) ||
      ((sg.flags &&& arrive.FIN) != 0#u8)) = false) :
    ∃ (after : conn.Conn Bf Rn) (rows_final : Rw),
      arrive.Conn.arrive_syn_sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := clock } decoded.options.mss
        decoded.options.window_scale decoded.options.sack_permitted sg bytes
        row.agreed.receive_shift = ok (.None, after) ∧
      TcpEffect.takeGeneral mem s net bytes sy traffic now mtu =
        ok (.Row i, { s with
          clock := clock
          rows := rows_final
          reports_owed := after.reports.pending || (row.reports.pending || s.reports_owed)
          advice_owed := row.retrans.negative_advice_owed || s.advice_owed }) ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows_final =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_final i =
        ok (some (TcpEffect.waitedRow after)) ∧
      ∀ j, j ≠ i → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_final j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := by
  obtain ⟨after, run⟩ := arrive_syn_sent_synAck_run mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst lw { row with now := clock } decoded.options.mss
    decoded.options.window_scale decoded.options.sack_permitted sg bytes row.agreed.receive_shift
    ack v ackSet lifted good echoOk accepts noRst synSet mssv nonzero shiftOk hvalid hbnd table bufLe
  rw [bare] at run
  simp only [Bool.false_eq_true, ↓reduceIte] at run
  obtain ⟨rows_final, take, count, slot, others⟩ :=
    TcpLayerTopHandshakeSynSentProcessStep.take_general_synSent_process mem laws s net bytes sy traffic
      now hdec hseg hign hfind hslot hst sent hnow oldClock hwake htw huna noRst
      (fun _ picked native => by
        rw [lifted] at native
        obtain rfl := ok_inj native
        rw [good, echoOk]
        rfl)
      mssv nonzero run
  exact ⟨after, rows_final, run, take, count, slot, others⟩

#print axioms take_general_synSent_synAck_bare

end TcpLayerTopHandshakeSynSentEstRow
