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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveFinSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Open.Total
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Take.Text
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Ops
import TcpLayer.Lemmas.Data.Arrive.Text.ArriveResetSyncRttSpec
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynFirstHandoffNone
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynSpec
import TcpLayer.Lemmas.Handshake.Conn.Specs.OpenPassiveSpec
import TcpLayer.Lemmas.Handshake.SynSent.Est.Row.SynAckedKept
import TcpLayer.Lemmas.Handshake.SynSent.Est.Row.TakeGeneralSynSentSynAckBare
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.SynAckOfferedReady
import TcpLayer.Lemmas.Handshake.SynSent.Process.Step
import TcpLayer.Lemmas.Handshake.SynSent.Specs
import TcpLayer.Lemmas.Handshake.SynSent.Take
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.SynSent.ArriveTextSynAck
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Arrive.ArriveSynSent
import TcpLayer.Lemmas.Cookie.NoKeyTactic

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines (callTime)
open TcpLayerArrive (bind_ok_inv ok_inj)
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
open TcpLayerTopInv TcpLayerTopAssembly

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentEstText

open TcpLayerTopHandshakeSynSentEstRow

/-- `arrive_syn_sent_synAck_run` with the rows of its steps named: for a
`<SYN,ACK>` with an acceptable ACK, no RST and a nonzero effective send MSS,
the native steps of `arrive_syn_sent_synAck_steps` run, and `arrive_syn_sent`
is `Reply.None` with the row `offered` they leave, or with what `arrive_text`
makes of it when the segment carries URG, text or FIN. -/
theorem arrive_syn_sent_synAck_run_rows {B E : Type}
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
    ∃ (heardRow agreedRow masked acked offered : conn.Conn B E) (irs nxt : U64),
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
      seq.lift_seq masked.incarnation.send.una seg.ack = ok ack ∧
      arrive.Conn.syn_acked bR bM eR eM
        { masked with
          incarnation :=
            { masked.incarnation with
              state := conn.State.Established,
              has_rx_ack_window := true,
              last_rx_ack_window := seg.window,
              send := { masked.incarnation.send with
                una := ack,
                next := (if masked.incarnation.send.next < ack then ack
                  else masked.incarnation.send.next),
                window := core.convert.num.FromU64U16.from seg.window,
                wl1 := masked.incarnation.recv.irs,
                wl2 := ack,
                max_window := core.convert.num.FromU64U16.from seg.window,
                taken := core.convert.num.FromU64U16.from seg.window,
                edge := core.num.U64.saturating_add ack (core.convert.num.FromU64U16.from seg.window) } } } seg = ok acked ∧
      arrive.Conn.offer_window bR bM eR eM
        { acked with
            incarnation := { acked.incarnation with
              ack_owed := true },
            changed := true } =
        ok offered ∧
      arrive.Conn.arrive_syn_sent bR bM eR eM c mss ws sack_perm seg bytes shift =
        (if Textual seg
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
  refine ⟨heardRow, agreedRow, _, acked, { acked with
    incarnation := { acked.incarnation with
      ack_owed := true
      recv := { acked.incarnation.recv with edge := edge } },
    changed := true }, irs, nxt, hheard, by rw [hirsv, hcast], by rw [hnxtv]; rfl, hagree,
    hmasked, hack1, hacked, hoffered, ?_⟩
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

#print axioms arrive_syn_sent_synAck_run_rows

/-- `arrive_text` on an ESTABLISHED row with no peer FIN and no kept FIN,
RCV.NXT within an edge below `LIMIT`: `TextShape` (it never takes the LIMIT
reset), with RCV.NXT still at most the edge. -/
theorem arrive_text_established_shape {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c final : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice U8}
    (state : c.incarnation.state = .Established) (mask : ColdMaskSound c)
    (ring : RingWf lwB c.recv_buffer)
    (runs : TcpLayerSackInv.RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val (c.recv.next.val +
        ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (fresh : c.incarnation.recv.fin = false) (hnk : ¬ TcpLayerArrive.KeptFin c)
    (window : c.recv.next.val ≤ c.recv.edge.val) (edge : c.recv.edge.val < seq.LIMIT.val)
    (fits : seg.at.val + seg.text.val ≤ bytes.length)
    (skip : ∀ pos : U64, seq.lift_seq c.recv.next seg.seq = ok pos →
      c.recv.next.val - pos.val < 2 ^ UScalarTy.Usize.numBits)
    (run : arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok final) :
    TextShape c final := by
  have bounded := Nat.lt_of_le_of_lt window edge
  have bufferBound : c.recv_buffer.len.val < 2 ^ 64 - 1 := by
    have used := ring.2.1
    have storage := ring.1
    have usizeBound : Usize.max < 2 ^ 64 := by
      rw [Usize.max_def]
      rcases System.Platform.numBits_eq with bits | bits <;> simp [Usize.numBits, bits]
    omega
  have unchanged : ({ c with incarnation.state := c.incarnation.state } : conn.Conn B E) = c := rfl
  unfold arrive.Conn.arrive_text at run
  rw [state] at run
  simp only [bind_ok, uncurry_apply_pair, TcpLayerHas.has_eq, lift] at run
  obtain ⟨position, liftRun, run⟩ := TcpLayerArrive.bind_ok_inv run
  obtain ⟨textPos, posRun, run⟩ := TcpLayerArrive.bind_ok_inv run
  have sameState : ({ c with incarnation.state := .Established } : conn.Conn B E) = c := by
    rw [← state, unchanged]
  simp only [sameState, Bool.and_true] at run
  have textAfter : c.recv.next.val - textPos.val < 2 ^ UScalarTy.Usize.numBits := by
    have offset := TcpLayerArrive.add_ok position
      (core.convert.num.FromU64Bool.from ((seg.flags &&& arrive.SYN) != 0#u8)) textPos posRun
    have := skip position liftRun
    omega
  obtain ⟨input, urgentRun, run⟩ := TcpLayerArrive.bind_ok_inv run
  -- The urgent pointer.
  have inputFrame : TextShape c input ∧ input.incarnation.state = .Established ∧
      ColdMaskSound input ∧ input.recv.next = c.recv.next ∧ input.recv.edge = c.recv.edge ∧
      input.recv_buffer = c.recv_buffer ∧ input.early = c.early ∧
      input.incarnation.recv.fin = false ∧ ¬ TcpLayerArrive.KeptFin input := by
    split at urgentRun
    · obtain ⟨_, _, _, _, actual, _, sound, _⟩ :=
        TcpLayerTopCloseArriveTextSpec.note_urgent_total_spec iR iM eR eM c seg c.recv.next
          bounded bufferBound mask
      have marker := note_urgent_early_fin iR iM eR eM _ _ _ _ urgentRun
      rw [urgentRun] at actual
      obtain rfl := TcpLayerArrive.ok_inj actual
      refine ⟨TextShape.of_eq rfl, state, sound, rfl, rfl, rfl, rfl, fresh, ?_⟩
      intro kept
      exact hnk ⟨by rw [← marker]; exact kept.1, by rw [← marker]; exact kept.2⟩
    · rw [← TcpLayerArrive.ok_inj urgentRun]
      exact ⟨TextShape.refl c, state, mask, rfl, rfl, rfl, rfl, fresh, hnk⟩
  obtain ⟨inputShape, inputState, inputMask, inputNext, inputEdge, inputRing, inputEarly,
    inputFin, inputKept⟩ := inputFrame
  obtain ⟨⟨body, whole⟩, textRun, run⟩ := TcpLayerArrive.bind_ok_inv run
  simp only [uncurry_apply_pair, bind_ok, TcpLayerHas.has_eq] at run
  -- The text.
  have bodyFrame : TextShape input body ∧ body.incarnation.state = .Established ∧
      body.incarnation.recv.fin = false ∧ body.recv.next.val ≤ c.recv.edge.val ∧
      body.recv.edge = c.recv.edge := by
    split at textRun
    · obtain ⟨wnd, _, textRun⟩ := TcpLayerArrive.bind_ok_inv textRun
      split at textRun
      · obtain ⟨⟨takenWhole, taken⟩, takeRun, textRun⟩ := TcpLayerArrive.bind_ok_inv textRun
        simp only [uncurry_apply_pair, Result.ok.injEq, Prod.mk.injEq] at textRun
        obtain ⟨rfl, rfl⟩ := textRun
        obtain ⟨_, _, _, _, _, _, _, _, _, _, actual, _, upper, _⟩ :=
          TcpLayerTopCloseArriveTextSpec.take_text_total_spec iR iM eR eM lwB lwE input seg bytes
            textPos inputMask (by rw [inputRing]; exact ring)
            (by rw [inputEarly, inputRing, inputNext, inputEdge]; exact runs)
            (by rw [inputNext, inputEdge]; exact window)
            (by rw [inputEdge]; exact edge.le) fits (by rw [inputNext]; exact textAfter) inputKept
        rw [takeRun] at actual
        obtain ⟨_, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj actual)
        exact ⟨TextShape.of_eq rfl, inputState, inputFin, by rw [← inputEdge]; exact upper,
          inputEdge⟩
      · obtain ⟨rfl, _⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj textRun)
        exact ⟨TextShape.refl _, inputState, inputFin, by rw [inputNext]; exact window, inputEdge⟩
    · simp only [↓reduceIte] at textRun
      obtain ⟨⟨owed, ws⟩, _, textRun⟩ := TcpLayerArrive.bind_ok_inv textRun
      simp only [uncurry_apply_pair, Result.ok.injEq, Prod.mk.injEq] at textRun
      obtain ⟨rfl, _⟩ := textRun
      exact ⟨TextShape.of_eq rfl, inputState, inputFin,
        by show input.recv.next.val ≤ _; rw [inputNext]; exact window, inputEdge⟩
  obtain ⟨bodyShape, bodyState, bodyFin, bodyUpper, bodyEdge⟩ := bodyFrame
  have bodyBound : body.recv.next.val < seq.LIMIT.val := Nat.lt_of_le_of_lt bodyUpper edge
  obtain ⟨next, finRun, run⟩ := TcpLayerArrive.bind_ok_inv run
  -- The FIN.
  have nextFrame : TextShape body next ∧ next.recv.next.val < seq.LIMIT.val := by
    split at finRun
    · split at finRun
      · rename_i reached
        have below : body.recv.next.val < body.recv.edge.val := by
          have hb : body.recv.fin = false := bodyFin
          simp only [hb, Bool.false_or, decide_eq_true_eq] at reached
          exact reached
        obtain ⟨actual, actualRun, -, firstFin⟩ :=
          TcpLayerTopCloseArriveSpec.arrive_fin_spec iR iM eR eM body bodyBound
        rw [finRun] at actualRun
        obtain rfl := TcpLayerArrive.ok_inj actualRun
        obtain ⟨next1, next1Value, _, _, _, established, _⟩ := firstFin bodyFin
        obtain ⟨off, on⟩ := established bodyState
        have nextBound : next1.val < seq.LIMIT.val := by
          have b1 : body.incarnation.recv.next.val < body.incarnation.recv.edge.val := below
          have b2 : body.incarnation.recv.edge = c.incarnation.recv.edge := bodyEdge
          have e2 : c.incarnation.recv.edge.val < seq.LIMIT.val := edge
          rw [b2] at b1
          omega
        cases idle : body.incarnation.idle
        · rw [off idle]
          exact ⟨TextShape.of_eq rfl, nextBound⟩
        · obtain ⟨_, _, shape, _⟩ := on idle
          rw [shape]
          exact ⟨TextShape.of_eq rfl, nextBound⟩
      · rw [← TcpLayerArrive.ok_inj finRun]
        exact ⟨TextShape.of_eq rfl, bodyBound⟩
    · split at finRun
      · obtain ⟨positionFin, _, finRun⟩ := TcpLayerArrive.bind_ok_inv finRun
        rcases TcpLayerTier1.hold_fin_cases iR iM eR eM body next positionFin finRun with
          same | ⟨_, _, held, _, _⟩ | ⟨_, _, -, held, _⟩
        · rw [same]; exact ⟨TextShape.refl _, bodyBound⟩
        · rw [held]; exact ⟨TextShape.of_eq rfl, bodyBound⟩
        · rw [held]; exact ⟨TextShape.of_eq rfl, bodyBound⟩
      · rw [← TcpLayerArrive.ok_inj finRun]
        exact ⟨TextShape.refl _, bodyBound⟩
  obtain ⟨nextShape, nextBound⟩ := nextFrame
  -- No LIMIT reset.
  split at run
  · rename_i reached
    have : seq.LIMIT.val ≤ next.recv.next.val := reached
    omega
  · rw [← TcpLayerArrive.ok_inj run]
    exact inputShape.trans (bodyShape.trans nextShape)

#print axioms arrive_text_established_shape

/-- The text stage of a `<SYN,ACK>` on the ESTABLISHED row `offered` the steps
leave (RCV.NXT = SEG.SEQ + 1, no peer FIN, no held runs, no kept FIN, the edge
in `[RCV.NXT, LIMIT)`): `SynAckAfter`. With URG, text or FIN this is
`arrive_text` (`TcpLayerSynSent.arrive_text_syn_ack` for the state, the send
side and the owed ACK, `arrive_text_open_total_timer_spec` for the rest);
otherwise the row is `offered`. -/
theorem synAck_text_stage_after {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {offered after : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice U8}
    (hst : offered.incarnation.state = .Established)
    (hack : offered.incarnation.ack_owed = true)
    (hearly : offered.early.len = 0#usize)
    (hfin0 : offered.incarnation.recv.fin = false)
    (hnext : offered.incarnation.recv.next.val = seq.CYCLE.val + seg.seq.val + 1)
    (hsyn : (TcpProtoSpec.Flags.ofNat seg.flags.val).syn = true)
    (hlt : seg.text.val < 4294967296)
    (hcms : ColdMaskSound offered) (hwf : RingWf lwB offered.recv_buffer)
    (hnk : ¬ TcpLayerArrive.KeptFin offered)
    (hle : offered.recv.next.val ≤ offered.recv.edge.val)
    (hedge : offered.recv.edge.val < seq.LIMIT.val)
    (hfit : seg.at.val + seg.text.val ≤ bytes.length)
    (stage : SynAckTextStage iR iM eR eM offered seg bytes after) :
    SynAckAfter lwB lwE seg offered after := by
  have runs0 := runs_of_empty lwB lwE hearly
  unfold SynAckTextStage at stage
  split at stage
  · obtain ⟨send, owed, state, estFin⟩ :=
      TcpLayerSynSent.arrive_text_syn_ack iR iM eR eM offered after seg bytes hst hack hearly hfin0
        hnext hsyn hlt stage
    have hskip := synAck_skip hnext
    obtain ⟨final, run, sound, deferred, ring, receiveSize, sendSize, earlySize, sackSize,
      bounds, persist, -, now, rtt, retransmit⟩ :=
      TcpLayerTopCloseArriveTextSpec.arrive_text_open_total_timer_spec iR iM eR eM lwB lwE
        offered seg bytes (Or.inl hst) hfin0 hcms hwf runs0 hle (Nat.lt_of_le_of_lt hle hedge)
        hedge hfit hskip hnk (by omega)
    rw [stage] at run
    obtain rfl := ok_inj run
    have stateCases : after.state = .Established ∨ after.state = .CloseWait := by
      rcases state with live | ⟨_, closing⟩
      · exact Or.inl live
      · exact Or.inr closing
    have notClosed : after.state ≠ .Closed := by
      rcases stateCases with h | h <;> rw [h] <;> intro impossible <;> cases impossible
    obtain ⟨limit, edge, window, runs⟩ := bounds
    have shape := arrive_text_established_shape lwB lwE hst hcms hwf runs0 hfin0 hnk hle hedge
      hfit hskip stage
    refine ⟨state, send, owed, sound, ?_, ring, receiveSize, sendSize, earlySize, sackSize,
      limit, edge, window, runs, persist, now, rtt, ?_, shape, estFin⟩
    · rcases stateCases with h | h <;> rw [h] at deferred <;> exact deferred
    · rcases retransmit with same | ⟨tw, _⟩ | ⟨closed, _⟩
      · exact same
      · rcases stateCases with h | h <;> rw [h] at tw <;> cases tw
      · exact absurd closed notClosed
  · subst stage
    exact ⟨Or.inl hst, rfl, hack, hcms, rfl, hwf, rfl, rfl, rfl, rfl,
      Nat.lt_of_le_of_lt hle hedge, rfl, hle, runs0, Or.inl rfl, rfl, rfl, rfl, TextShape.refl _,
      fun _ => hfin0⟩

#print axioms synAck_text_stage_after

/-- A run of `arrive_syn_sent` on a SYN-SENT row with no peer FIN, no held
runs, the early FIN marker at `FAR` and a well-formed receive ring, for a
`<SYN,ACK>` with an acceptable ACK, no RST and a nonzero effective send MSS:
the reply is `Reply.None`, the native steps of
`arrive_syn_sent_synAck_steps` name the row `offered` before the text, that
row's cold mask is sound with the marker kept and its edge in
`[RCV.NXT, RCV.NXT + 65535 * 2^14]`, and the row `after` the run returns is
`SynAckTextStage` of it and meets `SynAckAfter`. Both a bare `<SYN,ACK>` and
one with URG, text or FIN. -/
theorem synAck_after_facts {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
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
    (shiftOk : shift.val ≤ 14)
    (hfin0 : c.incarnation.recv.fin = false) (hearly : c.early.len = 0#usize)
    (far : c.incarnation.recv_cold.early_fin = seq.FAR)
    (hwf : RingWf lwB c.recv_buffer)
    (hlt : seg.text.val < 4294967296) (hfit : seg.at.val + seg.text.val ≤ bytes.length)
    (h : arrive.Conn.arrive_syn_sent bR bM eR eM c mss ws sack_perm seg bytes shift =
      ok (rep, after)) :
    rep = .None ∧
    ∃ (heardRow agreedRow masked acked offered : conn.Conn B E) (irs nxt : U64),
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
      seq.lift_seq masked.incarnation.send.una seg.ack = ok ack ∧
      arrive.Conn.syn_acked bR bM eR eM
        { masked with
          incarnation :=
            { masked.incarnation with
              state := conn.State.Established,
              has_rx_ack_window := true,
              last_rx_ack_window := seg.window,
              send := { masked.incarnation.send with
                una := ack,
                next := (if masked.incarnation.send.next < ack then ack
                  else masked.incarnation.send.next),
                window := core.convert.num.FromU64U16.from seg.window,
                wl1 := masked.incarnation.recv.irs,
                wl2 := ack,
                max_window := core.convert.num.FromU64U16.from seg.window,
                taken := core.convert.num.FromU64U16.from seg.window,
                edge := core.num.U64.saturating_add ack (core.convert.num.FromU64U16.from seg.window) } } } seg = ok acked ∧
      arrive.Conn.offer_window bR bM eR eM
        { acked with
            incarnation := { acked.incarnation with
              ack_owed := true },
            changed := true } =
        ok offered ∧
      ColdMaskSound offered ∧
      offered.incarnation.recv_cold.early_fin = c.incarnation.recv_cold.early_fin ∧
      nxt.val ≤ offered.incarnation.recv.edge.val ∧
      offered.incarnation.recv.edge.val ≤ nxt.val + 65535 * 2 ^ 14 ∧
      SynAckTextStage bR bM eR eM offered seg bytes after ∧
      SynAckAfter lwB lwE seg offered after := by
  obtain ⟨rfl, heardRow, agreedRow, masked, acked, offered, irs, nxt, ack1, next, hheard, hirsv,
    hnxtv, hagree, hmasked, hack1, hnext, hacked, hoffered, stage⟩ :=
    arrive_syn_sent_synAck_steps bR bM eR eM c mss ws sack_perm seg bytes shift ack ackSet lifted
      good echoOk accepts noRst synSet room h
  have facts := synAck_offered_facts bR bM eR eM c mss ws sack_perm seg shift ack shiftOk lifted
    hheard hagree hmasked hack1 hnext hacked hoffered
  obtain ⟨rfl, edge, o_st, -, o_recv, o_ackow, -, -, -, -, -, -, -, -, -, o_early, o_rbuf, -⟩ :=
    facts
  subst hnext
  obtain ⟨sound, markerKept, lower, upper⟩ := synAck_offered_ready bR bM eR eM lwB c mss ws
    sack_perm seg shift _ shiftOk hirsv hnxtv hheard hagree hmasked hacked hoffered hwf.2.1
  refine ⟨rfl, heardRow, agreedRow, masked, acked, offered, irs, nxt, hheard, hirsv, hnxtv, hagree,
    hmasked, hack1, hacked, hoffered, sound, markerKept, lower, upper, stage, ?_⟩
  have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  have hlim : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  have hseqb : seg.seq.val < 4294967296 := by have := seg.seq.hBounds; simpa using this
  have nxtBound : nxt.val < 2 ^ 34 := by omega
  have nextEq : offered.incarnation.recv.next = nxt := by rw [o_recv]
  have finEq : offered.incarnation.recv.fin = false := by rw [o_recv]; exact hfin0
  have edgeLim : offered.incarnation.recv.edge.val < seq.LIMIT.val := by
    rw [hlim]; omega
  have synFlag : (TcpProtoSpec.Flags.ofNat seg.flags.val).syn = true := by
    have h1 := TcpLayerArrive.has_syn seg.flags
    rw [TcpLayerHas.has_eq] at h1
    rw [← ok_inj h1]; exact synSet
  exact synAck_text_stage_after lwB lwE o_st o_ackow (by rw [o_early]; exact hearly) finEq
    (by rw [nextEq, hnxtv, hirsv]) synFlag hlt sound (by rw [o_rbuf]; exact hwf)
    (not_kept_of_far (markerKept.trans far) edgeLim)
    (by show offered.incarnation.recv.next.val ≤ _; rw [nextEq]; exact lower) edgeLim hfit stage

#print axioms synAck_after_facts

/-! ## The host step for a `<SYN,ACK>` with URG, text or FIN -/

variable {M Bf Rn Rw Ow : Type}

/-- The host's `takeGeneral` for a quiet SYN-SENT row with a sent SYN, no
peer FIN, no held runs, the early FIN marker at `FAR` and a well-formed
receive ring, and a `<SYN,ACK>` with an acceptable ACK, no RST, a nonzero
effective send MSS and URG, text or FIN: `arrive_syn_sent` runs `arrive_text`
on the ESTABLISHED row of its steps and returns its row `after` with no
reply (`synAck_after_facts` gives its facts), and that row is written back. -/
theorem take_general_synSent_synAck_text {mtu : U32}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (lwE : PoolProofs.Lawful mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst)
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
    (hfin0 : row.incarnation.recv.fin = false) (hearly : row.early.len = 0#usize)
    (far : row.incarnation.recv_cold.early_fin = seq.FAR)
    (hwf : RingWf lw row.recv_buffer)
    (hlt : sg.text.val < 4294967296) (hfit : sg.at.val + sg.text.val ≤ bytes.length)
    (textual : Textual sg = true) :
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
  obtain ⟨heardRow, agreedRow, masked, acked, offered, irs, nxt, hheard, hirsv, hnxtv, hagree,
    hmasked, hack1, hacked, hoffered, run⟩ :=
    arrive_syn_sent_synAck_run_rows mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst lw { row with now := clock } decoded.options.mss
      decoded.options.window_scale decoded.options.sack_permitted sg bytes row.agreed.receive_shift
      ack v ackSet lifted good echoOk accepts noRst synSet mssv nonzero shiftOk hvalid hbnd table hwf.2.1
  obtain ⟨-, edge, o_st, -, o_recv, o_ackow, -, -, -, -, -, -, -, -, -, o_early, o_rbuf, -⟩ :=
    synAck_offered_facts mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := clock } decoded.options.mss
      decoded.options.window_scale decoded.options.sack_permitted sg row.agreed.receive_shift ack
      shiftOk lifted hheard hagree hmasked hack1 rfl hacked hoffered
  obtain ⟨sound, markerKept, lower, upper⟩ := synAck_offered_ready
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst lw
    { row with now := clock } decoded.options.mss decoded.options.window_scale
    decoded.options.sack_permitted sg row.agreed.receive_shift ack shiftOk hirsv hnxtv hheard
    hagree hmasked hacked hoffered hwf.2.1
  have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  have hlim : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  have hseqb : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simpa using this
  have nxtBound : nxt.val < 2 ^ 34 := by omega
  have nextEq : offered.incarnation.recv.next = nxt := by rw [o_recv]
  have edgeLim : offered.incarnation.recv.edge.val < seq.LIMIT.val := by
    rw [hlim]; omega
  have hearly' : offered.early.len = 0#usize := by rw [o_early]; exact hearly
  obtain ⟨after, textRun, -⟩ :=
    TcpLayerTopCloseArriveTextSpec.arrive_text_open_total_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst lw lwE
      offered sg bytes (Or.inl o_st)
      (by show offered.incarnation.recv.fin = false; rw [o_recv]; exact hfin0) sound
      (by rw [o_rbuf]; exact hwf) (runs_of_empty lw lwE hearly')
      (by show offered.incarnation.recv.next.val ≤ _; rw [nextEq]; exact lower)
      (by show offered.incarnation.recv.next.val < _; rw [nextEq, hlim]; omega) edgeLim hfit
      (synAck_skip (by rw [nextEq, hnxtv, hirsv]))
      (not_kept_of_far (markerKept.trans far) edgeLim) (by omega)
  have arrival : arrive.Conn.arrive_syn_sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := clock } decoded.options.mss
      decoded.options.window_scale decoded.options.sack_permitted sg bytes
      row.agreed.receive_shift = ok (.None, after) := by
    rw [run]
    simp only [textual, ↓reduceIte]
    rw [textRun, bind_ok]
  obtain ⟨rows_final, take, count, slot, others⟩ :=
    TcpLayerTopHandshakeSynSentProcessStep.take_general_synSent_process mem laws s net bytes sy traffic
      now hdec hseg hign hfind hslot hst sent hnow oldClock hwake htw huna noRst
      (fun _ picked native => by
        rw [lifted] at native
        obtain rfl := ok_inj native
        rw [good, echoOk]
        rfl)
      mssv nonzero arrival
  exact ⟨after, rows_final, arrival, take, count, slot, others⟩

#print axioms take_general_synSent_synAck_text

end TcpLayerTopHandshakeSynSentEstText
