import TcpLayer.Lemmas.Handshake.SynSent.Est.Row
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Open.Total
import TcpLayer.Lemmas.SynSent
/-! # SYN-SENT `<SYN,ACK>` to ESTABLISHED: the text stage

RFC 9293 section 3.10.7.3, SYN-SENT, fourth check: after a SYN whose ACK is
acceptable has moved the connection to ESTABLISHED, "If there are other
controls or text in the segment, continue processing at the sixth step under
SEGMENT ARRIVES where the URG bit is checked; otherwise, return."
`arrive.Conn.arrive_syn_sent` does this with `arrive.Conn.arrive_text` on the
row `TcpLayerTopHandshakeSynSentEstRow.synAck_offered_facts` describes, when
the segment carries URG, text or FIN.

* `SynAckTextStage`: the text stage, from the row before the text to the row
  `arrive_syn_sent` returns: `arrive_text` when the segment carries URG,
  text or FIN, the same row otherwise. It is the last conjunct of
  `arrive_syn_sent_synAck_steps`.
* `syn_acked_ready`, `synAck_offered_ready`: the row before the text has a
  sound cold mask, keeps the SYN-SENT row's early FIN marker, and its receive
  edge lies in `[RCV.NXT, RCV.NXT + 65535 * 2^14]`.
* `TextShape`, `arrive_text_established_shape`: the fields `arrive_text`
  may write on such a row; every other field is kept, so a fact about them
  carries from the row before the text to the row after it by rewriting.
* `SynAckAfter`, `synAck_text_stage_after`: the row after the text stage, for
  both a bare `<SYN,ACK>` and one with URG, text or FIN: ESTABLISHED, or
  CLOSE-WAIT when the FIN was taken (section 3.10.7.4, eighth check), the send
  side and the owed ACK kept, the clock, RTT and retransmission timer kept,
  the receive ring, the held runs and RCV.NXT within the edge.
* `synAck_after_facts`: from a run of `arrive_syn_sent` on such a segment, the
  row before the text with its facts and the row after it with `SynAckAfter`.
* `take_general_synSent_synAck_text`: the host step for a `<SYN,ACK>` with
  URG, text or FIN.
-/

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
open TcpLayerTopHandshakeSynSentTake (has_spec)

/-! ## The text stage -/

/-- The segment carries URG, text or FIN: `arrive_syn_sent` continues at the
sixth check. -/
abbrev Textual (seg : arrive.Seg) : Bool :=
  (((seg.flags &&& arrive.URG) != 0#u8) || (seg.text > 0#usize)) ||
    ((seg.flags &&& arrive.FIN) != 0#u8)

/-- The text stage of a `<SYN,ACK>` in SYN-SENT: `arrive_text` on the row
before the text when the segment carries URG, text or FIN, the same row
otherwise. -/
def SynAckTextStage {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (offered : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8) (after : conn.Conn B E) : Prop :=
  if Textual seg then arrive.Conn.arrive_text bR bM eR eM offered seg bytes = ok after
  else after = offered

/-! ## Frames of the steps before the text -/

/-- The early FIN marker and the soundness of the cold mask, kept by a step. -/
structure Quiet {B E : Type} (x d : conn.Conn B E) : Prop where
  recv_cold : d.incarnation.recv_cold = x.incarnation.recv_cold
  sound : ColdMaskSound x → ColdMaskSound d

theorem Quiet.trans {B E : Type} {x y z : conn.Conn B E} (h1 : Quiet x y) (h2 : Quiet y z) :
    Quiet x z :=
  ⟨h2.recv_cold.trans h1.recv_cold, fun h => h2.sound (h1.sound h)⟩

private theorem set_retransmit_quiet {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E) (t : U64)
    (h : conn.Conn.set_retransmit iR iM eR eM c t = ok c') : Quiet c c' := by
  unfold conn.Conn.set_retransmit at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  rw [← ok_inj h]
  exact ⟨rfl, fun s => s⟩

private theorem arm_idle_quiet {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E)
    (h : alive.Conn.arm_idle iR iM eR eM c = ok c') : Quiet c c' := by
  obtain ⟨_, _, _, _, run, -⟩ := TcpLayerTopHandshakeConnSpecs.arm_idle_spec iR iM eR eM c
  rw [run] at h
  rw [← ok_inj h]
  exact ⟨rfl, fun s => s⟩

/-- `alive.Conn.heard` keeps the receive record's cold half. -/
theorem heard_recv_cold {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E) (now : U64)
    (h : alive.Conn.heard iR iM eR eM c now = ok c') :
    c'.incarnation.recv_cold = c.incarnation.recv_cold := by
  unfold alive.Conn.heard at h
  obtain ⟨b, _, h⟩ := bind_ok_inv h
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [← ok_inj h]
  · simp only [↓reduceIte] at h
    exact (arm_idle_quiet iR iM eR eM _ c' h).recv_cold

private theorem sample_recv_cold {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E) (echo : U32)
    (h : arrive.Conn.sample iR iM eR eM c echo = ok c') :
    c'.incarnation.recv_cold = c.incarnation.recv_cold := by
  unfold arrive.Conn.sample at h
  simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · rw [← ok_inj h]
  · obtain ⟨_, _, rfl⟩ := TcpLayerArrive.observe_rtt_result iR iM eR eM _ _ _ h
    rfl

private theorem sample_from_ack_recv_cold {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E)
    (stamps : Option (U32 × U32)) (ack : U64)
    (h : arrive.Conn.sample_from_ack iR iM eR eM c stamps ack = ok c') :
    c'.incarnation.recv_cold = c.incarnation.recv_cold := by
  unfold arrive.Conn.sample_from_ack at h
  obtain ⟨⟨s, on⟩, hp, h⟩ := bind_ok_inv h
  have hs : s = c.incarnation.agreed.stamps := by
    cases hst : c.incarnation.agreed.stamps <;> rw [hst] at hp <;>
      simp only [ok.injEq, Prod.mk.injEq] at hp <;> exact hp.1.symm
  subst hs
  simp only [uncurry_apply_pair] at h
  cases on
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · unfold arrive.Conn.sample_karn at h
      split at h
      · rw [← ok_inj h]
      · obtain ⟨_, _, rfl⟩ := TcpLayerArrive.observe_rtt_result iR iM eR eM _ _ _ h
        rfl
    · rw [← ok_inj h]
  · simp only [↓reduceIte] at h
    cases hsg : stamps with
    | none => rw [hsg] at h; dsimp only at h; rw [← ok_inj h]
    | some p =>
      rcases p with ⟨_, echo⟩
      rw [hsg] at h; simp only at h
      have hs := sample_recv_cold iR iM eR eM _ c' echo h
      exact hs

/-- `arrive.Conn.syn_acked` keeps the receive record's cold half and leaves a
sound cold mask: it refreshes the mask, then sets only timers. -/
theorem syn_acked_ready {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E) (sg : arrive.Seg)
    (h : arrive.Conn.syn_acked iR iM eR eM c sg = ok c') :
    c'.incarnation.recv_cold = c.incarnation.recv_cold ∧ ColdMaskSound c' := by
  unfold arrive.Conn.syn_acked at h
  obtain ⟨t, _, h⟩ := bind_ok_inv h
  obtain ⟨s1, hs1, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨s1b, hs1b, h⟩ := bind_ok_inv h
  obtain ⟨s2, hs2, h⟩ := bind_ok_inv h
  obtain ⟨b, _, h⟩ := bind_ok_inv h
  have r1 := sample_from_ack_recv_cold iR iM eR eM _ s1 _ _ hs1
  obtain ⟨mask, hmeq⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ s1b hs1b
  have sound1b : ColdMaskSound s1b := by
    rw [hmeq] at hs1b ⊢
    exact TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_sound iR iM eR eM _ mask hs1b
  have rc1b : s1b.incarnation.recv_cold = s1.incarnation.recv_cold := by rw [hmeq]
  have q1b : Quiet s1b s2 := by
    split at hs2
    · exact set_retransmit_quiet iR iM eR eM _ s2 _ hs2
    · obtain ⟨_, _, hs2⟩ := bind_ok_inv hs2
      obtain ⟨_, _, hs2⟩ := bind_ok_inv hs2
      refine Quiet.trans ?_ (set_retransmit_quiet iR iM eR eM _ s2 _ hs2)
      exact ⟨rfl, fun s => s⟩
  have q2 : Quiet s2 c' := by
    split at h
    · exact arm_idle_quiet iR iM eR eM s2 c' h
    · rw [← ok_inj h]; exact ⟨rfl, fun s => s⟩
  have q := q1b.trans q2
  exact ⟨q.recv_cold.trans (rc1b.trans r1), q.sound sound1b⟩

/-- `arrive.Conn.agree` keeps the early FIN marker (it sets at most the
timestamp time of the receive record's cold half). -/
theorem agree_early_fin {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E)
    (mss : Option U16) (ws : Option U8) (stamps : Option (U32 × U32))
    (sack_perm : fictionet_proto_tcp.segment.Permitted) (shift : U8)
    (h : arrive.Conn.agree iR iM eR eM c mss ws stamps sack_perm shift = ok c') :
    c'.incarnation.recv_cold.early_fin = c.incarnation.recv_cold.early_fin := by
  unfold arrive.Conn.agree at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _, _⟩, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _, _, rc, _⟩, hts, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ c' h
  show rc.early_fin = _
  split at hts
  · split at hts
    · obtain ⟨-, -, -, rfl, -⟩ := Prod.mk.inj (ok_inj hts)
      rfl
    · obtain ⟨-, -, -, rfl, -⟩ := Prod.mk.inj (ok_inj hts)
      rfl
  · obtain ⟨-, -, -, rfl, -⟩ := Prod.mk.inj (ok_inj hts)
    rfl

#print axioms syn_acked_ready
#print axioms agree_early_fin

/-! ## The run, with the rows of its steps -/

private theorem bind_eq_of_ok {α β : Type} {m : Result α} {f : α → Result β} {v : α}
    (h : m = ok v) : (do let x ← m; f x) = f v := by
  rw [h, bind_ok]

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
    (accepts : ((c.send.una < ack) && (ack <= c.send.max)) = true)
    (noRst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (mssv : arrive.Conn.send_mss_for bR bM eR eM { c with owes := true } mss
      (core.option.Option.is_some seg.stamps) = ok v)
    (nonzero : v ≠ 0#u64)
    (shiftOk : shift.val ≤ 14)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbnd : (RttProofs.tcp c.rtt).Bounded)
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
                max_window := core.convert.num.FromU64U16.from seg.window } } } seg = ok acked ∧
      arrive.Conn.offer_window bR bM eR eM
        { acked with incarnation := { acked.incarnation with ack_owed := true }, changed := true } =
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
  have hcyc : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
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
            max_window := core.convert.num.FromU64U16.from seg.window } } }
  have cfgEq : synRow.incarnation.rtt_config = c.incarnation.rtt_config := r1.2.trans r0.2
  have rttEq : synRow.incarnation.rtt = c.incarnation.rtt := r1.1.trans r0.1
  obtain ⟨acked, hacked, -⟩ := TcpLayerTopHandshakeSynSentSpecs.syn_acked_spec bR bM eR eM
    synRow seg
    (by show (RttProofs.config synRow.incarnation.rtt_config).Valid; rw [cfgEq]; exact hvalid)
    (by show (RttProofs.tcp synRow.incarnation.rtt).Bounded; rw [rttEq]; exact hbnd)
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
    { acked with incarnation := { acked.incarnation with ack_owed := true }, changed := true }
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
      have hlim : seq.LIMIT.val = 4611686018427387904 := by simp [seq.LIMIT]
      dsimp only
      omega)
  refine ⟨heardRow, agreedRow, _, acked, { acked with
    incarnation := { acked.incarnation with
      ack_owed := true, recv := { acked.incarnation.recv with edge := edge } },
    changed := true }, irs, nxt, hheard, by rw [hirsv, hcast], by rw [hnxtv]; rfl, hagree,
    hmasked, hack1, hacked, hoffered, ?_⟩
  unfold arrive.Conn.arrive_syn_sent
  simp only [has_spec, lift, bind_ok]
  simp only [ackSet, ↓reduceIte]
  rw [lifted, bind_ok]
  simp only [good, Bool.false_eq_true, ↓reduceIte]
  simp only [noRst, Bool.false_eq_true, ↓reduceIte]
  simp only [synSet, ↓reduceIte]
  rw [mssv, bind_ok]
  simp only [nonzero, ↓reduceIte]
  have accLt : c.incarnation.send.una.val < ack.val := by
    have a := accepts; simp only [Bool.and_eq_true, decide_eq_true_eq] at a; scalar_tac
  have accLe : ack.val ≤ c.incarnation.send.max.val := by
    have a := accepts; simp only [Bool.and_eq_true, decide_eq_true_eq] at a; scalar_tac
  refine (bind_eq_of_ok hheard).trans ?_
  refine (bind_eq_of_ok hirs).trans ?_
  refine (bind_eq_of_ok hnxt).trans ?_
  refine (bind_eq_of_ok
    (v := (heardRow.incarnation.congestion.recovery,
      decide (heardRow.incarnation.congestion.recovery = congestion.Recovery.Timeout))) ?_).trans ?_
  · cases heardRow.incarnation.congestion.recovery <;> rfl
  refine (bind_eq_of_ok hagree).trans ?_
  simp only [accepts, not_true_eq_false, decide_false, Bool.and_false, Bool.false_eq_true,
    ↓reduceIte, bind_ok]
  refine (bind_eq_of_ok (v := (agreedRow.incarnation.ecn.enabled,
    match agreedRow.incarnation.ecn.enabled with | .On => true | .Off => false)) ?_).trans ?_
  · cases agreedRow.incarnation.ecn.enabled <;> rfl
  refine (bind_eq_of_ok (v := synAckAgreed agreedRow.incarnation.agreed
    agreedRow.incarnation.ecn.enabled seg.flags) ?_).trans ?_
  · unfold synAckAgreed
    cases agreedRow.incarnation.ecn.enabled <;>
      cases ((seg.flags &&& arrive.ECE) != 0#u8) <;>
      cases ((seg.flags &&& arrive.CWR) != 0#u8) <;>
      simp
  refine (bind_eq_of_ok hmasked).trans ?_
  refine (bind_eq_of_ok (v := ack) hack1).trans ?_
  refine (bind_eq_of_ok (v := next) ?_).trans ?_
  · by_cases hc : agreedRow.incarnation.send.next < ack <;> simp [next, hc]
  refine (bind_eq_of_ok hacked).trans ?_
  refine (bind_eq_of_ok hoffered).trans ?_
  rfl

#print axioms arrive_syn_sent_synAck_run_rows

/-! ## The row before the text -/

/-- The row the steps leave before the text (`synAck_offered_facts` gives the
rest of it): its cold mask is sound, it keeps the SYN-SENT row's early FIN
marker, and its receive edge lies in `[RCV.NXT, RCV.NXT + 65535 * 2^14]`
(`offer_window`). -/
theorem synAck_offered_ready {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM)
    (c : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (shift : U8) (ack : U64)
    {heardRow agreedRow masked acked offered : conn.Conn B E} {irs nxt : U64}
    (shiftOk : shift.val ≤ 14)
    (hirsv : irs.val = seq.CYCLE.val + seg.seq.val) (hnxtv : nxt.val = irs.val + 1)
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
    (hacked : arrive.Conn.syn_acked bR bM eR eM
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
                max_window := core.convert.num.FromU64U16.from seg.window } } } seg = ok acked)
    (hoffered : arrive.Conn.offer_window bR bM eR eM
        { acked with incarnation := { acked.incarnation with ack_owed := true }, changed := true } =
        ok offered)
    (bufLe : c.recv_buffer.len.val ≤ (lw.view c.recv_buffer.storage).length) :
    ColdMaskSound offered ∧
      offered.incarnation.recv_cold.early_fin = c.incarnation.recv_cold.early_fin ∧
      nxt.val ≤ offered.incarnation.recv.edge.val ∧
      offered.incarnation.recv.edge.val ≤ nxt.val + 65535 * 2 ^ 14 := by
  have k0 : Kept { c with owes := true } heardRow := heard_kept bR bM eR eM _ _ _ hheard
  have rc0 := heard_recv_cold bR bM eR eM _ _ _ hheard
  obtain ⟨a, ha, -, -, -, -, -, -, -, -, -, -, -, -, -, -, a_recv, -, -, -, -, -, -, -, a_rs,
      -, -, -, -, -, a_rbuf, -⟩ :=
    TcpLayerTopHandshakeConnOps.agree_spec bR bM eR eM _ mss ws seg.stamps sack_perm shift shiftOk
  rw [hagree] at ha
  obtain rfl := ok_inj ha
  have ef1 := agree_early_fin bR bM eR eM _ _ _ _ _ _ _ hagree
  obtain ⟨mask, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result bR bM eR eM _ _ hmasked
  obtain ⟨rcA, soundA⟩ := syn_acked_ready bR bM eR eM _ acked seg hacked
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
  have hcyc : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
  have hseqb : seg.seq.val < 4294967296 := by have := seg.seq.hBounds; simpa using this
  have nxtBound : nxt.val < 2 ^ 34 := by omega
  obtain ⟨edge', hrun, -, hle, hub⟩ := TcpLayerTopHandshakeConnOps.offer_window_spec bR bM eR eM lw
    { acked with incarnation := { acked.incarnation with ack_owed := true }, changed := true }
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
      have hlim : seq.LIMIT.val = 4611686018427387904 := by simp [seq.LIMIT]
      dsimp only
      omega)
  rw [hoffered] at hrun
  obtain rfl := ok_inj hrun
  change acked.incarnation.recv.next.val ≤ edge'.val at hle
  change edge'.val ≤ max acked.incarnation.recv.edge.val
    (acked.incarnation.recv.next.val + 65535 * 2 ^ acked.incarnation.agreed.receive_shift.val) at hub
  rw [recvA] at hle hub
  dsimp only at hle hub
  have hp : 2 ^ acked.incarnation.agreed.receive_shift.val ≤ 2 ^ 14 :=
    Nat.pow_le_pow_right (by omega) rsA
  have hp' := Nat.mul_le_mul_left 65535 hp
  refine ⟨soundA, ?_, hle, ?_⟩
  · show acked.incarnation.recv_cold.early_fin = _
    rw [rcA]
    show agreedRow.incarnation.recv_cold.early_fin = _
    rw [ef1]
    show heardRow.incarnation.recv_cold.early_fin = _
    rw [rc0]
  · show edge'.val ≤ _
    exact le_trans hub (Nat.max_le.mpr ⟨by omega, by omega⟩)

#print axioms synAck_offered_ready

/-! ## What the text stage may change -/

/-- `y` is `c` with at most the fields the text stage of an ESTABLISHED row
writes changed: the record's change flag, the state, the owed ACK, the cold
mask, the timers, the keep-alive and user-timeout deadlines, RCV.NXT, the
unacknowledged count, RCV.UP and the peer FIN flag (RCV.WND's edge and IRS
kept), the receive record's cold half, the receive ring, the held runs and the
reports. Every other field of `y` is `c`'s. -/
def TextShape {B E : Type} (c y : conn.Conn B E) : Prop :=
  ∃ (ch : Bool) (st : conn.State) (ao : Bool) (cm : U8) (tm : conn.Timers) (ka ut nx : U64)
    (un : U8) (up : U64) (fin : Bool) (rc : conn.RecvCold) (buf : ring.Ring B)
    (er : assemble.Runs E) (reps : conn.Reports),
    y = { c with
      changed := ch, incarnation.state := st, incarnation.ack_owed := ao,
      incarnation.cold_mask := cm, incarnation.timers := tm,
      incarnation.keep_alive_at := ka, incarnation.user_timeout_at := ut,
      incarnation.recv := { c.incarnation.recv with
        next := nx, unacknowledged := un, urgent := up, fin := fin },
      incarnation.recv_cold := rc, recv_buffer := buf, early := er, reports := reps }

theorem TextShape.of_eq {B E : Type} {c y : conn.Conn B E}
    (h : y = { c with
      changed := y.changed, incarnation.state := y.incarnation.state,
      incarnation.ack_owed := y.incarnation.ack_owed,
      incarnation.cold_mask := y.incarnation.cold_mask, incarnation.timers := y.incarnation.timers,
      incarnation.keep_alive_at := y.incarnation.keep_alive_at,
      incarnation.user_timeout_at := y.incarnation.user_timeout_at,
      incarnation.recv := { c.incarnation.recv with
        next := y.incarnation.recv.next, unacknowledged := y.incarnation.recv.unacknowledged,
        urgent := y.incarnation.recv.urgent, fin := y.incarnation.recv.fin },
      incarnation.recv_cold := y.incarnation.recv_cold, recv_buffer := y.recv_buffer,
      early := y.early, reports := y.reports }) : TextShape c y :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩

theorem TextShape.refl {B E : Type} (c : conn.Conn B E) : TextShape c c :=
  TextShape.of_eq rfl

theorem TextShape.trans {B E : Type} {a b d : conn.Conn B E}
    (h1 : TextShape a b) (h2 : TextShape b d) : TextShape a d := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h2
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩

/-- `note_urgent` keeps the early FIN marker. -/
theorem note_urgent_early_fin {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E) (seg : arrive.Seg)
    (base : U64) (h : arrive.Conn.note_urgent iR iM eR eM c seg base = ok c') :
    c'.incarnation.recv_cold.early_fin = c.incarnation.recv_cold.early_fin := by
  unfold arrive.Conn.note_urgent at h
  simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · split at h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ c' h
      rfl
    · rw [← ok_inj h]
  · rw [← ok_inj h]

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
  simp only [bind_ok, uncurry_apply_pair, TcpLayerTopDataArriveText.arrive_has_spec, lift] at run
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
  simp only [uncurry_apply_pair, bind_ok, TcpLayerTopDataArriveText.arrive_has_spec] at run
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

/-! ## The row after the text stage -/

/-- The row `after` the text stage leaves, against the row `offered` before
it, for a bare `<SYN,ACK>` and for one with URG, text or FIN alike:
ESTABLISHED, or CLOSE-WAIT when the segment's FIN was taken (RFC 9293 section
3.10.7.4, eighth check); the send side and the owed ACK kept; a sound cold
mask with `COLD_DEFERRED` kept; the receive ring, the held runs and RCV.NXT
within the edge the steps offered; the clock, the RTT estimator and the
retransmission timer kept; and every field outside `TextShape`'s list kept. -/
structure SynAckAfter {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (seg : arrive.Seg) (offered after : conn.Conn B E) : Prop where
  state : after.incarnation.state = .Established ∨
    ((TcpProtoSpec.Flags.ofNat seg.flags.val).fin = true ∧ after.incarnation.state = .CloseWait)
  send : after.incarnation.send = offered.incarnation.send
  ack_owed : after.incarnation.ack_owed = true
  sound : ColdMaskSound after
  deferred : (after.cold_mask.val &&& conn.COLD_DEFERRED.val) =
    (offered.cold_mask.val &&& conn.COLD_DEFERRED.val)
  ring : RingWf lwB after.recv_buffer
  receiveSize : (lwB.view after.recv_buffer.storage).length =
    (lwB.view offered.recv_buffer.storage).length
  sendSize : (lwB.view after.send_buffer.storage).length =
    (lwB.view offered.send_buffer.storage).length
  earlySize : (lwE.view after.early.rows).length = (lwE.view offered.early.rows).length
  sackSize : (lwE.view after.sacked.rows).length = (lwE.view offered.sacked.rows).length
  limit : after.recv.next.val < seq.LIMIT.val
  edge : after.recv.edge = offered.recv.edge
  window : after.recv.next.val ≤ after.recv.edge.val
  runs : TcpLayerSackInv.RunsInv lwE after.early after.recv.next.val
    (min after.recv.edge.val
      (after.recv.next.val + ((lwB.view after.recv_buffer.storage).length - after.recv_buffer.len.val)))
  persist : after.timers.persist = offered.timers.persist ∨ after.timers.persist = seq.FAR
  now : after.now = offered.now
  rtt : after.rtt = offered.rtt
  retransmit : after.timers.retransmit = offered.timers.retransmit
  shape : TextShape offered after
  /-- An ESTABLISHED row after the text has not taken a FIN: `arrive_fin` moves it to
  CLOSE-WAIT. -/
  est_fin : after.incarnation.state = .Established → after.incarnation.recv.fin = false

/-- The SYN,ACK's text starts one octet past SEG.SEQ, so `arrive_text`'s skip
from RCV.NXT = SEG.SEQ + 1 fits a `usize`. -/
theorem synAck_skip {B E : Type} {offered : conn.Conn B E} {seg : arrive.Seg}
    (hnext : offered.incarnation.recv.next.val = seq.CYCLE.val + seg.seq.val + 1) :
    ∀ pos : U64, seq.lift_seq offered.recv.next seg.seq = ok pos →
      offered.recv.next.val - pos.val < 2 ^ UScalarTy.Usize.numBits := by
  have hcyc : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
  have hseqb : seg.seq.val < 4294967296 := by have := seg.seq.hBounds; simpa using this
  intro pos liftRun
  obtain ⟨actual, liftedRun, value⟩ := ok_of_spec
    (lift_seq_spec offered.recv.next seg.seq (by
      show offered.incarnation.recv.next.val < 2 ^ 62
      rw [hnext, hcyc]; omega))
  rw [liftRun] at liftedRun
  obtain rfl := ok_inj liftedRun
  have size : 2147483648 < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with bits | bits <;> rw [bits] <;> decide
  unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist at value
  split at value <;> omega

/-- The held runs of a row with none satisfy `RunsInv` for any bounds. -/
theorem runs_of_empty {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {offered : conn.Conn B E} (hearly : offered.early.len = 0#usize) :
    TcpLayerSackInv.RunsInv lwE offered.early offered.recv.next.val
      (min offered.recv.edge.val (offered.recv.next.val +
        ((lwB.view offered.recv_buffer.storage).length - offered.recv_buffer.len.val))) := by
  have e : ({ offered.early with len := 0#usize } : assemble.Runs E) = offered.early := by
    rw [← hearly]
  rw [← e]
  exact TcpLayerTopDataArriveText.runsInv_clear lwE offered.early _ _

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

/-! ## From a run of `arrive_syn_sent` -/

/-- No kept FIN on the row before the text: the SYN-SENT row's marker is
`FAR`, above any receive edge below `LIMIT`. -/
theorem not_kept_of_far {B E : Type} {offered : conn.Conn B E}
    (far : offered.incarnation.recv_cold.early_fin = seq.FAR)
    (hedge : offered.incarnation.recv.edge.val < seq.LIMIT.val) :
    ¬ TcpLayerArrive.KeptFin offered := by
  intro kept
  have hfar : seq.FAR.val = 18446744073709551615 := by unfold seq.FAR; rfl
  have hlim : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
  have upper := kept.2
  rw [far] at upper
  omega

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
                max_window := core.convert.num.FromU64U16.from seg.window } } } seg = ok acked ∧
      arrive.Conn.offer_window bR bM eR eM
        { acked with incarnation := { acked.incarnation with ack_owed := true }, changed := true } =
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
      good accepts noRst synSet room h
  have facts := synAck_offered_facts bR bM eR eM c mss ws sack_perm seg shift ack shiftOk lifted
    hheard hagree hmasked hack1 hnext hacked hoffered
  obtain ⟨rfl, edge, o_st, -, o_recv, o_ackow, -, -, -, -, -, -, -, -, -, o_early, o_rbuf, -⟩ :=
    facts
  subst hnext
  obtain ⟨sound, markerKept, lower, upper⟩ := synAck_offered_ready bR bM eR eM lwB c mss ws
    sack_perm seg shift _ shiftOk hirsv hnxtv hheard hagree hmasked hacked hoffered hwf.2.1
  refine ⟨rfl, heardRow, agreedRow, masked, acked, offered, irs, nxt, hheard, hirsv, hnxtv, hagree,
    hmasked, hack1, hacked, hoffered, sound, markerKept, lower, upper, stage, ?_⟩
  have hcyc : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
  have hlim : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
  have hseqb : seg.seq.val < 4294967296 := by have := seg.seq.hBounds; simpa using this
  have nxtBound : nxt.val < 2 ^ 34 := by omega
  have nextEq : offered.incarnation.recv.next = nxt := by rw [o_recv]
  have finEq : offered.incarnation.recv.fin = false := by rw [o_recv]; exact hfin0
  have edgeLim : offered.incarnation.recv.edge.val < seq.LIMIT.val := by
    rw [hlim]; omega
  have synFlag : (TcpProtoSpec.Flags.ofNat seg.flags.val).syn = true := by
    have h1 := TcpLayerArrive.has_syn seg.flags
    rw [TcpLayerTopHandshakeSynSentTake.has_spec] at h1
    rw [← ok_inj h1]; exact synSet
  exact synAck_text_stage_after lwB lwE o_st o_ackow (by rw [o_early]; exact hearly) finEq
    (by rw [nextEq, hnxtv, hirsv]) synFlag hlt sound (by rw [o_rbuf]; exact hwf)
    (not_kept_of_far (markerKept.trans far) edgeLim)
    (by show offered.incarnation.recv.next.val ≤ _; rw [nextEq]; exact lower) edgeLim hfit stage

#print axioms synAck_after_facts

/-! ## The host step for a `<SYN,ACK>` with URG, text or FIN -/

/-- The host's `take_general` for a quiet SYN-SENT row with a sent SYN, no
peer FIN, no held runs, the early FIN marker at `FAR` and a well-formed
receive ring, and a `<SYN,ACK>` with an acceptable ACK, no RST, a nonzero
effective send MSS and URG, text or FIN: `arrive_syn_sent` runs `arrive_text`
on the ESTABLISHED row of its steps and returns its row `after` with no
reply (`synAck_after_facts` gives its facts), and that row is written back. -/
theorem take_general_synSent_synAck_text {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (lwE : PoolProofs.Lawful mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (sy : Syns) (ce : Bool) (now : U64)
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
      Tcp.take_general mem s net bytes sy ce now =
        ok (.Row i, { s with
          clock := clock
          rows := rows_final
          reports_owed := after.reports.pending || (row.reports.pending || s.reports_owed)
          advice_owed := row.retrans.negative_advice_owed || s.advice_owed }) ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count rows_final =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_final i = ok (some after) ∧
      ∀ j, j ≠ i → mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_final j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j := by
  obtain ⟨heardRow, agreedRow, masked, acked, offered, irs, nxt, hheard, hirsv, hnxtv, hagree,
    hmasked, hack1, hacked, hoffered, run⟩ :=
    arrive_syn_sent_synAck_run_rows mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst lw { row with now := clock } decoded.options.mss
      decoded.options.window_scale decoded.options.sack_permitted sg bytes row.agreed.receive_shift
      ack v ackSet lifted good accepts noRst synSet mssv nonzero shiftOk hvalid hbnd hwf.2.1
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
  have hcyc : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
  have hlim : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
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
    TcpLayerTopHandshakeSynSentProcessStep.take_general_synSent_process mem laws s net bytes sy ce
      now hdec hseg hign hfind hslot hst sent hnow oldClock hwake htw huna noRst
      (fun _ picked native => by
        rw [lifted] at native
        obtain rfl := ok_inj native
        exact good)
      mssv nonzero arrival
  exact ⟨after, rows_final, arrival, take, count, slot, others⟩

#print axioms take_general_synSent_synAck_text


end TcpLayerTopHandshakeSynSentEstText
