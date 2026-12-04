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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.AdvanceUnaColdAckStorage
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.Arrive.Text.ArriveResetSyncRttSpec
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynFirstHandoffNone
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynSpec
import TcpLayer.Lemmas.Handshake.Conn.Specs.OpenPassiveSpec
import TcpLayer.Lemmas.Handshake.SynSent.Est.Row.SynAckedKept
import TcpLayer.Lemmas.Handshake.SynSent.Est.Row.TakeGeneralSynSentSynAckBare
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Alive.HeardOff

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
    rw [TcpLayerAliveHeardOff.off_branch] at h; rw [← ok_inj h]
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

theorem bind_eq_of_ok {α β : Type} {m : Result α} {f : α → Result β} {v : α}
    (h : m = ok v) : (do let x ← m; f x) = f v := by
  rw [h, bind_ok]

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

end TcpLayerTopHandshakeSynSentEstText
