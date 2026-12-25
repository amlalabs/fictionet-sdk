import CodecMeaning.Copy
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import TcpProtoSpec.Endpoint
import RttProofs
import TcpProtoSpec.Lookup
import Sockets.Spec.Core
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Conn.Unsent
import TcpLayer.Effect.Output.PlanAck
import TcpLayer.Effect.Output.EpRepairing
import TcpLayer.Effect.Output.EpHoldsNew
import TcpLayer.Effect.Output.Fits
import TcpLayer.Effect.Output.SendableUnsent
import TcpLayer.Effect.Output.DataMssCold
import TcpLayer.Effect.Output.DataMss
import TcpLayer.Effect.Output.PlanAgain
import TcpLayer.Effect.Output.Outgoing
import TcpLayer.Effect.Output.Build
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Assemble.FirstHole
import TcpLayer.Effect.Congestion.InitialWindowSegments
import TcpLayer.Effect.Output.InitialSegmentsSent
import TcpLayer.Effect.Seq.Wire

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace TcpLayerSegmentOut

open TcpLayerAcceptable (sub0_spec ok_of_spec)
open TcpLayerArrive (ok_inj bind_ok_inv add_ok sub_ok mul_ok usize_lt cast_usize_u64
  cast_u64_usize)

set_option quotPrecheck false in
/-- The board of a table: its first `len` rows, each `(start, end)`. A
notation, so no statement mentions a definition of this package. -/
local notation "board⟦" rows ", " len "⟧" =>
  List.map
    (fun r : fictionet_layer_tcp.assemble.Run =>
      (UScalar.val (fictionet_layer_tcp.assemble.Run.start r),
        UScalar.val (fictionet_layer_tcp.assemble.Run.«end» r)))
    (List.take (UScalar.val len) (rows).val)

/-! # The segment a pull writes, against rfc/tcp

`segment_out_rfc`: the octets `Conn::write` writes for the segment
`Conn::plan` chooses and `Conn::build` builds are ones `rfc/tcp` decodes to a
segment carrying the planned position, RCV.NXT when ACK is set, and the
send buffer's text from that position, of one of the plan's kinds
(`PlanOk`): text from the point the row sends from within the send window,
cwnd and Eff.snd.MSS or the persist probe, an ACK alone at SND.NXT, a
retransmission of text sent before (a fast retransmit from SND.UNA, or a
lost segment of the SACK scoreboard, RFC 6675), or a keep-alive.
`segment_written_rfc` is the written octets for any plan. The text is
copied and summed in one pass by `Internet::copy` (`CodecMeaning.copy_spec`),
and the header is the proved `segment::begin` and `seal` (`begin_seal_rfc`). -/

/-- Octets in the send buffer past SND.NXT: what `Conn::unsent` returns. -/
def unsentLength {B E : Type} (c : conn.Conn B E) : Nat :=
  c.send_buffer.len.val - (c.incarnation.send.next.val - c.incarnation.send.una.val)

/-- The initial window's counted-segment budget is spent (RFC 5681 section 3.1):
not in fast recovery, SND.UNA is still at ISS + 1, and at least the initial
window's segment count has been sent. -/
def InitialSegmentsGone {B E : Type} (c : conn.Conn B E) : Prop :=
  c.incarnation.congestion.recovery ≠ .Fast ∧
  c.incarnation.send.una.val = c.incarnation.send.iss.val + 1 ∧
  (if c.incarnation.congestion.cwnd.val ≤ c.incarnation.congestion.mss.val ∧
      c.incarnation.congestion.recovery ≠ .Timeout
    then 1
    else TcpProtoSpec.initialWindowSegments c.incarnation.congestion.mss.val) ≤
    c.incarnation.send_cold.iw_sent.val

theorem initial_segments_gone {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E)
    (h : output.Conn.initial_segments_sent iR iM eR eM c = ok true) :
    InitialSegmentsGone c := by
  rw [TcpEffect.initial_segments_sent_eq] at h
  obtain ⟨segments, hseg, h⟩ := bind_ok_inv h
  obtain ⟨iss1, hiss, hcap⟩ := bind_ok_inv h
  have hcap' : TcpEffect.sendableIwCapGuard c iss1 segments = true := ok_inj hcap
  unfold TcpEffect.sendableIwCapGuard at hcap'
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcap'
  obtain ⟨⟨huna, hnotFast⟩, hsent⟩ := hcap'
  have hrecNe : c.incarnation.congestion.recovery ≠ .Fast := by
    cases hrec : c.incarnation.congestion.recovery <;> simp [hrec] at hnotFast ⊢
  have hissVal : iss1.val = c.incarnation.send.iss.val + 1 :=
    TcpLayerArrive.add_ok c.incarnation.send.iss 1#u64 iss1 hiss
  have hunaVal : c.incarnation.send.una.val = c.incarnation.send.iss.val + 1 := by
    rw [huna, hissVal]
  refine ⟨hrecNe, hunaVal, ?_⟩
  have hsegVal : segments.val =
      if c.incarnation.congestion.cwnd.val ≤ c.incarnation.congestion.mss.val ∧
          c.incarnation.congestion.recovery ≠ .Timeout
      then 1
      else TcpProtoSpec.initialWindowSegments c.incarnation.congestion.mss.val := by
    by_cases hsingle : TcpEffect.sendableSingleIwSeg c = true
    · rw [ite_eq_left hsingle] at hseg
      have heq := ok_inj hseg
      subst heq
      unfold TcpEffect.sendableSingleIwSeg at hsingle
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hsingle
      have hnotTo : c.incarnation.congestion.recovery ≠ .Timeout := by
        cases hrec : c.incarnation.congestion.recovery <;> simp [hrec] at hsingle ⊢
      have hcond : c.incarnation.congestion.cwnd.val ≤ c.incarnation.congestion.mss.val ∧
          c.incarnation.congestion.recovery ≠ .Timeout := ⟨hsingle.1, hnotTo⟩
      rw [ite_eq_left hcond]; rfl
    · rw [ite_eq_right hsingle, TcpEffect.Congestion.initial_window_segments_eq] at hseg
      have heq := ok_inj hseg
      subst heq
      have hnotCond : ¬ (c.incarnation.congestion.cwnd.val ≤ c.incarnation.congestion.mss.val ∧
          c.incarnation.congestion.recovery ≠ .Timeout) := by
        rintro ⟨hle, hnotTo⟩
        apply hsingle
        unfold TcpEffect.sendableSingleIwSeg
        cases hrec : c.incarnation.congestion.recovery <;> simp [hrec] at hnotTo ⊢
        all_goals exact hle
      rw [ite_eq_right hnotCond]
      unfold TcpEffect.Congestion.initialWindowSegments TcpProtoSpec.initialWindowSegments
      split
      · simp [*]
      · split <;> simp [*]
  change segments.val ≤ c.incarnation.send_cold.iw_sent.val at hsent
  omega

/-- Fresh text sent on Limited Transmit credit, within the advertised window
and the congestion window plus two SMSS, for a given unsent octet count `u`. -/
def LimitedTransmitPlanFor {B E : Type} (c : conn.Conn B E) (u : U64) (pl : output.Plan) : Prop :=
  (c).incarnation.send.next = (c).incarnation.send.max ∧
  (c).incarnation.send_cold.limited_credit ≠ 0#u8 ∧ (c).incarnation.ecn.timer_hold = false ∧
  ((c).incarnation.congestion.cwnd.val ≤ (c).incarnation.send.max.val - (c).incarnation.send.una.val ∨
    InitialSegmentsGone c) ∧
  0 < (pl).text.val ∧ (pl).text.val ≤ (c).incarnation.agreed.send_mss.val ∧
  (c).incarnation.send.next.val + (pl).text.val ≤ (c).incarnation.send.una.val + (c).incarnation.send.window.val ∧
  (c).incarnation.send.max.val - (c).incarnation.send.una.val + (pl).text.val ≤
    (c).incarnation.congestion.cwnd.val + 2 * (c).incarnation.congestion.mss.val ∧
  (pl).flags = if (pl).text.val ≥ u.val then arrive.ACK ||| arrive.PSH else arrive.ACK

/-- Fresh text sent on Limited Transmit credit, within the advertised window
and the congestion window plus two SMSS. -/
def LimitedTransmitPlan {B E : Type} (c : conn.Conn B E) (pl : output.Plan) : Prop :=
  (c).incarnation.send.next = (c).incarnation.send.max ∧
  (c).incarnation.send_cold.limited_credit ≠ 0#u8 ∧ (c).incarnation.ecn.timer_hold = false ∧
  ((c).incarnation.congestion.cwnd.val ≤ (c).incarnation.send.max.val - (c).incarnation.send.una.val ∨
    InitialSegmentsGone c) ∧
  0 < (pl).text.val ∧ (pl).text.val ≤ (c).incarnation.agreed.send_mss.val ∧
  (c).incarnation.send.next.val + (pl).text.val ≤ (c).incarnation.send.una.val + (c).incarnation.send.window.val ∧
  (c).incarnation.send.max.val - (c).incarnation.send.una.val + (pl).text.val ≤
    (c).incarnation.congestion.cwnd.val + 2 * (c).incarnation.congestion.mss.val ∧
  (pl).flags = if (pl).text.val ≥ unsentLength c then arrive.ACK ||| arrive.PSH else arrive.ACK

theorem limitedTransmitPlan_of_for {B E : Type} {c : conn.Conn B E} {u : U64} {pl : output.Plan}
    (hu : u.val = unsentLength c) (h : LimitedTransmitPlanFor c u pl) :
    LimitedTransmitPlan c pl := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, by rw [← hu]; exact h9⟩

section plan
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

export TcpEffect (episodeRepairing ep_repairing_spec ep_holds_new_spec episodeRepairing_eq_true)

theorem unsent_val (c : conn.Conn B E) (u : U64)
    (h : conn.Conn.unsent iR iM eR eM c = ok u) : u.val = unsentLength c := by
  rw [conn.Conn.unsent_eq] at h
  rw [← ok_inj h, TcpEffect.unsent_val]; rfl

theorem data_mss_cold_le (c : conn.Conn B E) (dm : U64)
    (h : output.Conn.data_mss_cold iR iM eR eM c = ok dm) : dm.val ≤ c.incarnation.agreed.send_mss.val := by
  match (TcpEffect.data_mss_cold_effect iR iM eR eM c dm).mp h with
  | .no_blocks .. => exact Nat.le_refl _
  | .with_blocks (extra := extra) (sub_ok := hsub) .. =>
    obtain ⟨z, hz, hzv⟩ := ok_of_spec (sub0_spec c.incarnation.agreed.send_mss extra)
    rw [hsub] at hz; obtain rfl := ok_inj hz; omega

theorem data_mss_le (c : conn.Conn B E) (dm : U64)
    (h : output.Conn.data_mss iR iM eR eM c = ok dm) : dm.val ≤ c.incarnation.agreed.send_mss.val := by
  match (TcpEffect.data_mss_effect iR iM eR eM c dm).mp h with
  | .hot .. => exact Nat.le_refl _
  | .cold (cold_ok := hcold) .. => exact data_mss_cold_le iR iM eR eM c dm hcold

/-- RFC 9293 section 3.8.6.2.1, RFC 5681 section 3.1: what `fits` allows
lies in the send window and cwnd from SND.UNA and within one segment. -/
theorem fits_bounds (c : conn.Conn B E) (u mss v : U64)
    (h : output.Conn.fits iR iM eR eM c u mss = ok v) :
    (c.incarnation.send.next.val + v.val ≤ c.incarnation.send.una.val + min (TcpEffect.openWindow c.incarnation.send) c.incarnation.congestion.cwnd.val ∨
      v.val = 0) ∧ v.val ≤ mss.val ∧ v.val ≤ u.val := by
  match (TcpEffect.fits_effect iR iM eR eM c u mss v).mp h with
  | .mk (win_ok := hw) (edge_ok := hi) (room_ok := hroom) (unsent_ok := hi1) (mss_ok := hm) =>
    have hwv := TcpEffect.min64_val hw
    have hiv := add_ok _ _ _ hi
    obtain ⟨room', hroom', hroomv⟩ := ok_of_spec (sub0_spec _ c.incarnation.send.next)
    rw [hroom] at hroom'
    have e := ok_inj hroom'
    subst e
    have hi1v := TcpEffect.min64_val hi1
    have hv := TcpEffect.min64_val hm
    have := TcpEffect.window_le_openWindow c.incarnation.send
    refine ⟨?_, by omega, by omega⟩
    by_cases h0 : v.val = 0
    · exact Or.inr h0
    · left; omega

theorem fits_val (c : conn.Conn B E) (u mss v : U64)
    (h : output.Conn.fits iR iM eR eM c u mss = ok v) :
    c.incarnation.send.next.val + v.val ≤ c.incarnation.send.una.val + min (TcpEffect.openWindow c.incarnation.send) c.incarnation.congestion.cwnd.val ∨
      v.val = 0 :=
  (fits_bounds iR iM eR eM c u mss v h).1

theorem fits_le (c : conn.Conn B E) (u mss v : U64)
    (h : output.Conn.fits iR iM eR eM c u mss = ok v) : v.val ≤ u.val :=
  (fits_bounds iR iM eR eM c u mss v h).2.2

theorem fits_mss (c : conn.Conn B E) (u mss v : U64)
    (h : output.Conn.fits iR iM eR eM c u mss = ok v) :
    v.val ≤ mss.val :=
  (fits_bounds iR iM eR eM c u mss v h).2.1

/-- The text `sendable_unsent` allows: none, or text within the send window
and cwnd from SND.UNA (RFC 5681 section 2: no data "with a sequence number
higher than the sum of the highest acknowledged sequence number and the
minimum of cwnd and rwnd") and within one segment. -/
theorem sendable_unsent_bounds (c : conn.Conn B E) (unsent mss v : U64)
    (h : output.Conn.sendable_unsent iR iM eR eM c unsent mss = ok v) :
    (v.val = 0 ∨ (c.incarnation.send.next.val + v.val ≤ c.incarnation.send.una.val + min (TcpEffect.openWindow c.incarnation.send) c.incarnation.congestion.cwnd.val ∧
      v.val ≤ mss.val)) ∧ v.val ≤ unsent.val := by
  match (TcpEffect.sendable_unsent_effect iR iM eR eM c unsent mss v).mp h with
  | .fast (fast_guard := hfast) (cwnd_ok := hi) (mss_ok := hm) =>
    simp only [TcpEffect.sendableFastGuard, Bool.and_eq_true, decide_eq_true_eq] at hfast
    have hne : c.incarnation.send.next.val = c.incarnation.send.una.val := congrArg UScalar.val hfast.1
    have hle : unsent.val ≤ c.incarnation.send.window.val := hfast.2
    have hiv := TcpEffect.min64_val hi
    have hv := TcpEffect.min64_val hm
    have := TcpEffect.window_le_openWindow c.incarnation.send
    exact ⟨Or.inr ⟨by omega, by omega⟩, by omega⟩
  | .allowed (win_ok := hwin) (edge_ok := hi) (usable_ok := husable) (both_ok := hboth)
      (mss_ok := hm) (left_ok := hleft) (out_ok := hout) .. =>
    have hwv := TcpEffect.min64_val hwin
    have hiv := add_ok _ _ _ hi
    obtain ⟨usable', husable', huv⟩ := ok_of_spec (sub0_spec _ c.incarnation.send.next)
    rw [husable] at husable'
    have e := ok_inj husable'
    subst e
    have hbv := TcpEffect.min64_val hboth
    have hfv := TcpEffect.min64_val hm
    have hlv := TcpEffect.sub0_val hleft
    have hv := TcpEffect.min64_val hout
    have hopen : c.incarnation.send.next.val + v.val ≤
        c.incarnation.send.una.val + TcpEffect.openWindow c.incarnation.send ∨ v.val = 0 := by
      unfold TcpEffect.sendOpen at hwv
      unfold TcpEffect.openWindow
      split at hwv
      · rename_i fresh
        rw [ite_eq_left fresh]
        omega
      · rename_i again
        rw [ite_eq_right again]
        omega
    by_cases h0 : v.val = 0
    · exact ⟨Or.inl h0, by omega⟩
    · exact ⟨Or.inr ⟨by omega, by omega⟩, by omega⟩
  | .held .. =>
    exact ⟨Or.inl rfl, Nat.zero_le _⟩

theorem sendable_unsent_val (c : conn.Conn B E) (unsent mss v : U64)
    (h : output.Conn.sendable_unsent iR iM eR eM c unsent mss = ok v) :
    v.val = 0 ∨ (c.incarnation.send.next.val + v.val ≤ c.incarnation.send.una.val + min (TcpEffect.openWindow c.incarnation.send) c.incarnation.congestion.cwnd.val ∧
      v.val ≤ mss.val) :=
  (sendable_unsent_bounds iR iM eR eM c unsent mss v h).1

theorem initial_window_segments_val (mss limit : U64)
    (run : congestion.initial_window_segments mss = ok limit) :
    limit.val = TcpProtoSpec.initialWindowSegments mss.val := by
  rw [TcpEffect.Congestion.initial_window_segments_eq] at run
  rw [← ok_inj run, TcpEffect.Congestion.initialWindowSegments_val]
  unfold TcpProtoSpec.initialWindowSegments
  split_ifs <;> omega

/-- What a planned segment carries, by kind:

* at SND.NXT as the row resends from (`send.next`: new text, the SYN or
  SYN,ACK, the FIN, a retransmission after a timeout), no text, or text the
  send window, cwnd and one segment allow, or the one-octet probe of an
  expired persist timer (RFC 9293 section 3.8.6.1) with nothing outstanding (SND.MAX =
  SND.UNA), or fresh Limited Transmit
  text (RFC 5681 section 3.2);
* an acknowledgment alone, with no text, at the highest position sent
  (rfc/tcp's SND.NXT, `send.max`);
* a retransmission of text sent before, from SND.UNA or past it, no more
  than is outstanding and one segment: a fast retransmit (RFC 5681 section
  3.2) from SND.UNA, a partial acknowledgment's retransmission, or a lost
  segment of the SACK scoreboard (RFC 6675 section 4, `NextSeg` rule 1),
  which ends at or below the highest position sent;
* a keep-alive (RFC 9293 section 3.8.4), no text, at SND.NXT - 1, with
  nothing outstanding. -/
def PlanOk (c : conn.Conn B E) (pl : output.Plan) : Prop :=
  (pl.seq = c.incarnation.send.next ∧
    (pl.text.val = 0 ∨
      (c.incarnation.send.next.val + pl.text.val ≤ c.incarnation.send.una.val + min (TcpEffect.openWindow c.incarnation.send) c.incarnation.congestion.cwnd.val ∧
        pl.text.val ≤ c.incarnation.agreed.send_mss.val ∧ pl.text.val ≤ unsentLength c) ∨
      (pl.text.val = 1 ∧ seq.reached c.timers.persist c.now = ok true ∧
        c.incarnation.send.max = c.incarnation.send.una ∧ 0 < c.incarnation.agreed.send_mss.val) ∨
      LimitedTransmitPlan c pl)) ∨
  (pl.seq = TcpEffect.emptySeqOf c.incarnation.send ∧ pl.text.val = 0) ∨
  (c.incarnation.send.una.val ≤ pl.seq.val ∧ pl.text.val ≤ c.incarnation.send.max.val - pl.seq.val ∧
    pl.text.val ≤ c.incarnation.agreed.send_mss.val ∧
    (pl.seq = c.incarnation.send.una ∨ pl.seq.val + pl.text.val ≤ c.incarnation.send.max.val)) ∨
  (pl.seq.val + 1 = c.incarnation.send.next.val ∧ pl.text.val = 0 ∧ c.incarnation.send.max = c.incarnation.send.una ∧
    pl.flags = arrive.ACK)

theorem plan_ack_fields (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_ack iR iM eR eM c = ok (some pl)) :
    pl.seq = TcpEffect.emptySeqOf c.incarnation.send ∧ pl.text.val = 0 := by
  obtain rfl := TcpEffect.plan_ack_some _ _ _ _ h
  exact ⟨rfl, rfl⟩

theorem plan_ack_ok (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_ack iR iM eR eM c = ok (some pl)) : PlanOk c pl :=
  Or.inr (Or.inl (plan_ack_fields iR iM eR eM c pl h))

private theorem first_hole_loop_run_bounds (rows : Slice assemble.Run) (len : Usize) (max : U64)
    (p : U64 × Usize) (out : U64 × U64)
    (hrun : TcpEffect.FirstHoleLoopRun rows len max p out) :
    p.1.val ≤ max.val → p.1.val ≤ out.1.val ∧ out.2.val ≤ max.val := by
  induction hrun with
  | done stop =>
    intro hcm
    cases stop with
    | past => dsimp only at hcm ⊢; exact ⟨le_refl _, le_refl _⟩
    | gap _ _ _ _ hi1 =>
      dsimp only at hcm ⊢
      have hi1v := TcpEffect.min64_val hi1
      exact ⟨le_refl _, by omega⟩
    | covered => dsimp only at hcm ⊢; exact ⟨hcm, le_refl _⟩
  | step next _ ih =>
    intro hcm
    cases next with
    | skip => dsimp only at hcm ih; exact ih hcm
    | advance _ _ hgt1 _ hltm _ =>
      dsimp only at hcm ih ⊢
      obtain ⟨a, b⟩ := ih (by scalar_tac)
      exact ⟨by scalar_tac, b⟩

/-- The hole `first_hole` finds in the rows starts at or after `fr`, and
when it holds a position it ends at or before `max`. -/
theorem first_hole_bounds (rows : Slice assemble.Run) (len : Usize) (fr max hs he : U64)
    (h : assemble.first_hole rows len fr max = ok (hs, he)) :
    fr.val ≤ hs.val ∧ (hs.val < he.val → he.val ≤ max.val) := by
  match (TcpEffect.first_hole_effect rows len fr max (hs, he)).mp h with
  | .empty (ge := _) =>
    exact ⟨le_refl _, fun hlt => absurd hlt (Nat.lt_irrefl _)⟩
  | .scan (lt := hlt) (loop := hloop) =>
    obtain ⟨a, b⟩ := first_hole_loop_run_bounds rows len max (fr, 0#usize) (hs, he) hloop
      (by scalar_tac)
    exact ⟨a, fun _ => b⟩

/-- `plan_again` plans the segment it is given. -/
theorem plan_again_fields (c : conn.Conn B E) (start text : U64) (pl : output.Plan)
    (h : output.Conn.plan_again iR iM eR eM c start text = ok pl) :
    pl.seq = start ∧ pl.text = text :=
  TcpEffect.plan_again_fields iR iM eR eM h

/-- The octets `count` long from `at` in the ring storage `st`, wrapping. -/
theorem ringRead_split (st : List U8) (a count : Nat) (ha : a ≤ st.length)
    (hc : a + count ≤ 2 * st.length) :
    ((st ++ st).drop a).take count =
      if a + count ≤ st.length then (st.drop a).take count
      else st.drop a ++ st.take (a + count - st.length) := by
  rw [List.drop_append_of_le_length (by omega)]
  split
  · rw [List.take_append_of_le_length (by simp; omega)]
  · rw [List.take_append, List.take_of_length_le (by simp; omega)]
    simp only [List.length_drop]
    congr 2
    omega

theorem setSlice_eq' (l s : List U8) (h : s.length = l.length) : l.setSlice! 0 s = s := by
  unfold List.setSlice!
  simp [h]

/-! ## The header -/

theorem wire_val (p : U64) (w : U32) (h : seq.wire p = ok w) : w.val = p.val % 4294967296 :=
  TcpEffect.wire_val h

theorem or_preserves_bit (f m : U8) (k : Nat) (hm : m.val.testBit k = false) :
    (f ||| m).val.testBit k = f.val.testBit k := by
  rw [UScalar.val_or, Nat.testBit_or, hm, Bool.or_false]

/-- `outgoing` keeps every flag bit of the plan that ECE, CWR and URG do not hold. -/
theorem outgoing_bit_of (c : conn.Conn B E) (pl : output.Plan) (win : U16)
    (o : fictionet_proto_tcp.segment.Outgoing) (k : Nat)
    (hece : arrive.ECE.val.testBit k = false) (hcwr : arrive.CWR.val.testBit k = false)
    (hurg : arrive.URG.val.testBit k = false)
    (h : output.Conn.outgoing iR iM eR eM c pl win = ok o) :
    o.flags.val.testBit k = pl.flags.val.testBit k := by
  have hececwr : (arrive.ECE ||| arrive.CWR).val.testBit k = false := by
    rw [UScalar.val_or, Nat.testBit_or, hece, hcwr]; rfl
  have hbase : (TcpEffect.outgoingBaseFlags c pl).val.testBit k = pl.flags.val.testBit k := by
    unfold TcpEffect.outgoingBaseFlags
    split
    · split
      · exact or_preserves_bit _ _ k hececwr
      · split
        · exact or_preserves_bit _ _ k hece
        · rfl
    · split
      · dsimp only
        have hfl1 : (if c.incarnation.ecn.ece_owed && ((pl.flags &&& arrive.ACK) != 0#u8) then
            pl.flags ||| arrive.ECE else pl.flags).val.testBit k = pl.flags.val.testBit k := by
          split
          · exact or_preserves_bit _ _ k hece
          · rfl
        split
        · rw [or_preserves_bit _ _ k hcwr, hfl1]
        · exact hfl1
      · rfl
  match (TcpEffect.outgoing_effect iR iM eR eM c pl win o).mp h with
  | .mk (urgent_run := hurg_run) .. =>
    match hurg_run with
    | .off .. => exact hbase
    | .on .. => rw [or_preserves_bit _ _ k hurg, hbase]

/-- The FIN, SYN and ACK bits of the header `outgoing` fills are the plan's:
the ECN bits (ECE, CWR) and URG it may add are other bits. -/
theorem outgoing_bit (c : conn.Conn B E) (pl : output.Plan) (win : U16)
    (o : fictionet_proto_tcp.segment.Outgoing) (k : Nat) (hk : k = 0 ∨ k = 1 ∨ k = 4)
    (h : output.Conn.outgoing iR iM eR eM c pl win = ok o) :
    o.flags.val.testBit k = pl.flags.val.testBit k :=
  outgoing_bit_of iR iM eR eM c pl win o k
    (by rcases hk with rfl | rfl | rfl <;> simp only [arrive.ECE_eq] <;> decide)
    (by rcases hk with rfl | rfl | rfl <;> simp only [arrive.CWR_eq] <;> decide)
    (by rcases hk with rfl | rfl | rfl <;> simp only [arrive.URG_eq] <;> decide) h

/-- `outgoing` keeps the plan's PSH bit. -/
theorem outgoing_psh (c : conn.Conn B E) (pl : output.Plan) (win : U16)
    (o : fictionet_proto_tcp.segment.Outgoing)
    (h : output.Conn.outgoing iR iM eR eM c pl win = ok o) :
    o.flags.val.testBit 3 = pl.flags.val.testBit 3 :=
  outgoing_bit_of iR iM eR eM c pl win o 3
    (by simp only [arrive.ECE_eq]; decide) (by simp only [arrive.CWR_eq]; decide)
    (by simp only [arrive.URG_eq]; decide) h

theorem build_facts (c : conn.Conn B E) (pl : output.Plan) (b : output.Built)
    (h : output.Conn.build iR iM eR eM c pl = ok (some b)) :
    b.plan = pl :=
  TcpEffect.build_plan iR iM eR eM h

/-- Octets of the translation as the spec's octets. -/
local notation "⟪" l "⟫" => List.map (fun b : U8 => UInt8.ofNat (UScalar.val b)) l

/-- The IP layer of the translation as the spec's. -/
local notation "net⟦" n "⟧" => (match n with
  | fictionet_proto_tcp.segment.Network.V4 s d => TcpProtoSpec.Network.ipv4 (UScalar.bv s) (UScalar.bv d)
  | fictionet_proto_tcp.segment.Network.V6 s d => TcpProtoSpec.Network.ipv6 (UScalar.bv s) (UScalar.bv d))

theorem hdrR_length (o : fictionet_proto_tcp.segment.Outgoing) (extra : List U8) (n : Nat)
    (h : 20 + (TcpSegmentRfc.optBytesR o.options).length + extra.length ≤ n) :
    (TcpSegmentRfc.hdrR o extra n).length = n := by
  simp [TcpSegmentRfc.hdrR]; omega

theorem seal_length (hd : Slice U8) (sum : fictionet_codec.checksum.Internet) (r : Slice U8)
    (hl : 18 ≤ hd.length) (h : fictionet_proto_tcp.segment.seal hd sum = ok r) :
    r.length = hd.length := by
  unfold fictionet_proto_tcp.segment.seal at h
  obtain ⟨v, -, h⟩ := bind_ok_inv h
  obtain ⟨r', hr', hrv⟩ := ok_of_spec (TcpSegmentRfc.put16_spec hd 16#usize v (by simp; omega))
  rw [h] at hr'
  have e := ok_inj hr'
  subst e
  show r.val.length = hd.val.length
  rw [hrv, TcpSegmentRfc.wr_length _ _ _ (by simp [Wire.beBytes]; simp [Slice.length] at hl; omega)]

/-- The `Summary` of an established (non-SYN) segment: empty, or Timestamps alone. -/
def estSummary (timestamps : Option (U32 × U32)) : fictionet_proto_tcp.segment.Summary :=
  { mss := none
    window_scale := none
    timestamps := timestamps.map (fun p => { value := p.1, echo := p.2 })
    sack_permitted := .No
    sack := Std.Array.repeat 4#usize { left := 0#u32, right := 0#u32 }
    sack_len := 0#u8 }

theorem estSummary_sack_len (ts : Option (U32 × U32)) : (estSummary ts).sack_len.val ≤ 4 := by
  simp [estSummary]

theorem estSummary_optBytesR_none : TcpSegmentRfc.optBytesR (estSummary none) = [] := by
  simp [estSummary, TcpSegmentRfc.optBytesR, TcpSegmentRfc.mssR, TcpSegmentRfc.wsR,
    TcpSegmentRfc.tsR, TcpSegmentRfc.spR, TcpSegmentRfc.sackR]

theorem estSummary_optBytesR_some (v e : U32) :
    TcpSegmentRfc.optBytesR (estSummary (some (v, e))) =
      [8#u8, 10#u8] ++ Wire.beBytes 4 v.val ++ Wire.beBytes 4 e.val := by
  simp [estSummary, TcpSegmentRfc.optBytesR, TcpSegmentRfc.mssR, TcpSegmentRfc.wsR,
    TcpSegmentRfc.tsR, TcpSegmentRfc.spR, TcpSegmentRfc.sackR]

theorem shl64_ok (x : U64) (k : I32) (n : Nat) (hkn : k.val = n) (hn : n < 64) (r : U64)
    (h : x <<< k = ok r) : r.val = (x.val * 2 ^ n) % 18446744073709551616 := by
  have e64 : UScalar.size UScalarTy.U64 = 18446744073709551616 := by
    rw [UScalar.size_def]; decide
  obtain ⟨z, hz, hzv, _⟩ := ok_of_spec
    (UScalar.ShiftLeft_IScalar_spec x k (UScalar.size UScalarTy.U64) (by omega)
      (by simp [UScalarTy.numBits]; omega) rfl)
  rw [h] at hz
  have htn : IScalar.toNat k = n := by simp [IScalar.toNat, hkn]
  rw [ok_inj hz, hzv, htn, Nat.shiftLeft_eq, e64]

theorem shl32_ok (x : U32) (k : I32) (n : Nat) (hkn : k.val = n) (hn : n < 32) (r : U32)
    (h : x <<< k = ok r) : r.val = (x.val * 2 ^ n) % 4294967296 := by
  have e32 : UScalar.size UScalarTy.U32 = 4294967296 := by
    rw [UScalar.size_def]; decide
  obtain ⟨z, hz, hzv, _⟩ := ok_of_spec
    (UScalar.ShiftLeft_IScalar_spec x k (UScalar.size UScalarTy.U32) (by omega)
      (by simp [UScalarTy.numBits]; omega) rfl)
  rw [h] at hz
  have htn : IScalar.toNat k = n := by simp [IScalar.toNat, hkn]
  rw [ok_inj hz, hzv, htn, Nat.shiftLeft_eq, e32]

theorem shr32_ok (x : U32) (k : I32) (n : Nat) (hkn : k.val = n) (hn : n < 32) (r : U32)
    (h : x >>> k = ok r) : r.val = x.val / 2 ^ n := by
  obtain ⟨z, hz, hzv, _⟩ := ok_of_spec
    (UScalar.ShiftRight_IScalar_spec x k (by omega) (by simp [UScalarTy.numBits]; omega))
  rw [h] at hz
  have htn : IScalar.toNat k = n := by simp [IScalar.toNat, hkn]
  rw [ok_inj hz, hzv, htn, Nat.shiftRight_eq_div_pow]

theorem add_mod2 {a b a' b' m : Nat}
    (h1 : a % m = a' % m) (h2 : b % m = b' % m) :
    (a + b) % m = (a' + b') % m := by
  rw [Nat.add_mod, h1, h2, ← Nat.add_mod]

theorem add_mod3 {a b c a' b' c' m : Nat}
    (h1 : a % m = a' % m) (h2 : b % m = b' % m) (h3 : c % m = c' % m) :
    (a + b + c) % m = (a' + b' + c') % m := by
  exact add_mod2 (add_mod2 h1 h2) h3

theorem div4_usize_ok (x r : Usize) (h : x / 4#usize = ok r) : r.val = x.val / 4 := by
  obtain ⟨z, hz, hzv⟩ := UScalar.div_spec (y := 4#usize) x (by decide)
  rw [h] at hz; rw [ok_inj hz, hzv]; rfl

theorem ite_some_inv {α β : Type} {p : Prop} [Decidable p] {a : α}
    {k : Result (Option β × α)} {b : β} {a' : α}
    (h : (if p then ok (none, a) else k) = ok (some b, a')) : ¬ p ∧ k = ok (some b, a') := by
  split at h
  · simp at h
  · rename_i hn; exact ⟨hn, h⟩

theorem be2_2058 : Wire.beBytes 2 2058 = [8#u8, 10#u8] := by decide
theorem be2_0 : Wire.beBytes 2 0 = [0#u8, 0#u8] := by decide
theorem be4_0 : Wire.beBytes 4 0 = [0#u8, 0#u8] ++ Wire.beBytes 2 0 := by decide

theorem est_fixed_bytes (hl : List U8) (o : fictionet_proto_tcp.segment.Outgoing) (exp : Nat)
    (hurg : o.urgent = 0#u16) (hlen : hl.length = exp) (hexp : exp = 20 ∨ exp = 32)
    (w1 w2 : Nat)
    (hw1 : w1 = o.source_port.val * 281474976710656 + o.destination_port.val * 4294967296 + o.sequence.val)
    (hw2 : w2 = o.acknowledgment.val * 4294967296 + exp / 4 * 268435456 + o.flags.val * 65536 + o.window.val) :
    TcpSegmentRfc.wr (TcpSegmentRfc.wr (TcpSegmentRfc.wr hl 0 (Wire.beBytes 8 w1)) 8 (Wire.beBytes 8 w2))
      16 (Wire.beBytes 4 0) = TcpSegmentRfc.wr hl 0 (TcpSegmentRfc.fixedHeader o exp) := by
  have hsp : o.source_port.val < 65536 := by scalar_tac
  have hdp : o.destination_port.val < 65536 := by scalar_tac
  have hsq : o.sequence.val < 4294967296 := by scalar_tac
  have hak : o.acknowledgment.val < 4294967296 := by scalar_tac
  have hfl : o.flags.val < 256 := by scalar_tac
  have hwn : o.window.val < 65536 := by scalar_tac
  have hbe1 : Wire.beBytes 8 w1 =
      Wire.beBytes 2 o.source_port.val ++ Wire.beBytes 2 o.destination_port.val ++ Wire.beBytes 4 o.sequence.val := by
    have e1 : w1 = (o.source_port.val * 256 ^ 2 + o.destination_port.val) * 256 ^ 4 + o.sequence.val := by
      rw [hw1]; omega
    rw [e1, show (8 : Nat) = 4 + 4 from rfl, TcpSegmentRfc.be_split 4 4 _ _ (by omega),
      show (4 : Nat) = 2 + 2 from rfl, TcpSegmentRfc.be_split 2 2 _ _ (by omega)]
  have hbe2 : Wire.beBytes 8 w2 =
      Wire.beBytes 4 o.acknowledgment.val ++ [Wire.byte (exp / 4 * 16), o.flags] ++ Wire.beBytes 2 o.window.val := by
    have hdo_lt : exp / 4 * 16 < 256 := by rcases hexp with e | e <;> omega
    have e1 : w2 = ((o.acknowledgment.val * 256 ^ 1 + exp / 4 * 16) * 256 ^ 1 + o.flags.val) * 256 ^ 2 + o.window.val := by
      rw [hw2]; omega
    rw [e1, show (8 : Nat) = 6 + 2 from rfl, TcpSegmentRfc.be_split 6 2 _ _ (by omega),
      show (6 : Nat) = 5 + 1 from rfl, TcpSegmentRfc.be_split 5 1 _ _ (by omega),
      show (5 : Nat) = 4 + 1 from rfl, TcpSegmentRfc.be_split 4 1 _ _ (by omega),
      TcpSegmentRfc.be_one_nat, TcpSegmentRfc.be_one]
    simp [List.append_assoc]
  rw [hbe1, hbe2, be4_0]
  have hp1 : TcpSegmentRfc.wr (TcpSegmentRfc.wr hl 0 (Wire.beBytes 2 o.source_port.val ++ Wire.beBytes 2 o.destination_port.val ++ Wire.beBytes 4 o.sequence.val))
      8 (Wire.beBytes 4 o.acknowledgment.val ++ [Wire.byte (exp / 4 * 16), o.flags] ++ Wire.beBytes 2 o.window.val) =
      TcpSegmentRfc.wr hl 0 ((Wire.beBytes 2 o.source_port.val ++ Wire.beBytes 2 o.destination_port.val ++ Wire.beBytes 4 o.sequence.val) ++
        (Wire.beBytes 4 o.acknowledgment.val ++ [Wire.byte (exp / 4 * 16), o.flags] ++ Wire.beBytes 2 o.window.val)) := by
    have := TcpSegmentRfc.wr_wr hl 0
      (Wire.beBytes 2 o.source_port.val ++ Wire.beBytes 2 o.destination_port.val ++ Wire.beBytes 4 o.sequence.val)
      (Wire.beBytes 4 o.acknowledgment.val ++ [Wire.byte (exp / 4 * 16), o.flags] ++ Wire.beBytes 2 o.window.val)
      (by simp [Wire.beBytes]; rcases hexp with e | e <;> omega)
    simpa [Wire.beBytes] using this
  rw [hp1]
  have hp2 := TcpSegmentRfc.wr_wr hl 0
    ((Wire.beBytes 2 o.source_port.val ++ Wire.beBytes 2 o.destination_port.val ++ Wire.beBytes 4 o.sequence.val) ++
      (Wire.beBytes 4 o.acknowledgment.val ++ [Wire.byte (exp / 4 * 16), o.flags] ++ Wire.beBytes 2 o.window.val))
    ([0#u8, 0#u8] ++ Wire.beBytes 2 0)
    (by simp [Wire.beBytes]; rcases hexp with e | e <;> omega)
  have hp2' : TcpSegmentRfc.wr
      (TcpSegmentRfc.wr hl 0
        ((Wire.beBytes 2 o.source_port.val ++ Wire.beBytes 2 o.destination_port.val ++ Wire.beBytes 4 o.sequence.val) ++
          (Wire.beBytes 4 o.acknowledgment.val ++ [Wire.byte (exp / 4 * 16), o.flags] ++ Wire.beBytes 2 o.window.val)))
      16 ([0#u8, 0#u8] ++ Wire.beBytes 2 0) =
      TcpSegmentRfc.wr hl 0
        (((Wire.beBytes 2 o.source_port.val ++ Wire.beBytes 2 o.destination_port.val ++ Wire.beBytes 4 o.sequence.val) ++
          (Wire.beBytes 4 o.acknowledgment.val ++ [Wire.byte (exp / 4 * 16), o.flags] ++ Wire.beBytes 2 o.window.val)) ++
          ([0#u8, 0#u8] ++ Wire.beBytes 2 0)) := by
    simpa [Wire.beBytes] using hp2
  rw [hp2']
  simp only [TcpSegmentRfc.fixedHeader, hurg, List.append_assoc]
  rfl

theorem est_fixed_sum_mod (o : fictionet_proto_tcp.segment.Outgoing) (exp : Nat)
    (hurg : o.urgent = 0#u16) (hexp : exp = 20 ∨ exp = 32) :
    (o.source_port.val + o.destination_port.val + o.sequence.val + o.acknowledgment.val +
      (exp / 4 * 4096 + o.flags.val) + o.window.val) % 65535 =
    (Wire.words16 (TcpSegmentRfc.fixedHeader o exp)).sum % 65535 := by
  have hsp : o.source_port.val < 65536 := by scalar_tac
  have hdp : o.destination_port.val < 65536 := by scalar_tac
  have hsq : o.sequence.val < 4294967296 := by scalar_tac
  have hak : o.acknowledgment.val < 4294967296 := by scalar_tac
  have hwn : o.window.val < 65536 := by scalar_tac
  have m1 := TcpSegmentRfc.words16_beBytes_mod 1 o.source_port.val
  have m2 := TcpSegmentRfc.words16_beBytes_mod 1 o.destination_port.val
  have m3 := TcpSegmentRfc.words16_beBytes_mod 2 o.sequence.val
  have m4 := TcpSegmentRfc.words16_beBytes_mod 2 o.acknowledgment.val
  have m5 := TcpSegmentRfc.words16_beBytes_mod 1 o.window.val
  simp only [show 2 * 2 = 4 from rfl, show 2 * 1 = 2 from rfl, show (65536 : Nat) ^ 2 = 4294967296 from rfl,
    pow_one] at m1 m2 m3 m4 m5
  have hw : (Wire.words16 (TcpSegmentRfc.fixedHeader o exp)).sum =
      (Wire.words16 (Wire.beBytes 2 o.source_port.val)).sum + (Wire.words16 (Wire.beBytes 2 o.destination_port.val)).sum +
      (Wire.words16 (Wire.beBytes 4 o.sequence.val)).sum + (Wire.words16 (Wire.beBytes 4 o.acknowledgment.val)).sum +
      (exp / 4 * 16 * 256 + o.flags.val) + (Wire.words16 (Wire.beBytes 2 o.window.val)).sum := by
    simp only [TcpSegmentRfc.fixedHeader, hurg]
    rw [Wire.words16_sum_append _ _ (by simp [Wire.beBytes]), Wire.words16_sum_append _ _ (by simp [Wire.beBytes]),
      Wire.words16_sum_append _ _ (by simp [Wire.beBytes]), Wire.words16_sum_append _ _ (by simp [Wire.beBytes]),
      Wire.words16_sum_append _ _ (by simp [Wire.beBytes]), Wire.words16_sum_append _ _ (by simp [Wire.beBytes]),
      Wire.words16_sum_append _ _ (by simp [Wire.beBytes])]
    simp only [Wire.words16, List.sum_cons, List.sum_nil, Wire.byte_val, Wire.beBytes]
    have : exp / 4 * 16 % 256 = exp / 4 * 16 := by rcases hexp with e | e <;> omega
    rw [this]; simp
  rw [hw]; omega

theorem est_ts_sum_mod (val echo : U32) :
    (2058 + val.val + echo.val) % 65535 =
    TcpSegmentRfc.wt (TcpSegmentRfc.optBytesR (estSummary (some (val, echo)))) true % 65535 := by
  have hval_lt : val.val < 4294967296 := by scalar_tac
  have hecho_lt : echo.val < 4294967296 := by scalar_tac
  have m1 := TcpSegmentRfc.words16_beBytes_mod 2 val.val
  have m2 := TcpSegmentRfc.words16_beBytes_mod 2 echo.val
  simp only [show 2 * 2 = 4 from rfl, show (65536 : Nat) ^ 2 = 4294967296 from rfl] at m1 m2
  rw [estSummary_optBytesR_some, ← TcpSegmentRfc.words16_wt,
    Wire.words16_sum_append _ _ (by simp [Wire.beBytes]),
    Wire.words16_sum_append _ _ (by simp)]
  have h810 : (Wire.words16 [8#u8, 10#u8]).sum = 2058 := by decide
  rw [h810]; omega

end plan

end TcpLayerSegmentOut

namespace TcpLayerSegmentOut

open TcpLayerAcceptable (sub0_spec ok_of_spec)
open TcpLayerArrive (ok_inj bind_ok_inv add_ok sub_ok mul_ok usize_lt cast_usize_u64
  cast_u64_usize)

set_option quotPrecheck false in
/-- The board of a table: its first `len` rows, each `(start, end)`. A
notation, so no statement mentions a definition of this package. -/
local notation "board⟦" rows ", " len "⟧" =>
  List.map
    (fun r : fictionet_layer_tcp.assemble.Run =>
      (UScalar.val (fictionet_layer_tcp.assemble.Run.start r),
        UScalar.val (fictionet_layer_tcp.assemble.Run.«end» r)))
    (List.take (UScalar.val len) (rows).val)

/-- Octets of the translation as the spec's octets. -/
local notation "⟪" l "⟫" => List.map (fun b : U8 => UInt8.ofNat (UScalar.val b)) l

/-- The IP layer of the translation as the spec's. -/
local notation "net⟦" n "⟧" => (match n with
  | fictionet_proto_tcp.segment.Network.V4 s d => TcpProtoSpec.Network.ipv4 (UScalar.bv s) (UScalar.bv d)
  | fictionet_proto_tcp.segment.Network.V6 s d => TcpProtoSpec.Network.ipv6 (UScalar.bv s) (UScalar.bv d))

/-- A planned segment starts at or before the highest sequence number sent, and its text is no
longer than a `usize` counts: new text by what is unsent, which the send buffer holds, and text
sent before by what is outstanding. -/
theorem PlanOk.native_bounds {B E : Type} (c : conn.Conn B E) (pl : output.Plan)
    (hpo : PlanOk c pl)
    (hN : c.incarnation.send.una.val ≤ c.incarnation.send.next.val) (hX : c.incarnation.send.next.val ≤ c.incarnation.send.max.val)
    (hN2 : c.incarnation.send.max.val - c.incarnation.send.una.val ≤ 1073741826)
    (hW : c.incarnation.send.window.val ≤ 1073741824) :
    pl.seq.val ≤ c.incarnation.send.max.val ∧ pl.text.val < 2 ^ System.Platform.numBits := by
  have word : 4294967296 ≤ 2 ^ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> norm_num
  have held : c.send_buffer.len.val < 2 ^ System.Platform.numBits := by
    have bound := c.send_buffer.len.hBounds
    simpa only [UScalarTy.numBits] using bound
  constructor
  · rcases hpo with ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, -, -, e | e⟩ | ⟨e, -, -⟩
    · rw [e]; exact hX
    · rw [e]; exact TcpEffect.emptySeqOf_le_max (hN.trans hX)
    · rw [e]; omega
    · omega
    · omega
  · rcases hpo with ⟨-, h0 | ⟨-, -, unsent⟩ | ⟨one, -⟩ | limited⟩ |
      ⟨-, h0⟩ | ⟨low, sent, -, -⟩ | ⟨-, h0, -⟩
    · omega
    · unfold unsentLength at unsent; omega
    · omega
    · obtain ⟨_, _, _, _, _, _, window, _, _⟩ := limited
      omega
    all_goals omega

end TcpLayerSegmentOut
