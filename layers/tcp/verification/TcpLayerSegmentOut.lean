import TcpLayerArrive
import TcpLayerSackEcn
import TcpLayerSackRecovery
import CodecMeaning.Copy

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

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace TcpLayerSegmentOut

open TcpLayerAcceptable (sub0_spec ok_of_spec)
open TcpLayerArrive (ok_inj bind_ok_inv add_ok sub_ok mul_ok min64_val usize_lt cast_usize_u64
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

/-- Fresh text sent on Limited Transmit credit, within the advertised window
and the congestion window plus two SMSS. -/
def LimitedTransmitPlan {B E : Type} (c : conn.Conn B E) (pl : output.Plan) : Prop :=
  (c).incarnation.send.next = (c).incarnation.send.max ∧
  (c).incarnation.send_cold.limited_credit ≠ 0#u8 ∧ (c).incarnation.ecn.timer_hold = false ∧
  (c).incarnation.congestion.cwnd.val ≤ (c).incarnation.send.max.val - (c).incarnation.send.una.val ∧
  0 < (pl).text.val ∧ (pl).text.val ≤ (c).incarnation.agreed.send_mss.val ∧
  (c).incarnation.send.next.val + (pl).text.val ≤ (c).incarnation.send.una.val + (c).incarnation.send.window.val ∧
  (c).incarnation.send.max.val - (c).incarnation.send.una.val + (pl).text.val ≤
    (c).incarnation.congestion.cwnd.val + 2 * (c).incarnation.congestion.mss.val ∧
  (pl).flags = arrive.ACK ||| arrive.PSH

section plan
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

private theorem data_mss_cold_le (c : conn.Conn B E) (dm : U64)
    (h : output.Conn.data_mss_cold iR iM eR eM c = ok dm) : dm.val ≤ c.incarnation.agreed.send_mss.val := by
  unfold output.Conn.data_mss_cold at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  split at h
  · obtain rfl := ok_inj h; exact Nat.le_refl _
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨extra, _, h⟩ := bind_ok_inv h
    obtain ⟨z, hz, hzv⟩ := ok_of_spec (sub0_spec c.incarnation.agreed.send_mss extra)
    rw [h] at hz; obtain rfl := ok_inj hz; omega

private theorem data_mss_le (c : conn.Conn B E) (dm : U64)
    (h : output.Conn.data_mss iR iM eR eM c = ok dm) : dm.val ≤ c.incarnation.agreed.send_mss.val := by
  unfold output.Conn.data_mss at h
  simp only [lift, bind_ok] at h
  split at h
  · obtain rfl := ok_inj h; exact Nat.le_refl _
  · exact data_mss_cold_le iR iM eR eM c dm h

/-- RFC 9293 section 3.8.6.2.1, RFC 5681 section 3.1: what `fits` allows
lies in the send window and cwnd from SND.UNA and within one segment. -/
theorem fits_bounds (c : conn.Conn B E) (u mss v : U64)
    (h : output.Conn.fits iR iM eR eM c u mss = ok v) :
    (c.incarnation.send.next.val + v.val ≤ c.incarnation.send.una.val + min c.incarnation.send.window.val c.incarnation.congestion.cwnd.val ∨
      v.val = 0) ∧ v.val ≤ mss.val ∧ v.val ≤ u.val := by
  unfold output.Conn.fits at h
  obtain ⟨w, hw, h⟩ := bind_ok_inv h
  have hwv := min64_val _ _ _ hw
  obtain ⟨i, hi, h⟩ := bind_ok_inv h
  have hiv := add_ok _ _ _ hi
  obtain ⟨room, hroom, h⟩ := bind_ok_inv h
  obtain ⟨room', hroom', hroomv⟩ := ok_of_spec (sub0_spec i c.incarnation.send.next)
  rw [hroom] at hroom'
  have e := ok_inj hroom'
  subst e
  obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
  have hi1v := min64_val _ _ _ hi1
  have hv := min64_val _ _ _ h
  refine ⟨?_, by omega, by omega⟩
  by_cases h0 : v.val = 0
  · exact Or.inr h0
  · left; omega

theorem fits_val (c : conn.Conn B E) (u mss v : U64)
    (h : output.Conn.fits iR iM eR eM c u mss = ok v) :
    c.incarnation.send.next.val + v.val ≤ c.incarnation.send.una.val + min c.incarnation.send.window.val c.incarnation.congestion.cwnd.val ∨
      v.val = 0 :=
  (fits_bounds iR iM eR eM c u mss v h).1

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
    (v.val = 0 ∨ (c.incarnation.send.next.val + v.val ≤ c.incarnation.send.una.val + min c.incarnation.send.window.val c.incarnation.congestion.cwnd.val ∧
      v.val ≤ mss.val)) ∧ v.val ≤ unsent.val := by
  unfold output.Conn.sendable_unsent at h
  split at h
  · rename_i hfast
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfast
    have hne : c.incarnation.send.next.val = c.incarnation.send.una.val := congrArg UScalar.val hfast.1
    have hle : unsent.val ≤ c.incarnation.send.window.val := hfast.2
    obtain ⟨i, hi, h⟩ := bind_ok_inv h
    have hiv := min64_val _ _ _ hi
    have hv := min64_val _ _ _ h
    exact ⟨Or.inr ⟨by omega, by omega⟩, by omega⟩
  · obtain ⟨window, hwin, h⟩ := bind_ok_inv h
    have hwv := min64_val _ _ _ hwin
    obtain ⟨i, hi, h⟩ := bind_ok_inv h
    have hiv := add_ok _ _ _ hi
    obtain ⟨usable, husable, h⟩ := bind_ok_inv h
    obtain ⟨usable', husable', huv⟩ := ok_of_spec (sub0_spec i c.incarnation.send.next)
    rw [husable] at husable'
    have e := ok_inj husable'
    subst e
    obtain ⟨both, hboth, h⟩ := bind_ok_inv h
    have hbv := min64_val _ _ _ hboth
    obtain ⟨b, -, h⟩ := bind_ok_inv h
    obtain ⟨i1, -, h⟩ := bind_ok_inv h
    split at h
    · have hv := min64_val _ _ _ h
      by_cases h0 : v.val = 0
      · exact ⟨Or.inl h0, by omega⟩
      · exact ⟨Or.inr ⟨by omega, by omega⟩, by omega⟩
    · obtain rfl := ok_inj h
      exact ⟨Or.inl rfl, Nat.zero_le _⟩

theorem sendable_unsent_val (c : conn.Conn B E) (unsent mss v : U64)
    (h : output.Conn.sendable_unsent iR iM eR eM c unsent mss = ok v) :
    v.val = 0 ∨ (c.incarnation.send.next.val + v.val ≤ c.incarnation.send.una.val + min c.incarnation.send.window.val c.incarnation.congestion.cwnd.val ∧
      v.val ≤ mss.val) :=
  (sendable_unsent_bounds iR iM eR eM c unsent mss v h).1

#print axioms fits_bounds
#print axioms sendable_unsent_bounds

private theorem initial_window_segments_val (mss limit : U64)
    (run : congestion.initial_window_segments mss = ok limit) :
    limit.val = TcpProtoSpec.initialWindowSegments mss.val := by
  unfold congestion.initial_window_segments at run
  unfold TcpProtoSpec.initialWindowSegments
  split at run
  · rename_i large
    obtain rfl := ok_inj run
    have value : 2190 < mss.val := large
    rw [ite_eq_left value]
    rfl
  · rename_i small
    have value : ¬ 2190 < mss.val := small
    rw [ite_eq_right value]
    split at run
    · rename_i medium
      obtain rfl := ok_inj run
      have value : 1095 < mss.val := medium
      rw [ite_eq_left value]
      rfl
    · rename_i small
      obtain rfl := ok_inj run
      have value : ¬ 1095 < mss.val := small
      rw [ite_eq_right value]
      rfl

/-- The counted planner keeps the ordinary byte bound and caps text at the
previous send maximum when the initial segment count is exhausted outside Fast. -/
theorem sendable_counted_bounds (c : conn.Conn B E) (unsent mss v : U64)
    (h : output.Conn.sendable_counted iR iM eR eM c unsent mss = ok v) :
    ∃ t, output.Conn.sendable_unsent iR iM eR eM c unsent mss = ok t ∧ v.val ≤ t.val ∧
      (c.incarnation.congestion.recovery ≠ .Fast → c.incarnation.send.una.val = c.incarnation.send.iss.val + 1 →
        TcpProtoSpec.initialWindowSegments c.incarnation.congestion.mss.val ≤ c.incarnation.send_cold.iw_sent.val →
        v.val ≤ c.incarnation.send.max.val - c.incarnation.send.next.val) := by
  unfold output.Conn.sendable_counted at h
  obtain ⟨t, ht, h⟩ := bind_ok_inv h
  obtain ⟨⟨phase0, timeout⟩, hphase0, h⟩ := bind_ok_inv h
  have samePhase : phase0 = c.incarnation.congestion.recovery := by
    cases phase : c.incarnation.congestion.recovery <;> rw [phase] at hphase0 <;>
      exact (Prod.mk.inj (ok_inj hphase0)).1.symm
  obtain ⟨limit, hlimit, h⟩ := bind_ok_inv h
  obtain ⟨edge, hedge, h⟩ := bind_ok_inv h
  obtain ⟨fast, hfast, h⟩ := bind_ok_inv h
  rw [samePhase] at hfast
  have edgeVal := add_ok _ _ _ hedge
  -- The count is one segment after a lost SYN (RFC 5681 section 3.1), else
  -- the initial window's count; never more than the latter.
  have limitVal : limit.val ≤ TcpProtoSpec.initialWindowSegments c.incarnation.congestion.mss.val := by
    split at hlimit
    · obtain rfl := ok_inj hlimit
      have one : (1#u64).val = 1 := rfl
      unfold TcpProtoSpec.initialWindowSegments
      split_ifs <;> omega
    · exact (initial_window_segments_val _ _ hlimit).le
  have noFast (outside : c.incarnation.congestion.recovery ≠ .Fast) : fast = false := by
    cases phase : c.incarnation.congestion.recovery with
    | None => rw [phase] at hfast; exact (ok_inj hfast).symm
    | Fast => exact (outside phase).elim
    | Timeout => rw [phase] at hfast; exact (ok_inj hfast).symm
  refine ⟨t, ht, ?_⟩
  split at h
  · obtain ⟨room, hroom, h⟩ := bind_ok_inv h
    have hv := min64_val _ _ _ h
    obtain ⟨actual, actualRun, roomVal⟩ := ok_of_spec (sub0_spec c.incarnation.send.max c.incarnation.send.next)
    rw [hroom] at actualRun
    obtain rfl := ok_inj actualRun
    exact ⟨by omega, fun _ _ _ => by omega⟩
  · rename_i uncapped
    obtain rfl := ok_inj h
    refine ⟨Nat.le_refl _, fun outside edgeEq exhausted => ?_⟩
    have sameEdge : c.incarnation.send.una = edge := UScalar.eq_of_val_eq (by
      rw [edgeVal]
      exact edgeEq)
    have nativeCount : c.incarnation.send_cold.iw_sent >= limit := by
      change limit.val ≤ c.incarnation.send_cold.iw_sent.val
      omega
    have fastFalse := noFast outside
    exact (uncapped (by simp [sameEdge, fastFalse, nativeCount])).elim

/-- The text `sendable_counted` allows is at most the ordinary byte planner's text. -/
theorem sendable_counted_le (c : conn.Conn B E) (unsent mss v : U64)
    (h : output.Conn.sendable_counted iR iM eR eM c unsent mss = ok v) :
    ∃ t, output.Conn.sendable_unsent iR iM eR eM c unsent mss = ok t ∧ v.val ≤ t.val := by
  obtain ⟨t, run, bound, _⟩ := sendable_counted_bounds iR iM eR eM c unsent mss v h
  exact ⟨t, run, bound⟩

/-- An exhausted initial count cannot extend the sender's previous maximum
unless the actual source has entered Fast recovery. -/
theorem sendable_counted_initial_cap (c : conn.Conn B E) (unsent mss v : U64)
    (outside : c.incarnation.congestion.recovery ≠ .Fast)
    (edge : c.incarnation.send.una.val = c.incarnation.send.iss.val + 1)
    (exhausted : TcpProtoSpec.initialWindowSegments c.incarnation.congestion.mss.val ≤
      c.incarnation.send_cold.iw_sent.val)
    (run : output.Conn.sendable_counted iR iM eR eM c unsent mss = ok v) :
    v.val ≤ c.incarnation.send.max.val - c.incarnation.send.next.val := by
  obtain ⟨_, _, _, cap⟩ := sendable_counted_bounds iR iM eR eM c unsent mss v run
  exact cap outside edge exhausted

#print axioms sendable_counted_bounds
#print axioms sendable_counted_initial_cap

/-- The text `sendable_counted` allows: as `sendable_unsent_val`. -/
theorem sendable_counted_val (c : conn.Conn B E) (unsent mss v : U64)
    (h : output.Conn.sendable_counted iR iM eR eM c unsent mss = ok v) :
    v.val = 0 ∨ (c.incarnation.send.next.val + v.val ≤ c.incarnation.send.una.val + min c.incarnation.send.window.val c.incarnation.congestion.cwnd.val ∧
      v.val ≤ mss.val) := by
  obtain ⟨t, ht, hle⟩ := sendable_counted_le iR iM eR eM c unsent mss v h
  rcases sendable_unsent_val iR iM eR eM c unsent mss t ht with h0 | ⟨h1, h2⟩
  · left; omega
  · by_cases hv0 : v.val = 0
    · exact Or.inl hv0
    · exact Or.inr ⟨by omega, by omega⟩

/-- The text the `COLD_TX` planner asks for, counted or not: as
`sendable_unsent_val`. -/
theorem sendable_pick_val (c : conn.Conn B E) (counted : Bool) (unsent mss v : U64)
    (h : (if counted then output.Conn.sendable_counted iR iM eR eM c unsent mss
      else output.Conn.sendable_unsent iR iM eR eM c unsent mss) = ok v) :
    v.val = 0 ∨ (c.incarnation.send.next.val + v.val ≤ c.incarnation.send.una.val + min c.incarnation.send.window.val c.incarnation.congestion.cwnd.val ∧
      v.val ≤ mss.val) := by
  split at h
  · exact sendable_counted_val iR iM eR eM c unsent mss v h
  · exact sendable_unsent_val iR iM eR eM c unsent mss v h

/-- The text `sendable` allows: none, or what `fits` allows. -/
theorem sendable_val (c : conn.Conn B E) (v : U64) (h : output.Conn.sendable iR iM eR eM c = ok v) :
    v.val = 0 ∨ (c.incarnation.send.next.val + v.val ≤ c.incarnation.send.una.val + min c.incarnation.send.window.val c.incarnation.congestion.cwnd.val ∧
      v.val ≤ c.incarnation.agreed.send_mss.val) := by
  unfold output.Conn.sendable at h
  obtain ⟨u, -, h⟩ := bind_ok_inv h
  obtain ⟨dm, hdm, h⟩ := bind_ok_inv h
  have hdm_le := data_mss_le iR iM eR eM c dm hdm
  rcases sendable_counted_val iR iM eR eM c u dm v h with h0 | ⟨h1, h2⟩
  · exact Or.inl h0
  · exact Or.inr ⟨h1, le_trans h2 hdm_le⟩

/-- What a planned segment carries, by kind:

* at SND.NXT as the row resends from (`send.next`: new text, the SYN or
  SYN,ACK, the FIN, a retransmission after a timeout), no text, or text the
  send window, cwnd and one segment allow, or the one-octet probe of an
  expired persist timer (RFC 9293 section 3.8.6.1), or fresh Limited Transmit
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
      (c.incarnation.send.next.val + pl.text.val ≤ c.incarnation.send.una.val + min c.incarnation.send.window.val c.incarnation.congestion.cwnd.val ∧
        pl.text.val ≤ c.incarnation.agreed.send_mss.val) ∨
      (pl.text.val = 1 ∧ seq.reached c.timers.persist c.now = ok true) ∨
      LimitedTransmitPlan c pl)) ∨
  (pl.seq = c.incarnation.send.max ∧ pl.text.val = 0) ∨
  (c.incarnation.send.una.val ≤ pl.seq.val ∧ pl.text.val ≤ c.incarnation.send.max.val - pl.seq.val ∧
    pl.text.val ≤ c.incarnation.agreed.send_mss.val ∧
    (pl.seq = c.incarnation.send.una ∨ pl.seq.val + pl.text.val ≤ c.incarnation.send.max.val)) ∨
  (pl.seq.val + 1 = c.incarnation.send.next.val ∧ pl.text.val = 0 ∧ c.incarnation.send.max = c.incarnation.send.una ∧
    pl.flags = arrive.ACK)

theorem plan_limited_transmit_bounds (c : conn.Conn B E) (u : U64) (pl : output.Plan)
    (h : output.Conn.plan_limited_transmit iR iM eR eM c u = ok (some pl)) :
    LimitedTransmitPlan c pl ∧ pl.seq = c.incarnation.send.next ∧ pl.text.val ≤ u.val := by
  unfold output.Conn.plan_limited_transmit at h
  obtain ⟨flight, hflight, h⟩ := bind_ok_inv h
  obtain ⟨f, hf, hfv⟩ := ok_of_spec (sub0_spec c.incarnation.send.max c.incarnation.send.una)
  have hfv' : flight.val = c.incarnation.send.max.val - c.incarnation.send.una.val := by
    rw [ok_inj (hflight.symm.trans hf)]
    exact hfv
  split at h
  · simp at h
  · rename_i hunavailable
    have hgates : c.incarnation.send_cold.limited_credit ≠ 0#u8 ∧ c.ecn.timer_hold = false ∧
        c.incarnation.send.next.val = c.incarnation.send.max.val ∧ c.incarnation.congestion.cwnd.val ≤ flight.val := by
      simpa [Bool.or_eq_true, not_or, not_lt, and_assoc] using hunavailable
    obtain ⟨mss, hmss, h⟩ := bind_ok_inv h
    obtain ⟨avail, havail, h⟩ := bind_ok_inv h
    obtain ⟨room, -, h⟩ := bind_ok_inv h
    obtain ⟨text, htext, h⟩ := bind_ok_inv h
    obtain ⟨bonus, hbonus, h⟩ := bind_ok_inv h
    simp only [lift, bind_ok] at h
    obtain ⟨limit, hlimit, h⟩ := bind_ok_inv h
    obtain ⟨left, hleft, h⟩ := bind_ok_inv h
    split at h
    · simp at h
    · rename_i hsize
      have hsizes : text ≠ 0#u64 ∧ text.val ≤ left.val := by
        simpa [Bool.or_eq_true, not_or, not_lt] using hsize
      obtain rfl := Option.some.inj (ok_inj h)
      have hpositive : 0 < text.val := by
        apply Nat.pos_of_ne_zero
        intro hz
        exact hsizes.1 (UScalar.eq_of_val_eq hz)
      have hmss' := data_mss_cold_le iR iM eR eM c mss hmss
      have havail' := min64_val _ _ _ havail
      have htext' := min64_val _ _ _ htext
      have hlimit' := min64_val _ _ _ hlimit
      have hbonus' := mul_ok _ _ _ hbonus
      have htwo : (2#u64 : U64).val = 2 := rfl
      rw [htwo] at hbonus'
      rw [core.num.U64.saturating_add_val_eq] at hlimit'
      obtain ⟨capacity, hcapacity, hcapacityVal⟩ := ok_of_spec (sub0_spec limit flight)
      have hleft' : left.val = limit.val - flight.val := by
        rw [ok_inj (hleft.symm.trans hcapacity)]
        exact hcapacityVal
      obtain ⟨credit, unheld, nextVal, cwnd⟩ := hgates
      have next : c.incarnation.send.next = c.incarnation.send.max := UScalar.eq_of_val_eq nextVal
      refine ⟨⟨next, credit, unheld, hfv' ▸ cwnd, hpositive, by dsimp only; omega, ?_, ?_, rfl⟩,
        rfl, by dsimp only; omega⟩
      · dsimp only
        omega
      · dsimp only
        omega

theorem plan_limited_transmit_ok (c : conn.Conn B E) (u : U64) (pl : output.Plan)
    (h : output.Conn.plan_limited_transmit iR iM eR eM c u = ok (some pl)) :
    PlanOk c pl ∧ pl.seq = c.incarnation.send.next ∧
      pl.flags = arrive.ACK ||| arrive.PSH ∧ pl.text.val ≤ u.val := by
  obtain ⟨bounds, seqAtNext, length⟩ := plan_limited_transmit_bounds iR iM eR eM c u pl h
  have flags : pl.flags = arrive.ACK ||| arrive.PSH := by
    obtain ⟨_, _, _, _, _, _, _, _, flags⟩ := bounds
    exact flags
  exact ⟨Or.inl ⟨seqAtNext, Or.inr (Or.inr (Or.inr bounds))⟩, seqAtNext, flags, length⟩

private theorem plan_ack_fields (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_ack iR iM eR eM c = ok (some pl)) :
    pl.seq = c.incarnation.send.max ∧ pl.text.val = 0 := by
  unfold output.Conn.plan_ack at h
  obtain ⟨b, -, h⟩ := bind_ok_inv h
  split at h
  · obtain rfl := Option.some.inj (ok_inj h)
    exact ⟨rfl, rfl⟩
  · simp at h

theorem plan_ack_ok (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_ack iR iM eR eM c = ok (some pl)) : PlanOk c pl :=
  Or.inr (Or.inl (plan_ack_fields iR iM eR eM c pl h))

theorem max64_val (a b v : U64) (h : seq.max64 a b = ok v) : v.val = max a.val b.val := by
  unfold seq.max64 at h
  split at h
  · rename_i hlt
    have : a.val < b.val := hlt
    rw [← ok_inj h]; omega
  · rename_i hge
    have : ¬ a.val < b.val := hge
    rw [← ok_inj h]; omega

theorem first_hole_loop_bounds (rows : Slice assemble.Run) (len : Usize) (max : U64) :
    ∀ (n : Nat) (cur : U64) (i : Usize) (hs he : U64),
      len.val - i.val ≤ n → cur.val ≤ max.val →
      assemble.first_hole_loop rows len max cur i = ok (hs, he) →
      cur.val ≤ hs.val ∧ he.val ≤ max.val := by
  intro n
  induction n with
  | zero =>
    intro cur i hs he hn hcm h
    unfold assemble.first_hole_loop at h
    have hge : ¬ i < len := by scalar_tac
    simp only [hge, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
    exact ⟨le_refl _, le_refl _⟩
  | succ k ih =>
    intro cur i hs he hn hcm h
    unfold assemble.first_hole_loop at h
    split at h
    · rename_i hlt
      obtain ⟨run, -, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
        have hi2v := add_ok _ _ _ hi2
        exact ih cur i2 hs he (by scalar_tac) hcm h
      · rename_i hgt1
        split at h
        · obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
          have hi1v := min64_val _ _ _ hi1
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
          exact ⟨le_refl _, by omega⟩
        · split at h
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
            exact ⟨hcm, le_refl _⟩
          · rename_i hltm
            obtain ⟨i3, hi3, h⟩ := bind_ok_inv h
            have hi3v := add_ok _ _ _ hi3
            obtain ⟨a, b⟩ := ih run.end i3 hs he (by scalar_tac) (by scalar_tac) h
            exact ⟨by scalar_tac, b⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
      exact ⟨le_refl _, le_refl _⟩

/-- The hole `first_hole` finds in the rows starts at or after `fr`, and
when it holds a position it ends at or before `max`. -/
theorem first_hole_bounds (rows : Slice assemble.Run) (len : Usize) (fr max hs he : U64)
    (h : assemble.first_hole rows len fr max = ok (hs, he)) :
    fr.val ≤ hs.val ∧ (hs.val < he.val → he.val ≤ max.val) := by
  unfold assemble.first_hole at h
  split at h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
    exact ⟨le_refl _, fun hlt => absurd hlt (Nat.lt_irrefl _)⟩
  · rename_i hlt
    obtain ⟨a, b⟩ := first_hole_loop_bounds rows len max len.val fr 0#usize hs he (by omega)
      (by scalar_tac) h
    exact ⟨a, fun _ => b⟩

/-- `plan_again` plans the segment it is given. -/
theorem plan_again_fields (c : conn.Conn B E) (start text : U64) (pl : output.Plan)
    (h : output.Conn.plan_again iR iM eR eM c start text = ok pl) :
    pl.seq = start ∧ pl.text = text := by
  unfold output.Conn.plan_again at h
  obtain ⟨fin, -, h⟩ := bind_ok_inv h
  obtain ⟨fl, -, h⟩ := bind_ok_inv h
  split at h
  · obtain ⟨fl1, -, h⟩ := bind_ok_inv h
    rw [← ok_inj h]; exact ⟨rfl, rfl⟩
  · rw [← ok_inj h]; exact ⟨rfl, rfl⟩

/-- A fast retransmit, or a partial acknowledgment's (`plan_first`, RFC
5681 section 3.2 step 3, RFC 6582 section 3.2 step 3): from SND.UNA or
past it, no more than is outstanding and one segment. -/
theorem plan_first_ok (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_first iR iM eR eM c = ok (some pl)) :
    c.incarnation.send.una.val ≤ pl.seq.val ∧ pl.text.val ≤ c.incarnation.send.max.val - pl.seq.val ∧
      pl.text.val ≤ c.incarnation.agreed.send_mss.val ∧
      (pl.seq = c.incarnation.send.una ∨ pl.seq.val + pl.text.val ≤ c.incarnation.send.max.val) := by
  unfold output.Conn.plan_first at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨d0, hd0, h⟩ := bind_ok_inv h
  split at h
  · -- The zero-window probe: one octet at SND.UNA, inside the flight.
    rename_i hc
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain rfl := Option.some.inj (ok_inj h)
    have hd_le := data_mss_le iR iM eR eM _ d0 hd0
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨_, _⟩, hum⟩, _⟩, _⟩, hdpos⟩ := hc
    have hd1 : 0 < d0.val := hdpos
    have hum' : c.incarnation.send.una.val < c.incarnation.send.max.val := hum
    have hsm : d0.val ≤ c.incarnation.agreed.send_mss.val := hd_le
    refine ⟨Nat.le_refl _, ?_, ?_, Or.inl rfl⟩ <;> simp <;> omega
  obtain ⟨i, hi, h⟩ := bind_ok_inv h
  have hiv := min64_val _ _ _ hi
  obtain ⟨fr, hfr, h⟩ := bind_ok_inv h
  have hfrv := max64_val _ _ _ hfr
  obtain ⟨⟨hs, he⟩, hfh, h⟩ := bind_ok_inv h
  unfold assemble.Runs.first_hole at hfh
  obtain ⟨rows, -, hfh⟩ := bind_ok_inv hfh
  obtain ⟨h1, h2⟩ := first_hole_bounds _ _ _ _ _ _ hfh
  simp only [uncurry_apply_pair] at h
  obtain ⟨⟨start, avail⟩, hsa, h⟩ := bind_ok_inv h
  have hsab : c.incarnation.send.una.val ≤ start.val ∧ avail.val ≤ c.incarnation.send.max.val - start.val ∧
      (start = c.incarnation.send.una ∨ start.val + avail.val ≤ c.incarnation.send.max.val) := by
    split at hsa
    · rename_i hc
      have hlt' : hs.val < he.val := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.2
      have hmax := h2 hlt'
      simp only [lift, bind_ok] at hsa
      obtain ⟨_, _, hsa⟩ := bind_ok_inv hsa
      obtain ⟨_, _, hsa⟩ := bind_ok_inv hsa
      obtain ⟨i3, hi3, hsa⟩ := bind_ok_inv hsa
      obtain ⟨_, hi3v⟩ := sub_ok _ _ _ hi3
      obtain ⟨i4, hi4, hsa⟩ := bind_ok_inv hsa
      have hi4v := min64_val _ _ _ hi4
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hsa)
      exact ⟨by omega, by omega, Or.inr (by omega)⟩
    · obtain ⟨i1, hi1, hsa⟩ := bind_ok_inv hsa
      obtain ⟨i1', hi1', hi1v⟩ := ok_of_spec (sub0_spec c.incarnation.send.max c.incarnation.send.una)
      rw [hi1] at hi1'; obtain rfl := ok_inj hi1'
      simp only [lift, bind_ok] at hsa
      obtain ⟨i3, hi3, hsa⟩ := bind_ok_inv hsa
      have hi3v := min64_val _ _ _ hi3
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hsa)
      exact ⟨le_refl _, by omega, Or.inl rfl⟩
  simp only [uncurry_apply_pair] at h
  simp only [lift, bind_ok] at h
  obtain ⟨room, -, h⟩ := bind_ok_inv h
  obtain ⟨dm, hdm, h⟩ := bind_ok_inv h
  have hdm_le := data_mss_le iR iM eR eM c dm hdm
  obtain ⟨t0, ht0, h⟩ := bind_ok_inv h
  have ht0v := min64_val _ _ _ ht0
  obtain ⟨t, ht, h⟩ := bind_ok_inv h
  have htv := min64_val _ _ _ ht
  obtain ⟨p, hp, h⟩ := bind_ok_inv h
  split at h
  · cases ok_inj h
  · have hpeq := Option.some.inj (ok_inj h); subst hpeq
    obtain ⟨e1, e2⟩ := plan_again_fields iR iM eR eM _ _ _ _ hp
    rw [e1, e2]
    exact ⟨hsab.1, by omega, by omega, hsab.2.2.imp id (fun hle => by omega)⟩

/-- Whether our FIN has been sent (`Fin::Sent`); `plan_ecn_hold` puts FIN
only on a FIN already sent (RFC 3168 section 6.1.2: no new packet under the
ECN timer hold). -/
def finSent (c : conn.Conn B E) : Bool :=
  match c.incarnation.send.fin with
  | conn.Fin.Sent _ => true
  | _ => false

/-- `plan_ecn_hold` with its `Fin` match folded into `finSent` (the
translation rebuilds `self` with the same `fin`). -/
theorem plan_ecn_hold_eq (self : conn.Conn B E) (unsent : U64) :
    output.Conn.plan_ecn_hold iR iM eR eM self unsent = (do
    let mss ←
      output.Conn.data_mss_cold iR
        iM eR
        eM self
    let ts_room ←
      output.Conn.ts_byte_room iR
        iM eR
        eM self
    let retransmit_room ←
      seq.sub0 self.incarnation.send.max self.incarnation.send.next
    if (((retransmit_room > 0#u64) && (unsent > 0#u64)) && (mss > 0#u64)) &&
      (ts_room > 0#u64)
    then
      let i ←
        output.Conn.sendable_unsent iR
          iM eR
          eM
          self unsent mss
      let i1 ← seq.min64 i retransmit_room
      let text ← seq.min64 i1 ts_room
      if text > 0#u64
      then
        let b ←
          output.Conn.fin_goes iR
            iM eR
            eM
            self text unsent
        let flags ← lift (arrive.ACK ||| arrive.PSH)
        if (finSent self) && b
        then
          let flags1 ← lift (flags ||| arrive.FIN)
          ok (output.Planned.Segment
            { seq := self.incarnation.send.next, text, flags := flags1 })
        else
          ok (output.Planned.Segment
            { seq := self.incarnation.send.next, text, flags })
      else
        let b ←
          output.Conn.fin_goes iR
            iM eR
            eM
            self 0#u64 unsent
        if (finSent self) && b
        then
          let i2 ← lift (arrive.ACK ||| arrive.FIN)
          ok (output.Planned.Segment
            { seq := self.incarnation.send.next, text := 0#u64, flags := i2 })
        else
          let b1 ← seq.reached self.incarnation.timers.persist self.now
          if (((((self.incarnation.send.window = 0#u64) && b1) &&
            (self.incarnation.send.max = self.incarnation.send.una)) && (unsent >
            0#u64)) && (mss > 0#u64)) && (ts_room > 0#u64)
          then
            let i2 ←
              output.Conn.fits iR
                iM eR
                eM
                self unsent mss
            let fits ← seq.min64 i2 ts_room
            let i3 ← lift (arrive.ACK ||| arrive.PSH)
            if fits > 0#u64
            then
              ok (output.Planned.Segment
                { seq := self.incarnation.send.next, text := fits, flags := i3 })
            else
              ok (output.Planned.Segment
                { seq := self.incarnation.send.next, text := 1#u64, flags := i3 })
          else
            let b2 ←
              match self.incarnation.keep_alive_owed with
              | conn.KeepAlive.No => ok false
              | conn.KeepAlive.Owed => ok true
            if (b2 && (self.incarnation.send.max = self.incarnation.send.una)) &&
              (¬ self.incarnation.ack_owed)
            then
              let i2 ← self.incarnation.send.next - 1#u64
              ok (output.Planned.Segment
                { seq := i2, text := 0#u64, flags := arrive.ACK })
            else
              let o ←
                output.Conn.plan_ack iR
                  iM eR
                  eM
                  self
              match o with
              | none =>
                if unsent > 0#u64
                then ok output.Planned.Held
                else ok output.Planned.Nothing
              | some p => ok (output.Planned.Segment p)
    else
      let b ←
        output.Conn.fin_goes iR
          iM eR
          eM
          self 0#u64 unsent
      if (finSent self) && b
      then
        let i ← lift (arrive.ACK ||| arrive.FIN)
        ok (output.Planned.Segment
          { seq := self.incarnation.send.next, text := 0#u64, flags := i })
      else
        let b1 ← seq.reached self.incarnation.timers.persist self.now
        if (((((self.incarnation.send.window = 0#u64) && b1) &&
          (self.incarnation.send.max = self.incarnation.send.una)) && (unsent >
          0#u64)) && (mss > 0#u64)) && (ts_room > 0#u64)
        then
          let i ←
            output.Conn.fits iR
              iM eR
              eM
              self unsent mss
          let fits ← seq.min64 i ts_room
          let i1 ← lift (arrive.ACK ||| arrive.PSH)
          if fits > 0#u64
          then
            ok (output.Planned.Segment
              { seq := self.incarnation.send.next, text := fits, flags := i1 })
          else
            ok (output.Planned.Segment
              { seq := self.incarnation.send.next, text := 1#u64, flags := i1 })
        else
          let b2 ←
            match self.incarnation.keep_alive_owed with
            | conn.KeepAlive.No => ok false
            | conn.KeepAlive.Owed => ok true
          if (b2 && (self.incarnation.send.max = self.incarnation.send.una)) &&
            (¬ self.incarnation.ack_owed)
          then
            let i ← self.incarnation.send.next - 1#u64
            ok (output.Planned.Segment
              { seq := i, text := 0#u64, flags := arrive.ACK })
          else
            let o ←
              output.Conn.plan_ack iR
                iM eR
                eM
                self
            match o with
            | none =>
              if unsent > 0#u64
              then ok output.Planned.Held
              else ok output.Planned.Nothing
            | some p => ok (output.Planned.Segment p)) := by
  unfold output.Conn.plan_ecn_hold
  have e : ∀ f, self.incarnation.send.fin = f →
      ({ self with incarnation := { self.incarnation with
          send := { self.incarnation.send with fin := f } } } : conn.Conn B E) = self := by
    intro f h; subst h; rfl
  cases hf : self.incarnation.send.fin <;> simp only [finSent, hf, bind_ok, bind_tc_ok, uncurry_apply_pair, e _ hf]

theorem plan_ecn_hold_ok (c : conn.Conn B E) (u : U64) (pl : output.Plan)
    (h : output.Conn.plan_ecn_hold iR iM eR eM c u = ok (.Segment pl)) : PlanOk c pl := by
  rw [TcpLayerSegmentOut.plan_ecn_hold_eq] at h
  obtain ⟨mss, hmss, h⟩ := bind_ok_inv h
  have hmss_le := data_mss_cold_le iR iM eR eM c mss hmss
  obtain ⟨ts_room, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  have handle_fin_tail :
      (do
        let b ← output.Conn.fin_goes iR iM eR eM c 0#u64 u
        if (finSent c && b) = true then
          let i ← lift (arrive.ACK ||| arrive.FIN)
          ok (output.Planned.Segment { seq := c.incarnation.send.next, text := 0#u64, flags := i })
        else
          let b1 ← seq.reached c.timers.persist c.now
          if (((((decide (c.incarnation.send.window = 0#u64) && b1) &&
              decide (c.incarnation.send.max = c.incarnation.send.una)) && decide (u > 0#u64)) &&
              decide (mss > 0#u64)) && decide (ts_room > 0#u64)) = true then
            let i ← output.Conn.fits iR iM eR eM c u mss
            let fits ← seq.min64 i ts_room
            let i1 ← lift (arrive.ACK ||| arrive.PSH)
            if fits > 0#u64 then
              ok (output.Planned.Segment { seq := c.incarnation.send.next, text := fits, flags := i1 })
            else
              ok (output.Planned.Segment { seq := c.incarnation.send.next, text := 1#u64, flags := i1 })
          else
            let b2 ← match c.incarnation.keep_alive_owed with
              | conn.KeepAlive.No => ok false
              | conn.KeepAlive.Owed => ok true
            if ((b2 && decide (c.incarnation.send.max = c.incarnation.send.una)) && (¬ c.ack_owed)) = true then
              let i ← c.incarnation.send.next - 1#u64
              ok (output.Planned.Segment { seq := i, text := 0#u64, flags := arrive.ACK })
            else
              let o ← output.Conn.plan_ack iR iM eR eM c
              match o with
              | none => if u > 0#u64 then ok output.Planned.Held else ok output.Planned.Nothing
              | some p => ok (output.Planned.Segment p)) = ok (.Segment pl) → PlanOk c pl := by
    intro ht
    obtain ⟨_, -, ht⟩ := bind_ok_inv ht
    split at ht
    · obtain ⟨_, -, ht⟩ := bind_ok_inv ht
      have e := ok_inj ht; simp only [output.Planned.Segment.injEq] at e; subst e
      exact Or.inl ⟨rfl, Or.inl rfl⟩
    · obtain ⟨b1, hb1, ht⟩ := bind_ok_inv ht
      split at ht
      · rename_i hc
        obtain ⟨i, hi, ht⟩ := bind_ok_inv ht
        obtain ⟨f, hf, ht⟩ := bind_ok_inv ht
        have hfv := min64_val _ _ _ hf
        obtain ⟨_, -, ht⟩ := bind_ok_inv ht
        have hbt : b1 = true := by simp only [Bool.and_eq_true] at hc; exact hc.1.1.1.1.2
        split at ht
        · have e := ok_inj ht; simp only [output.Planned.Segment.injEq] at e; subst e
          rcases fits_val iR iM eR eM _ _ _ _ hi with h1 | h0
          · have hfm := fits_mss iR iM eR eM _ _ _ _ hi
            exact Or.inl ⟨rfl, Or.inr (Or.inl ⟨by dsimp only; omega, by dsimp only; omega⟩)⟩
          · exact Or.inl ⟨rfl, Or.inl (by dsimp only; omega)⟩
        · have e := ok_inj ht; simp only [output.Planned.Segment.injEq] at e; subst e
          exact Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl ⟨by simp, by rw [hb1, hbt]⟩))⟩
      · obtain ⟨b2, -, ht⟩ := bind_ok_inv ht
        split at ht
        · rename_i hc2
          obtain ⟨i, hi, ht⟩ := bind_ok_inv ht
          have e := ok_inj ht; simp only [output.Planned.Segment.injEq] at e; subst e
          obtain ⟨h1, h2⟩ := sub_ok _ _ _ hi
          have one : (1#u64 : U64).val = 1 := rfl
          have hmu : c.incarnation.send.max = c.incarnation.send.una := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2; exact hc2.1.2
          refine Or.inr (Or.inr (Or.inr ⟨?_, rfl, hmu, rfl⟩))
          simp only; omega
        · obtain ⟨o, ho, ht⟩ := bind_ok_inv ht
          split at ht
          · split at ht <;> simp at ht
          · rename_i p
            have e := ok_inj ht; simp only [output.Planned.Segment.injEq] at e; subst e
            exact plan_ack_ok iR iM eR eM _ _ ho
  split at h
  · obtain ⟨i, hi, h⟩ := bind_ok_inv h
    have hiv := sendable_unsent_val iR iM eR eM c u mss i hi
    obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
    have hi1v := min64_val _ _ _ hi1
    obtain ⟨text, htext, h⟩ := bind_ok_inv h
    have htv := min64_val _ _ _ htext
    split at h
    · obtain ⟨fin, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨_, -, h⟩ := bind_ok_inv h
        have e := ok_inj h; simp only [output.Planned.Segment.injEq] at e; subst e
        rcases hiv with h0 | ⟨h1, h2⟩
        · exact Or.inl ⟨rfl, Or.inl (by dsimp only; omega)⟩
        · exact Or.inl ⟨rfl, Or.inr (Or.inl ⟨by dsimp only; omega, by dsimp only; omega⟩)⟩
      · have e := ok_inj h; simp only [output.Planned.Segment.injEq] at e; subst e
        rcases hiv with h0 | ⟨h1, h2⟩
        · exact Or.inl ⟨rfl, Or.inl (by dsimp only; omega)⟩
        · exact Or.inl ⟨rfl, Or.inr (Or.inl ⟨by dsimp only; omega, by dsimp only; omega⟩)⟩
    · exact handle_fin_tail h
  · exact handle_fin_tail h

/-- What `plan` chooses is one of `PlanOk`'s kinds. When the lost segments
of the scoreboard are owed (`Resend::Lost`), the segment may be the lost
one `plan_lost` gives (RFC 6675 section 4, `NextSeg` rule 1); it is a
retransmission of text sent before, `PlanOk`'s third kind, on a scoreboard
that is `Apart` with every run ending at or before the highest position
sent, under the storage law `PoolProofs.Lawful` for the scoreboard's
storage (`hlost`, which is asked for in no other state). -/
theorem plan_ok (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan iR iM eR eM c = ok (.Segment pl))
    (hlost : c.incarnation.resend = conn.Resend.Lost →
      ∃ lw : PoolProofs.Lawful eR eM,
        TcpProtoSpec.SackRecovery.Apart board⟦lw.view c.sacked.rows, c.sacked.len⟧ ∧
        ∀ r ∈ board⟦lw.view c.sacked.rows, c.sacked.len⟧, r.2 ≤ c.incarnation.send.max.val) :
    PlanOk c pl := by
  have son : ∀ o, output.segment_or_nothing o = ok (.Segment pl) → o = some pl := by
    intro o ho
    unfold output.segment_or_nothing at ho
    split at ho
    · simp at ho
    · have := ok_inj ho; simp only [output.Planned.Segment.injEq] at this; rw [this]
  have syn : ∀ f, output.Conn.plan_syn iR iM eR eM c f = ok (some pl) → PlanOk c pl := by
    intro f hs
    unfold output.Conn.plan_syn at hs
    split at hs
    · rename_i he; obtain rfl := Option.some.inj (ok_inj hs); exact Or.inl ⟨he.symm, Or.inl rfl⟩
    · exact plan_ack_ok iR iM eR eM c pl hs
  have body : ∀ (c' : conn.Conn B E) (u : U64),
      PlanOk c' pl → PlanOk c pl → True := fun _ _ _ _ => trivial
  have _ := body
  have handle_main : ∀ (c' : conn.Conn B E) (u mss : U64),
      c'.incarnation.send.next = c.incarnation.send.next → c'.incarnation.send.una = c.incarnation.send.una → c'.incarnation.send.max = c.incarnation.send.max →
      c'.incarnation.send.window = c.incarnation.send.window → c'.incarnation.congestion.cwnd = c.incarnation.congestion.cwnd →
      c'.incarnation.agreed.send_mss = c.incarnation.agreed.send_mss →
      mss.val ≤ c.incarnation.agreed.send_mss.val → c'.timers.persist = c.timers.persist →
      c'.now = c.now →
      (do
        let text ← if u > 0#u64 then output.Conn.sendable_unsent iR iM eR eM c' u mss else ok 0#u64
        let fin ← output.Conn.fin_goes iR iM eR eM c' text u
        if (text > 0#u64) || fin then
          let flags ← if text > 0#u64 then ok (arrive.ACK ||| arrive.PSH) else ok arrive.ACK
          if fin then
            let flags1 ← lift (flags ||| arrive.FIN)
            ok (output.Planned.Segment { seq := c.incarnation.send.next, text, flags := flags1 })
          else
            ok (output.Planned.Segment { seq := c.incarnation.send.next, text, flags })
        else
          let b3 ← seq.reached c.timers.persist c.now
          if b3 && (u > 0#u64) then
            let fits ← output.Conn.fits iR iM eR eM c' u mss
            let i1 ← lift (arrive.ACK ||| arrive.PSH)
            if fits > 0#u64 then
              ok (output.Planned.Segment { seq := c.incarnation.send.next, text := fits, flags := i1 })
            else
              ok (output.Planned.Segment { seq := c.incarnation.send.next, text := 1#u64, flags := i1 })
          else
            let b4 ← match c'.incarnation.keep_alive_owed with
              | conn.KeepAlive.No => ok false
              | conn.KeepAlive.Owed => ok true
            if (b4 && (c.incarnation.send.max = c.incarnation.send.una)) && (¬ c.ack_owed) then
              let i1 ← c.incarnation.send.next - 1#u64
              ok (output.Planned.Segment { seq := i1, text := 0#u64, flags := arrive.ACK })
            else
              let o ← output.Conn.plan_ack iR iM eR eM c'
              match o with
              | none => if u > 0#u64 then ok output.Planned.Held else ok output.Planned.Nothing
              | some p => ok (output.Planned.Segment p)) = ok (.Segment pl) → PlanOk c pl := by
    intro c' u mss hnx huna hmx hwin hcw hmss_eq hmss hper hnow hs
    obtain ⟨t, ht, hs⟩ := bind_ok_inv hs
    have htv : t.val = 0 ∨ (c.incarnation.send.next.val + t.val ≤
        c.incarnation.send.una.val + min c.incarnation.send.window.val c.incarnation.congestion.cwnd.val ∧
        t.val ≤ c.incarnation.agreed.send_mss.val) := by
      split at ht
      · rcases sendable_unsent_val iR iM eR eM c' u mss t ht with h0 | ⟨h1, h2⟩
        · exact Or.inl h0
        · rw [hnx, huna, hwin, hcw] at h1; exact Or.inr ⟨h1, le_trans h2 hmss⟩
      · left; rw [← ok_inj ht]; rfl
    obtain ⟨fin, -, hs⟩ := bind_ok_inv hs
    split at hs
    · obtain ⟨fl, -, hs⟩ := bind_ok_inv hs
      split at hs
      · obtain ⟨_, -, hs⟩ := bind_ok_inv hs
        have e := ok_inj hs; simp only [output.Planned.Segment.injEq] at e; subst e
        rcases htv with h0 | h1
        · exact Or.inl ⟨rfl, Or.inl h0⟩
        · exact Or.inl ⟨rfl, Or.inr (Or.inl h1)⟩
      · have e := ok_inj hs; simp only [output.Planned.Segment.injEq] at e; subst e
        rcases htv with h0 | h1
        · exact Or.inl ⟨rfl, Or.inl h0⟩
        · exact Or.inl ⟨rfl, Or.inr (Or.inl h1)⟩
    · obtain ⟨b, hb, hs⟩ := bind_ok_inv hs
      split at hs
      · rename_i hc
        obtain ⟨f, hf, hs⟩ := bind_ok_inv hs
        obtain ⟨_, -, hs⟩ := bind_ok_inv hs
        have hbt : b = true := by simp only [Bool.and_eq_true] at hc; exact hc.1
        split at hs
        · have e := ok_inj hs; simp only [output.Planned.Segment.injEq] at e; subst e
          rcases fits_val iR iM eR eM c' u mss f hf with h1 | h0
          · have hm := fits_mss iR iM eR eM c' u mss f hf
            rw [hnx, huna, hwin, hcw] at h1
            exact Or.inl ⟨rfl, Or.inr (Or.inl ⟨h1, le_trans hm hmss⟩)⟩
          · exact Or.inl ⟨rfl, Or.inl h0⟩
        · have e := ok_inj hs; simp only [output.Planned.Segment.injEq] at e; subst e
          exact Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl ⟨by simp, by rw [hb, hbt]⟩))⟩
      · obtain ⟨b2, -, hs⟩ := bind_ok_inv hs
        split at hs
        · rename_i hc2
          obtain ⟨i, hi, hs⟩ := bind_ok_inv hs
          have e := ok_inj hs; simp only [output.Planned.Segment.injEq] at e; subst e
          obtain ⟨h1, h2⟩ := sub_ok _ _ _ hi
          have one : (1#u64 : U64).val = 1 := rfl
          have hmu : c.incarnation.send.max = c.incarnation.send.una := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2; exact hc2.1.2
          refine Or.inr (Or.inr (Or.inr ⟨?_, rfl, hmu, rfl⟩))
          simp only; omega
        · obtain ⟨o, ho, hs⟩ := bind_ok_inv hs
          split at hs
          · split at hs <;> simp at hs
          · rename_i p
            have e := ok_inj hs; simp only [output.Planned.Segment.injEq] at e; subst e
            obtain ⟨seq, text⟩ := plan_ack_fields iR iM eR eM c' p ho
            exact Or.inr (Or.inl ⟨seq.trans hmx, text⟩)
  have ite_ok : ∀ {α : Type} {P : Prop} {p : Prop} [Decidable p] {a b : Result α} {r : α},
      (if p then a else b) = ok r → (a = ok r → P) → (b = ok r → P) → P := by
    intro α P p _ a b r h ha hb
    split at h
    · exact ha h
    · exact hb h
  have handle_tx : ∀ (c' : conn.Conn B E) (u : U64) (counted : Bool),
      c' = c → output.Conn.plan_new_tx iR iM eR eM c' u counted = ok (.Segment pl) → PlanOk c pl := by
    intro c' u counted hceq hs
    rcases hceq with rfl
    unfold output.Conn.plan_new_tx at hs
    apply ite_ok hs
    · intro hs; exact plan_ecn_hold_ok iR iM eR eM _ _ _ hs
    · intro hs
      obtain ⟨mss, hmss, hs⟩ := bind_ok_inv hs
      have hmss_le := data_mss_cold_le iR iM eR eM c' mss hmss
      obtain ⟨ts_room, -, hs⟩ := bind_ok_inv hs
      obtain ⟨⟨r, in_fast⟩, hr, hs⟩ := bind_ok_inv hs
      have hr_eq : r = c'.incarnation.congestion.recovery := by
        cases hx : c'.incarnation.congestion.recovery <;> rw [hx] at hr <;> exact (Prod.mk.inj (ok_inj hr)).1.symm
      subst hr_eq
      simp only [uncurry_apply_pair] at hs
      obtain ⟨hold, -, hs⟩ := bind_ok_inv hs
      have handle_tail : ∀ (c1 : conn.Conn B E),
          c1.incarnation.send = c'.incarnation.send → c1.incarnation.congestion.cwnd = c'.incarnation.congestion.cwnd →
          c1.incarnation.agreed = c'.incarnation.agreed → c1.timers.persist = c'.timers.persist →
          c1.now = c'.now →
          (do
            let b ← seq.reached c'.timers.persist c'.now
            if ((((((¬ (in_fast && hold)) && b) &&
                (c'.incarnation.send.max = c'.incarnation.send.una)) &&
                (u > 0#u64)) && (mss > 0#u64)) && (ts_room > 0#u64)) then
              let i0 ← output.Conn.fits iR iM eR eM c1 u mss
              let fits ← seq.min64 i0 ts_room
              let i ← lift (arrive.ACK ||| arrive.PSH)
              if fits > 0#u64 then
                ok (output.Planned.Segment { seq := c1.incarnation.send.next, text := fits, flags := i })
              else
                ok (output.Planned.Segment { seq := c1.incarnation.send.next, text := 1#u64, flags := i })
            else
              let b1 ← match c'.incarnation.keep_alive_owed with
                | conn.KeepAlive.No => ok false
                | conn.KeepAlive.Owed => ok true
              if (b1 && (c1.incarnation.send.max = c1.incarnation.send.una)) && (¬ c1.ack_owed) then
                let i ← c1.incarnation.send.next - 1#u64
                ok (output.Planned.Segment { seq := i, text := 0#u64, flags := arrive.ACK })
              else
                let o ← output.Conn.plan_ack iR iM eR eM c1
                match o with
                | none => if u > 0#u64 then ok output.Planned.Held else ok output.Planned.Nothing
                | some p => ok (output.Planned.Segment p)) = ok (.Segment pl) → PlanOk c' pl := by
        intro c1 hs1 hcw1 ha1 hp1 hn1 ht
        obtain ⟨b, hb, ht⟩ := bind_ok_inv ht
        split at ht
        · rename_i hc
          obtain ⟨i0, hi0, ht⟩ := bind_ok_inv ht
          obtain ⟨f, hf, ht⟩ := bind_ok_inv ht
          have hfv := min64_val _ _ _ hf
          obtain ⟨_, -, ht⟩ := bind_ok_inv ht
          have hbt : b = true := by simp only [Bool.and_eq_true] at hc; exact hc.1.1.1.1.2
          split at ht
          · have e := ok_inj ht; simp only [output.Planned.Segment.injEq] at e; subst e
            rcases fits_val iR iM eR eM c1 u mss i0 hi0 with h1 | h0
            · have hm := fits_mss iR iM eR eM c1 u mss i0 hi0
              rw [hs1, hcw1] at h1
              exact Or.inl ⟨by rw [hs1], Or.inr (Or.inl ⟨by dsimp only; omega, by dsimp only; omega⟩)⟩
            · exact Or.inl ⟨by rw [hs1], Or.inl (by dsimp only; omega)⟩
          · have e := ok_inj ht; simp only [output.Planned.Segment.injEq] at e; subst e
            exact Or.inl ⟨by rw [hs1], Or.inr (Or.inr (Or.inl ⟨by simp, by rw [hb, hbt]⟩))⟩
        · obtain ⟨b2, -, ht⟩ := bind_ok_inv ht
          split at ht
          · rename_i hc2
            obtain ⟨i, hi, ht⟩ := bind_ok_inv ht
            have e := ok_inj ht; simp only [output.Planned.Segment.injEq] at e; subst e
            obtain ⟨h1, h2⟩ := sub_ok _ _ _ hi
            have one : (1#u64 : U64).val = 1 := rfl
            have hmu : c'.incarnation.send.max = c'.incarnation.send.una := by
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2; rw [← hs1]; exact hc2.1.2
            refine Or.inr (Or.inr (Or.inr ⟨?_, rfl, hmu, rfl⟩))
            simp only; rw [← hs1]; omega
          · obtain ⟨o, ho, ht⟩ := bind_ok_inv ht
            split at ht
            · split at ht <;> simp at ht
            · rename_i p
              have e := ok_inj ht; simp only [output.Planned.Segment.injEq] at e; subst e
              obtain ⟨seq, text⟩ := plan_ack_fields iR iM eR eM c1 p ho
              rw [hs1] at seq
              exact Or.inr (Or.inl ⟨seq, text⟩)
      split at hs
      · obtain ⟨⟨s, r1, text⟩, htext, hs⟩ := bind_ok_inv hs
        have hst : s = c'.incarnation.send ∧ (text.val = 0 ∨
            (c'.incarnation.send.next.val + text.val ≤ c'.incarnation.send.una.val + min c'.incarnation.send.window.val c'.incarnation.congestion.cwnd.val ∧
              text.val ≤ c'.incarnation.agreed.send_mss.val)) := by
          split at htext
          · obtain ⟨i0, hi0, htext⟩ := bind_ok_inv htext
            have hi0_v := sendable_pick_val iR iM eR eM _ counted u mss i0 hi0
            obtain ⟨raw, hraw, htext⟩ := bind_ok_inv htext
            have hraw_le := min64_val _ _ _ hraw
            obtain ⟨⟨r2, b⟩, -, htext⟩ := bind_ok_inv htext
            simp only [uncurry_apply_pair] at htext
            obtain ⟨⟨s1, i⟩, hsi, htext⟩ := bind_ok_inv htext
            have hs1_i : s1 = c'.incarnation.send ∧ i.val ≤ raw.val := by
              split at hsi
              · obtain ⟨_, _, hsi⟩ := bind_ok_inv hsi
                obtain ⟨_, _, hsi⟩ := bind_ok_inv hsi
                simp only [lift, bind_ok] at hsi
                obtain ⟨_, _, hsi⟩ := bind_ok_inv hsi
                obtain ⟨_, _, hsi⟩ := bind_ok_inv hsi
                obtain ⟨t1, ht1, hsi⟩ := bind_ok_inv hsi
                have ht1v : t1.val ≤ raw.val := by
                  split at ht1
                  · rw [← ok_inj ht1]
                    exact Nat.zero_le _
                  · have hm := min64_val _ _ _ ht1
                    omega
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hsi)
                exact ⟨rfl, ht1v⟩
              · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hsi)
                exact ⟨rfl, le_refl _⟩
            simp only [uncurry_apply_pair] at htext
            obtain ⟨rfl, -, rfl⟩ := Prod.mk.inj (ok_inj htext)
            refine ⟨hs1_i.1, ?_⟩
            rcases hi0_v with h0 | ⟨h1, h2⟩
            · left; omega
            · by_cases hi0z : text.val = 0
              · exact Or.inl hi0z
              · exact Or.inr ⟨by dsimp only at h1; omega, by omega⟩
          · obtain ⟨rfl, -, rfl⟩ := Prod.mk.inj (ok_inj htext)
            exact ⟨rfl, Or.inl rfl⟩
        obtain ⟨rfl, htv⟩ := hst
        simp only [uncurry_apply_pair] at hs
        obtain ⟨fin, -, hs⟩ := bind_ok_inv hs
        split at hs
        · obtain ⟨fl, -, hs⟩ := bind_ok_inv hs
          split at hs
          · obtain ⟨_, -, hs⟩ := bind_ok_inv hs
            have e := ok_inj hs; simp only [output.Planned.Segment.injEq] at e; subst e
            rcases htv with h0 | h1
            · exact Or.inl ⟨rfl, Or.inl h0⟩
            · exact Or.inl ⟨rfl, Or.inr (Or.inl h1)⟩
          · have e := ok_inj hs; simp only [output.Planned.Segment.injEq] at e; subst e
            rcases htv with h0 | h1
            · exact Or.inl ⟨rfl, Or.inl h0⟩
            · exact Or.inl ⟨rfl, Or.inr (Or.inl h1)⟩
        · exact handle_tail { c' with incarnation := { c'.incarnation with congestion := { c'.incarnation.congestion with recovery := c'.incarnation.congestion.recovery, repair := r1 } } }
            rfl rfl rfl rfl rfl hs
      · exact handle_tail { c' with incarnation := { c'.incarnation with congestion := { c'.incarnation.congestion with recovery := c'.incarnation.congestion.recovery } } }
          rfl rfl rfl rfl rfl hs
  have handle_text : ∀ (u t : U64),
      (t.val = 0 ∨ (c.incarnation.send.next.val + t.val ≤
        c.incarnation.send.una.val + min c.incarnation.send.window.val c.incarnation.congestion.cwnd.val ∧
        t.val ≤ c.incarnation.agreed.send_mss.val)) →
      output.Conn.plan_new_text iR iM eR eM c u t = ok (.Segment pl) → PlanOk c pl := by
    intro u t htv hs
    unfold output.Conn.plan_new_text at hs
    obtain ⟨fin, -, hs⟩ := bind_ok_inv hs
    split at hs
    · obtain ⟨fl, -, hs⟩ := bind_ok_inv hs
      split at hs
      · obtain ⟨_, -, hs⟩ := bind_ok_inv hs
        have e := ok_inj hs; simp only [output.Planned.Segment.injEq] at e; subst e
        rcases htv with h0 | h1
        · exact Or.inl ⟨rfl, Or.inl h0⟩
        · exact Or.inl ⟨rfl, Or.inr (Or.inl h1)⟩
      · have e := ok_inj hs; simp only [output.Planned.Segment.injEq] at e; subst e
        rcases htv with h0 | h1
        · exact Or.inl ⟨rfl, Or.inl h0⟩
        · exact Or.inl ⟨rfl, Or.inr (Or.inl h1)⟩
    · obtain ⟨b, hb, hs⟩ := bind_ok_inv hs
      split at hs
      · rename_i hc
        obtain ⟨f, hf, hs⟩ := bind_ok_inv hs
        obtain ⟨_, -, hs⟩ := bind_ok_inv hs
        have hbt : b = true := by simp only [Bool.and_eq_true] at hc; exact hc.1.1.1
        split at hs
        · have e := ok_inj hs; simp only [output.Planned.Segment.injEq] at e; subst e
          rcases fits_val iR iM eR eM _ _ _ _ hf with h1 | h0
          · exact Or.inl ⟨rfl, Or.inr (Or.inl ⟨h1, fits_mss iR iM eR eM _ _ _ _ hf⟩)⟩
          · exact Or.inl ⟨rfl, Or.inl h0⟩
        · have e := ok_inj hs; simp only [output.Planned.Segment.injEq] at e; subst e
          exact Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl ⟨by simp, by rw [hb, hbt]⟩))⟩
      · obtain ⟨b2, -, hs⟩ := bind_ok_inv hs
        split at hs
        · rename_i hc2
          obtain ⟨i, hi, hs⟩ := bind_ok_inv hs
          have e := ok_inj hs; simp only [output.Planned.Segment.injEq] at e; subst e
          obtain ⟨h1, h2⟩ := sub_ok _ _ _ hi
          have one : (1#u64 : U64).val = 1 := rfl
          have hmu : c.incarnation.send.max = c.incarnation.send.una := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2; exact hc2.1.2
          refine Or.inr (Or.inr (Or.inr ⟨?_, rfl, hmu, rfl⟩))
          simp only; omega
        · obtain ⟨o, ho, hs⟩ := bind_ok_inv hs
          split at hs
          · split at hs <;> simp at hs
          · rename_i p
            have e := ok_inj hs; simp only [output.Planned.Segment.injEq] at e; subst e
            exact plan_ack_ok iR iM eR eM c p ho
  have handle_fast : ∀ (c' : conn.Conn B E) (u : U64),
      c' = c →
      (do
        let (a, text) ←
          if u > 0#u64 then do
            let text1 ← output.Conn.sendable_unsent iR iM eR eM c' u c.incarnation.agreed.send_mss
            ok (c.incarnation.agreed, text1)
          else ok (c.incarnation.agreed, 0#u64)
        output.Conn.plan_new_text iR iM eR eM { c' with incarnation := { c'.incarnation with agreed := a } } u text) = ok (.Segment pl) → PlanOk c pl := by
    intro c' u hceq hs
    rcases hceq with rfl
    obtain ⟨⟨a, t⟩, hat, hs⟩ := bind_ok_inv hs
    simp only [uncurry_apply_pair] at hs
    have ha_t : a = c'.incarnation.agreed ∧ (t.val = 0 ∨
        (c'.incarnation.send.next.val + t.val ≤ c'.incarnation.send.una.val + min c'.incarnation.send.window.val c'.incarnation.congestion.cwnd.val ∧
          t.val ≤ c'.incarnation.agreed.send_mss.val)) := by
      split at hat
      · obtain ⟨t1, ht1, hat⟩ := bind_ok_inv hat
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hat)
        exact ⟨rfl, sendable_unsent_val iR iM eR eM c' u c'.incarnation.agreed.send_mss t1 ht1⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hat)
        exact ⟨rfl, Or.inl rfl⟩
    obtain ⟨rfl, htv⟩ := ha_t
    exact handle_text u t htv hs
  have handle_cold : ∀ (c' : conn.Conn B E) (u : U64),
      c' = c → output.Conn.plan_new_cold iR iM eR eM c' u = ok (.Segment pl) → PlanOk c pl := by
    intro c' u hceq hs
    rcases hceq with rfl
    unfold output.Conn.plan_new_cold at hs
    obtain ⟨limited, hlimited, hs⟩ := bind_ok_inv hs
    cases limited with
    | some p =>
      have hplan := ok_inj hs
      simp only [output.Planned.Segment.injEq] at hplan
      subst p
      exact (plan_limited_transmit_ok iR iM eR eM c' u pl hlimited).1
    | none =>
      obtain ⟨_, -, hs⟩ := bind_ok_inv hs
      apply ite_ok hs
      · intro hs
        unfold output.Conn.plan_new_initial at hs
        obtain ⟨_, -, hs⟩ := bind_ok_inv hs
        apply ite_ok hs
        · intro hs; exact handle_tx c' u true rfl hs
        · intro hs
          obtain ⟨⟨a, t⟩, hat, hs⟩ := bind_ok_inv hs
          simp only [uncurry_apply_pair] at hs
          have ha_t : a = c'.incarnation.agreed ∧ (t.val = 0 ∨
              (c'.incarnation.send.next.val + t.val ≤ c'.incarnation.send.una.val + min c'.incarnation.send.window.val c'.incarnation.congestion.cwnd.val ∧
                t.val ≤ c'.incarnation.agreed.send_mss.val)) := by
            split at hat
            · obtain ⟨t1, ht1, hat⟩ := bind_ok_inv hat
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hat)
              exact ⟨rfl, sendable_counted_val iR iM eR eM c' u c'.incarnation.agreed.send_mss t1 ht1⟩
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hat)
              exact ⟨rfl, Or.inl rfl⟩
          obtain ⟨rfl, htv⟩ := ha_t
          exact handle_text u t htv hs
      · intro hs; exact handle_tx c' u false rfl hs
  have nw : output.Conn.plan_new iR iM eR eM c = ok (.Segment pl) → PlanOk c pl := by
    intro hs
    unfold output.Conn.plan_new at hs
    obtain ⟨u, -, hs⟩ := bind_ok_inv hs
    apply ite_ok hs
    · intro hs
      obtain ⟨⟨f, b1⟩, hfb, hs⟩ := bind_ok_inv hs
      have hf : f = c.incarnation.send.fin := by
        cases hc : c.incarnation.send.fin <;> rw [hc] at hfb <;> exact (Prod.mk.inj (ok_inj hfb)).1.symm
      subst hf
      simp only [uncurry_apply_pair] at hs
      obtain ⟨⟨owed, b2⟩, hob, hs⟩ := bind_ok_inv hs
      have ho : owed = c.incarnation.keep_alive_owed := by
        cases hc : c.incarnation.keep_alive_owed <;> rw [hc] at hob <;> exact (Prod.mk.inj (ok_inj hob)).1.symm
      subst ho
      simp only [uncurry_apply_pair] at hs
      apply ite_ok hs
      · intro hs
        obtain ⟨o, ho, hs⟩ := bind_ok_inv hs
        have := son o hs; subst this
        exact plan_ack_ok iR iM eR eM _ _ ho
      · intro hs
        obtain ⟨_, -, hs⟩ := bind_ok_inv hs
        obtain ⟨_, -, hs⟩ := bind_ok_inv hs
        obtain ⟨_, -, hs⟩ := bind_ok_inv hs
        apply ite_ok hs
        · intro hs; exact handle_cold _ u rfl hs
        · intro hs; exact handle_fast _ u rfl hs
    · intro hs
      obtain ⟨_, -, hs⟩ := bind_ok_inv hs
      obtain ⟨_, -, hs⟩ := bind_ok_inv hs
      obtain ⟨_, -, hs⟩ := bind_ok_inv hs
      apply ite_ok hs
      · intro hs; exact handle_cold _ u rfl hs
      · intro hs; exact handle_fast _ u rfl hs
  have opn : output.Conn.plan_open iR iM eR eM c = ok (.Segment pl) → PlanOk c pl := by
    intro hs
    unfold output.Conn.plan_open at hs
    apply ite_ok hs
    · intro hs
      obtain ⟨i, -, hs⟩ := bind_ok_inv hs
      obtain ⟨o, ho, hs⟩ := bind_ok_inv hs
      have := son o hs; subst this
      exact syn _ ho
    · intro hs
      obtain ⟨⟨r, b⟩, hrb, hs⟩ := bind_ok_inv hs
      have hr : r = c.incarnation.resend := by
        cases hc : c.incarnation.resend <;> rw [hc] at hrb <;> exact (Prod.mk.inj (ok_inj hrb)).1.symm
      subst hr
      have hce : ({ c with incarnation := { c.incarnation with resend := c.incarnation.resend } } : conn.Conn B E) = c := rfl
      simp only [uncurry_apply_pair, hce] at hs
      apply ite_ok hs
      · intro hs; exact nw hs
      · intro hs
        unfold output.Conn.plan_owed at hs
        obtain ⟨o, ho, hs⟩ := bind_ok_inv hs
        cases o with
        | none => exact nw hs
        | some p =>
          obtain ⟨_, -, hs⟩ := bind_ok_inv hs
          apply ite_ok hs
          · intro hs
            obtain ⟨o1, ho1, hs⟩ := bind_ok_inv hs
            cases o1 with
            | none => cases ok_inj hs
            | some a =>
              have e := ok_inj hs; simp only [output.Planned.Segment.injEq] at e; subst e
              exact plan_ack_ok iR iM eR eM _ _ ho1
          · intro hs
            have e := ok_inj hs; simp only [output.Planned.Segment.injEq] at e; subst e
            rw [TcpLayerSackEcn.plan_resend_rfc iR iM eR eM c] at ho
            have key : (c.incarnation.resend = conn.Resend.Lost ∧
                  output.Conn.plan_lost iR iM eR eM c = ok (some p)) ∨
                output.Conn.plan_first iR iM eR eM c = ok (some p) := by
              cases hr : c.incarnation.resend <;> rw [hr] at ho <;> dsimp only at ho <;>
                first | exact Or.inl ⟨rfl, ho⟩ | exact Or.inr ho
            rcases key with ⟨hr, hpl⟩ | hp
            · obtain ⟨lw, hap, hin⟩ := hlost hr
              obtain ⟨a1, a2, a3⟩ :=
                TcpLayerSackRecovery.plan_lost_within iR iM eR eM lw c _ hpl hap hin
              simp only [conn.Conn.send, conn.Conn.agreed] at a1 a2 a3
              exact Or.inr (Or.inr (Or.inl ⟨a1, by omega, a3, Or.inr (by omega)⟩))
            · obtain ⟨a1, a2, a3, a4⟩ := plan_first_ok iR iM eR eM _ _ hp
              exact Or.inr (Or.inr (Or.inl ⟨a1, a2, a3, a4⟩))
  have syn_rcvd : output.Conn.plan_syn_received iR iM eR eM c = ok (.Segment pl) → PlanOk c pl := by
    intro hs
    unfold output.Conn.plan_syn_received at hs
    apply ite_ok hs
    · intro hs
      obtain ⟨i, -, hs⟩ := bind_ok_inv hs
      obtain ⟨o, ho, hs⟩ := bind_ok_inv hs
      have := son o hs; subst this
      exact syn _ ho
    · intro hs
      obtain ⟨⟨f, b⟩, hfb, hs⟩ := bind_ok_inv hs
      have hf : f = c.incarnation.send.fin := by
        cases hc : c.incarnation.send.fin <;> rw [hc] at hfb <;> exact (Prod.mk.inj (ok_inj hfb)).1.symm
      subst hf
      simp only [uncurry_apply_pair] at hs
      apply ite_ok hs
      · intro hs
        apply ite_ok hs
        · intro hs
          obtain ⟨i, -, hs⟩ := bind_ok_inv hs
          have hpl := output.Planned.Segment.inj (ok_inj hs)
          subst hpl
          exact Or.inl ⟨rfl, Or.inl rfl⟩
        · intro hs
          obtain ⟨o, ho, hs⟩ := bind_ok_inv hs
          have := son o hs; subst this
          exact plan_ack_ok iR iM eR eM c pl ho
      · intro hs
        obtain ⟨o, ho, hs⟩ := bind_ok_inv hs
        have := son o hs; subst this
        exact plan_ack_ok iR iM eR eM c pl ho
  unfold output.Conn.plan at h
  split at h
  all_goals first
    | exact opn h
    | exact syn_rcvd h
    | (obtain ⟨o, ho, h⟩ := bind_ok_inv h
       have := son o h; subst this
       first | exact plan_ack_ok iR iM eR eM c pl ho | exact syn _ ho)
    | (obtain ⟨i, -, h⟩ := bind_ok_inv h
       obtain ⟨o, ho, h⟩ := bind_ok_inv h
       have := son o h; subst this
       exact syn _ ho)

/-- A planned segment that consumes sequence space before SND.MAX has outstanding flight. -/
theorem plan_earlier_occupied_outstanding (c : conn.Conn B E) (pl : output.Plan)
    (facts : PlanOk c pl) (next : c.incarnation.send.una.val ≤ c.incarnation.send.next.val)
    (earlier : pl.seq < c.incarnation.send.max)
    (occupies : (pl.text.val > 0) ∨ ((pl.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8)) :
    c.incarnation.send.una.val < c.incarnation.send.max.val := by
  rcases facts with ⟨sequence, _⟩ | ⟨sequence, _⟩ | ⟨sequence, _⟩ | ⟨_, empty, _, ack⟩
  · rw [sequence] at earlier
    exact Nat.lt_of_le_of_lt next earlier
  · rw [sequence] at earlier
    exact (Nat.lt_irrefl _ earlier).elim
  · exact Nat.lt_of_le_of_lt sequence earlier
  · rcases occupies with text | occupies
    · rw [empty] at text
      exact (Nat.lt_irrefl _ text).elim
    · have ackMask : (arrive.ACK &&& (arrive.SYN ||| arrive.FIN)) = 0#u8 := by
        unfold arrive.ACK arrive.SYN arrive.FIN
        decide
      exact (occupies (ack.symm ▸ ackMask)).elim

/-! ## The text, read from the send buffer -/

theorem rem_ok {ty : UScalarTy} (x y z : UScalar ty) (h : x % y = ok z) :
    y.val ≠ 0 ∧ z.val = x.val % y.val := by
  by_cases hy : y.val = 0
  · exfalso
    have : x % y = UScalar.rem x y := rfl
    rw [this] at h
    simp [UScalar.rem, hy] at h
  · refine ⟨hy, ?_⟩
    obtain ⟨z', hz', hv⟩ := ok_of_spec (UScalar.rem_spec x hy)
    rw [h] at hz'
    rw [ok_inj hz']; exact hv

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

theorem run_at_facts (r : ring.Ring B) (offset count : Usize) (a b : Slice U8)
    (h : ring.Ring.run_at iR iM r offset count = ok (a, b)) :
    ∃ st, iR.as_ref r.storage = ok st ∧ a.length + b.length = count.val ∧
      a.val ++ b.val = ((st.val ++ st.val).drop
        (if r.start.val + offset.val < st.length then r.start.val + offset.val
          else r.start.val + offset.val - st.length)).take count.val := by
  unfold ring.Ring.run_at at h
  obtain ⟨st, hst, h⟩ := bind_ok_inv h
  refine ⟨st, hst, ?_⟩
  have hsl : st.length = st.val.length := rfl
  dsimp only at h
  split at h
  · rename_i h0
    have hc0 : count.val = 0 := by rw [h0]; rfl
    simp only [lift, bind_ok] at h
    have e := ok_inj h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    simp [hc0, Array.to_slice, Std.Array.empty]
  · rename_i hn0
    obtain ⟨i, hi, h⟩ := bind_ok_inv h
    have hiv := add_ok _ _ _ hi
    obtain ⟨at', hat, h⟩ := bind_ok_inv h
    have hatv : at'.val = (if i.val < st.length then i.val else i.val - st.length) := by
      unfold ring.wrap at hat
      split at hat
      · rename_i hlt
        have : i.val < st.length := by simpa using hlt
        rw [← ok_inj hat]; simp only [this, ↓reduceIte]
      · rename_i hlt
        have : ¬ i.val < st.length := by simpa using hlt
        simp only [this, ↓reduceIte]; rw [(sub_ok _ _ _ hat).2]; simp
    have hc0 : count.val ≠ 0 := by
      intro e; apply hn0; apply UScalar.eq_of_val_eq; rw [e]; rfl
    obtain ⟨e, he, h⟩ := bind_ok_inv h
    have hev := add_ok _ _ _ he
    rw [← hiv, ← hatv]
    split at h
    · rename_i hle
      have hle' : e.val ≤ st.length := by simpa using hle
      have hatl : at'.val ≤ st.length := by omega
      obtain ⟨s1, hs1, h⟩ := bind_ok_inv h
      obtain ⟨hs1l, -, -⟩ := TcpLayerArrive.index_range_len _ _ _ _ hs1
      have hs1v : s1.val = (st.val.drop at'.val).take count.val := by
        have h' := hs1
        simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice,
          core.slice.index.SliceIndexRangeUsizeSlice.index] at h'
        split at h'
        · rw [← ok_inj h']; simp [List.slice, hev]
        · simp at h'
      simp only [lift, bind_ok] at h
      have e2 := ok_inj h
      simp only [Prod.mk.injEq] at e2
      obtain ⟨rfl, rfl⟩ := e2
      refine ⟨by simp [Array.to_slice, Std.Array.empty, Slice.length] at hs1l ⊢; omega, ?_⟩
      rw [ringRead_split _ _ _ hatl (by omega)]
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
      simp [Array.to_slice, Std.Array.empty, hs1v]
    · rename_i hle
      have hle' : ¬ e.val ≤ st.length := by simpa using hle
      obtain ⟨s1, hs1, h⟩ := bind_ok_inv h
      have hatl : at'.val ≤ st.length := by
        have h' := hs1
        simp only [Slice.index_SliceIndexRangeFromUsizeSliceInst,
          core.slice.index.SliceIndexRangeFromUsizeSlice.index] at h'
        split at h'
        · rename_i hc; simpa using hc
        · simp at h'
      obtain ⟨s1', hs1', hs1v, hs1l⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec { start := at' } st
          (by show at'.val ≤ st.length; omega))
      rw [Slice.index_SliceIndexRangeFromUsizeSliceInst, hs1'] at hs1
      have e1 := ok_inj hs1
      subst e1
      obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
      obtain ⟨-, hi1v⟩ := sub_ok _ _ _ hi1
      simp only [Slice.len_val] at hi1v
      obtain ⟨s2, hs2, h⟩ := bind_ok_inv h
      have h' := hs2
      simp only [Slice.index_SliceIndexRangeToUsizeSliceInst,
        core.slice.index.SliceIndexRangeToUsizeSlice.index] at h'
      split at h'
      · rename_i hcap2
        have hcap2' : i1.val ≤ st.length := by simpa using hcap2
        obtain ⟨s2', hs2', hs2v, hs2l⟩ := ok_of_spec
          (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := i1 } st hcap2')
        rw [Slice.index_SliceIndexRangeToUsizeSliceInst, hs2'] at hs2
        have e2 := ok_inj hs2
        subst e2
        have e3 := ok_inj h
        simp only [Prod.mk.injEq] at e3
        obtain ⟨rfl, rfl⟩ := e3
        simp only at hs1v hs1l hs2v hs2l
        refine ⟨by rw [hs1l, hs2l]; omega, ?_⟩
        rw [ringRead_split _ _ _ hatl (by omega)]
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), hs1v, hs2v]
        simp [List.slice, hev]
        rw [hi1v, hev, hsl]
      · simp at h'

theorem setSlice_eq' (l s : List U8) (h : s.length = l.length) : l.setSlice! 0 s = s := by
  unfold List.setSlice!
  simp [h]

theorem copy_text_facts (c : conn.Conn B E) (sum : fictionet_codec.checksum.Internet) (offset : Usize)
    (out : Slice U8) (sum' : fictionet_codec.checksum.Internet) (out' : Slice U8)
    (hsz : out.length + 8 ≤ Usize.max)
    (h : output.Conn.copy_text iR iM eR eM c sum offset out = ok (sum', out')) :
    ∃ st, iR.as_ref c.send_buffer.storage = ok st ∧
      out'.val = ((st.val ++ st.val).drop
        (if c.send_buffer.start.val + offset.val < st.length then c.send_buffer.start.val + offset.val
          else c.send_buffer.start.val + offset.val - st.length)).take out.length ∧
      out'.val.length = out.length ∧
      sum' = out'.val.foldl CodecMeaning.ibyte sum := by
  unfold output.Conn.copy_text at h
  obtain ⟨⟨first, second⟩, hra, h⟩ := bind_ok_inv h
  obtain ⟨st, hst, hlen, hval⟩ := run_at_facts iR iM _ _ _ _ _ hra
  refine ⟨st, hst, ?_⟩
  simp only [Slice.len_val] at hlen hval
  have hol : out.length = out.val.length := rfl
  have hfl : first.length = first.val.length := rfl
  have hsl : second.length = second.val.length := rfl
  obtain ⟨⟨sm, back⟩, hsm, h⟩ := bind_ok_inv h
  obtain ⟨⟨sm', back'⟩, hsm', hsmv, hsml, hback⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := Slice.len first } out
      (by simp only [Slice.len_val]; omega))
  rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hsm'] at hsm
  obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hsm)
  subst e1 e2
  simp only [Slice.len_val] at hsmv hsml hback
  obtain ⟨⟨n1, sum1, s1⟩, hc1, h⟩ := bind_ok_inv h
  obtain ⟨r1, hr1, -, hsum1, hs1v⟩ := ok_of_spec (CodecMeaning.copy_spec sum first sm' (by
    rw [← hfl]; exact hsml.symm) (by simp only [Slice.length] at hsz; omega))
  rw [hc1] at hr1
  have e3 := ok_inj hr1
  subst e3
  simp only at hsum1 hs1v
  obtain ⟨b, hb, h⟩ := bind_ok_inv h
  have hbv : b = decide (second.length = 0) := by
    unfold core.slice.Slice.is_empty at hb; exact (ok_inj hb).symm
  have hback' : ∀ s', (back' s').val = out.val.setSlice! 0 s'.val := hback
  split at h
  · rename_i hbt
    rw [hbv] at hbt
    have h0 : second.val.length = 0 := by simpa [hsl] using hbt
    have e4 := ok_inj h
    simp only [Prod.mk.injEq] at e4
    obtain ⟨rfl, rfl⟩ := e4
    have hfo : first.val.length = out.val.length := by omega
    have hsec : second.val = [] := List.eq_nil_of_length_eq_zero h0
    rw [hsec, List.append_nil] at hval
    have hv : (back' s1).val = first.val := by
      rw [hback', hs1v, setSlice_eq' _ _ (by omega)]
    refine ⟨by rw [hv, ← hval], by rw [hv, hfo], by rw [hsum1, hv]⟩
  · have hout1 : (back' s1).val = first.val ++ out.val.drop first.val.length := by
      rw [hback', hs1v]
      unfold List.setSlice!
      simp only [List.take_zero, List.nil_append, Nat.zero_add]
      rw [List.take_of_length_le (by omega), show min first.val.length (out.val.length - 0) =
        first.val.length by omega]
    obtain ⟨⟨sm2, back2⟩, hsm2, h⟩ := bind_ok_inv h
    obtain ⟨⟨sm2', back2'⟩, hsm2', hsm2v, hsm2l, hback2⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec
        { start := Slice.len first } (back' s1) (by simp only [Slice.len_val, Slice.length]; rw [hout1]; simp))
    rw [Slice.index_mut_SliceIndexRangeFromUsizeSliceInst, hsm2'] at hsm2
    obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hsm2)
    subst e1 e2
    simp only [Slice.len_val] at hsm2v hsm2l hback2
    obtain ⟨⟨n2, sum2, s3⟩, hc2, h⟩ := bind_ok_inv h
    obtain ⟨r2, hr2, -, hsum2, hs3v⟩ := ok_of_spec (CodecMeaning.copy_spec sum1 second sm2' (by
      have : sm2'.val.length = sm2'.length := rfl
      rw [← hsl, this, hsm2l]; simp only [Slice.length]; rw [hout1]; simp; omega)
      (by simp only [Slice.length] at hsz; omega))
    rw [hc2] at hr2
    have e3 := ok_inj hr2
    subst e3
    simp only at hsum2 hs3v
    have e4 := ok_inj h
    simp only [Prod.mk.injEq] at e4
    obtain ⟨rfl, rfl⟩ := e4
    have hback2' : ∀ s', (back2' s').val = (back' s1).val.setSlice! first.val.length s'.val := hback2
    have hv : (back2' s3).val = first.val ++ second.val := by
      rw [hback2', hs3v, hout1, CodecMeaning.setSlice_eq _ _ _ (by simp; omega),
        List.take_left' rfl, List.drop_eq_nil_of_le (by simp; omega), List.append_nil]
    refine ⟨by rw [hv, ← hval], by rw [hv, List.length_append]; omega, ?_⟩
    rw [hsum2, hsum1, hv, List.foldl_append]

/-! ## The header -/

theorem wire_val (p : U64) (w : U32) (h : seq.wire p = ok w) : w.val = p.val % 4294967296 := by
  unfold seq.wire at h
  simp only [lift, bind_ok] at h
  rw [← ok_inj h, UScalar.cast_val_eq, TcpLayerAcceptable.and_low]
  simp only [UScalarTy.numBits]
  omega

theorem or_preserves_bit (f m : U8) (k : Nat) (hm : m.val.testBit k = false) :
    (f ||| m).val.testBit k = f.val.testBit k := by
  rw [UScalar.val_or, Nat.testBit_or, hm, Bool.or_false]

/-- The FIN, SYN and ACK bits of the header `outgoing` fills are the plan's:
the ECN bits (ECE, CWR) and URG it may add are other bits. -/
theorem outgoing_bit (c : conn.Conn B E) (pl : output.Plan) (win : U16)
    (o : fictionet_proto_tcp.segment.Outgoing) (k : Nat) (hk : k = 0 ∨ k = 1 ∨ k = 4)
    (h : output.Conn.outgoing iR iM eR eM c pl win = ok o) :
    o.flags.val.testBit k = pl.flags.val.testBit k := by
  have hece : arrive.ECE.val.testBit k = false := by
    rcases hk with rfl | rfl | rfl <;> simp only [arrive.ECE] <;> decide
  have hcwr : arrive.CWR.val.testBit k = false := by
    rcases hk with rfl | rfl | rfl <;> simp only [arrive.CWR] <;> decide
  have hurg : arrive.URG.val.testBit k = false := by
    rcases hk with rfl | rfl | rfl <;> simp only [arrive.URG] <;> decide
  unfold output.Conn.outgoing at h
  obtain ⟨i, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨c1, ack⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair, lift, bind_ok] at h
  obtain ⟨⟨e, ecn_on⟩, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨e1, ecn_en⟩, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨s0, fl0⟩, hfl0, h⟩ := bind_ok_inv h
  have hfl0_b : fl0.val.testBit k = pl.flags.val.testBit k := by
    have hececwr : (arrive.ECE ||| arrive.CWR).val.testBit k = false := by
      rw [UScalar.val_or, Nat.testBit_or, hece, hcwr]; rfl
    split at hfl0
    · obtain ⟨i3, hi3, hfl0⟩ := bind_ok_inv hfl0
      obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj hfl0)
      split at hi3
      · rw [← ok_inj hi3]; exact or_preserves_bit _ _ k hececwr
      · split at hi3
        · rw [← ok_inj hi3]; exact or_preserves_bit _ _ k hece
        · rw [← ok_inj hi3]
    · split at hfl0
      · obtain ⟨fl1, hfl1, hfl0⟩ := bind_ok_inv hfl0
        have hfl1_b : fl1.val.testBit k = pl.flags.val.testBit k := by
          split at hfl1
          · rw [← ok_inj hfl1]; exact or_preserves_bit _ _ k hece
          · rw [← ok_inj hfl1]
        obtain ⟨i3, hi3, hfl0⟩ := bind_ok_inv hfl0
        obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj hfl0)
        split at hi3
        · rw [← ok_inj hi3, or_preserves_bit _ _ k hcwr, hfl1_b]
        · rw [← ok_inj hi3, hfl1_b]
      · obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj hfl0); rfl
  simp only [uncurry_apply_pair] at h
  obtain ⟨⟨fl1, urg⟩, hfl1, h⟩ := bind_ok_inv h
  have hfl1_b : fl1.val.testBit k = pl.flags.val.testBit k := by
    split at hfl1
    · obtain ⟨_, _, hfl1⟩ := bind_ok_inv hfl1
      obtain ⟨_, _, hfl1⟩ := bind_ok_inv hfl1
      obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hfl1)
      rw [or_preserves_bit _ _ k hurg, hfl0_b]
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hfl1); exact hfl0_b
  obtain ⟨sq, -, h⟩ := bind_ok_inv h
  obtain ⟨op, -, h⟩ := bind_ok_inv h
  rw [← ok_inj h]
  exact hfl1_b

theorem outgoing_facts (c : conn.Conn B E) (pl : output.Plan) (win : U16)
    (o : fictionet_proto_tcp.segment.Outgoing)
    (h : output.Conn.outgoing iR iM eR eM c pl win = ok o) :
    o.sequence.val = pl.seq.val % 4294967296 ∧
      (∀ k, k = 0 ∨ k = 1 ∨ k = 4 → o.flags.val.testBit k = pl.flags.val.testBit k) ∧
      (pl.flags.val.testBit 4 = true → o.acknowledgment.val = c.incarnation.recv.next.val % 4294967296) := by
  have hbits := fun k hk => outgoing_bit iR iM eR eM c pl win o k hk h
  unfold output.Conn.outgoing at h
  obtain ⟨i, hi, h⟩ := bind_ok_inv h
  obtain ⟨⟨c1, ack⟩, hack, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair, lift, bind_ok] at h
  obtain ⟨⟨e, ecn_on⟩, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨e1, ecn_en⟩, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨s0, fl0⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨⟨fl1, urg⟩, -, h⟩ := bind_ok_inv h
  obtain ⟨sq, hsq, h⟩ := bind_ok_inv h
  obtain ⟨op, -, h⟩ := bind_ok_inv h
  obtain rfl := ok_inj h
  refine ⟨wire_val _ _ hsq, hbits, fun hb => ?_⟩
  have hiv : i = pl.flags &&& arrive.ACK := (ok_inj hi).symm
  have hne : i ≠ 0#u8 := by
    intro e
    have := congrArg UScalar.val e
    rw [hiv, UScalar.val_and] at this
    have h16 : (arrive.ACK : U8).val = 2 ^ 4 := by simp [arrive.ACK]
    rw [h16, Nat.and_two_pow, hb] at this
    simp at this
  have hc : (i != 0#u8) = true := by simpa using hne
  rw [hc] at hack
  simp only [↓reduceIte] at hack
  obtain ⟨a1, ha1, hack⟩ := bind_ok_inv hack
  obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj hack)
  exact wire_val _ _ ha1

theorem build_facts (c : conn.Conn B E) (pl : output.Plan) (b : output.Built)
    (h : output.Conn.build iR iM eR eM c pl = ok (some b)) :
    b.plan = pl := by
  unfold output.Conn.build at h
  obtain ⟨win, -, h⟩ := bind_ok_inv h
  obtain ⟨t, -, h⟩ := bind_ok_inv h
  obtain ⟨nf, -, h⟩ := bind_ok_inv h
  split at h
  · obtain ⟨o, -, h⟩ := bind_ok_inv h
    cases o with
    | none => simp at h
    | some _ => obtain rfl := Option.some.inj (ok_inj h); rfl
  · obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
    obtain ⟨hl, -, h⟩ := bind_ok_inv h
    obtain ⟨i1, -, h⟩ := bind_ok_inv h
    split at h
    · obtain rfl := Option.some.inj (ok_inj h); rfl
    · obtain ⟨o, -, h⟩ := bind_ok_inv h
      cases o with
      | none => simp at h
      | some _ => obtain rfl := Option.some.inj (ok_inj h); rfl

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
      16 (Wire.beBytes 4 0) = TcpSegmentRfc.wr hl 0 (TcpSegmentRfc.h20 o exp) := by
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
  simp only [TcpSegmentRfc.h20, hurg, List.append_assoc]
  rfl

theorem est_ts_bytes (hl : List U8) (o : fictionet_proto_tcp.segment.Outgoing) (val echo : U32)
    (hopt : o.options = estSummary (some (val, echo))) (hlen : hl.length = 32)
    (w1 w2 : Nat)
    (hw1 : w1 = 2058 * 281474976710656 + val.val * 65536 + echo.val / 65536)
    (hw2 : w2 = echo.val % 65536 * 65536) :
    TcpSegmentRfc.wr (TcpSegmentRfc.wr (TcpSegmentRfc.wr hl 0 (TcpSegmentRfc.h20 o 32)) 20 (Wire.beBytes 8 w1))
      28 (Wire.beBytes 4 w2) = TcpSegmentRfc.hdrR o [] 32 := by
  have hval_lt : val.val < 4294967296 := by scalar_tac
  have hecho_lt : echo.val < 4294967296 := by scalar_tac
  have hbe_ts1 : Wire.beBytes 8 w1 =
      [8#u8, 10#u8] ++ Wire.beBytes 4 val.val ++ Wire.beBytes 2 (echo.val / 65536) := by
    have e1 : w1 = (2058 * 256 ^ 4 + val.val) * 256 ^ 2 + echo.val / 65536 := by rw [hw1]; omega
    rw [e1]
    conv_lhs =>
      rw [show (8 : Nat) = 6 + 2 from rfl, TcpSegmentRfc.be_split 6 2 _ _ (by omega),
        show (6 : Nat) = 2 + 4 from rfl, TcpSegmentRfc.be_split 2 4 _ _ (by omega), be2_2058]
  have hbe_ts2 : Wire.beBytes 4 w2 = Wire.beBytes 2 (echo.val % 65536) ++ [0#u8, 0#u8] := by
    have e1 : w2 = echo.val % 65536 * 256 ^ 2 + 0 := by rw [hw2]; omega
    rw [e1, show (4 : Nat) = 2 + 2 from rfl, TcpSegmentRfc.be_split 2 2 _ _ (by decide), be2_0]
  have hbe_echo : Wire.beBytes 2 (echo.val / 65536) ++ Wire.beBytes 2 (echo.val % 65536) =
      Wire.beBytes 4 echo.val := by
    have e1 : echo.val = echo.val / 65536 * 256 ^ 2 + echo.val % 65536 := by omega
    conv_rhs => rw [e1, show (4 : Nat) = 2 + 2 from rfl]
    exact (TcpSegmentRfc.be_split 2 2 _ _ (by omega)).symm
  rw [hbe_ts1, hbe_ts2]
  have hp1 := TcpSegmentRfc.wr_wr hl 0 (TcpSegmentRfc.h20 o 32)
    ([8#u8, 10#u8] ++ Wire.beBytes 4 val.val ++ Wire.beBytes 2 (echo.val / 65536))
    (by simp [Wire.beBytes]; omega)
  have hp1' : TcpSegmentRfc.wr (TcpSegmentRfc.wr hl 0 (TcpSegmentRfc.h20 o 32)) 20
      ([8#u8, 10#u8] ++ Wire.beBytes 4 val.val ++ Wire.beBytes 2 (echo.val / 65536)) =
      TcpSegmentRfc.wr hl 0 (TcpSegmentRfc.h20 o 32 ++
        ([8#u8, 10#u8] ++ Wire.beBytes 4 val.val ++ Wire.beBytes 2 (echo.val / 65536))) := by
    simpa [TcpSegmentRfc.h20_length] using hp1
  rw [hp1']
  have hp2 := TcpSegmentRfc.wr_wr hl 0
    (TcpSegmentRfc.h20 o 32 ++ ([8#u8, 10#u8] ++ Wire.beBytes 4 val.val ++ Wire.beBytes 2 (echo.val / 65536)))
    (Wire.beBytes 2 (echo.val % 65536) ++ [0#u8, 0#u8])
    (by simp [Wire.beBytes]; omega)
  have hp2' : TcpSegmentRfc.wr
      (TcpSegmentRfc.wr hl 0 (TcpSegmentRfc.h20 o 32 ++
        ([8#u8, 10#u8] ++ Wire.beBytes 4 val.val ++ Wire.beBytes 2 (echo.val / 65536))))
      28 (Wire.beBytes 2 (echo.val % 65536) ++ [0#u8, 0#u8]) =
      TcpSegmentRfc.wr hl 0
        ((TcpSegmentRfc.h20 o 32 ++ ([8#u8, 10#u8] ++ Wire.beBytes 4 val.val ++ Wire.beBytes 2 (echo.val / 65536))) ++
          (Wire.beBytes 2 (echo.val % 65536) ++ [0#u8, 0#u8])) := by
    simpa [Wire.beBytes] using hp2
  rw [hp2']
  simp only [TcpSegmentRfc.wr, List.take_zero, List.nil_append, Nat.zero_add]
  have hl32 : ((TcpSegmentRfc.h20 o 32 ++ ([8#u8, 10#u8] ++ Wire.beBytes 4 val.val ++ Wire.beBytes 2 (echo.val / 65536))) ++
      (Wire.beBytes 2 (echo.val % 65536) ++ [0#u8, 0#u8])).length = 32 := by simp [Wire.beBytes]
  rw [hl32, List.drop_of_length_le (by omega), List.append_nil]
  simp only [TcpSegmentRfc.hdrR, hopt, estSummary_optBytesR_some, List.append_nil,
    List.length_append, List.length_cons, List.length_nil]
  have hbe4l : ∀ n, (Wire.beBytes 4 n).length = 4 := fun _ => by simp [Wire.beBytes]
  simp only [hbe4l, List.append_assoc, ← hbe_echo]
  rfl

theorem est_fixed_sum_mod (o : fictionet_proto_tcp.segment.Outgoing) (exp : Nat)
    (hurg : o.urgent = 0#u16) (hexp : exp = 20 ∨ exp = 32) :
    (o.source_port.val + o.destination_port.val + o.sequence.val + o.acknowledgment.val +
      (exp / 4 * 4096 + o.flags.val) + o.window.val) % 65535 =
    (Wire.words16 (TcpSegmentRfc.h20 o exp)).sum % 65535 := by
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
  have hw : (Wire.words16 (TcpSegmentRfc.h20 o exp)).sum =
      (Wire.words16 (Wire.beBytes 2 o.source_port.val)).sum + (Wire.words16 (Wire.beBytes 2 o.destination_port.val)).sum +
      (Wire.words16 (Wire.beBytes 4 o.sequence.val)).sum + (Wire.words16 (Wire.beBytes 4 o.acknowledgment.val)).sum +
      (exp / 4 * 16 * 256 + o.flags.val) + (Wire.words16 (Wire.beBytes 2 o.window.val)).sum := by
    simp only [TcpSegmentRfc.h20, hurg]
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

/-- The compact header constructor succeeds at the cached path limit with
the exact header slice used by the native writer. -/
theorem begin_established_total
    (base : U64) (maximum : Usize) (src dst : U16) (position ack : U32)
    (flags : U8) (window : U16) (timestamps : Option (U32 × U32))
    (header : Slice U8) (payload : Usize)
    (baseBound : base.val < 137438953472)
    (maximumBound : maximum.val ≤ 65535)
    (headerSize : header.length = if timestamps.isSome then 32 else 20)
    (packetSize : header.length + payload.val ≤ maximum.val) :
    ∃ sum written,
      fictionet_proto_tcp.segment.begin_established base maximum src dst position ack flags window
        timestamps header payload = ok (some sum, written) ∧ written.length = header.length := by
  let expected : Usize := if timestamps.isSome then 32#usize else 20#usize
  have expectedSize : expected.val = header.length := by
    cases timestamps <;> simp [expected, headerSize]
  have expectedBounds : 20 ≤ expected.val ∧ expected.val ≤ 32 := by
    cases timestamps <;> simp [expected]
  have expectedFits : expected ≤ maximum := by
    change expected.val ≤ maximum.val
    omega
  have lengthEq : Slice.len header = expected := by
    apply UScalar.eq_of_val_eq
    rw [Slice.len_val, expectedSize]
  have guard : (if core.option.Option.is_some timestamps then ok 32#usize else ok 20#usize) = ok expected := by
    cases timestamps <;> rfl
  unfold fictionet_proto_tcp.segment.begin_established
  dsimp only
  rw [guard, bind_ok, lengthEq]
  have notSmall : ¬ maximum < expected := Nat.not_lt_of_ge expectedFits
  simp only [bne_self_eq_false, notSmall, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨remaining, subtract, remainingValue, _⟩ := ok_of_spec (UScalar.sub_spec
    (x := maximum) (y := expected) (show expected.val ≤ maximum.val from expectedFits))
  rw [subtract, bind_ok]
  have room : ¬ remaining < payload := by
    change ¬ remaining.val < payload.val
    omega
  simp only [room, ↓reduceIte, lift, bind_ok]
  have add64 (left right : U64) (fits : left.val + right.val < 18446744073709551616) :
      ∃ value, left + right = ok value ∧ value.val = left.val + right.val := by
    refine ok_of_spec (UScalar.add_spec (x := left) (y := right) ?_)
    have maxValue : UScalar.max .U64 = 18446744073709551615 := by
      rw [UScalar.max_def]
      simp [UScalarTy.numBits]
    rw [maxValue]
    omega
  have shift64 (value : U64) (byBits : I32) (bits : Nat)
      (amount : byBits.val = bits) (small : bits < 64) :
      ∃ shifted, value <<< byBits = ok shifted ∧ shifted.val ≤ value.val * 2 ^ bits := by
    obtain ⟨shifted, run, _, _⟩ := ok_of_spec
      (UScalar.ShiftLeft_IScalar_spec value byBits (UScalar.size .U64)
        (by omega) (by simp [UScalarTy.numBits]; omega) rfl)
    refine ⟨shifted, run, ?_⟩
    rw [shl64_ok value byBits bits amount small shifted run]
    exact Nat.mod_le _ _
  have write64 (buf : Slice U8) (at_ : Usize) (value : U64) (fits : at_.val + 8 ≤ buf.length) :
      ∃ written, fictionet_proto_tcp.segment.put64 buf at_ value = ok written ∧
        written.length = buf.length := by
    obtain ⟨written, run, contents⟩ := ok_of_spec (TcpSegmentRfc.put64_spec buf at_ value fits)
    refine ⟨written, run, ?_⟩
    change written.val.length = buf.val.length
    rw [contents]
    exact TcpSegmentRfc.wr_length _ _ _ (by simpa [Wire.beBytes] using fits)
  have write32 (buf : Slice U8) (at_ : Usize) (value : U32) (fits : at_.val + 4 ≤ buf.length) :
      ∃ written, fictionet_proto_tcp.segment.put32 buf at_ value = ok written ∧
        written.length = buf.length := by
    obtain ⟨written, run, contents⟩ := ok_of_spec (TcpSegmentRfc.put32_spec buf at_ value fits)
    refine ⟨written, run, ?_⟩
    change written.val.length = buf.val.length
    rw [contents]
    exact TcpSegmentRfc.wr_length _ _ _ (by simpa [Wire.beBytes] using fits)
  let source := core.convert.num.FromU64U16.from src
  let destination := core.convert.num.FromU64U16.from dst
  let seqValue := core.convert.num.FromU64U32.from position
  let ackValue := core.convert.num.FromU64U32.from ack
  let flagValue := core.convert.num.FromU64U8.from flags
  let windowValue := core.convert.num.FromU64U16.from window
  have sourceBound : source.val < 65536 := by
    change (core.convert.num.FromU64U16.from src).val < _
    rw [core.convert.num.FromU64U16.from_val_eq]
    simpa using src.hBounds
  have destinationBound : destination.val < 65536 := by
    change (core.convert.num.FromU64U16.from dst).val < _
    rw [core.convert.num.FromU64U16.from_val_eq]
    simpa using dst.hBounds
  have seqBound : seqValue.val < 4294967296 := by
    change (core.convert.num.FromU64U32.from position).val < _
    rw [core.convert.num.FromU64U32.from_val_eq]
    simpa using position.hBounds
  have ackBound : ackValue.val < 4294967296 := by
    change (core.convert.num.FromU64U32.from ack).val < _
    rw [core.convert.num.FromU64U32.from_val_eq]
    simpa using ack.hBounds
  have flagBound : flagValue.val < 256 := by
    change (core.convert.num.FromU64U8.from flags).val < _
    rw [core.convert.num.FromU64U8.from_val_eq]
    simpa using flags.hBounds
  have windowBound : windowValue.val < 65536 := by
    change (core.convert.num.FromU64U16.from window).val < _
    rw [core.convert.num.FromU64U16.from_val_eq]
    simpa using window.hBounds
  obtain ⟨sourcePart, sourceShift, sourcePartBound⟩ := shift64 source 48#i32 48 rfl (by decide)
  obtain ⟨destPart, destShift, destPartBound⟩ := shift64 destination 32#i32 32 rfl (by decide)
  norm_num at sourcePartBound destPartBound
  obtain ⟨ports, portsRun, portsValue⟩ := add64 sourcePart destPart (by omega)
  obtain ⟨firstWord, firstWordRun, _⟩ := add64 ports seqValue (by omega)
  obtain ⟨firstHeader, firstWrite, firstLen⟩ := write64 header 0#usize firstWord (by
    change 8 ≤ header.length
    omega)
  obtain ⟨ackPart, ackShift, ackPartBound⟩ := shift64 ackValue 32#i32 32 rfl (by decide)
  obtain ⟨words, divide, wordsValue⟩ := UScalar.div_spec (y := 4#usize) expected (by decide)
  change words.val = expected.val / 4 at wordsValue
  let words64 := UScalar.cast .U64 words
  have wordsBound : words64.val ≤ 8 := by
    change (UScalar.cast .U64 words).val ≤ 8
    rw [cast_usize_u64]
    omega
  obtain ⟨headerPart, headerShift, headerPartBound⟩ := shift64 words64 28#i32 28 rfl (by decide)
  obtain ⟨flagPart, flagShift, flagPartBound⟩ := shift64 flagValue 16#i32 16 rfl (by decide)
  norm_num at ackPartBound headerPartBound flagPartBound
  obtain ⟨ackAndHeader, ackHeaderRun, ackHeaderValue⟩ := add64 ackPart headerPart (by omega)
  obtain ⟨withFlags, flagsRun, flagsValue⟩ := add64 ackAndHeader flagPart (by omega)
  obtain ⟨secondWord, secondWordRun, _⟩ := add64 withFlags windowValue (by omega)
  obtain ⟨secondHeader, secondWrite, secondLen⟩ := write64 firstHeader 8#usize secondWord (by
    change 16 ≤ firstHeader.length
    omega)
  obtain ⟨fixedHeader, fixedWrite, fixedLen⟩ := write32 secondHeader 16#usize 0#u32 (by
    change 20 ≤ secondHeader.length
    omega)
  have maxUsize : 65535 ≤ UScalar.max .Usize := by
    rcases System.Platform.numBits_eq with width | width <;>
      simp [UScalar.max, UScalarTy.numBits, width]
  obtain ⟨packetLen, addLength, packetLenValue⟩ := ok_of_spec
    (UScalar.add_spec (x := expected) (y := payload) (by omega))
  let packetLen64 := UScalar.cast .U64 packetLen
  have packetLenBound : packetLen64.val ≤ 65535 := by
    change (UScalar.cast .U64 packetLen).val ≤ 65535
    rw [cast_usize_u64]
    omega
  obtain ⟨withLength, lengthRun, checksumLength⟩ := add64 base packetLen64 (by omega)
  obtain ⟨withSeq, seqRun, checksumSeq⟩ := add64 withLength seqValue (by omega)
  obtain ⟨withAck, ackRun, checksumAck⟩ := add64 withSeq ackValue (by omega)
  obtain ⟨withOffset, offsetShift, offsetBound⟩ := shift64 words64 12#i32 12 rfl (by decide)
  norm_num at offsetBound
  obtain ⟨flagsOffset, flagsOffsetRun, flagsOffsetValue⟩ := add64 withOffset flagValue (by omega)
  obtain ⟨withFlagsSum, flagsSumRun, flagsSumValue⟩ := add64 withAck flagsOffset (by omega)
  obtain ⟨fixedSum, fixedSumRun, fixedSumValue⟩ := add64 withFlagsSum windowValue (by omega)
  have fixedSumBound : fixedSum.val < 274877906944 := by omega
  dsimp only [source] at sourceShift
  dsimp only [destination] at destShift
  dsimp only [ackValue] at ackShift ackRun
  dsimp only [seqValue] at firstWordRun seqRun
  dsimp only [words64] at headerShift offsetShift
  dsimp only [flagValue] at flagShift flagsOffsetRun
  dsimp only [windowValue] at secondWordRun fixedSumRun
  dsimp only [packetLen64] at lengthRun
  simp only [sourceShift, destShift, portsRun, firstWordRun, firstWrite, ackShift, divide, headerShift,
    flagShift, ackHeaderRun, flagsRun, secondWordRun, secondWrite, fixedWrite, addLength,
    lengthRun, seqRun, ackRun, offsetShift, flagsOffsetRun, flagsSumRun, fixedSumRun, bind_ok]
  cases timestamps with
  | none =>
    obtain ⟨sum, sumRun, _⟩ := ok_of_spec (CodecMeaning.of_total_spec fixedSum)
    refine ⟨sum, fixedHeader, ?_, fixedLen.trans (secondLen.trans firstLen)⟩
    simp only [bind_ok, uncurry_apply_pair, sumRun]
  | some values =>
    obtain ⟨value, echo⟩ := values
    have header32 : header.length = 32 := by simpa using headerSize
    have headValue : fictionet_proto_tcp.segment.TIMESTAMPS_HEAD.val = 2058 := by
      simp [fictionet_proto_tcp.segment.TIMESTAMPS_HEAD]
    obtain ⟨kindPart, kindShift, kindBound⟩ :=
      shift64 fictionet_proto_tcp.segment.TIMESTAMPS_HEAD 48#i32 48 rfl (by decide)
    obtain ⟨valuePart, valueShift, valueBound⟩ :=
      shift64 (core.convert.num.FromU64U32.from value) 16#i32 16 rfl (by decide)
    have value32 : value.val < 4294967296 := by simpa using value.hBounds
    have echo32 : echo.val < 4294967296 := by simpa using echo.hBounds
    rw [headValue] at kindBound
    rw [core.convert.num.FromU64U32.from_val_eq] at valueBound
    norm_num at kindBound valueBound
    obtain ⟨kindAndValue, kindValueRun, kindValueBound⟩ := add64 kindPart valuePart (by omega)
    obtain ⟨echoHigh, echoHighRun, _, _⟩ :=
      ok_of_spec (UScalar.ShiftRight_IScalar_spec echo 16#i32 (by decide) (by decide))
    have echoHighBound : echoHigh.val < 65536 := by
      rw [shr32_ok echo 16#i32 16 rfl (by decide) echoHigh echoHighRun]
      omega
    obtain ⟨optionWord, optionWordRun, _⟩ := add64 kindAndValue
      (core.convert.num.FromU64U32.from echoHigh) (by
        rw [core.convert.num.FromU64U32.from_val_eq]
        omega)
    obtain ⟨withOption, optionWrite, optionLen⟩ := write64 fixedHeader 20#usize optionWord (by
      change 28 ≤ fixedHeader.length
      omega)
    let echoLow := echo &&& 65535#u32
    let remainder : U32 := ⟨echoLow.bv <<< 16⟩
    have echoLowShift : echoLow <<< 16#i32 = ok remainder := rfl
    obtain ⟨withTimestamp, timestampWrite, timestampLen⟩ := write32 withOption 28#usize remainder (by
      change 32 ≤ withOption.length
      omega)
    obtain ⟨kindValueSum, kindValSumRun, kindValSum⟩ := add64 fictionet_proto_tcp.segment.TIMESTAMPS_HEAD
      (core.convert.num.FromU64U32.from value) (by rw [headValue, core.convert.num.FromU64U32.from_val_eq]; omega)
    rw [headValue, core.convert.num.FromU64U32.from_val_eq] at kindValSum
    obtain ⟨timestampSum, timestampSumRun, tsValue⟩ := add64 kindValueSum
      (core.convert.num.FromU64U32.from echo) (by rw [core.convert.num.FromU64U32.from_val_eq]; omega)
    rw [core.convert.num.FromU64U32.from_val_eq] at tsValue
    obtain ⟨total, totalRun, _⟩ := add64 fixedSum timestampSum (by omega)
    obtain ⟨sum, sumRun, _⟩ := ok_of_spec (CodecMeaning.of_total_spec total)
    refine ⟨sum, withTimestamp, ?_, timestampLen.trans (optionLen.trans (fixedLen.trans (secondLen.trans firstLen)))⟩
    dsimp only [echoLow] at echoLowShift
    simp only [kindShift, valueShift, kindValueRun, echoHighRun, optionWordRun, optionWrite,
      echoLowShift, timestampWrite, kindValSumRun, timestampSumRun, totalRun, bind_ok,
      uncurry_apply_pair, sumRun]


#print axioms begin_established_total

/-- `segment.begin_established` satisfies the same postcondition as `segment.begin`
on an established segment's `Outgoing` record, given cached `base_sum` and `max_len`. -/
theorem begin_established_spec (net : fictionet_proto_tcp.segment.Network)
    (base_sum pc : U64) (max_len : Usize)
    (src dst : U16) (sq ack : U32) (fl : U8) (win : U16)
    (timestamps : Option (U32 × U32)) (header : Slice U8) (payload : Usize)
    (sum : fictionet_codec.checksum.Internet) (h2 : Slice U8)
    (hpc : fictionet_proto_tcp.segment.pseudo_const net = ok pc)
    (hbs : base_sum.val = pc.val + src.val + dst.val)
    (hml : fictionet_proto_tcp.segment.max_segment_len net = ok max_len)
    (h : fictionet_proto_tcp.segment.begin_established base_sum max_len src dst sq ack fl win
      timestamps header payload = ok (some sum, h2)) :
    let o : fictionet_proto_tcp.segment.Outgoing :=
      { source_port := src, destination_port := dst, sequence := sq, acknowledgment := ack,
        flags := fl, window := win, urgent := 0#u16, options := estSummary timestamps }
    TcpSegmentRfc.HlOut net o 0 payload.val (some (Slice.len header)) ∧
    h2.val = TcpSegmentRfc.hdrR o [] header.length ∧
    CodecMeaning.Holds sum
      (TcpSegmentRfc.pseudoBytes net (header.length + payload.val) ++ h2.val) := by
  intro o
  have hmlv : max_len.val = TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf net) := by
    cases net <;> simp [fictionet_proto_tcp.segment.max_segment_len] at hml <;>
      rw [← hml] <;> simp [TcpSegmentRfc.netOf, TcpProtoSpec.maxSegmentLen]
  have hmx65 : max_len.val ≤ 65535 := by
    rw [hmlv]; cases net <;> simp [TcpSegmentRfc.netOf, TcpProtoSpec.maxSegmentLen]
  have hsp : src.val < 65536 := by clear h; scalar_tac
  have hdp : dst.val < 65536 := by clear h; scalar_tac
  have hsq : sq.val < 4294967296 := by clear h; scalar_tac
  have hak : ack.val < 4294967296 := by clear h; scalar_tac
  have hfl : fl.val < 256 := by clear h; scalar_tac
  have hwn : win.val < 65536 := by clear h; scalar_tac
  have hfrom16 : ∀ x : U16, (core.convert.num.FromU64U16.from x).val = x.val := fun x =>
    core.convert.num.FromU64U16.from_val_eq x
  have hfrom32 : ∀ x : U32, (core.convert.num.FromU64U32.from x).val = x.val := fun x =>
    core.convert.num.FromU64U32.from_val_eq x
  have hfrom8 : ∀ x : U8, (core.convert.num.FromU64U8.from x).val = x.val := fun x =>
    core.convert.num.FromU64U8.from_val_eq x
  unfold fictionet_proto_tcp.segment.begin_established at h
  obtain ⟨expected, hexp, h'⟩ := bind_ok_inv h; clear h; rename' h' => h
  have hexpv : expected.val = (if timestamps.isSome then 32 else 20) := by
    cases hts : timestamps <;> simp [hts, core.option.Option.is_some] at hexp ⊢ <;> rw [← hexp] <;> rfl
  have hexp_bound : expected.val = 20 ∨ expected.val = 32 := by
    cases hts : timestamps <;> simp [hts] at hexpv <;> [exact Or.inl hexpv; exact Or.inr hexpv]
  obtain ⟨hcond1, h'⟩ := ite_some_inv h; clear h; rename' h' => h
  have hlen_eq : header.length = expected.val := by
    have h1 : (Slice.len header != expected) = false := by
      cases hb : (Slice.len header != expected)
      · rfl
      · exfalso; apply hcond1; simp [hb]
    have h2' : Slice.len header = expected := by simpa using h1
    simpa [Slice.len_val] using congrArg UScalar.val h2'
  have hexp_le : expected.val ≤ max_len.val := by
    have h1 : ¬ max_len < expected := fun hlt => hcond1 (by simp [hlt])
    have := mt (TcpLayerArrive.uscalar_lt_iff max_len expected).mpr h1
    omega
  obtain ⟨i1, hi1, h'⟩ := bind_ok_inv h; clear h; rename' h' => h
  have hi1v : i1.val = max_len.val - expected.val := (sub_ok _ _ _ hi1).2
  obtain ⟨hcond2, h'⟩ := ite_some_inv h; clear h; rename' h' => h
  have hpay_le : expected.val + payload.val ≤ max_len.val := by
    have := mt (TcpLayerArrive.uscalar_lt_iff i1 payload).mpr hcond2
    omega
  have hob_len : (TcpSegmentRfc.optBytesR o.options).length =
      (if timestamps.isSome then 10 else 0) := by
    clear h
    cases timestamps with
    | none => simp [o, estSummary_optBytesR_none]
    | some p => obtain ⟨v, e⟩ := p; simp [o, estSummary_optBytesR_some, Wire.beBytes]
  have hhl_out : TcpSegmentRfc.HlOut net o 0 payload.val (some (Slice.len header)) := by
    clear h
    simp only [TcpSegmentRfc.HlOut, Slice.len_val, hlen_eq, hob_len, ← hmlv]
    cases hts : timestamps <;> simp only [hts, Option.isSome_none, Option.isSome_some,
        Bool.false_eq_true, ↓reduceIte] at hexpv ⊢ <;>
      refine ⟨estSummary_sack_len _, by omega, by omega, by omega⟩
  simp only [lift, bind_ok] at h
  obtain ⟨i3, hi3, h'⟩ := bind_ok_inv h; clear h; rename' h' => h
  obtain ⟨i5, hi5, h'⟩ := bind_ok_inv h; clear h; rename' h' => h
  obtain ⟨i6, hi6, h'⟩ := bind_ok_inv h; clear h; rename' h' => h
  obtain ⟨i8, hi8, h'⟩ := bind_ok_inv h; clear h; rename' h' => h
  obtain ⟨header1, hh1, h'⟩ := bind_ok_inv h; clear h; rename' h' => h
  obtain ⟨i10, hi10, h'⟩ := bind_ok_inv h; clear h; rename' h' => h
  obtain ⟨i11, hi11, h'⟩ := bind_ok_inv h; clear h; rename' h' => h
  obtain ⟨i13, hi13, h'⟩ := bind_ok_inv h; clear h; rename' h' => h
  obtain ⟨i14, hi14, h'⟩ := bind_ok_inv h; clear h; rename' h' => h
  obtain ⟨i16, hi16, h'⟩ := bind_ok_inv h; clear h; rename' h' => h
  obtain ⟨i17, hi17, h'⟩ := bind_ok_inv h; clear h; rename' h' => h
  obtain ⟨i19, hi19, h'⟩ := bind_ok_inv h; clear h; rename' h' => h
  obtain ⟨header2, hh2, h'⟩ := bind_ok_inv h; clear h; rename' h' => h
  obtain ⟨header3, hh3, h'⟩ := bind_ok_inv h; clear h; rename' h' => h
  obtain ⟨i20, hi20, h'⟩ := bind_ok_inv h; clear h; rename' h' => h
  obtain ⟨i22, hi22, h'⟩ := bind_ok_inv h; clear h; rename' h' => h
  obtain ⟨i24, hi24, h'⟩ := bind_ok_inv h; clear h; rename' h' => h
  obtain ⟨i26, hi26, h'⟩ := bind_ok_inv h; clear h; rename' h' => h
  obtain ⟨i28, hi28, h'⟩ := bind_ok_inv h; clear h; rename' h' => h
  obtain ⟨i30, hi30, h'⟩ := bind_ok_inv h; clear h; rename' h' => h
  obtain ⟨i31, hi31, h'⟩ := bind_ok_inv h; clear h; rename' h' => h
  obtain ⟨sum0, hsum0, h'⟩ := bind_ok_inv h; clear h; rename' h' => h
  obtain ⟨⟨header4, sum1⟩, hts_step, h'⟩ := bind_ok_inv h; clear h; rename' h' => h
  obtain ⟨sum', hsum', h'⟩ := bind_ok_inv h; clear h; rename' h' => h
  obtain ⟨hs_eq, hh4_eq⟩ := Prod.mk.inj (ok_inj h)
  clear h
  obtain rfl := Option.some.inj hs_eq
  subst hh4_eq
  have hi11v : i11.val = expected.val / 4 := div4_usize_ok _ _ hi11
  have hh3_h20 : header3.val = TcpSegmentRfc.wr header.val 0 (TcpSegmentRfc.h20 o expected.val) := by
    have hi3v : i3.val = src.val * 281474976710656 := by
      have := shl64_ok _ 48#i32 48 rfl (by decide) _ hi3; rw [hfrom16] at this; omega
    have hi5v : i5.val = dst.val * 4294967296 := by
      have := shl64_ok _ 32#i32 32 rfl (by decide) _ hi5; rw [hfrom16] at this; omega
    have hi8v : i8.val = src.val * 281474976710656 + dst.val * 4294967296 + sq.val := by
      rw [add_ok _ _ _ hi8, add_ok _ _ _ hi6, hi3v, hi5v, hfrom32]
    have hi10v : i10.val = ack.val * 4294967296 := by
      have := shl64_ok _ 32#i32 32 rfl (by decide) _ hi10; rw [hfrom32] at this; omega
    have hi13v : i13.val = expected.val / 4 * 268435456 := by
      have := shl64_ok _ 28#i32 28 rfl (by decide) _ hi13
      rw [cast_usize_u64, hi11v] at this
      rcases hexp_bound with e | e <;> rw [e] at this ⊢ <;> omega
    have hi16v : i16.val = fl.val * 65536 := by
      have := shl64_ok _ 16#i32 16 rfl (by decide) _ hi16; rw [hfrom8] at this; omega
    have hi19v : i19.val = ack.val * 4294967296 + expected.val / 4 * 268435456 + fl.val * 65536 + win.val := by
      rw [add_ok _ _ _ hi19, add_ok _ _ _ hi17, add_ok _ _ _ hi14, hi10v, hi13v, hi16v, hfrom16]
    have hh1_val : header1.val = TcpSegmentRfc.wr header.val 0 (Wire.beBytes 8 i8.val) := by
      obtain ⟨z, hz, hzv⟩ := ok_of_spec (TcpSegmentRfc.put64_spec header 0#usize i8 (by simp only [hlen_eq]; rcases hexp_bound with e | e <;> simp [e]))
      rw [hh1] at hz; rw [ok_inj hz]; exact hzv
    have hh1_len : header1.length = expected.val := by
      show header1.val.length = expected.val
      have hhl : header.val.length = expected.val := hlen_eq
      rw [hh1_val, TcpSegmentRfc.wr_length _ _ _ (by simp only [Wire.beBytes, List.length_cons, List.length_nil, hhl]; rcases hexp_bound with e | e <;> omega)]; exact hhl
    have hh2_val : header2.val = TcpSegmentRfc.wr header1.val 8 (Wire.beBytes 8 i19.val) := by
      obtain ⟨z, hz, hzv⟩ := ok_of_spec (TcpSegmentRfc.put64_spec header1 8#usize i19 (by simp only [hh1_len]; rcases hexp_bound with e | e <;> simp [e]))
      rw [hh2] at hz; rw [ok_inj hz]; exact hzv
    have hh2_len : header2.length = expected.val := by
      show header2.val.length = expected.val
      have hhl : header1.val.length = expected.val := hh1_len
      rw [hh2_val, TcpSegmentRfc.wr_length _ _ _ (by simp only [Wire.beBytes, List.length_cons, List.length_nil, hhl]; rcases hexp_bound with e | e <;> omega)]; exact hhl
    have hh3_val : header3.val = TcpSegmentRfc.wr header2.val 16 (Wire.beBytes 4 0) := by
      obtain ⟨z, hz, hzv⟩ := ok_of_spec (TcpSegmentRfc.put32_spec header2 16#usize 0#u32 (by simp only [hh2_len]; rcases hexp_bound with e | e <;> simp [e]))
      rw [hh3] at hz; rw [ok_inj hz]; exact hzv
    rw [hh3_val, hh2_val, hh1_val]
    exact est_fixed_bytes header.val o expected.val rfl hlen_eq hexp_bound i8.val i19.val hi8v hi19v
  have hi20v : i20.val = expected.val + payload.val := add_ok _ _ _ hi20
  have hi28v : i28.val = expected.val / 4 * 4096 := by
    have := shl64_ok _ 12#i32 12 rfl (by decide) _ hi28
    rw [cast_usize_u64, hi11v] at this
    rcases hexp_bound with e | e <;> rw [e] at this ⊢ <;> omega
  have hsum0v : sum0.val = pc.val + (expected.val + payload.val) +
      (src.val + dst.val + sq.val + ack.val + (expected.val / 4 * 4096 + fl.val) + win.val) := by
    rw [add_ok _ _ _ hsum0, add_ok _ _ _ hi31, add_ok _ _ _ hi30, add_ok _ _ _ hi26,
      add_ok _ _ _ hi24, add_ok _ _ _ hi22, hbs, cast_usize_u64, hi20v, hfrom32, hfrom32,
      hi28v, hfrom8, hfrom16]
    omega
  obtain ⟨ps, hps, hps_mod, hps_ge, hps_wge, _⟩ := ok_of_spec
    (TcpSegmentRfc.pseudo_sum_spec net i20 (by omega))
  have hps_val : ps.val = pc.val + (expected.val + payload.val) := by
    unfold fictionet_proto_tcp.segment.pseudo_sum at hps
    rw [hpc, bind_ok] at hps
    simp only [lift, bind_ok] at hps
    rw [add_ok _ _ _ hps, cast_usize_u64, hi20v]
  rw [hi20v] at hps_mod hps_wge
  rw [hps_val] at hps_mod hps_ge
  have hfix_mod := est_fixed_sum_mod o expected.val rfl hexp_bound
  have hW := TcpSegmentRfc.words16_hdrR net o [] (expected.val + payload.val) expected.val
  have hhdr_fin : header4.val = TcpSegmentRfc.hdrR o [] expected.val ∧
      sum1.val % 65535 = (Wire.words16 (TcpSegmentRfc.pseudoBytes net (expected.val + payload.val) ++
        TcpSegmentRfc.hdrR o [] expected.val)).sum % 65535 ∧
      6 ≤ sum1.val := by
    cases timestamps with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hts_step hexpv hW
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hts_step)
      have hhdr : header3.val = TcpSegmentRfc.hdrR o [] 20 := by
        rw [hh3_h20, hexpv]
        have hlen20 : header.val.length = 20 := hlen_eq.trans hexpv
        simp only [TcpSegmentRfc.wr, List.take_zero, List.nil_append, TcpSegmentRfc.h20_length,
          Nat.zero_add, List.drop_of_length_le (by omega : header.val.length ≤ 20), List.append_nil]
        simp [TcpSegmentRfc.hdrR, o, estSummary_optBytesR_none]
      refine ⟨by rw [hexpv]; exact hhdr, ?_, by omega⟩
      rw [hW, hsum0v]
      simp only [o, estSummary_optBytesR_none, TcpSegmentRfc.wt, Nat.add_zero]
      exact add_mod2 hps_mod hfix_mod
    | some p =>
      obtain ⟨val, echo⟩ := p
      simp only [Option.isSome_some, ↓reduceIte] at hts_step hexpv hW
      have hval_lt : val.val < 4294967296 := by have := val.hBounds; simpa using this
      have hecho_lt : echo.val < 4294967296 := by have := echo.hBounds; simpa using this
      obtain ⟨i33, hi33, hts'⟩ := bind_ok_inv hts_step; clear hts_step; rename' hts' => hts_step
      obtain ⟨i35, hi35, hts'⟩ := bind_ok_inv hts_step; clear hts_step; rename' hts' => hts_step
      obtain ⟨i36, hi36, hts'⟩ := bind_ok_inv hts_step; clear hts_step; rename' hts' => hts_step
      obtain ⟨i37, hi37, hts'⟩ := bind_ok_inv hts_step; clear hts_step; rename' hts' => hts_step
      obtain ⟨i39, hi39, hts'⟩ := bind_ok_inv hts_step; clear hts_step; rename' hts' => hts_step
      obtain ⟨header5, hh5, hts'⟩ := bind_ok_inv hts_step; clear hts_step; rename' hts' => hts_step
      obtain ⟨i41, hi41, hts'⟩ := bind_ok_inv hts_step; clear hts_step; rename' hts' => hts_step
      obtain ⟨header6, hh6, hts'⟩ := bind_ok_inv hts_step; clear hts_step; rename' hts' => hts_step
      obtain ⟨i43, hi43, hts'⟩ := bind_ok_inv hts_step; clear hts_step; rename' hts' => hts_step
      obtain ⟨i45, hi45, hts'⟩ := bind_ok_inv hts_step; clear hts_step; rename' hts' => hts_step
      obtain ⟨sum2, hsum2, hts'⟩ := bind_ok_inv hts_step; clear hts_step; rename' hts' => hts_step
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hts_step)
      clear hts_step
      have hhead : fictionet_proto_tcp.segment.TIMESTAMPS_HEAD.val = 2058 := by
        simp [fictionet_proto_tcp.segment.TIMESTAMPS_HEAD]
      have hhdr : header6.val = TcpSegmentRfc.hdrR o [] 32 := by
        have hi33v : i33.val = 2058 * 281474976710656 := by
          have := shl64_ok _ 48#i32 48 rfl (by decide) _ hi33; rw [hhead] at this; omega
        have hi35v : i35.val = val.val * 65536 := by
          have := shl64_ok _ 16#i32 16 rfl (by decide) _ hi35; rw [hfrom32] at this; omega
        have hi37v : i37.val = echo.val / 65536 := by
          have := shr32_ok _ 16#i32 16 rfl (by decide) _ hi37; simpa using this
        have hi39v : i39.val = 2058 * 281474976710656 + val.val * 65536 + echo.val / 65536 := by
          rw [add_ok _ _ _ hi39, add_ok _ _ _ hi36, hi33v, hi35v, hfrom32, hi37v]
        have hand_echo : (echo &&& 65535#u32).val = echo.val % 65536 := by
          rw [UScalar.val_and]; change echo.val &&& (2 ^ 16 - 1) = echo.val % 2 ^ 16
          exact Nat.and_two_pow_sub_one_eq_mod _ _
        have hi41v : i41.val = echo.val % 65536 * 65536 := by
          have := shl32_ok _ 16#i32 16 rfl (by decide) _ hi41; rw [hand_echo] at this; omega
        have hlen32 : header.val.length = 32 := hlen_eq.trans hexpv
        have hh3_len : header3.length = 32 := by
          show header3.val.length = 32
          rw [hh3_h20, TcpSegmentRfc.wr_length _ _ _ (by simp only [TcpSegmentRfc.h20_length, hlen32]; omega)]
          exact hlen32
        have hh5_val : header5.val = TcpSegmentRfc.wr header3.val 20 (Wire.beBytes 8 i39.val) := by
          obtain ⟨z, hz, hzv⟩ := ok_of_spec (TcpSegmentRfc.put64_spec header3 20#usize i39 (by simp [hh3_len]))
          rw [hh5] at hz; rw [ok_inj hz]; exact hzv
        have hh5_len : header5.length = 32 := by
          show header5.val.length = 32
          have h3l : header3.val.length = 32 := hh3_len
          rw [hh5_val, TcpSegmentRfc.wr_length _ _ _ (by simp [Wire.beBytes, h3l])]; exact h3l
        have hh6_val : header6.val = TcpSegmentRfc.wr header5.val 28 (Wire.beBytes 4 i41.val) := by
          obtain ⟨z, hz, hzv⟩ := ok_of_spec (TcpSegmentRfc.put32_spec header5 28#usize i41 (by simp [hh5_len]))
          rw [hh6] at hz; rw [ok_inj hz]; exact hzv
        rw [hh6_val, hh5_val, hh3_h20, hexpv]
        exact est_ts_bytes header.val o val echo rfl hlen32 i39.val i41.val hi39v hi41v
      have hsum2v : sum2.val = sum0.val + (2058 + val.val + echo.val) := by
        rw [add_ok _ _ _ hsum2, add_ok _ _ _ hi45, add_ok _ _ _ hi43, hhead, hfrom32, hfrom32]
      have hts_mod := est_ts_sum_mod val echo
      refine ⟨by rw [hexpv]; exact hhdr, ?_, by omega⟩
      rw [hW, hsum2v, hsum0v]
      simp only [o, TcpSegmentRfc.wt, Nat.add_zero]
      exact add_mod3 hps_mod hfix_mod hts_mod
  obtain ⟨hh4_hdr, hsum1_mod, hsum1_ge⟩ := hhdr_fin
  refine ⟨hhl_out, by rw [hlen_eq]; exact hh4_hdr, ?_⟩
  rw [hlen_eq, hh4_hdr]
  obtain ⟨t, ht, hth⟩ := ok_of_spec (CodecMeaning.holds_of_total sum1
    (TcpSegmentRfc.pseudoBytes net (expected.val + payload.val) ++ TcpSegmentRfc.hdrR o [] expected.val)
    (by rw [List.length_append, hdrR_length o [] expected.val (by
          cases hts : timestamps <;> simp only [hts, Option.isSome_none, Option.isSome_some,
            Bool.false_eq_true, ↓reduceIte] at hexpv hob_len <;> simp [hob_len, hexpv])]
        have := TcpSegmentRfc.pseudoBytes_even net (expected.val + payload.val)
        rcases hexp_bound with e | e <;> omega)
    (CodecMeaning.foldCarries_congr hsum1_mod (by rw [hW]; omega)))
  rw [hsum'] at ht
  rw [ok_inj ht]
  exact hth

/-- Given a header `(sum, s2)` matching `HlOut`, `hdrR`, and `Holds` (from either
`segment.begin_established` or `segment.begin`), finishing `write`'s text-copy and
`seal` steps yields `rfc/tcp`'s encoding of `segOf o [] payload`. -/
theorem finish_write_ok (c : conn.Conn B E) (b : output.Built) (o : fictionet_proto_tcp.segment.Outgoing)
    (out out' s1 s2 : Slice U8) (back : Slice U8 → Slice U8) (text : Usize)
    (sum : fictionet_codec.checksum.Internet)
    (hol : out.length = b.header.val + text.val)
    (htv : text.val = b.plan.text.val % 2 ^ System.Platform.numBits)
    (hsz : b.plan.text.val % 2 ^ System.Platform.numBits + 8 ≤ Usize.max)
    (hs1l : s1.length = b.header.val)
    (hback : ∀ s', (back s').val = out.val.setSlice! 0 s'.val)
    (hhl : TcpSegmentRfc.HlOut c.ends.network o 0 text.val (some (Slice.len s1)))
    (hs2v : s2.val = TcpSegmentRfc.hdrR o [] s1.length)
    (hsum : CodecMeaning.Holds sum (TcpSegmentRfc.pseudoBytes c.ends.network (s1.length + text.val) ++ s2.val))
    (hbuf : ∃ st, iR.as_ref c.send_buffer.storage = ok st)
    (h : (do
      let (out1, sum1) ←
        if text > 0#usize then do
          let i5 ← seq.sub0 b.plan.seq c.incarnation.send.una
          let (s4, index_mut_back1) ←
            core.slice.index.Slice.index_mut
              (core.slice.index.SliceIndexRangeFromUsizeSlice U8) (back s2)
              { start := b.header }
          let (s5, s6) ← output.Conn.copy_text iR iM eR eM c sum (UScalar.cast .Usize i5) s4
          ok (index_mut_back1 s6, s5)
        else ok (back s2, sum)
      let (s4, index_mut_back1) ←
        core.slice.index.Slice.index_mut
          (core.slice.index.SliceIndexRangeToUsizeSlice U8) out1
          { «end» := b.header }
      let s5 ← fictionet_proto_tcp.segment.seal s4 sum1
      ok (true, index_mut_back1 s5)) = ok (true, out')) :
    ∃ (st : Slice U8) (s : TcpProtoSpec.Segment),
      iR.as_ref c.send_buffer.storage = ok st ∧
      ⟪out'.val⟫ = TcpProtoSpec.WireRoundTrip.encode net⟦c.ends.network⟧ s ∧
      TcpProtoSpec.Encodes net⟦c.ends.network⟧ (TcpProtoSpec.WireRoundTrip.sent net⟦c.ends.network⟧ s)
        ⟪out'.val⟫ ∧
      s.header.seq = UInt32.ofNat o.sequence.val ∧
      s.header.ack = UInt32.ofNat o.acknowledgment.val ∧
      s.header.flags = TcpProtoSpec.Flags.ofNat o.flags.val ∧
      s.data.length = b.plan.text.val % 2 ^ System.Platform.numBits ∧
      s.data = ⟪((st.val ++ st.val).drop
          (if c.send_buffer.start.val + (b.plan.seq.val - c.incarnation.send.una.val) % 2 ^ System.Platform.numBits <
              st.length
            then c.send_buffer.start.val + (b.plan.seq.val - c.incarnation.send.una.val) % 2 ^ System.Platform.numBits
            else c.send_buffer.start.val + (b.plan.seq.val - c.incarnation.send.una.val) % 2 ^ System.Platform.numBits -
              st.length)).take
          (b.plan.text.val % 2 ^ System.Platform.numBits)⟫ := by
  have hs2l : s2.val.length = b.header.val := by
    rw [hs2v, hdrR_length _ _ _ (by
      simp only [TcpSegmentRfc.HlOut, Slice.len_val] at hhl
      simp only [List.length_nil]; omega)]
    exact hs1l
  have hout1_base : (back s2).val = s2.val ++ out.val.drop b.header.val := by
    rw [hback]; unfold List.setSlice!
    simp only [List.take_zero, List.nil_append, Nat.zero_add]
    rw [show min s2.val.length (out.val.length - 0) = b.header.val by
      simp only [Slice.length] at hol; omega, List.take_of_length_le (by omega)]
  obtain ⟨⟨out1, sum1⟩, hmid, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  -- Both text > 0 and text = 0 yield a payload slice `s4` of length `text.val` with `out1 = s2 ++ s4` and `sum1 = foldl s4 sum`.
  have hmid_facts : ∃ (st : Slice U8) (s4 : Slice U8),
      iR.as_ref c.send_buffer.storage = ok st ∧
      out1.val = s2.val ++ s4.val ∧
      s4.val.length = text.val ∧
      sum1 = s4.val.foldl CodecMeaning.ibyte sum ∧
      s4.val = ((st.val ++ st.val).drop
        (if c.send_buffer.start.val + (b.plan.seq.val - c.incarnation.send.una.val) % 2 ^ System.Platform.numBits <
            st.length
          then c.send_buffer.start.val + (b.plan.seq.val - c.incarnation.send.una.val) % 2 ^ System.Platform.numBits
          else c.send_buffer.start.val + (b.plan.seq.val - c.incarnation.send.una.val) % 2 ^ System.Platform.numBits -
            st.length)).take text.val := by
    split at hmid
    · obtain ⟨i2, hi2, hmid⟩ := bind_ok_inv hmid
      obtain ⟨i2', hi2', hi2v⟩ := ok_of_spec (sub0_spec b.plan.seq c.incarnation.send.una)
      rw [hi2] at hi2'
      obtain rfl := ok_inj hi2'
      obtain ⟨⟨s3, back1⟩, hs3, hmid⟩ := bind_ok_inv hmid
      obtain ⟨⟨s3', back1'⟩, hs3', hs3v, hs3l, hback1⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec { start := b.header }
          (back s2) (by show b.header.val ≤ (back s2).val.length; rw [hout1_base]; simp; omega))
      rw [Slice.index_mut_SliceIndexRangeFromUsizeSliceInst, hs3'] at hs3
      obtain ⟨e3, e4⟩ := Prod.mk.inj (ok_inj hs3)
      subst e3 e4
      obtain ⟨⟨sum1', s4⟩, hct, hmid⟩ := bind_ok_inv hmid
      obtain ⟨e5, e6⟩ := Prod.mk.inj (ok_inj hmid)
      subst e5 e6
      have hs3val : s3'.val = out.val.drop b.header.val := by
        have : s3'.val = (back s2).val.drop b.header.val := hs3v
        rw [this, hout1_base, List.drop_left' hs2l]
      have hs3len : s3'.length = text.val := by
        show s3'.val.length = _
        rw [hs3val, List.length_drop]; simp only [Slice.length] at hol; omega
      obtain ⟨st, hst, hs4v, hs4l, hsum1⟩ := copy_text_facts iR iM eR eM _ _ _ _ _ _
        (by rw [hs3len, htv]; exact hsz) hct
      have hs4len : s4.val.length = text.val := by rw [hs4l, hs3len]
      have hback1' : ∀ s', (back1' s').val = (back s2).val.setSlice! b.header.val s'.val := hback1
      have hout2 : (back1' s4).val = s2.val ++ s4.val := by
        rw [hback1', hout1_base, CodecMeaning.setSlice_eq _ _ _ (by simp; simp only [Slice.length] at hol; omega),
          List.take_left' hs2l, List.drop_eq_nil_of_le (by simp; simp only [Slice.length] at hol; omega),
          List.append_nil]
      have hoff : (UScalar.cast UScalarTy.Usize i2).val =
          (b.plan.seq.val - c.incarnation.send.una.val) % 2 ^ System.Platform.numBits := by
        rw [UScalar.cast_val_eq, hi2v]; rfl
      refine ⟨st, s4, hst, hout2, hs4len, hsum1, by rw [hs4v, hs3len, hoff]⟩
    · rename_i hle0
      have ht0 : text.val = 0 := by
        have := mt (TcpLayerArrive.uscalar_lt_iff 0#usize text).mpr hle0
        change ¬ 0 < text.val at this; omega
      obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hmid)
      subst e1 e2
      obtain ⟨st, hst⟩ := hbuf
      have hdrop0 : out.val.drop b.header.val = [] :=
        List.drop_eq_nil_of_le (by simp only [Slice.length] at hol; omega)
      refine ⟨st, (Std.Array.empty U8).to_slice, hst, ?_, ?_, ?_, ?_⟩
      · rw [hout1_base, hdrop0]; simp [Std.Array.empty]
      · simp [Std.Array.empty, ht0]
      · simp [Std.Array.empty]
      · simp [Std.Array.empty, ht0]
  obtain ⟨st, s4, hst, hout2, hs4len, hsum1, hs4v⟩ := hmid_facts
  obtain ⟨⟨s5, back2⟩, hs5, h⟩ := bind_ok_inv h
  obtain ⟨⟨s5', back2'⟩, hs5', hs5v, hs5l, hback2⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := b.header }
      out1 (by show b.header.val ≤ out1.val.length; rw [hout2]; simp; omega))
  rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs5'] at hs5
  obtain ⟨e5, e6⟩ := Prod.mk.inj (ok_inj hs5)
  subst e5 e6
  have hs52 : s5' = s2 := by
    apply Slice.ext
    have : s5'.val = out1.val.slice 0 b.header.val := hs5v
    rw [this, hout2, List.slice]
    simp only [List.drop_zero, Nat.sub_zero]
    rw [List.take_left' hs2l]
  obtain ⟨s6, hs6, h⟩ := bind_ok_inv h
  rw [hs52] at hs6
  have hs6l : s6.val.length = b.header.val := by
    have := seal_length _ _ _ (by
      show 18 ≤ s2.val.length; rw [hs2l]
      simp only [TcpSegmentRfc.HlOut, Slice.len_val] at hhl; omega) hs6
    exact this.trans hs2l
  obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj h)
  have hback2' : ∀ s', (back2' s').val = out1.val.setSlice! 0 s'.val := hback2
  have hout3 : (back2' s6).val = s6.val ++ s4.val := by
    rw [hback2', hout2]; unfold List.setSlice!
    simp only [List.take_zero, List.nil_append, Nat.zero_add, List.length_append]
    rw [show min s6.val.length (s2.val.length + s4.val.length - 0) = b.header.val by omega,
      List.take_of_length_le (by omega), List.drop_left' hs2l]
  -- Finish encoding and Encodes from Holds + seal + encode_eq.
  have hh3 := CodecMeaning.holds_foldl s4.val _ _ hsum
  rw [← hsum1] at hh3
  obtain ⟨csum, hcsum_ok, hcsum_val⟩ := ok_of_spec (CodecMeaning.value_holds _ _ hh3)
  have hs2_len : s2.length = b.header.val := hs2l
  have h16 : (16#usize : Usize).val = 16 := rfl
  obtain ⟨sealed, hseal_ok, hseal_val⟩ := ok_of_spec
    (TcpSegmentRfc.put16_spec s2 16#usize csum (by
      simp only [TcpSegmentRfc.HlOut, Slice.len_val] at hhl; omega))
  have hseal_eq : fictionet_proto_tcp.segment.seal s2 sum1 = ok sealed := by
    unfold fictionet_proto_tcp.segment.seal; rw [hcsum_ok, bind_ok]; exact hseal_ok
  rw [hs6] at hseal_eq
  obtain rfl := ok_inj hseal_eq
  have hhl' := hhl
  simp only [TcpSegmentRfc.HlOut, Slice.len_val] at hhl'
  obtain ⟨hs_sack, hL_opt, hlen_opt, hmax_opt⟩ := hhl'
  have henc : ⟪(s6.val ++ s4.val)⟫ =
      TcpProtoSpec.WireRoundTrip.encode net⟦c.ends.network⟧ (TcpSegmentRfc.segOf o [] s4.val) := by
    have hx0 : TcpSegmentRfc.tb ([] : List U8) = TcpProtoSpec.WireRoundTrip.optionBytes [] := rfl
    rw [hseal_val, hcsum_val, hs2v, h16, ← hs4len]
    unfold TcpSegmentRfc.hdrR
    exact TcpSegmentRfc.encode_eq c.ends.network o [] [] s4.val hx0 hs_sack (by simpa using hL_opt)
      s1.length (by simpa using hlen_opt)
  have hencs : TcpProtoSpec.Encodes net⟦c.ends.network⟧
      (TcpProtoSpec.WireRoundTrip.sent net⟦c.ends.network⟧ (TcpSegmentRfc.segOf o [] s4.val))
      ⟪(s6.val ++ s4.val)⟫ := by
    rw [henc]
    have hal := TcpSegmentRfc.area_length o [] [] rfl hs_sack
    simp only [List.append_nil, List.length_nil] at hal
    apply TcpProtoSpec.WireRoundTrip.encode_encodes
    · refine ⟨?_, ?_⟩
      · intro x hxm
        simp only [TcpSegmentRfc.segOf, List.append_nil] at hxm
        exact TcpSegmentRfc.optsOf_encodable _ hs_sack x hxm
      · simp only [TcpSegmentRfc.segOf, List.append_nil]; rw [hal]; omega
    · simp only [TcpSegmentRfc.segOf, List.append_nil, TcpSegmentRfc.tb_length,
        TcpProtoSpec.fixedHeaderLen]
      rw [hal, hs4len]
      exact Nat.le_trans (by omega) hmax_opt
  refine ⟨st, TcpSegmentRfc.segOf o [] s4.val, hst, by rw [hout3]; exact henc,
    by rw [hout3]; exact hencs, rfl, rfl, rfl, by simp [TcpSegmentRfc.segOf, TcpSegmentRfc.tb, hs4len, htv],
    by simp only [TcpSegmentRfc.segOf, TcpSegmentRfc.tb]; rw [hs4v, htv]⟩

/-- What `write` writes: `rfc/tcp`'s encoding of the segment of the built
header and the text from its place in the send buffer. -/
theorem write_facts (c : conn.Conn B E) (b : output.Built) (out out' : Slice U8)
    (hsz : b.plan.text.val % 2 ^ System.Platform.numBits + 8 ≤ Usize.max)
    (hsum : ∃ pc, fictionet_proto_tcp.segment.pseudo_const c.ends.network = ok pc ∧
      c.tx_base_sum.val = pc.val + c.ends.local_port.val + c.ends.remote_port.val)
    (hml : fictionet_proto_tcp.segment.max_segment_len c.ends.network = ok c.tx_max_len)
    (hbuf : ∃ st, iR.as_ref c.send_buffer.storage = ok st)
    (h : output.Conn.write iR iM eR eM c b out = ok (true, out')) :
    ∃ (st : Slice U8) (s : TcpProtoSpec.Segment),
      iR.as_ref c.send_buffer.storage = ok st ∧
      ⟪out'.val⟫ = TcpProtoSpec.WireRoundTrip.encode net⟦c.ends.network⟧ s ∧
      TcpProtoSpec.Encodes net⟦c.ends.network⟧ (TcpProtoSpec.WireRoundTrip.sent net⟦c.ends.network⟧ s)
        ⟪out'.val⟫ ∧
      s.header.seq = UInt32.ofNat b.plan.seq.val ∧
      (b.plan.flags.val.testBit 4 = true → s.header.ack = UInt32.ofNat c.incarnation.recv.next.val) ∧
      s.header.flags.ack = (TcpProtoSpec.Flags.ofNat b.plan.flags.val).ack ∧
      s.header.flags.syn = (TcpProtoSpec.Flags.ofNat b.plan.flags.val).syn ∧
      s.header.flags.fin = (TcpProtoSpec.Flags.ofNat b.plan.flags.val).fin ∧
      s.data.length = b.plan.text.val % 2 ^ System.Platform.numBits ∧
      s.data = ⟪((st.val ++ st.val).drop
          (if c.send_buffer.start.val + (b.plan.seq.val - c.incarnation.send.una.val) % 2 ^ System.Platform.numBits <
              st.length
            then c.send_buffer.start.val + (b.plan.seq.val - c.incarnation.send.una.val) % 2 ^ System.Platform.numBits
            else c.send_buffer.start.val + (b.plan.seq.val - c.incarnation.send.una.val) % 2 ^ System.Platform.numBits -
              st.length)).take
          (b.plan.text.val % 2 ^ System.Platform.numBits)⟫ := by
  unfold output.Conn.write at h
  simp only [lift, bind_ok] at h
  have htv : (UScalar.cast UScalarTy.Usize b.plan.text).val =
      b.plan.text.val % 2 ^ System.Platform.numBits := by
    rw [UScalar.cast_val_eq]; rfl
  generalize ht : UScalar.cast UScalarTy.Usize b.plan.text = text at h htv
  obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
  have hi1v := add_ok _ _ _ hi1
  split at h
  · simp at h
  rename_i hne
  have hol : out.length = b.header.val + text.val := by
    have : (↑out : List U8).length = i1.val := by simpa using hne
    show out.val.length = _
    rw [this, hi1v]
  obtain ⟨nf, -, h⟩ := bind_ok_inv h
  split at h
  · -- Full-header path via `begin_syn` → `segment.begin`.
    obtain ⟨⟨s1, back⟩, hs1, h⟩ := bind_ok_inv h
    obtain ⟨⟨s1', back'⟩, hs1', hs1v, hs1l, hback⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := b.header } out
        (by show b.header.val ≤ out.length; omega))
    rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs1'] at hs1
    obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hs1)
    subst e1 e2
    obtain ⟨⟨osum, s2⟩, hbeg, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    split at h
    · simp at h
    rename_i sum
    unfold output.Conn.begin_syn at hbeg
    obtain ⟨o, ho, hbeg⟩ := bind_ok_inv hbeg
    simp only [lift, bind_ok] at hbeg
    obtain ⟨osq, ofl, oack⟩ := outgoing_facts iR iM eR eM c b.plan b.window o ho
    have hemp : ((Std.Array.empty U8).to_slice).val = [] := by simp [Std.Array.empty]
    obtain ⟨r0, hr0, hp0⟩ := ok_of_spec (TcpSegmentRfc.begin_spec c.ends.network o
      (Std.Array.empty U8).to_slice s1' text)
    rw [hbeg] at hr0
    obtain rfl := ok_inj hr0
    simp only [hemp] at hp0
    obtain ⟨hhl, hs2v, hhs⟩ := hp0
    obtain ⟨st, s, hst, henc, hencs, hs_seq, hs_ack, hs_fl, hs_len, hs_data⟩ :=
      finish_write_ok iR iM eR eM c b o out out' s1' s2 back' text sum hol htv hsz hs1l hback hhl hs2v hhs hbuf h
    refine ⟨st, s, hst, henc, hencs, ?_, ?_, ?_, ?_, ?_, hs_len, hs_data⟩
    · rw [hs_seq, TcpLayerArrive.ofNat32_eq, osq]; simp
    · intro hb; rw [hs_ack, TcpLayerArrive.ofNat32_eq, oack hb]; simp
    · rw [hs_fl]; exact ofl 4 (Or.inr (Or.inr rfl))
    · rw [hs_fl]; exact ofl 1 (Or.inr (Or.inl rfl))
    · rw [hs_fl]; exact ofl 0 (Or.inl rfl)
  · -- Established (non-full-header) fast path via `begin_established`.
    obtain ⟨⟨c1, ack⟩, hack, h⟩ := bind_ok_inv h
    have hc1 : c1 = c ∧ (b.plan.flags.val.testBit 4 = true → ack.val = c.incarnation.recv.next.val % 4294967296) := by
      by_cases hbit : b.plan.flags.val.testBit 4 = true
      · have hne_ack : b.plan.flags &&& arrive.ACK ≠ 0#u8 := by
          intro e
          have := congrArg UScalar.val e
          rw [UScalar.val_and] at this
          have h16 : (arrive.ACK : U8).val = 2 ^ 4 := by simp [arrive.ACK]
          rw [h16, Nat.and_two_pow, hbit] at this; simp at this
        have hc_ack : (b.plan.flags &&& arrive.ACK != 0#u8) = true := by simpa using hne_ack
        rw [hc_ack] at hack; simp only [↓reduceIte] at hack
        obtain ⟨a1, ha1, hack⟩ := bind_ok_inv hack
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hack)
        exact ⟨rfl, fun _ => wire_val _ _ ha1⟩
      · split at hack
        · obtain ⟨_, _, hack⟩ := bind_ok_inv hack
          obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hack)
          exact ⟨rfl, fun h' => absurd h' hbit⟩
        · obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hack)
          exact ⟨rfl, fun h' => absurd h' hbit⟩
    obtain ⟨hc1e, hack_val⟩ := hc1
    subst c1
    obtain ⟨⟨st0, b0⟩, hstb, h⟩ := bind_ok_inv h
    have hst0 : st0 = c.incarnation.agreed.stamps := by
      cases hc : c.incarnation.agreed.stamps <;> rw [hc] at hstb <;> exact (Prod.mk.inj (ok_inj hstb)).1.symm
    subst hst0
    simp only [uncurry_apply_pair] at h
    obtain ⟨timestamps, -, h⟩ := bind_ok_inv h
    obtain ⟨sq, hsq, h⟩ := bind_ok_inv h
    obtain ⟨⟨s1, back⟩, hs1, h⟩ := bind_ok_inv h
    obtain ⟨⟨s1', back'⟩, hs1', hs1v, hs1l, hback⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := b.header } out
        (by show b.header.val ≤ out.length; omega))
    rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs1'] at hs1
    obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hs1)
    subst e1 e2
    obtain ⟨⟨osum, s2⟩, hbeg, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    split at h
    · simp at h
    rename_i sum
    obtain ⟨pc, hpc, hbs⟩ := hsum
    obtain ⟨hhl, hs2v, hhs⟩ := begin_established_spec c.ends.network c.tx_base_sum pc c.tx_max_len
      c.ends.local_port c.ends.remote_port sq ack b.plan.flags b.window timestamps s1' text sum s2
      hpc hbs hml hbeg
    obtain ⟨st, s, hst, henc, hencs, hs_seq, hs_ack, hs_fl, hs_len, hs_data⟩ :=
      finish_write_ok iR iM eR eM c b _ out out' s1' s2 back' text sum hol htv hsz hs1l hback hhl hs2v hhs hbuf h
    refine ⟨st, s, hst, henc, hencs, ?_, ?_, by rw [hs_fl], by rw [hs_fl], by rw [hs_fl], hs_len,
      hs_data⟩
    · rw [hs_seq, TcpLayerArrive.ofNat32_eq, wire_val _ _ hsq]; simp
    · intro hb; rw [hs_ack, TcpLayerArrive.ofNat32_eq, hack_val hb]; simp

end plan

/-! ## The top theorem -/

/-- Octets of the translation as the spec's octets. -/
local notation "⟪" l "⟫" => List.map (fun b : U8 => UInt8.ofNat (UScalar.val b)) l

/-- The IP layer of the translation as the spec's. -/
local notation "net⟦" n "⟧" => (match n with
  | fictionet_proto_tcp.segment.Network.V4 s d => TcpProtoSpec.Network.ipv4 (UScalar.bv s) (UScalar.bv d)
  | fictionet_proto_tcp.segment.Network.V6 s d => TcpProtoSpec.Network.ipv6 (UScalar.bv s) (UScalar.bv d))

/-- RFC 9293 section 3.1: the segment written for a plan. For any planned
segment `pl` at or below the highest position sent, of at most a window
plus SYN and FIN of text, that `build` builds and `write` writes, the octets
written are ones `rfc/tcp`'s decoder (`TcpProtoSpec.decode`) decodes to a
segment whose sequence number is the planned position's wire value, whose
acknowledgment number is RCV.NXT's wire value when the ACK bit is set, and
whose text is the send buffer's octets from that position on (the ring's
storage read from `start + (position - SND.UNA)`, less the capacity once
past it, and on round its end), as long as planned. `segment_out_rfc` is
this for the segment `plan` chooses. -/
theorem segment_written_rfc_with_flags {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run)) (c : conn.Conn B E) (pl : output.Plan)
    (b : output.Built) (out out' : Slice U8)
    (hsq : pl.seq.val ≤ c.incarnation.send.max.val)
    (htlt : pl.text.val ≤ 1073741826)
    (hN2 : c.incarnation.send.max.val - c.incarnation.send.una.val ≤ 1073741826)
    (hsum : ∃ pc, fictionet_proto_tcp.segment.pseudo_const c.ends.network = ok pc ∧
      c.tx_base_sum.val = pc.val + c.ends.local_port.val + c.ends.remote_port.val)
    (hml : fictionet_proto_tcp.segment.max_segment_len c.ends.network = ok c.tx_max_len)
    (hbuf : ∃ st, iR.as_ref c.send_buffer.storage = ok st)
    (hbuild : output.Conn.build iR iM eR eM c pl = ok (some b))
    (hw : output.Conn.write iR iM eR eM c b out = ok (true, out')) :
    ∃ s : TcpProtoSpec.Segment,
      TcpProtoSpec.decode net⟦c.ends.network⟧ ⟪out'.val⟫ = .ok s ∧
      s.header.seq = UInt32.ofNat pl.seq.val ∧
      (s.header.flags.ack = true → s.header.ack = UInt32.ofNat c.incarnation.recv.next.val) ∧
      (∃ st, iR.as_ref c.send_buffer.storage = ok st ∧
        s.data = ⟪((st.val ++ st.val).drop
          (if c.send_buffer.start.val + (pl.seq.val - c.incarnation.send.una.val) < st.length
            then c.send_buffer.start.val + (pl.seq.val - c.incarnation.send.una.val)
            else c.send_buffer.start.val + (pl.seq.val - c.incarnation.send.una.val) - st.length)).take
          s.data.length⟫) ∧
      s.data.length = pl.text.val ∧
      s.header.flags.syn = pl.flags.val.testBit 1 ∧
      s.header.flags.fin = pl.flags.val.testBit 0 := by
  have hbp := build_facts iR iM eR eM c pl b hbuild
  have hpow : 4294967296 ≤ 2 ^ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> norm_num
  have hmax : 4294967295 ≤ Usize.max := by
    rw [Usize.max_def]; rcases System.Platform.numBits_eq with e | e <;> simp [Usize.numBits, e]
  obtain ⟨st, s0, hst, henc, hencs, h1, h2, h3, hsyn, hfin, hdl, h4⟩ := write_facts iR iM eR eM c b out out'
    (by rw [hbp, Nat.mod_eq_of_lt (by omega)]; omega) hsum hml hbuf hw
  rw [hbp] at h1 h2 h3 h4 hsyn hfin
  rw [Nat.mod_eq_of_lt (by omega : pl.text.val < 2 ^ System.Platform.numBits),
    Nat.mod_eq_of_lt (by omega : pl.seq.val - c.incarnation.send.una.val < 2 ^ System.Platform.numBits)] at h4
  rw [hbp, Nat.mod_eq_of_lt (by omega : pl.text.val < 2 ^ System.Platform.numBits)] at hdl
  refine ⟨TcpProtoSpec.WireRoundTrip.sent net⟦c.ends.network⟧ s0, hencs.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame]
    exact h1
  · simp only [TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame]
    intro ha
    rw [h3] at ha
    exact h2 ha
  · refine ⟨st, hst, ?_⟩
    simp only [TcpProtoSpec.WireRoundTrip.sent]
    rw [hdl, h4]
  · simp only [TcpProtoSpec.WireRoundTrip.sent]
    exact hdl
  · simp only [TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame]
    simpa only [TcpProtoSpec.Flags.ofNat] using hsyn
  · simp only [TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame]
    simpa only [TcpProtoSpec.Flags.ofNat] using hfin

#print axioms segment_written_rfc_with_flags

/-- The existing decoded-output interface is the projection of the same
source proof with its exact wire flag readbacks retained. -/
theorem segment_written_rfc {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run)) (c : conn.Conn B E) (pl : output.Plan)
    (b : output.Built) (out out' : Slice U8)
    (hsq : pl.seq.val ≤ c.incarnation.send.max.val)
    (htlt : pl.text.val ≤ 1073741826)
    (hN2 : c.incarnation.send.max.val - c.incarnation.send.una.val ≤ 1073741826)
    (hsum : ∃ pc, fictionet_proto_tcp.segment.pseudo_const c.incarnation.ends.network = ok pc ∧
      c.incarnation.tx_base_sum.val = pc.val + c.incarnation.ends.local_port.val + c.incarnation.ends.remote_port.val)
    (hml : fictionet_proto_tcp.segment.max_segment_len c.incarnation.ends.network = ok c.incarnation.tx_max_len)
    (hbuf : ∃ st, iR.as_ref c.send_buffer.storage = ok st)
    (hbuild : output.Conn.build iR iM eR eM c pl = ok (some b))
    (hw : output.Conn.write iR iM eR eM c b out = ok (true, out')) :
    ∃ s : TcpProtoSpec.Segment,
      TcpProtoSpec.decode net⟦c.incarnation.ends.network⟧ ⟪out'.val⟫ = .ok s ∧
      s.header.seq = UInt32.ofNat pl.seq.val ∧
      (s.header.flags.ack = true → s.header.ack = UInt32.ofNat c.incarnation.recv.next.val) ∧
      (∃ st, iR.as_ref c.send_buffer.storage = ok st ∧
        s.data = ⟪((st.val ++ st.val).drop
          (if c.send_buffer.start.val + (pl.seq.val - c.incarnation.send.una.val) < st.length
            then c.send_buffer.start.val + (pl.seq.val - c.incarnation.send.una.val)
            else c.send_buffer.start.val + (pl.seq.val - c.incarnation.send.una.val) - st.length)).take
          s.data.length⟫) ∧
      s.data.length = pl.text.val := by
  obtain ⟨s, decoded, seq, ack, data, length, _, _⟩ := segment_written_rfc_with_flags
    iR iM eR eM c pl b out out' hsq htlt hN2 hsum hml hbuf hbuild hw
  exact ⟨s, decoded, seq, ack, data, length⟩

/-- The native plan alternatives stay within the existing send-window and
outstanding-byte limits, including the single persist probe octet. -/
theorem PlanOk.native_bounds {B E : Type} (c : conn.Conn B E) (pl : output.Plan)
    (hpo : PlanOk c pl)
    (hN : c.incarnation.send.una.val ≤ c.incarnation.send.next.val) (hX : c.incarnation.send.next.val ≤ c.incarnation.send.max.val)
    (hN2 : c.incarnation.send.max.val - c.incarnation.send.una.val ≤ 1073741826)
    (hW : c.incarnation.send.window.val ≤ 1073741824) :
    pl.seq.val ≤ c.incarnation.send.max.val ∧ pl.text.val ≤ 1073741826 ∧
      pl.seq.val + pl.text.val ≤ c.incarnation.send.una.val + 1073741827 := by
  have htlt : pl.text.val ≤ 1073741826 := by
    rcases hpo with ⟨-, h0 | ⟨h1', -⟩ | ⟨h1', -⟩ | limited⟩ |
      ⟨-, h0⟩ | ⟨h0', h1', -, -⟩ | ⟨-, h0, -⟩
    all_goals try omega
    obtain ⟨_, _, _, _, _, _, window, _, _⟩ := limited
    omega
  have hsq : pl.seq.val ≤ c.incarnation.send.max.val := by
    rcases hpo with ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, -, -, e | e⟩ | ⟨e, -, -⟩
    · rw [e]; exact hX
    · rw [e]
    · rw [e]; omega
    · omega
    · omega
  have endpoint : pl.seq.val + pl.text.val ≤ c.incarnation.send.una.val + 1073741827 := by
    rcases hpo with ⟨h1, h0 | ⟨h2, -⟩ | ⟨h2, -⟩ | limited⟩ |
      ⟨h1, h0⟩ | ⟨-, h2, -, -⟩ | ⟨h1, h0, -⟩
    · rw [h1]; omega
    · rw [h1]; omega
    · rw [h1]; omega
    · obtain ⟨_, _, _, _, _, _, hwin, _, _⟩ := limited
      rw [h1]
      omega
    · rw [h1]; omega
    · omega
    · omega
  exact ⟨hsq, htlt, endpoint⟩

#print axioms PlanOk.native_bounds

/-- RFC 9293 sections 3.1, 3.4, 3.8.4 and 3.8.6.2.1, RFC 5681 sections 3.1
and 3.2: the segment a pull writes. For the segment `plan` chooses, `build`
builds and `write` writes (the steps `Tcp::choose` and `Tcp::write_chosen`
take), the octets written are ones `rfc/tcp`'s decoder
(`TcpProtoSpec.decode`) decodes to a segment whose sequence number is the
planned position's wire value, whose acknowledgment number is RCV.NXT's wire
value when the ACK bit is set, and whose text is the send buffer's octets
from that position on (the ring's storage read from `start + (position -
SND.UNA)`, less the capacity once past it, and on round its end), as long as
planned; the plan is one of `PlanOk`'s kinds: at `send.next` (the point the
row sends from) with no text, text that fits the send window and cwnd from
SND.UNA and Eff.snd.MSS, or the one-octet probe of an expired persist timer
(RFC 9293 section 3.8.6.1); an acknowledgment alone at the highest position
sent (rfc/tcp's SND.NXT); a retransmission of text sent before (a fast
retransmit, a partial acknowledgment's retransmission, or a lost segment of
the SACK scoreboard, RFC 6675 section 4 `NextSeg` rule 1), from SND.UNA or
past it, of no more than is outstanding and one segment; or a keep-alive at
SND.NXT - 1.

While the scoreboard's lost segments are owed (`Resend::Lost`), and in no
other state, the theorem asks for the scoreboard facts the lost segment
needs (`hlost`): the storage law `PoolProofs.Lawful` for the scoreboard's
storage, a board of discontiguous SACKed sequences
(`TcpProtoSpec.SackRecovery.Apart`), and every run ending at or before the
highest position sent. What else that segment is (`NextSeg1Ok`, in a hole,
within cwnd) is `TcpLayerSackRecovery.plan_lost_rfc`.

Hypotheses, each a layer invariant of every reachable row: SND.UNA ≤
`send.next` ≤ `send.max` ≤ SND.UNA + 2^30 + 2 (the layer never
has more than a window plus SYN and FIN outstanding, and a window is at
most 2^30 octets, RFC 7323 section 2.3), the send window is at most 2^30
(it is a 16-bit field shifted by at most 14), `tx_base_sum` and `tx_max_len`
hold the cached pseudo-header/port sum and maximum segment length for `ends`,
and the send buffer's `AsRef` succeeds. The steps are ones that complete
(`= ok`); the theorem does not prove they never panic. -/
theorem segment_out_rfc {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run)) (c : conn.Conn B E) (pl : output.Plan)
    (b : output.Built) (out out' : Slice U8)
    (hN : c.incarnation.send.una.val ≤ c.incarnation.send.next.val) (hX : c.incarnation.send.next.val ≤ c.incarnation.send.max.val)
    (hN2 : c.incarnation.send.max.val - c.incarnation.send.una.val ≤ 1073741826)
    (hW : c.incarnation.send.window.val ≤ 1073741824)
    (hsum : ∃ pc, fictionet_proto_tcp.segment.pseudo_const c.incarnation.ends.network = ok pc ∧
      c.incarnation.tx_base_sum.val = pc.val + c.incarnation.ends.local_port.val + c.incarnation.ends.remote_port.val)
    (hml : fictionet_proto_tcp.segment.max_segment_len c.incarnation.ends.network = ok c.incarnation.tx_max_len)
    (hbuf : ∃ st, iR.as_ref c.send_buffer.storage = ok st)
    (hlost : c.incarnation.resend = conn.Resend.Lost →
      ∃ lw : PoolProofs.Lawful eR eM,
        TcpProtoSpec.SackRecovery.Apart board⟦lw.view c.sacked.rows, c.sacked.len⟧ ∧
        ∀ r ∈ board⟦lw.view c.sacked.rows, c.sacked.len⟧, r.2 ≤ c.incarnation.send.max.val)
    (hplan : output.Conn.plan iR iM eR eM c = ok (.Segment pl))
    (hbuild : output.Conn.build iR iM eR eM c pl = ok (some b))
    (hw : output.Conn.write iR iM eR eM c b out = ok (true, out')) :
    ∃ s : TcpProtoSpec.Segment,
      TcpProtoSpec.decode net⟦c.incarnation.ends.network⟧ ⟪out'.val⟫ = .ok s ∧
      s.header.seq = UInt32.ofNat pl.seq.val ∧
      (s.header.flags.ack = true → s.header.ack = UInt32.ofNat c.incarnation.recv.next.val) ∧
      (∃ st, iR.as_ref c.send_buffer.storage = ok st ∧
        s.data = ⟪((st.val ++ st.val).drop
          (if c.send_buffer.start.val + (pl.seq.val - c.incarnation.send.una.val) < st.length
            then c.send_buffer.start.val + (pl.seq.val - c.incarnation.send.una.val)
            else c.send_buffer.start.val + (pl.seq.val - c.incarnation.send.una.val) - st.length)).take
          s.data.length⟫) ∧
      s.data.length = pl.text.val ∧
      ((pl.seq = c.incarnation.send.next ∧
        (pl.text.val = 0 ∨
          (c.incarnation.send.next.val + pl.text.val ≤
              c.incarnation.send.una.val + min c.incarnation.send.window.val c.incarnation.congestion.cwnd.val ∧
            pl.text.val ≤ c.incarnation.agreed.send_mss.val) ∨
          (pl.text.val = 1 ∧ seq.reached c.incarnation.timers.persist c.now = ok true) ∨
          (c.incarnation.send.next = c.incarnation.send.max ∧
            c.incarnation.send_cold.limited_credit ≠ 0#u8 ∧ c.incarnation.ecn.timer_hold = false ∧
            c.incarnation.congestion.cwnd.val ≤ c.incarnation.send.max.val - c.incarnation.send.una.val ∧
            0 < pl.text.val ∧ pl.text.val ≤ c.incarnation.agreed.send_mss.val ∧
            c.incarnation.send.next.val + pl.text.val ≤ c.incarnation.send.una.val + c.incarnation.send.window.val ∧
            c.incarnation.send.max.val - c.incarnation.send.una.val + pl.text.val ≤
              c.incarnation.congestion.cwnd.val + 2 * c.incarnation.congestion.mss.val ∧
            pl.flags = arrive.ACK ||| arrive.PSH))) ∨
      (pl.seq = c.incarnation.send.max ∧ pl.text.val = 0) ∨
      (c.incarnation.send.una.val ≤ pl.seq.val ∧ pl.text.val ≤ c.incarnation.send.max.val - pl.seq.val ∧
        pl.text.val ≤ c.incarnation.agreed.send_mss.val ∧
        (pl.seq = c.incarnation.send.una ∨ pl.seq.val + pl.text.val ≤ c.incarnation.send.max.val)) ∨
      (pl.seq.val + 1 = c.incarnation.send.next.val ∧ pl.text.val = 0 ∧ c.incarnation.send.max = c.incarnation.send.una)) := by
  have hpo := plan_ok iR iM eR eM c pl hplan hlost
  obtain ⟨hsq, htlt, _⟩ := PlanOk.native_bounds c pl hpo hN hX hN2 hW
  obtain ⟨s, k1, k2, k3, k4, k5⟩ := segment_written_rfc iR iM eR eM c pl b out out' hsq htlt hN2
    hsum hml hbuf hbuild hw
  refine ⟨s, k1, k2, k3, k4, k5, ?_⟩
  rcases hpo with fresh | ack | resent | ⟨sequence, empty, quiet, _⟩
  · exact Or.inl fresh
  · exact Or.inr (Or.inl ack)
  · exact Or.inr (Or.inr (Or.inl resent))
  · exact Or.inr (Or.inr (Or.inr ⟨sequence, empty, quiet⟩))

end TcpLayerSegmentOut

#print axioms TcpLayerSegmentOut.segment_out_rfc
#print axioms TcpLayerSegmentOut.plan_earlier_occupied_outstanding
