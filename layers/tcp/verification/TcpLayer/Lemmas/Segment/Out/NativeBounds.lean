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

/-- The conditions that reserve the recovery round for owed repairs. -/
def episodeRepairing (c : conn.Conn B E) : Bool :=
  (match c.incarnation.congestion.repair with | .Partial => true | .Sack => false) &&
    ((match c.incarnation.send_cold.ep_partial with | .NotYet => false | .Seen => true) ||
     (match c.incarnation.resend with | .First => true | .No | .Lost => false))

theorem ep_repairing_spec (c : conn.Conn B E) :
    output.Conn.ep_repairing iR iM eR eM c = ok (episodeRepairing c) := by
  cases hr : c.incarnation.congestion.repair <;>
    cases hp : c.incarnation.send_cold.ep_partial <;>
    cases hs : c.incarnation.resend <;>
    simp [output.Conn.ep_repairing, episodeRepairing, hr, hp, hs, bind_ok]

theorem ep_holds_new_spec (c : conn.Conn B E) :
    output.Conn.ep_holds_new iR iM eR eM c =
      ok (decide (c.incarnation.send_cold.ep_seg_sent ≥ c.incarnation.send_cold.ep_seg_budget) ||
        episodeRepairing c) := by
  unfold output.Conn.ep_holds_new
  rw [ep_repairing_spec, bind_ok]

theorem episodeRepairing_eq_true (c : conn.Conn B E) :
    episodeRepairing c = true ↔ c.incarnation.congestion.repair = .Partial ∧
      (c.incarnation.send_cold.ep_partial = .Seen ∨ c.incarnation.resend = .First) := by
  cases hr : c.incarnation.congestion.repair <;>
    cases hp : c.incarnation.send_cold.ep_partial <;>
    cases hs : c.incarnation.resend <;>
    simp [episodeRepairing, hr, hp, hs]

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

theorem initial_window_segments_val (mss limit : U64)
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
      (c.incarnation.send.next.val + pl.text.val ≤ c.incarnation.send.una.val + min c.incarnation.send.window.val c.incarnation.congestion.cwnd.val ∧
        pl.text.val ≤ c.incarnation.agreed.send_mss.val) ∨
      (pl.text.val = 1 ∧ seq.reached c.timers.persist c.now = ok true ∧
        c.incarnation.send.max = c.incarnation.send.una ∧ 0 < c.incarnation.agreed.send_mss.val) ∨
      LimitedTransmitPlan c pl)) ∨
  (pl.seq = c.incarnation.send.max ∧ pl.text.val = 0) ∨
  (c.incarnation.send.una.val ≤ pl.seq.val ∧ pl.text.val ≤ c.incarnation.send.max.val - pl.seq.val ∧
    pl.text.val ≤ c.incarnation.agreed.send_mss.val ∧
    (pl.seq = c.incarnation.send.una ∨ pl.seq.val + pl.text.val ≤ c.incarnation.send.max.val)) ∨
  (pl.seq.val + 1 = c.incarnation.send.next.val ∧ pl.text.val = 0 ∧ c.incarnation.send.max = c.incarnation.send.una ∧
    pl.flags = arrive.ACK)

theorem plan_ack_fields (c : conn.Conn B E) (pl : output.Plan)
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

theorem wire_val (p : U64) (w : U32) (h : seq.wire p = ok w) : w.val = p.val % 4294967296 := by
  unfold seq.wire at h
  simp only [lift, bind_ok] at h
  rw [← ok_inj h, UScalar.cast_val_eq, TcpLayerAcceptable.and_low]
  simp only [UScalarTy.numBits]
  omega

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

/-- Octets of the translation as the spec's octets. -/
local notation "⟪" l "⟫" => List.map (fun b : U8 => UInt8.ofNat (UScalar.val b)) l

/-- The IP layer of the translation as the spec's. -/
local notation "net⟦" n "⟧" => (match n with
  | fictionet_proto_tcp.segment.Network.V4 s d => TcpProtoSpec.Network.ipv4 (UScalar.bv s) (UScalar.bv d)
  | fictionet_proto_tcp.segment.Network.V6 s d => TcpProtoSpec.Network.ipv6 (UScalar.bv s) (UScalar.bv d))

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

end TcpLayerSegmentOut
