import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import TcpProtoSpec.Endpoint
import CodecMeaning.Copy
import RttProofs
import TcpProtoSpec.Lookup
import Sockets.Spec.Core
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.SackEcn.JoinEarlyHeldEcnEq
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Out.BeginEstablishedTotal
import TcpLayer.Lemmas.Segment.Out.NativeBounds

/-! # The text a plan carries fits the effective send MSS (`plan_text_fits`)

Every segment `output.Conn.plan` chooses carries at most `data_mss` octets of text
(RFC 9293 section 3.7.1, MUST-16: Eff.snd.MSS less the SACK option octets the segment
carries): new text and retransmissions take at most `data_mss` (or `data_mss_cold`, which is
`data_mss` whenever `COLD_TX` is set and at most SendMSS otherwise), a zero-window or persist
probe of one octet goes only when that bound is positive, and the hot planner, which takes
`agreed.send_mss`, runs only with `COLD_TX` clear, where `data_mss` is `agreed.send_mss`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopEmitPlanText

open TcpLayerAcceptable (sub0_spec ok_of_spec)
open TcpLayerArrive (ok_inj bind_ok_inv sub_ok min64_val)
open TcpLayerSegmentOut (fits_bounds sendable_unsent_val sendable_counted_val sendable_pick_val
  plan_again_fields max64_val)

section plan
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The plan's text, when it has any, fits `data_mss` of the row. -/
def TextFits (c : conn.Conn B E) (pl : output.Plan) : Prop :=
  0 < pl.text.val → ∃ dm, output.Conn.data_mss iR iM eR eM c = ok dm ∧ pl.text.val ≤ dm.val

theorem data_mss_cold_le (c : conn.Conn B E) (dm : U64)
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

/-- `data_mss` with `COLD_TX` clear is `agreed.send_mss`. -/
theorem data_mss_hot (c : conn.Conn B E)
    (h0 : (c.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8) :
    output.Conn.data_mss iR iM eR eM c = ok c.incarnation.agreed.send_mss := by
  unfold output.Conn.data_mss
  simp only [lift, bind_ok]
  split
  · rfl
  · rename_i hne; exact absurd h0 hne

/-- `data_mss` with `COLD_TX` set is `data_mss_cold`. -/
theorem data_mss_cold_eq (c : conn.Conn B E)
    (h1 : (c.incarnation.cold_mask &&& conn.COLD_TX) ≠ 0#u8) :
    output.Conn.data_mss iR iM eR eM c = output.Conn.data_mss_cold iR iM eR eM c := by
  unfold output.Conn.data_mss
  simp only [lift, bind_ok]
  split
  · rename_i heq; exact absurd heq h1
  · rfl

theorem fits_of_le_dm (c : conn.Conn B E) (pl : output.Plan) (d : U64)
    (hd : output.Conn.data_mss iR iM eR eM c = ok d) (h : pl.text.val ≤ d.val) :
    TextFits iR iM eR eM c pl :=
  fun _ => ⟨d, hd, h⟩

theorem fits_of_zero (c : conn.Conn B E) (pl : output.Plan) (h : pl.text.val = 0) :
    TextFits iR iM eR eM c pl := by
  intro hp
  omega

/-- Text within `data_mss_cold` fits `data_mss`: with `COLD_TX` set the two are one, and
with it clear `data_mss` is SendMSS, which bounds `data_mss_cold`. -/
theorem fits_of_le_cold (c : conn.Conn B E) (pl : output.Plan) (m : U64)
    (hm : output.Conn.data_mss_cold iR iM eR eM c = ok m) (h : pl.text.val ≤ m.val) :
    TextFits iR iM eR eM c pl := by
  intro _
  by_cases h0 : (c.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8
  · exact ⟨_, data_mss_hot iR iM eR eM c h0, Nat.le_trans h (data_mss_cold_le iR iM eR eM c m hm)⟩
  · exact ⟨m, by rw [data_mss_cold_eq iR iM eR eM c h0]; exact hm, h⟩

/-- Text within SendMSS fits `data_mss` while `COLD_TX` is clear. -/
theorem fits_of_hot (c : conn.Conn B E) (pl : output.Plan)
    (h0 : (c.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8)
    (h : pl.text.val ≤ c.incarnation.agreed.send_mss.val) :
    TextFits iR iM eR eM c pl :=
  fits_of_le_dm iR iM eR eM c pl _ (data_mss_hot iR iM eR eM c h0) h

/-- The masked cold bits clear clear `COLD_TX`. -/
theorem cold_tx_clear_of_mask (m : U8)
    (h : (m &&& ((conn.COLD_TX ||| conn.COLD_IW) ||| conn.COLD_LIMITED)) = 0#u8) :
    (m &&& conn.COLD_TX) = 0#u8 := by
  have hv := congrArg UScalar.val h
  rw [UScalar.val_and, UScalar.val_or, UScalar.val_or] at hv
  have htx : conn.COLD_TX.val = 1 := by simp [conn.COLD_TX]
  have hiw : conn.COLD_IW.val = 8 := by simp [conn.COLD_IW]
  have hli : conn.COLD_LIMITED.val = 16 := by simp [conn.COLD_LIMITED]
  rw [htx, hiw, hli] at hv
  apply UScalar.eq_of_val_eq
  rw [UScalar.val_and, htx]
  have h25 : ((1 ||| 8) ||| 16 : Nat) = 25 := by decide
  rw [h25] at hv
  have hone : (1 : Nat) = 25 &&& 1 := by decide
  show m.val &&& 1 = (0#u8 : U8).val
  rw [hone, ← Nat.and_assoc, hv]
  simp

theorem eq_zero_of_not_bne (x : U8) (h : ¬ ((x != 0#u8) = true)) : x = 0#u8 :=
  Classical.byContradiction fun hne => h (bne_iff_ne.mpr hne)

private theorem plan_ack_text (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_ack iR iM eR eM c = ok (some pl)) : pl.text.val = 0 := by
  unfold output.Conn.plan_ack at h
  obtain ⟨b, -, h⟩ := bind_ok_inv h
  split at h
  · obtain rfl := Option.some.inj (ok_inj h)
    rfl
  · simp at h

theorem plan_ack_fits (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_ack iR iM eR eM c = ok (some pl)) : TextFits iR iM eR eM c pl :=
  fits_of_zero iR iM eR eM c pl (plan_ack_text iR iM eR eM c pl h)

/-- `plan_lost` takes at most `data_mss`. -/
theorem plan_lost_fits (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_lost iR iM eR eM c = ok (some pl)) : TextFits iR iM eR eM c pl := by
  unfold output.Conn.plan_lost at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨hs, he⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  split at h
  · cases ok_inj h
  simp only [lift, bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨d, hd, h⟩ := bind_ok_inv h
  obtain ⟨i6, hi6, h⟩ := bind_ok_inv h
  have hi6v := min64_val _ _ _ hi6
  obtain ⟨t, ht, h⟩ := bind_ok_inv h
  have htv := min64_val _ _ _ ht
  split at h
  · cases ok_inj h
  · obtain ⟨p, hp, h⟩ := bind_ok_inv h
    obtain rfl := Option.some.inj (ok_inj h)
    obtain ⟨-, e2⟩ := plan_again_fields iR iM eR eM _ _ _ _ hp
    refine fits_of_le_dm iR iM eR eM c _ d hd ?_
    rw [e2]; omega

/-- `plan_first` takes at most `data_mss`, and its one-octet probe needs it positive. -/
theorem plan_first_fits (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_first iR iM eR eM c = ok (some pl)) : TextFits iR iM eR eM c pl := by
  unfold output.Conn.plan_first at h
  obtain ⟨⟨r, b⟩, hrb, h⟩ := bind_ok_inv h
  have hr : r = c.incarnation.congestion.recovery := by
    cases hc : c.incarnation.congestion.recovery <;> rw [hc] at hrb <;>
      exact (Prod.mk.inj (ok_inj hrb)).1.symm
  subst hr
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨d0, hd0, h⟩ := bind_ok_inv h
  split at h
  · rename_i hc
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain rfl := Option.some.inj (ok_inj h)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have hd1 : 0 < d0.val := hc.2
    exact fits_of_le_dm iR iM eR eM c _ d0 hd0 (by show (1#u64 : U64).val ≤ d0.val; simp; omega)
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨hs, he⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨⟨start, avail⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  simp only [lift, bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨dm, hdm, h⟩ := bind_ok_inv h
  obtain ⟨t0, ht0, h⟩ := bind_ok_inv h
  have ht0v := min64_val _ _ _ ht0
  obtain ⟨t, ht, h⟩ := bind_ok_inv h
  have htv := min64_val _ _ _ ht
  obtain ⟨p, hp, h⟩ := bind_ok_inv h
  split at h
  · cases ok_inj h
  · obtain rfl := Option.some.inj (ok_inj h)
    obtain ⟨-, e2⟩ := plan_again_fields iR iM eR eM _ _ _ _ hp
    refine fits_of_le_dm iR iM eR eM c _ dm hdm ?_
    rw [e2]; omega

/-- `plan_limited_transmit` takes at most `data_mss_cold`. -/
theorem plan_limited_transmit_fits (c : conn.Conn B E) (u : U64) (pl : output.Plan)
    (h : output.Conn.plan_limited_transmit iR iM eR eM c u = ok (some pl)) :
    TextFits iR iM eR eM c pl := by
  unfold output.Conn.plan_limited_transmit at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  split at h
  · cases ok_inj h
  obtain ⟨m, hm, h⟩ := bind_ok_inv h
  obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
  have hi1v := min64_val _ _ _ hi1
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨t, ht, h⟩ := bind_ok_inv h
  have htv := min64_val _ _ _ ht
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  split at h
  · cases ok_inj h
  · obtain rfl := Option.some.inj (ok_inj h)
    exact fits_of_le_cold iR iM eR eM c _ m hm (by show t.val ≤ m.val; omega)

/-- The keep-alive and owed-ACK tail of the planners: no text. -/
theorem tail_fits (c c1 : conn.Conn B E) (u : U64) (pl : output.Plan) (b2 : Bool)
    (h : (if ((b2 && (c1.incarnation.send.max = c1.incarnation.send.una)) && (¬ c1.ack_owed)) = true then do
            let i ← c1.incarnation.send.next - 1#u64
            ok (output.Planned.Segment { seq := i, text := 0#u64, flags := arrive.ACK })
          else do
            let o ← output.Conn.plan_ack iR iM eR eM c1
            match o with
            | none => if u > 0#u64 then ok output.Planned.Held else ok output.Planned.Nothing
            | some p => ok (output.Planned.Segment p)) = ok (.Segment pl)) :
    TextFits iR iM eR eM c pl := by
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok_inv h
    have e := ok_inj h; simp only [output.Planned.Segment.injEq] at e; subst e
    exact fits_of_zero iR iM eR eM c _ rfl
  · obtain ⟨o, ho, h⟩ := bind_ok_inv h
    split at h
    · split at h <;> simp at h
    · rename_i p
      have e := ok_inj h; simp only [output.Planned.Segment.injEq] at e; subst e
      exact fits_of_zero iR iM eR eM c _ (plan_ack_text iR iM eR eM c1 _ ho)

/-- `plan_ecn_hold` takes at most `data_mss_cold`. -/
theorem plan_ecn_hold_fits (c : conn.Conn B E) (u : U64) (pl : output.Plan)
    (h : output.Conn.plan_ecn_hold iR iM eR eM c u = ok (.Segment pl)) : TextFits iR iM eR eM c pl := by
  unfold output.Conn.plan_ecn_hold at h
  obtain ⟨mss, hmss, h⟩ := bind_ok_inv h
  obtain ⟨ts_room, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨f, finSent⟩, hf, h⟩ := bind_ok_inv h
  have sameFin : f = c.incarnation.send.fin := by
    cases tag : c.incarnation.send.fin <;> rw [tag] at hf <;>
      exact (Prod.mk.inj (ok_inj hf)).1.symm
  subst f
  simp only [uncurry_apply_pair] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  have tail : (do
        let b ← output.Conn.fin_goes iR iM eR eM c 0#u64 u
        if (finSent && b) = true then
          let i ← lift (arrive.ACK ||| arrive.FIN)
          ok (output.Planned.Segment { seq := c.incarnation.send.next, text := 0#u64, flags := i })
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
            | some p => ok (output.Planned.Segment p)) = ok (.Segment pl) → TextFits iR iM eR eM c pl := by
    intro ht
    obtain ⟨_, -, ht⟩ := bind_ok_inv ht
    split at ht
    · obtain ⟨_, -, ht⟩ := bind_ok_inv ht
      have e := ok_inj ht; simp only [output.Planned.Segment.injEq] at e; subst e
      exact fits_of_zero iR iM eR eM c _ rfl
    · obtain ⟨b2, -, ht⟩ := bind_ok_inv ht
      exact tail_fits iR iM eR eM c c u pl b2 ht
  split at h
  · obtain ⟨i, hi, h⟩ := bind_ok_inv h
    have hiv := sendable_unsent_val iR iM eR eM c u mss i hi
    obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
    have hi1v := min64_val _ _ _ hi1
    obtain ⟨text, htext, h⟩ := bind_ok_inv h
    have htv := min64_val _ _ _ htext
    have hle : text.val ≤ mss.val := by
      rcases hiv with h0 | ⟨_, h2⟩ <;> omega
    split at h
    · obtain ⟨fin, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨_, -, h⟩ := bind_ok_inv h
        have e := ok_inj h; simp only [output.Planned.Segment.injEq] at e; subst e
        exact fits_of_le_cold iR iM eR eM c _ mss hmss hle
      · have e := ok_inj h; simp only [output.Planned.Segment.injEq] at e; subst e
        exact fits_of_le_cold iR iM eR eM c _ mss hmss hle
    · exact tail h
  · exact tail h

/-- The `COLD_TX` planner takes at most `data_mss_cold`. -/
theorem plan_new_tx_fits (c : conn.Conn B E) (u : U64) (counted : Bool) (pl : output.Plan)
    (hs : output.Conn.plan_new_tx iR iM eR eM c u counted = ok (.Segment pl)) :
    TextFits iR iM eR eM c pl := by
  unfold output.Conn.plan_new_tx at hs
  split at hs
  · exact plan_ecn_hold_fits iR iM eR eM c u pl hs
  obtain ⟨mss, hmss, hs⟩ := bind_ok_inv hs
  obtain ⟨ts_room, -, hs⟩ := bind_ok_inv hs
  obtain ⟨⟨r, in_fast⟩, hr, hs⟩ := bind_ok_inv hs
  have hr_eq : r = c.incarnation.congestion.recovery := by
    cases hx : c.incarnation.congestion.recovery <;> rw [hx] at hr <;>
      exact (Prod.mk.inj (ok_inj hr)).1.symm
  subst hr_eq
  simp only [uncurry_apply_pair] at hs
  obtain ⟨hold, -, hs⟩ := bind_ok_inv hs
  obtain ⟨_, -, hs⟩ := bind_ok_inv hs
  have handle_tail : ∀ (c1 : conn.Conn B E),
      (do
        let b ← seq.reached c.timers.persist c.now
        if ((((((¬ (in_fast && hold)) && b) &&
            (c1.incarnation.send.max = c1.incarnation.send.una)) &&
            (u > 0#u64)) && (mss > 0#u64)) && (ts_room > 0#u64)) then
          let i0 ← output.Conn.fits iR iM eR eM c1 u mss
          let fits ← seq.min64 i0 ts_room
          let i ← lift (arrive.ACK ||| arrive.PSH)
          if fits > 0#u64 then
            ok (output.Planned.Segment { seq := c1.incarnation.send.next, text := fits, flags := i })
          else
            ok (output.Planned.Segment { seq := c1.incarnation.send.next, text := 1#u64, flags := i })
        else
          let b1 ← match c.incarnation.keep_alive_owed with
            | conn.KeepAlive.No => ok false
            | conn.KeepAlive.Owed => ok true
          if (b1 && (c1.incarnation.send.max = c1.incarnation.send.una)) && (¬ c1.ack_owed) then
            let i ← c1.incarnation.send.next - 1#u64
            ok (output.Planned.Segment { seq := i, text := 0#u64, flags := arrive.ACK })
          else
            let o ← output.Conn.plan_ack iR iM eR eM c1
            match o with
            | none => if u > 0#u64 then ok output.Planned.Held else ok output.Planned.Nothing
            | some p => ok (output.Planned.Segment p)) = ok (.Segment pl) →
        TextFits iR iM eR eM c pl := by
    intro c1 ht
    obtain ⟨b, -, ht⟩ := bind_ok_inv ht
    split at ht
    · rename_i hc
      obtain ⟨i0, hi0, ht⟩ := bind_ok_inv ht
      obtain ⟨f, hf, ht⟩ := bind_ok_inv ht
      have hfv := min64_val _ _ _ hf
      obtain ⟨_, -, ht⟩ := bind_ok_inv ht
      have hm0 : 0 < mss.val := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.1.2
      split at ht
      · have e := ok_inj ht; simp only [output.Planned.Segment.injEq] at e; subst e
        have hm := (fits_bounds iR iM eR eM c1 u mss i0 hi0).2.1
        exact fits_of_le_cold iR iM eR eM c _ mss hmss (by show f.val ≤ mss.val; omega)
      · have e := ok_inj ht; simp only [output.Planned.Segment.injEq] at e; subst e
        exact fits_of_le_cold iR iM eR eM c _ mss hmss (by show (1#u64 : U64).val ≤ mss.val; simp; omega)
    · obtain ⟨b2, -, ht⟩ := bind_ok_inv ht
      exact tail_fits iR iM eR eM c c1 u pl b2 ht
  split at hs
  · obtain ⟨⟨s, r1, text⟩, htext, hs⟩ := bind_ok_inv hs
    have hst : s = c.incarnation.send ∧ text.val ≤ mss.val := by
      split at htext
      · obtain ⟨i0, hi0, htext⟩ := bind_ok_inv htext
        have hi0_v := sendable_pick_val iR iM eR eM _ counted u mss i0 hi0
        obtain ⟨raw, hraw, htext⟩ := bind_ok_inv htext
        have hraw_le := min64_val _ _ _ hraw
        obtain ⟨⟨r2, b⟩, -, htext⟩ := bind_ok_inv htext
        simp only [uncurry_apply_pair] at htext
        obtain ⟨⟨s1, i⟩, hsi, htext⟩ := bind_ok_inv htext
        have hs1_i : s1 = c.incarnation.send ∧ i.val ≤ raw.val := by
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
        rcases hi0_v with h0 | ⟨_, h2⟩ <;> omega
      · obtain ⟨rfl, -, rfl⟩ := Prod.mk.inj (ok_inj htext)
        exact ⟨rfl, Nat.zero_le _⟩
    obtain ⟨rfl, htv⟩ := hst
    simp only [uncurry_apply_pair] at hs
    obtain ⟨fin, -, hs⟩ := bind_ok_inv hs
    split at hs
    · obtain ⟨fl, -, hs⟩ := bind_ok_inv hs
      split at hs
      · obtain ⟨_, -, hs⟩ := bind_ok_inv hs
        have e := ok_inj hs; simp only [output.Planned.Segment.injEq] at e; subst e
        exact fits_of_le_cold iR iM eR eM c _ mss hmss htv
      · have e := ok_inj hs; simp only [output.Planned.Segment.injEq] at e; subst e
        exact fits_of_le_cold iR iM eR eM c _ mss hmss htv
    · exact handle_tail { c with incarnation := { c.incarnation with congestion :=
        { c.incarnation.congestion with recovery := c.incarnation.congestion.recovery, repair := r1 } } } hs
  · exact handle_tail { c with incarnation := { c.incarnation with congestion :=
      { c.incarnation.congestion with recovery := c.incarnation.congestion.recovery } } } hs

/-- The hot tail (`plan_new_text`) with `COLD_TX` clear takes at most SendMSS. -/
theorem plan_new_text_fits (c : conn.Conn B E) (u t : U64) (pl : output.Plan)
    (h0 : (c.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8)
    (htv : t.val ≤ c.incarnation.agreed.send_mss.val)
    (hs : output.Conn.plan_new_text iR iM eR eM c u t = ok (.Segment pl)) :
    TextFits iR iM eR eM c pl := by
  unfold output.Conn.plan_new_text at hs
  obtain ⟨fin, -, hs⟩ := bind_ok_inv hs
  split at hs
  · obtain ⟨fl, -, hs⟩ := bind_ok_inv hs
    split at hs
    · obtain ⟨_, -, hs⟩ := bind_ok_inv hs
      have e := ok_inj hs; simp only [output.Planned.Segment.injEq] at e; subst e
      exact fits_of_hot iR iM eR eM c _ h0 htv
    · have e := ok_inj hs; simp only [output.Planned.Segment.injEq] at e; subst e
      exact fits_of_hot iR iM eR eM c _ h0 htv
  · obtain ⟨b, hb, hs⟩ := bind_ok_inv hs
    split at hs
    · rename_i hc
      obtain ⟨f, hf, hs⟩ := bind_ok_inv hs
      obtain ⟨_, -, hs⟩ := bind_ok_inv hs
      have hmss0 : 0 < c.incarnation.agreed.send_mss.val := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.2
      split at hs
      · have e := ok_inj hs; simp only [output.Planned.Segment.injEq] at e; subst e
        exact fits_of_hot iR iM eR eM c _ h0 (fits_bounds iR iM eR eM _ _ _ _ hf).2.1
      · have e := ok_inj hs; simp only [output.Planned.Segment.injEq] at e; subst e
        exact fits_of_hot iR iM eR eM c _ h0 (by show (1#u64 : U64).val ≤ _; simp; omega)
    · obtain ⟨b2, -, hs⟩ := bind_ok_inv hs
      exact tail_fits iR iM eR eM c c u pl b2 hs

/-- **Every segment `plan` chooses carries at most `data_mss` octets of text.** -/
theorem plan_text_fits (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan iR iM eR eM c = ok (.Segment pl)) : TextFits iR iM eR eM c pl := by
  have son : ∀ o, output.segment_or_nothing o = ok (.Segment pl) → o = some pl := by
    intro o ho
    unfold output.segment_or_nothing at ho
    split at ho
    · simp at ho
    · have := ok_inj ho; simp only [output.Planned.Segment.injEq] at this; rw [this]
  have syn : ∀ f, output.Conn.plan_syn iR iM eR eM c f = ok (some pl) → TextFits iR iM eR eM c pl := by
    intro f hs
    unfold output.Conn.plan_syn at hs
    split at hs
    · obtain rfl := Option.some.inj (ok_inj hs); exact fits_of_zero iR iM eR eM c _ rfl
    · exact plan_ack_fits iR iM eR eM c pl hs
  have ite_ok : ∀ {α : Type} {P : Prop} {p : Prop} [Decidable p] {a b : Result α} {r : α},
      (if p then a else b) = ok r → (a = ok r → P) → (b = ok r → P) → P := by
    intro α P p _ a b r h ha hb
    split at h
    · exact ha h
    · exact hb h
  have ite_okc : ∀ {α : Type} {P : Prop} {p : Prop} [Decidable p] {a b : Result α} {r : α},
      (if p then a else b) = ok r → (a = ok r → P) → (¬ p → b = ok r → P) → P := by
    intro α P p _ a b r h ha hb
    split at h
    · exact ha h
    · rename_i hn; exact hb hn h
  have handle_cold : ∀ (u : U64),
      output.Conn.plan_new_cold iR iM eR eM c u = ok (.Segment pl) → TextFits iR iM eR eM c pl := by
    intro u hs
    unfold output.Conn.plan_new_cold at hs
    obtain ⟨limited, hlimited, hs⟩ := bind_ok_inv hs
    cases limited with
    | some p =>
      have hplan := ok_inj hs
      simp only [output.Planned.Segment.injEq] at hplan
      subst p
      exact plan_limited_transmit_fits iR iM eR eM c u pl hlimited
    | none =>
      obtain ⟨_, -, hs⟩ := bind_ok_inv hs
      apply ite_ok hs
      · intro hs
        unfold output.Conn.plan_new_initial at hs
        obtain ⟨i, hi, hs⟩ := bind_ok_inv hs
        apply ite_okc hs
        · intro hs; exact plan_new_tx_fits iR iM eR eM c u true pl hs
        · intro hni hs
          have h0 : (c.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8 := by
            simp only [lift, ok.injEq] at hi
            subst hi
            exact eq_zero_of_not_bne _ hni
          obtain ⟨⟨a, t⟩, hat, hs⟩ := bind_ok_inv hs
          simp only [uncurry_apply_pair] at hs
          have ha_t : a = c.incarnation.agreed ∧ t.val ≤ c.incarnation.agreed.send_mss.val := by
            split at hat
            · obtain ⟨t1, ht1, hat⟩ := bind_ok_inv hat
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hat)
              refine ⟨rfl, ?_⟩
              rcases sendable_counted_val iR iM eR eM c u c.incarnation.agreed.send_mss t1 ht1 with
                h0 | ⟨_, h2⟩ <;> omega
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hat)
              exact ⟨rfl, Nat.zero_le _⟩
          obtain ⟨rfl, htv⟩ := ha_t
          exact plan_new_text_fits iR iM eR eM c u t pl h0 htv hs
      · intro hs; exact plan_new_tx_fits iR iM eR eM c u false pl hs
  have handle_fast : ∀ (u : U64), (c.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8 →
      (do
        let (a, text) ←
          if u > 0#u64 then do
            let text1 ← output.Conn.sendable_unsent iR iM eR eM c u c.incarnation.agreed.send_mss
            ok (c.incarnation.agreed, text1)
          else ok (c.incarnation.agreed, 0#u64)
        output.Conn.plan_new_text iR iM eR eM { c with incarnation := { c.incarnation with agreed := a } } u text) = ok (.Segment pl) → TextFits iR iM eR eM c pl := by
    intro u h0 hs
    obtain ⟨⟨a, t⟩, hat, hs⟩ := bind_ok_inv hs
    simp only [uncurry_apply_pair] at hs
    have ha_t : a = c.incarnation.agreed ∧ t.val ≤ c.incarnation.agreed.send_mss.val := by
      split at hat
      · obtain ⟨t1, ht1, hat⟩ := bind_ok_inv hat
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hat)
        refine ⟨rfl, ?_⟩
        rcases sendable_unsent_val iR iM eR eM c u c.incarnation.agreed.send_mss t1 ht1 with
          h0 | ⟨_, h2⟩ <;> omega
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hat)
        exact ⟨rfl, Nat.zero_le _⟩
    obtain ⟨rfl, htv⟩ := ha_t
    exact plan_new_text_fits iR iM eR eM c u t pl h0 htv hs
  have nw : output.Conn.plan_new iR iM eR eM c = ok (.Segment pl) → TextFits iR iM eR eM c pl := by
    intro hs
    unfold output.Conn.plan_new at hs
    obtain ⟨u, -, hs⟩ := bind_ok_inv hs
    have mask_tail : ∀ (i i1 i2 : U8),
        lift (conn.COLD_TX ||| conn.COLD_IW) = ok i →
        lift (i ||| conn.COLD_LIMITED) = ok i1 →
        lift (c.incarnation.cold_mask &&& i1) = ok i2 →
        (if (i2 != 0#u8) = true then output.Conn.plan_new_cold iR iM eR eM c u
          else (do
            let (a, text) ←
              if u > 0#u64 then do
                let text1 ← output.Conn.sendable_unsent iR iM eR eM c u c.incarnation.agreed.send_mss
                ok (c.incarnation.agreed, text1)
              else ok (c.incarnation.agreed, 0#u64)
            output.Conn.plan_new_text iR iM eR eM { c with incarnation := { c.incarnation with agreed := a } } u text)) = ok (.Segment pl) →
        TextFits iR iM eR eM c pl := by
      intro i i1 i2 hi hi1 hi2 hs
      simp only [lift, ok.injEq] at hi hi1 hi2
      subst hi hi1 hi2
      apply ite_okc hs
      · intro hs; exact handle_cold u hs
      · intro hz hs
        exact handle_fast u (cold_tx_clear_of_mask _ (eq_zero_of_not_bne _ hz)) hs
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
        exact plan_ack_fits iR iM eR eM _ _ ho
      · intro hs
        obtain ⟨i, hi, hs⟩ := bind_ok_inv hs
        obtain ⟨i1, hi1, hs⟩ := bind_ok_inv hs
        obtain ⟨i2, hi2, hs⟩ := bind_ok_inv hs
        exact mask_tail i i1 i2 hi hi1 hi2 hs
    · intro hs
      obtain ⟨i, hi, hs⟩ := bind_ok_inv hs
      obtain ⟨i1, hi1, hs⟩ := bind_ok_inv hs
      obtain ⟨i2, hi2, hs⟩ := bind_ok_inv hs
      exact mask_tail i i1 i2 hi hi1 hi2 hs
  have opn : output.Conn.plan_open iR iM eR eM c = ok (.Segment pl) → TextFits iR iM eR eM c pl := by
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
              exact plan_ack_fits iR iM eR eM _ _ ho1
          · intro hs
            have e := ok_inj hs; simp only [output.Planned.Segment.injEq] at e; subst e
            rw [TcpLayerSackEcn.plan_resend_rfc iR iM eR eM c] at ho
            cases hr : c.incarnation.resend <;> rw [hr] at ho <;> dsimp only at ho
            · exact plan_first_fits iR iM eR eM c _ ho
            · exact plan_first_fits iR iM eR eM c _ ho
            · exact plan_lost_fits iR iM eR eM c _ ho
  have syn_rcvd : output.Conn.plan_syn_received iR iM eR eM c = ok (.Segment pl) →
      TextFits iR iM eR eM c pl := by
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
          exact fits_of_zero iR iM eR eM c _ rfl
        · intro hs
          obtain ⟨o, ho, hs⟩ := bind_ok_inv hs
          have := son o hs; subst this
          exact plan_ack_fits iR iM eR eM c pl ho
      · intro hs
        obtain ⟨o, ho, hs⟩ := bind_ok_inv hs
        have := son o hs; subst this
        exact plan_ack_fits iR iM eR eM c pl ho
  unfold output.Conn.plan at h
  split at h
  all_goals first
    | exact opn h
    | exact syn_rcvd h
    | (obtain ⟨o, ho, h⟩ := bind_ok_inv h
       have := son o h; subst this
       first | exact plan_ack_fits iR iM eR eM c pl ho | exact syn _ ho)

end plan

end TcpLayerTopEmitPlanText
