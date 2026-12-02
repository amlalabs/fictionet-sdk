import TcpLayerTopTimersRowEmitResidualCongGatePlan

/-! # TcpLayerTopRoundPlan: what `output.Conn.plan` sends in fast recovery, by kind

`TcpLayerTopTimersRowEmitResidualCongGatePlan.plan_fast_gate` says a plan in fast recovery is
quiet, went while the round's budget had room, or is `plan_first`'s segment after a partial
acknowledgment. The recovery round's invariant needs more: which planner made the segment and
where it starts. `plan_fast_kind` sorts a plan on a row in fast recovery (`FastRow`) into

* a plan with no sequence space (`PlanQuiet`);
* the first unacknowledged segment owed again: `plan_first`'s segment (`plan_first_shape`: it
  has sequence space, and with an empty scoreboard it starts at SND.UNA);
* a lost segment owed again, which is owed only while the round's budget has room;
* a segment of `plan_new`: it starts at SND.NXT, goes only while the round's budget has room
  and no partial acknowledgment is being repaired without SACK, and only with no resend owed
  or with `plan_resend` giving nothing.

`plan_resend` can give nothing with the first resend owed: `plan_first` gives none when no
octet fits (a closed send window, or a data MSS of zero) and no FIN starts there.
`plan_resend_first_some` proves it gives a segment with an empty scoreboard, an open window, a
positive data MSS, and text held or our FIN at SND.UNA. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerScoreboard (ok_inj bind_ok_inv)
open TcpLayerTopTimersRowEmitResidual (PlanQuiet FastRow planQuiet_of_ack planQuiet_ka
  ecn_hold_quiet)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRoundPlan

section Kind
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Without SACK, a partial acknowledgment of this episode is being repaired
(`Conn::ep_repairing`). -/
def Repairing (c : conn.Conn B E) : Prop :=
  c.incarnation.congestion.repair = .Partial ∧ c.incarnation.send_cold.ep_partial = .Seen

/-- A plan of `plan_new` in fast recovery: quiet, or at SND.NXT while the round's budget has
room and no partial acknowledgment is being repaired. -/
def NewPlanKind (c : conn.Conn B E) (pl : output.Plan) : Prop :=
  PlanQuiet pl ∨
  (c.incarnation.send_cold.ep_seg_sent.val < c.incarnation.send_cold.ep_seg_budget.val ∧
    ¬ Repairing c ∧ pl.seq = c.incarnation.send.next)

/-- A plan in fast recovery, by the planner that made it. -/
def FastPlanKind (c : conn.Conn B E) (pl : output.Plan) : Prop :=
  PlanQuiet pl ∨
  (c.incarnation.resend = .First ∧ output.Conn.plan_first iR iM eR eM c = ok (some pl)) ∨
  (c.incarnation.resend = .Lost ∧
    c.incarnation.send_cold.ep_seg_sent.val < c.incarnation.send_cold.ep_seg_budget.val) ∨
  (c.incarnation.send_cold.ep_seg_sent.val < c.incarnation.send_cold.ep_seg_budget.val ∧
    ¬ Repairing c ∧ pl.seq = c.incarnation.send.next ∧
    (c.incarnation.resend = .No ∨ output.Conn.plan_resend iR iM eR eM c = ok none))

/-- The `COLD_TX` planner in fast recovery. -/
theorem new_tx_kind (c : conn.Conn B E) (u : U64) (counted : Bool) (pl : output.Plan)
    (F : FastRow c)
    (h : output.Conn.plan_new_tx iR iM eR eM c u counted = ok (.Segment pl)) :
    NewPlanKind c pl := by
  unfold output.Conn.plan_new_tx at h
  split at h
  · exact Or.inl (ecn_hold_quiet iR iM eR eM c u pl F.nxt F.fin_lt h)
  · obtain ⟨mss, -, h⟩ := bind_ok_inv h
    obtain ⟨ts_room, -, h⟩ := bind_ok_inv h
    obtain ⟨⟨r, in_fast⟩, hr, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    rw [F.fast] at hr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hr)
    have hc_eq : ({ c with incarnation := { c.incarnation with
        congestion := { c.incarnation.congestion with recovery := congestion.Recovery.Fast } } } :
        conn.Conn B E) = c := by rw [← F.fast]
    rw [hc_eq] at h
    obtain ⟨hold, hhold, h⟩ := bind_ok_inv h
    have hhold_eq : hold = (decide (c.incarnation.send_cold.ep_seg_sent ≥
        c.incarnation.send_cold.ep_seg_budget) ||
        ((match c.incarnation.congestion.repair with | .Partial => true | .Sack => false) &&
         (match c.incarnation.send_cold.ep_partial with | .NotYet => false | .Seen => true))) := by
      unfold output.Conn.ep_holds_new output.Conn.ep_repairing at hhold
      cases hrp : c.incarnation.congestion.repair <;> cases hpa : c.incarnation.send_cold.ep_partial <;>
        simp only [hrp, hpa, bind_ok] at hhold <;> exact (ok_inj hhold).symm
    obtain ⟨b1, hb1, h⟩ := bind_ok_inv h
    have hb1_eq : b1 =
        ((match c.incarnation.congestion.repair with | .Partial => true | .Sack => false) &&
         (match c.incarnation.send_cold.ep_partial with | .NotYet => false | .Seen => true)) := by
      unfold output.Conn.ep_repairing at hb1
      cases hrp : c.incarnation.congestion.repair <;> cases hpa : c.incarnation.send_cold.ep_partial <;>
        simp only [hrp, hpa, bind_ok] at hb1 <;> exact (ok_inj hb1).symm
    split at h
    · rename_i hgo
      have hroom : c.incarnation.send_cold.ep_seg_sent.val <
          c.incarnation.send_cold.ep_seg_budget.val ∧ ¬ Repairing c := by
        simp only [Bool.true_and, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
          decide_eq_true_eq] at hgo
        rcases hgo with hno | ⟨⟨-, hb1f⟩, hlt⟩
        · refine ⟨?_, ?_⟩
          · have hn2 : ¬ (c.incarnation.send_cold.ep_seg_sent ≥
                c.incarnation.send_cold.ep_seg_budget) := by
              intro hge; rw [hhold_eq] at hno; simp [hge] at hno
            exact Nat.lt_of_not_le (fun h => hn2 h)
          · rintro ⟨hrp, hpa⟩
            rw [hhold_eq] at hno
            simp [hrp, hpa] at hno
        · refine ⟨?_, ?_⟩
          · rw [UScalar.lt_equiv] at hlt
            exact hlt
          · rintro ⟨hrp, hpa⟩
            rw [hb1_eq] at hb1f
            simp [hrp, hpa] at hb1f
      obtain ⟨⟨s, r1, text⟩, hst, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      have hs : s = c.incarnation.send := by
        split at hst
        · obtain ⟨_, -, hst⟩ := bind_ok_inv hst
          obtain ⟨_, -, hst⟩ := bind_ok_inv hst
          obtain ⟨⟨r2, b2'⟩, -, hst⟩ := bind_ok_inv hst
          simp only [uncurry_apply_pair] at hst
          obtain ⟨⟨s1, i⟩, hsi, hst⟩ := bind_ok_inv hst
          simp only [uncurry_apply_pair] at hst
          have h1 : s1 = c.incarnation.send := by
            split at hsi
            · simp only [lift, bind_ok] at hsi
              obtain ⟨_, -, hsi⟩ := bind_ok_inv hsi
              obtain ⟨_, -, hsi⟩ := bind_ok_inv hsi
              obtain ⟨_, -, hsi⟩ := bind_ok_inv hsi
              obtain ⟨_, -, hsi⟩ := bind_ok_inv hsi
              obtain ⟨_, -, hsi⟩ := bind_ok_inv hsi
              exact (Prod.mk.inj (ok_inj hsi)).1.symm
            · exact (Prod.mk.inj (ok_inj hsi)).1.symm
          rw [← h1]; exact (Prod.mk.inj (ok_inj hst)).1.symm
        · exact (Prod.mk.inj (ok_inj hst)).1.symm
      obtain ⟨fin, -, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨flags, -, h⟩ := bind_ok_inv h
        split at h
        · simp only [lift, bind_ok] at h
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          exact Or.inr ⟨hroom.1, hroom.2, by rw [hs]⟩
        · obtain rfl := output.Planned.Segment.inj (ok_inj h)
          exact Or.inr ⟨hroom.1, hroom.2, by rw [hs]⟩
      · obtain ⟨b2, -, h⟩ := bind_ok_inv h
        split at h
        · obtain ⟨i, -, h⟩ := bind_ok_inv h
          obtain ⟨fits, -, h⟩ := bind_ok_inv h
          simp only [lift, bind_ok] at h
          split at h
          · obtain rfl := output.Planned.Segment.inj (ok_inj h)
            exact Or.inr ⟨hroom.1, hroom.2, by rw [hs]⟩
          · obtain rfl := output.Planned.Segment.inj (ok_inj h)
            exact Or.inr ⟨hroom.1, hroom.2, by rw [hs]⟩
        · obtain ⟨b3, -, h⟩ := bind_ok_inv h
          split at h
          · obtain ⟨i, -, h⟩ := bind_ok_inv h
            obtain rfl := output.Planned.Segment.inj (ok_inj h)
            exact Or.inl (planQuiet_ka i)
          · obtain ⟨o, ho, h⟩ := bind_ok_inv h
            cases o with
            | none => by_cases hu : u > 0#u64 <;> simp only [hu, ↓reduceIte] at h <;> cases ok_inj h
            | some p =>
              obtain rfl := output.Planned.Segment.inj (ok_inj h)
              exact Or.inl (planQuiet_of_ack iR iM eR eM _ p ho)
    · rename_i hstop
      left
      have hhold_t : hold = true := by
        simp only [Bool.true_and, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
          decide_eq_true_eq, not_or] at hstop
        exact Classical.not_not.mp hstop.1
      obtain ⟨b2, -, h⟩ := bind_ok_inv h
      split at h
      · rename_i hp
        exfalso
        rw [hhold_t] at hp
        simp at hp
      · obtain ⟨b3, -, h⟩ := bind_ok_inv h
        split at h
        · obtain ⟨i, -, h⟩ := bind_ok_inv h
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          exact planQuiet_ka i
        · obtain ⟨o, ho, h⟩ := bind_ok_inv h
          cases o with
          | none => by_cases hu : u > 0#u64 <;> simp only [hu, ↓reduceIte] at h <;> cases ok_inj h
          | some p =>
            obtain rfl := output.Planned.Segment.inj (ok_inj h)
            exact planQuiet_of_ack iR iM eR eM c p ho

/-- The cold planner of new text in fast recovery. -/
theorem new_cold_kind (c : conn.Conn B E) (u : U64) (pl : output.Plan) (F : FastRow c)
    (h : output.Conn.plan_new_cold iR iM eR eM c u = ok (.Segment pl)) :
    NewPlanKind c pl := by
  unfold output.Conn.plan_new_cold at h
  obtain ⟨limited, limitedRun, h⟩ := bind_ok_inv h
  cases limited with
  | some selected =>
    exfalso
    obtain ⟨⟨_, credit, _⟩, _, _⟩ :=
      TcpLayerSegmentOut.plan_limited_transmit_bounds iR iM eR eM c u selected limitedRun
    exact credit F.limited
  | none =>
    simp only [lift, bind_ok] at h
    split at h
    · unfold output.Conn.plan_new_initial at h
      simp only [lift, bind_ok] at h
      split at h
      · exact new_tx_kind iR iM eR eM c u true pl F h
      · rename_i hiw htx
        exfalso
        have tail := TcpLayerTopTimersBurstSent.textColdTail_of_tx c.incarnation.cold_mask F.cold
        exact tail.2 ⟨bne_iff_ne.mp hiw, by by_contra hne; exact htx (bne_iff_ne.mpr hne)⟩
    · exact new_tx_kind iR iM eR eM c u false pl F h

/-- `plan_new` in fast recovery: `COLD_TX` is set, so the cold planner runs. -/
theorem new_kind (c : conn.Conn B E) (pl : output.Plan) (F : FastRow c)
    (h : output.Conn.plan_new iR iM eR eM c = ok (.Segment pl)) :
    NewPlanKind c pl := by
  unfold output.Conn.plan_new at h
  obtain ⟨u, _, h⟩ := bind_ok_inv h
  have tail := TcpLayerTopTimersBurstSent.textColdTail_of_tx c.incarnation.cold_mask F.cold
  have hbody : ∀ c' : conn.Conn B E, c' = c →
      (do
        let i ← lift (conn.COLD_TX ||| conn.COLD_IW)
        let i1 ← lift (i ||| conn.COLD_LIMITED)
        let i2 ← lift (c'.incarnation.cold_mask &&& i1)
        if i2 != 0#u8 then output.Conn.plan_new_cold iR iM eR eM c' u
        else do
          let (a, text) ← if u > 0#u64 then do
              let text1 ← output.Conn.sendable_unsent iR iM eR eM c' u c'.incarnation.agreed.send_mss
              ok (c'.incarnation.agreed, text1)
            else ok (c'.incarnation.agreed, 0#u64)
          output.Conn.plan_new_text iR iM eR eM { c' with incarnation.agreed := a } u text) =
        ok (.Segment pl) →
      NewPlanKind c pl := by
    intro c' hc' hb; subst c'
    simp only [lift, bind_ok] at hb
    split at hb
    · exact new_cold_kind iR iM eR eM c u pl F hb
    · rename_i hcold
      exact absurd tail.1 hcold
  split at h
  · obtain ⟨⟨f, b⟩, hfb, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    have hf_eq : f = c.incarnation.send.fin := by
      cases hf : c.incarnation.send.fin <;> rw [hf] at hfb <;> exact (Prod.mk.inj (ok_inj hfb)).1.symm
    obtain ⟨⟨owed, b1⟩, hob, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    have ho_eq : owed = c.incarnation.keep_alive_owed := by
      cases ho : c.incarnation.keep_alive_owed <;> rw [ho] at hob <;>
        exact (Prod.mk.inj (ok_inj hob)).1.symm
    split at h
    · obtain ⟨o, ho, h⟩ := bind_ok_inv h
      rw [ho_eq, hf_eq] at ho
      unfold output.segment_or_nothing at h
      cases o with
      | none => cases (ok_inj h)
      | some p =>
        obtain rfl := output.Planned.Segment.inj (ok_inj h)
        exact Or.inl (planQuiet_of_ack iR iM eR eM c p ho)
    · rw [ho_eq, hf_eq] at h
      exact hbody c rfl h
  · exact hbody c rfl h

/-- `plan_owed` in fast recovery, a resend owed. -/
theorem owed_kind (c : conn.Conn B E) (pl : output.Plan) (F : FastRow c)
    (hres : c.incarnation.resend ≠ .No)
    (h : output.Conn.plan_owed iR iM eR eM c = ok (.Segment pl)) :
    FastPlanKind iR iM eR eM c pl := by
  unfold output.Conn.plan_owed at h
  obtain ⟨o, ho, h⟩ := bind_ok_inv h
  cases o with
  | none =>
    rcases new_kind iR iM eR eM c pl F h with hq | ⟨h1, h2, h3⟩
    · exact Or.inl hq
    · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, Or.inr ho⟩))
  | some p =>
    obtain ⟨held, -, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨o1, ho1, h⟩ := bind_ok_inv h
      cases o1 with
      | none => cases (ok_inj h)
      | some a =>
        obtain rfl := output.Planned.Segment.inj (ok_inj h)
        exact Or.inl (planQuiet_of_ack iR iM eR eM c a ho1)
    · obtain rfl := output.Planned.Segment.inj (ok_inj h)
      unfold output.Conn.plan_resend at ho
      cases hr : c.incarnation.resend with
      | No => exact absurd hr hres
      | Lost => exact Or.inr (Or.inr (Or.inl ⟨hr, F.lost hr⟩))
      | First =>
        rw [hr] at ho
        simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at ho
        refine Or.inr (Or.inl ⟨hr, ?_⟩)
        have hc_eq : ({ c with incarnation := { c.incarnation with resend := conn.Resend.First } } :
            conn.Conn B E) = c := by rw [← hr]
        rw [hc_eq] at ho
        exact ho

/-- **What `output.Conn.plan` sends in fast recovery, by kind.** -/
theorem plan_fast_kind (c : conn.Conn B E) (pl : output.Plan) (F : FastRow c)
    (hsr : c.incarnation.state ≠ .SynReceived)
    (hni : c.incarnation.send.next ≠ c.incarnation.send.iss)
    (h : output.Conn.plan iR iM eR eM c = ok (.Segment pl)) :
    FastPlanKind iR iM eR eM c pl := by
  have ack_or_nothing : ∀ o : Option output.Plan,
      output.Conn.plan_ack iR iM eR eM c = ok o →
      output.segment_or_nothing o = ok (.Segment pl) → FastPlanKind iR iM eR eM c pl := by
    intro o ho h
    unfold output.segment_or_nothing at h
    cases o with
    | none => cases (ok_inj h)
    | some p =>
      obtain rfl := output.Planned.Segment.inj (ok_inj h)
      exact Or.inl (planQuiet_of_ack iR iM eR eM c p ho)
  have syn_ack : ∀ (fl : U8) (o : Option output.Plan),
      output.Conn.plan_syn iR iM eR eM c fl = ok o →
      output.segment_or_nothing o = ok (.Segment pl) → FastPlanKind iR iM eR eM c pl := by
    intro fl o ho h
    unfold output.Conn.plan_syn at ho
    split at ho
    · rename_i heq; exact absurd heq hni
    · exact ack_or_nothing o ho h
  unfold output.Conn.plan at h
  cases hst : c.incarnation.state <;> simp only [hst] at h
  · obtain ⟨o, ho, h⟩ := bind_ok_inv h; exact ack_or_nothing o ho h
  · obtain ⟨o, ho, h⟩ := bind_ok_inv h; exact ack_or_nothing o ho h
  · obtain ⟨o, ho, h⟩ := bind_ok_inv h; exact syn_ack _ o ho h
  · exact absurd hst hsr
  all_goals first
  | (
    unfold output.Conn.plan_open at h
    split at h
    · rename_i heq; exact absurd heq hni
    · obtain ⟨⟨r, b⟩, hrb, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      cases hr : c.incarnation.resend <;> rw [hr] at hrb <;>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hrb) <;>
        simp only [↓reduceIte, Bool.false_eq_true] at h <;>
        (have hc_eq : ({ c with incarnation := { c.incarnation with resend := c.incarnation.resend } } :
            conn.Conn B E) = c := rfl
         rw [← hr] at h
         rw [hc_eq] at h)
      · rcases new_kind iR iM eR eM c pl F h with hq | ⟨h1, h2, h3⟩
        · exact Or.inl hq
        · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, Or.inl hr⟩))
      · exact owed_kind iR iM eR eM c pl F (by rw [hr]; intro h0; cases h0) h
      · exact owed_kind iR iM eR eM c pl F (by rw [hr]; intro h0; cases h0) h)
  | (obtain ⟨o, ho, h⟩ := bind_ok_inv h; exact ack_or_nothing o ho h)

/-! ## `plan_first` -/

/-- `plan_again` plans the segment at `start` with `text` octets. -/
theorem plan_again_seq (c : conn.Conn B E) (start text : U64) (p : output.Plan)
    (h : output.Conn.plan_again iR iM eR eM c start text = ok p) :
    p.seq = start ∧ p.text = text := by
  unfold output.Conn.plan_again at h
  obtain ⟨fin, -, h⟩ := bind_ok_inv h
  obtain ⟨flags, -, h⟩ := bind_ok_inv h
  split at h
  · simp only [lift, bind_ok] at h
    obtain rfl := ok_inj h
    exact ⟨rfl, rfl⟩
  · obtain rfl := ok_inj h
    exact ⟨rfl, rfl⟩

/-- `plan_again` carries the FIN when the segment ends at a sent FIN. -/
theorem plan_again_fin_bit (c : conn.Conn B E) (start text at0 : U64) (p : output.Plan)
    (h : output.Conn.plan_again iR iM eR eM c start text = ok p)
    (hfin : c.incarnation.send.fin = .Sent at0) (hat : start.val + text.val = at0.val) :
    p.flags &&& arrive.FIN ≠ 0#u8 := by
  unfold output.Conn.plan_again at h
  rw [hfin] at h
  obtain ⟨fin, hfr, h⟩ := bind_ok_inv h
  obtain ⟨i, hi, hfr⟩ := bind_ok_inv hfr
  have hv := TcpLayerScoreboard.add_ok _ _ _ hi
  have hi' : i = at0 := UScalar.eq_of_val_eq (by rw [hv, hat])
  have hfin_t : fin = true := by rw [← ok_inj hfr]; simp [hi']
  subst hfin_t
  obtain ⟨flags, hflags, h⟩ := bind_ok_inv h
  have hfl : flags = arrive.ACK ||| arrive.PSH ∨ flags = arrive.ACK := by
    split at hflags <;> (obtain rfl := ok_inj hflags; first | exact Or.inl rfl | exact Or.inr rfl)
  simp only [↓reduceIte, lift, bind_ok] at h
  obtain rfl := ok_inj h
  rcases hfl with rfl | rfl
  · dsimp only; unfold arrive.ACK arrive.PSH arrive.FIN; decide
  · dsimp only; unfold arrive.ACK arrive.FIN; decide

/-- **`plan_first`'s segment**: it has sequence space (text, or the FIN), and it starts at
SND.UNA unless the scoreboard holds runs (then it starts at the first hole the scoreboard
shows from `HighRxt`). -/
theorem plan_first_shape (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_first iR iM eR eM c = ok (some pl)) :
    (0 < pl.text.val ∨ pl.flags &&& arrive.FIN ≠ 0#u8) ∧
      (pl.seq = c.incarnation.send.una ∨ 0 < c.sacked.len.val) := by
  unfold output.Conn.plan_first at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain rfl := Option.some.inj (ok_inj h)
    exact ⟨Or.inl (show 0 < (1#u64 : U64).val by decide), Or.inl rfl⟩
  · obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨⟨h_start, h_end⟩, -, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    obtain ⟨⟨start, avail⟩, hsa, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    have hstart : start = c.incarnation.send.una ∨ 0 < c.sacked.len.val := by
      split at hsa
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        right
        have := hc.1
        simp only [gt_iff_lt, UScalar.lt_equiv] at this
        exact this
      · left
        obtain ⟨_, -, hsa⟩ := bind_ok_inv hsa
        obtain ⟨_, -, hsa⟩ := bind_ok_inv hsa
        obtain ⟨_, -, hsa⟩ := bind_ok_inv hsa
        exact (Prod.mk.inj (ok_inj hsa)).1.symm
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨p, hp, h⟩ := bind_ok_inv h
    obtain ⟨i7, hi7, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨hseq, -⟩ := plan_again_seq iR iM eR eM _ _ _ p hp
    split at h
    · cases (ok_inj h)
    · rename_i hne
      obtain rfl := Option.some.inj (ok_inj h)
      have hi7' : i7 = p.flags &&& arrive.FIN := by simpa [lift] using hi7.symm
      refine ⟨?_, by rw [hseq]; exact hstart⟩
      by_cases ht : p.text = 0#u64
      · right
        intro h0
        apply hne
        simp [ht, hi7', h0]
      · left
        have : p.text.val ≠ 0 := fun hv => ht (UScalar.eq_of_val_eq (by rw [hv]; rfl))
        omega

/-- **The first resend owed gives a segment** on a row in fast recovery with something
outstanding, an empty scoreboard, an open send window, a positive data MSS, and text held or our
FIN at SND.UNA. (Without these `plan_first` can give none: a closed window or a data MSS of
zero leaves no octet to send again, and `plan_owed` then runs `plan_new`.) -/
theorem plan_resend_first_some (c : conn.Conn B E)
    (hfirst : c.incarnation.resend = .First)
    (hfast : c.incarnation.congestion.recovery = .Fast)
    (hlt : c.incarnation.send.una.val < c.incarnation.send.max.val)
    (hboard : c.sacked.len = 0#usize)
    (hwin : 0 < c.incarnation.send.window.val)
    (hmss : ∀ m, output.Conn.data_mss iR iM eR eM c = ok m → 0 < m.val)
    (hheld : c.send_buffer.len.val = 0 →
      ∃ at0 : U64, c.incarnation.send.fin = .Sent at0 ∧ at0.val = c.incarnation.send.una.val) :
    output.Conn.plan_resend iR iM eR eM c ≠ ok none := by
  intro hnone
  unfold output.Conn.plan_resend at hnone
  rw [hfirst] at hnone
  simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hnone
  have hc_eq : ({ c with incarnation := { c.incarnation with resend := conn.Resend.First } } :
      conn.Conn B E) = c := by rw [← hfirst]
  rw [hc_eq] at hnone
  unfold output.Conn.plan_first at hnone
  rw [hfast] at hnone
  simp only [bind_ok, uncurry_apply_pair] at hnone
  have hc_eq2 : ({ c with incarnation := { c.incarnation with
      congestion := { c.incarnation.congestion with recovery := congestion.Recovery.Fast } } } :
      conn.Conn B E) = c := by rw [← hfast]
  rw [hc_eq2] at hnone
  obtain ⟨_, -, h⟩ := bind_ok_inv hnone
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨h_start, h_end⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨⟨start, avail⟩, hsa, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have hsa' : start = c.incarnation.send.una ∧
      avail.val = min (c.incarnation.send.max.val - c.incarnation.send.una.val)
        c.send_buffer.len.val := by
    split at hsa
    · rename_i hc
      exfalso
      rw [hboard] at hc
      simp at hc
    · obtain ⟨i3, hi3, hsa⟩ := bind_ok_inv hsa
      obtain ⟨i4, hi4, hsa⟩ := bind_ok_inv hsa
      obtain ⟨i5, hi5, hsa⟩ := bind_ok_inv hsa
      obtain ⟨h1, h2⟩ := Prod.mk.inj (ok_inj hsa)
      refine ⟨h1.symm, ?_⟩
      rw [← h2, TcpLayerScoreboard.min64_val hi5, TcpLayerScoreboard.sub0_val hi3]
      have : i4 = UScalar.cast .U64 c.send_buffer.len := by simpa [lift] using hi4.symm
      rw [this, TcpLayerScoreboard.cast_usize_u64]
  obtain ⟨hstart, havail⟩ := hsa'
  subst hstart
  obtain ⟨w, hw, h⟩ := bind_ok_inv h
  have hw' : w = core.num.U64.saturating_add c.incarnation.send.una c.incarnation.send.window := by
    simpa [lift] using hw.symm
  obtain ⟨room, hroom, h⟩ := bind_ok_inv h
  obtain ⟨m, hm, h⟩ := bind_ok_inv h
  obtain ⟨i5, hi5, h⟩ := bind_ok_inv h
  obtain ⟨i6, hi6, h⟩ := bind_ok_inv h
  obtain ⟨p, hp, h⟩ := bind_ok_inv h
  obtain ⟨i7, hi7, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  have hi7' : i7 = p.flags &&& arrive.FIN := by simpa [lift] using hi7.symm
  obtain ⟨-, htext⟩ := plan_again_seq iR iM eR eM _ _ _ p hp
  split at h
  · rename_i hc
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt,
      UScalar.lt_equiv, Nat.lt_irrefl, false_and, or_false] at hc
    obtain ⟨ht0, hf0⟩ := hc
    have hmpos := hmss m hm
    have hroomv := TcpLayerScoreboard.sub0_val hroom
    have hwv : w.val = min (UScalar.max .U64)
        (c.incarnation.send.una.val + c.incarnation.send.window.val) := by
      rw [hw', core.num.U64.saturating_add_val_eq]
    have hmaxb : c.incarnation.send.max.val ≤ UScalar.max .U64 := by
      have := c.incarnation.send.max.hBounds
      rw [UScalar.max_def]
      simp only [UScalarTy.numBits] at this ⊢
      omega
    have h6 := TcpLayerScoreboard.min64_val hi6
    have h5 := TcpLayerScoreboard.min64_val hi5
    have hi6z : i6.val = 0 := by rw [← htext, ht0]; rfl
    have hlen0 : c.send_buffer.len.val = 0 := by omega
    obtain ⟨at0, hat, hatv⟩ := hheld hlen0
    have hbit := plan_again_fin_bit iR iM eR eM c _ i6 at0 p hp hat (by omega)
    exact hbit (by rw [← hi7', hf0])
  · cases (ok_inj h)

end Kind

end TcpLayerTopRoundPlan
