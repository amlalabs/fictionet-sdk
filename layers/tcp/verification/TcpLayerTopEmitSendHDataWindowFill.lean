import TcpLayerTopEmitSendCtx

/-! # Row emit: `DataWindowOk` for the segment a row emits

RFC 9293 section 3.8.6.2.1 and RFC 7323 section 2.4: every data octet the row sends lies in the
peer's window from SND.UNA, or is the one octet of a zero-window probe at SND.UNA.

* `plan_window`: every segment `output.Conn.plan` plans (`layers/tcp/src/output.rs`) has no text,
  ends by SND.UNA + SND.WND, or is one octet at or below SND.UNA (the zero-window probe of
  `plan_first`, the persist probe of `plan_new` with SND.MAX = SND.UNA). New text is what
  `sendable_unsent` / `fits` / Limited Transmit allow (within SND.UNA + min(SND.WND, cwnd));
  `plan_first` and `plan_lost` cut a resend at `room = SND.UNA + SND.WND - start`.
* `dataWindow_of_ctx`: text goes only once our SYN is acknowledged, so the specification's send
  window is set (`synAcked_false_of_wnd_none`); its SND.UNA is the row's, and the row's
  `send.window` is the effective width, at most SND.WND (`sndState_effWnd_le_wnd`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerAcceptable (sub0_spec ok_of_spec)
open TcpLayerArrive (ok_inj bind_ok_inv add_ok sub_ok mul_ok min64_val)

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace TcpLayerTopEmitSendHDataWindowFill

section plan
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- A planned segment carries no text, ends by SND.UNA + SND.WND, or is one octet at or below
SND.UNA. -/
def PlanInWindow (c : conn.Conn B E) (pl : output.Plan) : Prop :=
  pl.text.val = 0 ∨
    pl.seq.val + pl.text.val ≤ c.incarnation.send.una.val + c.incarnation.send.window.val ∨
    (pl.text.val = 1 ∧ pl.seq.val ≤ c.incarnation.send.una.val)

theorem plan_first_window (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_first iR iM eR eM c = ok (some pl)) : PlanInWindow c pl := by
  unfold output.Conn.plan_first at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨d0, hd0, h⟩ := bind_ok_inv h
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain rfl := Option.some.inj (ok_inj h)
    exact Or.inr (Or.inr ⟨rfl, le_refl _⟩)
  obtain ⟨i, hi, h⟩ := bind_ok_inv h
  obtain ⟨fr, hfr, h⟩ := bind_ok_inv h
  obtain ⟨⟨hs, he⟩, hfh, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨⟨start, avail⟩, hsa, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨w, hw, h⟩ := bind_ok_inv h
  have hw' : w = core.num.U64.saturating_add c.incarnation.send.una c.incarnation.send.window := by
    simpa [lift] using hw.symm
  obtain ⟨room, hroom, h⟩ := bind_ok_inv h
  have hroomv := TcpLayerScoreboard.sub0_val hroom
  obtain ⟨i4, -, h⟩ := bind_ok_inv h
  obtain ⟨i5, -, h⟩ := bind_ok_inv h
  obtain ⟨i6, hi6, h⟩ := bind_ok_inv h
  have hi6v := min64_val _ _ _ hi6
  obtain ⟨p, hp, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  split at h
  · cases ok_inj h
  · obtain rfl := Option.some.inj (ok_inj h)
    obtain ⟨e1, e2⟩ := TcpLayerSegmentOut.plan_again_fields iR iM eR eM _ _ _ _ hp
    have hwv : w.val = min (UScalar.max .U64)
        (c.incarnation.send.una.val + c.incarnation.send.window.val) := by
      rw [hw', core.num.U64.saturating_add_val_eq]
    have hsb : start.val ≤ UScalar.max .U64 := by
      have := start.hBounds
      rw [UScalar.max_def]
      simp only [UScalarTy.numBits] at this ⊢
      omega
    rw [PlanInWindow, e1, e2]
    rcases Nat.eq_zero_or_pos i6.val with h0 | hpos
    · exact Or.inl h0
    · right; left; omega

theorem plan_lost_window (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_lost iR iM eR eM c = ok (some pl)) : PlanInWindow c pl := by
  unfold output.Conn.plan_lost at h
  obtain ⟨frm, -, h⟩ := bind_ok_inv h
  obtain ⟨edge, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨hs, he⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  split at h
  · cases ok_inj h
  · obtain ⟨i, -, h⟩ := bind_ok_inv h
    obtain ⟨i1, -, h⟩ := bind_ok_inv h
    obtain ⟨held, -, h⟩ := bind_ok_inv h
    obtain ⟨w, hw, h⟩ := bind_ok_inv h
    have hw' : w = core.num.U64.saturating_add c.incarnation.send.una c.incarnation.send.window := by
      simpa [lift] using hw.symm
    obtain ⟨room, hroom, h⟩ := bind_ok_inv h
    have hroomv := TcpLayerScoreboard.sub0_val hroom
    obtain ⟨i2, -, h⟩ := bind_ok_inv h
    obtain ⟨i3, -, h⟩ := bind_ok_inv h
    obtain ⟨dm, -, h⟩ := bind_ok_inv h
    obtain ⟨text0, -, h⟩ := bind_ok_inv h
    obtain ⟨text, htext, h⟩ := bind_ok_inv h
    have htextv := min64_val _ _ _ htext
    obtain ⟨i4, -, h⟩ := bind_ok_inv h
    obtain ⟨i5, -, h⟩ := bind_ok_inv h
    split at h
    · cases ok_inj h
    · obtain ⟨p, hp, h⟩ := bind_ok_inv h
      obtain rfl := Option.some.inj (ok_inj h)
      obtain ⟨e1, e2⟩ := TcpLayerSegmentOut.plan_again_fields iR iM eR eM _ _ _ _ hp
      have hwv : w.val = min (UScalar.max .U64)
          (c.incarnation.send.una.val + c.incarnation.send.window.val) := by
        rw [hw', core.num.U64.saturating_add_val_eq]
      have hsb : hs.val ≤ UScalar.max .U64 := by
        have := hs.hBounds
        rw [UScalar.max_def]
        simp only [UScalarTy.numBits] at this ⊢
        omega
      rw [PlanInWindow, e1, e2]
      rcases Nat.eq_zero_or_pos text.val with h0 | hpos
      · exact Or.inl h0
      · right; left; omega

theorem piw_next (c : conn.Conn B E) (pl : output.Plan) (hseq : pl.seq = c.incarnation.send.next)
    (h : pl.text.val = 0 ∨ c.incarnation.send.next.val + pl.text.val ≤
      c.incarnation.send.una.val + min c.incarnation.send.window.val c.incarnation.congestion.cwnd.val) :
    PlanInWindow c pl := by
  rcases h with h0 | h1
  · exact Or.inl h0
  · right; left; rw [hseq]; omega

theorem piw_probe (c : conn.Conn B E) (pl : output.Plan) (hseq : pl.seq = c.incarnation.send.next)
    (htext : pl.text.val = 1) (hmu : c.incarnation.send.max = c.incarnation.send.una)
    (hnm : c.incarnation.send.next.val ≤ c.incarnation.send.max.val) : PlanInWindow c pl := by
  right; right
  refine ⟨htext, ?_⟩
  rw [hseq, ← hmu]; exact hnm

theorem plan_ack_zero (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_ack iR iM eR eM c = ok (some pl)) : pl.text.val = 0 := by
  unfold output.Conn.plan_ack at h
  obtain ⟨b, -, h⟩ := bind_ok_inv h
  split at h
  · obtain rfl := Option.some.inj (ok_inj h)
    rfl
  · simp at h

theorem plan_ack_text (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_ack iR iM eR eM c = ok (some pl)) : PlanInWindow c pl :=
  Or.inl (plan_ack_zero iR iM eR eM c pl h)

theorem plan_ecn_hold_window (c : conn.Conn B E) (u : U64) (pl : output.Plan)
    (h : output.Conn.plan_ecn_hold iR iM eR eM c u = ok (.Segment pl)) : PlanInWindow c pl := by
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
  have handle_fin_tail :
      (do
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
            | some p => ok (output.Planned.Segment p)) = ok (.Segment pl) → PlanInWindow c pl := by
    intro ht
    obtain ⟨_, -, ht⟩ := bind_ok_inv ht
    split at ht
    · obtain ⟨_, -, ht⟩ := bind_ok_inv ht
      have e := ok_inj ht; simp only [output.Planned.Segment.injEq] at e; subst e
      exact Or.inl rfl
    · obtain ⟨b2, -, ht⟩ := bind_ok_inv ht
      split at ht
      · obtain ⟨i, hi, ht⟩ := bind_ok_inv ht
        have e := ok_inj ht; simp only [output.Planned.Segment.injEq] at e; subst e
        exact Or.inl rfl
      · obtain ⟨o, ho, ht⟩ := bind_ok_inv ht
        split at ht
        · split at ht <;> simp at ht
        · rename_i p
          have e := ok_inj ht; simp only [output.Planned.Segment.injEq] at e; subst e
          exact plan_ack_text iR iM eR eM _ _ ho
  split at h
  · obtain ⟨i, hi, h⟩ := bind_ok_inv h
    have hiv := TcpLayerSegmentOut.sendable_unsent_val iR iM eR eM c u mss i hi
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
        apply piw_next c _ rfl
        rcases hiv with h0 | ⟨h1, h2⟩
        · left; dsimp only; omega
        · right; dsimp only; omega
      · have e := ok_inj h; simp only [output.Planned.Segment.injEq] at e; subst e
        apply piw_next c _ rfl
        rcases hiv with h0 | ⟨h1, h2⟩
        · left; dsimp only; omega
        · right; dsimp only; omega
    · exact handle_fin_tail h
  · exact handle_fin_tail h

theorem plan_window (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan iR iM eR eM c = ok (.Segment pl))
    (hnm : c.incarnation.send.next.val ≤ c.incarnation.send.max.val) :
    PlanInWindow c pl := by
  have son : ∀ o, output.segment_or_nothing o = ok (.Segment pl) → o = some pl := by
    intro o ho
    unfold output.segment_or_nothing at ho
    split at ho
    · simp at ho
    · have := ok_inj ho; simp only [output.Planned.Segment.injEq] at this; rw [this]
  have syn : ∀ f, output.Conn.plan_syn iR iM eR eM c f = ok (some pl) → PlanInWindow c pl := by
    intro f hs
    unfold output.Conn.plan_syn at hs
    split at hs
    · rename_i he; obtain rfl := Option.some.inj (ok_inj hs); exact Or.inl rfl
    · exact plan_ack_text iR iM eR eM c pl hs
  have ite_ok : ∀ {α : Type} {P : Prop} {p : Prop} [Decidable p] {a b : Result α} {r : α},
      (if p then a else b) = ok r → (a = ok r → P) → (b = ok r → P) → P := by
    intro α P p _ a b r h ha hb
    split at h
    · exact ha h
    · exact hb h
  have handle_tx : ∀ (c' : conn.Conn B E) (u : U64) (counted : Bool),
      c' = c → output.Conn.plan_new_tx iR iM eR eM c' u counted = ok (.Segment pl) → PlanInWindow c pl := by
    intro c' u counted hceq hs
    rcases hceq with rfl
    unfold output.Conn.plan_new_tx at hs
    apply ite_ok hs
    · intro hs; exact plan_ecn_hold_window iR iM eR eM _ _ _ hs
    · intro hs
      obtain ⟨mss, hmss, hs⟩ := bind_ok_inv hs
      obtain ⟨ts_room, -, hs⟩ := bind_ok_inv hs
      obtain ⟨⟨r, in_fast⟩, hr, hs⟩ := bind_ok_inv hs
      have hr_eq : r = c'.incarnation.congestion.recovery := by
        cases hx : c'.incarnation.congestion.recovery <;> rw [hx] at hr <;> exact (Prod.mk.inj (ok_inj hr)).1.symm
      subst hr_eq
      simp only [uncurry_apply_pair] at hs
      obtain ⟨hold, -, hs⟩ := bind_ok_inv hs
      obtain ⟨_, -, hs⟩ := bind_ok_inv hs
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
                | some p => ok (output.Planned.Segment p)) = ok (.Segment pl) → PlanInWindow c' pl := by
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
            rcases TcpLayerSegmentOut.fits_val iR iM eR eM c1 u mss i0 hi0 with h1 | h0
            · have hm := TcpLayerSegmentOut.fits_mss iR iM eR eM c1 u mss i0 hi0
              rw [hs1, hcw1] at h1
              exact piw_next c' _ (by rw [hs1]) (Or.inr (by dsimp only; omega))
            · exact Or.inl (by dsimp only; omega)
          · have e := ok_inj ht; simp only [output.Planned.Segment.injEq] at e; subst e
            have hmu : c'.incarnation.send.max = c'.incarnation.send.una := by
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.1.1.1.2
            exact piw_probe c' _ (by rw [hs1]) (by simp) hmu hnm
        · obtain ⟨b2, -, ht⟩ := bind_ok_inv ht
          split at ht
          · rename_i hc2
            obtain ⟨i, hi, ht⟩ := bind_ok_inv ht
            have e := ok_inj ht; simp only [output.Planned.Segment.injEq] at e; subst e
            obtain ⟨h1, h2⟩ := sub_ok _ _ _ hi
            have one : (1#u64 : U64).val = 1 := rfl
            have hmu : c'.incarnation.send.max = c'.incarnation.send.una := by
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2; rw [← hs1]; exact hc2.1.2
            exact Or.inl rfl
          · obtain ⟨o, ho, ht⟩ := bind_ok_inv ht
            split at ht
            · split at ht <;> simp at ht
            · rename_i p
              have e := ok_inj ht; simp only [output.Planned.Segment.injEq] at e; subst e
              exact Or.inl (plan_ack_zero iR iM eR eM c1 p ho)
      split at hs
      · obtain ⟨⟨s, r1, text⟩, htext, hs⟩ := bind_ok_inv hs
        have hst : s = c'.incarnation.send ∧ (text.val = 0 ∨
            c'.incarnation.send.next.val + text.val ≤ c'.incarnation.send.una.val + min c'.incarnation.send.window.val c'.incarnation.congestion.cwnd.val) := by
          split at htext
          · obtain ⟨i0, hi0, htext⟩ := bind_ok_inv htext
            have hi0_v := TcpLayerSegmentOut.sendable_pick_val iR iM eR eM _ counted u mss i0 hi0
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
              · exact Or.inr (by dsimp only at h1; omega)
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
            · exact Or.inl h0
            · exact piw_next _ _ rfl (Or.inr h1)
          · have e := ok_inj hs; simp only [output.Planned.Segment.injEq] at e; subst e
            rcases htv with h0 | h1
            · exact Or.inl h0
            · exact piw_next _ _ rfl (Or.inr h1)
        · exact handle_tail { c' with incarnation := { c'.incarnation with congestion := { c'.incarnation.congestion with recovery := c'.incarnation.congestion.recovery, repair := r1 } } }
            rfl rfl rfl rfl rfl hs
      · exact handle_tail { c' with incarnation := { c'.incarnation with congestion := { c'.incarnation.congestion with recovery := c'.incarnation.congestion.recovery } } }
          rfl rfl rfl rfl rfl hs
  have handle_text : ∀ (u t : U64),
      (t.val = 0 ∨ (c.incarnation.send.next.val + t.val ≤
        c.incarnation.send.una.val + min c.incarnation.send.window.val c.incarnation.congestion.cwnd.val ∧
        t.val ≤ c.incarnation.agreed.send_mss.val)) →
      output.Conn.plan_new_text iR iM eR eM c u t = ok (.Segment pl) → PlanInWindow c pl := by
    intro u t htv hs
    unfold output.Conn.plan_new_text at hs
    obtain ⟨fin, -, hs⟩ := bind_ok_inv hs
    split at hs
    · obtain ⟨fl, -, hs⟩ := bind_ok_inv hs
      split at hs
      · obtain ⟨_, -, hs⟩ := bind_ok_inv hs
        have e := ok_inj hs; simp only [output.Planned.Segment.injEq] at e; subst e
        rcases htv with h0 | h1
        · exact Or.inl h0
        · exact piw_next _ _ rfl (Or.inr h1.1)
      · have e := ok_inj hs; simp only [output.Planned.Segment.injEq] at e; subst e
        rcases htv with h0 | h1
        · exact Or.inl h0
        · exact piw_next _ _ rfl (Or.inr h1.1)
    · obtain ⟨b, hb, hs⟩ := bind_ok_inv hs
      split at hs
      · rename_i hc
        obtain ⟨f, hf, hs⟩ := bind_ok_inv hs
        obtain ⟨_, -, hs⟩ := bind_ok_inv hs
        have hbt : b = true := by simp only [Bool.and_eq_true] at hc; exact hc.1.1.1
        split at hs
        · have e := ok_inj hs; simp only [output.Planned.Segment.injEq] at e; subst e
          rcases TcpLayerSegmentOut.fits_val iR iM eR eM _ _ _ _ hf with h1 | h0
          · exact piw_next _ _ rfl (Or.inr h1)
          · exact Or.inl h0
        · have e := ok_inj hs; simp only [output.Planned.Segment.injEq] at e; subst e
          have hmu : c.incarnation.send.max = c.incarnation.send.una := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.1.1.2
          have hmss0 : 0 < c.incarnation.agreed.send_mss.val := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.2
          exact piw_probe _ _ rfl (by simp) hmu hnm
      · obtain ⟨b2, -, hs⟩ := bind_ok_inv hs
        split at hs
        · rename_i hc2
          obtain ⟨i, hi, hs⟩ := bind_ok_inv hs
          have e := ok_inj hs; simp only [output.Planned.Segment.injEq] at e; subst e
          obtain ⟨h1, h2⟩ := sub_ok _ _ _ hi
          have one : (1#u64 : U64).val = 1 := rfl
          have hmu : c.incarnation.send.max = c.incarnation.send.una := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2; exact hc2.1.2
          exact Or.inl rfl
        · obtain ⟨o, ho, hs⟩ := bind_ok_inv hs
          split at hs
          · split at hs <;> simp at hs
          · rename_i p
            have e := ok_inj hs; simp only [output.Planned.Segment.injEq] at e; subst e
            exact plan_ack_text iR iM eR eM c p ho
  have handle_fast : ∀ (c' : conn.Conn B E) (u : U64),
      c' = c →
      (do
        let (a, text) ←
          if u > 0#u64 then do
            let text1 ← output.Conn.sendable_unsent iR iM eR eM c' u c.incarnation.agreed.send_mss
            ok (c.incarnation.agreed, text1)
          else ok (c.incarnation.agreed, 0#u64)
        output.Conn.plan_new_text iR iM eR eM { c' with incarnation := { c'.incarnation with agreed := a } } u text) = ok (.Segment pl) → PlanInWindow c pl := by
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
        exact ⟨rfl, TcpLayerSegmentOut.sendable_unsent_val iR iM eR eM c' u c'.incarnation.agreed.send_mss t1 ht1⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hat)
        exact ⟨rfl, Or.inl rfl⟩
    obtain ⟨rfl, htv⟩ := ha_t
    exact handle_text u t htv hs
  have handle_cold : ∀ (c' : conn.Conn B E) (u : U64),
      c' = c → output.Conn.plan_new_cold iR iM eR eM c' u = ok (.Segment pl) → PlanInWindow c pl := by
    intro c' u hceq hs
    rcases hceq with rfl
    unfold output.Conn.plan_new_cold at hs
    obtain ⟨limited, hlimited, hs⟩ := bind_ok_inv hs
    cases limited with
    | some p =>
      have hplan := ok_inj hs
      simp only [output.Planned.Segment.injEq] at hplan
      subst p
      obtain ⟨lb, hseqn, -⟩ := TcpLayerSegmentOut.plan_limited_transmit_bounds iR iM eR eM c' u pl hlimited
      obtain ⟨_, _, _, _, _, _, win, _, _⟩ := lb
      right; left; rw [hseqn]; exact win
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
              exact ⟨rfl, TcpLayerSegmentOut.sendable_counted_val iR iM eR eM c' u c'.incarnation.agreed.send_mss t1 ht1⟩
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hat)
              exact ⟨rfl, Or.inl rfl⟩
          obtain ⟨rfl, htv⟩ := ha_t
          exact handle_text u t htv hs
      · intro hs; exact handle_tx c' u false rfl hs
  have nw : output.Conn.plan_new iR iM eR eM c = ok (.Segment pl) → PlanInWindow c pl := by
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
        exact plan_ack_text iR iM eR eM _ _ ho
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
  have opn : output.Conn.plan_open iR iM eR eM c = ok (.Segment pl) → PlanInWindow c pl := by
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
              exact plan_ack_text iR iM eR eM _ _ ho1
          · intro hs
            have e := ok_inj hs; simp only [output.Planned.Segment.injEq] at e; subst e
            rw [TcpLayerSackEcn.plan_resend_rfc iR iM eR eM c] at ho
            have key : (c.incarnation.resend = conn.Resend.Lost ∧
                  output.Conn.plan_lost iR iM eR eM c = ok (some p)) ∨
                output.Conn.plan_first iR iM eR eM c = ok (some p) := by
              cases hr : c.incarnation.resend <;> rw [hr] at ho <;> dsimp only at ho <;>
                first | exact Or.inl ⟨rfl, ho⟩ | exact Or.inr ho
            rcases key with ⟨hr, hpl⟩ | hp
            · exact plan_lost_window iR iM eR eM c _ hpl
            · exact plan_first_window iR iM eR eM c _ hp
  have syn_rcvd : output.Conn.plan_syn_received iR iM eR eM c = ok (.Segment pl) → PlanInWindow c pl := by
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
          exact Or.inl rfl
        · intro hs
          obtain ⟨o, ho, hs⟩ := bind_ok_inv hs
          have := son o hs; subst this
          exact plan_ack_text iR iM eR eM c pl ho
      · intro hs
        obtain ⟨o, ho, hs⟩ := bind_ok_inv hs
        have := son o hs; subst this
        exact plan_ack_text iR iM eR eM c pl ho
  unfold output.Conn.plan at h
  split at h
  all_goals first
    | exact opn h
    | exact syn_rcvd h
    | (obtain ⟨o, ho, h⟩ := bind_ok_inv h
       have := son o h; subst this
       first | exact plan_ack_text iR iM eR eM c pl ho | exact syn _ ho)
    | (obtain ⟨i, -, h⟩ := bind_ok_inv h
       obtain ⟨o, ho, h⟩ := bind_ok_inv h
       have := son o h; subst this
       exact syn _ ho)



end plan

open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopEmitSendCtx

/-- The offset of octet `b + i` from `a` in 32-bit sequence space. -/
theorem off_eq (a b i : Nat) (hab : a ≤ b) :
    ((UInt32.ofNat b + UInt32.ofNat i) - UInt32.ofNat a).toNat = (b + i - a) % 4294967296 := by
  simp only [UInt32.toNat_sub, UInt32.toNat_add, UInt32.toNat_ofNat']
  omega

variable {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {end1 : U64}

/-- RFC 9293 section 3.8.6.2.1, RFC 7323 section 2.4: the emitted segment's data octets lie in
the peer's window, or form a zero-window probe at SND.UNA. -/
theorem dataWindow_of_ctx
    (C : EmitSendCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg end1) :
    DataWindowOk inc.agreed inc.proto (emitTx s' row inc hd out' seg).seg := by
  show DataWindowOk inc.agreed inc.proto seg
  unfold DataWindowOk
  split
  · trivial
  intro _ i hi
  have hpos : 0 < s'.built.plan.text.val := by rw [← C.hdlen]; omega
  obtain ⟨una_le, end_le, synbit⟩ := C.hspan hpos
  have hsynf : seg.header.flags.syn = false := C.hsyn.trans synbit
  have hft := C.hft
  -- Text goes only once our SYN is acknowledged.
  have hiss : row.send.iss.val < row.send.una.val := by
    have hiss_una : row.send.iss.val ≤ row.send.una.val := C.ready.iss_una
    by_cases hu : row.send.una = row.send.iss
    · exfalso
      have hempty : row.send_buffer.len = 0#usize → False := by
        intro h0
        have h0v : row.send_buffer.len.val = 0 := by rw [h0]; rfl
        change row.send.una.val ≤ s'.built.plan.seq.val at una_le
        change s'.built.plan.seq.val + s'.built.plan.text.val ≤
          row.send.una.val + row.send_buffer.len.val at end_le
        omega
      rcases (C.hRows.syn_una_iss_sync at_ row C.hslot hft).2 hu with h | h | h | h
      · have := (C.hff.synSent_only h).1
        rw [this] at hpos; exact absurd hpos (by decide)
      · have := C.hff.synRecv_no_text h
        rw [this] at hpos; exact absurd hpos (by decide)
      · exact hempty (C.hrm0.syn_unacked_no_text hft hu h)
      · exact hempty (C.hreads.closing_no_text h hu)
    · have hne : row.send.una.val ≠ row.send.iss.val := fun h => hu (UScalar.eq_of_val_eq h)
      omega
  have hlt : row.send.iss.val < row.send.max.val := Nat.lt_of_lt_of_le hiss C.ready.una_max
  have hntw : row.state ≠ .TimeWait := C.ready.occupied_not_time_wait (Or.inl hpos)
  obtain ⟨-, huna, -, hsa, -, hwin, -⟩ := C.hrm0.snd_sync hft hlt
  -- The segment's first data octet is its sequence number, the plan's.
  have hfirst : seg.firstDataSeq = UInt32.ofNat s'.built.plan.seq.val := by
    rw [Segment.firstDataSeq, hsynf, C.hseq]; rfl
  -- The plan's text lies in the send window, or is one octet at SND.UNA.
  obtain ⟨source, hsend, -, hplan⟩ := C.ready.plan_origin hpos
  have hnm : source.incarnation.send.next.val ≤ source.incarnation.send.max.val := by
    have := C.ready.next_max
    simp only [conn.Conn.send] at hsend this
    rw [hsend]; exact this
  have hpw := plan_window _ _ _ _ source _ hplan hnm
  simp only [conn.Conn.send] at hsend
  unfold PlanInWindow at hpw
  rw [hsend] at hpw
  cases hw : (sndState inc.agreed inc.proto).wnd with
  | none =>
    have := TcpProtoSpec.SendStream.synAcked_false_of_wnd_none inc.agreed inc.proto hw
    rw [hsa] at this
    simp at this
    omega
  | some w =>
    obtain ⟨-, -, heff⟩ := hwin hntw w.1 w.2.1 w.2.2 hw
    have hle := TcpLayerTopTimersRtoRfc.sndState_effWnd_le_wnd inc.agreed inc.proto w hw
    simp only [peerAckWindow, hw, Option.map_some]
    rw [hfirst, huna, off_eq _ _ _ una_le]
    have hit : i < s'.built.plan.text.val := by rw [← C.hdlen]; exact hi
    simp only [conn.Conn.send] at heff una_le hpw
    rcases hpw with h0 | hin | ⟨h1, hsu⟩
    · omega
    · left; omega
    · by_cases hz : w.2.2 = 0
      · right; left; exact ⟨hz, by omega⟩
      · left; omega

end TcpLayerTopEmitSendHDataWindowFill
