import FictionetLayerTcp
import TcpLayer.Effect.Tcp.ChosenOwed
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Effect.Tcp.Offer
import TcpLayer.Effect.Tcp.OfferAfterTick
import TcpLayer.Effect.Tcp.OfferReset
import TcpLayer.Effect.Tcp.OweWithTs
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult

/-! # What one `Tcp.offer` leaves of the host

Whatever it answers, an offer at `now` moves the host clock only forward
and at most to `now`, leaves the deferral (`deferred_mask`,
`deferred_at`, `owed_behind`) as it was, and only adds to the owed ring (an abort reset
`offer_reset` moves there). The cold walk (`ColdWalk.Keeps`) carries these
through its offers. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerColdWalk

open TcpLayerArrive (bind_ok_inv ok_inj)

section
variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- What an offer at `now` keeps of the host `s` in `s'`. -/
structure OfferFrame (now : U64) (s s' : Tcp M Bf Rn Rw Ow) : Prop where
  clock_ge : s.clock.val ≤ s'.clock.val
  clock_le : s'.clock.val ≤ max s.clock.val now.val
  mask : s'.deferred_mask = s.deferred_mask
  at_eq : s'.deferred_at = s.deferred_at
  owed_ge : s.owed_len.val ≤ s'.owed_len.val
  behind : s'.owed_behind = s.owed_behind

/-- The queue's chosen place stays. -/
theorem OfferFrame.chosen {now : U64} {s s' : Tcp M Bf Rn Rw Ow} (frame : OfferFrame now s s') :
    TcpEffect.chosenOwed s' = TcpEffect.chosenOwed s :=
  TcpEffect.chosenOwed_congr (by rw [frame.mask]) frame.behind

theorem OfferFrame.refl (now : U64) (s : Tcp M Bf Rn Rw Ow) : OfferFrame now s s :=
  ⟨le_refl _, Nat.le_max_left _ _, rfl, rfl, le_refl _, rfl⟩

/-- A frame from `s` to a state with the same clock, deferral and ring length. -/
theorem OfferFrame.same (now : U64) {s s' : Tcp M Bf Rn Rw Ow}
    (hc : s'.clock = s.clock) (hm : s'.deferred_mask = s.deferred_mask)
    (ha : s'.deferred_at = s.deferred_at) (ho : s'.owed_len = s.owed_len)
    (hb : s'.owed_behind = s.owed_behind) : OfferFrame now s s' :=
  ⟨by rw [hc], by rw [hc]; exact Nat.le_max_left _ _, hm, ha, by rw [ho], hb⟩

/-- A frame to `t` is one to any `u` with `t`'s clock, deferral and ring length. -/
theorem OfferFrame.of_same {now : U64} {s t u : Tcp M Bf Rn Rw Ow} (h : OfferFrame now s t)
    (hc : u.clock = t.clock) (hm : u.deferred_mask = t.deferred_mask)
    (ha : u.deferred_at = t.deferred_at) (ho : u.owed_len = t.owed_len)
    (hb : u.owed_behind = t.owed_behind) : OfferFrame now s u :=
  ⟨by rw [hc]; exact h.clock_ge, by rw [hc]; exact h.clock_le, hm.trans h.mask,
    ha.trans h.at_eq, by rw [ho]; exact h.owed_ge, hb.trans h.behind⟩

/-- A frame from `t` is one from any `s` with `t`'s clock, deferral and ring length. -/
theorem OfferFrame.pre {now : U64} {s t u : Tcp M Bf Rn Rw Ow} (h : OfferFrame now t u)
    (hc : t.clock = s.clock) (hm : t.deferred_mask = s.deferred_mask)
    (ha : t.deferred_at = s.deferred_at) (ho : t.owed_len = s.owed_len)
    (hb : t.owed_behind = s.owed_behind) : OfferFrame now s u :=
  ⟨by rw [← hc]; exact h.clock_ge, by rw [← hc]; exact h.clock_le, h.mask.trans hm,
    h.at_eq.trans ha, by rw [← ho]; exact h.owed_ge, h.behind.trans hb⟩

theorem OfferFrame.nothing {now : U64} {s t : Tcp M Bf Rn Rw Ow} (h : OfferFrame now s t) :
    OfferFrame now s { t with prepared := Prepared.Nothing } :=
  ⟨h.clock_ge, h.clock_le, h.mask, h.at_eq, h.owed_ge, h.behind⟩

theorem OfferFrame.trans {now : U64} {s t u : Tcp M Bf Rn Rw Ow}
    (h1 : OfferFrame now s t) (h2 : OfferFrame now t u) : OfferFrame now s u :=
  ⟨le_trans h1.clock_ge h2.clock_ge, by have := h1.clock_le; have := h2.clock_le; omega,
    h2.mask.trans h1.mask, h2.at_eq.trans h1.at_eq, le_trans h1.owed_ge h2.owed_ge,
    h2.behind.trans h1.behind⟩

theorem owe_with_ts_frame (now : U64) (s s' : Tcp M Bf Rn Rw Ow) (ends : conn.Ends)
    (reply : arrive.Reply) (tos : U8) (hop : Option U8) (ts_present : Bool) (ts_val ts_ecr : U32)
    (h : Tcp.owe_with_ts mem s ends reply tos hop ts_present ts_val ts_ecr = ok s') :
    OfferFrame now s s' := by
  have queued : ∀ (o : Owed) (r : Bool × Tcp M Bf Rn Rw Ow),
      TcpEffect.QueueOwedRun mem s o r → OfferFrame now s r.2 := by
    intro o r q
    cases q with
    | full => exact OfferFrame.same now rfl rfl rfl rfl rfl
    | queued _ _ _ _ _ grow =>
      have := TcpLayerArrive.add_ok _ _ _ grow
      exact ⟨le_refl _, Nat.le_max_left _ _, rfl, rfl, by dsimp only; omega, rfl⟩
  rcases (TcpEffect.owe_with_ts_effect mem s ends reply tos hop ts_present ts_val ts_ecr s').mp h with
    _ | _ | ⟨_, q⟩ | ⟨_, q⟩
  · exact OfferFrame.refl now s
  · exact OfferFrame.same now rfl rfl rfl rfl rfl
  · exact queued _ _ q
  · exact queued _ _ q

theorem offer_reset_frame (s : Tcp M Bf Rn Rw Ow) (at' : Usize) (now : U64) o s'
    (h : Tcp.offer_reset mem s at' now = ok (o, s')) : OfferFrame now s s' := by
  simp only [TcpEffect.Tcp.offer_reset_eq] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · rw [← (Prod.mk.inj (ok_inj h)).2]; exact OfferFrame.refl now s
  · obtain ⟨⟨_, s0⟩, hsc, h⟩ := bind_ok_inv h
    simp only [uncurry] at h
    have f0 : OfferFrame now s s0 := by
      rw [TcpLayerStepClock.step_clock_ite] at hsc
      split at hsc
      · rename_i hgt
        rw [← (Prod.mk.inj (ok_inj hsc)).2]
        have hc : (TcpLayerStepClock.clockAt now).val ≤ now.val := by
          have := TcpLayerStepClock.clockAt_val now
          have := TcpLayerStepClock.callTime_le now
          omega
        have : s.clock.val < (TcpLayerStepClock.clockAt now).val := hgt
        exact ⟨by dsimp only; omega, by dsimp only; omega, rfl, rfl, le_refl _, rfl⟩
      · rw [← (Prod.mk.inj (ok_inj hsc)).2]; exact OfferFrame.refl now s
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry] at h
    split at h
    · rw [← (Prod.mk.inj (ok_inj h)).2]; exact f0.of_same rfl rfl rfl rfl rfl
    · split at h
      · rw [← (Prod.mk.inj (ok_inj h)).2]; exact f0.of_same rfl rfl rfl rfl rfl
      · obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
        simp only [uncurry] at h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨s1, h1, h⟩ := bind_ok_inv h
        have f1 := owe_with_ts_frame mem now _ s1 _ _ _ _ _ _ _ h1
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        rw [← (Prod.mk.inj (ok_inj h)).2]
        exact (f0.trans (f1.pre rfl rfl rfl rfl rfl)).of_same rfl rfl rfl rfl rfl

/-- The planning tail of an offer, from `s` with the rows written back
and possibly the flags and the clock moved (`s0`). -/
private theorem offer_plan_branch_frame (s0 : Tcp M Bf Rn Rw Ow) (at' : Usize) (now : U64)
    (row : conn.Conn Bf Rn) (row_mut_back : Option (conn.Conn Bf Rn) → Rw) o s'
    (h : (if row.owes then do
        let (r, b) ← match row.reset with
          | conn.Reset.None => ok (conn.Reset.None, true)
          | conn.Reset.Owed _ _ _ _ _ _ _ => ok (row.reset, false)
        if b then
          let (i, eff) ← if now > s0.clock then ok (now, now) else ok (s0.clock, s0.clock)
          let (planned, c, b1) ← plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst
            { row with reset := r } s0.key s0.micros s0.built eff
          let (b2, c2, planned1) ←
            if planned = PLAN_AGAIN then do
              let (planned2, c3, b3) ← plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
                mem.coreconvertAsMutSelf_BufferSliceU8Inst
                mem.coreconvertAsRefSelf_RunsSliceRunInst
                mem.coreconvertAsMutSelf_RunsSliceRunInst c s0.key s0.micros b1 eff
              ok (b3, c3, planned2)
            else ok (b1, c, planned)
          if planned1 != 1#u8 then
            let t := row_mut_back (some c2)
            ok (none, { s0 with rows := t, built := b2, clock := i })
          else
            let i1 ← output.Built.length b2
            let t := row_mut_back (some c2)
            ok (some i1, { s0 with rows := t, prepared := (Prepared.Row at'), built := b2, clock := i })
        else
          let t := row_mut_back (some { row with reset := r })
          Tcp.offer_reset mem { s0 with rows := t } at' now
      else let t := row_mut_back (some row); ok (none, { s0 with rows := t })) = ok (o, s')) :
    OfferFrame now s0 s' := by
  have fi : ∀ (i e : U64), (if now > s0.clock then ok (now, now) else ok (s0.clock, s0.clock)) =
      ok (i, e) → s0.clock.val ≤ i.val ∧ i.val ≤ max s0.clock.val now.val := by
    intro i e hi
    split at hi
    · rename_i hgt
      obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hi)
      have : s0.clock.val < now.val := hgt
      omega
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hi)
      exact ⟨le_refl _, Nat.le_max_left _ _⟩
  split at h
  · obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry] at h
    split at h
    · obtain ⟨⟨i, _⟩, hi, h⟩ := bind_ok_inv h
      simp only [uncurry] at h
      obtain ⟨lo, hi'⟩ := fi _ _ hi
      obtain ⟨⟨_, _, _⟩, _, h⟩ := bind_ok_inv h
      simp only [uncurry] at h
      obtain ⟨⟨_, _, _⟩, _, h⟩ := bind_ok_inv h
      simp only [uncurry] at h
      split at h
      · rw [← (Prod.mk.inj (ok_inj h)).2]
        exact ⟨lo, hi', rfl, rfl, le_refl _, rfl⟩
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        rw [← (Prod.mk.inj (ok_inj h)).2]
        exact ⟨lo, hi', rfl, rfl, le_refl _, rfl⟩
    · exact (offer_reset_frame mem _ at' now o s' h).pre rfl rfl rfl rfl rfl
  · rw [← (Prod.mk.inj (ok_inj h)).2]; exact OfferFrame.same now rfl rfl rfl rfl rfl

theorem offer_after_tick_frame (s : Tcp M Bf Rn Rw Ow) (at' : Usize) (now eff : U64) o s'
    (hlo : s.clock.val ≤ eff.val) (hhi : eff.val ≤ max s.clock.val now.val)
    (h : Tcp.offer_after_tick mem s at' now eff = ok (o, s')) : OfferFrame now s s' := by
  simp only [TcpEffect.Tcp.offer_after_tick_eq] at h
  obtain ⟨⟨o0, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry] at h
  cases o0 with
  | none => rw [← (Prod.mk.inj (ok_inj h)).2]; exact OfferFrame.same now rfl rfl rfl rfl rfl
  | some row =>
    dsimp only at h
    obtain ⟨⟨⟨reported, advised⟩, row1⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry] at h
    obtain ⟨⟨t, b⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry] at h
    obtain ⟨b1, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨o1, back1⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry] at h
    have f0 : OfferFrame now s
        { s with rows := t, reports_owed := b, advice_owed := b1, clock := eff } :=
      ⟨hlo, hhi, rfl, rfl, le_refl _, rfl⟩
    cases o1 with
    | none =>
      dsimp only at h
      rw [← (Prod.mk.inj (ok_inj h)).2]; exact f0.of_same rfl rfl rfl rfl rfl
    | some row2 =>
      dsimp only at h
      have f1 := offer_plan_branch_frame mem
        { s with rows := t, reports_owed := b, advice_owed := b1, clock := eff }
        at' now row2 back1 o s' h
      exact ⟨le_trans f0.clock_ge f1.clock_ge,
        by have := f1.clock_le; dsimp only at this; omega,
        f1.mask.trans f0.mask, f1.at_eq.trans f0.at_eq, le_trans f0.owed_ge f1.owed_ge,
        f1.behind.trans f0.behind⟩

/-- Whatever it answers, an offer at `now` keeps `OfferFrame now`. -/
theorem offer_frame (s : Tcp M Bf Rn Rw Ow) (at' : Usize) (now : U64) o s'
    (h : Tcp.offer mem s at' now = ok (o, s')) : OfferFrame now s s' := by
  simp only [TcpEffect.Tcp.offer_eq] at h
  obtain ⟨⟨o0, back0⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry] at h
  cases o0 with
  | none => dsimp only at h; rw [← (Prod.mk.inj (ok_inj h)).2]; exact OfferFrame.same now rfl rfl rfl rfl rfl
  | some row =>
    dsimp only at h
    by_cases active : TcpLayerTier1.offerWakeActive row = true <;>
      simp only [active, ↓reduceIte] at h
    · obtain ⟨eff, heff, h⟩ := bind_ok_inv h
      have hb : s.clock.val ≤ eff.val ∧ eff.val ≤ max s.clock.val now.val := by
        split at heff
        · obtain rfl := ok_inj heff; exact ⟨le_refl _, Nat.le_max_left _ _⟩
        · rename_i hlt
          obtain rfl := ok_inj heff
          have : ¬ now.val < s.clock.val := hlt
          omega
      split at h
      · exact (offer_after_tick_frame mem _ at' now eff o s' (by exact hb.1) (by exact hb.2) h).pre
          rfl rfl rfl rfl rfl
      · exact offer_plan_branch_frame mem s at' now row back0 o s' h
    · exact offer_plan_branch_frame mem s at' now row back0 o s' h

end
end TcpLayerColdWalk
