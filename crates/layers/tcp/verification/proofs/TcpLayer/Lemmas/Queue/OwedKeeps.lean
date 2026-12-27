import Pool
import FictionetLayerTcp
import RfcRefines
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.SackRecovery
import RttProofs
import TcpProtoSpec.Endpoint
import TcpProtoSpec.Lookup
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Effect.Tcp.After
import TcpLayer.Effect.Tcp.Aside
import TcpLayer.Effect.Tcp.MaybeClearDeferred
import TcpLayer.Effect.Tcp.Offer
import TcpLayer.Effect.Tcp.OfferAfterTick
import TcpLayer.Effect.Tcp.OfferReset
import TcpLayer.Effect.Tcp.OweWithTs
import TcpLayer.Effect.Tcp.TakeOwed
import TcpLayer.Effect.Tcp.ChooseLen
import TcpLayer.Effect.Tcp.ChooseLenFirstLoop
import TcpLayer.Effect.Tcp.ChooseLenSecondLoop
import TcpLayer.Effect.Tcp.ChooseRowsCold
import TcpLayer.Effect.Tcp.ChooseRowsColdLoop
import TcpLayer.Effect.Tcp.ClearDeferred
import TcpLayer.Lemmas.Timers.ColdWalk.Keeps

/-! # What reads only the owed ring, `prepare`'s walk keeps

`OwedOnly mem P`: the fact `P` of a host reads only its owed ring (`owed`,
`owed_start`, `owed_len`) and what it leaves alone (`aside`), and owing a reply
(`owe_with_ts`) keeps it.
`choose_len` and the walk under it (`offer`, `offer_after_tick`,
`offer_reset`, `clear_deferred`, the cold walk and the two rounds) write the
owed ring only through `owe_with_ts`, so each keeps every such `P`:
`step_clock_keeps`, `offer_reset_keeps`, `offer_after_tick_keeps`,
`offer_keeps`, `clear_deferred_keeps`, `maybe_clear_deferred_keeps`,
`choose_rows_cold_keeps`, `choose_len_loop0_keeps`, `choose_len_loop1_keeps`,
`choose_len_keeps`. The reset queue's bounds (`TcpLayerQueue.HostOk`) and the
owed arena's places (`TcpLayerNoHangs.OwedSame`) are two. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerQueue

open TcpLayerArrive (bind_ok_inv ok_inj add_ok sub_ok)

section keeps
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- `P` reads only the owed ring of a host and what it leaves alone, and owing a reply keeps it. -/
structure OwedOnly (mem : memory.Memory M Bf Rn Rw Ow) (P : Tcp M Bf Rn Rw Ow → Prop) : Prop where
  frame : ∀ s s' : Tcp M Bf Rn Rw Ow, P s → s'.owed = s.owed → s'.owed_start = s.owed_start →
    s'.owed_len = s.owed_len → TcpEffect.PathLesson.aside s' = TcpEffect.PathLesson.aside s → P s'
  owe : ∀ {s s' : Tcp M Bf Rn Rw Ow} {ends : conn.Ends} {reply : arrive.Reply} {tos : U8}
    {hop : Option U8} {tsP : Bool} {tsV tsE : U32},
    Tcp.owe_with_ts mem s ends reply tos hop tsP tsV tsE = ok s' → P s → P s'

variable {P : Tcp M Bf Rn Rw Ow → Prop}

-- Close a leaf whose state is the host `hq` is about with its owed ring as it
-- was: `fink` for `h : ok r = ok (_, s')`, `finks` for `h : ok r = ok s'`.
set_option hygiene false in
local macro "fink" : tactic =>
  `(tactic| (rw [← (Prod.mk.inj (ok_inj h)).2]; exact ko.frame _ _ hq rfl rfl rfl rfl))
set_option hygiene false in
local macro "finks" : tactic =>
  `(tactic| (have e := ok_inj h; subst e; exact ko.frame _ _ hq rfl rfl rfl rfl))

theorem step_clock_keeps (ko : OwedOnly mem P) {s s' : Tcp M Bf Rn Rw Ow} {now t : U64}
    (h : Tcp.step_clock mem s now = ok (t, s')) (hq : P s) : P s' := by
  rw [TcpLayerStepClock.step_clock_ite] at h
  split at h <;> (have e := (Prod.mk.inj (ok_inj h)).2; subst e; exact ko.frame _ _ hq rfl rfl rfl rfl)

theorem offer_reset_keeps (ko : OwedOnly mem P) (s : Tcp M Bf Rn Rw Ow) (at' : Usize) (now : U64)
    o s'
    (h : Tcp.offer_reset mem s at' now = ok (o, s')) (hq : P s) : P s' := by
  simp only [TcpEffect.Tcp.offer_reset_eq] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · fink
  · obtain ⟨⟨_, s0⟩, hsc, h⟩ := bind_ok_inv h
    simp only [uncurry] at h
    have hq := step_clock_keeps ko hsc hq
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry] at h
    split at h
    · fink
    · split at h
      · fink
      · obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
        simp only [uncurry] at h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨s1, h1, h⟩ := bind_ok_inv h
        have q1 := ko.owe h1 (ko.frame _ _ hq rfl rfl rfl rfl)
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        have e := (Prod.mk.inj (ok_inj h)).2; subst e; exact ko.frame _ _ q1 rfl rfl rfl rfl

private theorem offer_plan_branch_keeps (ko : OwedOnly mem P) (s : Tcp M Bf Rn Rw Ow) (at' : Usize)
    (now : U64)
    (row : conn.Conn Bf Rn) (row_mut_back : Option (conn.Conn Bf Rn) → Rw) o s'
    (hq : P s)
    (h : (if row.owes then do
        let (r, b) ← match row.reset with
          | conn.Reset.None => ok (conn.Reset.None, true)
          | conn.Reset.Owed _ _ _ _ _ _ _ => ok (row.reset, false)
        if b then
          let (i, eff) ← if now > s.clock then ok (now, now) else ok (s.clock, s.clock)
          let (planned, c, b1) ← plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst
            { row with reset := r } s.key s.micros s.built eff
          let (b2, c2, planned1) ←
            if planned = PLAN_AGAIN then do
              let (planned2, c3, b3) ← plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
                mem.coreconvertAsMutSelf_BufferSliceU8Inst
                mem.coreconvertAsRefSelf_RunsSliceRunInst
                mem.coreconvertAsMutSelf_RunsSliceRunInst c s.key s.micros b1 eff
              ok (b3, c3, planned2)
            else ok (b1, c, planned)
          if planned1 != 1#u8 then
            let t := row_mut_back (some c2)
            ok (none, { s with rows := t, built := b2, clock := i })
          else
            let i1 ← output.Built.length b2
            let t := row_mut_back (some c2)
            ok (some i1, { s with rows := t, prepared := (Prepared.Row at'), built := b2, clock := i })
        else
          let t := row_mut_back (some { row with reset := r })
          Tcp.offer_reset mem { s with rows := t } at' now
      else let t := row_mut_back (some row); ok (none, { s with rows := t })) = ok (o, s')) :
    P s' := by
  split at h
  · obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry] at h
    split at h
    · obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
      simp only [uncurry] at h
      obtain ⟨⟨_, _, _⟩, _, h⟩ := bind_ok_inv h
      simp only [uncurry] at h
      obtain ⟨⟨_, _, _⟩, _, h⟩ := bind_ok_inv h
      simp only [uncurry] at h
      split at h
      · fink
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        fink
    · exact offer_reset_keeps ko _ _ _ _ _ h (ko.frame _ _ hq rfl rfl rfl rfl)
  · fink

theorem offer_after_tick_keeps (ko : OwedOnly mem P) (s : Tcp M Bf Rn Rw Ow) (at' : Usize)
    (now eff : U64) o s'
    (h : Tcp.offer_after_tick mem s at' now eff = ok (o, s')) (hq : P s) : P s' := by
  simp only [TcpEffect.Tcp.offer_after_tick_eq] at h
  obtain ⟨⟨o0, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry] at h
  cases o0 with
  | none => fink
  | some row =>
    dsimp only at h
    obtain ⟨⟨⟨reported, advised⟩, row1⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry] at h
    obtain ⟨⟨t, b⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry] at h
    obtain ⟨b1, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨o1, back1⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry] at h
    cases o1 with
    | none =>
      dsimp only at h
      have e := (Prod.mk.inj (ok_inj h)).2; subst e; exact ko.frame _ _ hq rfl rfl rfl rfl
    | some row2 =>
      dsimp only at h
      exact offer_plan_branch_keeps ko
        { s with rows := t, reports_owed := b, advice_owed := b1, clock := eff }
        at' now row2 back1 o s' (ko.frame _ _ hq rfl rfl rfl rfl) h

theorem offer_keeps (ko : OwedOnly mem P) (s : Tcp M Bf Rn Rw Ow) (at' : Usize) (now : U64) o s'
    (hq : P s) (h : Tcp.offer mem s at' now = ok (o, s')) : P s' := by
  simp only [TcpEffect.Tcp.offer_eq] at h
  obtain ⟨⟨o0, back0⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry] at h
  cases o0 with
  | none => dsimp only at h; fink
  | some row =>
    dsimp only at h
    by_cases active : TcpLayerTier1.offerWakeActive row = true <;>
      simp only [active, ↓reduceIte] at h
    · obtain ⟨eff, _, h⟩ := bind_ok_inv h
      split at h
      · exact offer_after_tick_keeps ko _ _ _ _ _ _ h (ko.frame _ _ hq rfl rfl rfl rfl)
      · exact offer_plan_branch_keeps ko s at' now row back0 o s' hq h
    · exact offer_plan_branch_keeps ko s at' now row back0 o s' hq h

theorem clear_deferred_keeps (ko : OwedOnly mem P) (s s' : Tcp M Bf Rn Rw Ow)
    (hq : P s) (h : Tcp.clear_deferred mem s = ok s') : P s' := by
  simp only [TcpEffect.Tcp.clear_deferred_eq] at h
  simp only [lift, bind_ok] at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    finks
  · finks

theorem maybe_clear_deferred_keeps (ko : OwedOnly mem P) (s s' : Tcp M Bf Rn Rw Ow) (now : U64)
    (hq : P s) (h : Tcp.maybe_clear_deferred mem s now = ok s') : P s' := by
  simp only [TcpEffect.Tcp.maybe_clear_deferred_eq] at h
  split at h
  · exact clear_deferred_keeps ko _ _ hq h
  · rw [← ok_inj h]; exact hq

theorem choose_rows_cold_loop_keeps (ko : OwedOnly mem P) (now : U64) (count : Usize) (k : Nat) :
    ∀ (s : Tcp M Bf Rn Rw Ow) (at' seen : Usize) o s', count.val - seen.val ≤ k →
      P s → Tcp.choose_rows_cold_loop mem s now count at' seen = ok (o, s') → P s' := by
  intro s at' seen o s' hk hq h
  exact (TcpLayerColdWalk.keeps mem P now count
    (fun s at' o s' hq h => offer_keeps ko s at' now o s' hq h)
    (fun _ hq => ko.frame _ _ hq rfl rfl rfl rfl) k s s' at' seen o hk hq h).1

theorem choose_rows_cold_keeps (ko : OwedOnly mem P) (s : Tcp M Bf Rn Rw Ow) (now : U64) o s'
    (hq : P s) (h : Tcp.choose_rows_cold mem s now = ok (o, s')) : P s' := by
  simp only [TcpEffect.Tcp.choose_rows_cold_eq] at h
  obtain ⟨count, _, h⟩ := bind_ok_inv h
  obtain ⟨a, _, h⟩ := bind_ok_inv h
  exact choose_rows_cold_loop_keeps ko _ _ _ s a 0#usize o s' (le_refl _) hq h

theorem choose_len_loop0_keeps (ko : OwedOnly mem P) (now : U64) (count start : Usize) (k : Nat)
    (hstart : start.val < count.val) :
    ∀ (s : Tcp M Bf Rn Rw Ow) (at' : Usize) o s',
      at'.val < count.val → TcpEffect.Tcp.chooseLenRem count start at' ≤ k →
      P s → TcpEffect.Tcp.chooseLenWalk₀ mem now s count start at' = ok (o, s') → P s' := by
  induction k with
  | zero =>
    intro s at' o s' hat hk _ _
    have := TcpEffect.Tcp.chooseLenRem_pos hstart hat
    omega
  | succ k ih =>
    intro s at' o s' hat hk hq h
    rw [TcpEffect.Tcp.choose_len_loop0_eq _ _ _ _ _ _ hstart hat] at h
    obtain ⟨⟨o1, s1⟩, h1, h⟩ := bind_ok_inv h
    simp only [uncurry] at h
    have q1 := offer_keeps ko s at' now o1 s1 hq h1
    split at h
    · obtain ⟨at1, ha1, h⟩ := bind_ok_inv h
      obtain ⟨at2, ha2, h⟩ := bind_ok_inv h
      have ha1v : at1.val = at'.val + 1 := by
        have := add_ok _ _ _ ha1; simpa using this
      obtain ⟨hat2, -, -, hrem, -⟩ := TcpEffect.Tcp.chooseLenStep_next hstart hat ha1v ha2
      split at h
      · have e := (Prod.mk.inj (ok_inj h)).2
        subst e
        exact ko.frame _ _ q1 rfl rfl rfl rfl
      · rename_i hne
        exact ih s1 at2 o s' hat2 (by have := hrem hne; omega) q1 h
    · have e := (Prod.mk.inj (ok_inj h)).2
      subst e
      exact ko.frame _ _ q1 rfl rfl rfl rfl

theorem choose_len_loop1_keeps (ko : OwedOnly mem P) (now : U64) (count start : Usize) (k : Nat)
    (hstart : start.val < count.val) :
    ∀ (s : Tcp M Bf Rn Rw Ow) (at' : Usize) o s',
      at'.val < count.val → TcpEffect.Tcp.chooseLenRem count start at' ≤ k →
      P s → TcpEffect.Tcp.chooseLenWalk₁ mem now s count start at' = ok (o, s') → P s' := by
  induction k with
  | zero =>
    intro s at' o s' hat hk _ _
    have := TcpEffect.Tcp.chooseLenRem_pos hstart hat
    omega
  | succ k ih =>
    intro s at' o s' hat hk hq h
    rw [TcpEffect.Tcp.choose_len_loop1_eq _ _ _ _ _ _ hstart hat] at h
    obtain ⟨⟨o1, s1⟩, h1, h⟩ := bind_ok_inv h
    simp only [uncurry] at h
    have q1 := offer_keeps ko s at' now o1 s1 hq h1
    split at h
    · obtain ⟨at1, ha1, h⟩ := bind_ok_inv h
      obtain ⟨at2, ha2, h⟩ := bind_ok_inv h
      have ha1v : at1.val = at'.val + 1 := by
        have := add_ok _ _ _ ha1; simpa using this
      obtain ⟨hat2, -, -, hrem, -⟩ := TcpEffect.Tcp.chooseLenStep_next hstart hat ha1v ha2
      split at h
      · have e := (Prod.mk.inj (ok_inj h)).2
        subst e
        exact ko.frame _ _ q1 rfl rfl rfl rfl
      · rename_i hne
        exact ih s1 at2 o s' hat2 (by have := hrem hne; omega) q1 h
    · have e := (Prod.mk.inj (ok_inj h)).2
      subst e
      exact ko.frame _ _ q1 rfl rfl rfl rfl

theorem choose_len_keeps (ko : OwedOnly mem P) (s : Tcp M Bf Rn Rw Ow) (now : U64) o s'
    (hq : P s) (h : Tcp.choose_len mem s now = ok (o, s')) : P s' := by
  simp only [TcpEffect.Tcp.choose_len_eq] at h
  rw [TcpLayerStepClock.clock_at_eq, bind_ok] at h
  split at h
  · obtain ⟨⟨eff, s0⟩, hsc, h⟩ := bind_ok_inv h
    simp only [uncurry] at h
    have q0 := step_clock_keeps ko hsc hq
    obtain ⟨s1, h1, h⟩ := bind_ok_inv h
    have q1 : P s1 := by
      split at h1
      · exact maybe_clear_deferred_keeps ko s0 s1 eff q0 h1
      · rw [← ok_inj h1]; exact q0
    split at h
    · simp only [lift, bind_ok] at h
      split at h
      · obtain ⟨⟨o2, s2⟩, h2, h⟩ := bind_ok_inv h
        simp only [uncurry] at h
        have q2 := choose_rows_cold_keeps ko s1 eff o2 s2 q1 h2
        cases o2 with
        | none =>
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          split at h
          · have e := (Prod.mk.inj (ok_inj h)).2; subst e; exact ko.frame _ _ q2 rfl rfl rfl rfl
          · obtain ⟨_, _, h⟩ := bind_ok_inv h
            obtain ⟨_, _, h⟩ := bind_ok_inv h
            obtain ⟨_, _, h⟩ := bind_ok_inv h
            have e := (Prod.mk.inj (ok_inj h)).2; subst e; exact ko.frame _ _ q2 rfl rfl rfl rfl
        | some p => have e := (Prod.mk.inj (ok_inj h)).2; subst e; exact ko.frame _ _ q2 rfl rfl rfl rfl
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        have e := (Prod.mk.inj (ok_inj h)).2; subst e; exact ko.frame _ _ q1 rfl rfl rfl rfl
    · obtain ⟨count, _, h⟩ := bind_ok_inv h
      split at h
      · rename_i hpos
        obtain ⟨start, hstart, h⟩ := bind_ok_inv h
        have hslt := TcpEffect.Tcp.chooseLenStart_lt hpos hstart
        exact choose_len_loop0_keeps ko _ count start count.val hslt s1 start o s' hslt
          (Nat.le_of_eq (TcpEffect.Tcp.chooseLenRem_self hslt)) q1 h
      · have e := (Prod.mk.inj (ok_inj h)).2; subst e; exact ko.frame _ _ q1 rfl rfl rfl rfl
  · obtain ⟨count, _, h⟩ := bind_ok_inv h
    split at h
    · rename_i hpos
      obtain ⟨start, hstart, h⟩ := bind_ok_inv h
      have hslt := TcpEffect.Tcp.chooseLenStart_lt hpos hstart
      exact choose_len_loop1_keeps ko _ count start count.val hslt s start o s' hslt
        (Nat.le_of_eq (TcpEffect.Tcp.chooseLenRem_self hslt)) hq h
    · fink

end keeps
end TcpLayerQueue
