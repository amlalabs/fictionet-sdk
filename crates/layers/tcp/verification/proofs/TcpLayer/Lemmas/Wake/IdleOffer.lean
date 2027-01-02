import TcpLayer.Effect.Tcp.Constants
import TcpLayer.Lemmas.Timers.Progress.OfferReplanFacts
import TcpLayer.Lemmas.Timers.Progress.ProgressClause3
import TcpLayer.Lemmas.Timers.Wake

/-! # A row with nothing to send and no timer due offers nothing

`choose_len` asks each row in turn. When no row is hot and every deadline lies past the time it asks, none offers a
segment. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpLayerStepClock TcpLayerTopTimersProgress TcpLayerTopTimersWake
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok)

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- The row has nothing to send and no deadline up to `t`. -/
structure IdleRow (t : Nat) (row : conn.Conn Bf Rn) : Prop where
  cold : ∀ p, planOf mem row = ok p → ¬ Hot row p
  plan : row.owes = true → ∃ p, planOf mem row = ok p
  later : t < row.incarnation.timers.wake.val
  sound : TcpTop.RowSound row

/-- The tail of an offer finds nothing on an idle row. -/
theorem offerTail_idle {s s1 : Tcp M Bf Rn Rw Ow} {at_ : Usize} {now : U64} {row : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw} {o : Option Usize} {t : Nat} (idle : IdleRow mem t row)
    (ran : offerTail mem s at_ now row back = ok (o, s1)) : o = none := by
  unfold offerTail at ran
  cases owes : row.owes with
  | false =>
    simp only [owes, Bool.false_eq_true, ↓reduceIte] at ran
    exact (Library.ok_pair_inj ran).1.symm
  | true =>
    obtain ⟨p, planned⟩ := idle.plan owes
    have cold := idle.cold p planned
    have reset : row.reset = conn.Reset.None := by
      by_contra some_
      exact cold ⟨owes, .inl some_⟩
    have nothing : p = output.Planned.Nothing := by
      by_contra some_
      exact cold ⟨owes, .inr some_⟩
    subst nothing
    have same : ({ row with owes := true, reset := conn.Reset.None } : conn.Conn Bf Rn) = row := by
      rw [← owes, ← reset]
    simp only [owes, ↓reduceIte, reset, Std.bind_ok, uncurry_apply_pair, same] at ran
    obtain ⟨⟨i, eff⟩, -, ran⟩ := bind_ok_inv ran
    simp only [uncurry_apply_pair] at ran
    obtain ⟨_, -, run⟩ := plan_row_nothing_spec mem idle.sound owes reset planned s.key s.built eff
    rw [run] at ran
    have other : ¬ (0#u8 = PLAN_AGAIN) := by rw [fictionet_layer_tcp.PLAN_AGAIN_eq]; decide
    simp only [Std.bind_ok, uncurry_apply_pair, offerReplan, other, ↓reduceIte] at ran
    simp at ran
    exact ran.1.symm

/-- An idle row, and a free place, offer nothing. -/
theorem offer_idle (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {s s1 : Tcp M Bf Rn Rw Ow} {at_ : Usize} {now : U64} {o : Option Usize}
    (idle : ∀ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row) →
      IdleRow mem (max s.clock.val (callTime now)) row)
    (ran : Tcp.offer mem s at_ (clockAt now) = ok (o, s1)) : o = none := by
  obtain ⟨o0, back, read, borrowed⟩ := hRows.1 s.rows at_
  rw [TcpEffect.Tcp.offer_eq, borrowed, Std.bind_ok] at ran
  simp only [uncurry_apply_pair] at ran
  cases o0 with
  | none => exact (Library.ok_pair_inj ran).1.symm
  | some row =>
    have idle := idle row read
    simp only at ran
    split at ran
    · obtain ⟨eff, time, ran⟩ := bind_ok_inv ran
      have value : eff.val ≤ max s.clock.val (callTime now) := by
        have asked := clockAt_val now
        split at time <;> (rw [← ok_inj time]; omega)
      have late : ¬ row.incarnation.timers.wake ≤ eff := by
        intro due
        have due : row.incarnation.timers.wake.val ≤ eff.val := due
        have := idle.later
        omega
      rw [ite_eq_right late] at ran
      exact offerTail_idle mem idle ran
    · exact offerTail_idle mem idle ran

/-- A walk over idle rows finds nothing. -/
theorem choose_len_loop0_idle (laws : TcpLayerTopInv.TcpStorageLaws mem) (now : U64) (count start : Usize) (t : Nat)
    (hs : start.val < count.val) :
    ∀ (fuel : Nat) (s s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (o : Option Usize), at_.val < count.val →
      TcpEffect.Tcp.chooseLenRem count start at_ ≤ fuel → max s.clock.val (callTime now) ≤ t →
      (∀ j row, j.val < count.val →
        cycDist count.val at_.val j.val < TcpEffect.Tcp.chooseLenRem count start at_ →
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some row) → IdleRow mem t row) →
      TcpEffect.Tcp.chooseLenWalk₀ mem (clockAt now) s count start at_ = ok (o, s1) → o = none := by
  intro fuel
  induction fuel with
  | zero =>
    intro s s1 at_ o ha hfuel
    have := TcpEffect.Tcp.chooseLenRem_pos hs ha
    omega
  | succ fuel ih =>
    intro s s1 at_ o ha hfuel time idle hloop
    rw [TcpEffect.Tcp.choose_len_loop0_eq _ _ _ _ _ _ hs ha] at hloop
    obtain ⟨⟨o0, s2⟩, hoff, hloop⟩ := bind_ok_inv hloop
    simp only [uncurry_apply_pair] at hloop
    have hrem_pos := TcpEffect.Tcp.chooseLenRem_pos hs ha
    obtain rfl : o0 = none := offer_idle mem laws.rows (fun row read => by
      have here := idle at_ row ha (by unfold cycDist; simp; omega) read
      exact ⟨here.cold, here.plan, by have := here.later; omega, here.sound⟩) hoff
    obtain ⟨-, hclk_le, _, _, _, _, _, hoth2, _⟩ := offer_none_facts mem laws.rows s s2 at_ now hoff
    obtain ⟨at1, hat1, hloop⟩ := bind_ok_inv hloop
    have hat1v : at1.val = at_.val + 1 := by
      have := add_ok at_ 1#usize at1 hat1; simpa using this
    obtain ⟨nextAt, hnextAt, hloop⟩ := bind_ok_inv hloop
    obtain ⟨hnext_lt, -, -, hrem_step, -⟩ := TcpEffect.Tcp.chooseLenStep_next hs ha hat1v hnextAt
    by_cases hdone : nextAt = start
    · simp only [hdone, ↓reduceIte] at hloop
      exact (Prod.mk.inj (ok_inj hloop)).1.symm
    · simp only [hdone, ↓reduceIte] at hloop
      have hrem_next := hrem_step hdone
      refine ih s2 s1 nextAt o hnext_lt (by omega) (by omega) ?_ hloop
      intro j row hj hdist hrow2
      have hnv : nextAt.val = if at_.val + 1 = count.val then 0 else at_.val + 1 := by
        split at hnextAt
        · rename_i heq
          have h1 : at_.val + 1 = count.val := by have := congrArg UScalar.val heq; omega
          rw [← ok_inj hnextAt]; simp [h1]
        · rename_i hne1
          have h1 : at_.val + 1 ≠ count.val := fun he => hne1 (UScalar.eq_of_val_eq (by omega))
          rw [← ok_inj hnextAt]; simp [h1, hat1v]
      have hne : j ≠ at_ := by
        intro heq; subst heq
        have hcd : cycDist count.val nextAt.val j.val = count.val - 1 := by
          unfold cycDist; rw [hnv]; split <;> (split <;> omega)
        have := TcpEffect.Tcp.chooseLenRem_add_seen hs ha
        omega
      have hrow0 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some row) := by
        rw [← hoth2 j hne]; exact hrow2
      have hne_v : j.val ≠ at_.val := fun hv => hne (UScalar.eq_of_val_eq hv)
      have ⟨_, hds⟩ := cycDist_step count.val at_.val nextAt.val j.val ha hj hne_v hnv
      exact idle j row hj (by omega) hrow0

/-- A host that owes nothing, puts nothing off and has only idle rows offers nothing, and still puts nothing off. -/
theorem choose_len_idle (laws : TcpLayerTopInv.TcpStorageLaws mem) {s s1 : Tcp M Bf Rn Rw Ow} {now : U64} {count : Usize}
    {o : Option Usize} (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (owed : s.owed_len = 0#usize) (free : s.deferred_mask = 0#u8)
    (idle : ∀ j row, j.val < count.val →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some row) →
      IdleRow mem (max s.clock.val (callTime now)) row)
    (chosen : Tcp.choose_len mem s now = ok (o, s1)) : o = none ∧ s1.deferred_mask = 0#u8 := by
  rw [TcpEffect.Tcp.choose_len_eq, clock_at_eq, Std.bind_ok] at chosen
  have quiet : ((s.owed_len > 0#usize) || (s.deferred_mask != 0#u8)) = false := by simp [owed, free]
  simp only [quiet, Bool.false_eq_true, ↓reduceIte, counted, Std.bind_ok] at chosen
  split at chosen
  · rename_i some_
    obtain ⟨start, starts, chosen⟩ := Library.bind_ok_inv chosen
    have inside := TcpEffect.Tcp.chooseLenStart_lt some_ starts
    rw [choose_len_loop1_eq_loop0 mem s now count start start inside inside] at chosen
    obtain rfl := choose_len_loop0_idle mem laws now count start _ inside _ s _ start _ inside (Nat.le_refl _)
      (Nat.le_refl _) (fun j row below _ read => idle j row below read) chosen
    obtain ⟨-, -, -, none_⟩ := choose_len_loop0_facts mem laws.rows _ s _ now count start start none inside inside
      (Nat.le_refl _) chosen
    exact ⟨rfl, (none_ rfl).2.2.1.trans free⟩
  · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj chosen
    exact ⟨rfl, free⟩

#print axioms choose_len_idle

end TcpLayerNoHangs
