import CoreProofs.Lemmas.Loop.For
import FictionetLayerTcp.Groups.Tcp_idle_wake_loop
import StorageLaws
import TcpLayer.Lemmas.Timers.Chosen
import TcpLayer.Lemmas.Timers.Wake

/-! # `Tcp::idle_wake`, the one place TCP's proofs read it -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopTimersWake

set_option autoImplicit false

namespace TcpEffect

/-- No reset is owed and nothing is put off when the two read together are 0. -/
private theorem owed_or_mask_zero (owed : Usize) (mask : U8)
    (hZero : (owed ||| UScalar.cast .Usize mask) = 0#usize) :
    owed = 0#usize ∧ mask = 0#u8 := by
  have maskCast : (UScalar.cast .Usize mask).val = mask.val := by
    rw [UScalar.cast_val_eq]
    have hlt : mask.val < 2 ^ UScalarTy.Usize.numBits := by
      have h8 : mask.val < 256 := by scalar_tac
      have hmin : 256 ≤ 2 ^ UScalarTy.Usize.numBits := by
        cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits]
      omega
    exact Nat.mod_eq_of_lt hlt
  have hVal : owed.val ||| (UScalar.cast .Usize mask).val = 0 := by
    rw [← UScalar.val_or, hZero]; rfl
  rw [Nat.or_eq_zero_iff] at hVal
  exact ⟨UScalar.eq_of_val_eq hVal.1, UScalar.eq_of_val_eq (maskCast ▸ hVal.2)⟩

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

local notation "ops" => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- Row `i` is one of the `left` rows the walk still reads: from `at_` on, and from row 0 after the last one. -/
private def Ahead (count at_ left i : Nat) : Prop :=
  i < count ∧ (if count ≤ at_ then i < left else at_ ≤ i ∧ i < at_ + left ∨ i + count < at_ + left)

/-- The walk returns. An answer that is not 0 is at most `w` and the timer of each row it read, none of which
owes anything. The answer is `w`, the timer of a row, or 0 for a row that owes something. -/
private theorem idle_wake_walk (rows : Machines.Storage.RowsLawful ops) (t : Rw) (count at_ left : Usize) (w : U64)
    (most : left.val ≤ count.val) :
    ∃ out, Tcp.idle_wake_loop mem t count w at_ left = ok out ∧
      (out ≠ 0#u64 → out.val ≤ w.val ∧ ∀ (i : Usize) (row : conn.Conn Bf Rn), Ahead count.val at_.val left.val i.val →
        (ops).row t i = ok (some row) → row.owes = false ∧ out.val ≤ row.incarnation.timers.wake.val) ∧
      (out = w ∨ ∃ (i : Usize) (row : conn.Conn Bf Rn), i.val < count.val ∧ (ops).row t i = ok (some row) ∧
        (row.owes = true ∧ out = 0#u64 ∨ out = row.incarnation.timers.wake)) := by
  induction rounds : left.val generalizing at_ left w with
  | zero =>
    rw [Tcp.idle_wake_loop.eq_def, ite_eq_right (by scalar_tac)]
    exact ⟨w, rfl, fun _ => ⟨le_rfl, fun i _ ahead => by unfold Ahead at ahead; grind⟩, .inl rfl⟩
  | succ k ih =>
    obtain ⟨here, wrapped, inside, at_here⟩ : ∃ here : Usize, (if at_ ≥ count then ok 0#usize else ok at_) = ok here ∧
        here.val < count.val ∧ here.val = if count.val ≤ at_.val then 0 else at_.val := by
      by_cases past : at_ ≥ count
      · exact ⟨0#usize, ite_eq_left past, by scalar_tac, by rw [ite_eq_left (by scalar_tac)]; rfl⟩
      · exact ⟨at_, ite_eq_right past, by scalar_tac, (ite_eq_right (by scalar_tac)).symm⟩
    obtain ⟨read, _, found, _⟩ := rows.1 t here
    obtain ⟨next, added, nextVal⟩ := Loop.loopIndex_next here count inside
    obtain ⟨rest, taken, restVal⟩ := Library.ok_of_spec (Usize.sub_spec (x := left) (y := 1#usize) (by scalar_tac))
    have restVal : rest.val = k := by scalar_tac
    have split_ (i : Usize) (ahead : Ahead count.val at_.val (k + 1) i.val) :
        i = here ∨ Ahead count.val next.val k i.val := by
      rw [or_iff_not_imp_left]
      intro other
      have other : i.val ≠ here.val := fun same => other (UScalar.eq_of_val_eq same)
      unfold Ahead at ahead ⊢
      grind
    rw [Tcp.idle_wake_loop.eq_def, ite_eq_left (by scalar_tac)]
    simp only [wrapped, found, bind_ok]
    cases read with
    | none =>
      obtain ⟨out, run, least, met⟩ := ih next rest w (by omega) restVal
      refine ⟨out, by simp only [added, taken, bind_ok, run], fun nonzero => ?_, met⟩
      refine (least nonzero).imp_right fun each i row ahead there => ?_
      rcases split_ i ahead with rfl | later
      · cases Library.ok_inj (found.symm.trans there)
      · exact each i row later there
    | some row =>
      cases owes : row.owes with
      | true => exact ⟨0#u64, by simp only [owes, ↓reduceIte], fun nonzero => absurd rfl nonzero,
        .inr ⟨here, row, inside, found, .inl ⟨owes, rfl⟩⟩⟩
      | false =>
        have less : (if row.incarnation.timers.wake < w then ok row.incarnation.timers.wake else ok w) = ok (lessWake row w) :=
          (apply_ite ok _ _ _).symm
        obtain ⟨out, run, least, met⟩ := ih next rest (lessWake row w) (by omega) restVal
        refine ⟨out, by simp only [owes, Bool.false_eq_true, ↓reduceIte, less, added, taken, bind_ok, run], fun nonzero => ?_, ?_⟩
        · obtain ⟨below, each⟩ := least nonzero
          refine ⟨below.trans (lessWake_le row w).1, fun i other ahead there => ?_⟩
          rcases split_ i ahead with rfl | later
          · obtain rfl := Option.some.inj (Library.ok_inj (found.symm.trans there))
            exact ⟨owes, below.trans (lessWake_le row w).2.1⟩
          · exact each i other later there
        · rcases met with rfl | met
          · exact (lessWake_le row w).2.2.imp_right fun same => ⟨here, row, inside, found, .inr same⟩
          · exact .inr met

/-- Why `Tcp::idle_wake` answers 0: a reset is owed, something is put off, the clock is in the upper half of
its range, or a row owes something or has its timer at 0. -/
def NoIdleWake (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (count : Usize) : Prop :=
  s.owed_len ≠ 0#usize ∨ s.deferred_mask ≠ 0#u8 ∨ seq.FAR.val / 2 ≤ s.clock.val ∨
    ∃ (i : Usize) (row : conn.Conn Bf Rn), i.val < count.val ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row) ∧
      (row.owes = true ∨ row.incarnation.timers.wake = 0#u64)

/-- What an answer `w` of `Tcp::idle_wake` that is not 0 says: no reset is owed, nothing is put off, the clock
is in the lower half of its range, and no row owes anything or has its timer before `w`. -/
structure IdleWake (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (count : Usize) (w : U64) : Prop where
  owed : s.owed_len = 0#usize
  mask : s.deferred_mask = 0#u8
  early : s.clock.val < seq.FAR.val / 2
  rows : ∀ (i : Usize) (row : conn.Conn Bf Rn), i.val < count.val →
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row) →
    row.owes = false ∧ w.val ≤ row.incarnation.timers.wake.val

/-- `Tcp::idle_wake` returns. An answer that is not 0 is the wake of `Tcp::earliest`; 0 has a reason. -/
theorem Tcp.idle_wake_spec (rows : Machines.Storage.RowsLawful ops) (s : Tcp M Bf Rn Rw Ow) {count : Usize}
    (counted : (ops).count s.rows = ok count) :
    ∃ w, fictionet_layer_tcp.Tcp.idle_wake mem s = ok w ∧
      (w ≠ 0#u64 → IdleWake mem s count w ∧ fictionet_layer_tcp.Tcp.earliest mem s = ok w) ∧
      (w = 0#u64 → NoIdleWake mem s count) := by
  obtain ⟨half, halved, halfVal⟩ := far_half
  unfold fictionet_layer_tcp.Tcp.idle_wake
  simp only [lift, bind_ok, halved, counted]
  split
  · rename_i busy
    refine ⟨_, rfl, fun nonzero => absurd rfl nonzero, fun _ => ?_⟩
    by_contra no_reason
    simp only [NoIdleWake, not_or, not_not] at no_reason
    obtain ⟨owed, mask, early, -⟩ := no_reason
    have none_ : (0#usize ||| UScalar.cast .Usize 0#u8 : Usize) = 0#usize :=
      UScalar.eq_of_val_eq (by rw [UScalar.val_or, UScalar.cast_val_eq]; simp)
    have early : ¬ s.clock ≥ half := by scalar_tac
    simp [owed, mask, none_, early] at busy
  · rename_i free
    simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, not_or, not_not] at free
    obtain ⟨owed, mask⟩ := owed_or_mask_zero _ _ free.1
    have early : s.clock.val < seq.FAR.val / 2 := by scalar_tac
    obtain ⟨first, chosen⟩ : ∃ first, (if s.turn > 0#usize then ok s.turn else ok count) = ok first := by
      split <;> exact ⟨_, rfl⟩
    obtain ⟨w, run, least, met⟩ := idle_wake_walk rows s.rows count (core.num.Usize.saturating_sub first 1#usize) count
      seq.FAR le_rfl
    refine ⟨w, by simp only [chosen, bind_ok, run], fun nonzero => ?_, fun zero => ?_⟩
    · obtain ⟨below, each⟩ := least nonzero
      have each (i : Usize) (row : conn.Conn Bf Rn) (inside : i.val < count.val) (found : (ops).row s.rows i = ok (some row)) :
          row.owes = false ∧ w.val ≤ row.incarnation.timers.wake.val :=
        each i row (by unfold Ahead; grind) found
      refine ⟨⟨owed, mask, early, each⟩, (TcpLayerTopTimersChosen.earliest_spec mem s count owed mask counted).trans ?_⟩
      rcases earliest_loop_spec mem rows s count.val count 0#usize seq.FAR (by simp)
          (fun i row _ inside found owes => nomatch (each i row inside found).1.symm.trans owes) with
        ⟨⟨i, row, _, _, inside, found, _, owes, _⟩, _⟩ | ⟨-, m, ⟨low, lowest, reached⟩, ends⟩
      · exact nomatch (each i row inside found).1.symm.trans owes
      · have same : m = w := UScalar.eq_of_val_eq (le_antisymm ?_ ?_)
        · rw [ends, same]; exact ite_eq_right (by omega)
        · rcases met with rfl | ⟨i, row, inside, found, ⟨owes, _⟩ | rfl⟩
          · exact low
          · exact nomatch (each i row inside found).1.symm.trans owes
          · exact lowest i row (Nat.zero_le _) inside found
        · rcases reached with rfl | ⟨i, row, _, inside, found, rfl⟩
          · exact below
          · exact (each i row inside found).2
    · rcases met with far | ⟨i, row, inside, found, why⟩
      · exact absurd (far.symm.trans zero) (by decide +kernel)
      · exact .inr (.inr (.inr ⟨i, row, inside, found, why.imp And.left fun same => same.symm.trans zero⟩))

end TcpEffect
