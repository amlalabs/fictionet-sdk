import FictionetLayerTcpCounted.Tcp_choose_len_loop0
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For
import TcpWork.Hosts.ChooseRounds
import TcpLayer.Effect.Tcp.ChooseLenFirstLoop

/-! # Work of the TCP send scan

Each round offers a row and advances the scan once. The rounds bound
counts the remaining rows through the active limit and after a wrap. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {M Bf Rn Rw Ow : Type}

theorem Tcp.chooseLenWalk_rounds_le
    (mem : memory.Memory M Bf Rn Rw Ow) (now : U64) (count start cursor : Usize)
    (R : Nat) (P : Tcp M Bf Rn Rw Ow → Prop)
    (offerWork : ∀ self cursor, P self → Bounded (Tcp.offer mem self cursor now) R)
    (offerKeeps : ∀ self cursor p c, P self →
      (Tcp.offer mem self cursor now).run = ok (p, c) → P p.2)
    (walk : Tcp M Bf Rn Rw Ow → Usize → Usize → C (Tcp M Bf Rn Rw Ow × Option Usize))
    (unfoldWalk : ∀ self cursor limit, walk self cursor limit = (counted_do
      let (offered, next) ← Tcp.offer mem self cursor now
      match offered with
      | none =>
        _root_.Counted.tick.{0}
        let cursorNext ← _root_.Counted.lift (cursor + 1#usize)
        if cursorNext = limit then
          if limit = start then _root_.Counted.C.pure (next, none)
          else if start = 0#usize then _root_.Counted.C.pure (next, none)
          else walk next 0#usize start
        else walk next cursorNext limit
      | some _ => _root_.Counted.C.pure (next, offered)))
    (self : Tcp M Bf Rn Rw Ow) (hP : P self)
    (hcursor : cursor.val < count.val) (hstart : start.val < count.val) :
    Bounded (walk self cursor (TcpEffect.Tcp.chooseLenBoundary count start cursor))
      (count.val * (1 + R)) := by
  have work (k : Nat) :
      ∀ self cursor limit, P self → cursor.val < limit.val → start.val ≤ limit.val →
        chooseRounds limit.val start.val cursor.val = k →
        Bounded (walk self cursor limit) (k * (1 + R)) := by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    intro current index limit keep inside startBound rounds
    obtain ⟨next, hnext, nextVal⟩ := Loop.loopIndex_next index limit inside
    have positive : 1 ≤ k := rounds ▸ chooseRounds_pos inside
    have hstep : k * (1 + R) = (k - 1) * (1 + R) + (1 + R) := by
      simpa only [Nat.sub_zero] using Counted.mul_step (n := k) (a := 0) (b := 1) (1 + R) rfl
        (by omega)
    have wrap : ∀ state, P state → next = limit → limit ≠ start → start ≠ 0#usize →
        Bounded (walk state 0#usize start) ((k - 1) * (1 + R)) := by
      intro state keep endpoint different nonzero
      have beforeLimit : start.val < limit.val := by scalar_tac
      have wrapped := chooseRounds_wrap beforeLimit (by scalar_tac : index.val + 1 = limit.val)
      apply ih (k - 1) (by omega) state 0#usize start keep (by scalar_tac) (by omega)
      have zeroVal : (0#usize : Usize).val = 0 := rfl
      rw [zeroVal]
      omega
    have step : ∀ state, P state → next ≠ limit →
        Bounded (walk state next limit) ((k - 1) * (1 + R)) := by
      intro state keep different
      have advanced := chooseRounds_next (start := start.val) inside
      rw [← nextVal] at advanced
      exact ih (k - 1) (by omega) state next limit keep (by scalar_tac) startBound (by omega)
    clear ih
    have hW := offerWork current index keep
    rw [unfoldWalk]
    bound_walk_split
    bound_prep
    all_goals first | omega | exact offerKeeps _ _ _ _ keep ‹_›
  unfold TcpEffect.Tcp.chooseLenBoundary
  split
  · rename_i inside
    have hlt : cursor.val < start.val := inside
    refine (work _ self cursor start hP hlt (Nat.le_refl _) rfl).mono (Nat.mul_le_mul_right _ ?_)
    simp [chooseRounds]
    omega
  · rename_i after
    have hge : start.val ≤ cursor.val := by scalar_tac
    exact (work _ self cursor count hP hcursor (Nat.le_of_lt hstart) rfl).mono
        (Nat.mul_le_mul_right _ (chooseRounds_le hge))

theorem Tcp.choose_len_loop0_rounds_le
    (mem : memory.Memory M Bf Rn Rw Ow) (now : U64) (self : Tcp M Bf Rn Rw Ow)
    (count start cursor : Usize) (R : Nat) (P : Tcp M Bf Rn Rw Ow → Prop)
    (offerWork : ∀ self cursor, P self → Bounded (Tcp.offer mem self cursor now) R)
    (offerKeeps : ∀ self cursor p c, P self →
      (Tcp.offer mem self cursor now).run = ok (p, c) → P p.2)
    (hP : P self) (hcursor : cursor.val < count.val) (hstart : start.val < count.val) :
    Bounded (Tcp.choose_len_loop0 mem now self start cursor
      (TcpEffect.Tcp.chooseLenBoundary count start cursor)) (count.val * (1 + R)) :=
  Tcp.chooseLenWalk_rounds_le mem now count start cursor R P offerWork offerKeeps
    (fun state index limit => Tcp.choose_len_loop0 mem now state start index limit)
    (fun state index limit => Tcp.choose_len_loop0.eq_def mem now state start index limit)
    self hP hcursor hstart

end fictionet_layer_tcp.Counted
