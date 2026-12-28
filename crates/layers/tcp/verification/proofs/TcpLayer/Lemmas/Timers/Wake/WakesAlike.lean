import TcpLayer.Effect.Tcp.Earliest
import TcpLayer.Effect.Tcp.EarliestDeferred
import TcpLayer.Effect.Tcp.EarliestDeferredLoop
import TcpLayer.Effect.Tcp.EarliestNearMax
import TcpLayer.Lemmas.Timers.Wake
import TcpLayer.Lemmas.Wake.Reads

/-! # Two tables with the same wake

The wake reads of a row whether it owes something, and then its reset and its plan, its timer, whether it was
put off, its user timeout, and whether it has work near the end of the clock. Two hosts that differ only in rows alike in these
have the same wake. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopTimersWake (nearB near_loop_row)

set_option autoImplicit false

namespace TcpLayerTopTimersWake

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- What the wake reads of a row is the same. -/
structure WakesAlike (row row' : conn.Conn Bf Rn) : Prop where
  owes : row'.owes = row.owes
  reset : row'.reset = row.reset
  plan : row.owes = true → ∀ reset, planOf mem { row' with reset } = planOf mem { row with reset }
  wake : row'.incarnation.timers.wake = row.incarnation.timers.wake
  deferred : row'.incarnation.cold_mask &&& conn.COLD_DEFERRED = row.incarnation.cold_mask &&& conn.COLD_DEFERRED
  timeout : row'.incarnation.user_timeout_at = row.incarnation.user_timeout_at
  near : nearB row' = nearB row

theorem WakesAlike.refl (row : conn.Conn Bf Rn) : WakesAlike mem row row :=
  ⟨rfl, rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩

/-- Every place reads alike in the two tables. -/
def TablesAlike (rows rows' : Rw) : Prop :=
  mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows' =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows ∧
    ∀ at_, (∃ row row', mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows at_ = ok (some row) ∧
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows' at_ = ok (some row') ∧
        WakesAlike mem row row') ∨
      (mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows at_ = ok none ∧
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows' at_ = ok none)

variable {mem}
variable {rows rows' : Rw}

/-- A walk that goes on at the next place, from there. -/
private theorem next_same {count at_ : Usize} {fuel : Nat} (left : count.val - at_.val ≤ fuel + 1) (inside : at_ < count)
    {f g : Usize → Result U64} (rest : ∀ at1 : Usize, count.val - at1.val ≤ fuel → f at1 = g at1) :
    (do let at1 ← at_ + 1#usize; f at1 : Result U64) = (do let at1 ← at_ + 1#usize; g at1) := by
  have inside' : at_.val < count.val := inside
  obtain ⟨at1, sum, is⟩ := TcpLayerScoreboard.ok_of_spec (UScalar.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
  have is' : at1.val = at_.val + 1 := by simpa using is
  simp only [sum, bind_ok]
  exact rest at1 (by omega)

theorem near_max_alike (alike : TablesAlike mem rows rows') (count : Usize) :
    ∀ (fuel : Nat) (at_ : Usize), count.val - at_.val ≤ fuel →
      Tcp.earliest_near_max_loop mem rows' count at_ = Tcp.earliest_near_max_loop mem rows count at_ := by
  intro fuel
  induction fuel with
  | zero =>
    intro at_ left
    have over : ¬ at_ < count := fun inside => by have : at_.val < count.val := inside; omega
    rw [TcpEffect.Tcp.earliest_near_max_loop_eq, TcpEffect.Tcp.earliest_near_max_loop_eq,
      ite_eq_right over, ite_eq_right over]
  | succ fuel rest =>
    intro at_ left
    by_cases inside : at_ < count
    · obtain ⟨at1, sum, is⟩ := TcpLayerScoreboard.ok_of_spec
        (UScalar.add_spec (x := at_) (y := 1#usize) (by have : at_.val < count.val := inside; scalar_tac))
      have is' : at1.val = at_.val + 1 := by simpa using is
      rcases alike.2 at_ with ⟨row, row', here, here', same⟩ | ⟨here, here'⟩
      · rw [near_loop_row mem rows' count at_ at1 row' inside here' sum,
          near_loop_row mem rows count at_ at1 row inside here sum, same.near, rest at1 (by omega)]
      · rw [TcpEffect.Tcp.earliest_near_max_loop_eq, TcpEffect.Tcp.earliest_near_max_loop_eq,
          ite_eq_left inside, ite_eq_left inside, here, here', bind_ok, bind_ok]
        exact next_same left inside rest
    · rw [TcpEffect.Tcp.earliest_near_max_loop_eq, TcpEffect.Tcp.earliest_near_max_loop_eq,
        ite_eq_right inside, ite_eq_right inside]

theorem near_alike (alike : TablesAlike mem rows rows') (s : Tcp M Bf Rn Rw Ow) :
    Tcp.earliest_near_max mem { s with rows := rows' } = Tcp.earliest_near_max mem { s with rows := rows } := by
  rw [TcpEffect.Tcp.earliest_near_max_eq, TcpEffect.Tcp.earliest_near_max_eq]
  dsimp only
  rw [alike.1]
  exact congrArg (Std.bind _) (funext fun count => near_max_alike alike count count.val 0#usize (by simp))

/-- One turn of a walk, on two alike rows: the same test of the plan, the same time, the same rest. -/
private theorem turn_same {row row' : conn.Conn Bf Rn} (same : WakesAlike mem row row')
    {hot : Bool → Bool → Result U64} {f g : U64 → Result U64} (wake : U64) (rest : ∀ w, f w = g w)
    (now : Bool → Bool → Bool) :
    (if row'.owes then do
        let (r, b3) ← match row'.reset with
          | conn.Reset.None => ok (conn.Reset.None, false)
          | conn.Reset.Owed _ _ _ _ _ _ _ => ok (row'.reset, true)
        let p1 ← planOf mem { row' with reset := r }
        let b4 ← match p1 with
          | output.Planned.Segment _ => ok false
          | output.Planned.Held => ok false
          | output.Planned.Nothing => ok true
        if now b3 b4 then hot b3 b4
        else do
          let wake1 ← if row'.incarnation.timers.wake < wake then ok row'.incarnation.timers.wake else ok wake
          f wake1
      else do
        let wake1 ← if row'.incarnation.timers.wake < wake then ok row'.incarnation.timers.wake else ok wake
        f wake1 : Result U64) =
    (if row.owes then do
        let (r, b3) ← match row.reset with
          | conn.Reset.None => ok (conn.Reset.None, false)
          | conn.Reset.Owed _ _ _ _ _ _ _ => ok (row.reset, true)
        let p1 ← planOf mem { row with reset := r }
        let b4 ← match p1 with
          | output.Planned.Segment _ => ok false
          | output.Planned.Held => ok false
          | output.Planned.Nothing => ok true
        if now b3 b4 then hot b3 b4
        else do
          let wake1 ← if row.incarnation.timers.wake < wake then ok row.incarnation.timers.wake else ok wake
          g wake1
      else do
        let wake1 ← if row.incarnation.timers.wake < wake then ok row.incarnation.timers.wake else ok wake
        g wake1) := by
  obtain rfl : f = g := funext rest
  rw [same.wake, same.reset]
  by_cases owes : row.owes = true
  · rw [ite_eq_left (same.owes.trans owes), ite_eq_left owes]
    have plan := same.plan owes
    cases row.reset <;> simp only [bind_ok, uncurry_apply_pair, plan]
  · rw [ite_eq_right (by rw [same.owes]; exact owes), ite_eq_right owes]

theorem loop_alike (alike : TablesAlike mem rows rows') (s : Tcp M Bf Rn Rw Ow) (count : Usize) :
    ∀ (fuel : Nat) (at_ : Usize) (wake : U64), count.val - at_.val ≤ fuel →
      TcpLayerHostWalks.walk mem { s with rows := rows' } count wake at_ =
        TcpLayerHostWalks.walk mem { s with rows := rows } count wake at_ := by
  intro fuel
  unfold TcpLayerHostWalks.walk
  dsimp only
  induction fuel with
  | zero =>
    intro at_ wake left
    have over : ¬ at_ < count := fun inside => by have : at_.val < count.val := inside; omega
    rw [TcpEffect.Tcp.earliest_loop_eq, TcpEffect.Tcp.earliest_loop_eq, ite_eq_right over, ite_eq_right over]
    simp only [near_alike alike s]
  | succ fuel rest =>
    intro at_ wake left
    rw [TcpEffect.Tcp.earliest_loop_eq, TcpEffect.Tcp.earliest_loop_eq]
    by_cases inside : at_ < count
    · rw [ite_eq_left inside, ite_eq_left inside]
      rcases alike.2 at_ with ⟨row, row', here, here', same⟩ | ⟨here, here'⟩
      · rw [here, here', bind_ok, bind_ok]
        exact turn_same same (hot := fun _ _ => ok 0#u64) wake
          (fun w => next_same left inside fun at1 less => rest at1 w less) (fun b3 b4 => b3 || !b4)
      · rw [here, here', bind_ok, bind_ok]
        exact next_same left inside fun at1 less => rest at1 wake less
    · rw [ite_eq_right inside, ite_eq_right inside]
      simp only [near_alike alike s]


theorem deferred_loop_alike (alike : TablesAlike mem rows rows') (s : Tcp M Bf Rn Rw Ow) (far1 floor : U64)
    (hasDef ringFree : Bool) (count : Usize) :
    ∀ (fuel : Nat) (at_ : Usize) (wake : U64), count.val - at_.val ≤ fuel →
      TcpLayerHostWalks.dwalk mem { s with rows := rows' } far1 hasDef floor ringFree count wake at_ =
        TcpLayerHostWalks.dwalk mem { s with rows := rows } far1 hasDef floor ringFree count wake at_ := by
  intro fuel
  unfold TcpLayerHostWalks.dwalk
  dsimp only
  induction fuel with
  | zero =>
    intro at_ wake left
    have over : ¬ at_ < count := fun inside => by have : at_.val < count.val := inside; omega
    rw [TcpEffect.Tcp.earliest_deferred_loop_eq, TcpEffect.Tcp.earliest_deferred_loop_eq, ite_eq_right over, ite_eq_right over]
    simp only [near_alike alike s]
  | succ fuel rest =>
    intro at_ wake left
    rw [TcpEffect.Tcp.earliest_deferred_loop_eq, TcpEffect.Tcp.earliest_deferred_loop_eq]
    by_cases inside : at_ < count
    · rw [ite_eq_left inside, ite_eq_left inside]
      rcases alike.2 at_ with ⟨row, row', here, here', same⟩ | ⟨here, here'⟩
      · rw [here, here', bind_ok, bind_ok]
        have turn := turn_same same (hot := fun _ _ => ok 0#u64) wake
          (fun w => next_same left inside fun at1 less => rest at1 w less) (fun b3 b4 => (b3 && ringFree) || !b4)
        have later : ∀ w, _ = _ := fun w => next_same left inside fun at1 less => rest at1 w less
        dsimp only
        rw [same.deferred]
        cases hasDef with
        | false => exact turn
        | true =>
          simp only [↓reduceIte, lift, bind_ok]
          split
          · simp only [same.timeout, same.wake, later]
          · exact turn
      · rw [here, here', bind_ok, bind_ok]
        exact next_same left inside fun at1 less => rest at1 wake less
    · rw [ite_eq_right inside, ite_eq_right inside]
      simp only [near_alike alike s]

theorem deferred_advanced_alike (alike : TablesAlike mem rows rows') (s : Tcp M Bf Rn Rw Ow) (far1 floor : U64)
    (hasDef ringFree : Bool) (count : Usize) :
    ∀ (fuel : Nat) (at_ : Usize) (wake : U64), count.val - at_.val ≤ fuel →
      TcpLayerHostWalks.dwalkAdvanced mem { s with rows := rows' } far1 hasDef floor ringFree count wake at_ =
        TcpLayerHostWalks.dwalkAdvanced mem { s with rows := rows } far1 hasDef floor ringFree count wake at_ := by
  intro fuel
  unfold TcpLayerHostWalks.dwalkAdvanced
  dsimp only
  induction fuel with
  | zero =>
    intro at_ wake left
    have over : ¬ at_ < count := fun inside => by have : at_.val < count.val := inside; omega
    rw [Tcp.earliest_deferred_loop0.eq_def, Tcp.earliest_deferred_loop0.eq_def, ite_eq_right over, ite_eq_right over]
    simp only [near_alike alike s]
  | succ fuel rest =>
    intro at_ wake left
    rw [Tcp.earliest_deferred_loop0.eq_def, Tcp.earliest_deferred_loop0.eq_def]
    by_cases inside : at_ < count
    · rw [ite_eq_left inside, ite_eq_left inside]
      rcases alike.2 at_ with ⟨row, row', here, here', same⟩ | ⟨here, here'⟩
      · rw [here, here', bind_ok, bind_ok]
        have turn := turn_same same (hot := fun _ _ => ok 0#u64) wake
          (fun w => next_same left inside fun at1 less => rest at1 w less) (fun b3 b4 => (b3 && ringFree) || !b4)
        dsimp only
        rw [same.deferred]
        cases hasDef with
        | false => exact turn
        | true =>
          simp only [↓reduceIte, lift, bind_ok]
          split
          · rfl
          · exact turn
      · rw [here, here', bind_ok, bind_ok]
        exact next_same left inside fun at1 less => rest at1 wake less
    · rw [ite_eq_right inside, ite_eq_right inside]
      simp only [near_alike alike s]

theorem deferred_alike (alike : TablesAlike mem rows rows') (s : Tcp M Bf Rn Rw Ow) :
    Tcp.earliest_deferred mem { s with rows := rows' } = Tcp.earliest_deferred mem { s with rows := rows } := by
  rw [TcpEffect.Tcp.earliest_deferred_eq, TcpEffect.Tcp.earliest_deferred_eq]
  dsimp only
  rw [alike.1]
  have still := fun far1 floor hasDef ringFree count => deferred_loop_alike alike s far1 floor hasDef ringFree count
    count.val 0#usize seq.FAR (by simp)
  have moved := fun far1 floor hasDef ringFree count => deferred_advanced_alike alike s far1 floor hasDef ringFree count
    count.val 0#usize seq.FAR (by simp)
  unfold TcpLayerHostWalks.dwalk at still
  unfold TcpLayerHostWalks.dwalkAdvanced at moved
  dsimp only at still moved
  simp only [still, moved]

/-- Hosts that differ only in rows alike have the same wake. -/
theorem wake_alike {s : Tcp M Bf Rn Rw Ow} (alike : TablesAlike mem s.rows rows') :
    Tcp.earliest mem { s with rows := rows' } = Tcp.earliest mem s := by
  rw [TcpEffect.Tcp.earliest_eq, TcpEffect.Tcp.earliest_eq, deferred_alike alike s]
  dsimp only
  rw [alike.1]
  have walks := fun count => loop_alike alike s count count.val 0#usize seq.FAR (by simp)
  unfold TcpLayerHostWalks.walk at walks
  dsimp only at walks
  simp only [walks, TcpEffect.chosenOwed_congr (s := s) (s' := { s with rows := rows' }) rfl rfl]

/-- Hosts whose rows are alike and that agree in the other fields the wake reads have the same wake. -/
theorem wake_same {s s' : Tcp M Bf Rn Rw Ow} (alike : TablesAlike mem s.rows s'.rows)
    (same : TcpLayerWake.SameWakeFields s s') : Tcp.earliest mem s' = Tcp.earliest mem s :=
  (TcpLayerWake.earliest_reads (host := { s with rows := s'.rows }) (other := s') (.refl _ _)
    ⟨same.owed, same.owed_len, same.chosen, same.mask, same.put_off, same.late⟩).symm.trans (wake_alike alike)

end TcpLayerTopTimersWake
