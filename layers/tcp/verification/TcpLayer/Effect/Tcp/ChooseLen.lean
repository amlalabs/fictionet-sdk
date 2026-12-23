import TcpLayer.Effect.Tcp.ChooseLenFirstLoop
import TcpLayer.Effect.Tcp.ChooseLenSecondLoop
import TcpLayer.Effect.Tcp.Constants
import TcpLayer.Lemmas.Timers.ColdWalk.OfferFrame

/-! Read the result of `Tcp.choose_len` through its translation. -/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem Tcp.choose_len_eq
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (now : Std.U64) :
    fictionet_layer_tcp.Tcp.choose_len memoryMemoryInst self now =
      ((do
      let now1 ← seq.clock_at now
      if (self.owed_len > 0#usize) || (self.deferred_mask != 0#u8)
      then
        let (eff, self1) ← Tcp.step_clock memoryMemoryInst self now1
        let self2 ←
          if self1.deferred_mask != 0#u8
          then Tcp.maybe_clear_deferred memoryMemoryInst self1 eff
          else ok self1
        if self2.owed_len > 0#usize
        then
          let i ← lift (self2.deferred_mask &&& DEFERRED_OWED)
          if i != 0#u8
          then
            let (o, self3) ← Tcp.choose_rows_cold memoryMemoryInst self2 eff
            match o with
            | none =>
              let i1 ← seq.FAR - 1#u64
              if eff < i1
              then ok (none, { self3 with prepared := Prepared.Nothing })
              else
                let s ←
                  memoryMemoryInst.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref
                    self3.owed
                let o1 ← Slice.index_usize s self3.owed_start
                let i2 ← Owed.wire_len o1
                ok (some i2, { self3 with prepared := Prepared.Reset })
            | some p =>
              let («at», len) := p
              ok (some len, { self3 with prepared := (Prepared.Row «at») })
          else
            let s ←
              memoryMemoryInst.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref
                self2.owed
            let o ← Slice.index_usize s self2.owed_start
            let i1 ← Owed.wire_len o
            ok (some i1, { self2 with prepared := Prepared.Reset })
        else
          let count ←
            memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count
              self2.rows
          if count > 0#usize
          then
            let start ← if self2.turn < count
                          then ok self2.turn
                          else ok 0#usize
            Tcp.chooseLenWalk₀ memoryMemoryInst now1 self2 count start start
          else ok (none, { self2 with prepared := Prepared.Nothing })
      else
        let count ←
          memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count
            self.rows
        if count > 0#usize
        then
          let start ← if self.turn < count
                        then ok self.turn
                        else ok 0#usize
          Tcp.chooseLenWalk₁ memoryMemoryInst now1 self count start start
        else ok (none, { self with prepared := Prepared.Nothing })
      ) : Result ((Option Std.Usize) × (Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed))) := by
  simp only [fictionet_layer_tcp.Tcp.choose_len, Tcp.chooseLenWalk₀, Tcp.chooseLenWalk₁,
    Tcp.chooseLenBoundary_self, Tcp.readChooseLen_eq]
  rfl

section Free

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- A walk over the rows puts no segment off. -/
private theorem walk_free {count start : Usize} (inside : start.val < count.val) {now : U64}
    {walk : Tcp M Bf Rn Rw Ow → Usize → Result (Option Usize × Tcp M Bf Rn Rw Ow)}
    (step : ∀ s cursor, cursor.val < count.val → walk s cursor = (do
      let (chosen, s') ← Tcp.offer mem s cursor now
      match chosen with
      | none =>
        let next ← cursor + 1#usize
        let nextCursor ← if next = count then ok 0#usize else ok next
        if nextCursor = start then ok (none, { s' with prepared := Prepared.Nothing })
        else walk s' nextCursor
      | some _ => ok (chosen, s'))) (k : Nat) :
    ∀ (s s' : Tcp M Bf Rn Rw Ow) (cursor : Usize) (o : Option Usize), cursor.val < count.val →
      Tcp.chooseLenRem count start cursor ≤ k → s.deferred_mask = 0#u8 →
      walk s cursor = ok (o, s') → s'.deferred_mask = 0#u8 := by
  induction k with
  | zero =>
    intro s s' cursor o below left _ _
    have := Tcp.chooseLenRem_pos inside below
    omega
  | succ k ih =>
    intro s s' cursor o below left free run
    rw [step s cursor below] at run
    obtain ⟨⟨chosen, s₁⟩, offered, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    have free₁ := (TcpLayerColdWalk.offer_frame mem s cursor now chosen s₁ offered).mask.trans free
    cases chosen with
    | some len => obtain ⟨-, rfl⟩ := Library.ok_pair_inj run; exact free₁
    | none =>
      obtain ⟨next, plus, run⟩ := Library.bind_ok_inv run
      obtain ⟨nextCursor, wrapped, run⟩ := Library.bind_ok_inv run
      have nextVal : next.val = cursor.val + 1 := by
        simpa using TcpLayerArrive.add_ok _ _ _ plus
      obtain ⟨below', -, -, fewer, -⟩ := Tcp.chooseLenStep_next inside below nextVal wrapped
      split at run
      · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run; exact free₁
      · rename_i more
        exact ih s₁ s' nextCursor o below' (by have := fewer more; omega) free₁ run

/-- Choosing a segment puts none off. -/
theorem Tcp.choose_len_free {s s' : Tcp M Bf Rn Rw Ow} {now : U64} {o : Option Usize}
    (free : s.deferred_mask = 0#u8)
    (run : fictionet_layer_tcp.Tcp.choose_len mem s now = ok (o, s')) : s'.deferred_mask = 0#u8 := by
  rw [Tcp.choose_len_eq, TcpLayerStepClock.clock_at_eq, bind_ok] at run
  split at run
  · rw [TcpLayerStepClock.step_clock_clockAt, bind_ok] at run
    simp only [uncurry_apply_pair] at run
    have stepped_ : (TcpLayerStepClock.stepped s now).deferred_mask = 0#u8 := by
      rw [TcpLayerStepClock.stepped_eq]; exact free
    simp only [stepped_, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_ok] at run
    split at run
    · simp only [lift, bind_ok] at run
      rw [ite_eq_right (by rw [fictionet_layer_tcp.DEFERRED_OWED_eq]; decide)] at run
      obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
      rfl
    · obtain ⟨count, -, run⟩ := Library.bind_ok_inv run
      split at run
      · rename_i some_
        obtain ⟨start, first, run⟩ := Library.bind_ok_inv run
        have inside := Tcp.chooseLenStart_lt some_ first
        exact walk_free inside (fun s cursor below => Tcp.choose_len_loop0_eq mem _ s count start cursor
          inside below) _ _ _ _ _ inside le_rfl stepped_ run
      · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run; rfl
  · obtain ⟨count, -, run⟩ := Library.bind_ok_inv run
    split at run
    · rename_i some_
      obtain ⟨start, first, run⟩ := Library.bind_ok_inv run
      have inside := Tcp.chooseLenStart_lt some_ first
      exact walk_free inside (fun s cursor below => Tcp.choose_len_loop1_eq mem _ s count start cursor
        inside below) _ _ _ _ _ inside le_rfl free run
    · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run; exact free

end Free
end TcpEffect
