import FictionetLayerTcpCounted.assemble_Runs_add

/-! # `assemble.Runs.add` grows the table by at most one run

An insert adds one run; a merge removes runs; nothing else changes `len`. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem assemble.insert_len (rows : Slice assemble.Run) (len i : Std.Usize) (start «end» : Std.U64)
    (out : ((Option Std.Usize) × Std.Usize) × (Slice assemble.Run)) (c : Nat)
    (h : (assemble.insert rows len i start «end»).run = ok (out, c)) :
    out.1.2.val ≤ len.val + 1 := by
  unfold assemble.insert at h
  run_walk h
  all_goals
    obtain ⟨he, -⟩ := Counted.run_pure_value_ok h
    subst he
    bound_sat
    dsimp only
    scalar_tac

theorem assemble.remove_len (rows : Slice assemble.Run) (len i count : Std.Usize)
    (out : Std.Usize × (Slice assemble.Run)) (c : Nat)
    (h : (assemble.remove rows len i count).run = ok (out, c)) :
    out.1.val ≤ len.val := by
  unfold assemble.remove at h
  run_walk h
  all_goals
    obtain ⟨he, -⟩ := Counted.run_pure_value_ok h
    subst he
    bound_sat
    dsimp only
    scalar_tac

theorem assemble.merge_from_len (rows : Slice assemble.Run) (len i : Std.Usize) («end» : Std.U64)
    (out : (Std.U64 × Std.Usize) × (Slice assemble.Run)) (c : Nat)
    (h : (assemble.merge_from rows len i «end»).run = ok (out, c)) :
    out.1.2.val ≤ len.val := by
  have removed := assemble.remove_len
  unfold assemble.merge_from at h
  run_walk h
  all_goals
    obtain ⟨he, -⟩ := Counted.run_pure_value_ok h
    subst he
    bound_sat
    dsimp only
    scalar_tac

theorem assemble.add_at_len (rows : Slice assemble.Run) (len : Std.Usize) (start «end» : Std.U64)
    (out : ((Option Std.Usize) × Std.Usize) × (Slice assemble.Run)) (c : Nat)
    (h : (assemble.add_at rows len start «end»).run = ok (out, c)) :
    out.1.2.val ≤ len.val + 1 := by
  have inserted := assemble.insert_len
  have merged := assemble.merge_from_len
  unfold assemble.add_at at h
  run_walk h
  all_goals
    first
    | exact inserted _ _ _ _ _ _ _ h
    | (obtain ⟨he, -⟩ := Counted.run_pure_value_ok h
       subst he
       bound_sat
       dsimp only
       first | scalar_tac | exact Nat.le_succ_of_le hsat)

theorem assemble.Runs.add_at_len {E : Type _}
    (i1 : core.convert.AsRef E (Slice assemble.Run)) (i2 : core.convert.AsMut E (Slice
        assemble.Run))
    (self : assemble.Runs E) (start «end» : Std.U64) (out : (Option Std.Usize) × assemble.Runs E)
    (c : Nat) (h : (assemble.Runs.add_at i1 i2 self start «end»).run = ok (out, c)) :
    out.2.len.val ≤ self.len.val + 1 := by
  have added := assemble.add_at_len
  unfold assemble.Runs.add_at at h
  run_walk h
  all_goals
    obtain ⟨he, -⟩ := Counted.run_pure_value_ok h
    subst he
    bound_sat
    dsimp only
    scalar_tac

theorem assemble.Runs.add_len {E : Type _}
    (i1 : core.convert.AsRef E (Slice assemble.Run)) (i2 : core.convert.AsMut E (Slice
        assemble.Run))
    (self : assemble.Runs E) (start «end» : Std.U64) (out : Bool × assemble.Runs E)
    (c : Nat) (h : (assemble.Runs.add i1 i2 self start «end»).run = ok (out, c)) :
    out.2.len.val ≤ self.len.val + 1 := by
  have added := @assemble.Runs.add_at_len E i1 i2
  unfold assemble.Runs.add at h
  run_walk h
  all_goals
    obtain ⟨he, -⟩ := Counted.run_pure_value_ok h
    subst he
    bound_sat
    dsimp only
    scalar_tac

end fictionet_layer_tcp.Counted
