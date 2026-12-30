import DhcpEngine.Effect.Builder.BuildIn

/-! # The DHCP client's checks and writes cannot blame the allocator -/

open Aeneas Aeneas.Std Result fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpAllocation

private theorem bind {T U : Type} {x : Result T} {next : T → Result (core.result.Result U builder.BuildError)}
    (safe : ∀ t, next t ≠ ok (.Err .Allocation)) :
    (do let v ← x; next v) ≠ ok (.Err .Allocation) := by
  intro run
  obtain ⟨_, _, error⟩ := Library.bind_eq_ok.mp run
  exact safe _ error

private theorem check {T U : Type} {x : Result (core.result.Result T builder.BuildError)}
    {next : core.ops.control_flow.ControlFlow (core.result.Result Never builder.BuildError) T →
      Result (core.result.Result U builder.BuildError)}
    (safe : x ≠ ok (.Err .Allocation))
    (more : ∀ t, next (.Continue t) ≠ ok (.Err .Allocation))
    (stop : ∀ e, next (.Break (.Err e)) = ok (.Err e) := by
      intro e; simp [Library.result_residual_same]) :
    (do let v ← x
        let flow ← core.result.Result.Insts.CoreOpsTry.branch v
        next flow) ≠ ok (.Err .Allocation) := by
  intro run
  obtain ⟨v, read, error⟩ := Library.bind_eq_ok.mp run
  cases v with
  | Ok t =>
    rw [Library.result_branch_ok, bind_ok] at error
    exact more t error
  | Err e =>
    rw [Library.result_branch_err, bind_ok, stop] at error
    cases Library.ok_inj error
    exact safe read

private theorem checked {A : Type} (b : builder.Builder A) : b.checked ≠ ok (.Err .Allocation) := by
  unfold builder.Builder.checked
  split
  · simp
  split
  · simp
  refine check ?_ (fun _ => check ?_ (fun _ => check ?_ (fun _ => check ?_ (fun _ => ?_))))
  all_goals
    first | unfold builder.identity | unfold builder.requests | unfold builder.fallback
          | unfold builder.sends_fit | unfold builder.waits
    repeat' first | exact fun h => by cases Library.ok_inj h
                  | apply bind; intro x
                  | dsimp only
                  | split

private theorem table (kind : builder.Table) (n m : Usize) :
    builder.table kind n m ≠ ok (.Err .Allocation) := by
  unfold builder.table
  split <;> simp

variable {A B M O Q V W S : Type}

private theorem client (inst : Memory M B O Q V W S) (now : fictionet_core.Time) (s : setup.Settings)
    (delays : setup.Waits) (arenas : Arenas B M O Q V W S) (need : builder.Layout) :
    builder.client inst now s delays arenas need ≠ ok (.Err .Allocation) := by
  unfold builder.client
  apply bind; rintro ⟨_, _⟩
  apply bind; rintro ⟨_, _⟩
  simp only [uncurry_apply_pair]
  split
  · simp
  split
  · simp
  refine check (table _ _ _) (fun _ => ?_)
  apply bind; rintro ⟨_, _, _⟩
  simp only [uncurry_apply_pair]
  repeat' first | exact fun h => by cases Library.ok_inj h
                | apply bind; intro x

theorem build_in_error (inst : Memory M B O Q V W S) (b : builder.Builder A)
    (now : fictionet_core.Time) (arenas : Arenas B M O Q V W S) :
    builder.Builder.build_in inst b now arenas ≠ ok (.Err .Allocation) := by
  unfold builder.Builder.build_in
  refine check (checked _) (fun _ => ?_)
  apply bind; intro
  iterate 5
    apply bind; intro
    refine check (table _ _ _) (fun _ => ?_)
  exact client _ _ _ _ _ _

end DhcpAllocation
