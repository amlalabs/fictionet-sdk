import DnsEngine.Effect.Responder.Store.Scan

/-! # `Server::next_type`, the one place proofs read it

`next_type` walks the record rows and carries the lowest TYPE above `kind` that it has seen. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Responder.Store

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- The lowest TYPE above `kind` after a row of TYPE `held`, when it was `next` before. -/
def closest (kind : U16) (next : Option U16) (held : U16) : Option U16 :=
  if held > kind && next.all (held < ·) then some held else next

/-- What row `i` does to the lowest TYPE so far. -/
inductive NextType.Step (s : responder.Server M Z R B O S X) (kind : U16) (i : Usize) (next : Option U16) : Option U16 → Prop
  | mk {row : responder.RecordRow} (read : responder.store.Server.record MI s i = ok row) : NextType.Step s kind i next (closest kind next row.kind)

/-- The effect of `Server::next_type`: its walk from row 0 with no TYPE. -/
theorem next_type_effect (s : responder.Server M Z R B O S X) (kind : U16) (v : Option U16) :
    responder.store.Server.next_type MI s kind = ok v ↔ Fold s.records_len.val (NextType.Step MI s kind) id 0#usize none v := by
  refine fold_effect _ _ _ (fun next i => responder.store.Server.next_type_loop MI s kind next i) (fun i next v lt => ?_) (fun i next past => ?_) none 0#usize v
  · obtain ⟨after, add, succ⟩ := usize_succ_lt i s.records_len lt
    have one {row : responder.RecordRow} (read : responder.store.Server.record MI s i = ok row) :
        responder.store.Server.next_type_loop MI s kind next i = responder.store.Server.next_type_loop MI s kind (closest kind next row.kind) after := by
      rw [responder.store.Server.next_type_loop, closest]
      cases next <;> simp only [UScalar.lt_equiv, lt, ↓reduceIte, read, bind_ok, Option.all, Bool.and_true] <;> split <;> simp [add]
    constructor
    · intro run
      have run' := run
      rw [responder.store.Server.next_type_loop] at run'
      simp only [UScalar.lt_equiv, lt, ↓reduceIte] at run'
      obtain ⟨row, read, -⟩ := bind_ok_iff.mp run'
      exact ⟨_, after, .mk read, succ, one read ▸ run⟩
    · rintro ⟨_, after', ⟨read⟩, succ', rest⟩
      rw [one read, usize_eq (succ.trans succ'.symm)]
      exact rest
  · rw [responder.store.Server.next_type_loop]
    simp [past]

variable {MI}

/-- The TYPE found is above `kind`. -/
theorem next_type_above {s : responder.Server M Z R B O S X} {kind next : U16}
    (run : responder.store.Server.next_type MI s kind = ok (some next)) : kind.val < next.val := by
  have above {i : Usize} {acc v : Option U16} (walk : Fold s.records_len.val (NextType.Step MI s kind) id i acc v) :
      (∀ k ∈ acc, kind.val < k.val) → ∀ k ∈ v, kind.val < k.val := by
    induction walk with
    | done => exact id
    | next _ move _ _ rest =>
      obtain ⟨-⟩ := move
      refine fun before => rest fun k mem => ?_
      rw [closest] at mem
      split at mem
      · rename_i closer
        cases mem
        simp only [Bool.and_eq_true, decide_eq_true_eq] at closer
        exact (UScalar.lt_equiv _ _).mp closer.1
      · exact before k mem
  exact above ((next_type_effect MI s kind _).mp run) nofun next rfl

/-- The lowest TYPE so far only falls, and is at most each TYPE above `kind` that was seen. -/
theorem closest_le (kind held : U16) (next : Option U16) (most : Nat)
    (seen : (kind.val < held.val ∧ held.val ≤ most) ∨ ∃ k ∈ next, k.val ≤ most) : ∃ k ∈ closest kind next held, k.val ≤ most := by
  rw [closest]
  cases next <;> split <;> simp_all [UScalar.lt_equiv] <;> omega

/-- No row has a TYPE between `kind` and the TYPE found. -/
theorem next_type_least {s : responder.Server M Z R B O S X} {kind : U16} {next : Option U16}
    (run : responder.store.Server.next_type MI s kind = ok next) {i : Usize} {row : responder.RecordRow} (lt : i.val < s.records_len.val)
    (read : responder.store.Server.record MI s i = ok row) (above : kind.val < row.kind.val) : ∃ k ∈ next, k.val ≤ row.kind.val := by
  have least {j : Usize} {acc v : Option U16} (walk : Fold s.records_len.val (NextType.Step MI s kind) id j acc v) :
      (j.val ≤ i.val ∨ ∃ k ∈ acc, k.val ≤ row.kind.val) → ∃ k ∈ v, k.val ≤ row.kind.val := by
    induction walk with
    | done past => exact fun before => before.resolve_left (by omega)
    | @next j _ _ _ _ _ move succ _ rest =>
      obtain ⟨read'⟩ := move
      refine fun before => rest ?_
      by_cases here : j = i
      · obtain rfl := here
        obtain rfl := DnsEffect.Lib.ok_inj (read.symm.trans read')
        exact .inr (closest_le kind _ _ _ (.inl ⟨above, le_rfl⟩))
      · refine before.imp (fun before => ?_) fun seen => closest_le kind _ _ _ (.inr seen)
        have : j.val ≠ i.val := fun same => here (UScalar.eq_of_val_eq same)
        omega
  exact least ((next_type_effect MI s kind _).mp run) (.inl (by simp))

end DnsEffect.Responder.Store
