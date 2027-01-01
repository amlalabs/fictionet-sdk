import DnsEngine.Lemmas.Resolver.Asleep
import DnsEngine.Top.Resolver.Calls
import DnsEngine.Top.Resolver.Sleep

/-! # `wake` never lets a program sleep too long -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

variable {M L S T C R D P A : Type}

/-- `wake` says until when a resolver has nothing to give. -/
theorem wake_rfc (mem : resolver.Memory M L S T C R D P) (lawful : MemoryLawful mem)
    (b : builder.Builder A) (sound : SettingsOk b) :
    Sleeps mem b (resolver.Resolver.wake mem) := by
  intro did r₀ r now until_ ran named gave reads wakes
  obtain ⟨run, t₀, -, tables₀, shape₀, agrees₀⟩ := ran.agrees lawful sound named
  obtain ⟨_, _, call, t, tables, shape⟩ := give_returns lawful ⟨t₀, tables₀, shape₀⟩
  cases ok_inj (gave.symm.trans call)
  obtain ⟨seen, -, agrees⟩ := agrees₀.gives lawful tables₀ tables shape₀ gave
  obtain ⟨_, _, _, _, _, _, none_, -⟩ | ⟨noneOver, r₁, t₁, tables₁, -, waits, -, -, rfl, rests, idle⟩ :=
    give_ok lawful tables₀ tables shape₀ gave
  · cases none_
  cases tables₁.unique tables
  have now_ := now_ok reads shape.now.2
  have goes : ∀ slot x, t.held r.settings slot = some x → x.row.state ≠ .Free →
      x.row.state = .Live ∧ r.now.val < x.row.deadline.val ∧
        (0 < x.row.remaining.val ∨ r.now.val < x.row.next.val) := fun slot x at_ used =>
    let ⟨live, goes⟩ := (noneOver.waits waits slot x at_).resolve_left used
    ⟨live, (goes_iff live).1 goes⟩
  constructor
  · intro before r' waiting
    let early (n : Nat) : Prop :=
      r.opened.val + n ≤ U64.max / 1000 ∧
        ∀ time, until_ = some time → (r.opened.val + n) * 1000 < time.micros.val
    have naps := fun n (is_ : early n) => (wake_ok tables wakes is_.1).1 is_.2
    have here : early r.now.val := ⟨shape.now.2, fun time is_ => now_ ▸ before time is_⟩
    have asleep : Asleep early r t := {
      now := here
      rows := fun slot x at_ used => by
        obtain ⟨live, -, work⟩ := goes slot x at_ used
        have naps := fun n is_ => (naps n is_).1 slot x at_ live
        refine ⟨live, fun n is_ => (naps n is_).1, ?_⟩
        rcases Nat.lt_or_ge r.now.val x.row.next.val with ahead | due
        · exact .inl fun n is_ => (naps n is_).2.1 ahead
        · rcases rests slot x at_ live with ahead | none_ | blocked
          · omega
          · exact absurd ((naps _ here).2.2 due none_) (Nat.lt_irrefl _)
          · exact .inr ⟨due, by omega, blocked⟩
      links := fun conn mem =>
        ⟨fun deadline link n is_ => (naps n is_).2 conn mem deadline link, idle conn mem⟩
      paced := fun slot x at_ live => (agrees.sound slot x at_ (by simp [live])).paced live }
    obtain ⟨-, t', tables', shape', asleep⟩ : r'.opened = r.opened ∧
        ∃ t', TablesOf mem r' t' ∧ Shape r' t' ∧ Asleep early r' t' := by
      induction waiting with
      | start => exact ⟨rfl, t, tables, shape, asleep⟩
      | step r₁ r₂ _ now before taken call ih =>
        obtain ⟨opened, t₁, tables₁, shape₁, asleep⟩ := ih
        obtain ⟨_, _, call', t₂, tables₂, shape₂⟩ := step_returns lawful ⟨t₁, tables₁, shape₁⟩ now
        cases ok_inj (call.symm.trans call')
        have ⟨opened', asleep⟩ := asleep.step lawful tables₁ tables₂ (fun n is_ => by
          rw [opened] at is_
          exact ⟨by scalar_tac, fun time later => by have := before time later; omega⟩) call
        exact ⟨opened'.trans opened, t₂, tables₂, shape₂, asleep⟩
      | draw r₁ r₂ _ draw answer call ih =>
        obtain ⟨opened, t₁, tables₁, shape₁, asleep⟩ := ih
        obtain ⟨_, _, call', t₂, tables₂, shape₂⟩ :=
          take_above_returns lawful ⟨t₁, tables₁, shape₁⟩ (.Entropy draw) nofun
        cases ok_inj (call.symm.trans call')
        have ⟨opened', asleep⟩ := asleep.draw lawful tables₁ tables₂ shape₁ call
        exact ⟨opened'.trans opened, t₂, tables₂, shape₂, asleep⟩
      | give r₁ r₂ _ call ih =>
        obtain ⟨opened, t₁, tables₁, shape₁, asleep⟩ := ih
        obtain ⟨_, _, call', t₂, tables₂, shape₂⟩ := give_returns lawful ⟨t₁, tables₁, shape₁⟩
        cases ok_inj (call.symm.trans call')
        have ⟨_, opened', asleep⟩ := asleep.give lawful tables₁ tables₂ shape₁ call
        exact ⟨opened'.trans opened, t₂, tables₂, shape₂, asleep⟩
    obtain ⟨_, r'', call, t'', tables'', -⟩ := give_returns lawful ⟨t', tables', shape'⟩
    obtain ⟨rfl, -⟩ := asleep.give lawful tables' tables'' shape' call
    exact ⟨r'', call⟩
  · intro late draw
    cases held : r.draw with
    | none => exact ⟨_, by simp only [resolver.Resolver.take_above, held]; rfl⟩
    | some =>
      have before := (wake_ok tables wakes shape.now.2).2 ⟨fun slot x at_ live => ?_,
        fun conn mem => (agrees.connections.each conn mem).opening⟩
      · exact absurd (fun time is_ => now_ ▸ before time is_) late
      exact ⟨(goes slot x at_ (by simp [live])).2.1, id, fun _ none_ => nomatch held.symm.trans none_⟩

end DnsResolver
