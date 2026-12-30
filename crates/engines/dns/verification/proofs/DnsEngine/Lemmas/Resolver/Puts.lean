import DnsEngine.Record.Resolver.Held

/-! # One connection in place of another -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsResolver

variable {was now : List connections.ConnectionRow} {conn new : connections.ConnectionRow}

/-- Two connections with one key are the same. -/
theorem Distinct.one (distinct : Distinct was) {one two : connections.ConnectionRow} {key : U64}
    (mem : one ∈ was) (mem' : two ∈ was) (has : HasKey key one) (has' : HasKey key two) :
    one = two := by
  obtain ⟨i, at_⟩ := List.mem_iff_getElem?.1 mem
  obtain ⟨j, at'⟩ := List.mem_iff_getElem?.1 mem'
  obtain rfl := distinct i j one two key at_ at' has has'
  exact Option.some.inj (at_.symm.trans at')

/-- The clock gives no connection a key. -/
theorem Distinct.timed (distinct : Distinct was) {time : U64}
    (timed : List.Forall₂ (Timed time) was now) : Distinct now := by
  have old : ∀ (i : Nat) conn key, now[i]? = some conn → HasKey key conn → was[i]? = some conn := by
    intro i conn key at_ has
    obtain ⟨below, rfl⟩ := List.getElem?_eq_some_iff.1 at_
    rcases timed.get (timed.length_eq ▸ below) below with ⟨same, -⟩ | ⟨free, -⟩
    · exact List.getElem?_eq_some_iff.2 ⟨timed.length_eq ▸ below, same.symm⟩
    · simp [HasKey, show now[i].link = .Free from free] at has
  exact fun i j one two key here there has has' =>
    distinct i j one two key (old i one key here has) (old j two key there has') has has'

theorem Puts.mem (puts : Puts was now conn new) : conn ∈ was :=
  let ⟨_, at_, _⟩ := puts
  List.mem_of_getElem? at_

theorem Puts.new_mem (puts : Puts was now conn new) : new ∈ now := by
  obtain ⟨i, at_, rfl⟩ := puts
  exact List.mem_set (List.getElem?_eq_some_iff.1 at_).1 _

theorem Puts.or_old (puts : Puts was now conn new) {other : connections.ConnectionRow}
    (mem : other ∈ now) : other = new ∨ other ∈ was := by
  obtain ⟨_, -, rfl⟩ := puts
  exact (List.mem_or_eq_of_mem_set mem).symm

/-- When `new` has a key, `conn` had it, or no connection. So the keys stay distinct. -/
theorem Puts.distinct (puts : Puts was now conn new) (distinct : Distinct was)
    (keys : ∀ key, HasKey key new → HasKey key conn ∨ ∀ other ∈ was, ¬ HasKey key other) :
    Distinct now := by
  obtain ⟨place, at_, rfl⟩ := puts
  have alone : ∀ (j : Nat) other key, was[j]? = some other → HasKey key new → HasKey key other →
      place = j := fun j other key there has has' =>
    (keys key has).elim (distinct place j conn other key at_ there · has')
      fun none_ => absurd has' (none_ other (List.mem_of_getElem? there))
  intro i j one two key here there has has'
  rw [List.getElem?_set] at here there
  split at here <;> split at there
  · omega
  · split at here <;> cases here
    exact (by assumption : place = i) ▸ alone j two key there has has'
  · split at there <;> cases there
    exact (by assumption : place = j) ▸ (alone i one key here has' has).symm
  · exact distinct i j one two key here there has has'

/-- The other connections do not have the key of `conn`. -/
theorem Puts.others (puts : Puts was now conn new) (distinct : Distinct was) {key : U64}
    (has : HasKey key conn) {other : connections.ConnectionRow} (mem : other ∈ now) :
    other = new ∨ ¬ HasKey key other := by
  obtain ⟨place, at_, rfl⟩ := puts
  obtain ⟨j, there⟩ := List.mem_iff_getElem?.1 mem
  rw [List.getElem?_set] at there
  split at there
  · split at there <;> cases there
    exact .inl rfl
  · exact .inr fun has' => absurd (distinct place j conn other key at_ there has has') (by assumption)

end DnsResolver
