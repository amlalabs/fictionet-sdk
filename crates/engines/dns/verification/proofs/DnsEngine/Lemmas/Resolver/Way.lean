import Dns.Spec.Resolver
import DnsEngine.Lemmas.Resolver.Few

/-! # The way of the aliases in an answer section

`Way q answers k v e`: from the name `v`, `k` aliases one after the other lead to `e`. A lookup
follows them so (RFC 1034 5.2.2). At most one name is the end of such a way, and a way longer
than the section never ends. -/

open Dns

set_option autoImplicit false

namespace DnsResolver

variable {q : Question} {answers : List RR} {v v' e e' t t' : Name} {j k : Nat}

/-- The record `a` is of the type and the class that `q` asks for. -/
def Selected (q : Question) (a : RR) : Prop :=
  (q.qclass.val = RRClass.any ∨ a.rclass = q.qclass) ∧ QuestionSelectsType q.qtype.val a.type.val

/-- The record `a` is a CNAME that a lookup of `q` follows (RFC 1034 5.2.2). -/
structure Followed (q : Question) (a : RR) : Prop where
  kind : a.type.val = RRType.cname
  «class» : a.rclass = q.qclass
  notAlias : q.qtype.val ≠ RRType.cname
  notAny : q.qtype.val ≠ RRType.any

/-- A question that selects a CNAME does not follow it. -/
theorem Selected.not_followed {a : RR} (selected : Selected q a) : ¬ Followed q a := by
  rintro ⟨kind, -, notAlias, notAny⟩
  have := selected.2
  simp only [QuestionSelectsType, kind, RRType.cname, RRType.any, RRType.mailb, RRType.maila,
    RRType.mb, RRType.mg, RRType.mr, RRType.md, RRType.mf] at this notAlias notAny
  omega

/-- At `v` the answers hold an alias to `t` and nothing else that counts. -/
structure Alias (q : Question) (answers : List RR) (v t : Name) : Prop where
  link : ∃ a ∈ answers, Name.Equiv a.name v ∧ Followed q a ∧ a.rdata = .cname t
  one : ∀ a ∈ answers, Name.Equiv a.name v → Followed q a → ∃ u, a.rdata = .cname u ∧ Name.Equiv u t
  bare : ∀ a ∈ answers, Name.Equiv a.name v → ¬ Selected q a

/-- No alias of `v` is followed. -/
def Last (q : Question) (answers : List RR) (v : Name) : Prop :=
  ∀ a ∈ answers, Name.Equiv a.name v → ¬ Followed q a

inductive Way (q : Question) (answers : List RR) : Nat → Name → Name → Prop
  | here (v : Name) : Way q answers 0 v v
  | on {k : Nat} {v t e : Name} (alias_ : Alias q answers v t) (rest : Way q answers k t e) :
      Way q answers (k + 1) v e

/-! ## Names that compare equal -/

theorem Alias.congr (alias_ : Alias q answers v t) (same : Name.Equiv v v') :
    Alias q answers v' t where
  link := alias_.link.imp fun _ ⟨member, at_, link⟩ => ⟨member, at_.trans same, link⟩
  one a member at_ := alias_.one a member (at_.trans same.symm)
  bare a member at_ := alias_.bare a member (at_.trans same.symm)

theorem Alias.unique (alias_ : Alias q answers v t) (other : Alias q answers v' t')
    (same : Name.Equiv v v') : Name.Equiv t t' := by
  obtain ⟨a, member, at_, follow, data⟩ := alias_.link
  obtain ⟨u, data', equal⟩ := other.one a member (at_.trans same) follow
  cases data.symm.trans data'
  exact equal

theorem Way.congr (way : Way q answers k v e) (same : Name.Equiv v v') :
    ∃ e', Name.Equiv e e' ∧ Way q answers k v' e' := by
  cases way with
  | here => exact ⟨v', same, .here v'⟩
  | on alias_ rest => exact ⟨e, rfl, .on (alias_.congr same) rest⟩

/-! ## Longer and shorter ways -/

theorem Way.snoc (way : Way q answers k v e) (alias_ : Alias q answers e t) :
    Way q answers (k + 1) v t := by
  induction way with
  | here => exact .on alias_ (.here t)
  | on first _ ih => exact .on first (ih alias_)

theorem Way.take (way : Way q answers k v e) (less : j ≤ k) : ∃ e', Way q answers j v e' := by
  induction way generalizing j with
  | here => obtain rfl := Nat.le_zero.1 less; exact ⟨_, .here _⟩
  | on alias_ _ ih =>
    cases j with
    | zero => exact ⟨_, .here _⟩
    | succ j => exact (ih (Nat.le_of_succ_le_succ less)).imp fun _ => .on alias_

/-- The records of a way are a chain of the answer section. -/
theorem Way.chain (way : Way q answers (k + 1) v e) : ∃ chain last,
    (∀ a ∈ chain ++ [last], a ∈ answers) ∧ CnameChainFrom q.qclass v (chain ++ [last]) ∧
      last.rdata = .cname e ∧ chain.length = k := by
  induction k generalizing v with
  | zero =>
    cases way with
    | on alias_ rest =>
    cases rest
    obtain ⟨a, member, at_, follow, data⟩ := alias_.link
    exact ⟨[], a, by simpa using member, ⟨follow.kind, follow.class, at_, e, data, trivial⟩, data,
      rfl⟩
  | succ k ih =>
    cases way with
    | on alias_ rest =>
    obtain ⟨a, member, at_, follow, data⟩ := alias_.link
    obtain ⟨chain, last, inside, chained, ends, length⟩ := ih rest
    exact ⟨a :: chain, last, List.forall_mem_cons.2 ⟨member, inside⟩,
      ⟨follow.kind, follow.class, at_, _, data, chained⟩, ends, by simp [length]⟩

/-! ## A way that ends -/

/-- Two names that compare equal are as far from an end. -/
theorem Way.unique (way : Way q answers j v e) (stuck : ∀ t, ¬ Alias q answers e t)
    (other : Way q answers k v' e') (stuck' : ∀ t, ¬ Alias q answers e' t)
    (same : Name.Equiv v v') : j = k := by
  induction way generalizing k v' with
  | here =>
    cases other with
    | here => rfl
    | on alias_ _ => exact absurd (alias_.congr same.symm) (stuck _)
  | on alias_ _ ih =>
    cases other with
    | here => exact absurd (alias_.congr same) (stuck' _)
    | on alias' rest => rw [ih stuck rest (alias_.unique alias' same)]

/-- A way that ends is no longer than the section: each of its aliases is another record. -/
theorem Way.short (way : Way q answers k v e) (stuck : ∀ t, ¬ Alias q answers e t) :
    k ≤ answers.length := by
  refine few (Has := fun i a => ∃ e, (∀ t, ¬ Alias q answers e t) ∧ Way q answers (i + 1) a.name e)
    (fun i j a ⟨_, stuck, way⟩ ⟨_, stuck', way'⟩ =>
      Nat.succ.inj (way.unique stuck way' stuck' rfl)) ?_
  induction way with
  | here => exact fun _ none => absurd none (Nat.not_lt_zero _)
  | @on k v t e alias_ rest ih =>
    intro i less
    rcases Nat.lt_succ_iff_lt_or_eq.1 less with less | rfl
    · exact ih stuck i less
    · obtain ⟨a, member, at_, -⟩ := alias_.link
      exact ⟨a, member, e, stuck, .on (alias_.congr at_.symm) rest⟩

/-- A way longer than the section goes on for ever. -/
theorem Way.endless (way : Way q answers (answers.length + 1) v e) (k : Nat) :
    ∃ e, Way q answers k v e := by
  induction k with
  | zero => exact ⟨v, .here v⟩
  | succ k ih =>
    obtain ⟨e', before⟩ := ih
    by_cases more : ∃ t, Alias q answers e' t
    · exact more.imp fun _ => before.snoc
    · exact way.take (Nat.succ_le_succ (before.short (not_exists.1 more)))

end DnsResolver
