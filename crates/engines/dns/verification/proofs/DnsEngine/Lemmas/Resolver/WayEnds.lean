import DnsEngine.Lemmas.Resolver.Way

/-! # Where the aliases of an answer section end

If the way from the question's name comes to a name without an alias (`EndsAt`), every name of
the answer (`AnswerName`) leads to that end, and the CNAMEs make no loop (RFC 1034 3.6.2). If
the way is longer than the section, they make one, and it goes on from every such name. -/

open Dns Dns.Resolver

set_option autoImplicit false

namespace DnsResolver

variable {q : Question} {answers : List RR} {v v' e m t : Name} {i j k : Nat}

/-- From `v`, `k` aliases lead to `e`, or to a name that compares equal, and no further. -/
def EndsAt (q : Question) (answers : List RR) (k : Nat) (v e : Name) : Prop :=
  ∃ e', Name.Equiv e e' ∧ Last q answers e' ∧ Way q answers k v e'

theorem Last.stuck (last : Last q answers e) (t : Name) : ¬ Alias q answers e t := fun alias_ =>
  let ⟨a, member, at_, follow, _⟩ := alias_.link
  last a member at_ follow

theorem EndsAt.congr (ends : EndsAt q answers k v e) (same : Name.Equiv v v') :
    EndsAt q answers k v' e := by
  obtain ⟨e', equal, last, way⟩ := ends
  obtain ⟨e'', equal', way'⟩ := way.congr same
  exact ⟨e'', equal.trans equal', fun a member at_ => last a member (at_.trans equal'.symm), way'⟩

theorem EndsAt.unique (ends : EndsAt q answers j v e) (other : EndsAt q answers k v' e)
    (same : Name.Equiv v v') : j = k :=
  let ⟨_, _, last, way⟩ := ends
  let ⟨_, _, last', way'⟩ := other
  way.unique last.stuck way' last'.stuck same

/-- A name with an alias is one step further from the end than the alias's target. -/
theorem EndsAt.follow (ends : EndsAt q answers k v e) {a : RR} (member : a ∈ answers)
    (at_ : Name.Equiv a.name v) (follow : Followed q a) :
    ∃ j t, k = j + 1 ∧ a.rdata = .cname t ∧ EndsAt q answers j t e := by
  obtain ⟨e', equal, last, way⟩ := ends
  cases way with
  | here => exact absurd follow (last a member at_)
  | on alias_ rest =>
    obtain ⟨u, data, same⟩ := alias_.one a member at_ follow
    exact ⟨_, u, rfl, data, EndsAt.congr ⟨e', equal, last, rest⟩ same.symm⟩

/-- Every name of the answer leads to the end. -/
theorem EndsAt.reached (ends : EndsAt q answers k q.qname e)
    (reached : AnswerName q answers q.qclass m) :
    ∃ j, EndsAt q answers j m e := by
  induction reached with
  | question _ same => exact ⟨k, ends.congr same.symm⟩
  | cname a n member cls kind data _ notAlias notAny ih =>
    obtain ⟨_, ends⟩ := ih
    obtain ⟨j, t, -, data', rest⟩ := ends.follow member rfl ⟨kind, cls, notAlias, notAny⟩
    cases data.symm.trans data'
    exact ⟨j, rest⟩
  | equiv _ _ _ same ih => exact ih.imp fun _ ends => ends.congr same

/-- A record the question asks for, at a name of the answer, is at the end. -/
theorem EndsAt.holder (ends : EndsAt q answers k q.qname e) {a : RR} (member : a ∈ answers)
    (reached : AnswerName q answers q.qclass a.name) (selected : Selected q a) :
    Name.Equiv a.name e := by
  obtain ⟨_, _, same, -, way⟩ := ends.reached reached
  cases way with
  | here => exact same.symm
  | on alias_ _ => exact absurd selected (alias_.bare a member rfl)

/-- The last target of a chain is nearer to the end than every name in the chain. -/
private theorem EndsAt.nearer (notAlias : q.qtype.val ≠ RRType.cname)
    (notAny : q.qtype.val ≠ RRType.any) {chain : List RR} {last : RR} (data : last.rdata = .cname t)
    (ends : EndsAt q answers k v e)
    (inside : ∀ a ∈ chain ++ [last], a ∈ answers)
    (chained : CnameChainFrom q.qclass v (chain ++ [last])) :
    ∃ j < k, EndsAt q answers j t e ∧
      ∀ a ∈ chain ++ [last], ∃ i > j, EndsAt q answers i a.name e := by
  induction chain generalizing v k with
  | nil =>
    obtain ⟨kind, cls, at_, -⟩ := chained
    obtain ⟨j, u, rfl, data', rest⟩ :=
      ends.follow (inside last (by simp)) at_ ⟨kind, cls, notAlias, notAny⟩
    cases data.symm.trans data'
    exact ⟨j, j.lt_succ_self, rest, by simpa using ⟨_, j.lt_succ_self, ends.congr at_.symm⟩⟩
  | cons a chain ih =>
    obtain ⟨kind, cls, at_, u, data', chained⟩ := chained
    obtain ⟨member, inside⟩ := List.forall_mem_cons.1 inside
    obtain ⟨j, u', rfl, data'', rest⟩ := ends.follow member at_ ⟨kind, cls, notAlias, notAny⟩
    cases data'.symm.trans data''
    obtain ⟨i, less, near, all⟩ := ih rest inside chained
    exact ⟨i, by omega, near, List.forall_mem_cons.2 ⟨⟨_, by omega, ends.congr at_.symm⟩, all⟩⟩

theorem EndsAt.no_loop (ends : EndsAt q answers k q.qname e) : ¬ FollowedCnameLoop q answers := by
  rintro ⟨notAlias, notAny, chain, last, t, inside, chained, data, a, member, same⟩
  obtain ⟨j, -, near, all⟩ := ends.nearer notAlias notAny data inside chained
  obtain ⟨i, further, far⟩ := all a member
  exact absurd (far.unique near same) (by omega)

/-! ## A way that does not end -/

/-- `chain`, of these records, leads from `v` to `t`. -/
private def Leads (cls : Fin (2 ^ 16)) (records : List RR) (v t : Name) (chain : List RR) : Prop :=
  (∀ a ∈ chain, a ∈ records) ∧ CnameChainFrom cls v chain ∧
    ∃ front last, chain = front ++ [last] ∧ last.rdata = .cname t

private theorem Leads.cons {cls : Fin (2 ^ 16)} {records chain : List RR} {a : RR} {u : Name}
    (first : CnameChainFrom cls v [a]) (data : a.rdata = .cname t)
    (leads : Leads cls records t u chain) : Leads cls (a :: records) v u (a :: chain) := by
  obtain ⟨inside, chained, front, last, rfl, ends⟩ := leads
  obtain ⟨kind, class_, at_, -⟩ := first
  exact ⟨List.forall_mem_cons.2 ⟨by simp, fun b member => List.mem_cons_of_mem _ (inside b member)⟩,
    ⟨kind, class_, at_, t, data, chained⟩, a :: front, last, rfl, ends⟩

/-- A chain that comes to the record `a` leads to the name of `a`. -/
private theorem leads_to {cls : Fin (2 ^ 16)} {records : List RR} {a : RR}
    (chained : CnameChainFrom cls v records) (member : a ∈ records) :
    Name.Equiv a.name v ∨ ∃ chain t, Leads cls records v t chain ∧ Name.Equiv a.name t := by
  induction records generalizing v with
  | nil => cases member
  | cons b records ih =>
    obtain ⟨kind, class_, at_, t, data, chained⟩ := chained
    have first : CnameChainFrom cls v [b] := ⟨kind, class_, at_, t, data, trivial⟩
    rcases List.mem_cons.1 member with rfl | member
    · exact .inl at_
    rcases ih chained member with same | ⟨chain, u, leads, same⟩
    · exact .inr ⟨[b], t, ⟨by simp, first, [], b, rfl, data⟩, same⟩
    · exact .inr ⟨b :: chain, u, leads.cons first data, same⟩

/-- A chain that comes to one record twice has a loop. -/
private theorem loop_of_twice {cls : Fin (2 ^ 16)} {records : List RR}
    (chained : CnameChainFrom cls v records) (twice : ¬ records.Nodup) :
    ∃ chain t, Leads cls records v t chain ∧ ∃ a ∈ chain, Name.Equiv a.name t := by
  induction records generalizing v with
  | nil => exact absurd List.nodup_nil twice
  | cons a records ih =>
    obtain ⟨kind, class_, at_, t, data, chained⟩ := chained
    have first : CnameChainFrom cls v [a] := ⟨kind, class_, at_, t, data, trivial⟩
    by_cases again : a ∈ records
    · rcases leads_to chained again with same | ⟨chain, u, leads, same⟩
      · exact ⟨[a], t, ⟨by simp, first, [], a, rfl, data⟩, a, by simp, same⟩
      · exact ⟨a :: chain, u, leads.cons first data, a, by simp, same⟩
    · obtain ⟨chain, u, leads, b, member, same⟩ :=
        ih chained fun distinct => twice (List.nodup_cons.2 ⟨again, distinct⟩)
      exact ⟨a :: chain, u, leads.cons first data, b, List.mem_cons_of_mem _ member, same⟩

theorem Way.loop (way : Way q answers (answers.length + 1) q.qname e) :
    FollowedCnameLoop q answers := by
  obtain ⟨chain, last, inside, chained, -, length⟩ := way.chain
  have twice : ¬ (chain ++ [last]).Nodup := fun distinct => by
    have := (List.subperm_of_subset distinct inside).length_le
    simp [length] at this
  obtain ⟨_, t, ⟨inside', chained, front, last, rfl, ends⟩, again⟩ := loop_of_twice chained twice
  cases way with
  | on alias_ _ =>
    obtain ⟨_, -, -, follow, -⟩ := alias_.link
    exact ⟨follow.notAlias, follow.notAny, front, last, t, fun a member =>
      inside a (inside' a member), chained, ends, again⟩

/-- A way longer than the section goes on from every name of the answer. -/
theorem Way.reached (way : Way q answers (answers.length + 1) q.qname e)
    (reached : AnswerName q answers q.qclass m) : ∃ t, Alias q answers m t := by
  suffices ∀ k, ∃ e, Way q answers k m e by
    obtain ⟨_, way⟩ := this 1
    cases way with | on alias_ _ => exact ⟨_, alias_⟩
  induction reached with
  | question _ same =>
    intro k
    obtain ⟨_, way⟩ := way.endless k
    exact (way.congr same.symm).imp fun _ => And.right
  | cname a n member cls kind data _ notAlias notAny ih =>
    intro k
    obtain ⟨_, way⟩ := ih (k + 1)
    cases way with
    | on alias_ rest =>
      obtain ⟨u, data', same⟩ := alias_.one a member rfl ⟨kind, cls, notAlias, notAny⟩
      cases data.symm.trans data'
      exact (rest.congr same.symm).imp fun _ => And.right
  | equiv _ _ _ same ih =>
    intro k
    obtain ⟨_, way⟩ := ih k
    exact (way.congr same).imp fun _ => And.right

/-- Each name on the way is a name of the answer. -/
theorem Way.answerName (way : Way q answers k v e) (reached : AnswerName q answers q.qclass v) :
    AnswerName q answers q.qclass e := by
  induction way with
  | here => exact reached
  | on alias_ _ ih =>
    obtain ⟨a, member, at_, follow, data⟩ := alias_.link
    exact ih (.cname a _ member follow.class follow.kind data (.equiv _ _ reached at_.symm)
      follow.notAlias follow.notAny)

end DnsResolver
