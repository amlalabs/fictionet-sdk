import LinkLayer.Lemmas.Progress.OwnSource
import LinkLayer.Top.StateReads

/-! # The IPv6 addresses the link was last asked to take

`Given6 l a`: the last request about `a` in the history `l` is to take it. Every address the link holds, one
found a duplicate included, is such an address. So after calls that ask for each address of a list the
link does not hold, and give up none of the list, every address of the list is. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerProgress

set_option autoImplicit false

namespace LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory}

/-- What a request says of the address `a`: take it (`true`), give it up (`false`), or nothing. -/
def says6 (a : _root_.Link.Bytes) : StackBoundary.AddressRequest → Option Bool
  | .install b .. => if b = a then some true else none
  | .withdraw b => if b = a then some false else none

/-- The same of an event of the link's history. -/
def asks6 (a : _root_.Link.Bytes) : LinkConfigEv → Option Bool
  | .directRequest6 _ rq _ _ => says6 a rq
  | .normal (.request _ rq _ _) => says6 a rq
  | _ => none

/-- The last request about `a` is to take it. -/
def Given6 (l : List LinkConfigEv) (a : _root_.Link.Bytes) : Prop :=
  (l.filterMap (asks6 a)).getLast? = some true

variable {c₀ : _root_.Link.Calls.Config} {s : lm.State} {t : U64} {l es : List LinkConfigEv} {h : LinkCrossed}
  {a : _root_.Link.Bytes}

/-- Events that do not give `a` up leave it given. -/
theorem Given6.append (given : Given6 l a) (kept : ∀ e ∈ es, asks6 a e ≠ some false) : Given6 (l ++ es) a := by
  unfold Given6 at given ⊢
  rw [List.filterMap_append, List.getLast?_append]
  cases last : (es.filterMap (asks6 a)).getLast? with
  | none => simpa using given
  | some said =>
    obtain ⟨e, member, told⟩ := List.mem_filterMap.mp (List.mem_of_getLast? last)
    cases said with
    | true => rfl
    | false => exact absurd told (kept e member)

/-- Events that ask for `a` and do not give it up make it given, whatever came before. -/
theorem Given6.of_asked (asked : ∃ e ∈ es, asks6 a e = some true) (kept : ∀ e ∈ es, asks6 a e ≠ some false) :
    Given6 (l ++ es) a := by
  obtain ⟨e, member, told⟩ := asked
  unfold Given6
  rw [List.filterMap_append, List.getLast?_append]
  cases last : (es.filterMap (asks6 a)).getLast? with
  | none =>
    have found : true ∈ es.filterMap (asks6 a) := List.mem_filterMap.mpr ⟨e, member, told⟩
    rw [List.getLast?_eq_none_iff.mp last] at found
    cases found
  | some said =>
    obtain ⟨e', member', told'⟩ := List.mem_filterMap.mp (List.mem_of_getLast? last)
    cases said with
    | true => rfl
    | false => exact absurd told' (kept e' member')

/-- The rules hold no address that was not given. -/
theorem given6_of_named {cs : LinkConfigState}
    (runs : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs)
    {b : _root_.Link.Nd.Ip6} (named : Named cs.state b) : Given6 l b.toList := by
  induction runs with
  | nil start => subst start; rcases named with found | found <;> cases found
  | @snoc past before _ ev _ step ih =>
    have requested : ∀ {c : _root_.Link.Calls.Config} {q' : _root_.Link.Calls.State} {time rq own reports},
        _root_.Link.Calls.Step c before.state (.request time rq own reports) q' → Named q' b →
        asks6 b.toList ev = says6 b.toList rq → Given6 (past ++ [ev]) b.toList := by
      intro c q' time rq own reports step named reads
      have source := named_of_request step named
      cases rq with
      | install d =>
        by_cases same : d = b.toList
        · exact .of_asked ⟨ev, List.mem_singleton.mpr rfl, by simp [reads, says6, same]⟩
            (by simp [reads, says6, same])
        · exact (ih (source.resolve_left fun eq => same eq.1.symm)).append (by simp [reads, says6, same])
      | withdraw d =>
        exact (ih source.2).append (by simp [reads, says6, Ne.symm source.1])
    cases ev with
    | normal e =>
      by_cases asked : ∃ time rq own reports, e = .request time rq own reports
      · obtain ⟨time, rq, own, reports, rfl⟩ := asked
        exact requested step.1 named rfl
      · have other : ∀ time rq own reports, e ≠ .request time rq own reports :=
          fun time rq own reports eq => asked ⟨time, rq, own, reports, eq⟩
        have silent : asks6 b.toList (.normal e) = none := by
          cases e <;> first | rfl | exact absurd rfl (other _ _ _ _)
        exact (ih (named_of_step step.1 other named)).append (by simp [silent])
    | directAddress4 _ =>
      exact (ih (named_of_step step.1 (by simp) named)).append (by simp [asks6])
    | directRequest6 _ _ _ _ => exact requested step.1 named rfl
    | directSetIpv4Broadcasts _ | directSetAddress _ => rw [step] at named; exact (ih named).append (by simp [asks6])
    | directLearn4 _ _ _ => rw [step.2] at named; exact (ih named).append (by simp [asks6])

private theorem given6_of_reads {cs : LinkConfigState}
    (runs : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs) (reads : EthernetReads s cs)
    {o : nd.Own} (held : o ∈ givenOwn s) : Given6 l (bytes16 o.address) := by
  rw [← ip6Of_toList]
  apply given6_of_named runs
  by_cases state : o.state = .Duplicate
  · exact .inr ((reads.duplicate6 _).mpr ⟨o, held, rfl, state⟩)
  · exact .inl ((reads.own6 _).mpr ⟨o, held, rfl, state⟩)

/-- Every IPv6 address an Ethernet link holds, under test or a duplicate too, was given to it. -/
theorem LinkClockRel.held_given6 (rel : LinkClockRel c₀ s t l h) :
    ∀ o ∈ givenOwn s, Given6 l (bytes16 o.address) := by
  obtain ⟨_, runs, reads⟩ := rel.reads
  exact fun _ held => given6_of_reads runs reads held

/-- The same on bare IP. -/
theorem BareIpLogRel.held_given6 {ahead : Prop} (rel : BareIpLogRel ahead c₀ s l h) :
    ∀ o ∈ givenOwn s, Given6 l (bytes16 o.address) := by
  obtain ⟨_, runs, reads⟩ := rel.reads
  intro o held
  rw [← ip6Of_toList]
  apply given6_of_named runs
  exact .inl (by rw [reads.own6]; exact List.mem_map.mpr ⟨o, held, rfl⟩)

/-- After the requests `es` made of a link that held `s`: an address the link held or `es` asked for, and
`es` did not give up, is given. -/
theorem given6_after_requests (before : ∀ o ∈ givenOwn s, Given6 l (bytes16 o.address)) {address : U128}
    (wanted : (∃ o ∈ givenOwn s, o.address = address) ∨ ∃ e ∈ es, asks6 (bytes16 address) e = some true)
    (kept : ∀ e ∈ es, asks6 (bytes16 address) e ≠ some false) : Given6 (l ++ es) (bytes16 address) := by
  rcases wanted with ⟨o, held, rfl⟩ | asked
  · exact (before o held).append kept
  · exact .of_asked asked kept

end LinkLayerForm
