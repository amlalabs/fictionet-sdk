import IpLayer.Top.Admission.RecheckAll
import IpLayer.Top.Runs.Follows
import IpLayer.Top.Runs.LeftHops4

/-! # The rest of a datagram that has begun to leave

`RestFollows last owed`: `last` left last. The later fragments that stand first among the messages `owed` are of its datagram
and go to its next hop, and each other one stands behind the fragment before it. So it is after a message is owed (`append`), after
one leaves (`sent`), and after a check of the messages, in which the fragments of one datagram stay or go together (`thin`). -/

open Aeneas.Std
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

/-- The later fragments among the messages `owed` stand behind the fragment before them, those at the front behind `last`,
whose next hop is theirs. -/
structure RestFollows (last : Option StackBoundary.Frame) (owed : List StackBoundary.Frame) : Prop where
  chain : Follows NextPart last owed
  hop : ∀ f ∈ owed.takeWhile laterFragment, last.map (·.nextHop) = some f.nextHop

variable {last : Option StackBoundary.Frame} {owed owed' front new : List StackBoundary.Frame} {f : StackBoundary.Frame}

theorem RestFollows.of_new (new : Follows NextPart none owed) : RestFollows last owed :=
  ⟨new.any, by rw [new.front_none]; nofun⟩

private theorem mem_front_append (inside : f ∈ (front ++ new).takeWhile laterFragment) :
    f ∈ front.takeWhile laterFragment ∨ f ∈ new.takeWhile laterFragment := by
  rw [List.takeWhile_append] at inside
  split at inside
  · rename_i all
    rwa [List.mem_append, ← (List.takeWhile_prefix laterFragment).eq_of_length all] at inside
  · exact .inl inside

theorem RestFollows.append (rest : RestFollows last owed) (more : Follows NextPart none new) : RestFollows last (owed ++ new) :=
  ⟨rest.chain.append more, fun f inside =>
    (mem_front_append inside).elim (rest.hop f) ((of_new more).hop f)⟩

theorem RestFollows.left (rest : RestFollows last (front ++ new)) : RestFollows last front where
  chain := rest.chain.left
  hop f inside := rest.hop f (by
    rw [List.takeWhile_append]
    split
    · exact List.mem_append_left _ ((List.takeWhile_sublist _).subset inside)
    · exact inside)

private theorem front_hop (way : SameWay (f :: owed)) : ∀ g ∈ owed.takeWhile laterFragment, g.nextHop = f.nextHop := by
  induction owed generalizing f with
  | nil => nofun
  | cons h rest ih =>
    rw [List.takeWhile_cons]
    split
    · rename_i later
      obtain ⟨one, more⟩ := List.isChain_cons_cons.mp way
      exact List.forall_mem_cons.mpr ⟨(one later).2, fun g inside => (ih more g inside).trans (one later).2⟩
    · nofun

/-- The first message leaves. -/
theorem RestFollows.sent (rest : RestFollows last (f :: owed)) (way : SameWay (f :: owed)) : RestFollows (some f) owed :=
  ⟨rest.chain.2, fun g inside => congrArg some (front_hop way g inside).symm⟩

/-- The first message goes, and the rest of its datagram with it. -/
theorem RestFollows.gone (rest : RestFollows last (f :: owed)) : RestFollows last (owed.dropWhile laterFragment) :=
  .of_new rest.chain.2.behind

/-- `R` says what becomes of each message, and whether its datagram has begun to leave. -/
def ThinsEach (R : Bool → StackBoundary.Frame → Option StackBoundary.Frame → Prop) (owed owed' : List StackBoundary.Frame) : Prop :=
  ∃ rest others, Thins (R true) (owed.takeWhile laterFragment) rest ∧ Thins (R false) (owed.dropWhile laterFragment) others ∧
    owed' = rest ++ others

/-- **A check of the messages keeps them so**, if with each message that goes the next part of its datagram goes too. The rest of a
datagram that has begun to leave has one next hop, and keeps it. `L` is what is known of two parts that are still to leave. -/
theorem RestFollows.thin {R : Bool → StackBoundary.Frame → Option StackBoundary.Frame → Prop}
    {L : StackBoundary.Frame → StackBoundary.Frame → Prop} (rest : RestFollows last owed) (thins : ThinsEach R owed owed')
    (stays : ∀ {f f'}, R true f (some f') → f'.nextHop = f.nextHop)
    (begun : ∀ {g f f'}, NextPart g f → f.nextHop = g.nextHop → R true g none → ¬ R true f (some f'))
    (behind : Follows L none (owed.dropWhile laterFragment)) (next : ∀ g f, L g f → NextPart g f)
    (whole : ∀ {g f f'}, L g f → R false g none → ¬ R false f (some f')) : RestFollows last owed' := by
  obtain ⟨ahead, others, one, two, rfl⟩ := thins
  have late : Follows NextPart none others := two.follows behind next (fun _ _ _ => whole) (.inl rfl)
  have chain : Follows NextPart last (owed.takeWhile laterFragment) :=
    .left (new := owed.dropWhile laterFragment) (by rw [List.takeWhile_append_dropWhile]; exact rest.chain)
  have first := one.follows (L := fun g f => NextPart g f ∧ f.nextHop = g.nextHop) (last' := last)
    (chain.imp fun g f here inside _ part => ⟨part, by
      have hop := rest.hop f inside
      obtain rfl | member := here
      · exact (Option.some.inj hop).symm
      · exact Option.some.inj (hop.symm.trans (rest.hop g member))⟩)
    (fun _ _ => And.left) (fun _ _ _ part => begun part.1 part.2) (.inl rfl)
  refine ⟨first.append late, fun f inside => ?_⟩
  obtain inside | inside := mem_front_append inside
  · obtain ⟨g, member, kept, -⟩ := one.origin f ((List.takeWhile_sublist _).subset inside)
    rw [stays kept]
    exact rest.hop g member
  · exact (RestFollows.of_new late).hop f inside

end IpLayerTop
