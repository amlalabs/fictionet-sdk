import IpLayer.Lemmas.SpecFields.StepAnyIds4
import IpLayer.Top.Runs.Owed
import IpLayer.Top.Runs.ReplyFollows
import IpLayer.Top.Runs.TakenStep

/-! # The fragments of one datagram go one way, whatever a check takes away

`OneWay` stays when messages are owed behind (`OneWay.append`) and when some go or get another next hop, if what becomes of two on
one path with one next hop is the same (`OneWay.thin`). -/

open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {S : StackBoundary.Frame → Option StackBoundary.Frame → Prop} {owed owed' owe : List StackBoundary.Frame}
  {f g : StackBoundary.Frame}

theorem wayOf_bytes (bytes : f.bytes = g.bytes) : wayOf f = wayOf g := by
  unfold wayOf
  rw [frameKey_bytes bytes, bytes]

/-- Each later fragment among the messages `owed` goes the way of the one before it, by its next hop. -/
def OneWay (owed : List StackBoundary.Frame) : Prop :=
  owed.IsChain fun f g => laterFragment g = true → wayOf g = wayOf f ∧ g.nextHop = f.nextHop

theorem OneWay.append (way : OneWay owed) (more : OneWay owe) (first : FirstWhole owe) : OneWay (owed ++ owe) :=
  List.isChain_append.mpr ⟨way, more, fun _ _ g is later => absurd later (by simp [first g is])⟩

private theorem thins_filter (stays : StackBoundary.Frame → Bool) (owed : List StackBoundary.Frame) :
    Thins (fun f o => Option.guard stays f = o) owed (owed.filter stays) := by
  rw [← List.filterMap_eq_filter]
  exact Thins.of_filterMap (fun f f' is => by rw [(Option.guard_eq_some_iff.mp is).1]) owed

/-- `S` does the same with two messages on one path with one next hop: both go, or both stay with one next hop. -/
def Together (S : StackBoundary.Frame → Option StackBoundary.Frame → Prop) : Prop :=
  ∀ ⦃f g a b⦄, wayOf g = wayOf f → g.nextHop = f.nextHop → S f a → S g b → a.map (·.nextHop) = b.map (·.nextHop)

private theorem thin_from (alike : Together S) {o : Option StackBoundary.Frame} (thins : Thins S owed owed') :
    ∀ {f}, OneWay (f :: owed) → S f o → (∀ f' ∈ o, f'.bytes = f.bytes) →
      OneWay (o.toList ++ owed') ∧ (o = none → FirstWhole owed') := by
  induction thins generalizing o with
  | nil => exact fun _ _ _ => ⟨by cases o <;> simp [OneWay], fun _ => nofun⟩
  | @keep g g' _ _ one same _ ih =>
    intro f way here bytes
    obtain ⟨next, way⟩ := List.isChain_cons_cons.mp way
    have rest := (ih way one (by rintro _ ⟨⟩; exact same)).1
    have both (later : laterFragment g' = true) : wayOf g = wayOf f ∧ o.map (·.nextHop) = some g'.nextHop :=
      have ⟨path, hop⟩ := next (laterFragment_bytes same ▸ later)
      ⟨path, alike path hop here one⟩
    cases o with
    | none => exact ⟨rest, fun _ => by rintro _ ⟨⟩; exact Bool.eq_false_iff.mpr fun later => nomatch (both later).2⟩
    | some f' =>
      refine ⟨List.isChain_cons_cons.mpr ⟨fun later => ?_, rest⟩, nofun⟩
      rw [wayOf_bytes same, wayOf_bytes (bytes f' rfl)]
      exact ⟨(both later).1, (Option.some_inj.mp (both later).2).symm⟩
  | @drop g _ _ one _ ih =>
    intro f way here bytes
    obtain ⟨next, way⟩ := List.isChain_cons_cons.mp way
    have ⟨rest, first⟩ := ih way one nofun
    refine ⟨?_, fun _ => first rfl⟩
    cases o with
    | none => exact rest
    | some f' => exact OneWay.append (List.isChain_singleton _) rest (first rfl)

/-- **The messages that stay go as they went**, and those behind a first fragment begin with one. -/
theorem OneWay.thin (way : OneWay owed) (alike : Together S) (thins : Thins S owed owed') :
    OneWay owed' ∧ (FirstWhole owed → FirstWhole owed') := by
  cases thins with
  | nil => exact ⟨way, id⟩
  | keep one same more =>
    exact ⟨(thin_from alike more way one (by rintro _ ⟨⟩; exact same)).1, fun first => by
      rintro _ ⟨⟩; exact (laterFragment_bytes same).trans (first _ rfl)⟩
  | drop one more => exact ⟨(thin_from alike more way one nofun).1, fun _ => (thin_from alike more way one nofun).2 rfl⟩

theorem firstWhole_behind (owed : List StackBoundary.Frame) : FirstWhole (owed.dropWhile laterFragment) := by
  intro f is
  have := List.head?_dropWhile_not laterFragment owed
  rw [Option.mem_def.mp is] at this
  simpa using this

/-- The front of the messages and what is behind it, each checked for itself. -/
theorem OneWay.each (way : OneWay owed) {T : StackBoundary.Frame → Option StackBoundary.Frame → Prop} (front : Together S)
    (behind : Together T) {rest others : List StackBoundary.Frame} (begun : Thins S (owed.takeWhile laterFragment) rest)
    (more : Thins T (owed.dropWhile laterFragment) others) : OneWay (rest ++ others) := by
  rw [← List.takeWhile_append_dropWhile (p := laterFragment) (l := owed)] at way
  obtain ⟨one, two, -⟩ := List.isChain_append.mp way
  have ⟨stay, first⟩ := OneWay.thin two behind more
  exact OneWay.append (OneWay.thin one front begun).1 stay (first (firstWhole_behind owed))

theorem OneWay.filter (way : OneWay owed) {stays : StackBoundary.Frame → Bool}
    (alike : ∀ f g, wayOf f = wayOf g → g.nextHop = f.nextHop → stays f = stays g) :
    OneWay (owed.filter stays) ∧ (FirstWhole owed → FirstWhole (owed.filter stays)) := by
  refine way.thin ?_ (thins_filter stays _)
  rintro f g _ _ path hop rfl rfl
  cases kept : stays f <;> simp [Option.guard, ← alike f g path.symm hop, kept, hop]

/-- What a rule on the way takes, it takes from the rest of a datagram that has begun to leave and from what is behind it. -/
theorem OneWay.filter_front (way : OneWay owed) {stays : StackBoundary.Frame → Bool} (alike : ∀ f g, wayOf f = wayOf g → stays f =
    stays g) :
    (owed.filter stays).takeWhile laterFragment = (owed.takeWhile laterFragment).filter stays ∧
      (owed.filter stays).dropWhile laterFragment = (owed.dropWhile laterFragment).filter stays := by
  have split := List.takeWhile_append_dropWhile (p := laterFragment) (l := owed)
  have first : FirstWhole ((owed.dropWhile laterFragment).filter stays) := by
    rw [← split] at way
    exact (OneWay.filter (List.isChain_append.mp way).2.1 fun f g path _ => alike f g path).2 (firstWhole_behind owed)
  have all : ∀ f ∈ (owed.takeWhile laterFragment).filter stays, laterFragment f = true := fun f inside =>
    List.all_eq_true.mp List.all_takeWhile f (List.mem_of_mem_filter inside)
  conv => enter [1, 1, 2]; rw [← split]
  conv => enter [2, 1, 2]; rw [← split]
  rw [List.filter_append, List.takeWhile_append_of_pos all, List.dropWhile_append_of_pos all]
  cases is : (owed.dropWhile laterFragment).filter stays with
  | nil => simp
  | cons f rest => simp [first f (by rw [is]; rfl)]

/-- What an event makes the host owe is one ICMP message or none. -/
theorem takenStep_reply {wide cfg : HostConfig} {ch : Choices} {q q' : Whole.State} {e : Ev}
    (step : TakenStep wide cfg ch { q with sent4 := [] } e q') (ordinary : ¬ e.Reconfig) : Reply4 e.owes ∨ Reply6 e.owes := by
  cases error : hasTakenRule e with
  | false =>
    obtain ⟨_, one, -⟩ := (StepAnyIds4.of_empty (takenStep_plain error step)).hostFixed ordinary
    exact owes_reply one
  | true =>
    cases e with
    | reject6 =>
      obtain ⟨⟨_, _, ⟨_, sent⟩, shape⟩ | ⟨rfl, _⟩, _⟩ := step
      · exact .inr (reply_error6 (cfg := cfg) shape sent)
      · exact .inl (.inl rfl)
    | completeReasmReject6 =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, _, ⟨_, sent⟩, shape⟩ | ⟨rfl, _⟩, _⟩ := step
      · exact .inr (reply_error6 (cfg := cfg) shape sent)
      · exact .inl (.inl rfl)
    | handBack6 =>
      obtain ⟨⟨_, _, _, _, _, _, _, sent, shape⟩ | ⟨rfl, _⟩, _⟩ := step
      · exact .inr (reply_error6 (cfg := cfg) shape sent)
      · exact .inl (.inl rfl)
    | refused => exact .inl (.inl rfl)
    | _ => cases error

/-- **One reply goes one way**, if its fragments have the next hop of their path and a path has one. -/
theorem OneWay.reply (reply : Reply4 owe ∨ Reply6 owe) {Hop : PathKey → List UInt8 → Prop}
    (one : ∀ k a b, Hop k a → Hop k b → a = b)
    (hops : ∀ f ∈ owe, Hop (frameKey f) f.nextHop) : OneWay owe := by
  obtain ⟨k, path⟩ := reply.elim Reply4.path Reply6.path
  exact (List.pairwise_of_forall_mem_list fun f here g there _ =>
    ⟨(path g there).trans (path f here).symm,
      one k.1 _ _ (path g there ▸ hops g there) (path f here ▸ hops f here)⟩).isChain

end IpLayerTop
