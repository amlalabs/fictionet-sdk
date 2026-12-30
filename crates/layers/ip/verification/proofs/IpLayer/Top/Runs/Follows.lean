import IpLayer.Lemmas.Queue.EachOwed
import IpLayer.Top.DatagramOf
import IpLayer.Top.Runs.Owed

/-! # Each later fragment stands behind the fragment before it

`Follows L last owed`: every later fragment among the messages `owed` stands right behind one of its own datagram, and the
first of them behind `last`. Messages may be added at the back (`Follows.append`), and some may go, if none stays whose fragment
before it goes (`Thins.follows`). -/

open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

/-- The frame is a fragment, and its datagram has more behind it. -/
def hasMore (f : StackBoundary.Frame) : Bool :=
  if (frameKey f).ipv6 then v6NextHeader f.bytes == 44 && fragMore f.bytes 40 else v4MF f.bytes

/-- `f` is a fragment of the datagram of `g`, which has more behind `g`. -/
structure NextPart (g f : StackBoundary.Frame) : Prop where
  path : frameKey f = frameKey g
  datagram : IpLayerQueue.datagramOf f = IpLayerQueue.datagramOf g
  more : hasMore g = true

theorem NextPart.four {g f : StackBoundary.Frame} (next : NextPart g f) (four : (frameKey f).ipv6 = false) :
    Host.key4 f.bytes = Host.key4 g.bytes ∧ v4MF g.bytes = true := by
  have before : (frameKey g).ipv6 = false := next.path ▸ four
  simpa [IpLayerQueue.datagramOf, hasMore, four, before] using And.intro next.datagram next.more

/-- Each later fragment of `owed` stands behind one it is related to by `L`. `last` stands before them all. -/
def Follows (L : StackBoundary.Frame → StackBoundary.Frame → Prop) : Option StackBoundary.Frame → List StackBoundary.Frame → Prop
  | _, [] => True
  | last, f :: owed => (laterFragment f = true → ∃ g, last = some g ∧ L g f) ∧ Follows L (some f) owed

variable {L M : StackBoundary.Frame → StackBoundary.Frame → Prop} {last last' : Option StackBoundary.Frame}
  {owed owed' front new : List StackBoundary.Frame} {f g : StackBoundary.Frame}

theorem frameKey_bytes (bytes : f.bytes = g.bytes) : frameKey f = frameKey g := by unfold frameKey; rw [bytes]

private theorem NextPart.of_bytes {f' g' : StackBoundary.Frame} (next : NextPart g f) (before : g'.bytes = g.bytes)
    (same : f'.bytes = f.bytes) : NextPart g' f' where
  path := by rw [frameKey_bytes same, frameKey_bytes before]; exact next.path
  datagram := by simpa only [IpLayerQueue.datagramOf, frameKey_bytes same, frameKey_bytes before, same, before] using next.datagram
  more := by simpa only [hasMore, frameKey_bytes before, before] using next.more

theorem Follows.imp (follows : Follows L last owed)
    (also : ∀ g f, g ∈ last ∨ g ∈ owed → f ∈ owed → laterFragment f = true → L g f → M g f) : Follows M last owed := by
  induction owed generalizing last with
  | nil => trivial
  | cons f rest ih =>
    refine ⟨fun later => ?_, ih follows.2 fun g f here member => also g f (.inr ?_) (.tail _ member)⟩
    · obtain ⟨g, is, one⟩ := follows.1 later
      exact ⟨g, is, also g f (.inl is) (.head _) later one⟩
    · exact here.elim (fun is => by cases is; exact .head _) (.tail _)

/-- What needs nothing before it may stand behind anything. -/
theorem Follows.any (follows : Follows L none owed) : Follows L last owed := by
  cases owed with
  | nil => trivial
  | cons f rest => exact ⟨fun later => (let ⟨_, no, _⟩ := follows.1 later; nomatch no), follows.2⟩

theorem Follows.append (follows : Follows L last front) (more : Follows L none new) : Follows L last (front ++ new) := by
  induction front generalizing last with
  | nil => exact more.any
  | cons f front ih => exact ⟨follows.1, ih follows.2⟩

theorem Follows.left (follows : Follows L last (front ++ new)) : Follows L last front := by
  induction front generalizing last with
  | nil => trivial
  | cons f front ih => exact ⟨follows.1, ih follows.2⟩

theorem Follows.right (follows : Follows L last (front ++ new)) : Follows L (front.getLast?.or last) new := by
  induction front generalizing last with
  | nil => exact follows
  | cons f front ih =>
    have rest := ih follows.2
    rw [List.getLast?_cons, Option.some_or]
    cases is : front.getLast? <;> simpa [is] using rest

/-- Without the later fragments at the front the messages need nothing before them. -/
theorem Follows.behind (follows : Follows L last owed) : Follows L none (owed.dropWhile laterFragment) := by
  induction owed generalizing last with
  | nil => trivial
  | cons f rest ih =>
    rw [List.dropWhile_cons]
    split
    · exact ih follows.2
    · rename_i first; exact ⟨fun later => absurd later first, follows.2⟩

/-- No later fragment stands at the front where nothing is to stand before it. -/
theorem Follows.front_none (follows : Follows L none owed) : owed.takeWhile laterFragment = [] := by
  cases owed with
  | nil => rfl
  | cons f rest => exact List.takeWhile_cons_of_neg fun later => (let ⟨_, no, _⟩ := follows.1 later; nomatch no)

/-- Some messages go, and the others stay with their octets: `S` says of each what becomes of it. -/
inductive Thins (S : StackBoundary.Frame → Option StackBoundary.Frame → Prop) :
    List StackBoundary.Frame → List StackBoundary.Frame → Prop where
  | nil : Thins S [] []
  | keep {f f' : StackBoundary.Frame} {rest rest' : List StackBoundary.Frame} (one : S f (some f')) (same : f'.bytes = f.bytes)
      (more : Thins S rest rest') : Thins S (f :: rest) (f' :: rest')
  | drop {f : StackBoundary.Frame} {rest rest' : List StackBoundary.Frame} (one : S f none) (more : Thins S rest rest') :
      Thins S (f :: rest) rest'

variable {S T : StackBoundary.Frame → Option StackBoundary.Frame → Prop}

theorem Thins.same : ∀ owed : List StackBoundary.Frame, Thins (fun f o => o = some f) owed owed
  | [] => .nil
  | _ :: rest => .keep rfl rfl (.same rest)

theorem Thins.imp (thins : Thins S owed owed') (also : ∀ f ∈ owed, ∀ o, S f o → T f o) : Thins T owed owed' := by
  induction thins with
  | nil => exact .nil
  | keep one same _ ih => exact .keep (also _ (.head _) _ one) same (ih fun f inside => also f (.tail _ inside))
  | drop one _ ih => exact .drop (also _ (.head _) _ one) (ih fun f inside => also f (.tail _ inside))

theorem Thins.origin (thins : Thins S owed owed') : ∀ f' ∈ owed', ∃ f ∈ owed, S f (some f') ∧ f'.bytes = f.bytes := by
  induction thins with
  | nil => nofun
  | keep one same _ ih =>
    exact List.forall_mem_cons.mpr ⟨⟨_, .head _, one, same⟩, fun f' inside => let ⟨f, member, rest⟩ := ih f' inside;
        ⟨f, .tail _ member, rest⟩⟩
  | drop _ _ ih => exact fun f' inside => let ⟨f, member, rest⟩ := ih f' inside; ⟨f, .tail _ member, rest⟩

theorem Thins.of_filterMap {check : StackBoundary.Frame → Option StackBoundary.Frame}
    (same : ∀ f f', check f = some f' → f'.bytes = f.bytes) :
    ∀ owed : List StackBoundary.Frame, Thins (fun f o => check f = o) owed (owed.filterMap check)
  | [] => .nil
  | f :: rest => by
    cases is : check f with
    | none => rw [List.filterMap_cons_none is]; exact .drop is (.of_filterMap same rest)
    | some f' => rw [List.filterMap_cons_some is]; exact .keep is (same f f' is) (.of_filterMap same rest)

/-- **The fragments that stay stand behind the fragment before them**, if with each message that goes the next part of its datagram
goes too. What stands before them all is the same, or it has gone. -/
theorem Thins.follows (thins : Thins S owed owed') (follows : Follows L last owed) (next : ∀ g f, L g f → NextPart g f)
    (together : ∀ g f f', L g f → S g none → ¬ S f (some f'))
    (before : last'.map (·.bytes) = last.map (·.bytes) ∨ ∀ g ∈ last, S g none) : Follows NextPart last' owed' := by
  induction thins generalizing last last' with
  | nil => trivial
  | keep one same _ ih =>
    refine ⟨fun later => ?_, ih follows.2 (.inl (congrArg some same))⟩
    obtain ⟨g, rfl, part⟩ := follows.1 ((laterFragment_bytes same).symm.trans later)
    obtain is | gone := before
    · obtain ⟨g', is', bytes⟩ := Option.map_eq_some_iff.mp is
      exact ⟨g', is', (next g _ part).of_bytes bytes same⟩
    · exact absurd one (together g _ _ part (gone g rfl))
  | drop one _ ih => exact ih follows.2 (.inr fun g is => by cases is; exact one)

end IpLayerTop
