import CoreProofs.Lemmas.Copies
import NetProofs.Lemmas.Calls.HeapCost
import StackProofs.Lemmas.SameVec

/-! # Values made on a heap, step by step

`Gives` says of one step, or of many, that it gives a value which owns every
block granted so far, or gives nothing when every block has gone back. It also
says how many octets of a heap on lent memory are enough for that. The
lemmas join steps the way the code does: `next` after a step that holds
nothing, `join` after one whose value the code holds on to
(`iface::heap::with`). -/

open Aeneas Aeneas.Std Result
open NetAccept Machines.Storage SameVec

set_option autoImplicit false

namespace NetCalls

universe u

variable {A : Type} {H : Type u} {heap : fictionet_net.iface.heap.Heap H A} {log : H → List Event} {start h h' : H}

/-! ## The log -/

theorem blocks_append (one two : List Event) : blocks (one ++ two) = blocks one + blocks two := by
  induction one with
  | nil => simp [blocks]
  | cons event rest ih => cases event <;> simp [blocks, ih]

theorem _root_.NetAccept.Returned.append {one two : List Event} {a b : Multiset (Type × Usize)} (first : Returned one a)
    (second : Returned two b) : Returned (one ++ two) (a + b) := by
  induction first with
  | nil => simpa using second
  | granted _ ih => exact ih.granted
  | refused _ ih => exact ih.refused
  | back owns _ ih => simpa [add_assoc] using ih.back owns

/-- While every request is granted, nothing came back. -/
theorem _root_.NetAccept.AllGranted.none_returned {events : List Event} (all : AllGranted events) : Returned events 0 := by
  induction events with
  | nil => exact .nil
  | cons _ _ ih =>
    obtain ⟨T, n, rfl⟩ := all _ (.head _)
    exact .granted (ih fun event is => all event (.tail _ is))

/-! ## What a run did since `start` -/

/-- Every request was granted, for `cost` octets, and `held` owns all the blocks. `As` says how it owns them, in terms
of its parts. -/
def Holding (heap : fictionet_net.iface.heap.Heap H A) (log : H → List Event) (start h : H) (cost : ℕ∞) {T : Type}
    (held : T) (As : Multiset (Type × Usize) → Prop) : Prop :=
  (∃ events, log h = log start ++ events ∧ AllGranted events ∧ As (blocks events)) ∧ Spent heap start h cost ∧
    ∀ {a}, As a → Owns held a

/-- What two values own that are held one by one. -/
def Both (One Two : Multiset (Type × Usize) → Prop) (both : Multiset (Type × Usize)) : Prop :=
  ∃ a b, One a ∧ Two b ∧ a + b = both

/-- A request was refused, as `cost` octets were not left, and every block came back. -/
def GaveUp (heap : fictionet_net.iface.heap.Heap H A) (log : H → List Event) (start h : H) (cost : ℕ∞) : Prop :=
  (∃ events, log h = log start ++ events ∧ .refused ∈ events ∧ AllReturned events) ∧ Short heap start cost

/-- `run`, from `start`, ends with a value and the heap as `after` says, or gives none when it gave up. `cost` octets
are enough for it. -/
def Ends (heap : fictionet_net.iface.heap.Heap H A) (log : H → List Event) (start : H) (cost : ℕ∞) {T : Type}
    (run : Result (Option T × H)) (after : T → H → Prop) : Prop :=
  (∃ x h, run = ok (some x, h) ∧ after x h) ∨ ∃ h, run = ok (none, h) ∧ GaveUp heap log start h cost

/-- `run`, from `start`, gives a `good` value that holds every block, or none when it gave up. -/
abbrev Gives (heap : fictionet_net.iface.heap.Heap H A) (log : H → List Event) (start : H) (cost : ℕ∞) {T : Type}
    (run : Result (Option T × H)) (good : T → Prop) : Prop :=
  Ends heap log start cost run fun x h => good x ∧ Holding heap log start h cost x (Owns x)

variable {cost : ℕ∞}

/-- What one granted request gave. -/
theorem Holding.one {T X : Type} {n : Usize} {x : X} {As : Multiset (Type × Usize) → Prop}
    (did : log h = log start ++ [.granted T n]) (spent : Spent heap start h cost) (one : As {(T, n)})
    (owns : ∀ {a}, As a → Owns x a) : Holding heap log start h cost x As :=
  ⟨⟨_, did, by simp [AllGranted], one⟩, spent, owns⟩

theorem GaveUp.one (did : log h = log start ++ [.refused]) (short : Short heap start cost) : GaveUp heap log start h cost :=
  ⟨⟨_, did, by simp, .refused .nil⟩, short⟩

variable {one two : ℕ∞} {X Y Z : Type} {x : X} {y : Y} {z : Z} {One Two All : Multiset (Type × Usize) → Prop}

/-- Two values held one after the other, in one that owns what both do. -/
theorem Holding.both (first : Holding heap log start h one x One) (second : Holding heap log h h' two y Two)
    (all : ∀ {a b}, One a → Two b → All (a + b)) (owns : ∀ {a}, All a → Owns z a) :
    Holding heap log start h' (one + two) z All := by
  obtain ⟨⟨one, did, granted, own⟩, spent, -⟩ := first
  obtain ⟨⟨two, did', granted', own'⟩, spent', -⟩ := second
  refine ⟨⟨one ++ two, by rw [did', did, List.append_assoc], fun event is => ?_, blocks_append one two ▸ all own own'⟩,
    spent.trans spent', owns⟩
  exact (List.mem_append.mp is).elim (granted event) (granted' event)

/-- A value held in another shape. -/
theorem Holding.as (held : Holding heap log start h cost x One) (owns : ∀ {a}, One a → Owns y a) :
    Holding heap log start h cost y (Owns y) :=
  have ⟨⟨events, did, all, own⟩, spent, _⟩ := held
  ⟨⟨events, did, all, owns own⟩, spent, id⟩

/-- After a refusal the value held goes back, and then everything has. -/
theorem Holding.given_back (keeps : Keeps heap log) (held : Holding heap log start h one x One)
    (gaveUp : GaveUp heap log h h' two) :
    ∃ last, heap.give_back h' x = ok last ∧ GaveUp heap log start last (one + two) := by
  obtain ⟨⟨one, did, all, own⟩, spent, owns⟩ := held
  obtain ⟨⟨two, did', refused, returned⟩, short⟩ := gaveUp
  obtain ⟨last, run, did''⟩ := keeps.give_back h' x
  refine ⟨last, run, ⟨one ++ (two ++ [.back x]), by simp [did'', did', did], by simp [refused], ?_⟩, spent.short short⟩
  have := all.none_returned.append (returned.append (.back (owns own) .nil))
  simpa [AllReturned, blocks_append, blocks, add_comm] using this

/-! ## Steps -/

/-- What a run has taken is part of what it takes in all, a sum that begins with it. -/
macro "part_of_it" : tactic => `(tactic| repeat first | exact le_rfl | refine le_add_right ?_)

namespace Ends

variable {X Y Z : Type} {good : X → Prop} {ends : Z → H → Prop}

/-- A value already held, given. -/
theorem done {run : Result (Option X × H)} {x : X} (ran : run = ok (some x, h)) (is : good x)
    (held : Holding heap log start h cost x (Owns x)) : Gives heap log start cost run good :=
  .inl ⟨x, h, ran, is, held⟩

/-- The same run, with less said of what it gives. -/
theorem weaken {run : Result (Option X × H)} {less : X → Prop} (gives : Gives heap log start cost run good)
    (weaker : ∀ {x}, good x → less x) : Gives heap log start cost run less :=
  gives.imp_left fun ⟨x, h, ran, is, held⟩ => ⟨x, h, ran, weaker is, held⟩

/-- A step that asks the heap nothing. -/
theorem after {run : Result Y} {y : Y} {f : Y → Result (Option Z × H)} (ran : run = ok y)
    (rest : Ends heap log start cost (f y) ends) : Ends heap log start cost (do let y ← run; f y) ends := by
  rwa [ran, bind_ok]

/-- A step, and the rest on what it gave. -/
theorem next {run : Result (Option X × H)} {f : Option X × H → Result (Option Z × H)}
    (first : Gives heap log start one run good) (left : ∀ h, f (none, h) = ok (none, h))
    (rest : ∀ {x h}, good x → Holding heap log start h one x (Owns x) → Ends heap log start cost (f (some x, h)) ends)
    (part : one ≤ cost := by part_of_it) : Ends heap log start cost (do let given ← run; f given) ends := by
  rcases first with ⟨x, h, ran, is, held⟩ | ⟨h, ran, gaveUp, short⟩ <;> rw [ran, bind_ok]
  exacts [rest is held, .inr ⟨h, left h, gaveUp, short.mono part⟩]

/-- A step while `x` is held: the rest has both, or `x` went back too. -/
theorem join {x : X} {As : Multiset (Type × Usize) → Prop} {run : Result (Option Y × H)} {goodY : Y → Prop}
    {f : Option (X × Y) × H → Result (Option Z × H)} (keeps : Keeps heap log)
    (held : Holding heap log start h one x As) (second : Gives heap log h two run goodY)
    (left : ∀ h, f (none, h) = ok (none, h))
    (rest : ∀ {y h}, goodY y → Holding heap log start h (one + two) (x, y) (Both As (Owns y)) →
      Ends heap log start cost (f (some (x, y), h)) ends)
    (part : one + two ≤ cost := by part_of_it) :
    Ends heap log start cost (do
      let (y, h) ← run
      let both ← fictionet_net.iface.heap.with heap h x y
      f both) ends := by
  unfold fictionet_net.iface.heap.with
  rcases second with ⟨y, h', ran, is, own⟩ | ⟨h', ran, gaveUp⟩ <;> rw [ran, bind_ok]
  · change Ends heap log start cost (do let both ← ok (some (x, y), h'); f both) ends
    rw [bind_ok]
    exact rest is (held.both own (⟨_, _, ·, ·, rfl⟩) fun ⟨_, _, one, two, all⟩ => all ▸ .pair (held.2.2 one) two)
  · obtain ⟨last, back, gone, short⟩ := held.given_back keeps gaveUp
    change Ends heap log start cost (do let both ← (do let h ← heap.give_back h' x; ok (none, h)); f both) ends
    rw [back, bind_ok, bind_ok, left]
    exact .inr ⟨last, rfl, gone, short.mono part⟩

/-- A last step while `x` is held: both, or neither. -/
theorem both {x : X} {run : Result (Option Y × H)} {goodY : Y → Prop} (keeps : Keeps heap log)
    (held : Holding heap log start h one x (Owns x)) (is : good x) (second : Gives heap log h two run goodY) :
    Gives heap log start (one + two) (do let (y, h) ← run; fictionet_net.iface.heap.with heap h x y)
      (fun xy => good xy.1 ∧ goodY xy.2) := by
  have steps : Gives heap log start (one + two) _ (fun xy : X × Y => good xy.1 ∧ goodY xy.2) :=
    join (f := ok) keeps held second (fun _ => rfl) fun isY own =>
      .done rfl ⟨is, isY⟩ (own.as fun ⟨_, _, one, two, all⟩ => all ▸ .pair one two)
  simpa [Gives] using steps

end Ends

/-- `places`: a block of `n` times `value`. -/
theorem places_gives (keeps : Keeps heap log) {T : Type} (plain : Plain T) {clone : core.clone.Clone T}
    (copies : Copies clone) (start : H) (n : Usize) (value : T) :
    Gives heap log start (costOf T A n) (heap.places clone start n value) (· = same value n) := by
  rcases keeps.places clone copies start n value with ⟨block, h, ran, vals, did⟩ | ⟨h, ran, did⟩
  · obtain rfl : block = same value n := alloc.vec.Vec.ext _ _ (vals.trans (same_val value n).symm)
    refine .done ran rfl (.one did (places_cost copies ran) ?_ id)
    have owns := Owns.block plain (same value n)
    rwa [show alloc.vec.Vec.len (same value n) = n from same_len value n] at owns
  · exact .inr ⟨h, ran, .one did (places_cost copies ran)⟩

end NetCalls
