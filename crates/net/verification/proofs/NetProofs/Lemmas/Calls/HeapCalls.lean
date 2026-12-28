import CoreProofs.Lemmas.Copies
import NetProofs.Acceptance.Heap
import StackProofs.Lemmas.SameVec

/-! # Values made on a heap, step by step

`Gives` says of one step, or of many, that it gives a value which owns every
block granted so far, or gives nothing when every block has gone back. The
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

/-- Every request was granted, and `held` owns all the blocks. `As` says how it owns them, in terms of its parts. -/
def Holding (log : H → List Event) (start h : H) {T : Type} (held : T) (As : Multiset (Type × Usize) → Prop) : Prop :=
  (∃ events, log h = log start ++ events ∧ AllGranted events ∧ As (blocks events)) ∧ ∀ {a}, As a → Owns held a

/-- What two values own that are held one by one. -/
def Both (One Two : Multiset (Type × Usize) → Prop) (both : Multiset (Type × Usize)) : Prop :=
  ∃ a b, One a ∧ Two b ∧ a + b = both

/-- A request was refused, and every block came back. -/
def GaveUp (log : H → List Event) (start h : H) : Prop :=
  ∃ events, log h = log start ++ events ∧ .refused ∈ events ∧ AllReturned events

/-- `run`, from `start`, gives a `good` value that holds every block, or none when it gave up. -/
def Gives (log : H → List Event) (start : H) {T : Type} (run : Result (Option T × H)) (good : T → Prop) : Prop :=
  (∃ x h, run = ok (some x, h) ∧ good x ∧ Holding log start h x (Owns x)) ∨ ∃ h, run = ok (none, h) ∧ GaveUp log start h

/-- What one granted request gave. -/
theorem Holding.one {T X : Type} {n : Usize} {x : X} {As : Multiset (Type × Usize) → Prop}
    (did : log h = log start ++ [.granted T n]) (one : As {(T, n)}) (owns : ∀ {a}, As a → Owns x a) :
    Holding log start h x As :=
  ⟨⟨_, did, by simp [AllGranted], one⟩, owns⟩

theorem GaveUp.one (did : log h = log start ++ [.refused]) : GaveUp log start h :=
  ⟨_, did, by simp, .refused .nil⟩

variable {X Y Z : Type} {x : X} {y : Y} {z : Z} {One Two All : Multiset (Type × Usize) → Prop}

/-- Two values held one after the other, in one that owns what both do. -/
theorem Holding.both (first : Holding log start h x One) (second : Holding log h h' y Two)
    (all : ∀ {a b}, One a → Two b → All (a + b)) (owns : ∀ {a}, All a → Owns z a) : Holding log start h' z All := by
  obtain ⟨⟨one, did, granted, own⟩, -⟩ := first
  obtain ⟨⟨two, did', granted', own'⟩, -⟩ := second
  refine ⟨⟨one ++ two, by rw [did', did, List.append_assoc], fun event is => ?_, blocks_append one two ▸ all own own'⟩, owns⟩
  exact (List.mem_append.mp is).elim (granted event) (granted' event)

/-- A value held in another shape. -/
theorem Holding.as (held : Holding log start h x One) (owns : ∀ {a}, One a → Owns y a) : Holding log start h y (Owns y) :=
  have ⟨⟨events, did, all, own⟩, _⟩ := held
  ⟨⟨events, did, all, owns own⟩, id⟩

/-- After a refusal the value held goes back, and then everything has. -/
theorem Holding.given_back (keeps : Keeps heap log) (held : Holding log start h x One)
    (gaveUp : GaveUp log h h') : ∃ last, heap.give_back h' x = ok last ∧ GaveUp log start last := by
  obtain ⟨⟨one, did, all, own⟩, owns⟩ := held
  obtain ⟨two, did', refused, returned⟩ := gaveUp
  obtain ⟨last, run, did''⟩ := keeps.give_back h' x
  refine ⟨last, run, one ++ (two ++ [.back x]), by simp [did'', did', did], by simp [refused], ?_⟩
  have := all.none_returned.append (returned.append (.back (owns own) .nil))
  simpa [AllReturned, blocks_append, blocks, add_comm] using this

/-! ## Steps -/

namespace Gives

variable {X Y Z : Type} {good : X → Prop} {good' : Z → Prop}

/-- A value already held, given. -/
theorem done {run : Result (Option X × H)} {x : X} (ran : run = ok (some x, h)) (is : good x)
    (held : Holding log start h x (Owns x)) : Gives log start run good :=
  .inl ⟨x, h, ran, is, held⟩

/-- A step that asks the heap nothing. -/
theorem after {run : Result Y} {y : Y} {f : Y → Result (Option Z × H)} (ran : run = ok y)
    (rest : Gives log start (f y) good') : Gives log start (do let y ← run; f y) good' := by
  rwa [ran, bind_ok]

/-- A step, and the rest on what it gave. -/
theorem next {run : Result (Option X × H)} {f : Option X × H → Result (Option Z × H)} (first : Gives log start run good)
    (left : ∀ h, f (none, h) = ok (none, h))
    (rest : ∀ {x h}, good x → Holding log start h x (Owns x) → Gives log start (f (some x, h)) good') :
    Gives log start (do let given ← run; f given) good' := by
  rcases first with ⟨x, h, ran, is, held⟩ | ⟨h, ran, gaveUp⟩ <;> rw [ran, bind_ok]
  exacts [rest is held, .inr ⟨h, left h, gaveUp⟩]

/-- A step while `x` is held: the rest has both, or `x` went back too. -/
theorem join {x : X} {As : Multiset (Type × Usize) → Prop} {run : Result (Option Y × H)} {goodY : Y → Prop}
    {f : Option (X × Y) × H → Result (Option Z × H)} (keeps : Keeps heap log) (held : Holding log start h x As)
    (second : Gives log h run goodY) (left : ∀ h, f (none, h) = ok (none, h))
    (rest : ∀ {y h}, goodY y → Holding log start h (x, y) (Both As (Owns y)) → Gives log start (f (some (x, y), h)) good') :
    Gives log start (do
      let (y, h) ← run
      let both ← fictionet_net.iface.heap.with heap h x y
      f both) good' := by
  unfold fictionet_net.iface.heap.with
  rcases second with ⟨y, h', ran, is, own⟩ | ⟨h', ran, gaveUp⟩ <;> rw [ran, bind_ok]
  · change Gives log start (do let both ← ok (some (x, y), h'); f both) good'
    rw [bind_ok]
    exact rest is (held.both own (⟨_, _, ·, ·, rfl⟩) fun ⟨_, _, one, two, all⟩ => all ▸ .pair (held.2 one) two)
  · obtain ⟨last, back, gone⟩ := held.given_back keeps gaveUp
    change Gives log start (do let both ← (do let h ← heap.give_back h' x; ok (none, h)); f both) good'
    rw [back, bind_ok, bind_ok, left]
    exact .inr ⟨last, rfl, gone⟩

end Gives

/-- `places`: a block of `n` times `value`. -/
theorem places_gives (keeps : Keeps heap log) {T : Type} (plain : Plain T) {clone : core.clone.Clone T}
    (copies : Copies clone) (start : H) (n : Usize) (value : T) :
    Gives log start (heap.places clone start n value) (· = same value n) := by
  rcases keeps.places clone copies start n value with ⟨block, h, ran, vals, did⟩ | ⟨h, ran, did⟩
  · obtain rfl : block = same value n := alloc.vec.Vec.ext _ _ (vals.trans (same_val value n).symm)
    refine .done ran rfl (.one did ?_ id)
    have owns := Owns.block plain (same value n)
    rwa [show alloc.vec.Vec.len (same value n) = n from same_len value n] at owns
  · exact .inr ⟨h, ran, .one did⟩

end NetCalls
