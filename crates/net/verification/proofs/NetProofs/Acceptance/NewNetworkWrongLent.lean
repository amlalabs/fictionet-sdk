import NetProofs.Acceptance.HeapWitness
import NetProofs.Acceptance.Sample

/-! # Networks on lent memory that do not meet the statement

First a heap that does what `Lends` asks, so that the statement speaks of a run. Then the wrong calls:
sizes that are not what the network needs, and a `build_in` that does not look at the size, or looks at it before the
device.

Proofs do not know the size of a type, so they cannot tell that the limits here have a size. That, and that it is not
0, is a premise. `crates/net/tests/suite/accept_new_network_lent.rs` runs it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll SameVec
open fictionet_block.room (octets)
open fictionet_block.region (Borrowed)

set_option autoImplicit false

namespace NetAccept

/-! ## A heap that lends -/

/-- What is left when room for `n` values of `T` is taken from `left` octets; none when they are not enough. -/
def rest (T : Type) (n : Usize) (left : Nat) : Option Nat :=
  (octets T Borrowed n).bind fun one => if one.val ≤ left then some (left - one.val) else none

/-- A heap that grants while its octets are enough. Its state is its log, and the octets left. -/
def lent : fictionet_net.iface.heap.Heap (List Event × Nat) Borrowed where
  places := fun {T} _ h n value => ok (match rest T n h.2 with
    | some left => (some (same value n), h.1 ++ [.granted T n], left)
    | none => (none, h.1 ++ [.refused], h.2))
  room := fun {T} h n => ok (match rest T n h.2 with
    | some left => (some ⟨alloc.vec.Vec.new T, n⟩, h.1 ++ [.granted T n], left)
    | none => (none, h.1 ++ [.refused], h.2))
  grow := fun h table _ => ok (false, h, table)
  give_back := fun h held => ok (h.1 ++ [.back held], h.2)

theorem lent_keeps : Keeps lent (·.1) where
  places {T} _ _ h n value := by
    cases is : rest T n h.2 with
    | some left => exact .inl ⟨same value n, (h.1 ++ [.granted T n], left), by simp [lent, is], same_val value n, rfl⟩
    | none => exact .inr ⟨(h.1 ++ [.refused], h.2), by simp [lent, is], rfl⟩
  room {T} h n := by
    cases is : rest T n h.2 with
    | some left => exact .inl ⟨(h.1 ++ [.granted T n], left), by simp [lent, is], rfl⟩
    | none => exact .inr ⟨(h.1 ++ [.refused], h.2), by simp [lent, is], rfl⟩
  give_back _ _ := ⟨_, rfl, rfl⟩

private theorem rest_of {T : Type} {n one : Usize} {left : Nat} (enough : EnoughFor T Borrowed n one) (has : one.val ≤ left) :
    rest T n left = some (left - one.val) := by
  have is : octets T Borrowed n = some one := Library.ok_inj enough
  simp [rest, is, has]

theorem lent_lends : Lends lent (·.2) where
  places {T} _ _ h n one value enough has :=
    ⟨same value n, (h.1 ++ [.granted T n], h.2 - one.val), by simp [lent, rest_of enough has], by simp only; omega⟩
  room {T} h n one enough has :=
    ⟨⟨alloc.vec.Vec.new T, n⟩, (h.1 ++ [.granted T n], h.2 - one.val), by simp [lent, rest_of enough has],
      by simp only; omega⟩

/-! ## The wrong calls -/

/-- `native`, whose `try_memory_bytes` answers another number. -/
def resized (other : Usize → Result Usize) : Makers.{1} :=
  { calls with tryMemoryBytes := fun limits => do
      let sized ← calls.tryMemoryBytes limits
      match sized with
      | .Ok octets => let octets ← other octets; ok (.Ok octets)
      | .Err why => ok (.Err why) }

/-- One octet less than the network needs. -/
def oneShort := resized (· - 1#usize)
/-- One octet more. -/
def oneOver := resized (· + 1#usize)
/-- `build_in` starts to build in whatever memory it is given. -/
def skipsSize : Makers.{1} :=
  { calls with buildIn := fun driver heap b _ h device now =>
      fictionet_net.net.builder.Builder.build_on driver heap (noHeap _) b none h () device now }

/-- `build_in` looks at the size before the device. -/
def sizeFirst : Makers.{1} :=
  { calls with buildIn := fun driver heap b octets h device now => do
      let sized ← calls.tryMemoryBytes b.limits
      match sized with
      | .Ok needed =>
        if octets < needed then ok (.Err (.TooSmall needed), h, device) else calls.buildIn driver heap b octets h device now
      | .Err _ => calls.buildIn driver heap b octets h device now }

/-- What blocks need together is one number. -/
theorem EnoughForAll.one {blocks : List (Usize × Type × Usize)} : ∀ {m n}, EnoughForAll blocks m → EnoughForAll blocks n → m = n := by
  induction blocks with
  | nil => rintro _ _ rfl rfl; rfl
  | cons block rest ih =>
    rintro _ _ ⟨one, more, is, all, rfl⟩ ⟨one', more', is', all', rfl⟩
    cases Library.ok_inj (is.symm.trans is')
    rw [ih all all']

theorem Needs.one {limits : NetLimits} {m n : Nat} (first : Needs limits m) (second : Needs limits n) : m = n := by
  obtain ⟨_, _, _, _, _, flights, neighbours, notices, reassembly, bytes, all⟩ := first
  obtain ⟨_, _, _, _, _, flights', neighbours', notices', reassembly', bytes', all'⟩ := second
  cases UScalar.eq_of_val_eq (flights.trans flights'.symm)
  cases UScalar.eq_of_val_eq (neighbours.trans neighbours'.symm)
  cases UScalar.eq_of_val_eq (notices.trans notices'.symm)
  cases UScalar.eq_of_val_eq (reassembly.trans reassembly'.symm)
  cases UScalar.eq_of_val_eq (bytes.trans bytes'.symm)
  exact all.one all'

variable {needed : Usize}

private theorem resized_refuted {other : Usize → Result Usize} (differs : ∀ octets, other octets ≠ ok octets)
    (right : NewNetworkMeets native.{1}) (size : calls.tryMemoryBytes few = ok (.Ok needed)) :
    ¬ NewNetworkMeets (resized other) := by
  intro meets
  obtain ⟨sized, run, told⟩ := meets.sizes few
  obtain ⟨_, ran, needs⟩ := right.sizes few
  cases Library.ok_inj (size.symm.trans ran)
  obtain ⟨_, ran, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj (size.symm.trans ran)
  obtain ⟨octets, is, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  obtain rfl : octets = needed := UScalar.eq_of_val_eq (told.2.2.one needs.2.2)
  exact differs _ is

theorem oneShort_refuted (right : NewNetworkMeets native.{1}) (size : calls.tryMemoryBytes few = ok (.Ok needed)) :
    ¬ NewNetworkMeets oneShort :=
  resized_refuted (fun octets is => by
    have := UScalar.sub_equiv octets 1#usize
    rw [is] at this
    simp at this) right size

theorem oneOver_refuted (right : NewNetworkMeets native.{1}) (size : calls.tryMemoryBytes few = ok (.Ok needed)) :
    ¬ NewNetworkMeets oneOver :=
  resized_refuted (fun octets is => by
    have := (UScalar.add_equiv octets 1#usize)
    rw [is] at this
    simp at this) right size

theorem skipsSize_refuted (size : calls.tryMemoryBytes few = ok (.Ok needed)) (some_ : 0#usize < needed) :
    ¬ NewNetworkMeets skipsSize := by
  intro meets
  -- No octet is not enough, and must be told so.
  obtain ⟨sized, ran, run⟩ := meets.buildIn (quiet (bareCaps 1500#usize)) lent _ _ lent_keeps lent_lends
    (plain false) 0#usize ([], 0) false _ (Nat.zero_le _) rfl ⟨0#i64⟩
  cases Library.ok_inj (size.symm.trans ran)
  replace run := cast (ite_eq_left some_) (run.2 serves_bare)
  -- `build` has no such answer.
  obtain ⟨answer, _, _, ran, -, told, -⟩ := meets.build (quiet (bareCaps 1500#usize)) lent _ lent_keeps _
    (noHeap_grows _) (plain false) ([], 0) () false _ rfl ⟨0#i64⟩
  cases (Prod.mk.inj (Library.ok_inj (ran.symm.trans run))).1
  exact told

theorem sizeFirst_refuted (size : calls.tryMemoryBytes few = ok (.Ok needed)) (some_ : 0#usize < needed) :
    ¬ NewNetworkMeets sizeFirst := by
  intro meets
  obtain ⟨_, _, told, -⟩ := meets.buildIn (quiet (bareCaps 60#usize)) lent _ _ lent_keeps lent_lends
    (plain false) 0#usize ([], 0) false _ (Nat.zero_le _) rfl ⟨0#i64⟩
  have some_ : 0 < needed.val := some_
  simpa [sizeFirst, size, plain, some_] using told serves_no_short

#print axioms lent_keeps
#print axioms lent_lends
#print axioms oneShort_refuted
#print axioms oneOver_refuted
#print axioms skipsSize_refuted
#print axioms sizeFirst_refuted

end NetAccept
