import FictionetCore
import AddressesRoutes

/-! # Shared definitions for the route and address proofs

How a value of the translated `core/src/routes.rs` stands for a value of the
`AddressesRoutes` spec, and the one law the proofs assume of a `Source`.

A translated address is a `u32` or `u128` whose bit vector is the spec's.
A translated prefix stores its length as a byte; the spec's lengths are at
most 128, so every spec prefix has one. `specPrefix` reads a translated
prefix back, and `Valid` says its length is at most its family's width, which
holds of every prefix the code builds (`Prefix::new` refuses longer ones) and
of every prefix made from a spec prefix.

A list the code reads is any `Source`. `Lawful inst view` says each pull of
`inst` returns the first item of `view` and leaves the rest. Every loop over a
source is proved for every lawful source, so its theorem holds for whatever
source a caller passes. `listSource f` is the source over a Lean list that
yields `f` of each item; the final theorem reads the spec's lists through it.
-/

open Aeneas Aeneas.Std Result ControlFlow WP
open fictionet_core

namespace RoutesBasic

/-! ## Addresses -/

/-- The spec's address for a translated one. -/
def specAddr : routes.Address → AddressesRoutes.Address
  | .V4 a => .v4 a.bv
  | .V6 a => .v6 a.bv

/-- The translated address for a spec one. -/
def codeAddr : AddressesRoutes.Address → routes.Address
  | .v4 b => .V4 ⟨b⟩
  | .v6 b => .V6 ⟨b⟩

@[simp] theorem specAddr_codeAddr (a : AddressesRoutes.Address) : specAddr (codeAddr a) = a := by
  cases a <;> rfl

@[simp] theorem codeAddr_specAddr (a : routes.Address) : codeAddr (specAddr a) = a := by
  cases a <;> rfl

/-- The width of a translated address's family. -/
def codeWidth : routes.Address → Nat
  | .V4 _ => 32
  | .V6 _ => 128

@[simp] theorem specAddr_width (a : routes.Address) : (specAddr a).width = codeWidth a := by
  cases a <;> rfl

/-! ## Prefixes -/

/-- A translated prefix whose length is at most its family's width. -/
def Valid (p : routes.Prefix) : Prop := p.length.val ≤ codeWidth p.address

/-- The translated prefix for a spec one: the same address and length. -/
def codePrefix (p : AddressesRoutes.Prefix) : routes.Prefix :=
  { address := codeAddr p.address, length := ⟨BitVec.ofNat 8 p.length.val⟩ }

/-- The spec prefix a translated one stands for. Lengths past the width,
which no valid prefix has, are read as the width. -/
def specPrefix (p : routes.Prefix) : AddressesRoutes.Prefix :=
  ⟨specAddr p.address, ⟨min p.length.val (specAddr p.address).width, by omega⟩⟩

theorem width_le (a : AddressesRoutes.Address) : a.width ≤ 128 := by
  cases a <;> simp [AddressesRoutes.Address.width]

@[simp] theorem codePrefix_length (p : AddressesRoutes.Prefix) :
    (codePrefix p).length.val = p.length.val := by
  have h1 := p.length.isLt
  have h2 := width_le p.address
  show (BitVec.ofNat 8 p.length.val).toNat = p.length.val
  rw [BitVec.toNat_ofNat]
  omega

@[simp] theorem codePrefix_address (p : AddressesRoutes.Prefix) :
    (codePrefix p).address = codeAddr p.address := rfl

theorem codePrefix_valid (p : AddressesRoutes.Prefix) : Valid (codePrefix p) := by
  have h1 := p.length.isLt
  have : codeWidth (codeAddr p.address) = p.address.width := by
    rw [← specAddr_width, specAddr_codeAddr]
  simp only [Valid, codePrefix_length, codePrefix_address, this]
  omega

/-- Two spec prefixes with the same address and length are equal. -/
theorem prefix_ext {p q : AddressesRoutes.Prefix} (ha : p.address = q.address)
    (hl : p.length.val = q.length.val) : p = q := by
  obtain ⟨a, l⟩ := p
  obtain ⟨b, m⟩ := q
  simp only at ha
  subst ha
  simp only at hl
  rw [Fin.ext hl]

@[simp] theorem specPrefix_codePrefix (p : AddressesRoutes.Prefix) :
    specPrefix (codePrefix p) = p := by
  have h1 := p.length.isLt
  apply prefix_ext
  · simp [specPrefix]
  · simp only [specPrefix, codePrefix_length, codePrefix_address, specAddr_codeAddr]
    omega

theorem specPrefix_length (p : routes.Prefix) (h : Valid p) :
    (specPrefix p).length.val = p.length.val := by
  simp only [specPrefix, specAddr_width]
  simp only [Valid] at h
  omega

@[simp] theorem specPrefix_address (p : routes.Prefix) :
    (specPrefix p).address = specAddr p.address := rfl

theorem codePrefix_specPrefix (p : routes.Prefix) (h : Valid p) :
    codePrefix (specPrefix p) = p := by
  obtain ⟨a, ⟨l⟩⟩ := p
  have hl := specPrefix_length ⟨a, ⟨l⟩⟩ h
  simp only [codePrefix, specPrefix_address, codeAddr_specAddr, routes.Prefix.mk.injEq, true_and]
  apply UScalar.eq_of_val_eq
  have hb : (⟨l⟩ : U8).val < 256 := by scalar_tac
  show (BitVec.ofNat 8 (specPrefix ⟨a, ⟨l⟩⟩).length.val).toNat = _
  rw [BitVec.toNat_ofNat, hl]
  exact Nat.mod_eq_of_lt hb

/-! ## Routes -/

/-- The spec action a translated one stands for. -/
def specAction {α : Type} : routes.Action α → AddressesRoutes.Action α
  | .Forward t => .forward t
  | .Discard => .discard

/-- The translated action for a spec one. -/
def codeAction {α : Type} : AddressesRoutes.Action α → routes.Action α
  | .forward t => .Forward t
  | .discard => .Discard

@[simp] theorem specAction_codeAction {α : Type} (a : AddressesRoutes.Action α) :
    specAction (codeAction a) = a := by cases a <;> rfl

/-- The spec route a translated one stands for. -/
def specRoute {α : Type} (r : routes.Route α) : AddressesRoutes.Route α :=
  ⟨specPrefix r.prefix, specAction r.action⟩

/-- The translated route for a spec one. -/
def codeRoute {α : Type} (r : AddressesRoutes.Route α) : routes.Route α :=
  { «prefix» := codePrefix r.destinationPrefix, action := codeAction r.action }

@[simp] theorem specRoute_codeRoute {α : Type} (r : AddressesRoutes.Route α) :
    specRoute (codeRoute r) = r := by
  simp [specRoute, codeRoute]

/-- A translated route whose prefix is valid. -/
def RouteValid {α : Type} (r : routes.Route α) : Prop := Valid r.prefix

theorem codeRoute_valid {α : Type} (r : AddressesRoutes.Route α) : RouteValid (codeRoute r) :=
  codePrefix_valid _

/-! ## Sources -/

/-- `inst` pulls the items of `view s` one at a time, first item first. -/
def Lawful {S T : Type} (inst : Source S T) (view : S → List T) : Prop :=
  ∀ s, ∃ s', inst.next s = ok ((view s).head?, s') ∧ view s' = (view s).tail

/-- The source over a Lean list that yields `f` of each item. -/
def listSource {α β : Type} (f : α → β) : Source (List α) β where
  next l := ok (l.head?.map f, l.tail)
  ready := Source.ready.default β
  skip := Source.skip.default β

theorem listSource_lawful {α β : Type} (f : α → β) : Lawful (listSource f) (List.map f) := by
  intro l
  refine ⟨l.tail, ?_, ?_⟩
  · simp [listSource, List.head?_map]
  · simp [List.map_tail]

/-- Copying a value is the value itself. -/
abbrev copy (α : Type) : core.marker.Copy α := Aeneas.Std.BuiltinCopy α

/-- A program that returns only `v` returns `v`. -/
theorem eq_ok_of_spec {α : Type} {m : Result α} {v : α} (h : m ⦃ r => r = v ⦄) : m = ok v := by
  cases m <;> simp_all

/-- A program that meets a specification returns a value that meets it. -/
theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

/-- A loop whose body finishes returns what the body returned. -/
theorem loop_done {α β : Type} {body : α → Result (ControlFlow α β)} {x : α} {y : β}
    (h : body x = ok (.done y)) : loop body x = ok y := by
  rw [loop]; simp [h]

/-- A loop whose body continues runs again from the body's state. -/
theorem loop_cont {α β : Type} {body : α → Result (ControlFlow α β)} {x x' : α}
    (h : body x = ok (.cont x')) : loop body x = loop body x' := by
  rw [loop]; simp [h]

/-- A translated result as the spec's `Except Unit`: any failure is `error ()`. -/
def toExcept {α : Type} (r : Result α) : Except Unit α :=
  match r.match with
  | .ok v => Except.ok v
  | _ => .error ()

@[simp] theorem toExcept_ok {α : Type} (v : α) : toExcept (Result.ok v) = Except.ok v := by
  simp [toExcept]

/-- A natural number as a `usize`: the largest `usize` when it does not fit. -/
def usizeOf (n : Nat) : Usize := UScalar.ofNatCore (min n Usize.max) (by
  have h : Usize.max < 2 ^ UScalarTy.Usize.numBits := by
    simp only [Usize.max, Usize.numBits, UScalarTy.numBits]; have := Nat.one_le_two_pow (n := System.Platform.numBits); omega
  omega)

theorem usizeOf_val (n : Nat) : (usizeOf n).val = min n Usize.max :=
  UScalar.ofNatCore_val_eq _

/-- Two scalars are equal when their values are. -/
theorem scalar_eq_iff {ty : UScalarTy} (x y : UScalar ty) : x = y ↔ x.val = y.val :=
  ⟨fun h => h ▸ rfl, UScalar.eq_of_val_eq⟩

/-- One step of a lawful source: nothing when the view is empty, else its
first item and a source whose view is the rest. -/
theorem lawful_next {S T : Type} {inst : Source S T} {view : S → List T}
    (h : Lawful inst view) (s : S) :
    (view s = [] ∧ ∃ s', inst.next s = ok (none, s')) ∨
    (∃ x xs s', view s = x :: xs ∧ inst.next s = ok (some x, s') ∧ view s' = xs) := by
  obtain ⟨s', hn, ht⟩ := h s
  cases hv : view s with
  | nil => exact Or.inl ⟨rfl, s', by simpa [hv] using hn⟩
  | cons x xs => exact Or.inr ⟨x, xs, s', rfl, by simpa [hv] using hn, by simpa [hv] using ht⟩

end RoutesBasic
