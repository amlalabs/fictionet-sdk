import StackProofs.Top.Glue.PollUdpPublicResolvingSourceSyncLookupIndex

/-! # What native calls that send nothing do to a queued entry

Its datagram and its place stay. Only its source check may change, and a changed check is what
the host's sources give (`PublicSourceEntry.Checked`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpQueue

set_option autoImplicit false

namespace StackGlue.Poll

section Entry

variable (s4 : U32) (s6 : U128) (a : UdpEffect.AddressLists) (e : PublicSourceEntry)

/-- The check writes the same phase whether or not a source was chosen. -/
theorem PublicSourceEntry.settled_rechecked : (e.rechecked s4 s6 a).settled = e.rechecked s4 s6 a := by
  cases e with
  | named _ | bootstrap _ => rfl
  | wildcard t =>
    change PublicSourceEntry.wildcard (t.rechecked s4 s6).settled = .wildcard (t.rechecked s4 s6)
    unfold ColdWildcardTracked.rechecked ColdWildcardTracked.settled
    split <;> rfl

theorem PublicSourceEntry.rechecked_settled : e.settled.rechecked s4 s6 a = e.rechecked s4 s6 a := by cases e <;> rfl

private theorem recheckOf_twice (source : addresses.Address) (old check : SourceCheck) :
    recheckOf source (recheckOf source old check) check = recheckOf source old check := by
  cases old <;> cases check <;> cases named : namedSource source <;> simp [recheckOf, named]

/-- A second check at the same sources changes nothing. -/
theorem PublicSourceEntry.rechecked_rechecked :
    (e.rechecked s4 s6 a).rechecked s4 s6 a = e.rechecked s4 s6 a := by
  have named : ∀ t : ExplicitUdpTracked, (t.rechecked s4 s6 a).rechecked s4 s6 a = t.rechecked s4 s6 a := fun t =>
    congrArg (fun check => ({ t with check := check } : ExplicitUdpTracked)) (recheckOf_twice ..)
  cases e with
  | wildcard _ | bootstrap _ => rfl
  | named t => exact congrArg PublicSourceEntry.named (named t)

theorem PublicSourceEntry.at_settled (p : Nat) : (e.at_ p).settled = e.settled.at_ p := by cases e <;> rfl

theorem PublicSourceEntry.at_rechecked (p : Nat) : (e.at_ p).rechecked s4 s6 a = (e.rechecked s4 s6 a).at_ p := by
  cases e <;> rfl

/-- `e'` is the queued entry `e` after some calls: as it was, or without the source a `prepare`
had chosen, or with its source checked at the host's sources and addresses. -/
def PublicSourceEntry.Checked (e' : PublicSourceEntry) : Prop :=
  e' = e ∨ e' = e.settled ∨ e' = e.rechecked s4 s6 a

end Entry

variable {s4 : U32} {s6 : U128} {a : UdpEffect.AddressLists}

theorem PublicSourceEntry.Checked.occ {e e' : PublicSourceEntry} (h : e.Checked s4 s6 a e') : e'.occ = e.occ := by
  rcases h with rfl | rfl | rfl <;> simp

theorem PublicSourceEntry.Checked.pos {e e' : PublicSourceEntry} (h : e.Checked s4 s6 a e') : e'.pos = e.pos := by
  rcases h with rfl | rfl | rfl <;> simp

theorem PublicSourceEntry.Checked.slot {e e' : PublicSourceEntry} (h : e.Checked s4 s6 a e') : e'.slot = e.slot :=
  congrArg PublicSourceOccurrence.slot h.occ

theorem PublicSourceEntry.Checked.at_ {e e' : PublicSourceEntry} (h : e.Checked s4 s6 a e') (p : Nat) :
    (e.at_ p).Checked s4 s6 a (e'.at_ p) := by
  rcases h with rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr (.inl (e.at_settled p).symm)
  · exact .inr (.inr (e.at_rechecked s4 s6 a p).symm)

theorem PublicSourceEntry.Checked.trans {e₀ e₁ e₂ : PublicSourceEntry} (first : e₀.Checked s4 s6 a e₁)
    (next : e₁.Checked s4 s6 a e₂) : e₀.Checked s4 s6 a e₂ := by
  rcases first with rfl | rfl | rfl
  · exact next
  · rcases next with rfl | rfl | rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inl e₀.settled_settled)
    · exact .inr (.inr (e₀.rechecked_settled s4 s6 a))
  · rcases next with rfl | rfl | rfl
    · exact .inr (.inr rfl)
    · exact .inr (.inr (e₀.settled_rechecked s4 s6 a))
    · exact .inr (.inr (e₀.rechecked_rechecked s4 s6 a))

/-- The entries `entries` after some calls that took none of them. -/
abbrev PublicSourceAllChecked (s4 : U32) (s6 : U128) (a : UdpEffect.AddressLists)
    (entries entries' : List PublicSourceEntry) : Prop :=
  List.Forall₂ (PublicSourceEntry.Checked s4 s6 a) entries entries'

theorem PublicSourceAllChecked.refl (entries : List PublicSourceEntry) : PublicSourceAllChecked s4 s6 a entries entries :=
  List.forall₂_same.mpr fun _ _ => .inl rfl

theorem PublicSourceAllChecked.trans {xs ys zs : List PublicSourceEntry} (first : PublicSourceAllChecked s4 s6 a xs ys)
    (next : PublicSourceAllChecked s4 s6 a ys zs) : PublicSourceAllChecked s4 s6 a xs zs := by
  induction first generalizing zs with
  | nil => cases next; exact .nil
  | cons one _ ih => cases next with | cons two rest => exact .cons (one.trans two) (ih rest)

/-- Each entry changed by `g`. -/
theorem PublicSourceAllChecked.map {xs ys : List PublicSourceEntry} (first : PublicSourceAllChecked s4 s6 a xs ys)
    (g : PublicSourceEntry → PublicSourceEntry) (one : ∀ e : PublicSourceEntry, e.Checked s4 s6 a (g e)) :
    PublicSourceAllChecked s4 s6 a xs (ys.map g) :=
  first.trans (List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun e _ => one e))

/-- Then entries left the front of some rows. -/
theorem PublicSourceAllChecked.afterDrops {xs ys : List PublicSourceEntry}
    (checked : PublicSourceAllChecked s4 s6 a xs ys) (gone : Usize → Nat) :
    PublicSourceAllChecked s4 s6 a (publicSourceAfterDrops gone xs) (publicSourceAfterDrops gone ys) := by
  unfold publicSourceAfterDrops
  induction checked with
  | nil => exact .nil
  | @cons e e' _ _ one _ ih =>
    rw [List.filterMap_cons, List.filterMap_cons, one.pos, one.slot]
    by_cases gone_ : e.pos < gone e.slot
    · simp only [gone_, ↓reduceIte]; exact ih
    · simp only [gone_, ↓reduceIte]; exact .cons (one.at_ _) ih

/-- The entries keep their datagrams and places. -/
theorem PublicSourceAllChecked.places {xs ys : List PublicSourceEntry} (checked : PublicSourceAllChecked s4 s6 a xs ys) :
    ys.map (fun e => (e.occ, e.pos)) = xs.map fun e => (e.occ, e.pos) := by
  induction checked with
  | nil => rfl
  | cons one _ ih => rw [List.map_cons, List.map_cons, one.occ, one.pos, ih]

/-- Each entry is still there, checked. -/
theorem PublicSourceAllChecked.mem {xs ys : List PublicSourceEntry} (checked : PublicSourceAllChecked s4 s6 a xs ys)
    {e : PublicSourceEntry} (queued : e ∈ xs) : ∃ e' ∈ ys, e.Checked s4 s6 a e' := by
  induction checked with
  | nil => cases queued
  | cons one _ ih =>
    rcases List.mem_cons.mp queued with rfl | later
    · exact ⟨_, List.mem_cons_self, one⟩
    · obtain ⟨e', here, same_⟩ := ih later
      exact ⟨e', List.mem_cons_of_mem _ here, same_⟩

end StackGlue.Poll
