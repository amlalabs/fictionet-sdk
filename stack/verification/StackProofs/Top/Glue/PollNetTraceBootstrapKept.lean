import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinalHead

/-! # What a step keeps of the datagrams queued from 0.0.0.0

`UdpBootstrapsKept`: a step puts none in the ledger at a number it already had, and changes of those there
at most the check, to revoked. `NoPermitItem` says of an item of UDP's log that it is not a call that gives the
permission to send from 0.0.0.0, `UdpUserEvent` that it is a call of the program or its answer. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

/-- Every queued datagram from 0.0.0.0 in `after` at an earlier number `id` was already queued
from 0.0.0.0 at that number in `before`, with the same datagram and either the same check or a
revoked one. -/
def UdpBootstrapsKept (before after : List PublicUdpOrdinalEntry) : Prop :=
  before.length ≤ after.length ∧
  ∀ id entry' t', id < before.length → after[id]? = some entry' → entry'.sourceEntry = some (.bootstrap t') →
    ∃ entry t, before[id]? = some entry ∧ entry.sourceEntry = some (.bootstrap t) ∧
      t'.occ = t.occ ∧ (t'.check = t.check ∨ t'.check = .Revoked)

@[simp] theorem UdpBootstrapsKept.refl (accepted : List PublicUdpOrdinalEntry) :
    UdpBootstrapsKept accepted accepted :=
  ⟨Nat.le_refl _, fun _ entry' t' _ at_ is_ => ⟨entry', t', at_, is_, rfl, .inl rfl⟩⟩

theorem UdpBootstrapsKept.trans {a b c : List PublicUdpOrdinalEntry} (ab : UdpBootstrapsKept a b)
    (bc : UdpBootstrapsKept b c) : UdpBootstrapsKept a c := by
  refine ⟨ab.1.trans bc.1, fun id entry' t' inside at_ is_ => ?_⟩
  obtain ⟨mid, tm, atMid, isMid, occMid, checkMid⟩ := bc.2 id entry' t' (Nat.lt_of_lt_of_le inside ab.1) at_ is_
  obtain ⟨old, to_, atOld, isOld, occOld, checkOld⟩ := ab.2 id mid tm inside atMid isMid
  refine ⟨old, to_, atOld, isOld, occMid.trans occOld, ?_⟩
  rcases checkMid with h | h
  · exact h ▸ checkOld
  · exact .inr h

theorem UdpBootstrapsKept.append_right (before more : List PublicUdpOrdinalEntry) :
    UdpBootstrapsKept before (before ++ more) := by
  refine ⟨by simp, fun id entry' t' inside at_ is_ => ?_⟩
  rw [List.getElem?_append_left inside] at at_
  exact ⟨entry', t', at_, is_, rfl, .inl rfl⟩

/-- A map of the ledger that makes no datagram one from 0.0.0.0. -/
theorem UdpBootstrapsKept.map (accepted : List PublicUdpOrdinalEntry)
    {f : PublicUdpOrdinalEntry → PublicUdpOrdinalEntry}
    (keeps : ∀ entry t', (f entry).sourceEntry = some (.bootstrap t') →
      ∃ t, entry.sourceEntry = some (.bootstrap t) ∧ t'.occ = t.occ ∧ (t'.check = t.check ∨ t'.check = .Revoked)) :
    UdpBootstrapsKept accepted (accepted.map f) := by
  refine ⟨by simp, fun id entry' t' _ at_ is_ => ?_⟩
  rw [List.getElem?_map] at at_
  obtain ⟨entry, read, rfl⟩ := Option.map_eq_some_iff.mp at_
  obtain ⟨t, was, kept⟩ := keeps entry t' is_
  exact ⟨entry, t, read, was, kept⟩

/-- `f` makes no queued datagram one from 0.0.0.0, and changes of those at most the check, to revoked. -/
def KeepsBootstraps (f : PublicSourceEntry → PublicSourceEntry) : Prop :=
  ∀ e t', f e = .bootstrap t' → ∃ t, e = .bootstrap t ∧ t'.occ = t.occ ∧ (t'.check = t.check ∨ t'.check = .Revoked)

theorem KeepsBootstraps.onRow {f : PublicSourceEntry → PublicSourceEntry} (keeps : KeepsBootstraps f) (slot : Usize) :
    KeepsBootstraps (.onRow slot f) := fun e t' is_ => by
  unfold PublicSourceEntry.onRow at is_
  split at is_
  · exact keeps e t' is_
  · exact ⟨t', is_, rfl, .inl rfl⟩

theorem KeepsBootstraps.rechecked (s4 : U32) (s6 : U128) (addresses : UdpEffect.AddressLists) :
    KeepsBootstraps (·.rechecked s4 s6 addresses) := fun e t' is_ => by
  cases e with
  | bootstrap t => cases is_; exact ⟨_, rfl, rfl, .inl rfl⟩
  | wildcard _ | named _ => cases is_

theorem KeepsBootstraps.same : KeepsBootstraps fun e => e := fun _ t is_ => ⟨t, is_, rfl, .inl rfl⟩

theorem KeepsBootstraps.settled : KeepsBootstraps (·.settled) := fun e t' is_ => by
  cases e <;> cases is_
  exact ⟨_, rfl, rfl, .inl rfl⟩

/-- One after the other. -/
theorem KeepsBootstraps.comp {f g : PublicSourceEntry → PublicSourceEntry} (first : KeepsBootstraps f)
    (then_ : KeepsBootstraps g) : KeepsBootstraps fun e => g (f e) := fun e t' is_ => by
  obtain ⟨mid, is_, occ, check⟩ := then_ _ t' is_
  obtain ⟨t, was, occ₀, check₀⟩ := first e mid is_
  exact ⟨t, was, occ.trans occ₀, check.elim (fun same_ => same_ ▸ check₀) .inr⟩

theorem KeepsBootstraps.moved (place : Nat → Nat) : KeepsBootstraps fun e => e.at_ (place e.pos) := fun e t' is_ => by
  cases e <;> cases is_
  exact ⟨_, rfl, rfl, .inl rfl⟩

theorem KeepsBootstraps.mapSource {f : PublicSourceEntry → PublicSourceEntry} (keeps : KeepsBootstraps f)
    (entry : PublicUdpOrdinalEntry) (t' : BootstrapUdpTracked)
    (is_ : (entry.mapSource f).sourceEntry = some (.bootstrap t')) :
    ∃ t, entry.sourceEntry = some (.bootstrap t) ∧ t'.occ = t.occ ∧ (t'.check = t.check ∨ t'.check = .Revoked) := by
  rw [PublicUdpOrdinalEntry.mapSource_source] at is_
  obtain ⟨e, was, made⟩ := Option.map_eq_some_iff.mp is_
  obtain ⟨t, rfl, kept⟩ := keeps e t' made
  exact ⟨t, was, kept⟩

theorem UdpBootstrapsKept.mapSource (accepted : List PublicUdpOrdinalEntry)
    {f : PublicSourceEntry → PublicSourceEntry} (keeps : KeepsBootstraps f) :
    UdpBootstrapsKept accepted (accepted.map (PublicUdpOrdinalEntry.mapSource f)) :=
  .map accepted keeps.mapSource

theorem UdpBootstrapsKept.clearReportOwed (accepted : List PublicUdpOrdinalEntry) :
    UdpBootstrapsKept accepted (accepted.map fun e => { e with reportOwed := none }) :=
  .map accepted fun _ t' is_ => ⟨t', is_, rfl, .inl rfl⟩

private theorem bootstrap_of_headLeft {entry : PublicUdpOrdinalEntry} {slot : Usize} {t' : BootstrapUdpTracked}
    (is_ : (entry.sourceHeadLeft slot).sourceEntry = some (.bootstrap t')) :
    ∃ t, entry.sourceEntry = some (.bootstrap t) ∧ t'.occ = t.occ ∧
      (t'.check = t.check ∨ t'.check = .Revoked) := by
  obtain ⟨acc, pos, queued, owed⟩ := entry
  cases queued with
  | none => cases is_
  | some q =>
    cases q with
    | ordinary _ _ _ => cases is_
    | source e =>
      have left : (if e.settled.slot = slot ∧ e.settled.pos = 0 then none
          else some (e.settled.onRow slot fun o => o.at_ (o.pos - 1))) = some (PublicSourceEntry.bootstrap t') := by
        refine Eq.trans ?_ is_
        change _ = (Option.map PublicUdpOrdinalPosition.source (ite _ _ _)).bind
          PublicUdpOrdinalPosition.sourceEntry
        split <;> rfl
      split at left
      · cases left
      · obtain ⟨t, was, kept⟩ := (KeepsBootstraps.moved (· - 1)).onRow slot _ _ (Option.some.inj left)
        cases e <;> cases was
        exact ⟨t, rfl, kept⟩

theorem UdpBootstrapsKept.sourceHeadLeft (accepted : List PublicUdpOrdinalEntry) (slot : Usize) :
    UdpBootstrapsKept accepted (accepted.map (PublicUdpOrdinalEntry.sourceHeadLeft slot)) :=
  .map accepted fun _ _ => bootstrap_of_headLeft

/-- One number is none from 0.0.0.0 now, and the others are mapped. -/
theorem UdpBootstrapsKept.of_one {accepted next : List PublicUdpOrdinalEntry} {id : Nat}
    {new : PublicUdpOrdinalEntry} {f : PublicUdpOrdinalEntry → PublicUdpOrdinalEntry}
    (len : next.length = accepted.length) (at_ : next[id]? = some new)
    (none_ : ∀ t, new.sourceEntry ≠ some (.bootstrap t)) (others : ∀ j, j ≠ id → next[j]? = (accepted[j]?).map f)
    (keeps : ∀ entry t', (f entry).sourceEntry = some (.bootstrap t') →
      ∃ t, entry.sourceEntry = some (.bootstrap t) ∧ t'.occ = t.occ ∧ (t'.check = t.check ∨ t'.check = .Revoked)) :
    UdpBootstrapsKept accepted next := by
  refine ⟨Nat.le_of_eq len.symm, fun j entry' t' _ here is_ => ?_⟩
  by_cases eq : j = id
  · subst eq
    obtain rfl := Option.some.inj (at_.symm.trans here)
    exact (none_ t' is_).elim
  · rw [others j eq] at here
    obtain ⟨old, read, rfl⟩ := Option.map_eq_some_iff.mp here
    obtain ⟨t, was, kept⟩ := keeps old t' is_
    exact ⟨old, t, read, was, kept⟩

theorem UdpBootstrapsKept.of_head_left {accepted next : List PublicUdpOrdinalEntry} {id : Nat}
    {entry : PublicUdpOrdinalEntry} {slot : Usize}
    (len : next.length = accepted.length) (gone : next[id]? = some { entry with queued := none })
    (others : ∀ j, j ≠ id → next[j]? = (accepted[j]?).map (PublicUdpOrdinalEntry.sourceHeadLeft slot)) :
    UdpBootstrapsKept accepted next :=
  .of_one len gone (fun _ => nofun) others fun _ _ => bootstrap_of_headLeft

theorem UdpBootstrapsKept.set_cleared (accepted : List PublicUdpOrdinalEntry) {id : Nat}
    {entry : PublicUdpOrdinalEntry} (cleared : entry.queued = none) :
    UdpBootstrapsKept accepted (accepted.set id entry) := by
  refine ⟨by simp, fun j entry' t' _ at_ is_ => ?_⟩
  by_cases eq : id = j
  · subst eq
    rw [List.getElem?_set_self (by simpa using (List.getElem?_eq_some_iff.mp at_).1)] at at_
    obtain rfl := Option.some.inj at_
    unfold PublicUdpOrdinalEntry.sourceEntry at is_
    rw [cleared] at is_
    cases is_
  · rw [List.getElem?_set_ne eq] at at_
    exact ⟨entry', t', at_, is_, rfl, .inl rfl⟩

/-- An event of a call of the program on UDP: the call, or its answer. -/
def UdpUserEvent : PublicUdpHistoryItem → Prop
  | .above (.call _) | .up (.answer _) => True
  | _ => False

/-- What UDP hands up by itself is no answer to a call. -/
theorem udpRecord_not_user (report : UdpLayerSim.Ab) :
    ¬ UdpUserEvent (PublicUdpHistoryItem.layerEvent (.up (.record report))) := fun h => h

/-- The item is not a call that gives the permission to send from 0.0.0.0. -/
def NoPermitItem : PublicUdpHistoryItem → Prop
  | .above (.call (.inl (.inl (.PermitBootstrap _, _)))) => False
  | _ => True

/-- Nor is it one that ends the permission of a port. -/
def NoEndItem : PublicUdpHistoryItem → Prop
  | .above (.call (.inl (.inl (.EndBootstrap _, _)))) | .above (.call (.inl (.inl (.Close _, _)))) => False
  | _ => True

end StackGlue.Poll
