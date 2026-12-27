import StackProofs.Top.Glue.PollUdpQueueOrder

/-! # What a step keeps of the ledger of accepted datagrams

`UdpLedgerKept`: a step puts no datagram from 0.0.0.0 in the ledger at a number it already had, and changes of those there
at most the check, to revoked. And the queues stay in the order of acceptance. `NoPermitItem` says of an item of UDP's log that it is not a call that gives the
permission to send from 0.0.0.0, `UdpUserEvent` that it is a call of the program or its answer. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

structure UdpLedgerKept (before after : List PublicUdpOrdinalEntry) : Prop where
  length : before.length ≤ after.length
  /-- Every queued datagram from 0.0.0.0 in `after` at an earlier number `id` was already queued
  from 0.0.0.0 at that number in `before`, with the same datagram and either the same check or a
  revoked one. -/
  bootstraps : ∀ id entry' t', id < before.length → after[id]? = some entry' → entry'.sourceEntry = some (.bootstrap t') →
    ∃ entry t, before[id]? = some entry ∧ entry.sourceEntry = some (.bootstrap t) ∧
      t'.occ = t.occ ∧ (t'.check = t.check ∨ t'.check = .Revoked)
  order : InQueueOrder before → InQueueOrder after

@[simp] theorem UdpLedgerKept.refl (accepted : List PublicUdpOrdinalEntry) :
    UdpLedgerKept accepted accepted :=
  ⟨Nat.le_refl _, fun _ entry' t' _ at_ is_ => ⟨entry', t', at_, is_, rfl, .inl rfl⟩, id⟩

theorem UdpLedgerKept.trans {a b c : List PublicUdpOrdinalEntry} (ab : UdpLedgerKept a b)
    (bc : UdpLedgerKept b c) : UdpLedgerKept a c := by
  refine ⟨ab.1.trans bc.1, fun id entry' t' inside at_ is_ => ?_, bc.order ∘ ab.order⟩
  obtain ⟨mid, tm, atMid, isMid, occMid, checkMid⟩ := bc.2 id entry' t' (Nat.lt_of_lt_of_le inside ab.1) at_ is_
  obtain ⟨old, to_, atOld, isOld, occOld, checkOld⟩ := ab.2 id mid tm inside atMid isMid
  refine ⟨old, to_, atOld, isOld, occMid.trans occOld, ?_⟩
  rcases checkMid with h | h
  · exact h ▸ checkOld
  · exact .inr h

theorem UdpLedgerKept.born (before : List PublicUdpOrdinalEntry) (s : PublicUdpSend) {pos : Nat}
    {queue : PublicUdpOrdinalPosition} (fifo : queue.fifo = pos)
    (last : pos = (before.filterMap (·.place queue.slot)).length) :
    UdpLedgerKept before (before ++ [publicUdpOrdinalBirth s pos queue]) := by
  refine ⟨by simp, fun id entry' t' inside at_ is_ => ?_, fun order => order.born s fifo last⟩
  rw [List.getElem?_append_left inside] at at_
  exact ⟨entry', t', at_, is_, rfl, .inl rfl⟩

/-- A map of the ledger that makes no datagram one from 0.0.0.0, and moves none. -/
theorem UdpLedgerKept.map (accepted : List PublicUdpOrdinalEntry)
    {f : PublicUdpOrdinalEntry → PublicUdpOrdinalEntry}
    (keeps : ∀ entry t', (f entry).sourceEntry = some (.bootstrap t') →
      ∃ t, entry.sourceEntry = some (.bootstrap t) ∧ t'.occ = t.occ ∧ (t'.check = t.check ∨ t'.check = .Revoked))
    (place : ∀ entry slot, (f entry).place slot = entry.place slot) : UdpLedgerKept accepted (accepted.map f) := by
  refine ⟨by simp, fun id entry' t' _ at_ is_ => ?_, fun order => order.of_same (by simp) fun id old new read read' => by
    rw [List.getElem?_map, read] at read'
    exact Option.some.inj read' ▸ place old⟩
  rw [List.getElem?_map] at at_
  obtain ⟨entry, read, rfl⟩ := Option.map_eq_some_iff.mp at_
  obtain ⟨t, was, kept⟩ := keeps entry t' is_
  exact ⟨entry, t, read, was, kept⟩

/-- `f` makes no queued datagram one from 0.0.0.0, changes of those at most the check, to revoked, and moves none. -/
structure KeepsBootstraps (f : PublicSourceEntry → PublicSourceEntry) : Prop where
  was : ∀ e t', f e = .bootstrap t' → ∃ t, e = .bootstrap t ∧ t'.occ = t.occ ∧ (t'.check = t.check ∨ t'.check = .Revoked)
  place : ∀ e, (f e).slot = e.slot ∧ (f e).pos = e.pos

theorem KeepsBootstraps.onRow {f : PublicSourceEntry → PublicSourceEntry} (keeps : KeepsBootstraps f) (slot : Usize) :
    KeepsBootstraps (.onRow slot f) where
  was e t' is_ := by
    unfold PublicSourceEntry.onRow at is_
    split at is_
    · exact keeps.was e t' is_
    · exact ⟨t', is_, rfl, .inl rfl⟩
  place e := by
    unfold PublicSourceEntry.onRow
    split
    · exact keeps.place e
    · exact ⟨rfl, rfl⟩

theorem KeepsBootstraps.rechecked (s4 : U32) (s6 : U128) (addresses : UdpEffect.AddressLists) :
    KeepsBootstraps (·.rechecked s4 s6 addresses) where
  was e t' is_ := by
    cases e with
    | bootstrap t => cases is_; exact ⟨_, rfl, rfl, .inl rfl⟩
    | wildcard _ | named _ => cases is_
  place e := by cases e <;> exact ⟨rfl, rfl⟩

theorem KeepsBootstraps.same : KeepsBootstraps fun e => e :=
  ⟨fun _ t is_ => ⟨t, is_, rfl, .inl rfl⟩, fun _ => ⟨rfl, rfl⟩⟩

theorem KeepsBootstraps.settled : KeepsBootstraps (·.settled) where
  was e t' is_ := by
    cases e <;> cases is_
    exact ⟨_, rfl, rfl, .inl rfl⟩
  place e := ⟨e.settled_slot, e.settled_pos⟩

/-- One after the other. -/
theorem KeepsBootstraps.comp {f g : PublicSourceEntry → PublicSourceEntry} (first : KeepsBootstraps f)
    (then_ : KeepsBootstraps g) : KeepsBootstraps fun e => g (f e) where
  was e t' is_ := by
    obtain ⟨mid, is_, occ, check⟩ := then_.was _ t' is_
    obtain ⟨t, was, occ₀, check₀⟩ := first.was e mid is_
    exact ⟨t, was, occ.trans occ₀, check.elim (fun same_ => same_ ▸ check₀) .inr⟩
  place e := ⟨(then_.place _).1.trans (first.place e).1, (then_.place _).2.trans (first.place e).2⟩

theorem KeepsBootstraps.mapSource {f : PublicSourceEntry → PublicSourceEntry} (keeps : KeepsBootstraps f)
    (entry : PublicUdpOrdinalEntry) (t' : BootstrapUdpTracked)
    (is_ : (entry.mapSource f).sourceEntry = some (.bootstrap t')) :
    ∃ t, entry.sourceEntry = some (.bootstrap t) ∧ t'.occ = t.occ ∧ (t'.check = t.check ∨ t'.check = .Revoked) := by
  rw [PublicUdpOrdinalEntry.mapSource_source] at is_
  obtain ⟨e, was, made⟩ := Option.map_eq_some_iff.mp is_
  obtain ⟨t, rfl, kept⟩ := keeps.was e t' made
  exact ⟨t, was, kept⟩

theorem KeepsBootstraps.mapSource_place {f : PublicSourceEntry → PublicSourceEntry} (keeps : KeepsBootstraps f)
    (entry : PublicUdpOrdinalEntry) (slot : Usize) : (entry.mapSource f).place slot = entry.place slot := by
  obtain ⟨_, _, _ | e | _, _⟩ := entry <;> try rfl
  change (if (f e).slot = slot then some (f e).pos else none) = if e.slot = slot then some e.pos else none
  rw [(keeps.place e).1, (keeps.place e).2]

theorem UdpLedgerKept.mapSource (accepted : List PublicUdpOrdinalEntry)
    {f : PublicSourceEntry → PublicSourceEntry} (keeps : KeepsBootstraps f) :
    UdpLedgerKept accepted (accepted.map (PublicUdpOrdinalEntry.mapSource f)) :=
  .map accepted keeps.mapSource keeps.mapSource_place

theorem UdpLedgerKept.clearReportOwed (accepted : List PublicUdpOrdinalEntry) :
    UdpLedgerKept accepted (accepted.map fun e => { e with reportOwed := none }) :=
  .map accepted (fun _ t' is_ => ⟨t', is_, rfl, .inl rfl⟩) fun _ _ => rfl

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
      · unfold PublicSourceEntry.onRow at left
        cases e <;> split at left <;> cases left <;> exact ⟨_, rfl, rfl, .inl rfl⟩

/-- One number is none from 0.0.0.0 now, and the others are mapped. -/
theorem UdpLedgerKept.of_one {accepted next : List PublicUdpOrdinalEntry} {id : Nat}
    {new : PublicUdpOrdinalEntry} {f : PublicUdpOrdinalEntry → PublicUdpOrdinalEntry}
    (len : next.length = accepted.length) (at_ : next[id]? = some new)
    (none_ : ∀ t, new.sourceEntry ≠ some (.bootstrap t)) (others : ∀ j, j ≠ id → next[j]? = (accepted[j]?).map f)
    (keeps : ∀ entry t', (f entry).sourceEntry = some (.bootstrap t') →
      ∃ t, entry.sourceEntry = some (.bootstrap t) ∧ t'.occ = t.occ ∧ (t'.check = t.check ∨ t'.check = .Revoked))
    (order : InQueueOrder accepted → InQueueOrder next) : UdpLedgerKept accepted next := by
  refine ⟨Nat.le_of_eq len.symm, fun j entry' t' _ here is_ => ?_, order⟩
  by_cases eq : j = id
  · subst eq
    obtain rfl := Option.some.inj (at_.symm.trans here)
    exact (none_ t' is_).elim
  · rw [others j eq] at here
    obtain ⟨old, read, rfl⟩ := Option.map_eq_some_iff.mp here
    obtain ⟨t, was, kept⟩ := keeps old t' is_
    exact ⟨old, t, read, was, kept⟩

/-- The first datagram of the row `slot` left. -/
theorem UdpLedgerKept.of_head_left {accepted next : List PublicUdpOrdinalEntry} {id : Nat}
    {entry : PublicUdpOrdinalEntry} {slot : Usize}
    (len : next.length = accepted.length) (gone : next[id]? = some { entry with queued := none })
    (others : ∀ j, j ≠ id → next[j]? = (accepted[j]?).map (PublicUdpOrdinalEntry.sourceHeadLeft slot))
    (at_ : accepted[id]? = some entry) (first : InQueueOrder accepted → entry.place slot = some 0) :
    UdpLedgerKept accepted next :=
  .of_one len gone (fun _ => nofun) others (fun _ _ => bootstrap_of_headLeft) fun order =>
    order.head_left at_ (first order) gone rfl others

theorem UdpLedgerKept.set_cleared (accepted : List PublicUdpOrdinalEntry) {id : Nat}
    {was entry : PublicUdpOrdinalEntry} (at_ : accepted[id]? = some was) (gone : was.queued = none)
    (cleared : entry.queued = none) : UdpLedgerKept accepted (accepted.set id entry) := by
  refine ⟨by simp, fun j entry' t' _ at_ is_ => ?_, fun order => order.of_same (by simp) fun j old new read read' slot => ?_⟩
  swap
  · rw [List.getElem?_set] at read'
    split at read'
    · next here =>
      subst here
      obtain rfl := Option.some.inj (at_.symm.trans read)
      split at read'
      · obtain rfl := Option.some.inj read'
        unfold PublicUdpOrdinalEntry.place; rw [gone, cleared]
      · cases read'
    · obtain rfl := Option.some.inj (read.symm.trans read'); rfl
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
