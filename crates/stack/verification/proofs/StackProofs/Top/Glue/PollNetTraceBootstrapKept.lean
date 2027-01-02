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

/-- An entry that waits keeps its datagram and its place. -/
theorem KeepsBootstraps.waits (i : Usize) (k : Nat) (wait : UdpLookup) :
    KeepsBootstraps fun e => if e.slot = i ∧ e.pos = k then e.withWait wait else e where
  was e t' is_ := by
    split at is_ <;> cases e <;> cases is_ <;> exact ⟨_, rfl, rfl, .inl rfl⟩
  place e := by split <;> simp

/-- So does one whose lookup failed. -/
theorem KeepsBootstraps.failLookup (token : U128) : KeepsBootstraps (·.failLookup token) where
  was e t' is_ := by cases e <;> cases is_; exact ⟨_, rfl, rfl, .inl rfl⟩
  place e := by simp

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

/-- A datagram left index `k` of the row `slot`. -/
theorem UdpLedgerKept.left {accepted : List PublicUdpOrdinalEntry} {id k : Nat} {entry : PublicUdpOrdinalEntry}
    {slot : Usize} (at_ : accepted[id]? = some entry) (place : InQueueOrder accepted → entry.place slot = some k) :
    UdpLedgerKept accepted (publicUdpLedgerLeft accepted slot k id entry) := by
  refine ⟨by simp [publicUdpLedgerLeft], fun j entry' t' _ here is_ => ?_, fun order => order.left at_ (place order)⟩
  by_cases eq : id = j
  · subst eq
    rw [publicUdpLedgerLeft, List.getElem?_set_self (by simpa using (List.getElem?_eq_some_iff.mp at_).1)] at here
    obtain rfl := Option.some.inj here
    cases is_
  · rw [publicUdpLedgerLeft, List.getElem?_set_ne eq, List.getElem?_map] at here
    obtain ⟨old, read, rfl⟩ := Option.map_eq_some_iff.mp here
    rw [PublicUdpOrdinalEntry.closeUp_source] at is_
    obtain ⟨e, was, made⟩ := Option.map_eq_some_iff.mp is_
    unfold PublicSourceEntry.onRow at made
    cases e <;> split at made <;> cases made <;> exact ⟨old, _, read, was, rfl, .inl rfl⟩

/-- One number is another entry at the same place, and none from 0.0.0.0. -/
theorem UdpLedgerKept.set (accepted : List PublicUdpOrdinalEntry) {id : Nat} {was entry : PublicUdpOrdinalEntry}
    (at_ : accepted[id]? = some was) (place : ∀ slot, entry.place slot = was.place slot)
    (none_ : ∀ t, entry.sourceEntry ≠ some (.bootstrap t)) : UdpLedgerKept accepted (accepted.set id entry) := by
  have inside := (List.getElem?_eq_some_iff.mp at_).1
  refine ⟨by simp, fun j entry' t' _ read is_ => ?_, fun order => order.of_same (by simp) fun j old new read read' slot => ?_⟩
  · by_cases eq : id = j
    · subst eq
      rw [List.getElem?_set_self inside] at read
      obtain rfl := Option.some.inj read
      exact (none_ t' is_).elim
    · rw [List.getElem?_set_ne eq] at read
      exact ⟨entry', t', read, is_, rfl, .inl rfl⟩
  · by_cases eq : id = j
    · subst eq
      rw [List.getElem?_set_self inside] at read'
      obtain rfl := Option.some.inj read'
      obtain rfl := Option.some.inj (at_.symm.trans read)
      exact place slot
    · rw [List.getElem?_set_ne eq, read] at read'
      exact Option.some.inj read' ▸ rfl

/-- An event of a call of the program on UDP: the call, or its answer. The socket table asks for reports by
itself, and it takes the queues of a place that a socket left, where places get theirs at an open. -/
def UdpUserEvent {UM UE U P Rows Addr : Type} (udp : sockets.UdpMemory UM UE U P Rows Addr) : PublicUdpHistoryItem → Prop
  | .above (.call (.inl (.inr (.refit _ size)))) => ¬ (udp.AT_OPEN = ok true ∧ size.octets = 0)
  | .up (.answer (.inl (.inr (.refitted done)))) => done = false
  | .above (.call (.inl (.inr _))) | .up (.answer (.inl (.inr _))) => False
  | .above (.call _) | .up (.answer _) => True
  | _ => False

/-- What UDP hands up by itself is no answer to a call. -/
theorem udpRecord_not_user {UM UE U P Rows Addr : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (report : UdpLayerSim.Ab) : ¬ UdpUserEvent udp (PublicUdpHistoryItem.layerEvent (.up (.record report))) := fun h => h

/-- The item is not a call that gives the permission to send from 0.0.0.0. -/
def NoPermitItem : PublicUdpHistoryItem → Prop
  | .above (.call (.inl (.inl (.PermitBootstrap _, _)))) => False
  | _ => True

/-- Nor is it one that ends the permission of a port. -/
def NoEndItem : PublicUdpHistoryItem → Prop
  | .above (.call (.inl (.inl (.EndBootstrap _, _)))) | .above (.call (.inl (.inl (.Close _, _)))) => False
  | _ => True

end StackGlue.Poll
