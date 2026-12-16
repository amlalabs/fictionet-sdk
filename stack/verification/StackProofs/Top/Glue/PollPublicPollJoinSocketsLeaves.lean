import StackProofs.Top.Glue.PollPublicPollJoinUdpLedger

/-! # The numbers when the first datagram of a row leaves its queue

The number at the front of row `slot` loses its place, and every other number of that
row moves one place up. Nothing here says where the number goes: that is
`UdpLedger.move`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

/-- The same place once the datagram before it left row `slot`. -/
def PublicUdpOrdinalPosition.up (slot : Usize) : PublicUdpOrdinalPosition → PublicUdpOrdinalPosition
  | .source e => .source (.onRow slot (fun e => e.at_ (e.pos - 1)) e)
  | .ordinary i pos packet => .ordinary i (if i = slot then pos - 1 else pos) packet
  | .bootstrap i pos => .bootstrap i (if i = slot then pos - 1 else pos)

def PublicUdpOrdinalEntry.up (slot : Usize) (entry : PublicUdpOrdinalEntry) : PublicUdpOrdinalEntry :=
  { entry with queued := entry.queued.map (·.up slot) }

theorem PublicUdpOrdinalEntry.up_stays (slot : Usize) (entry : PublicUdpOrdinalEntry) : entry.Stays (entry.up slot) := by
  refine ⟨rfl, by simp [PublicUdpOrdinalEntry.up], rfl, fun held place now => ?_⟩
  obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp now
  have := held old was
  cases old with
  | source e =>
    change PublicUdpOrdinalPosition.Holds _ (.source (PublicSourceEntry.onRow _ _ _))
    unfold PublicSourceEntry.onRow
    cases e <;> split <;> exact this
  | ordinary | bootstrap => exact this

theorem PublicUdpOrdinalEntry.up_source (slot : Usize) (entry : PublicUdpOrdinalEntry) :
    (entry.up slot).sourceEntry = entry.sourceEntry.map (.onRow slot fun e => e.at_ (e.pos - 1)) := by
  unfold PublicUdpOrdinalEntry.up PublicUdpOrdinalEntry.sourceEntry
  cases entry.queued with
  | none => rfl
  | some place => cases place <;> rfl

theorem PublicUdpOrdinalEntry.up_ordinary (slot : Usize) (entry : PublicUdpOrdinalEntry) :
    (entry.up slot).ordinaryEntry = entry.ordinaryEntry := by
  unfold PublicUdpOrdinalEntry.up PublicUdpOrdinalEntry.ordinaryEntry
  cases entry.queued with
  | none => rfl
  | some place => cases place <;> rfl

/-- The list of numbers once `id`, the first of row `slot`, left: `gone` is its entry now. -/
def publicUdpNumbersLeft (slot : Usize) (id : Nat) (gone : PublicUdpOrdinalEntry)
    (accepted : List PublicUdpOrdinalEntry) : List PublicUdpOrdinalEntry :=
  (accepted.set id gone).map (·.up slot)

/-- The one item a reading shows stands at one place of the list. -/
theorem filterMap_split {α β : Type} (f : α → Option β) {l : List α} {a : List β} {x : β} {b : List β}
    (eq : l.filterMap f = a ++ x :: b) :
    ∃ before y after, l = before ++ y :: after ∧ before.filterMap f = a ∧ f y = some x ∧ after.filterMap f = b := by
  obtain ⟨l₁, l₂, rfl, first, rest⟩ := List.filterMap_eq_append_iff.mp eq
  obtain ⟨skipped, y, after, rfl, none_, here, last⟩ := List.filterMap_eq_cons_iff.mp rest
  refine ⟨l₁ ++ skipped, y, after, by simp, ?_, here, last⟩
  rw [List.filterMap_append, first, List.filterMap_eq_nil_iff.mpr none_, List.append_nil]

/-- Without the entry at the front of row `slot`, the filter of `publicSourceLeft` keeps all. -/
private theorem left_of_split {entries earlier later : List PublicSourceEntry} {e : PublicSourceEntry} {slot : Usize}
    (ordered : entries.Pairwise fun a b => a.slot = b.slot → a.pos < b.pos) (split : entries = earlier ++ e :: later)
    (row : e.slot = slot) (first : e.pos = 0) :
    publicSourceLeft entries slot =
      (earlier ++ later).map (.onRow slot fun e => e.at_ (e.pos - 1)) := by
  subst split
  obtain ⟨_, tail, across⟩ := List.pairwise_append.mp ordered
  have before : ∀ x ∈ earlier, ¬ (x.slot = slot ∧ x.pos = 0) := fun x here ⟨same_, _⟩ => by
    have := across x here e List.mem_cons_self (same_.trans row.symm); omega
  have after : ∀ x ∈ later, ¬ (x.slot = slot ∧ x.pos = 0) := fun x here ⟨same_, zero⟩ => by
    have := (List.pairwise_cons.mp tail).1 x here (row.trans same_.symm); omega
  unfold publicSourceLeft
  rw [List.filter_append, List.filter_cons]
  have keeps : ∀ l : List PublicSourceEntry, (∀ x ∈ l, ¬ (x.slot = slot ∧ x.pos = 0)) →
      l.filter (fun e => !decide (e.slot = slot ∧ e.pos = 0)) = l := fun l none_ =>
    List.filter_eq_self.mpr fun x here => by rw [decide_eq_false (none_ x here)]; rfl
  rw [keeps _ before, keeps _ after]
  simp [row, first]

/-- The first datagram of row `slot` left. It was one of `entries`, or an ordinary one. -/
def PublicSourceFrontLeft (entries : List PublicSourceEntry) (tagged : List (Usize × Udp.Host.PendingSend))
    (slot : Usize) (tagged' : List (Usize × Udp.Host.PendingSend)) : Prop :=
  (∃ e ∈ entries, e.slot = slot ∧ e.pos = 0 ∧ tagged' = tagged) ∨
    publicSourceAt entries slot 0 = false ∧ ∃ earlier packet later,
      tagged = earlier ++ (slot, packet) :: later ∧ tagged' = earlier ++ later

/-- The datagram at the front of row `slot`, a wildcard or one from a named source, or an
ordinary one, has one number. Whatever becomes of it, the others keep theirs. -/
theorem publicUdpNumbers_leave {accepted : List PublicUdpOrdinalEntry} {entries : List PublicSourceEntry}
    {tagged tagged' : List (Usize × Udp.Host.PendingSend)}
    (named : accepted.filterMap PublicUdpOrdinalEntry.sourceEntry = entries)
    (plain : accepted.filterMap PublicUdpOrdinalEntry.ordinaryEntry = tagged)
    (ordered : entries.Pairwise fun a b => a.slot = b.slot → a.pos < b.pos) {slot : Usize}
    (front : PublicSourceFrontLeft entries tagged slot tagged') :
    ∃ id entry place, accepted[id]? = some entry ∧ entry.queued = some place ∧ place.slot = slot ∧
      ∀ gone : PublicUdpOrdinalEntry, gone.queued = none →
        (publicUdpNumbersLeft slot id gone accepted).filterMap PublicUdpOrdinalEntry.sourceEntry =
          publicSourceLeft entries slot ∧
        (publicUdpNumbersLeft slot id gone accepted).filterMap PublicUdpOrdinalEntry.ordinaryEntry = tagged' := by
  -- What the two readings are once one number in the middle is empty.
  have read {before after : List PublicUdpOrdinalEntry} {y gone : PublicUdpOrdinalEntry}
      (split : accepted = before ++ y :: after) (empty : gone.queued = none) :
      (publicUdpNumbersLeft slot before.length gone accepted).filterMap PublicUdpOrdinalEntry.sourceEntry =
        (before.filterMap PublicUdpOrdinalEntry.sourceEntry ++ after.filterMap PublicUdpOrdinalEntry.sourceEntry).map
          (.onRow slot fun e => e.at_ (e.pos - 1)) ∧
      (publicUdpNumbersLeft slot before.length gone accepted).filterMap PublicUdpOrdinalEntry.ordinaryEntry =
        before.filterMap PublicUdpOrdinalEntry.ordinaryEntry ++ after.filterMap PublicUdpOrdinalEntry.ordinaryEntry := by
    have list : publicUdpNumbersLeft slot before.length gone accepted = (before ++ gone :: after).map (·.up slot) := by
      rw [split]; simp [publicUdpNumbersLeft]
    have source (l : List PublicUdpOrdinalEntry) : (l.map (·.up slot)).filterMap PublicUdpOrdinalEntry.sourceEntry =
        (l.filterMap PublicUdpOrdinalEntry.sourceEntry).map (.onRow slot fun e => e.at_ (e.pos - 1)) := by
      rw [List.filterMap_map, List.map_filterMap]
      exact List.filterMap_congr fun x _ => x.up_source slot
    have ordinary (l : List PublicUdpOrdinalEntry) : (l.map (·.up slot)).filterMap PublicUdpOrdinalEntry.ordinaryEntry =
        l.filterMap PublicUdpOrdinalEntry.ordinaryEntry := by
      rw [List.filterMap_map]
      exact List.filterMap_congr fun x _ => x.up_ordinary slot
    have noSource : gone.sourceEntry = none := by unfold PublicUdpOrdinalEntry.sourceEntry; rw [empty]; rfl
    have noPacket : gone.ordinaryEntry = none := by unfold PublicUdpOrdinalEntry.ordinaryEntry; rw [empty]; rfl
    rw [list]
    constructor
    · rw [source, List.filterMap_append, List.filterMap_cons, noSource]
    · rw [ordinary, List.filterMap_append, List.filterMap_cons, noPacket]
  have at_ {before after : List PublicUdpOrdinalEntry} {y : PublicUdpOrdinalEntry}
      (split : accepted = before ++ y :: after) : accepted[before.length]? = some y := by rw [split]; simp
  rcases front with ⟨e, member, row, first, rfl⟩ | ⟨clean, earlier, packet, later, split, rfl⟩
  · obtain ⟨earlier, later, around⟩ := List.append_of_mem member
    obtain ⟨before, y, after, list, one, here, two⟩ := filterMap_split _ (named.trans around)
    have place : y.queued = some (.source e) := by
      unfold PublicUdpOrdinalEntry.sourceEntry at here
      cases eq : y.queued with
      | none => rw [eq] at here; cases here
      | some place => rw [eq] at here; cases place <;> cases here; rfl
    refine ⟨before.length, y, .source e, at_ list, place, row, fun gone empty => ?_⟩
    obtain ⟨sources, ordinary⟩ := read list empty
    refine ⟨?_, ?_⟩
    · rw [sources, one, two, left_of_split ordered around row first]
    · have whole := plain
      rw [list, List.filterMap_append, List.filterMap_cons, show y.ordinaryEntry = none by
        unfold PublicUdpOrdinalEntry.ordinaryEntry; rw [place]; rfl] at whole
      rw [ordinary]; exact whole
  · obtain ⟨before, y, after, list, one, here, two⟩ := filterMap_split _ (plain.trans split)
    obtain ⟨pos, place⟩ : ∃ pos, y.queued = some (.ordinary slot pos packet) := by
      unfold PublicUdpOrdinalEntry.ordinaryEntry at here
      cases eq : y.queued with
      | none => rw [eq] at here; cases here
      | some place =>
        rw [eq] at here
        cases place with
        | ordinary i pos _ => cases here; exact ⟨pos, rfl⟩
        | _ => cases here
    refine ⟨before.length, y, .ordinary slot pos packet, at_ list, place, rfl, fun gone empty => ?_⟩
    obtain ⟨sources, ordinary⟩ := read list empty
    refine ⟨?_, by rw [ordinary, one, two]⟩
    have whole := named
    rw [list, List.filterMap_append, List.filterMap_cons, show y.sourceEntry = none by
      unfold PublicUdpOrdinalEntry.sourceEntry; rw [place]; rfl] at whole
    rw [sources, whole]
    unfold publicSourceLeft
    rw [List.filter_eq_self.mpr fun x here => ?_]
    have none_ : ¬ (x.slot = slot ∧ x.pos = 0) := fun yes => by
      have : publicSourceAt entries slot 0 = true := publicSourceAt_iff.mpr ⟨x, here, yes.1, yes.2⟩
      rw [clean] at this; cases this
    rw [decide_eq_false none_]; rfl

theorem publicUdpNumbersLeft_sends (slot : Usize) {id : Nat} {entry gone : PublicUdpOrdinalEntry}
    {accepted : List PublicUdpOrdinalEntry} (at_ : accepted[id]? = some entry) (same_ : gone.accepted = entry.accepted) :
    (publicUdpNumbersLeft slot id gone accepted).map (·.accepted) = accepted.map (·.accepted) := by
  obtain ⟨inside, read⟩ := List.getElem?_eq_some_iff.mp at_
  unfold publicUdpNumbersLeft
  rw [List.map_map]
  change List.map (fun x : PublicUdpOrdinalEntry => x.accepted) (accepted.set id gone) = _
  rw [List.map_set, same_, ← read]
  refine List.ext_getElem (by simp) fun i _ _ => ?_
  rw [List.getElem_set]
  split
  · subst i; simp
  · rfl

/-- The reports owed, when nothing was owed before. -/
theorem publicUdpNumbersLeft_owed (slot : Usize) {id : Nat} {gone : PublicUdpOrdinalEntry}
    {accepted : List PublicUdpOrdinalEntry} (free : accepted.filterMap (·.reportOwed) = [])
    (none_ : gone.reportOwed = none) : (publicUdpNumbersLeft slot id gone accepted).filterMap (·.reportOwed) = [] := by
  rw [List.filterMap_eq_nil_iff] at free ⊢
  intro x here
  obtain ⟨y, there, rfl⟩ := List.mem_map.mp here
  rcases List.mem_or_eq_of_mem_set there with there | rfl
  · exact free y there
  · exact none_

#print axioms publicUdpNumbers_leave

end StackGlue.Poll
