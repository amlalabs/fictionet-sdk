import FictionetLayerIp.Groups.id4_Tuple
import FictionetLayerIp.Groups.id4_EMPTY
import FictionetLayerIp.Groups.id4_Entry
import FictionetLayerIp.Groups.id4_Entry_deadline
import FictionetLayerIp.Groups.id4_Identifications
import FictionetLayerIp.Groups.id4_Identifications_slot_loop
import FictionetLayerIp.Groups.id4_Identifications_take
import FictionetLayerIp.Groups.id4_Identifications_wait
import FictionetLayerIp.Groups.id4_Tuple_bucket
import FictionetLayerIp.Groups.id4_Tuple_matches
import IpLayer.Effect.Constants

/-! The active IPv4 identification sequences read from the native table. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerId4

/-- The tuple that scopes an identification sequence. -/
def key (tuple : id4.Tuple) : Nat × Nat × Nat :=
  (tuple.source.val, tuple.destination.val, tuple.protocol.val)

private def matchesKey (k : Nat × Nat × Nat) (row : id4.Entry) : Bool :=
  decide (row.issued.val ≠ 0 ∧ key row.tuple = k)

/-- The occupied tuple's hold time (its last send time plus how long it is held) and
number of issued identifications. -/
def windows (table : id4.Identifications) : (Nat × Nat × Nat) → Option (Nat × Nat) :=
  fun k => (table.entries.val.find? (matchesKey k)).map fun row =>
    (row.last_at.val + row.hold_for.val, row.issued.val)

/-- No occupied tuple occurs twice, and each sequence fits into sixteen bits
with zero accounting for the last issued identification. -/
structure Valid (table : id4.Identifications) : Prop where
  bounded : ∀ row ∈ table.entries.val, row.issued.val ≤ 65536
  unique : ∀ (i j : Nat) (a b : id4.Entry), table.entries.val[i]? = some a → table.entries.val[j]? = some b →
    a.issued.val ≠ 0 → b.issued.val ≠ 0 → key a.tuple = key b.tuple → i = j

/-- Occupied rows were issued at or before the clock, each held for at most half the
clock range: every lifetime is (`Ip::build` and `Ip::set_reassembly_timeout_ms` refuse a
longer timeout), and a row is held for its last lifetime or what remained of its hold. -/
structure TableAt (table : id4.Identifications) (clock : Nat) : Prop where
  rows : ∀ row ∈ table.entries.val, row.issued.val ≠ 0 →
    row.last_at.val ≤ clock ∧ row.hold_for.val ≤ U64.max / 2

theorem TableAt.advance {table : id4.Identifications} {clock next : Nat}
    (h : TableAt table clock) (le : clock ≤ next) : TableAt table next := by
  refine ⟨?_⟩
  intro row member occupied
  obtain ⟨last, held⟩ := h.rows row member occupied
  exact ⟨Nat.le_trans last le, held⟩

theorem TableAt.new (clock : Nat) : TableAt ⟨Array.repeat 64#usize id4.EMPTY⟩ clock := by
  refine ⟨?_⟩
  intro row member occupied
  simp only [Array.repeat_val, List.mem_replicate] at member
  exact False.elim (occupied (by rw [member.2]; simp [id4.EMPTY]))

theorem valid_of_empty (table : id4.Identifications)
    (empty : ∀ row ∈ table.entries.val, row.issued.val = 0) : Valid table := by
  refine ⟨fun row member => by rw [empty row member]; decide, ?_⟩
  intro i _ a _ atSlot _ occupied _ _
  exact absurd (empty a (List.mem_of_getElem? atSlot)) occupied

/-- The Rust table starts with every sequence empty. -/
theorem valid_new :
    Valid ⟨Array.repeat 64#usize id4.EMPTY⟩ := by
  apply valid_of_empty
  intro row member
  simp only [Array.repeat_val, List.mem_replicate] at member
  rw [member.2]
  simp [id4.EMPTY]

/-- An occupied slot gives the abstract read at its key. -/
theorem window_at {table : id4.Identifications} (valid : Valid table)
    {i : Nat} {row : id4.Entry} (atSlot : table.entries.val[i]? = some row)
    (occupied : row.issued.val ≠ 0) :
    windows table (key row.tuple) = some (row.last_at.val + row.hold_for.val, row.issued.val) := by
  unfold windows
  cases found : table.entries.val.find? (matchesKey (key row.tuple)) with
  | none =>
    have hit : matchesKey (key row.tuple) row = true := by simp [matchesKey, occupied]
    exact False.elim ((List.find?_eq_none.mp found) row (List.mem_of_getElem? atSlot) hit)
  | some other =>
    have ⟨otherOccupied, sameKey⟩ : other.issued.val ≠ 0 ∧ key other.tuple = key row.tuple := by
      simpa [matchesKey] using List.find?_some found
    obtain ⟨j, hj, selected⟩ := List.mem_iff_getElem.mp (List.mem_of_find?_eq_some found)
    have atOther : table.entries.val[j]? = some other :=
      List.getElem?_eq_some_iff.mpr ⟨hj, selected⟩
    have index := valid.unique i j row other atSlot atOther occupied otherOccupied sameKey.symm
    subst j
    rw [atSlot] at atOther
    obtain rfl := Option.some.inj atOther
    rfl

/-- An abstract occupied window comes from a concrete slot. -/
theorem slot_of_window {table : id4.Identifications} {k : Nat × Nat × Nat} {held count : Nat}
    (read : windows table k = some (held, count)) :
    ∃ (i : Nat) (row : id4.Entry), table.entries.val[i]? = some row ∧ row.issued.val ≠ 0 ∧
      key row.tuple = k ∧ row.last_at.val + row.hold_for.val = held ∧ row.issued.val = count := by
  unfold windows at read
  cases found : table.entries.val.find? (matchesKey k) with
  | none => simp [found] at read
  | some row =>
    obtain ⟨i, hi, selected⟩ := List.mem_iff_getElem.mp (List.mem_of_find?_eq_some found)
    have atSlot : table.entries.val[i]? = some row :=
      List.getElem?_eq_some_iff.mpr ⟨hi, selected⟩
    have ⟨occupied, sameKey⟩ : row.issued.val ≠ 0 ∧ key row.tuple = k := by
      simpa [matchesKey] using List.find?_some found
    simp only [found, Option.map_some, Option.some.injEq, Prod.mk.injEq] at read
    exact ⟨i, row, atSlot, occupied, sameKey, read.1, read.2⟩

/-- The selected replacement keeps every different index's row. -/
theorem set_other (table : id4.Identifications) {index : Usize} {i : Nat}
    (row : id4.Entry) (other : i ≠ index.val) :
    (table.entries.set index row).val[i]? = table.entries.val[i]? := by
  rw [Array.set_val_eq, List.getElem?_set_ne (Ne.symm other)]

/-- Writing one fresh row keeps the table valid if it is the only occupied
row for its key. -/
theorem valid_set {table : id4.Identifications} (valid : Valid table)
    (index : Usize) (row : id4.Entry) (bounded : row.issued.val ≤ 65536)
    (different : ∀ i other, i ≠ index.val → table.entries.val[i]? = some other →
      other.issued.val ≠ 0 → key other.tuple ≠ key row.tuple) :
    Valid { table with entries := table.entries.set index row } := by
  constructor
  · intro item member
    obtain ⟨i, hi, selected⟩ := List.mem_iff_getElem.mp member
    have atItem : (table.entries.set index row).val[i]? = some item :=
      List.getElem?_eq_some_iff.mpr ⟨hi, selected⟩
    by_cases eq : i = index.val
    · subst i
      have inBounds : index.val < table.entries.val.length := by
        simpa [Array.set_val_eq] using hi
      rw [Array.set_val_eq, List.getElem?_set_self inBounds] at atItem
      obtain rfl := Option.some.inj atItem
      exact bounded
    · rw [set_other table row eq] at atItem
      exact valid.bounded item (List.mem_of_getElem? atItem)
  · intro i j a b atA atB occupiedA occupiedB tag
    change (table.entries.set index row).val[i]? = some a at atA
    change (table.entries.set index row).val[j]? = some b at atB
    by_cases ai : i = index.val <;> by_cases bj : j = index.val
    · exact ai.trans bj.symm
    · subst i
      have inBounds : index.val < table.entries.val.length := by
        obtain ⟨inBounds, _⟩ := List.getElem?_eq_some_iff.mp atA
        simpa [Array.set_val_eq] using inBounds
      rw [Array.set_val_eq, List.getElem?_set_self inBounds] at atA
      rw [set_other table row bj] at atB
      obtain rfl := Option.some.inj atA
      exact False.elim ((different j b bj atB occupiedB) tag.symm)
    · subst j
      have inBounds : index.val < table.entries.val.length := by
        obtain ⟨inBounds, _⟩ := List.getElem?_eq_some_iff.mp atB
        simpa [Array.set_val_eq] using inBounds
      rw [set_other table row ai] at atA
      rw [Array.set_val_eq, List.getElem?_set_self inBounds] at atB
      obtain rfl := Option.some.inj atB
      exact False.elim ((different i a ai atA occupiedA) tag)
    · rw [set_other table row ai] at atA
      rw [set_other table row bj] at atB
      exact valid.unique i j a b atA atB occupiedA occupiedB tag

/-- A slot is safe for an issue if it continues the only sequence for the
tuple, or can be reused after all earlier datagrams in that slot expired. -/
structure Selected (table : id4.Identifications) (tuple : id4.Tuple)
    (now : U64) (index : Usize) (row : id4.Entry) : Prop where
  read : table.entries.val[index.val]? = some row
  other : ∀ i other, i ≠ index.val → table.entries.val[i]? = some other →
    other.issued.val ≠ 0 → key other.tuple ≠ key tuple
  available :
    (row.issued.val ≠ 0 ∧ key row.tuple = key tuple ∧ row.issued.val < 65536) ∨
      row.issued.val = 0 ∨ row.last_at.val + row.hold_for.val ≤ now.val

/-- A successful non-atomic reservation refines the abstract history rule.
The model distinguishes time expiry from an unchanged live generation, and
requires live windows for every other tuple to be preserved. The tuple's window is
held for at least `lifetime` from `now`, and at least as long as before. -/
structure Issue (before after : id4.Identifications) (tuple : id4.Tuple)
    (now lifetime : U64) (id : U16) (issued : Nat) : Prop where
  valid : Valid after
  positive : 0 < issued
  bounded : issued ≤ 65536
  identification : id.bv = BitVec.ofNat 16 issued
  written : ∃ held, windows after (key tuple) = some (held, issued) ∧
    now.val + lifetime.val ≤ held ∧
    ∀ was count, windows before (key tuple) = some (was, count) → now.val < was →
      min was U64.max ≤ held
  increment : ∀ held count, windows before (key tuple) = some (held, count) →
    now.val < held → issued = count + 1
  other : ∀ k held count, k ≠ key tuple → windows before k = some (held, count) →
    now.val < held → windows after k = some (held, count)
  tableAt : TableAt before now.val → TableAt after now.val

/-- The concrete one-slot write satisfies the RFC history update. The new row is held for
`hold`: at least `lifetime`, and to at least the end of the row's own hold when it
continues a live generation. -/
theorem issue_of_selected {table : id4.Identifications} (valid : Valid table)
    {tuple : id4.Tuple} {now lifetime hold : U64} {index : Usize} {old : id4.Entry}
    (slot : Selected table tuple now index old)
    (timed : TableAt table now.val)
    (least : lifetime.val ≤ hold.val) (half : hold.val ≤ U64.max / 2)
    (keeps : old.issued.val ≠ 0 → key old.tuple = key tuple →
      now.val < old.last_at.val + old.hold_for.val →
      min (old.last_at.val + old.hold_for.val) U64.max ≤ now.val + hold.val)
    (count : U32) (id : U16)
    (count_eq : count.val = if key old.tuple = key tuple ∧ now.val < old.last_at.val + old.hold_for.val
      then old.issued.val + 1 else 1)
    (id_eq : id.bv = BitVec.ofNat 16 count.val) :
    Issue table { table with entries := table.entries.set index ⟨now, hold, tuple, count⟩ }
      tuple now lifetime id count.val := by
  let newRow : id4.Entry := ⟨now, hold, tuple, count⟩
  let next := { table with entries := table.entries.set index newRow }
  have positive : 0 < count.val := by
    rw [count_eq]
    split <;> omega
  have bounded : count.val ≤ 65536 := by
    rw [count_eq]
    split
    · rename_i live
      rcases slot.available with ⟨_, _, room⟩ | empty | aged
      · omega
      · omega
      · omega
    · decide
  have nv : Valid next := valid_set valid index newRow bounded slot.other
  have inside : index.val < table.entries.val.length := (List.getElem?_eq_some_iff.mp slot.read).choose
  have newIn : next.entries.val[index.val]? = some newRow := by
    simp only [next, Array.set_val_eq, List.getElem?_set_self inside]
  have nextTimed : TableAt next now.val := by
    refine ⟨?_⟩
    intro row member occupied
    obtain ⟨i, hi, item⟩ := List.mem_iff_getElem.mp member
    have atRow : next.entries.val[i]? = some row := List.getElem?_eq_some_iff.mpr ⟨hi, item⟩
    by_cases sameIndex : i = index.val
    · rw [sameIndex, newIn] at atRow
      obtain rfl := Option.some.inj atRow
      exact ⟨Nat.le_refl _, half⟩
    · have beforeRow : table.entries.val[i]? = some row := by
        change (table.entries.set index newRow).val[i]? = some row at atRow
        rwa [set_other table newRow sameIndex] at atRow
      exact timed.rows row (List.mem_of_getElem? beforeRow) occupied
  -- A live window of the tuple is the selected row.
  have selectedRow {held previous : Nat} (found : windows table (key tuple) = some (held, previous)) :
      old.issued.val ≠ 0 ∧ key old.tuple = key tuple ∧
        old.last_at.val + old.hold_for.val = held ∧ old.issued.val = previous := by
    obtain ⟨i, row, atRow, occupied, sameKey, heldEq, countEq⟩ := slot_of_window found
    have sameIndex : i = index.val := by
      by_contra distinct
      exact slot.other i row distinct atRow occupied sameKey
    rw [sameIndex, slot.read] at atRow
    obtain rfl := Option.some.inj atRow
    exact ⟨occupied, sameKey, heldEq, countEq⟩
  refine ⟨nv, positive, bounded, id_eq,
    ⟨now.val + hold.val, window_at nv newIn (Nat.ne_of_gt positive), by omega, ?_⟩,
    ?_, ?_, fun _ => nextTimed⟩
  · intro was previous found live
    obtain ⟨occupied, sameKey, heldEq, _⟩ := selectedRow found
    rw [← heldEq]
    exact keeps occupied sameKey (by omega)
  · intro held previous found live
    obtain ⟨_, sameKey, heldEq, countEq⟩ := selectedRow found
    have young : now.val < old.last_at.val + old.hold_for.val := by omega
    simp [count_eq, sameKey, countEq, young]
  · intro k held previous different found live
    obtain ⟨i, row, atRow, occupied, atKey, heldEq, countEq⟩ := slot_of_window found
    have otherIndex : i ≠ index.val := by
      intro sameIndex
      rw [sameIndex, slot.read] at atRow
      obtain rfl := Option.some.inj atRow
      rcases slot.available with ⟨_, sameKey, _⟩ | empty | aged
      · exact different (atKey.symm.trans sameKey)
      · exact occupied empty
      · omega
    have afterRow : next.entries.val[i]? = some row := by
      rw [show next.entries = table.entries.set index newRow from rfl,
        set_other table newRow otherIndex]
      exact atRow
    rw [← atKey]
    simpa [heldEq, countEq] using window_at nv afterRow occupied

private def visited (start probe : Nat) : Nat := (start + probe) % 64

private theorem visited_all (start : Nat) (hstart : start < 64) (i : Nat) (hi : i < 64) :
    ∃ j < 64, visited start j = i := by
  unfold visited
  by_cases h : start ≤ i
  · exact ⟨i - start, by omega, by omega⟩
  · exact ⟨64 + i - start, by omega, by omega⟩

private def OnProbe (table : id4.Identifications) (start probe : Nat) (row : id4.Entry) : Prop :=
  table.entries.val[visited start probe]? = some row

private def Hit (tuple : id4.Tuple) (row : id4.Entry) : Prop :=
  row.issued.val ≠ 0 ∧ key row.tuple = key tuple

private def Reusable (now : U64) (row : id4.Entry) : Prop :=
  row.issued.val = 0 ∨ row.last_at.val + row.hold_for.val ≤ now.val

private instance (now : U64) (row : id4.Entry) : Decidable (Reusable now row) :=
  inferInstanceAs (Decidable (_ ∨ _))

private theorem deadline_le {now last lifetime : U64} (safe : now.val < UScalar.max .U64) :
    core.num.U64.saturating_add last lifetime ≤ now ↔ last.val + lifetime.val ≤ now.val := by
  change (core.num.U64.saturating_add last lifetime).val ≤ now.val ↔ _
  rw [core.num.U64.saturating_add_val_eq]
  omega

private theorem scalar_eq {ty : UScalarTy} (a b : UScalar ty) :
    a = b ↔ a.val = b.val :=
  ⟨congrArg UScalar.val, UScalar.eq_of_val_eq⟩

private theorem tuple_matches (a b : id4.Tuple) :
    id4.Tuple.matches a b = ok (decide (key a = key b)) := by
  unfold id4.Tuple.matches
  simp only [key, Prod.mk.injEq]
  simp [Bool.and_assoc, scalar_eq]

private def rowDeadline (row : id4.Entry) : U64 :=
  core.num.U64.saturating_add row.last_at row.hold_for

private inductive Scan (table : id4.Identifications) (tuple : id4.Tuple)
    (now : U64) (start : Nat) : core.result.Result Usize U64 → Prop where
  | hit {checked : Nat} {index : Usize} {row : id4.Entry} :
    checked < 64 → OnProbe table start checked row → index.val = visited start checked →
    (∀ j < checked, ∀ prior, OnProbe table start j prior → ¬ Hit tuple prior) →
    Hit tuple row → (row.issued.val < 65536 ∨ Reusable now row) →
    Scan table tuple now start (.Ok index)
  | free {checked : Nat} {index : Usize} {row : id4.Entry} :
    checked < 64 → OnProbe table start checked row → index.val = visited start checked →
    (∀ j < 64, ∀ prior, OnProbe table start j prior → ¬ Hit tuple prior) →
    Reusable now row → Scan table tuple now start (.Ok index)
  | hit_wait {checked : Nat} {row : id4.Entry} :
    checked < 64 → OnProbe table start checked row →
    (∀ j < checked, ∀ prior, OnProbe table start j prior → ¬ Hit tuple prior) →
    Hit tuple row → ¬ (row.issued.val < 65536 ∨ Reusable now row) →
    Scan table tuple now start (.Err (core.num.U64.saturating_add row.last_at row.hold_for))
  | full {wake : U64} :
    (∀ j < 64, ∀ prior, OnProbe table start j prior → ¬ Hit tuple prior) →
    (∀ j < 64, ∀ prior, OnProbe table start j prior → ¬ Reusable now prior) →
    (∀ j < 64, ∀ prior, OnProbe table start j prior → wake.val ≤ (rowDeadline prior).val) →
    Scan table tuple now start (.Err wake)

private structure Seen (table : id4.Identifications) (tuple : id4.Tuple)
    (now : U64) (start probe available : Nat) (wake : U64) : Prop where
  no_hit : ∀ j < probe, ∀ prior, OnProbe table start j prior → ¬ Hit tuple prior
  no_free : available = 64 →
    ∀ j < probe, ∀ prior, OnProbe table start j prior → ¬ Reusable now prior
  free : available ≠ 64 →
    ∃ j < probe, ∃ row, OnProbe table start j row ∧
      available = visited start j ∧ Reusable now row
  wake_bound : ∀ j < probe, ∀ prior, OnProbe table start j prior →
    wake.val ≤ (rowDeadline prior).val

private theorem Seen.next {table : id4.Identifications} {tuple : id4.Tuple}
    {now wake : U64} {start probe available : Nat} {row : id4.Entry}
    (seen : Seen table tuple now start probe available wake)
    (read : OnProbe table start probe row) (noHit : ¬ Hit tuple row) :
    Seen table tuple now start (probe + 1)
      (if Reusable now row ∧ available = 64 then visited start probe else available)
      (if rowDeadline row < wake then rowDeadline row else wake) := by
  have indexBound : visited start probe < 64 := Nat.mod_lt _ (by decide)
  constructor
  · intro j hj old atJ
    by_cases here : j = probe
    · subst j
      rw [OnProbe, read] at atJ
      obtain rfl := Option.some.inj atJ
      exact noHit
    · exact seen.no_hit j (by omega) old atJ
  · intro hNone j hj old atJ
    by_cases here : j = probe
    · subst j
      rw [OnProbe, read] at atJ
      obtain rfl := Option.some.inj atJ
      intro eligible
      simp [eligible] at hNone
      split at hNone <;> omega
    · have previous : available = 64 := by
        split at hNone <;> omega
      exact seen.no_free previous j (by omega) old atJ
  · intro hSome
    by_cases put : Reusable now row ∧ available = 64
    · refine ⟨probe, by omega, row, read, by simp [put], put.1⟩
    · have previous : available ≠ 64 := by simpa [put] using hSome
      obtain ⟨j, hj, old, atJ, indexEq, alsoFree⟩ := seen.free previous
      exact ⟨j, by omega, old, atJ, by simpa [put] using indexEq, alsoFree⟩
  · intro j hj old atJ
    by_cases here : j = probe
    · subst j
      rw [OnProbe, read] at atJ
      obtain rfl := Option.some.inj atJ
      split <;> scalar_tac
    · have earlier := seen.wake_bound j (by omega) old atJ
      split <;> scalar_tac

private theorem ok_of_spec {A : Type} {result : Result A} {P : A → Prop}
    (spec : result ⦃ P ⦄) : ∃ a, result = ok a ∧ P a := by
  cases result <;> simp_all

private theorem scan_loop (table : id4.Identifications) (tuple : id4.Tuple)
    (now : U64) (safe : now.val < UScalar.max .U64)
    (start : Usize) (startLt : start.val < 64) (probe available : Usize) (wake : U64)
    (probeLe : probe.val ≤ 64)
    (seen : Seen table tuple now start.val probe.val available.val wake) :
    ∃ r, id4.Identifications.slot_loop table tuple now start probe available wake =
      ok r ∧ Scan table tuple now start.val r := by
  generalize hfuel : 64 - probe.val = fuel
  induction fuel using Nat.strong_induction_on generalizing probe available wake with
  | h fuel ih =>
    by_cases remaining : probe.val < 64
    · have remaining' : probe < id4.SLOTS := by rw [IpEffect.id4_SLOTS_eq]; exact remaining
      obtain ⟨sum, sumCall, sumVal⟩ := ok_of_spec (UScalar.add_spec (x := start) (y := probe) (by scalar_tac))
      have slotsNe : id4.SLOTS.val ≠ 0 := by rw [IpEffect.id4_SLOTS_eq]; decide
      obtain ⟨index, indexCall, indexVal⟩ := ok_of_spec (UScalar.rem_spec sum (y := id4.SLOTS) slotsNe)
      have indexEq : index.val = visited start.val probe.val := by
        have slotsVal : id4.SLOTS.val = 64 := by rw [IpEffect.id4_SLOTS_eq]; rfl
        simpa only [visited, slotsVal, sumVal] using indexVal
      have indexLt : index.val < table.entries.length := by
        change index.val < table.entries.val.length
        rw [Array.length_eq, indexEq]
        exact Nat.mod_lt _ (by decide)
      obtain ⟨row, rowCall, rowVal⟩ := ok_of_spec (Array.index_usize_spec table.entries index indexLt)
      have read : OnProbe table start.val probe.val row := by
        rw [OnProbe, ← indexEq]
        exact List.getElem?_eq_some_iff.mpr ⟨indexLt, rowVal.symm⟩
      let deadline := core.num.U64.saturating_add row.last_at row.hold_for
      have deadlineCall : id4.Entry.deadline row = ok deadline := rfl
      have aged : deadline ≤ now ↔ row.last_at.val + row.hold_for.val ≤ now.val := deadline_le safe
      have empty : row.issued = 0#u32 ↔ row.issued.val = 0 := scalar_eq _ _
      have noCandidate : available = id4.SLOTS ↔ available.val = 64 := by
        rw [IpEffect.id4_SLOTS_eq]
        exact scalar_eq _ _
      by_cases hit : Hit tuple row
      · have active : row.issued ≠ 0#u32 := fun zero => hit.1 (empty.mp zero)
        have pos : row.issued.val ≠ 0 := hit.1
        have same : key row.tuple = key tuple := hit.2
        by_cases room : row.issued.val < 65536
        · refine ⟨.Ok index, ?_, .hit remaining read indexEq seen.no_hit hit (.inl room)⟩
          rw [id4.Identifications.slot_loop.eq_def]
          simp [remaining', sumCall, indexCall, rowCall, deadlineCall, pos, tuple_matches, same, IpEffect.id4_IDS_eq, room]
        · have noRoom : ¬ row.issued < 65536#u32 := room
          have noRoomVal : ¬ row.issued.val < 65536 := room
          by_cases elapsed : deadline ≤ now
          · refine ⟨.Ok index, ?_, .hit remaining read indexEq seen.no_hit hit (.inr (.inr (aged.mp elapsed)))⟩
            rw [id4.Identifications.slot_loop.eq_def]
            have agedVal : deadline.val ≤ now.val := elapsed
            simp [remaining', sumCall, indexCall, rowCall, deadlineCall, pos, tuple_matches,
              same, IpEffect.id4_IDS_eq, noRoomVal, agedVal]
          · have blocked : ¬ (row.issued.val < 65536 ∨ Reusable now row) := by
              intro openSlot
              rcases openSlot with hr | he | expiry
              · exact room hr
              · exact hit.1 he
              · exact elapsed (aged.mpr expiry)
            refine ⟨.Err deadline, ?_, .hit_wait remaining read seen.no_hit hit blocked⟩
            rw [id4.Identifications.slot_loop.eq_def]
            have stillLive : ¬ deadline.val ≤ now.val := elapsed
            simp [remaining', sumCall, indexCall, rowCall, deadlineCall, pos, tuple_matches,
              same, IpEffect.id4_IDS_eq, noRoomVal, stillLive]
      · let pick := if Reusable now row ∧ available.val = 64 then index else available
        let earlier := if deadline < wake then deadline else wake
        have pickVal : pick.val =
            if Reusable now row ∧ available.val = 64
            then visited start.val probe.val else available.val := by
          unfold pick
          split <;> simp_all
        have pickCall :
            (if row.issued = 0#u32 then
              if available = id4.SLOTS then ok index else ok available
            else if now ≥ deadline then
              if available = id4.SLOTS then ok index else ok available
            else ok available) = ok pick := by
          by_cases zero : row.issued = 0#u32
          · rw [ite_eq_left zero]
            have reusable : Reusable now row := .inl (empty.mp zero)
            by_cases vacant : available = id4.SLOTS
            · rw [ite_eq_left vacant, show pick = index from ite_eq_left ⟨reusable, noCandidate.mp vacant⟩]
            · rw [ite_eq_right vacant, show pick = available from ite_eq_right (fun h => vacant (noCandidate.mpr h.2))]
          · rw [ite_eq_right zero]
            by_cases elapsed : deadline ≤ now
            · rw [ite_eq_left elapsed]
              have reusable : Reusable now row := .inr (aged.mp elapsed)
              by_cases vacant : available = id4.SLOTS
              · rw [ite_eq_left vacant, show pick = index from ite_eq_left ⟨reusable, noCandidate.mp vacant⟩]
              · rw [ite_eq_right vacant, show pick = available from ite_eq_right (fun h => vacant (noCandidate.mpr h.2))]
            · rw [ite_eq_right elapsed]
              exact congrArg ok (Eq.symm (show pick = available from ite_eq_right (by
                intro h
                rcases h.1 with isEmpty | expiry
                · exact zero (empty.mpr isEmpty)
                · exact elapsed (aged.mpr expiry))))
        have wakeCall : (if deadline < wake then ok deadline else ok wake) = ok earlier := by
          unfold earlier
          split <;> rfl
        obtain ⟨next, nextCall, nextVal⟩ := ok_of_spec
          (UScalar.add_spec (x := probe) (y := 1#usize) (by scalar_tac))
        have next' : next.val = probe.val + 1 := nextVal
        have nextLe : next.val ≤ 64 := by omega
        have nextSeen : Seen table tuple now start.val next.val pick.val earlier := by
          rw [next', pickVal]
          exact seen.next read hit
        obtain ⟨r, run, exactScan⟩ := ih (64 - next.val) (by omega)
          next pick earlier nextLe nextSeen rfl
        refine ⟨r, ?_, exactScan⟩
        rw [id4.Identifications.slot_loop.eq_def]
        simp only [remaining', ↓reduceIte, sumCall, indexCall, rowCall, deadlineCall, bind_ok,
          tuple_matches]
        by_cases inactive : row.issued = 0#u32
        · simp only [inactive, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          simp only [inactive, ↓reduceIte] at pickCall
          rw [pickCall, bind_ok, wakeCall, bind_ok, nextCall, bind_ok, run]
        · have different : key row.tuple ≠ key tuple :=
            fun same => hit ⟨fun e => inactive (empty.mpr e), same⟩
          simp only [bne_iff_ne, inactive, ↓reduceIte, different, decide_false, Bool.false_eq_true]
          simp only [inactive, ↓reduceIte] at pickCall
          rw [pickCall, bind_ok, wakeCall, bind_ok, nextCall, bind_ok, run]
          simp
    · have done : probe.val = 64 := by omega
      have done' : ¬ probe < id4.SLOTS := by rw [IpEffect.id4_SLOTS_eq]; exact remaining
      by_cases no : available.val = 64
      · have no' : available = id4.SLOTS := UScalar.eq_of_val_eq (by rw [IpEffect.id4_SLOTS_eq]; exact no)
        refine ⟨.Err wake, ?_, .full (done ▸ seen.no_hit) (done ▸ seen.no_free no) (done ▸ seen.wake_bound)⟩
        rw [id4.Identifications.slot_loop.eq_def]
        simp [done', no']
      · have no' : available ≠ id4.SLOTS := fun eq => no (by rw [eq, IpEffect.id4_SLOTS_eq]; rfl)
        obtain ⟨j, jLt, row, atRow, index, free⟩ := seen.free no
        refine ⟨.Ok available, ?_, .free (by omega) atRow index (done ▸ seen.no_hit) free⟩
        rw [id4.Identifications.slot_loop.eq_def]
        simp [done', no']

private theorem bucket (tuple : id4.Tuple) :
    ∃ start, id4.Tuple.bucket tuple = ok start ∧ start.val < 64 := by
  apply ok_of_spec
  unfold id4.Tuple.bucket
  simp only [lift, bind_ok]
  step as ⟨r, hr⟩
  · rw [IpEffect.id4_SLOTS_eq]
    decide
  · rw [hr, IpEffect.id4_SLOTS_eq]
    exact Nat.mod_lt _ (by decide)

private theorem scan_at (table : id4.Identifications) (tuple : id4.Tuple)
    (now : U64) (safe : now.val < UScalar.max .U64)
    {start : Usize} (call : id4.Tuple.bucket tuple = ok start) (startLt : start.val < 64) :
    ∃ r, id4.Identifications.slot table tuple now = ok r ∧
      Scan table tuple now start.val r := by
  have seen : Seen table tuple now start.val (0#usize : Usize).val id4.SLOTS.val core.num.U64.MAX := by
    constructor
    · intro j less
      have impossible : j < 0 := less
      omega
    · intro _ j less
      have impossible : j < 0 := less
      omega
    · intro unequal
      exact False.elim (unequal (by rw [IpEffect.id4_SLOTS_eq]; rfl))
    · intro j less
      have impossible : j < 0 := less
      omega
  obtain ⟨r, finish, exactScan⟩ := scan_loop table tuple now safe start startLt
    0#usize id4.SLOTS core.num.U64.MAX (by decide) seen
  exact ⟨r, by simp [id4.Identifications.slot, call, finish], exactScan⟩

private theorem scan_selected {table : id4.Identifications} (valid : Valid table)
    {tuple : id4.Tuple} {now : U64} {start : Nat} (startLt : start < 64) {index : Usize}
    (scan : Scan table tuple now start (.Ok index)) :
    ∃ row, Selected table tuple now index row := by
  cases scan with
  | @hit checked _ row checkedLt read indexEq _ hit available =>
    have atIndex : table.entries.val[index.val]? = some row := by rwa [indexEq]
    refine ⟨row, atIndex, ?_, ?_⟩
    · intro j other different atOther occupied tag
      exact different (valid.unique j index.val other row atOther atIndex occupied hit.1 (tag.trans hit.2.symm))
    · rcases available with room | free
      · exact .inl ⟨hit.1, hit.2, room⟩
      · exact .inr free
  | @free checked _ row checkedLt read indexEq noHits available =>
    refine ⟨row, by rwa [indexEq], ?_, .inr available⟩
    intro j other _ atOther occupied tag
    have jLt : j < 64 := by
      have bound := (List.getElem?_eq_some_iff.mp atOther).choose
      rw [Array.length_eq] at bound
      exact bound
    obtain ⟨n, nLt, atN⟩ := visited_all start startLt j jLt
    exact noHits n nLt other (by rwa [OnProbe, atN]) ⟨occupied, tag⟩

private theorem reusable_later {old now : U64} {row : id4.Entry}
    (monotone : old.val ≤ now.val) (was : Reusable old row) :
    Reusable now row :=
  was.imp_right (fun aged => Nat.le_trans aged monotone)

private theorem scan_keeps_admission {table : id4.Identifications} {tuple : id4.Tuple}
    {old now : U64} (monotone : old.val ≤ now.val) {start : Nat} {index : Usize} {wake : U64}
    (admitted : Scan table tuple old start (.Ok index))
    (blocked : Scan table tuple now start (.Err wake)) : False := by
  cases admitted with
  | @hit first _ row firstLt atFirst _ noFirst hitFirst ready =>
    cases blocked with
    | @hit_wait second other secondLt atSecond noSecond hitSecond unavailable =>
      by_cases eq : first = second
      · subst second
        unfold OnProbe at atFirst atSecond
        rw [atFirst] at atSecond
        obtain rfl := Option.some.inj atSecond
        exact unavailable (ready.imp_right (reusable_later monotone))
      · by_cases earlier : first < second
        · exact noSecond first earlier row atFirst hitFirst
        · exact noFirst second (by omega) other atSecond hitSecond
    | full noHit _ _ => exact noHit first firstLt row atFirst hitFirst
  | @free first _ row firstLt atFirst _ noHit free =>
    cases blocked with
    | @hit_wait second other secondLt atSecond _ hit _ =>
      exact noHit second secondLt other atSecond hit
    | full _ none _ => exact none first firstLt row atFirst (reusable_later monotone free)

/-- Admission is a total query, including when all slots are occupied. -/
theorem wait_total (table : id4.Identifications) (tuple : id4.Tuple)
    (now : U64) (safe : now.val < UScalar.max .U64) :
    ∃ o, id4.Identifications.wait table tuple now = ok o := by
  obtain ⟨start, call, startLt⟩ := bucket tuple
  obtain ⟨r, run, _⟩ := scan_at table tuple now safe call startLt
  cases r with
  | Ok => exact ⟨none, by simp [id4.Identifications.wait, run]⟩
  | Err deadline => exact ⟨some deadline, by simp [id4.Identifications.wait, run]⟩

/-- A freshly built host can allocate the first Identification for every tuple. -/
theorem wait_new (tuple : id4.Tuple) :
    id4.Identifications.wait ⟨Array.repeat 64#usize id4.EMPTY⟩ tuple 0#u64 = ok none := by
  let table : id4.Identifications := ⟨Array.repeat 64#usize id4.EMPTY⟩
  obtain ⟨start, call, startLt⟩ := bucket tuple
  obtain ⟨r, run, scan⟩ := scan_at table tuple 0#u64 (by scalar_tac) call startLt
  have empty {j : Nat} {row : id4.Entry} (read : OnProbe table start.val j row) :
      row.issued.val = 0 := by
    have member := List.mem_of_getElem? read
    simp only [table, Array.repeat_val, List.mem_replicate] at member
    rw [member.2]
    simp [id4.EMPTY]
  change id4.Identifications.wait table tuple 0#u64 = ok none
  cases r with
  | Ok => simp [id4.Identifications.wait, run]
  | Err =>
    cases scan with
    | hit_wait _ read _ occupied _ => exact False.elim (occupied.1 (empty read))
    | full _ none _ =>
      have index : visited start.val 0 < table.entries.val.length := by
        rw [Array.length_eq]
        exact Nat.mod_lt _ (by decide)
      let row := table.entries.val[visited start.val 0]'index
      have read : OnProbe table start.val 0 row := List.getElem?_eq_some_iff.mpr ⟨index, rfl⟩
      exact False.elim (none 0 (by decide) row read (.inl (empty read)))

/-- A deferred request wakes no later than half the clock range after the current host
time, the longest any row is held. -/
theorem wait_bound (table : id4.Identifications) (tuple : id4.Tuple)
    (now : U64) (safe : now.val < UScalar.max .U64)
    (timed : TableAt table now.val) {deadline : U64}
    (blocked : id4.Identifications.wait table tuple now = ok (some deadline)) :
    deadline.val ≤ now.val + U64.max / 2 := by
  obtain ⟨start, call, startLt⟩ := bucket tuple
  obtain ⟨r, run, scan⟩ := scan_at table tuple now safe call startLt
  have rowBound {row : id4.Entry} (member : row ∈ table.entries.val)
      (occupied : row.issued.val ≠ 0) : (rowDeadline row).val ≤ now.val + U64.max / 2 := by
    obtain ⟨ordered, high⟩ := timed.rows row member occupied
    unfold rowDeadline
    rw [core.num.U64.saturating_add_val_eq]
    omega
  cases r with
  | Ok => simp [id4.Identifications.wait, run] at blocked
  | Err wake =>
    have wakeEq : wake = deadline := by simpa [id4.Identifications.wait, run] using blocked
    subst deadline
    cases scan with
    | @hit_wait j row _ read _ occupied _ =>
      exact rowBound (List.mem_of_getElem? read) occupied.1
    | full _ none best =>
      have index : visited start.val 0 < table.entries.val.length := by
        rw [Array.length_eq]
        exact Nat.mod_lt _ (by decide)
      let row := table.entries.val[visited start.val 0]'index
      have read : OnProbe table start.val 0 row := List.getElem?_eq_some_iff.mpr ⟨index, rfl⟩
      have occupied : row.issued.val ≠ 0 := fun empty => none 0 (by decide) row read (.inl empty)
      exact Nat.le_trans (best 0 (by decide) row read) (rowBound (List.mem_of_getElem? read) occupied)

private def remainingAt (now : U64) (row : id4.Entry) : Nat :=
  (core.num.U64.saturating_add row.last_at row.hold_for).val - now.val

private def Continues (now : U64) (tuple : id4.Tuple) (row : id4.Entry) : Prop :=
  row.issued.val ≠ 0 ∧ key row.tuple = key tuple ∧ remainingAt now row ≠ 0

private instance (now : U64) (tuple : id4.Tuple) (row : id4.Entry) :
    Decidable (Continues now tuple row) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

private theorem issued_at {table : id4.Identifications} {tuple : id4.Tuple}
    {now lifetime : U64} {index : Usize} {old : id4.Entry}
    (read : table.entries.val[index.val]? = some old)
    (available :
      (old.issued.val ≠ 0 ∧ key old.tuple = key tuple ∧ old.issued.val < 65536) ∨
       Reusable now old)
    (slotCall : id4.Identifications.slot table tuple now = ok (.Ok index)) :
    ∃ (count : U32) (hold : U64),
      count.val = (if Continues now tuple old then old.issued.val + 1 else 1) ∧
      hold.val = (if Continues now tuple old then max lifetime.val (remainingAt now old) else lifetime.val) ∧
      id4.Identifications.take table tuple now lifetime =
        ok (some (UScalar.cast .U16 count),
          { table with entries := table.entries.set index ⟨now, hold, tuple, count⟩ }) := by
  have inside : index.val < table.entries.val.length := (List.getElem?_eq_some_iff.mp read).choose
  obtain ⟨readRow, readCall, readVal⟩ := ok_of_spec (Array.index_usize_spec table.entries index inside)
  have readEq : readRow = old := readVal.trans ((List.getElem?_eq_some_iff.mp read).choose_spec)
  have readExact : table.entries.index_usize index = ok old := readCall.trans (congrArg ok readEq)
  let deadline := core.num.U64.saturating_add old.last_at old.hold_for
  let remaining := core.num.U64.saturating_sub deadline now
  have remainingEq : remaining.val = remainingAt now old := by
    simp only [remaining, remainingAt, deadline, core.num.U64.saturating_sub, UScalar.saturating_sub,
      UScalar.val, BitVec.toNat_ofNat, Nat.zero_max]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) deadline.bv.isLt)
  let nextStep : Result (U32 × U64) :=
    if Continues now tuple old then do
      let count ← old.issued + 1#u32
      ok (count, if lifetime > remaining then lifetime else remaining)
    else ok (1#u32, lifetime)
  obtain ⟨count, hold, countCall, countVal, holdVal⟩ :
      ∃ (c : U32) (h : U64), nextStep = ok (c, h) ∧
        c.val = (if Continues now tuple old then old.issued.val + 1 else 1) ∧
        h.val = (if Continues now tuple old then max lifetime.val (remainingAt now old) else lifetime.val) := by
    by_cases live : Continues now tuple old
    · have room : old.issued.val < 65536 := by
        rcases available with ⟨_, _, room⟩ | empty | aged
        · exact room
        · exact False.elim (live.1 empty)
        · have limitLe : deadline.val ≤ now.val := by
            simp only [deadline, core.num.U64.saturating_add_val_eq]
            exact Nat.le_trans (Nat.min_le_right _ _) aged
          exact False.elim (live.2.2 (Nat.sub_eq_zero_of_le limitLe))
      obtain ⟨c, call, val⟩ := ok_of_spec (UScalar.add_spec (x := old.issued) (y := 1#u32) (by scalar_tac))
      let h := if lifetime > remaining then lifetime else remaining
      have hval : h.val = max lifetime.val (remainingAt now old) := by
        unfold h
        split
        · rw [← remainingEq, max_eq_left (by scalar_tac)]
        · rw [← remainingEq, max_eq_right (by scalar_tac)]
      exact ⟨c, h, by simp [nextStep, live, call, h], by simpa [live] using val,
        by simpa [live] using hval⟩
    · exact ⟨1#u32, lifetime, by simp [nextStep, live], by simp [live], by simp [live]⟩
  obtain ⟨updated, updateCall, updateVal⟩ := ok_of_spec
    (Array.update_spec table.entries index (⟨now, hold, tuple, count⟩ : id4.Entry) inside)
  refine ⟨count, hold, countVal, holdVal, ?_⟩
  have deadlineCall : id4.Entry.deadline old = ok deadline := rfl
  unfold id4.Identifications.take
  simp only [slotCall, bind_ok, readExact, deadlineCall, lift, tuple_matches, decide_eq_true_eq]
  have nativeStep : (if old.issued != 0#u32 then
      if key old.tuple = key tuple then
        if remaining != 0#u64 then
          (do let holdFor ← if lifetime > remaining then ok lifetime else ok remaining
              let c ← old.issued + 1#u32
              ok (c, holdFor))
        else ok (1#u32, lifetime)
      else ok (1#u32, lifetime)
    else ok (1#u32, lifetime)) = ok (count, hold) := by
    by_cases occupied : old.issued = 0#u32
    · have idle : ¬ Continues now tuple old := fun h => h.1 (congrArg UScalar.val occupied)
      simpa [occupied, nextStep, idle] using countCall
    · by_cases same : key old.tuple = key tuple
      · by_cases noTime : remaining = 0#u64
        · have idle : ¬ Continues now tuple old := fun h =>
            h.2.2 (remainingEq.symm.trans (congrArg UScalar.val noTime))
          simpa [occupied, same, noTime, nextStep, idle] using countCall
        · have active : Continues now tuple old :=
            ⟨fun h => occupied (UScalar.eq_of_val_eq h), same,
              fun h => noTime (UScalar.eq_of_val_eq (remainingEq.trans h))⟩
          by_cases long : lifetime > remaining <;>
            simpa [occupied, same, noTime, nextStep, active, long, bind_tc_ok] using countCall
      · have idle : ¬ Continues now tuple old := not_and_of_not_right _ (not_and_of_not_left _ same)
        simpa [occupied, same, nextStep, idle] using countCall
  change (Std.bind _ fun output => _) = _
  rw [nativeStep, bind_ok]
  change (Std.bind (table.entries.update index ⟨now, hold, tuple, count⟩) fun output => _) = _
  rw [updateCall, bind_ok, updateVal]

private theorem take_ready (table : id4.Identifications) (tuple : id4.Tuple)
    (old now : U64) (oldSafe : old.val < UScalar.max .U64)
    (safe : now.val < UScalar.max .U64) (monotone : old.val ≤ now.val)
    (ready : id4.Identifications.wait table tuple old = ok none) :
    ∃ (start index : Usize), start.val < 64 ∧
      id4.Identifications.slot table tuple now = ok (.Ok index) ∧
      Scan table tuple now start.val (.Ok index) := by
  obtain ⟨start, call, startLt⟩ := bucket tuple
  obtain ⟨early, earlyRun, earlyScan⟩ := scan_at table tuple old oldSafe call startLt
  obtain ⟨late, lateRun, lateScan⟩ := scan_at table tuple now safe call startLt
  cases early with
  | Err => simp [id4.Identifications.wait, earlyRun] at ready
  | Ok i =>
    cases late with
    | Err => exact False.elim (scan_keeps_admission monotone earlyScan lateScan)
    | Ok j => exact ⟨start, j, startLt, lateRun, lateScan⟩

/-- A request admitted at an earlier host time is still admitted at wrap. -/
theorem take_of_wait (table : id4.Identifications) (tuple : id4.Tuple)
    (old now lifetime : U64) (oldSafe : old.val < UScalar.max .U64)
    (safe : now.val < UScalar.max .U64) (monotone : old.val ≤ now.val)
    (ready : id4.Identifications.wait table tuple old = ok none) :
    ∃ id after, id4.Identifications.take table tuple now lifetime = ok (some id, after) := by
  obtain ⟨_, index, _, call, chosen⟩ := take_ready table tuple old now oldSafe safe monotone ready
  cases chosen with
  | @hit _ _ row _ read indexEq _ hit ready =>
    have atIndex : table.entries.val[index.val]? = some row := by rwa [indexEq]
    have available :
        (row.issued.val ≠ 0 ∧ key row.tuple = key tuple ∧ row.issued.val < 65536) ∨
          Reusable now row := ready.imp_left (fun room => ⟨hit.1, hit.2, room⟩)
    obtain ⟨count, _, _, _, run⟩ := issued_at (lifetime := lifetime) atIndex available call
    exact ⟨UScalar.cast .U16 count, _, run⟩
  | @free _ _ row _ read indexEq _ free =>
    have atIndex : table.entries.val[index.val]? = some row := by rwa [indexEq]
    obtain ⟨count, _, _, _, run⟩ := issued_at (lifetime := lifetime) atIndex (.inr free) call
    exact ⟨UScalar.cast .U16 count, _, run⟩

/-- The native reservation satisfies the history update for an admitted send, whatever
lifetimes earlier sends had. -/
theorem take_issued (table : id4.Identifications) (tuple : id4.Tuple)
    (old now lifetime : U64) (oldSafe : old.val < UScalar.max .U64)
    (safe : now.val < UScalar.max .U64) (monotone : old.val ≤ now.val)
    (ready : id4.Identifications.wait table tuple old = ok none) (valid : Valid table)
    (half : lifetime.val ≤ U64.max / 2) (timed : TableAt table old.val) :
    ∃ id after issued, id4.Identifications.take table tuple now lifetime = ok (some id, after) ∧
      Issue table after tuple now lifetime id issued := by
  obtain ⟨_, index, startLt, call, chosen⟩ := take_ready table tuple old now oldSafe safe monotone ready
  obtain ⟨row, rowChosen⟩ := scan_selected valid startLt chosen
  obtain ⟨count, hold, countEq, holdEq, run⟩ :=
    issued_at (lifetime := lifetime) rowChosen.read rowChosen.available call
  have timedNow := timed.advance monotone
  have rowAt := timedNow.rows row (List.mem_of_getElem? rowChosen.read)
  let id := UScalar.cast .U16 count
  have idEq : id.bv = BitVec.ofNat 16 count.val := by
    rw [UScalar.cast_bv_eq]
    rfl
  have remainingLe (occupied : row.issued.val ≠ 0) : remainingAt now row ≤ row.hold_for.val := by
    obtain ⟨ordered, _⟩ := rowAt occupied
    unfold remainingAt
    rw [core.num.U64.saturating_add_val_eq]
    omega
  have live : row.issued.val ≠ 0 →
      (remainingAt now row ≠ 0 ↔ now.val < row.last_at.val + row.hold_for.val) := by
    intro _
    have expired : (core.num.U64.saturating_add row.last_at row.hold_for).val ≤ now.val ↔
        row.last_at.val + row.hold_for.val ≤ now.val := deadline_le safe
    unfold remainingAt
    simp only [ne_eq, Nat.sub_eq_zero_iff_le, expired, Nat.not_le]
  have holdLeast : lifetime.val ≤ hold.val := by
    rw [holdEq]
    split
    · exact le_max_left _ _
    · exact Nat.le_refl _
  have holdHalf : hold.val ≤ U64.max / 2 := by
    rw [holdEq]
    split
    · rename_i continues
      exact max_le half ((remainingLe continues.1).trans (rowAt continues.1).2)
    · exact half
  have keeps : row.issued.val ≠ 0 → key row.tuple = key tuple →
      now.val < row.last_at.val + row.hold_for.val →
      min (row.last_at.val + row.hold_for.val) U64.max ≤ now.val + hold.val := by
    intro occupied sameKey young
    have continues : Continues now tuple row := ⟨occupied, sameKey, (live occupied).mpr young⟩
    have atLeast : remainingAt now row ≤ hold.val := by
      rw [holdEq]
      split
      · exact le_max_right _ _
      · contradiction
    unfold remainingAt at atLeast
    rw [core.num.U64.saturating_add_val_eq, UScalar.max_UScalarTy_U64_eq] at atLeast
    omega
  have countExact : count.val = (if key row.tuple = key tuple ∧ now.val < row.last_at.val + row.hold_for.val
      then row.issued.val + 1 else 1) := by
    by_cases empty : row.issued.val = 0
    · rw [countEq]
      simp [Continues, empty]
    · simpa [Continues, empty, live empty] using countEq
  exact ⟨id, _, count.val, run, issue_of_selected valid rowChosen timedNow holdLeast holdHalf
    keeps count id countExact idEq⟩
