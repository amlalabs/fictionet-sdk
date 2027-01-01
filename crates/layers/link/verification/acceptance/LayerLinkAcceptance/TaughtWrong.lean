import LayerLinkAcceptance.Start
import RfcFormLinkCalls.Taught

/-! # Links that `TaughtRule` refuses

Each is taught one pair on a new link, at time 0. `deaf` takes nothing, `garbled` takes another hardware address,
`forever` never lets the pair run out, `early` lets it run out after a second, `toAll` takes a pair for a multicast
address, and `flagged` answers that the pair was held. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open Link.Calls

set_option autoImplicit false

namespace LinkTaught

/-- A link's answer to a taught pair. -/
abbrev Learn := LinkMemory.owned.State → U32 → Std.Array U8 6#usize → U64 → Insert → Heard → Result (Bool × LinkMemory.owned.State)

/-- 10.0.0.2. -/
def neighbour : U32 := 0x0a000002#u32

/-- 02:00:00:00:00:02. -/
def neighbourMac : Std.Array U8 6#usize := Std.Array.make 6#usize [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 2#u8]

/-- 02:00:00:00:00:03. -/
def otherMac : Std.Array U8 6#usize := Std.Array.make 6#usize [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 3#u8]

/-- The row of a pair that was updated at 0 and is kept until `until_`. -/
def pairRow (address : U32) (mac : Std.Array U8 6#usize) (until_ : U64) : Neighbour :=
  { kept := .Resolved, address, link := mac, «until» := until_, updated := 0#u64
    changed := 0#u64, confirmed := true, sent := 0#u8, want := .No, asked := .Never, origin := .Peer, failed := NO_NEIGHBOUR.failed }

/-- `s` with that row in its first place. -/
def keeping (s : LinkMemory.owned.State) (address : U32) (mac : Std.Array U8 6#usize) (until_ : U64) : LinkMemory.owned.State :=
  { s with neighbours := s.neighbours.set 0#usize (pairRow address mac until_) }

theorem unused_rows (t k : Nat) : (List.replicate k NO_NEIGHBOUR).filterMap (pairAt t) = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro n mem
  obtain ⟨_, rfl⟩ := List.mem_replicate.mp mem
  simp [pairAt, LinkEffect.no_neighbour_eq]

theorem new_table {s : LinkMemory.owned.State} (start : LinkLayerAcceptance.Started s) (t : Nat) : tableAt s t = [] := by
  rw [tableAt, start.neighbours, unused_rows]

theorem keeping_table {s : LinkMemory.owned.State} (start : LinkLayerAcceptance.Started s) (address : U32) (mac : Std.Array U8 6#usize)
    (until_ : U64) (t : Nat) :
    tableAt (keeping s address mac until_) t = if t < until_.val then [(entryOf address mac, ⟨0, 0, true⟩)] else [] := by
  have rows : LinkMemory.rows (keeping s address mac until_) = pairRow address mac until_ :: List.replicate 7 NO_NEIGHBOUR := by
    show (s.neighbours.set 0#usize _).val = _
    rw [alloc.vec.Vec.set_val_eq]
    exact congrArg (List.set · 0 (pairRow address mac until_)) start.neighbours
  rw [tableAt, rows, List.filterMap_cons, unused_rows]
  by_cases live : t < until_.val <;> simp [pairAt, pairRow, timesOf, live]

/-- What the rule says of a new link that is taught `address` at `neighbourMac` at time 0. -/
theorem on_new_link {learn : Learn} (rule : TaughtRule learn) (address : U32) :
    ∃ s merged s', LinkLayerAcceptance.Started s ∧ learn s address neighbourMac 0#u64 .Yes .Told = ok (merged, s') ∧
      Taught s 0#u64 address neighbourMac merged s' := by
  obtain ⟨s, made, start⟩ := LinkLayerAcceptance.started
  obtain ⟨merged, s', ran, taught⟩ :=
    rule s 0#u64 address neighbourMac (.new made) (by rw [start.now])
  rw [Machines.callNow_of_lt (by scalar_tac)] at taught
  exact ⟨s, merged, s', start, ran, taught⟩

theorem not_group {s : LinkMemory.owned.State} (start : LinkLayerAcceptance.Started s) : ¬ OfGroup s neighbour := by
  simp [OfGroup, neighbour, start.broadcasts_len]

theorem has_place {s : LinkMemory.owned.State} (start : LinkLayerAcceptance.Started s) : HasPlace s 0 neighbour := by
  refine ⟨NO_NEIGHBOUR, by rw [start.neighbours]; simp, .inr (.inl ?_)⟩
  simp [LinkEffect.no_neighbour_eq]

/-- The table of a new link that was taught the pair is that pair. -/
theorem table_taught {s s' : LinkMemory.owned.State} {merged : Bool} (start : LinkLayerAcceptance.Started s)
    (taught : Taught s 0#u64 neighbour neighbourMac merged s') :
    ∀ x, x ∈ tableAt s' 0 ↔ x = (entryOf neighbour neighbourMac, ⟨0, 0, true⟩) := by
  have whole := (taught.station (not_group start)).1 (has_place start)
  have is : Link.Arp.learned LOCK_MS.val 0 (tableAt s 0) (entryOf neighbour neighbourMac) =
      [(entryOf neighbour neighbourMac, ⟨0, 0, true⟩)] := by
    rw [new_table start]
    simp [Link.Arp.learned]
  intro x
  rw [show (0#u64 : U64).val = 0 from rfl, is] at whole
  exact (whole x).trans List.mem_singleton

def deaf : Learn := fun s _ _ _ _ _ => ok (false, s)

theorem deaf_refuted : ¬ TaughtRule deaf := by
  intro rule
  obtain ⟨s, _, _, start, ran, taught⟩ := on_new_link rule neighbour
  cases Result.ok_injective ran
  have mem := (table_taught start taught _).mpr rfl
  rw [new_table start] at mem
  exact List.not_mem_nil mem

def garbled : Learn := fun s address _ _ _ _ => ok (false, keeping s address otherMac 60000#u64)

theorem garbled_refuted : ¬ TaughtRule garbled := by
  intro rule
  obtain ⟨s, _, _, start, ran, taught⟩ := on_new_link rule neighbour
  cases Result.ok_injective ran
  have mem := (table_taught start taught (entryOf neighbour otherMac, ⟨0, 0, true⟩)).mp
    (by rw [keeping_table start]; simp)
  exact absurd mem (by decide)

/-- A link that keeps a taught pair until `until_`. -/
def keepsUntil (until_ : U64) : Learn := fun s address mac _ _ _ => ok (false, keeping s address mac until_)

/-- Kept too long, or not long enough, is refused at `later`. -/
theorem keepsUntil_refuted {until_ later : U64} (some_ : 0 < until_.val) (time : later.val < U64.max)
    (wrong : ¬ (later.val < until_.val ↔ later.val < 60000)) : ¬ TaughtRule (keepsUntil until_) := by
  intro rule
  obtain ⟨s, _, _, start, ran, taught⟩ := on_new_link rule neighbour
  cases Result.ok_injective ran
  have at_ := taught.timeout ⟨0, 0, true⟩ rfl (by rw [keeping_table start]; simp [some_]) later (by simp) time
  rw [keeping_table start, start.keep_ms, LinkEffect.keep_ms_eq] at at_
  apply wrong
  simpa [Link.Arp.InDate] using at_

theorem forever_refuted : ¬ TaughtRule (keepsUntil 18446744073709551615#u64) :=
  keepsUntil_refuted (later := 60000#u64) (by decide) (by scalar_tac) (by decide)

theorem early_refuted : ¬ TaughtRule (keepsUntil 1000#u64) :=
  keepsUntil_refuted (later := 1000#u64) (by decide) (by scalar_tac) (by decide)

/-- The link that keeps every pair for a minute takes one for 224.0.0.1 too. -/
theorem toAll_refuted : ¬ TaughtRule (keepsUntil 60000#u64) := by
  intro rule
  obtain ⟨s, _, _, start, ran, taught⟩ := on_new_link rule 0xe0000001#u32
  cases Result.ok_injective ran
  have mem := (taught.group (.inl (by decide)) (entryOf 0xe0000001#u32 neighbourMac, ⟨0, 0, true⟩)).mp
    (by rw [keeping_table start]; simp)
  rw [new_table start] at mem
  exact List.not_mem_nil mem

def flagged : Learn := fun s address mac _ _ _ => ok (true, keeping s address mac 60000#u64)

theorem flagged_refuted : ¬ TaughtRule flagged := by
  intro rule
  obtain ⟨s, _, _, start, ran, taught⟩ := on_new_link rule neighbour
  cases Result.ok_injective ran
  obtain ⟨_, mem, _⟩ := (taught.flag (not_group start)).mp rfl
  rw [new_table start] at mem
  exact List.not_mem_nil mem

end LinkTaught

#print axioms LinkTaught.deaf_refuted
#print axioms LinkTaught.garbled_refuted
#print axioms LinkTaught.forever_refuted
#print axioms LinkTaught.early_refuted
#print axioms LinkTaught.toAll_refuted
#print axioms LinkTaught.flagged_refuted
