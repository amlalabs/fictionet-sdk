import TcpLayerTopDataGeneralProcHost
import TcpLayerTopTimersTickSlot

/-! # The TCP invariant across a host step that changes one row slot

A host step that changes one slot: slot `at_` holds `row` before the step and
`row'` after it, every other slot and the slot count are as they were, the last
log `inc` of the slot's record becomes `inc2` (same start, pair, carried
arrival and agreement), and the call log grows by events `evs` whose host
events are non-OPEN events of that record (`QuietOf`). `SlotStep` gathers these
facts. From them:

* `slot_at`, `slot_after`, `slot_before`: the slots after the step against
  those before;
* `names_after`: the step adds no record name;
* `match_other`: every other row's `RowMatchesInc` survives the events;
* `active_after`: an active row after the step is `row'` with `inc2`, or an
  active row from before;
* `mem_cs'`: a log of a record after the step is a log from before, or `inc2`;
* `ChangedPairs`: the clauses of `RowsInv` over two slots, for the pairs with
  `at_`; `changedPairs_of_same` gives them when `row'` keeps the ends, the
  state and the bound of `row`.

`TcpLayerTopFrameHostRows` and `TcpLayerTopFrameHostDue` carry `RowsInv`,
`NotBeforeInv` and `DueInv` across the step from the clauses of the changed
slot alone.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopDataGeneralProcEvs

set_option autoImplicit false

namespace TcpLayerTopFrameHost

open TcpLayerArrive (ok_inj)

/-- `RowMatchesInc` reads no `owes`. -/
theorem rowMatchesInc_owes {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg} (ow : Bool)
    (h : RowMatchesInc lwB lwE l nm row inc) :
    RowMatchesInc lwB lwE l nm { row with owes := ow } inc := by
  cases h
  constructor <;> assumption

/-- A host step that changes slot `at_` from `row` to `row'`, the last log of its
record from `inc` to `inc2`, and logs the call events `evs` at time `tq`. -/
structure SlotStep {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (s s' : Tcp M Bf Rn Rw Ow)
    (cs cs' : Nat → List (Inc Msg)) (l evs : List (CallsEv Msg)) (tq : Nat)
    (at_ : Usize) (row row' : conn.Conn Bf Rn) (init : List (Inc Msg))
    (inc inc2 : Inc Msg) : Prop where
  slot : SlotSome mem s at_ row
  at_row : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some row')
  count : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
    mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows
  other : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
    mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j
  generation_eq : row'.generation = row.generation
  cs_nm : cs (slotRecordId at_ row) = init ++ [inc]
  cs'_nm : cs' (slotRecordId at_ row) = init ++ [inc2]
  cs'_other : ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n
  start_eq : inc2.start = inc.start
  pair_eq : inc2.pair = inc.pair
  carried_eq : inc2.carried = inc.carried
  agreed_eq : inc2.agreed = inc.agreed
  match0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc
  quiet : ∀ h0 ∈ toHostLog evs, QuietOf (slotRecordId at_ row) tq h0
  clk_le : s.clock.val ≤ s'.clock.val
  reports_owed : s.reports_owed = true → s'.reports_owed = true

/-- The clauses of `RowsInv` over two slots (`unique_tcb`, `unique_listen`) for the
pairs of slot `at_`, holding `row'` on host `s'`, with another slot. -/
structure ChangedPairs {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (s' : Tcp M Bf Rn Rw Ow) (at_ : Usize) (row' : conn.Conn Bf Rn) : Prop where
  unique_tcb : ∀ j r2, at_ ≠ j → SlotSome mem s' j r2 →
    HasFourTuple row'.state → HasFourTuple r2.state → row'.ends ≠ r2.ends
  unique_listen_left : ∀ j r2, at_ ≠ j → SlotSome mem s' j r2 →
    row'.state = .Listen → r2.state = .Listen →
    row'.ends.local_port = r2.ends.local_port →
    bounds_overlap row'.bound r2.bound = ok false
  unique_listen_right : ∀ i r1, i ≠ at_ → SlotSome mem s' i r1 →
    r1.state = .Listen → row'.state = .Listen →
    r1.ends.local_port = row'.ends.local_port →
    bounds_overlap r1.bound row'.bound = ok false

section
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)} {l evs : List (CallsEv Msg)}
  {tq : Nat} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc inc2 : Inc Msg}

theorem recordId_eq (H : SlotStep mem laws s s' cs cs' l evs tq at_ row row' init inc inc2) :
    slotRecordId at_ row' = slotRecordId at_ row := by
  unfold slotRecordId; rw [H.generation_eq]

theorem slot_at (H : SlotStep mem laws s s' cs cs' l evs tq at_ row row' init inc inc2) :
    SlotSome mem s' at_ row' := by
  obtain ⟨n, hn, hlt, _⟩ := H.slot
  exact ⟨n, by rw [H.count]; exact hn, hlt, H.at_row⟩

theorem slot_after (H : SlotStep mem laws s s' cs cs' l evs tq at_ row row' init inc inc2)
    (i : Usize) (r0 : conn.Conn Bf Rn) (hs : SlotSome mem s' i r0) :
    (i = at_ ∧ r0 = row') ∨ (i ≠ at_ ∧ SlotSome mem s i r0) := by
  obtain ⟨n, hn, hlt, hr⟩ := hs
  by_cases hi : i = at_
  · subst hi; rw [H.at_row] at hr; exact Or.inl ⟨rfl, (Option.some.inj (ok_inj hr)).symm⟩
  · rw [H.other i hi] at hr; exact Or.inr ⟨hi, n, by rw [← H.count]; exact hn, hlt, hr⟩

theorem slot_before (H : SlotStep mem laws s s' cs cs' l evs tq at_ row row' init inc inc2)
    (i : Usize) (r0 : conn.Conn Bf Rn) (hs : SlotSome mem s i r0) :
    (i = at_ ∧ r0 = row) ∨ (i ≠ at_ ∧ SlotSome mem s' i r0) := by
  obtain ⟨n, hn, hlt, hr⟩ := hs
  by_cases hi : i = at_
  · subst hi; obtain ⟨_, _, _, hr0⟩ := H.slot; rw [hr0] at hr
    exact Or.inl ⟨rfl, (Option.some.inj (ok_inj hr)).symm⟩
  · exact Or.inr ⟨hi, n, by rw [H.count]; exact hn, hlt, by rw [H.other i hi]; exact hr⟩

/-- Another slot after the step held the same row before it. -/
theorem slot_other_before (H : SlotStep mem laws s s' cs cs' l evs tq at_ row row' init inc inc2)
    {j : Usize} {r0 : conn.Conn Bf Rn} (hj : at_ ≠ j) (hs : SlotSome mem s' j r0) :
    SlotSome mem s j r0 :=
  ((slot_after H j r0 hs).resolve_left (fun h0 => hj h0.1.symm)).2

theorem other_id_ne (i : Usize) (r0 : conn.Conn Bf Rn) (hi : i ≠ at_) :
    slotRecordId i r0 ≠ slotRecordId at_ row := by
  intro heq
  have h1 : ({ row := i, generation := r0.generation } : fictionet_interface_streams.tcp.TcpName) =
      { row := at_, generation := row.generation } := tcpNameId_inj heq
  exact hi (congrArg fictionet_interface_streams.tcp.TcpName.row h1)

theorem names_after (H : SlotStep mem laws s s' cs cs' l evs tq at_ row row' init inc inc2)
    (n : Nat) : n ∈ names (toHostLog (l ++ evs)) ↔ n ∈ names (toHostLog l) := by
  rw [toHostLog_append, TcpLayerTopRecoverable.names_append, List.mem_append]
  constructor
  · rintro (hn | hn)
    · exact hn
    · rw [names_of_quiet H.quiet n hn]; exact H.match0.in_names
  · exact Or.inl

theorem match_other (H : SlotStep mem laws s s' cs cs' l evs tq at_ row row' init inc inc2)
    (i : Usize) (r0 : conn.Conn Bf Rn) (inc0 : Inc Msg) (hi : i ≠ at_)
    (hm0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i r0) r0 inc0) :
    RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ evs) (slotRecordId i r0) r0 inc0 := by
  have hne_n : slotRecordId i r0 ≠ slotRecordId at_ row := other_id_ne i r0 hi
  exact { hm0 with
    in_names := (names_after H _).mpr hm0.in_names
    listen_sync := fun hlis => by
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hm0.listen_sync hlis
      refine ⟨h1, h2, h3, ?_, h5, ?_⟩
      · rw [toHostLog_append, awaitsAt_append_quiet H.quiet]; exact h4
      · rw [toHostLog_append, TcpLayerTopRecoverable.subLog_append,
          subLog_of_quiet_ne H.quiet hne_n, List.append_nil]
        exact h6
    syn_recv_listen_carried := fun received passive restored => by
      have carried := hm0.syn_recv_listen_carried received passive restored
      rw [toHostLog_append, awaitsAt_append_quiet H.quiet]
      exact carried }

theorem getLast_at (H : SlotStep mem laws s s' cs cs' l evs tq at_ row row' init inc inc2) :
    (cs' (slotRecordId at_ row')).getLast? = some inc2 := by
  rw [recordId_eq H, H.cs'_nm]; simp

/-- A log of a record after the step is a log of that record from before the step,
or the changed record's new last log `inc2`. -/
theorem mem_cs' (H : SlotStep mem laws s s' cs cs' l evs tq at_ row row' init inc inc2)
    {nm0 : Nat} {inc0 : Inc Msg} (hinc0 : inc0 ∈ cs' nm0) :
    (nm0 = slotRecordId at_ row ∧ inc0 ∈ init) ∨ (nm0 = slotRecordId at_ row ∧ inc0 = inc2) ∨
      (nm0 ≠ slotRecordId at_ row ∧ inc0 ∈ cs nm0) := by
  by_cases heq : nm0 = slotRecordId at_ row
  · subst heq
    rw [H.cs'_nm, List.mem_append, List.mem_singleton] at hinc0
    rcases hinc0 with hp | rfl
    · exact Or.inl ⟨rfl, hp⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · rw [H.cs'_other nm0 heq] at hinc0
    exact Or.inr (Or.inr ⟨heq, hinc0⟩)

theorem mem_init (H : SlotStep mem laws s s' cs cs' l evs tq at_ row row' init inc inc2)
    {inc0 : Inc Msg} (hp : inc0 ∈ init) : inc0 ∈ cs (slotRecordId at_ row) := by
  rw [H.cs_nm]; exact List.mem_append_left _ hp

theorem inc_mem (H : SlotStep mem laws s s' cs cs' l evs tq at_ row row' init inc inc2) :
    inc ∈ cs (slotRecordId at_ row) := by
  rw [H.cs_nm]; simp

/-- A live row's last log matches it (`RowsInv.slot_wf`). -/
theorem match_of_last {config : memory.Config} {key : Std.Array U8 32#usize}
    (hRows : RowsInv mem laws config key s cs l)
    {i : Usize} {r0 : conn.Conn Bf Rn} {inc0 : Inc Msg}
    (hs : SlotSome mem s i r0) (hne : r0.state ≠ .Closed)
    (hgl : (cs (slotRecordId i r0)).getLast? = some inc0) :
    RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i r0) r0 inc0 :=
  TcpLayerTopDataGeneralProcHost.activeRowInc_old hRows hs hne hgl

theorem active_after {config : memory.Config} {key : Std.Array U8 32#usize}
    (H : SlotStep mem laws s s' cs cs' l evs tq at_ row row' init inc inc2)
    (hRows : RowsInv mem laws config key s cs l)
    (i : Usize) (r0 : conn.Conn Bf Rn) (inc0 : Inc Msg)
    (ha : ActiveRowInc mem laws s' cs' (l ++ evs) i r0 inc0) :
    (i = at_ ∧ r0 = row' ∧ inc0 = inc2) ∨ (i ≠ at_ ∧ ActiveRowInc mem laws s cs l i r0 inc0) := by
  rcases slot_after H i r0 ha.1 with ⟨rfl, rfl⟩ | ⟨hne_i, hs⟩
  · left
    have hgl := ha.2.2.1
    rw [getLast_at H] at hgl
    exact ⟨rfl, rfl, (Option.some.inj hgl).symm⟩
  · right
    have hcs_eq : cs' (slotRecordId i r0) = cs (slotRecordId i r0) :=
      H.cs'_other _ (other_id_ne i r0 hne_i)
    have hgl : (cs (slotRecordId i r0)).getLast? = some inc0 := by
      rw [← hcs_eq]; exact ha.2.2.1
    exact ⟨hne_i, hs, ha.2.1, hgl, match_of_last hRows hs ha.2.1 hgl⟩

/-- The changed slot before the step, from the changed slot after it being active. -/
theorem active_before (H : SlotStep mem laws s s' cs cs' l evs tq at_ row row' init inc inc2)
    (hne : row.state ≠ .Closed) : ActiveRowInc mem laws s cs l at_ row inc :=
  ⟨H.slot, hne, by rw [H.cs_nm]; simp, H.match0⟩

/-- `ChangedPairs` when the changed row keeps the ends, the state and the bound. -/
theorem changedPairs_of_same {config : memory.Config} {key : Std.Array U8 32#usize}
    (H : SlotStep mem laws s s' cs cs' l evs tq at_ row row' init inc inc2)
    (hRows : RowsInv mem laws config key s cs l)
    (hends : row'.ends = row.ends) (hstate : row'.state = row.state)
    (hbound : row'.bound = row.bound) :
    ChangedPairs mem s' at_ row' where
  unique_tcb := fun j r2 hj hs2 hf1 hf2 => by
    rw [hends]
    exact hRows.unique_tcb at_ j row r2 hj H.slot (slot_other_before H hj hs2)
      (by rw [← hstate]; exact hf1) hf2
  unique_listen_left := fun j r2 hj hs2 hl1 hl2 hport => by
    rw [hbound]
    exact hRows.unique_listen at_ j row r2 hj H.slot (slot_other_before H hj hs2)
      (by rw [← hstate]; exact hl1) hl2 (by rw [← hends]; exact hport)
  unique_listen_right := fun i r1 hi hs1 hl1 hl2 hport => by
    rw [hbound]
    exact hRows.unique_listen i at_ r1 row hi (slot_other_before H (Ne.symm hi) hs1) H.slot
      hl1 (by rw [← hstate]; exact hl2) (by rw [← hends]; exact hport)

end

end TcpLayerTopFrameHost
