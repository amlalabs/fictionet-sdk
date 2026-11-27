import TcpLayerTopRowRecovery
import TcpLayerTopFrameHost
import TcpLayerTopStart
import TcpLayerTopHandshakeConnRstRows

/-! # `RowsInv` with the row records carried next to `RowMatchesInc`

`RowsInvPlus` is `RowsInv` together with, for every live row and its
record's last log, the row records that are kept outside `RowMatchesInc`:
`RowRecovery` (NewReno recovery end, Limited Transmit, RTO origin). The
records of the other row-clause groups join as further conjuncts of
`RowRecords` once they are on the candidate.

`TcpTopInvPlus` is `TcpTopInv` with `RowsInvPlus` in its witness, for the
top composition to thread.

Every theorem that establishes or preserves `RowsInv` gets a `Plus`
corollary here: the start (`tcp_new_inv_plus`) and the one-slot step
(`rowsInvPlus_after`), with the row records of the changed row as the extra
input.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowRecovery

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlus

/-- The row records kept outside `RowMatchesInc` for the row `row` against
its last log `inc`. -/
def RowRecords {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  RowRecovery row inc

/-- Every row in a slot has its row records against its record's last log. -/
def RecordsInv {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (s : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg)) : Prop :=
  ∀ i row, SlotSome mem s i row → ∀ inc, (cs (slotRecordId i row)).getLast? = some inc →
    RowRecords row inc

/-- `RowsInv` with the row records of every live row. -/
def RowsInvPlus {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize)
    (s : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg)) : Prop :=
  RowsInv mem laws config key s cs l ∧ RecordsInv mem s cs

/-- `TcpTopInv` whose witness carries `RowsInvPlus`. -/
structure TcpTopInvPlus {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (h : List LayerEv) : Prop where
  kept       : Kept (tcpHostForm config.receive_bytes key) tcpReading l h
  clock_inv  : ClockInv mem laws config.receive_bytes key s l
  host_queue : HostQueueInv mem laws s l
  witness    : ∃ cs,
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs ∧
    RowsInvPlus mem laws config key s cs l ∧
    NotBeforeInv mem laws s cs l ∧
    DueInv mem laws s cs l
  no_wire_close : NoWireClose (toHostLog l)

section
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

theorem RowsInvPlus.rows {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} (h : RowsInvPlus mem laws config key s cs l) :
    RowsInv mem laws config key s cs l := h.1

theorem RowsInvPlus.recovery {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} (h : RowsInvPlus mem laws config key s cs l)
    {i : Usize} {row : conn.Conn Bf Rn} (slot : SlotSome mem s i row) {inc : Inc Msg}
    (last : (cs (slotRecordId i row)).getLast? = some inc) : RowRecovery row inc :=
  h.2 i row slot inc last

/-- The plain relation of the carried one. -/
theorem TcpTopInvPlus.toRel {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (H : TcpTopInvPlus mem laws config key s l h) : TcpTopRel mem laws config key s l h := by
  obtain ⟨cs, reads, rows, notBefore, due⟩ := H.witness
  exact ⟨H.kept, H.clock_inv, H.host_queue, ⟨cs, reads, rows.1, notBefore, due⟩, H.no_wire_close⟩

/-- The carried relation from the plain one and the row records of its
witness. -/
theorem TcpTopInvPlus.ofRel {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (H : TcpTopRel mem laws config key s l h)
    (records : ∀ cs,
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l → RecordsInv mem s cs) :
    TcpTopInvPlus mem laws config key s l h := by
  obtain ⟨cs, reads, rows, notBefore, due⟩ := H.witness
  exact ⟨H.kept, H.clock_inv, H.host_queue,
    ⟨cs, reads, ⟨rows, records cs reads rows⟩, notBefore, due⟩, H.no_wire_close⟩

/-- A row without a four-tuple (CLOSED, LISTEN) has its row records against any
log: every clause is about a connected row. -/
theorem rowRecovery_of_not_four {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : ¬ HasFourTuple row.state) : RowRecovery row inc :=
  ⟨fun four => absurd four h, fun four => absurd four h, fun four => absurd four h,
    fun four => absurd four h, fun four => absurd four h⟩

/-- Before any event no row has a four-tuple: a connected row's last log
names its record, and the empty log names nothing. -/
theorem recordsInv_of_empty {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    (rows : RowsInv mem laws config key s cs []) : RecordsInv mem s cs := by
  intro i row slot inc _
  by_cases four : HasFourTuple row.state
  · obtain ⟨inc0, _, matches0, _⟩ := ((rows.slot_wf i row slot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      four).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have named := matches0.in_names
    simp [toHostLog, names] at named
  · exact rowRecovery_of_not_four four

/-- **The start, carried.** -/
theorem tcp_new_inv_plus
    (hBuf : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (hRuns : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst)
    (hRows : Machines.Storage.RowsLawful
      mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (hOwed : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (config : memory.Config) (arenas : memory.Arenas M Bf Rn Rw Ow)
    (key : Std.Array U8 32#usize) (s₀ : Tcp M Bf Rn Rw Ow)
    (start : Tcp.new mem config arenas key = ok (some s₀)) :
    TcpTopInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s₀ [] [] :=
  TcpTopInvPlus.ofRel
    (TcpLayerTopStart.tcp_new_inv mem hBuf hRuns hRows hOwed config arenas key s₀ start)
    (fun _ _ rows => recordsInv_of_empty rows)

/-- A step that changes slot `at_` alone keeps every other row's records and
gives the changed row the records `hnew`. -/
theorem recordsInv_after {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l evs : List (CallsEv Msg)} {tq : Nat} {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc inc2 : Inc Msg}
    (H : TcpLayerTopFrameHost.SlotStep mem laws s s' cs cs' l evs tq at_ row row' init inc inc2)
    (hold : RecordsInv mem s cs) (hnew : RowRecords row' inc2) : RecordsInv mem s' cs' := by
  intro i r0 slot inc0 last
  rcases TcpLayerTopFrameHost.slot_after H i r0 slot with ⟨rfl, rfl⟩ | ⟨hi, before⟩
  · rw [TcpLayerTopFrameHost.getLast_at H] at last
    cases last
    exact hnew
  · rw [H.cs'_other _ (TcpLayerTopFrameHost.other_id_ne i r0 hi)] at last
    exact hold i r0 before inc0 last

/-- **The one-slot step, carried** (`TcpLayerTopFrameHostRows.rowsInv_after`). -/
theorem rowsInvPlus_after {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l evs : List (CallsEv Msg)} {tq : Nat} {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc inc2 : Inc Msg}
    (H : TcpLayerTopFrameHost.SlotStep mem laws s s' cs cs' l evs tq at_ row row' init inc inc2)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInvPlus mem laws config key s cs l)
    (hR' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ evs)) cs')
    (hclk' : ClockInv mem laws config.receive_bytes key s' (l ++ evs))
    (C : TcpLayerTopFrameHostRows.ChangedRows mem laws config key s' cs' (l ++ evs) at_ row' inc2)
    (P : TcpLayerTopFrameHost.ChangedPairs mem s' at_ row')
    (hnew : RowRecords row' inc2) :
    RowsInvPlus mem laws config key s' cs' (l ++ evs) :=
  ⟨TcpLayerTopFrameHostRows.rowsInv_after H hR hRows.1 hR' hclk' C P,
    recordsInv_after H hRows.2 hnew⟩

/-- A step that keeps every slot's row and the logs of their records keeps
the records. -/
theorem recordsInv_of_same {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    (hold : RecordsInv mem s cs)
    (slots : ∀ i row, SlotSome mem s' i row → SlotSome mem s i row)
    (logs : ∀ i row, SlotSome mem s' i row →
      cs' (slotRecordId i row) = cs (slotRecordId i row)) :
    RecordsInv mem s' cs' := by
  intro i row slot inc last
  rw [logs i row slot] at last
  exact hold i row (slots i row slot) inc last

/-- **One slot changed.** The rows of the other slots and the logs of their
records are kept, and slot `at_` (same generation) now holds `row'` whose
record's last log is `inc2`: the records carry over given `row'`'s. -/
theorem recordsInv_one_slot {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {at_ : Usize} {row row' : conn.Conn Bf Rn} {inc2 : Inc Msg}
    (hold : RecordsInv mem s cs)
    (count : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (other : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (at_row : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some row'))
    (generation : row'.generation = row.generation)
    (cs'_at : (cs' (slotRecordId at_ row)).getLast? = some inc2)
    (cs'_other : ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n)
    (hnew : RowRecords row' inc2) : RecordsInv mem s' cs' := by
  intro i r0 slot inc0 last
  obtain ⟨n, hn, hlt, hr⟩ := slot
  by_cases hi : i = at_
  · subst hi
    rw [at_row] at hr
    obtain rfl : row' = r0 := Option.some.inj (TcpLayerArrive.ok_inj hr)
    have hid : slotRecordId i row' = slotRecordId i row := by
      unfold slotRecordId; rw [generation]
    rw [hid, cs'_at] at last
    cases last
    exact hnew
  · rw [other i hi] at hr
    rw [cs'_other _ (TcpLayerTopFrameHost.other_id_ne i r0 hi)] at last
    exact hold i r0 ⟨n, by rw [← count]; exact hn, hlt, hr⟩ inc0 last

/-- **The connection reset reply step, carried**
(`TcpLayerTopHandshakeConnRstRows.rowsInv_after`). -/
theorem connRst_rowsInvPlus_after {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {ev : CallsEv Msg} {tq : Nat} {at_ : Usize} {row : conn.Conn Bf Rn}
    {ow : Bool} {init : List (Inc Msg)} {inc inc2 : Inc Msg}
    (H : TcpLayerTopHandshakeConnRstSlots.ConnRstStep mem laws s s' cs cs' l ev tq at_ row ow init
      inc inc2)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInvPlus mem laws config key s cs l)
    (hR' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev])) cs')
    (hclk' : ClockInv mem laws config.receive_bytes key s' (l ++ [ev]))
    (hnew : RowRecords { row with owes := ow } inc2) :
    RowsInvPlus mem laws config key s' cs' (l ++ [ev]) :=
  ⟨TcpLayerTopHandshakeConnRstRows.rowsInv_after H hR hRows.1 hR' hclk',
    recordsInv_one_slot (row := row) hRows.2 H.count H.other H.at_row rfl
      (by rw [H.cs'_nm]; simp) H.cs'_other hnew⟩

end

#print axioms tcp_new_inv_plus
#print axioms rowsInvPlus_after
#print axioms recordsInv_of_same
#print axioms recordsInv_one_slot
#print axioms connRst_rowsInvPlus_after
#print axioms TcpTopInvPlus.toRel
#print axioms TcpTopInvPlus.ofRel

end TcpLayerTopRowsInvPlus
