import TcpLayerTopRowRecovery
import TcpLayerTopRowReads
import TcpLayerTopRowPath
import TcpLayerTopRowSack
import TcpLayerTopFrameHost
import TcpLayerTopStart
import TcpLayerTopHandshakeConnRstRows

/-! # `RowsInv` with the row records carried next to `RowMatchesInc`

`RowsInvPlus` is `RowsInv` together with, for every live row and its
record's last log, the row records that are kept outside `RowMatchesInc`:
`RowRecovery` (NewReno recovery end, Limited Transmit, RTO origin) and
`RowReads` (keep-alive probes, ECN, TIME-WAIT handoff, challenge window).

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
its last log `inc`: the loss-recovery facts, the row reads, the learned path
and the SACK scoreboard (`lwE`: the law of the row's run storage). -/
def RowRecords {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    (lwE : PoolProofs.Lawful eR eM) (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  RowRecovery row inc ∧ TcpLayerTopRowReads.RowReads row inc ∧
    TcpLayerTopRowPath.RowPathCong row inc ∧ TcpLayerTopRowSack.RowSackCong lwE row inc

/-- Every row in a slot has its row records against its record's last log. -/
def RecordsInv {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg)) : Prop :=
  ∀ i row, SlotSome mem s i row → ∀ inc, (cs (slotRecordId i row)).getLast? = some inc →
    RowRecords (runsLaw laws) row inc

/-- `RowsInv` with the row records of every live row. -/
def RowsInvPlus {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize)
    (s : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg)) : Prop :=
  RowsInv mem laws config key s cs l ∧ RecordsInv laws s cs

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
  (h.2 i row slot inc last).1

theorem RowsInvPlus.reads {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} (h : RowsInvPlus mem laws config key s cs l)
    {i : Usize} {row : conn.Conn Bf Rn} (slot : SlotSome mem s i row) {inc : Inc Msg}
    (last : (cs (slotRecordId i row)).getLast? = some inc) : TcpLayerTopRowReads.RowReads row inc :=
  (h.2 i row slot inc last).2.1

theorem RowsInvPlus.path {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} (h : RowsInvPlus mem laws config key s cs l)
    {i : Usize} {row : conn.Conn Bf Rn} (slot : SlotSome mem s i row) {inc : Inc Msg}
    (last : (cs (slotRecordId i row)).getLast? = some inc) : TcpLayerTopRowPath.RowPathCong row inc :=
  (h.2 i row slot inc last).2.2.1

theorem RowsInvPlus.sack {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} (h : RowsInvPlus mem laws config key s cs l)
    {i : Usize} {row : conn.Conn Bf Rn} (slot : SlotSome mem s i row) {inc : Inc Msg}
    (last : (cs (slotRecordId i row)).getLast? = some inc) :
    TcpLayerTopRowSack.RowSackCong (runsLaw laws) row inc :=
  (h.2 i row slot inc last).2.2.2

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
      RowsInv mem laws config key s cs l → RecordsInv laws s cs) :
    TcpTopInvPlus mem laws config key s l h := by
  obtain ⟨cs, reads, rows, notBefore, due⟩ := H.witness
  exact ⟨H.kept, H.clock_inv, H.host_queue,
    ⟨cs, reads, ⟨rows, records cs reads rows⟩, notBefore, due⟩, H.no_wire_close⟩

/-- What a step that names its witness gives besides its obligation: a witness `cs'` of
the grown log `l'` with `RowsInv`, `NotBeforeInv` and `DueInv`, whose records follow from
the old witness `cs`'s. -/
def RecordsStep {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize)
    (s : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg)) (s' : Tcp M Bf Rn Rw Ow)
    (l' : List (CallsEv Msg)) : Prop :=
  ∃ cs', HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l') cs' ∧
    RowsInv mem laws config key s' cs' l' ∧ NotBeforeInv mem laws s' cs' l' ∧
    DueInv mem laws s' cs' l' ∧ (RecordsInv laws s cs → RecordsInv laws s' cs')

/-- The carried relation after a step that names its witness. -/
theorem TcpTopInvPlus.of_step {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l' : List (CallsEv Msg)} {h' : List LayerEv}
    (rel : TcpTopRel mem laws config key s' l' h') (step : RecordsStep mem laws config key s cs s' l')
    (hrec : RecordsInv laws s cs) : TcpTopInvPlus mem laws config key s' l' h' := by
  obtain ⟨cs', reads, rows, notBefore, due, records⟩ := step
  exact ⟨rel.kept, rel.clock_inv, rel.host_queue,
    ⟨cs', reads, ⟨rows, records hrec⟩, notBefore, due⟩, rel.no_wire_close⟩

/-- The witness of the carried relation, with its records. -/
theorem TcpTopInvPlus.witness_records {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} (H : TcpTopInvPlus mem laws config key s l h) :
    ∃ cs, HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs ∧
      RowsInv mem laws config key s cs l ∧ NotBeforeInv mem laws s cs l ∧ DueInv mem laws s cs l ∧
      RecordsInv laws s cs := by
  obtain ⟨cs, reads, rows, notBefore, due⟩ := H.witness
  exact ⟨cs, reads, rows.1, notBefore, due, rows.2⟩

/-- `CallObl` at a named witness `cs`: the call's obligation, and the records step. -/
def CallOblRecords {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize)
    (s : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg)) (h : List LayerEv)
    (now : U64) (q : HostQ) : Prop :=
  let api := tcpHostApi mem
  let r := tcpHostForm config.receive_bytes key
  ∃ x s' es, api.call s now q = ok (x, s') ∧
    TcpTopRel mem laws config key s' (l ++ es) (h ++ [.above (.call q), .up (.answer x)]) ∧
    r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
    RecordsStep mem laws config key s cs s' (l ++ es)

/-- `CallObl` from its form at a witness. -/
theorem CallOblRecords.toCallObl {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {q : HostQ}
    (H : CallOblRecords mem laws config key s cs l h now q) :
    TcpLayerTopAssembly.CallObl mem laws config key s l h now q := by
  obtain ⟨x, s', es, call, rel, at_, on, -⟩ := H
  exact ⟨x, s', es, call, rel, at_, on⟩

/-- The `call` obligation over the carried relation. -/
def CallOblPlus {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (h : List LayerEv)
    (now : U64) (q : HostQ) : Prop :=
  let api := tcpHostApi mem
  let r := tcpHostForm config.receive_bytes key
  ∃ x s' es, api.call s now q = ok (x, s') ∧
    TcpTopInvPlus mem laws config key s' (l ++ es) (h ++ [.above (.call q), .up (.answer x)]) ∧
    r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now)

/-- **The carried call.** A call whose obligation holds at every witness with its
records step holds over the carried relation. -/
theorem callOblPlus_of_records {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {q : HostQ} (H : TcpTopInvPlus mem laws config key s l h)
    (step : ∀ cs,
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
      CallOblRecords mem laws config key s cs l h now q) :
    CallOblPlus mem laws config key s l h now q := by
  obtain ⟨cs, reads, rows, notBefore, due, records⟩ := H.witness_records
  obtain ⟨x, s', es, call, rel, at_, on, recs⟩ := step cs reads rows notBefore due
  exact ⟨x, s', es, call, TcpTopInvPlus.of_step rel recs records, at_, on⟩

/-- A row without a four-tuple (CLOSED, LISTEN) has its row records against any
log: every clause is about a connected row. -/
theorem rowRecovery_of_not_four {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : ¬ HasFourTuple row.state) : RowRecovery row inc :=
  ⟨fun four => absurd four h, fun four => absurd four h, fun four => absurd four h,
    fun four => absurd four h, fun four => absurd four h,
    fun st => absurd (by rw [st]; trivial) h⟩

/-- Before any event no row has a four-tuple: a connected row's last log
names its record, and the empty log names nothing. -/
theorem recordsInv_of_empty {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    (rows : RowsInv mem laws config key s cs []) : RecordsInv laws s cs := by
  intro i row slot inc _
  by_cases four : HasFourTuple row.state
  · obtain ⟨inc0, _, matches0, _⟩ := ((rows.slot_wf i row slot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      four).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have named := matches0.in_names
    simp [toHostLog, names] at named
  · exact ⟨rowRecovery_of_not_four four, TcpLayerTopRowReads.RowReads.of_not_four four,
      TcpLayerTopRowPath.RowPathCong.of_idle (fun f => (four f).elim),
      TcpLayerTopRowSack.RowSackCong.of_idle four⟩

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
    (hold : RecordsInv laws s cs) (hnew : RowRecords (runsLaw laws) row' inc2) : RecordsInv laws s' cs' := by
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
    (hnew : RowRecords (runsLaw laws) row' inc2) :
    RowsInvPlus mem laws config key s' cs' (l ++ evs) :=
  ⟨TcpLayerTopFrameHostRows.rowsInv_after H hR hRows.1 hR' hclk' C P,
    recordsInv_after H hRows.2 hnew⟩

/-- A step that keeps every slot's row and the logs of their records keeps
the records. -/
theorem recordsInv_of_same {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    (hold : RecordsInv laws s cs)
    (slots : ∀ i row, SlotSome mem s' i row → SlotSome mem s i row)
    (logs : ∀ i row, SlotSome mem s' i row →
      cs' (slotRecordId i row) = cs (slotRecordId i row)) :
    RecordsInv laws s' cs' := by
  intro i row slot inc last
  rw [logs i row slot] at last
  exact hold i row (slots i row slot) inc last

/-- **One slot changed.** The rows of the other slots and the logs of their
records are kept, and slot `at_` (same generation) now holds `row'` whose
record's last log is `inc2`: the records carry over given `row'`'s. -/
theorem recordsInv_one_slot {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {at_ : Usize} {row row' : conn.Conn Bf Rn} {inc2 : Inc Msg}
    (hold : RecordsInv laws s cs)
    (count : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (other : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (at_row : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some row'))
    (generation : row'.generation = row.generation)
    (cs'_at : (cs' (slotRecordId at_ row)).getLast? = some inc2)
    (cs'_other : ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n)
    (hnew : RowRecords (runsLaw laws) row' inc2) : RecordsInv laws s' cs' := by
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
    (hnew : RowRecords (runsLaw laws) { row with owes := ow } inc2) :
    RowsInvPlus mem laws config key s' cs' (l ++ [ev]) :=
  ⟨TcpLayerTopHandshakeConnRstRows.rowsInv_after H hR hRows.1 hR' hclk',
    recordsInv_one_slot (row := row) hRows.2 H.count H.other H.at_row rfl
      (by rw [H.cs'_nm]; simp) H.cs'_other hnew⟩

/-! ## The generic frame

`LastRecords lwE row L`: the row records of `row` against the last log of `L`, if
any. `RecordsInv` is `LastRecords` for every slot's row and its record's logs.
`recordsInv_step` carries `RecordsInv` over any step that changes one slot and
no other record's logs; the changed row's records come from its old ones
(`hnew`). -/

/-- The row records of `row` against the last log of `L`. -/
def LastRecords {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    (lwE : PoolProofs.Lawful eR eM) (row : conn.Conn Bf Rn) (L : List (Inc Msg)) : Prop :=
  ∀ inc, L.getLast? = some inc → RowRecords lwE row inc

section
variable
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwE : PoolProofs.Lawful eR eM}

/-- A row without a four-tuple has its row records against any log. -/
theorem rowRecords_of_not_four {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : ¬ HasFourTuple row.state) : RowRecords lwE row inc :=
  ⟨rowRecovery_of_not_four h, TcpLayerTopRowReads.RowReads.of_not_four h,
      TcpLayerTopRowPath.RowPathCong.of_idle (fun f => (h f).elim),
      TcpLayerTopRowSack.RowSackCong.of_idle h⟩

theorem LastRecords.of_not_four {row : conn.Conn Bf Rn} {L : List (Inc Msg)}
    (h : ¬ HasFourTuple row.state) : LastRecords lwE row L :=
  fun _ _ => rowRecords_of_not_four h

theorem LastRecords.of_closed {row : conn.Conn Bf Rn} {L : List (Inc Msg)}
    (h : row.state = .Closed) : LastRecords lwE row L :=
  LastRecords.of_not_four (by rw [h]; exact id)

theorem LastRecords.of_listen {row : conn.Conn Bf Rn} {L : List (Inc Msg)}
    (h : row.state = .Listen) : LastRecords lwE row L :=
  LastRecords.of_not_four (by rw [h]; exact id)

theorem LastRecords.snoc_iff {row : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg} :
    LastRecords lwE row (init ++ [inc]) ↔ RowRecords lwE row inc := by
  constructor
  · intro h
    exact h inc (by simp)
  · intro h inc0 last
    simp at last
    subst last
    exact h

theorem LastRecords.of_eq_snoc {row : conn.Conn Bf Rn} {L init : List (Inc Msg)} {inc : Inc Msg}
    (hL : L = init ++ [inc]) (h : RowRecords lwE row inc) : LastRecords lwE row L := by
  subst hL
  exact LastRecords.snoc_iff.2 h

end

theorem RecordsInv.last {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    (h : RecordsInv laws s cs) {i : Usize} {row : conn.Conn Bf Rn} (slot : SlotSome mem s i row) :
    LastRecords (runsLaw laws) row (cs (slotRecordId i row)) :=
  h i row slot

/-- The row a slot holds is the one its read gives. -/
theorem slotSome_eq_of_row {s : Tcp M Bf Rn Rw Ow} {i : Usize} {r row' : conn.Conn Bf Rn}
    (slot : SlotSome mem s i r)
    (at_row : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i = ok (some row')) :
    r = row' := by
  obtain ⟨_, _, _, hr⟩ := slot
  rw [at_row] at hr
  exact (Option.some.inj (TcpLayerArrive.ok_inj hr)).symm

/-- **The generic one-slot frame.** Slot `at_` changes from `row` to `row'`,
every other slot keeps its row, and every record other than `row`'s keeps its
logs: `RecordsInv` carries over once the changed row's records follow from its
old ones. -/
theorem recordsInv_step {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {at_ : Usize} {row row' : conn.Conn Bf Rn}
    (hold : RecordsInv laws s cs)
    (count : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (other : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (cs'_other : ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n)
    (hslot : SlotSome mem s at_ row)
    (at_row : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some row'))
    (hnew : LastRecords (runsLaw laws) row (cs (slotRecordId at_ row)) →
      LastRecords (runsLaw laws) row' (cs' (slotRecordId at_ row'))) :
    RecordsInv laws s' cs' := by
  intro i r0 slot inc0 last
  by_cases hi : i = at_
  · subst hi
    obtain rfl := slotSome_eq_of_row slot at_row
    exact hnew (hold.last hslot) inc0 last
  · obtain ⟨n, hn, hlt, hr⟩ := slot
    rw [other i hi] at hr
    rw [cs'_other _ (TcpLayerTopFrameHost.other_id_ne i r0 hi)] at last
    exact hold i r0 ⟨n, by rw [← count]; exact hn, hlt, hr⟩ inc0 last

/-- The same rows (count and every read) keep the records under the same logs. -/
theorem recordsInv_of_rows {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    (hold : RecordsInv laws s cs)
    (count : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (rows : ∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) :
    RecordsInv laws s' cs := by
  intro i r0 slot inc0 last
  obtain ⟨n, hn, hlt, hr⟩ := slot
  rw [rows i] at hr
  exact hold i r0 ⟨n, by rw [← count]; exact hn, hlt, hr⟩ inc0 last

/-- The same row table keeps the records under the same logs. -/
theorem recordsInv_of_rows_eq {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    (hold : RecordsInv laws s cs) (hrows : s'.rows = s.rows) : RecordsInv laws s' cs :=
  recordsInv_of_rows hold (by rw [hrows]) (fun _ => by rw [hrows])

/-! ## Lifting a record tuple

The step theorems end with "some `cs'` reads the grown log, `RowsInv`,
`NotBeforeInv`, `DueInv`, and `cs'` agrees with `cs` off the changed record"
(optionally with a further fact `Q cs'`). These lift that tuple to
`RowsInvPlus` given `RecordsInv` of every such `cs'`. -/

theorem lift_tuple {s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l' : List (CallsEv Msg)}
    {nm : Nat}
    (hrec : ∀ cs', (∀ n, n ≠ nm → cs' n = cs n) → RecordsInv laws s' cs')
    (H : ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l') cs' ∧
      RowsInv mem laws config key s' cs' l' ∧ NotBeforeInv mem laws s' cs' l' ∧
      DueInv mem laws s' cs' l' ∧ ∀ n, n ≠ nm → cs' n = cs n) :
    ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l') cs' ∧
      RowsInvPlus mem laws config key s' cs' l' ∧ NotBeforeInv mem laws s' cs' l' ∧
      DueInv mem laws s' cs' l' ∧ ∀ n, n ≠ nm → cs' n = cs n := by
  obtain ⟨cs', reads, rows, notBefore, due, off⟩ := H
  exact ⟨cs', reads, ⟨rows, hrec cs' off⟩, notBefore, due, off⟩

theorem lift_tuple_and {s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l' : List (CallsEv Msg)} {nm : Nat} {Q : (Nat → List (Inc Msg)) → Prop}
    (hrec : ∀ cs', (∀ n, n ≠ nm → cs' n = cs n) → Q cs' → RecordsInv laws s' cs')
    (H : ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l') cs' ∧
      RowsInv mem laws config key s' cs' l' ∧ NotBeforeInv mem laws s' cs' l' ∧
      DueInv mem laws s' cs' l' ∧ (∀ n, n ≠ nm → cs' n = cs n) ∧ Q cs') :
    ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l') cs' ∧
      RowsInvPlus mem laws config key s' cs' l' ∧ NotBeforeInv mem laws s' cs' l' ∧
      DueInv mem laws s' cs' l' ∧ (∀ n, n ≠ nm → cs' n = cs n) ∧ Q cs' := by
  obtain ⟨cs', reads, rows, notBefore, due, off, q⟩ := H
  exact ⟨cs', reads, ⟨rows, hrec cs' off q⟩, notBefore, due, off, q⟩

/-- A step that leaves slot `at_` without a four-tuple (CLOSED or LISTEN) keeps
the records of any `cs'` that agrees with `cs` off the slot's old record. -/
theorem recordsInv_gone {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {at_ : Usize} {row row' : conn.Conn Bf Rn}
    (hold : RecordsInv laws s cs)
    (count : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (other : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hslot : SlotSome mem s at_ row)
    (at_row : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some row'))
    (gone : ¬ HasFourTuple row'.state)
    (cs'_other : ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) :
    RecordsInv laws s' cs' :=
  recordsInv_step hold count other cs'_other hslot at_row (fun _ => LastRecords.of_not_four gone)

end

#print axioms tcp_new_inv_plus
#print axioms rowsInvPlus_after
#print axioms recordsInv_of_same
#print axioms recordsInv_one_slot
#print axioms connRst_rowsInvPlus_after
#print axioms TcpTopInvPlus.toRel
#print axioms TcpTopInvPlus.ofRel
#print axioms TcpTopInvPlus.of_step
#print axioms CallOblRecords.toCallObl
#print axioms callOblPlus_of_records
#print axioms recordsInv_step
#print axioms recordsInv_of_rows
#print axioms recordsInv_of_rows_eq
#print axioms recordsInv_gone
#print axioms lift_tuple
#print axioms lift_tuple_and

end TcpLayerTopRowsInvPlus
