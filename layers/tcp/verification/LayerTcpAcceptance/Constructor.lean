import LayerTcpAcceptance.HeapStorage

/-! # When the constructor gives a host

The release theorem speaks of the host the constructor gave, if it gave one: a constructor that never
gives a host would meet it. The text here closes that. `Taken` writes out what a program must bring, in
the lengths of its storage, and names no function of the code and no definition of the proofs.

It is this implementation's own rule, the one `memory::row_fits` and `memory::buffers_fit` run and
`Tcp::new` documents, and not one from outside: a wrong rule there would be the same here.

To prove: `GivesHosts startTcp`.

* `never_gives_refused`: false of a constructor that gives no host.
* `refuses_rows_refused`: false of one that gives none for a host with connections.
* `checks_nothing_refused`: false of one that gives a host on a receive buffer shorter than configured.
* `heap_taken`: `net`'s heap storage is taken; `short_not_taken`: a shorter receive buffer is not.

RFC 9293 has no rule on this: what storage a host needs is for this implementation to say. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpTop

set_option autoImplicit false

namespace TcpLayerAcceptance

section Text

variable {M Bf Rn Rw Ow : Type}

/-- A row the constructor takes. -/
structure RowTaken (mem : memory.Memory M Bf Rn Rw Ow) (config : memory.Config)
    (row : conn.Conn Bf Rn) : Prop where
  /-- The receive buffer has the configured octets, at most half of `usize::MAX`, and gives the window
  scale the configured size gives: the least shift, up to 14, that brings it to 65535 or less
  (RFC 7323 2.2 and 2.3). -/
  receive : ∃ b, mem.coreconvertAsRefSelf_BufferSliceU8Inst.as_ref row.recv_buffer.storage = ok b ∧
    config.receive_bytes.val ≤ b.length ∧ b.length ≤ Usize.max / 2 ∧
    ∀ shift < 14, b.length ≤ 65535 * 2 ^ shift ↔ config.receive_bytes.val ≤ 65535 * 2 ^ shift
  /-- The send buffer has the configured octets, at most half of `usize::MAX`. -/
  send : ∃ b, mem.coreconvertAsRefSelf_BufferSliceU8Inst.as_ref row.send_buffer.storage = ok b ∧
    config.send_bytes.val ≤ b.length ∧ b.length ≤ Usize.max / 2
  /-- The table of text that came early has the configured places. -/
  early : ∃ t, mem.coreconvertAsRefSelf_RunsSliceRunInst.as_ref row.early.rows = ok t ∧
    config.early_runs.val ≤ t.length
  /-- The table of ranges the peer acknowledged selectively has the configured places. -/
  sacked : ∃ t, mem.coreconvertAsRefSelf_RunsSliceRunInst.as_ref row.sacked.rows = ok t ∧
    config.runs.val ≤ t.length

/-- What the constructor must take, and all it may take. -/
structure Taken (mem : memory.Memory M Bf Rn Rw Ow) (config : memory.Config)
    (arenas : memory.Arenas M Bf Rn Rw Ow) : Prop where
  receive_bytes : config.receive_bytes.val ≤ Usize.max / 2
  send_bytes : config.send_bytes.val ≤ Usize.max / 2
  /-- A place for each connection, and every place that holds a row holds one that is taken. -/
  rows : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count arenas.rows = ok n ∧
    config.connections.val ≤ n.val ∧
    ∀ i : Usize, i.val < n.val → ∀ row,
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row arenas.rows i = ok (some row) →
      RowTaken mem config row
  /-- A place for each reset owed, at least one, and at most half of `usize::MAX`. -/
  resets : ∃ o, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref arenas.owed = ok o ∧
    config.resets.val ≤ o.length ∧ 0 < o.length ∧ o.length ≤ Usize.max / 2

end Text

/-- A constructor, on any storage. -/
abbrev Constructor := ∀ {M Bf Rn Rw Ow : Type}, memory.Memory M Bf Rn Rw Ow →
  TcpInit M Bf Rn Rw Ow → Result (Option (Tcp M Bf Rn Rw Ow))

/-- `new` returns on every input, and gives a host exactly for what must be taken: the key, the cookie
key and the device's MTU decide nothing. -/
def GivesHosts (new : Constructor) : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow) (_ : TcpStorageLaws mem)
    (_ : Counts mem) (c : TcpInit M Bf Rn Rw Ow),
    ∃ o, new mem c = ok o ∧ (o.isSome = true ↔ Taken mem c.config c.arenas)

/-! ## An input that is taken, and one that is not -/

private theorem heap_count :
    heapMem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count heapArenas.rows =
      ok 1#usize := by
  have read : heapMem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count heapArenas.rows =
    ((alloc.vec.Vec.Insts.CoreConvertAsRefSlice HeapRow).as_ref heapArenas.rows >>=
      fun s => ok (Slice.len s)) := rfl
  rw [read, show (alloc.vec.Vec.Insts.CoreConvertAsRefSlice HeapRow).as_ref heapArenas.rows =
    ok heapArenas.rows.slice from rfl, bind_tc_ok]
  refine congrArg ok (UScalar.eq_of_val_eq ?_)
  rw [Slice.len_val, Slice.length, heapArenas, Slice.from_val]
  rfl

private theorem heap_row :
    heapMem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row heapArenas.rows 0#usize =
      ok (some heapRow) := by
  have read : heapMem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row heapArenas.rows
      0#usize = ((alloc.vec.Vec.Insts.CoreConvertAsRefSlice HeapRow).as_ref heapArenas.rows >>=
        fun s => core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice _) s 0#usize) := rfl
  rw [read, show (alloc.vec.Vec.Insts.CoreConvertAsRefSlice HeapRow).as_ref heapArenas.rows =
    ok heapArenas.rows.slice from rfl, bind_tc_ok]
  show ok heapArenas.rows.slice[0#usize]? = ok (some heapRow)
  rfl

private theorem buffer_length : buffer4096.length = 4096 := by
  rw [← Slice.len_val, buffer4096_len]
  rfl

private theorem runs_length : noRuns.rows.length = 4 := by
  rw [Slice.length, noRuns, runRows, Slice.from_val, List.length_replicate]

theorem heap_taken : Taken heapMem heapInit.config heapInit.arenas := by
  have half : 4096 ≤ Usize.max / 2 := by scalar_tac
  have runs : 4 ≤ noRuns.rows.length := runs_length.ge
  refine
    { receive_bytes := half
      send_bytes := half
      rows := ⟨1#usize, heap_count, by decide, fun i below row found => ?_⟩
      resets := ⟨owed4, rfl, ?_⟩ }
  · obtain rfl : i = 0#usize := UScalar.eq_of_val_eq (Nat.lt_one_iff.mp below)
    obtain rfl := Option.some.inj (Library.ok_inj (heap_row.symm.trans found))
    exact
      { receive := ⟨buffer4096, rfl, buffer_length.ge, buffer_length ▸ half,
          fun _ _ => by rw [buffer_length]; rfl⟩
        send := ⟨buffer4096, rfl, buffer_length.ge, buffer_length ▸ half⟩
        early := ⟨noRuns.rows, rfl, runs⟩
        sacked := ⟨noRuns.rows, rfl, runs⟩ }
  · have four : owed4.length = 4 := by
      rw [Slice.length, owed4, Slice.from_val, List.length_replicate]
    rw [four]
    exact ⟨by decide, by decide, by omega⟩

/-- `heapInit` with one octet more to receive than its buffer holds. -/
def shortInit : TcpInit Unit (alloc.vec.Vec U8) (alloc.vec.Vec assemble.Run)
    (alloc.vec.Vec HeapRow) (alloc.vec.Vec Owed) :=
  { heapInit with config := { borrowConfig with receive_bytes := 4097#usize } }

theorem short_not_taken : ¬ Taken heapMem shortInit.config shortInit.arenas := by
  intro taken
  obtain ⟨n, count, -, rows⟩ := taken.rows
  obtain rfl := Library.ok_inj (heap_count.symm.trans count)
  obtain ⟨b, read, long, -⟩ := (rows 0#usize (by decide) heapRow heap_row).receive
  obtain rfl : buffer4096 = b := Library.ok_inj read
  rw [buffer_length] at long
  exact absurd long (by decide)

/-! ## Constructors that are refused -/

/-- Gives no host, whatever it is given. -/
def neverGives : Constructor := fun _ _ => ok none

theorem never_gives_refused : ¬ GivesHosts neverGives := by
  intro claim
  obtain ⟨o, made, gives⟩ := claim heapMem heap_laws heap_counts heapInit
  obtain rfl : none = o := Library.ok_inj made
  exact Bool.false_ne_true (gives.mpr heap_taken)

/-- The constructor, but no host is given that has a place for a connection. -/
def refusesRows : Constructor := fun mem c => do
  let n ← mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count c.arenas.rows
  if n = 0#usize then startTcp mem c else ok none

theorem refuses_rows_refused : ¬ GivesHosts refusesRows := by
  intro claim
  obtain ⟨o, made, gives⟩ := claim heapMem heap_laws heap_counts heapInit
  have refused : refusesRows heapMem heapInit = ok none := by
    show (heapMem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count heapArenas.rows >>=
      fun n => if n = 0#usize then startTcp heapMem heapInit else ok none) = ok none
    rw [heap_count, bind_tc_ok, ite_eq_right (by decide)]
  obtain rfl := Library.ok_inj (refused.symm.trans made)
  exact Bool.false_ne_true (gives.mpr heap_taken)

/-- Gives a host on whatever it is given, and checks nothing. -/
def checksNothing : Constructor := fun _ c =>
  ok (some { topHost with
    rows := c.arenas.rows, owed := c.arenas.owed, key := c.key, device_mtu := c.deviceMtu.val })

theorem checks_nothing_refused : ¬ GivesHosts checksNothing := by
  intro claim
  obtain ⟨o, made, gives⟩ := claim heapMem heap_laws heap_counts shortInit
  obtain rfl := Library.ok_inj made
  exact short_not_taken (gives.mp rfl)

end TcpLayerAcceptance
