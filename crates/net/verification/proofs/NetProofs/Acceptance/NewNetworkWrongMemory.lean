import LinkLayer.Lemmas.ReadingPlaces
import NetProofs.Acceptance.Sample
import NetProofs.Acceptance.RowsRead
import StackProofs.Top.Glue.PollLinkPlacesKept

/-! # Networks on other memory do not meet the statement

The builders here are `native` whose `build` puts other memory in the network that `Builder::build`
gave. The rows of TCP: none, as a builder that leaves out the request for them has; and rows whose
receive buffer, scoreboard or table of sent packets' boundaries has another length. And the link's table of IPv4 neighbours: an empty one, as a builder that loses the block has. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll SameVec

set_option autoImplicit false

namespace NetAccept

/-- `native`, whose `build` changes the rows of TCP in the network that `Builder::build` gave. -/
def withRows (rows : alloc.vec.Vec HeapTcpRow → alloc.vec.Vec HeapTcpRow) : Makers.{1} :=
  { calls with build := fun driver heap later b h g device now => do
      let (answer, h, dev) ← native.build driver heap later b h g device now
      match answer with
      | .Ok net => ok (.Ok { net with sockets := { net.sockets with tcp := { net.sockets.tcp with
          host := { net.sockets.tcp.host with rows := { net.sockets.tcp.host.rows with table :=
            { net.sockets.tcp.host.rows.table with written := rows net.sockets.tcp.host.rows.table.written } } } } } }, h, dev)
      | .Err e => ok (.Err e, h, dev) }

/-- `f` of each row. -/
def each (f : HeapTcpRow → HeapTcpRow) (rows : alloc.vec.Vec HeapTcpRow) : alloc.vec.Vec HeapTcpRow :=
  alloc.vec.Vec.from (rows.slice.val.map f) (by rw [List.length_map]; scalar_tac)

theorem each_val (f : HeapTcpRow → HeapTcpRow) (rows : alloc.vec.Vec HeapTcpRow) :
    (each f rows).slice.val = rows.slice.val.map f :=
  alloc.vec.Vec.from_val _ _

/-- The row on a receive buffer of no octet. -/
def cut (row : HeapTcpRow) : HeapTcpRow :=
  { row with recv_buffer := { row.recv_buffer with storage := same 0#u8 0#usize } }

/-- The row with a scoreboard of no place. -/
def unscored (row : HeapTcpRow) : HeapTcpRow :=
  { row with sacked := { row.sacked with rows := same fictionet_layer_tcp.assemble.Run.EMPTY 0#usize } }

/-- The row with a table of sent packets' boundaries of no place. -/
def unflown (row : HeapTcpRow) : HeapTcpRow :=
  { row with flight := { row.flight with arena := some (same fictionet_layer_tcp.assemble.Run.EMPTY 0#usize) } }

/-- No row. -/
def none_ : alloc.vec.Vec HeapTcpRow := alloc.vec.Vec.from [] (by simp)

theorem none_val : none_.slice.val = [] := alloc.vec.Vec.from_val _ _

/-- The request for the rows of TCP is left out: the network has none. -/
def noRows := withRows fun _ => none_
/-- Every connection has a receive buffer of another length than asked for. -/
def shortBuffer := withRows (each cut)
/-- Every connection has a scoreboard of another length than the send buffer asks for. -/
def forgetsRuns := withRows (each unscored)
/-- Every connection has a table of sent packets' boundaries of another length than the send buffer asks for. -/
def shortFlights := withRows (each unflown)

private noncomputable abbrev H := sample false (bareCaps 1500#usize)

/-- The network such a builder gives has the changed rows of one. -/
private theorem with_ran {rows : alloc.vec.Vec HeapTcpRow → alloc.vec.Vec HeapTcpRow} {net : Network H} {h : Grants}
    (run : (withRows rows).build (quiet (bareCaps 1500#usize)) generous (noHeap Unit) (plain false) nothing ((), (), ()) false ⟨0#u64⟩ =
      ok (.Ok net, h, false)) :
    ∃ was, net.sockets.tcp.host.rows.table.written = rows was := by
  obtain ⟨⟨was, _, _⟩, -, ran⟩ := Library.bind_ok_inv run
  cases was with
  | Err _ => cases (Prod.mk.inj (Library.ok_inj ran)).1
  | Ok was =>
    obtain rfl := core.result.Result.Ok.inj (Prod.mk.inj (Library.ok_inj ran)).1
    exact ⟨_, rfl⟩

/-- What the statement says of the rows such a builder gives. -/
private theorem read {rows : alloc.vec.Vec HeapTcpRow → alloc.vec.Vec HeapTcpRow} (meets : NewNetworkMeets (withRows rows)) :
    ∃ was, (rows was).slice.val.length = 1 ∧
      ∀ (i : Usize) (row : HeapTcpRow), (rows was).slice.val[i.val]? = some row →
        row.recv_buffer.storage.slice.val.length = 65536 ∧ row.send_buffer.storage.slice.val.length = 65536 ∧
        row.sacked.rows.slice.val.length = 65536 / 1072 + 1 ∧
        ∃ flights, row.flight.arena = some flights ∧ flights.slice.val.length = 2 * (65536 / 17 + 2) := by
  obtain ⟨net, _, run⟩ := network meets (caps := bareCaps 1500#usize) (b := plain false) serves_bare few_good ⟨0#u64⟩
  obtain ⟨_, _, memory, -, -, new, start, on⟩ := started meets run
  obtain ⟨was, is⟩ := with_ran run
  obtain ⟨count, shown⟩ := rows_shown start new (congrArg (·.rows) on.tcpRows) (by rw [on.cookieKey]; rfl)
  refine ⟨was, is ▸ count, fun i row present => ?_⟩
  obtain ⟨asked, among, places, sizes, long⟩ := shown i row (is ▸ present)
  obtain rfl := List.eq_of_mem_replicate (List.mem_of_getElem? among : asked ∈ List.replicate 1 defaultTcp)
  obtain ⟨none_, -⟩ | ⟨-, places⟩ := sizes
  · cases Library.ok_inj ((noHeap_later _).symm.trans none_)
  rwa [places.receive, places.send, places.scoreboard, places.flights] at long

theorem noRows_refuted : ¬ NewNetworkMeets noRows := by
  intro meets
  obtain ⟨_, count, -⟩ := read meets
  rw [none_val] at count
  simp at count

theorem shortBuffer_refuted : ¬ NewNetworkMeets shortBuffer := by
  intro meets
  obtain ⟨was, count, rows⟩ := read meets
  rw [each_val] at count rows
  cases all : was.slice.val with
  | nil => rw [all] at count; simp at count
  | cons row rest =>
    obtain ⟨short, -⟩ := rows 0#usize (cut row) (by rw [all]; rfl)
    simp [cut, same_val] at short

theorem forgetsRuns_refuted : ¬ NewNetworkMeets forgetsRuns := by
  intro meets
  obtain ⟨was, count, rows⟩ := read meets
  rw [each_val] at count rows
  cases all : was.slice.val with
  | nil => rw [all] at count; simp at count
  | cons row rest =>
    obtain ⟨-, -, short, -⟩ := rows 0#usize (unscored row) (by rw [all]; rfl)
    simp [unscored, same_val] at short

theorem shortFlights_refuted : ¬ NewNetworkMeets shortFlights := by
  intro meets
  obtain ⟨was, count, rows⟩ := read meets
  rw [each_val] at count rows
  cases all : was.slice.val with
  | nil => rw [all] at count; simp at count
  | cons row rest =>
    obtain ⟨-, -, -, flights, given, long⟩ := rows 0#usize (unflown row) (by rw [all]; rfl)
    obtain rfl := Option.some.inj given
    simp [same_val] at long

/-! ## The link -/

/-- The block for the link's IPv4 neighbours is lost, and the link stands on an empty table. -/
def losesNeighbours : Makers.{1} :=
  { calls with build := fun {_ G _ _ _} driver heap later b h g device now => do
      let (answer, h, dev) ← native.build driver heap later b h g device now
      match answer with
      | .Ok net => ok (.Ok ({ net with iface := { net.iface with core := { net.iface.core with
          stack := { net.iface.core.stack with link := { net.iface.core.stack.link with
            neighbours := alloc.vec.Vec.new fictionet_layer_link.Neighbour } } } } } :
            HeapNet _ G), h, dev)
      | .Err e => ok (.Err e, h, dev) }

theorem losesNeighbours_refuted : ¬ NewNetworkMeets losesNeighbours := by
  intro meets
  obtain ⟨net, _, run⟩ := network meets (caps := bareCaps 1500#usize) (b := plain false) serves_bare few_good ⟨0#u64⟩
  obtain ⟨link, _, _, new, -, -, start, on⟩ := started meets run
  have none_left : net.iface.core.stack.link.neighbours.val.length = 0 := by
    obtain ⟨⟨was, _, _⟩, -, ran⟩ := Library.bind_ok_inv run
    cases was with
    | Err _ => cases (Prod.mk.inj (Library.ok_inj ran)).1
    | Ok was =>
      obtain rfl := core.result.Result.Ok.inj (Prod.mk.inj (Library.ok_inj ran)).1
      rfl
  have places := congrArg (·.neighbours) start.link_places
  have asked := congrArg List.length new.neighbours
  rw [on.linkArenas, LinkLayerTop.reading_neighbours] at places
  simp [neighboursFor] at asked
  exact absurd (none_left.symm.trans (places.trans asked)) (by decide)

#print axioms noRows_refuted
#print axioms shortBuffer_refuted
#print axioms shortFlights_refuted
#print axioms losesNeighbours_refuted

end NetAccept
