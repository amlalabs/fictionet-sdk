import NetProofs.Lemmas.Calls.GrowTcp
import NetProofs.Lemmas.Calls.OwnedMemory
import NetProofs.Lemmas.Calls.QueueMemory
import NetProofs.Lemmas.Calls.SetOf
import StackProofs.Effect.Sockets.UdpQueuesLeft
import StackProofs.Lemmas.OwnedSocketSetNew
import StackProofs.Lemmas.OwnedTcpNew
import StackProofs.Lemmas.OwnedUdpNew
import StackProofs.Lemmas.TcpNewMemory
import StackProofs.Top.SocketLayout
import TcpLayer.Top.Calls.InUse
import TcpLayer.Top.Calls.PlaceOfRow
import UdpLayer.Top.InUse
import UdpLayer.Top.NewRowsUnbound
import UdpLayer.Top.NewWas

/-! # What `build::set_of` answers on new heap memory

`set_of` makes both transport layers and the socket set, on memory already
allocated. On new memory for the limits it always answers.

That `Builder::build` takes such memory from the heap, or answers its refusal, is in `NetProofs/Top/Calls/Build.lean`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open NetAccept
open StackEffect StackEffect.StorageSliceVec
open TcpProtoSpec.HostCalls (MemoryHas)
open StackTop.SocketLayout (Valid)

set_option autoImplicit false

namespace NetCalls

/-- Each row of a table was made for a socket that is asked for. -/
private theorem asked_of {B T : Type} {good : B → T → Prop} {asked : List B} {table : List T}
    (rows : List.Forall₂ good asked table) {row : T} (member : row ∈ table) : ∃ one ∈ asked, good one row := by
  obtain ⟨i, below, rfl⟩ := List.mem_iff_getElem.mp member
  exact ⟨_, List.getElem_mem (rows.length_eq ▸ below), rows.get _ below⟩

/-- The buffers of a group are those of a group of the limits. -/
private theorem group_of {B : Type} {groups : Slice (Usize × B)} {one : B} (member : one ∈ eachOf groups) :
    ∃ group ∈ groups.val, group.2 = one := by
  obtain ⟨group, here, is⟩ := List.mem_flatMap.mp member
  exact ⟨group, here, (List.mem_replicate.mp is).2.symm⟩

variable {A G : Type} {later : fictionet_net.iface.heap.Heap G A} {limits : NetLimits} {g : G × G} {memory : HeapMemory A G}

/-- Each row at the start has the places it starts with. -/
private theorem new_rows (fresh : NewMemory later limits g memory) {at_ : Usize} {row}
    (read : (onHeapRows _ _ _).row memory.tcp_rows at_ = ok (some row)) : ∃ asked places, StartPlaces later asked places ∧
      MemoryHas (ownedTcp later).fictionet_layer_tcpmemoryMemoryInst row.recv_buffer.storage row.send_buffer.storage
        row.early.rows row.sacked.rows (memoryPlaces places) := by
  rw [on_heap_row] at read
  obtain ⟨asked, -, new⟩ := asked_of fresh.tcpRows.1 (List.mem_of_getElem? (Library.ok_inj read))
  obtain ⟨places, start, made⟩ := new.made
  obtain ⟨_, again, on⟩ := closed_on places
  cases Library.ok_inj (again.symm.trans made)
  refine ⟨asked, places, start, ?_⟩
  rw [on.receive, on.send, on.early, on.sacked]
  exact new_row_memory_has _

/-- Each row of the new TCP layer has memory, or none on a heap with memory to give later. -/
private theorem new_tcp_memory (grows : Grows later) (fresh : NewMemory later limits g memory) {config owed key cookieKey made host}
    (new : fictionet_layer_tcp.Tcp.new (ownedTcp later).fictionet_layer_tcpmemoryMemoryInst config
      { rows := memory.tcp_rows, owed } key = ok (some made))
    (installed : TcpLayerTopStart.InstallsCookieKey (ownedTcp later).fictionet_layer_tcpmemoryMemoryInst made host cookieKey)
    (i : Usize) (inside : i.val < memory.tcp_rows.table.written.slice.length) :
    ∃ atOpen, (ownedTcp later).AT_OPEN = ok atOpen ∧
      fictionet_layer_tcp.Tcp.has_memory (ownedTcp later).fictionet_layer_tcpmemoryMemoryInst host i = ok !atOpen := by
  have laws := owned_tcp_lawful grows
  have read := (on_heap_row memory.tcp_rows i).trans (congrArg ok (List.getElem?_eq_getElem inside))
  obtain ⟨_, _, start, has⟩ := new_rows fresh read
  obtain ⟨whether, answers, tells⟩ := tcp_new_has_memory laws new installed i
  rw [TcpTop.row_has_places laws read has] at tells
  rw [owned_tcp_at_open, answers]
  rcases start with ⟨gives, rfl⟩ | ⟨keeps, sized⟩
  · exact ⟨true, gives, congrArg ok (Bool.eq_false_iff.mpr fun yes => by
      simpa [memoryPlaces, TcpProtoSpec.HostCalls.RowPlaces.HasMemory] using tells.mp yes)⟩
  · exact ⟨false, keeps, congrArg ok (tells.mpr (.inr (.inr ((Nat.succ_pos _).trans_eq sized.scoreboard.symm))))⟩

/-- Each row of the new UDP layer has queues, or none on a heap with memory to give later. -/
private theorem new_udp_memory (fresh : NewMemory later limits g memory) (valid : Valid (sizesOf limits)) {acquire : Bool}
    {cfg host udp} (new : fictionet_layer_udp.Udp.new (ownedUdp acquire later).fictionet_layer_udpmemoryMemoryInst cfg host
      { rows := memory.udp_rows, addresses := memory.udp_addresses } = ok (some udp)) (i : Usize)
    (inside : i.val < memory.udp_rows.table.written.slice.length) :
    ∃ atOpen sizes, (ownedUdp acquire later).AT_OPEN = ok atOpen ∧
      fictionet_layer_udp.Udp.queue_sizes (ownedUdp acquire later).fictionet_layer_udpmemoryMemoryInst udp i =
        ok (some sizes) ∧ fictionet_layer_udp.memory.QueueSizes.none sizes = ok atOpen := by
  have laws := (owned_udp_lawful acquire later).rows
  obtain ⟨_, counted, -, closes⟩ := UdpLayerTop.udp_new_closes laws new
  cases Library.ok_inj ((on_heap_count _).symm.trans counted)
  have read := (closes i ((Slice.len_val _).symm ▸ inside)).2 _
    ((on_heap_row _ i).trans (congrArg ok (List.getElem?_eq_getElem inside)))
  obtain ⟨_, was, kept⟩ := UdpLayerTop.udp_new_rows_sizes _ laws new read
  obtain ⟨_, member, was⟩ := asked_of fresh.udpRows.1 (List.mem_of_getElem? (Library.ok_inj ((on_heap_row _ _).symm.trans was)))
  obtain ⟨sizes, start, rfl⟩ := was.made
  have held := udpQueueSizes_iff.mpr ⟨_, read, UdpHasQueues.holds (kept sizes (empty_queue_sizes _))⟩
  rw [owned_udp_at_open]
  rcases start with ⟨gives, rfl⟩ | ⟨keeps, rfl⟩
  · exact ⟨true, _, gives, held, by simp [fictionet_layer_udp.memory.QueueSizes.none]⟩
  · obtain ⟨group, here, rfl⟩ := group_of member
    exact ⟨false, _, keeps, held, by
      simp [fictionet_layer_udp.memory.QueueSizes.none, (StackAccept.udpBuffersFit_iff.mp (valid.2.2 group here)).1]⟩

/-- The buffers of each TCP row are ones the layer takes. -/
private theorem new_tcp_half (valid : Valid (sizesOf limits)) {row : HeapTcpRow}
    (new : ∃ asked ∈ eachOf limits.tcp, NewTcpRow later asked row) :
    row.recv_buffer.storage.slice.length ≤ Usize.max / 2 ∧ row.send_buffer.storage.slice.length ≤ Usize.max / 2 := by
  obtain ⟨_, member, new⟩ := new
  obtain ⟨group, here, rfl⟩ := group_of member
  obtain ⟨places, start, made⟩ := new.made
  obtain ⟨_, again, on⟩ := closed_on places
  cases Library.ok_inj (again.symm.trans made)
  rw [on.receive, on.send]
  refine .imp (SameVec.same_length _ _).trans_le (SameVec.same_length _ _).trans_le ?_
  rcases start with ⟨-, rfl⟩ | ⟨-, places⟩
  · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  · rw [places.receive, places.send]
    simpa [StackAccept.TcpMisfit] using valid.2.1 group here

/-- And so are the queues of each UDP row. -/
private theorem new_udp_fits (valid : Valid (sizesOf limits)) {row : HeapUdpRow}
    (new : ∃ asked ∈ eachOf limits.udp, NewUdpRow later asked row) :
    ∃ sizes, UdpLayerTop.SizesFit sizes ∧ row = emptySocket sizes := by
  obtain ⟨_, member, new⟩ := new
  obtain ⟨group, here, rfl⟩ := group_of member
  obtain ⟨sizes, start, rfl⟩ := new.made
  refine ⟨sizes, ?_, rfl⟩
  rcases start with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · simpa [fictionet_layer_udp.memory.QueueSizes.NONE] using UdpLayerTop.SizesFit.none
  · exact (StackAccept.udpBuffersFit_iff.mp (valid.2.2 group here)).2

/-- **`set_of` answers on new heap memory for any limits the layers take**: a socket set exactly when the rows can be
numbered. For any other, `Builder::layout` refuses first. -/
theorem set_of_answers (acquire : Bool) (grows : Grows later) {need : sockets.layout.SocketLayout}
    (fresh : NewMemory later limits g memory) (valid : Valid (sizesOf limits)) (tcp : need.tcp.val = (eachOf limits.tcp).length)
    (udp : need.udp.val = (eachOf limits.udp).length) (keys : fictionet_net.iface.build.SetKeys) :
    ∃ made, fictionet_net.iface.build.set_of (ownedTcp later) (ownedUdp acquire later) (sizesOf limits) need memory keys =
        ok made ∧ (made.isSome ↔ RowsNumbered limits) := by
  obtain ⟨tcpRows, tcpOwed, tcpEntries, udpRows, udpAddresses, udpEntries⟩ := memory
  have new_ := fresh
  obtain ⟨⟨newTcp, -⟩, owed, ⟨tcpCount, tcpIs, tcpNew⟩, ⟨newUdp, -⟩, -, rfl, ⟨udpCount, udpIs, udpNew⟩⟩ := fresh
  cases UScalar.eq_of_val_eq (tcpIs.trans tcp.symm)
  cases UScalar.eq_of_val_eq (udpIs.trans udp.symm)
  cases owed.same
  cases tcpNew.same
  cases udpNew.same
  have tcpLength := newTcp.length_eq.symm.trans tcp.symm
  have udpLength := newUdp.length_eq.symm.trans udp.symm
  unfold RowsNumbered
  rw [← tcp, ← udp]
  let tcpMem := (ownedTcp later).fictionet_layer_tcpmemoryMemoryInst
  let udpMem := (ownedUdp acquire later).fictionet_layer_udpmemoryMemoryInst
  obtain ⟨tcpMade, tcpRun, tcpSome, tcpRows⟩ := tcp_new_answers (mem := tcpMem) (owned_tcp_lawful grows)
    (TcpTop.blanket_counts _ _ (on_heap_lawful _ _ _)) rfl rfl (config := ⟨need.tcp, limits.resets⟩) (rows := tcpRows)
    (fun _ member => new_tcp_half valid (asked_of newTcp member)) tcpLength
    ((on_heap_count _).trans (congrArg ok (UScalar.eq_of_val_eq ((Slice.len_val _).trans tcpLength)))) (on_heap_row _) keys.isn.seed
  cases tcpMade with
  | none =>
    refine ⟨none, set_of_tcp_refused tcpRun, ?_⟩
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff] at tcpSome ⊢
    exact fun numbered => tcpSome ⟨valid.1, numbered.2.2⟩
  | some tcp =>
  have tcpFree := TcpLayerTopStart.tcp_new_not_in_use _ (owned_tcp_lawful grows).rows tcpRun
  obtain ⟨host, installed, hostRows, hostFree⟩ : ∃ host,
      TcpLayerTopStart.InstallsCookieKey tcpMem tcp host (keys.cookie.map (·.seed)) ∧
      host.rows = tcp.rows ∧ fictionet_layer_tcp.stream.Tcp.in_use tcpMem host = ok false := by
    cases keys.cookie with
    | none => exact ⟨tcp, rfl, rfl, tcpFree⟩
    | some k =>
      obtain ⟨keyed, run, rows, free⟩ := TcpLayerTopStart.set_cookie_key_in_use tcpMem tcp k
      exact ⟨keyed, run, rows, free.trans tcpFree⟩
  obtain ⟨udp, udpRun, udpRows⟩ := udp_new_answers (mem := udpMem) (owned_udp_bootstrap acquire later) rfl rfl rfl
    (owned_udp_lawful acquire later).simRows ⟨need.udp⟩ (rows := udpRows)
    (fun _ member => new_udp_fits valid (asked_of newUdp member)) udpLength
    ((on_heap_count _).trans (congrArg ok (UScalar.eq_of_val_eq ((Slice.len_val _).trans udpLength)))) (on_heap_row _)
    keys.udp_ports.seed
  have udpFree := UdpLayerTop.udp_new_not_in_use udpMem (owned_udp_lawful acquire later).rows udpRun
  obtain ⟨setMade, setRun, meaning⟩ := socket_set_new_answers (tcpMem := ownedTcp later) (udpMem := ownedUdp acquire later)
    0#u32 (tcp := host) (udp := udp) (hostRows ▸ tcpRows tcp rfl)
    (table_as_mut ⟨SameVec.same sockets.TcpEntry.EMPTY need.tcp, need.tcp⟩) rfl udpRows
    (table_as_mut ⟨SameVec.same sockets.UdpEntry.EMPTY need.udp, need.udp⟩) rfl hostFree udpFree
    (fun i inside => new_tcp_memory grows new_ tcpRun installed i (inside.trans_eq tcpLength.symm))
    (fun i inside => new_udp_memory new_ valid udpRun i (inside.trans_eq udpLength.symm))
  split at meaning
  next small =>
    obtain ⟨set, rfl⟩ := meaning
    exact ⟨some set, set_of_layers_made (made := .Ok set) tcpRun installed udpRun setRun,
      fun _ => ⟨small.1, small.2, (tcpSome.mp rfl).2⟩, fun _ => rfl⟩
  next big =>
    subst meaning
    refine ⟨none, set_of_layers_made (made := .Err .TooManyRows) tcpRun installed udpRun setRun, ?_⟩
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    exact fun numbered => big ⟨numbered.1, numbered.2.1⟩

end NetCalls
