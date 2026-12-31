import StackProofs.Acceptance.PublicNetStart
import StackProofs.Effect.Sockets.MemoryMatches
import StackProofs.Effect.Sockets.UdpQueuesLeft
import StackProofs.Lemmas.TcpNewMemory
import StackProofs.Top.Glue.PollInitialSockets

/-! # The memory of the rows that a program starts with

`SocketSet::new` refuses rows that have memory where a socket takes it at the open, and rows without where each keeps its
own. So the rows a program starts with are as its storage says. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec.HostCalls (rowPlaces)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {state : p.State} (start : PublicNetStart p state)
include start

private theorem PublicNetStart.tcpRowMemory {rows : Usize}
    (counted : p.tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count
      start.tcpArenas.rows = ok rows) {at_ : Usize} (inside : at_.val < rows.val) : ∃ atOpen, p.tcp.AT_OPEN = ok atOpen ∧
    ((rowPlaces p.tcp.fictionet_layer_tcpmemoryMemoryInst start.tcpArenas.rows at_.val).HasMemory ↔ atOpen = false) := by
  have laws := p.storage.tcpLayer
  obtain ⟨_, given, kept, -⟩ := TcpTop.new_rows_count_installed laws.rows start.tcpNew start.installed
  cases Library.ok_inj (counted.symm.trans given)
  obtain ⟨_, again, each⟩ := StackEffect.tcp_memory_matches_iff.mp (StackEffect.socketSet_new_memory start.socketsNew).1
  rw [(socket_set_new_fields start.socketsNew).tcpHostEq] at again each
  cases Library.ok_inj (kept.symm.trans again)
  obtain ⟨atOpen, when_, asked⟩ := each at_ inside
  obtain ⟨_, answers, tells⟩ := StackEffect.tcp_new_has_memory laws start.tcpNew start.installed at_
  cases Library.ok_inj (asked.symm.trans answers)
  exact ⟨atOpen, when_, by simp [← tells]⟩

/-- Where a socket takes its memory when it opens, no row has any at the start. -/
theorem PublicNetStart.tcpNoneYet (gives : p.tcp.AT_OPEN = ok true) (row : Nat) :
    ¬ (rowPlaces p.tcp.fictionet_layer_tcpmemoryMemoryInst start.tcpArenas.rows row).HasMemory := by
  intro has
  obtain ⟨at_, _, rfl, read⟩ := StackEffect.row_of_places has
  have rows := p.storage.tcpLayer.rows
  obtain ⟨count, counted, -⟩ := TcpTop.new_rows_count_installed rows start.tcpNew start.installed
  have inside : at_.val < count.val := by
    by_contra past
    cases Library.ok_inj (read.symm.trans (rows.2.2.1 _ count at_ counted (not_lt.mp past)))
  obtain ⟨_, when_, tells⟩ := start.tcpRowMemory counted inside
  cases Library.ok_inj (gives.symm.trans when_)
  cases tells.mp has

/-- Where a row keeps the memory it comes with, each has some at the start. -/
theorem PublicNetStart.tcpEachHas (keeps : p.tcp.AT_OPEN = ok false) (rows : Usize)
    (counted : p.tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count
      start.tcpArenas.rows = ok rows) (row : Nat) (inside : row < rows.val) :
    (rowPlaces p.tcp.fictionet_layer_tcpmemoryMemoryInst start.tcpArenas.rows row).HasMemory := by
  obtain ⟨at_, rfl⟩ : ∃ at_ : Usize, at_.val = row :=
    ⟨.ofNatCore row (inside.trans rows.hmax), UScalar.ofNatCore_val_eq _⟩
  obtain ⟨_, when_, tells⟩ := start.tcpRowMemory counted inside
  exact tells.mpr (Library.ok_inj (when_.symm.trans keeps))

/-- Where a socket takes its queues when it opens, no row has any at the start. -/
theorem PublicNetStart.udpNoneYet (gives : p.udp.AT_OPEN = ok true) (row : Usize) (sizes)
    (held : fictionet_layer_udp.Udp.queue_sizes p.udp.fictionet_layer_udpmemoryMemoryInst start.udp row = ok (some sizes)) :
    sizes = .NONE := by
  obtain ⟨rows, counted, each⟩ :=
    StackEffect.udp_memory_matches_iff.mp (StackEffect.socketSet_new_memory start.socketsNew).2.1
  rw [(socket_set_new_fields start.socketsNew).udpLayerEq] at counted each
  obtain ⟨_, read, -⟩ := StackEffect.udpQueueSizes_iff.mp held
  have inside : row.val < rows.val := by
    by_contra past
    cases Library.ok_inj (read.symm.trans (p.storage.udpLayer.rows.2.2.1 _ rows row counted (not_lt.mp past)))
  obtain ⟨_, _, when_, again, none_⟩ := each row inside
  cases Library.ok_inj (gives.symm.trans when_)
  cases Library.ok_inj (held.symm.trans again)
  obtain ⟨entries, payload⟩ := sizes
  simpa [fictionet_layer_udp.memory.QueueSizes.none, fictionet_layer_udp.memory.QueueSizes.NONE] using none_

end StackGlue.Poll
