import StackProofs.Top.Glue.PollNetTraceUdpSaw
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceIngressRead

/-! # The public receives on a reached state -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section Table

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- A write of one row that leaves its send queue keeps the table. -/
theorem UdpSocketOccupiedTable.rowWritten {udp : sockets.UdpMemory UM UE U P Rows Addr} {us us' : UdpSocks}
    {capacity slot : Usize} {row next : Socket U P} (table : UdpSocketOccupiedTable udp us capacity)
    (facade : us' = { us with udp := us'.udp })
    (write : UdpRowWritten udp.fictionet_layer_udpmemoryMemoryInst us.udp us'.udp slot row next)
    (tx : next.tx = row.tx) : UdpSocketOccupiedTable udp us' capacity := by
  obtain ⟨entries, read, length, count, all⟩ := table.backing
  rw [facade]
  refine ⟨write.count.trans table.rowCount, entries, read, length, count, fun i entry below here => ?_⟩
  have facts := all i entry below here
  cases state : entry.state <;> rw [state] at facts
  · refine ⟨facts.1, fun sock found => ?_⟩
    by_cases hit : i = slot
    · subst hit
      obtain rfl := Option.some.inj (Library.ok_inj (write.written.symm.trans found))
      rw [tx]; exact facts.2 row write.read
    · exact facts.2 sock ((write.other i hit).symm.trans found)
  · exact facts
  · exact facts

end Table

variable {p : PublicProfile} {before : p.State} {model : PublicModel p}

private theorem received_finish_nothing (slot : Usize) {row : Socket p.U p.P} {m : Meta} {pay run run' : Slice U8}
    {copied : fictionet_interface_datagrams_with_ports.Held Usize} :
    UdpFinishNothing (udpReceivedEvents slot row m pay run run' copied).pulls := by
  intro item here
  rcases List.mem_cons.mp here with rfl | here
  · rfl
  · rcases List.mem_cons.mp here with rfl | here
    · rfl
    · cases here

private theorem received_host_items (slot : Usize) {row : Socket p.U p.P} {m : Meta} {pay run run' : Slice U8}
    {copied : fictionet_interface_datagrams_with_ports.Held Usize} :
    UdpHostItems (udpReceivedEvents slot row m pay run run' copied).pulls := by
  intro item here
  rcases List.mem_cons.mp here with rfl | here
  · exact .inl ⟨_, rfl⟩
  · rcases List.mem_cons.mp here with rfl | here
    · exact .inr ⟨_, rfl⟩
    · cases here

/-- The first datagram of a row, taken. -/
theorem PublicCall.StepsSaw.udpTaken {handle : sockets.UdpHandle} {slot : Usize} {row : Socket p.U p.P}
    {back : Option (Socket p.U p.P) → p.Rows} {rx' : Queue p.U p.P} {m : Meta} {rest : List Meta} {met : Slice Meta}
    {pay : Slice U8}
    {call : PublicCall p before (before.withUdp (udpRowPut before.sockets.udp back { row with rx := rx' }))}
    (device : call.DeviceCalls []) (reached : PublicReached p before model)
    (head : UdpHeadFound p.udp before.sockets.udp handle slot row back m rest met pay)
    (popped : UdpHeadPopped p.udp row rx' rest met pay)
    (named : ∀ record, UdpRecvTaken p.udp before.sockets.udp handle record → call.UdpCallsOf model record)
    (ip : call.IpSteps [] := by exact rfl) : call.StepsSaw model := by
  have received := reached.udp.carrier.rows.received p.storage.udpLayer head popped
  obtain ⟨run, run', copied, record, _⟩ := received.recorded
  refine .udpRan (ip := ip) (passes := received_finish_nothing slot) device reached (run := (udpReceivedEvents slot row m pay run run' copied).ordinary)
    (named _ ⟨slot, row, back, m, rest, met, pay, rx', run, run', copied, head, record, rfl⟩)
    (received_host_items slot (row := row) (m := m) (pay := pay) (run := run) (run' := run') (copied := copied))
    (reached.udp.carrier.table.rowWritten rfl received.write rfl)
    (reached.udp.rooms.sameEntries rfl fun i old read => ?_) ⟨rfl, rfl, rfl⟩ fun q tagged st => ?_
  · by_cases hit : i = slot
    · subst hit
      obtain rfl := Option.some.inj (Library.ok_inj (received.write.read.symm.trans read))
      exact ⟨_, received.write.written, rfl, rfl, id⟩
    · exact ⟨old, (received.write.other i hit).trans read, rfl, rfl, id⟩
  have rows := udpRowsOkOfLawful p.storage.udpLayer.rows
  have bound : row.port ≠ 0#u16 := fun free => by
    have inside : slot.val < model.base.udpRows.val := by
      by_contra past
      cases Library.ok_inj (head.read.symm.trans (rows.past _ _ slot st.body.count (Nat.le_of_not_lt past)))
    obtain ⟨_, _, _, rx⟩ := (st.body.fifo slot row inside head.read).rx
    have none_ := rx.unbound free
    subst none_
    cases (view_det head.view rx.view).1
  exact st.datagram_taken rows received.write bound record

/-- Rows that read as they did. -/
theorem PublicCall.StepsSaw.udpSameRows {next : p.UdpTable} {call : PublicCall p before (before.withUdp next)}
    (device : call.DeviceCalls []) (reached : PublicReached p before model)
    (facade : next = { before.sockets.udp with udp := next.udp })
    (same_ : UdpRowsExtEq p.udp.fictionet_layer_udpmemoryMemoryInst before.sockets.udp.udp next.udp)
    (named : call.UdpCallsOf model (.ran [] []))
    (ip : call.IpSteps [] := by exact rfl) :
    call.StepsSaw model := by
  have rows := udpRowsOkOfLawful p.storage.udpLayer.rows
  refine .udpRan (ip := ip) device reached (run := []) (items := []) named (fun _ here => nomatch here)
    (reached.udp.carrier.table.framed rows facade (same_.sourceFrame _))
    (reached.udp.rooms.sameEntries (by rw [facade]) fun i row read => ⟨row, (same_.rowEq i).trans read, rfl, rfl, id⟩)
    (by rw [same_.sameFields]; exact ⟨rfl, rfl, rfl⟩) fun q tagged st => ⟨q, ?_⟩
  have framed := (st.framed rows (same_.sourceFrame _)).2 (by rw [same_.sameFields])
  simpa using framed

/-- A receive that found nothing. -/
theorem PublicCall.StepsSaw.udpNothing {next : p.UdpTable} {handle : sockets.UdpHandle}
    {why : sockets.udp.UdpRecvError} {call : PublicCall p before (before.withUdp next)}
    (device : call.DeviceCalls []) (reached : PublicReached p before model)
    (none_ : UdpNoHead p.udp before.sockets.udp handle why next)
    (named : call.UdpCallsOf model (.ran [] []))
    (ip : call.IpSteps [] := by exact rfl) : call.StepsSaw model := by
  cases none_ with
  | stale | missing => exact .udpStays device reached named ip
  | empty _ read access =>
    exact .udpSameRows (ip := ip) device reached rfl (.of_row_write_same p.storage.udpLayer.rows read access) named

#print axioms UdpSocketOccupiedTable.rowWritten
#print axioms PublicCall.StepsSaw.udpTaken
#print axioms PublicCall.StepsSaw.udpSameRows
#print axioms PublicCall.StepsSaw.udpNothing

end StackGlue.Poll
