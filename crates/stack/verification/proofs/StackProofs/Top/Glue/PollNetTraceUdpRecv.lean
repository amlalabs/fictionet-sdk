import StackProofs.Top.Glue.PollNetTraceUdpSaw
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceIngressRead
import UdpLayer.Top.SocketSizes

/-! # The public receives on a reached state -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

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
    ((udpReceive_steady p.storage.udpLayer head.access rx'
      (UdpLayerSim.SameMemory.popped popped.pop).rx).occupied reached.udp.carrier.table p.storage.udpLayer.rows)
    (reached.udp.rooms.sameEntries rfl fun i old read => ?_) ⟨rfl, rfl, rfl⟩ fun q tagged st => ?_
  · by_cases hit : i = slot
    · subst hit
      obtain rfl := Option.some.inj (Library.ok_inj (received.write.read.symm.trans read))
      exact ⟨_, received.write.written, rfl, rfl⟩
    · exact ⟨old, (received.write.other i hit).trans read, rfl, rfl⟩
  have rows := udpRowsOkOfLawful p.storage.udpLayer.rows
  have bound : row.port ≠ 0#u16 := fun free => by
    have inside : slot.val < model.udpRows.val := by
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
    ((UdpTableSteady.of_rows (by rw [facade]) (by rw [facade]) (by rw [facade])
      (UdpSplitRowsSame.aged ⟨same_.countEq, same_.rowEq⟩) (by rw [facade])).occupied reached.udp.carrier.table
      p.storage.udpLayer.rows)
    (reached.udp.rooms.sameEntries (by rw [facade]) fun i row read => ⟨row, (same_.rowEq i).trans read, rfl, rfl⟩)
    (by rw [facade, same_.sameFields]; exact ⟨rfl, rfl, rfl⟩) fun q tagged st => ⟨q, ?_⟩
  have framed := st.framed rows (same_.sourceFrame _)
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

#print axioms PublicCall.StepsSaw.udpTaken
#print axioms PublicCall.StepsSaw.udpSameRows
#print axioms PublicCall.StepsSaw.udpNothing

end StackGlue.Poll
