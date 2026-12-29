import NetProofs.Acceptance.BindGrows
import NetProofs.Acceptance.HeapWitness
import NetProofs.Acceptance.Sample
import NetProofs.Acceptance.StartReads
import NetProofs.Lemmas.Calls.UdpRowHeld
import StackProofs.Top.Glue.PollNetTraceUdpRowWidth
import UdpLayer.Top.New
import UdpLayer.Top.NewFacts

/-! # A table that keeps to its first rows does not meet the statement

`neverAsks` binds while a row is free, and answers `Full` when none is, without a request to the heap. It meets the
clause of `RefusalsMeet` on `Full`. It is tried on a network made for no UDP socket, with the premise that `native`
makes one. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetCalls SameVec

set_option autoImplicit false

namespace NetAccept

open Classical in
noncomputable def neverAsks : OpenCalls :=
  { nativeOpens with
    bindUdpWith := fun p _ into n at_ options =>
      if UdpRoom n then nativeOpens.bindUdpWith p into n at_ options else ok (.Err .Full, n) }

/-- `few`, with no UDP socket. -/
private def noUdp : NetLimits := { few with udp := { few.udp with sockets := 0#usize } }

private theorem no_udp_good : Good noUdp := by
  refine ⟨few_good.1, ?_, ?_⟩
  · unfold Fits noticesFor neighboursFor messageBytesFor reassemblyFor dataFor noUdp few; simp only [UScalar.ofNatCore_val_eq]; scalar_tac
  · unfold RowsNumbered sizesOf noUdp few; simp only [UScalar.ofNatCore_val_eq]; scalar_tac

/-- A network with no row for a UDP socket. -/
private theorem without_udp (right : NewNetworkMeets native.{1}) :
    ∃ n : NetOf (heapOf false (quiet (bareCaps 1500#usize)) counted_grows), Reached n ∧
      n.sockets.udp.entries.written.slice.val = [] ∧
      n.sockets.udp.queue_entries.val = 2 ∧ n.sockets.udp.queue_bytes.val = 1500 := by
  obtain ⟨_, _, _, -, logged, told, starts⟩ := right.build (quiet (bareCaps 1500#usize)) generous _
    generous_keeps counted counted_grows (limited noUdp) nothing (0, 0) false _ rfl ⟨0#i64⟩
  obtain ⟨net, rfl⟩ := nothing_wrong told serves_bare no_udp_good (none_refused logged)
  obtain ⟨_, _, memory, -, -, new, -, start, asked⟩ := starts net rfl
  obtain ⟨_, reached, -⟩ := public_net_udp_rows_fit start (.nil _)
  have table := NetCalls.udp_table_of reached
  refine ⟨net, ⟨_, _, ⟨start⟩, ⟨.nil _⟩⟩, ?_, ?_⟩
  · obtain ⟨_, _, _, _, _, _, -, -, -, -, -, -, times, -⟩ := new.udpRows
    have none_ : memory.udp_rows.table.written.slice.val = [] := times
    have count := (UdpLayerTop.udp_new_rows _ (NetCalls.owned_udp_lawful false counted).rows _ _ _ _ start.udpNew
      (by rw [asked.udpRows]; exact thenOk (NetCalls.on_heap_as_ref _) rfl)).1
    rw [← (host_shown start).2] at count
    obtain ⟨_, read, length, -⟩ := table.backing
    cases Library.ok_inj ((NetCalls.table_as_ref net.sockets.udp.entries).symm.trans read)
    refine List.eq_nil_of_length_eq_zero (length.trans ?_)
    rw [← Library.ok_inj (count.symm.trans table.rowCount)]
    exact congrArg List.length none_
  · obtain ⟨_, told, entries, octets⟩ := (socket_set_new_fields start.socketsNew).udpTold
    cases Library.ok_inj ((UdpLayerSim.udp_new_tells_config start.udpNew).symm.trans told)
    rw [asked.udpSizes] at entries octets
    exact ⟨congrArg (·.val) entries, congrArg (·.val) octets⟩

theorem neverAsks_refuted (right : NewNetworkMeets native.{1}) : ¬ BindGrows neverAsks := by
  intro grows
  obtain ⟨n, reached, empty, entries, octets⟩ := without_udp right
  have noRoom : ¬ UdpRoom n := by
    rintro ⟨_, e, read, held, -⟩
    cases Library.ok_inj ((NetCalls.table_as_ref n.sockets.udp.entries).symm.trans read)
    rw [empty] at held
    cases held
  have none_ : n.sockets.udp.entries.written.len.val = 0 := congrArg List.length empty
  rcases grows (into := ⟨ok⟩) (at_ := { address := none, port := .Number 7#u16 }) (options := ⟨none, .Want⟩)
    counted_counts reached (ite_eq_right noRoom) with more | many | many | many
  · exact lt_irrefl _ more
  all_goals scalar_tac

#print axioms neverAsks_refuted

end NetAccept
