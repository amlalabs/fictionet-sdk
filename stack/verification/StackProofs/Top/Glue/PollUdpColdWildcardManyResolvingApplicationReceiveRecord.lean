import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingApplicationReceiveBody
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingOrdinaryTable

/-! # One datagram taken by the application while IPv6 lookups are active -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- A datagram taken at the actual sockets. Every send queue, tracked wildcard,
lookup and owed refusal stays. -/
theorem ColdWildcardResolvingHistory.At.datagram_taken {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (udpMemOf udp)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {history : ColdWildcardResolvingHistory} {set : Sockets} {us' : UdpSocks} {handle : sockets.UdpHandle}
    {slot : Usize} {row : Socket U P} {m : Meta} {rest : List Meta} {met : Slice Meta} {pay : Slice U8}
    {rx' : Queue U P} (initial : history.At udp c₀ facts₀ n set)
    (taken : UdpDatagramTaken udp set.udp us' handle slot row m rest met pay rx') :
    ∃ run run' copied, UdpReceiveRecord (udpMemOf udp) slot row rx' m pay run run' copied ∧
      (∀ t ∈ history.base.tracked, t.Kept (udpMemOf udp) set.udp.udp.rows us'.udp.rows) ∧
      (history.next (udpReceivedEvents slot row m pay run run' copied) history.base.tracked
        history.base.refusal history.lookups []).At udp c₀ facts₀ n { set with udp := us' } := by
  have rows := udpRowsOkOfLawful storage.rows
  obtain ⟨count, logged, q, tagged, st⟩ := initial
  have inside : slot.val < n.val := by
    by_contra past
    cases Library.ok_inj (taken.write.read.symm.trans (rows.past _ _ slot st.body.count (Nat.le_of_not_lt past)))
  obtain ⟨_, ⟨es, met₀, pay₀, rx⟩, _⟩ := st.body.fifo slot row inside taken.write.read
  obtain ⟨rfl, rfl, rfl⟩ := view_det taken.before rx.view
  have bound : row.port ≠ 0#u16 := fun free => by cases rx.unbound free
  have datagram := rx.datagrams m List.mem_cons_self
  obtain ⟨run, _, octets⟩ := front_run_view _ (udpMemOf udp).coreconvertAsMutSelf_MetaSliceMetaInst _
    (udpMemOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst taken.before
  have room : m.offset.val + m.len.val ≤ pay.length :=
    UdpRing.layout_bounds taken.before.layout (UdpQueue.run m) (List.mem_map.2 ⟨m, List.mem_cons_self, rfl⟩)
  have size : m.len.val ≤ run.length := by
    change _ ≤ run.val.length
    rw [octets, octetsOf, List.length_take, List.length_drop]
    simp only [Slice.length] at room
    omega
  obtain ⟨copied, rx₁, run', received⟩ := receive_spec _ (udpMemOf udp).coreconvertAsMutSelf_MetaSliceMetaInst _
    (udpMemOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst row slot run taken.before datagram size
  obtain ⟨left, pop, same_⟩ := socket_receive_pop received.receive
  obtain rfl := Library.ok_inj (pop.symm.trans taken.pop)
  obtain rfl : rx₁ = left := congrArg Socket.rx same_
  have record : UdpReceiveRecord (udpMemOf udp) slot row rx₁ m pay run run' copied :=
    ⟨octets, received.receive, received.held, received.tells⟩
  -- The same step on the table without the lookups, which are then put back.
  obtain ⟨p, cleared, stP⟩ := st.ready rows
  obtain ⟨p', cleared', write⟩ := cleared.row_written rows taken.write rfl
  obtain ⟨recordP, events⟩ := record.clear (history.lookups slot)
  have write : UdpRowWritten (udpMemOf udp) p p' slot ((history.lookups slot).clear row)
      { (history.lookups slot).clear row with rx := rx₁ } := by
    cases l : history.lookups slot <;> (rw [l] at write; exact write)
  have boundP : ((history.lookups slot).clear row).port ≠ 0#u16 := by
    cases history.lookups slot <;> exact bound
  obtain ⟨udp', runs, kept, body, sound⟩ := stP.body.datagram_taken rows stP.run stP.kept write boundP recordP
  rw [events] at runs kept body
  have errorP : p'.send_error = p.send_error := by rw [write.fields]
  have error : us'.udp.send_error = set.udp.udp.send_error := by rw [taken.write.fields]
  refine ⟨run, run', copied, record, fun t ht =>
    (stP.body.kept_of_sameTx (write.sameTx rows rfl rfl) t ht).put_back cleared cleared', ?_, ?_,
    { q with res := { q.res with udp := udp' } }, tagged, ?_⟩
  · change us'.count = n; rw [taken.fields]; exact count
  · change ColdWildcardLookupsLogged history.base.tracked history.lookups (history.log ++ [])
    rw [List.append_nil]; exact logged
  · exact ColdWildcardManyOwingState.of_ready rows
      ⟨runs, kept, body.config.send_error, body, fun free => sound (stP.slotSound (errorP.symm.trans free))⟩
      cleared' st.body.lookupHead fun free => st.lookupSound (error.symm.trans free)

#print axioms ColdWildcardResolvingHistory.At.datagram_taken

end StackGlue.Poll
