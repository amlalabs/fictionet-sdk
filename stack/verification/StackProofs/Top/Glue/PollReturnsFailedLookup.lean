import StackProofs.Top.Glue.PollReturnsUdpDrain
import StackProofs.Top.Glue.PollReturnsSteps
import StackProofs.Top.Glue.PollPublicPollJoinRxTcp
import FictionetStack.Groups.sockets_udp_UdpSockets_note_icmp

/-! # A failed IPv6 lookup is told to both transports

TCP fails the connections that wait for it. UDP takes back each datagram that waited for it, one at
a time, and the loop notes the error on each socket. Each turn takes a datagram off a queue. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue UdpLayerNoHangs

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {m : PublicModel p} {one : p.TcpTable}
local notation "UdpMem" => p.udp.fictionet_layer_udpmemoryMemoryInst

theorem TcpTableLive.failed_v6 (live : TcpTableLive p m one) (now hop : U64) (some_ : hop ≠ 0#u64) :
    ∃ next, fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6
      p.tcp.fictionet_layer_tcpmemoryMemoryInst one.host now hop = ok next ∧
        TcpTableLive p m { one with host := next } := by
  obtain ⟨_, _, rel⟩ := live
  obtain ⟨next, _, run, after⟩ := tcp_lookup_failed_grows now hop some_ rel
  suffices own : ∃ host, fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6
      p.tcp.fictionet_layer_tcpmemoryMemoryInst one.host now hop = ok host ∧ tcpAtMtu host m.base.mtu = next by
    obtain ⟨host, own, rfl⟩ := own
    exact ⟨host, own, _, _, after⟩
  change fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6
    p.tcp.fictionet_layer_tcpmemoryMemoryInst (tcpAtMtu one.host m.base.mtu) now hop = ok next at run
  unfold fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6 at run ⊢
  dsimp only [tcpAtMtu] at run
  obtain ⟨count, counts, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨rows, owed⟩, loop, run⟩ := Library.bind_ok_inv run
  rw [counts, Std.bind_ok, loop, Std.bind_ok]
  exact ⟨_, rfl, Library.ok_inj run⟩

section Udp

variable {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr}

/-- UDP fails the sockets that wait for the lookup, and takes one of their datagrams back. -/
private theorem udp_failed_reads (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {n : Usize}
    {u : Udp UM U P Rows Addr} (table : UdpTableReads mem n u) (now hop : U64) :
    ∃ next, Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6 mem u now hop = ok next ∧
      UdpTableReads mem n next := by
  obtain ⟨after, read, count, run⟩ := failed_resolution_effect mem laws u now hop n table.count
  have marked : UdpTableReads mem n { u with rows := after } := by
    refine ⟨count, fun i sock inside row => ?_, table.addresses, table.bootstrap⟩
    rw [read i inside] at row
    obtain ⟨o, old, row⟩ := Library.bind_ok_inv row
    cases o with
    | none => cases Library.ok_inj row
    | some before =>
      obtain rfl := Option.some.inj (Library.ok_inj row)
      obtain ⟨es, met, pay, view⟩ := table.views i before inside old
      have alike : (markResolutionFailed hop before).tx = before.tx := by
        unfold markResolutionFailed; split <;> (try split) <;> rfl
      exact ⟨es, met, pay, by rw [alike]; exact view⟩
  cases owed : u.send_error with
  | none =>
    obtain ⟨next, queued, scanned⟩ := udp_queue_failed_scanned laws marked owed
    exact ⟨next, run.trans queued, scanned.table⟩
  | some _ =>
    refine ⟨{ u with rows := after }, run.trans ?_, marked⟩
    unfold Udp.queue_failed_v6
    simp [owed, core.option.Option.is_some]

/-- One pull of an owed refusal, as the loop makes it. -/
private theorem pull_owed_lowers (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {n : Usize}
    {u : Udp UM U P Rows Addr} (table : UdpTableReads mem n u)
    {why : fictionet_interface_datagrams.SendRefusal} (owed : u.send_error = some why) (now : U64) :
    ∃ answer next, Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull
      mem u now = ok (answer, next) ∧ UdpTableReads mem n next ∧
        2 * burst mem n next + errs next < 2 * burst mem n u + errs u := by
  obtain ⟨_, next, once, scanned⟩ := pull_owed_returns laws table owed now
  unfold sockets.udp.pull_once at once
  obtain ⟨⟨answer, next'⟩, pull, once⟩ := Library.bind_ok_inv once
  simp only [uncurry_apply_pair] at once
  have there : next' = next := by
    cases answer <;> exact (Library.ok_pair_inj once).2
  subst there
  refine ⟨answer, next', pull, scanned.table, ?_⟩
  have owes : errs u = 1 := by unfold errs; rw [owed]
  have most := errs_le next'
  rcases scanned.fewer with ⟨none_, alike⟩ | less
  · have zero : errs next' = 0 := by unfold errs; rw [none_]
    omega
  · omega

end Udp

private theorem note_icmp_returns (table : p.UdpTable) (at_ : Usize)
    (message : fictionet_interface_datagrams.IcmpMessage) :
    ∃ next, sockets.udp.UdpSockets.note_icmp p.udp table at_ message = ok next ∧ next.udp = table.udp := by
  obtain ⟨entries, back, _, borrow, _⟩ := p.storage.udpEntries table.entries
  unfold sockets.udp.UdpSockets.note_icmp
  simp only [borrow, Std.bind_ok, uncurry_apply_pair, core.slice.Slice.get_mut]
  cases entries[at_]? with
  | none => exact ⟨_, rfl, rfl⟩
  | some entry =>
    cases state : entry.state <;> simp only [state, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] <;> exact ⟨_, rfl, rfl⟩

private theorem report_loop_returns {n : Usize} (now : U64) : ∀ {table : p.UdpTable} (changed : Bool),
    UdpTableReads UdpMem n table.udp →
    ∃ (last : p.UdpTable) (changed' : Bool), sockets.upper.SocketSet.report_failed_v6_loop p.tcp p.udp table changed now =
      ok (last.set, last.udp.rows, last.udp.turn, last.udp.chosen, last.udp.source4, last.udp.source6,
        last.udp.addresses, last.udp.size4_max, last.udp.size6_max, last.udp.send_error, last.udp.send_error_at,
        last.udp.ephemeral_key, last.udp.ephemeral_binds, last.udp.deferred_at, last.udp.bootstrap, last.udp.too_big,
        last.entries, last.count, last.queue_entries, last.queue_bytes, last.payload4_max, last.payload6_max, changed') ∧
      UdpTableReads UdpMem n last.udp := by
  intro table
  induction rank : 2 * burst UdpMem n table.udp + errs table.udp using Nat.strong_induction_on generalizing table with
  | _ rank ih =>
    intro changed reads
    rw [sockets.upper.SocketSet.report_failed_v6_loop.eq_def]
    cases owed : table.udp.send_error with
    | none =>
      refine ⟨table, changed, ?_, reads⟩
      simp only [core.option.Option.is_some, Option.isSome, Bool.false_eq_true, ↓reduceIte, owed]
    | some why =>
      obtain ⟨answer, next, pull, after, less⟩ := pull_owed_lowers (udpRowsOkOfLawful p.storage.udpLayer.rows) reads owed now
      have rest : ∀ {then_ : p.UdpTable} (changed : Bool), then_.udp = next → _ := fun {then_} changed alike =>
        ih _ (by rw [← rank, alike]; exact less) (table := then_) rfl changed (by rw [alike]; exact after)
      simp only [core.option.Option.is_some, Option.isSome, ↓reduceIte, pull, Std.bind_ok, uncurry_apply_pair]
      repeat' split
      all_goals first
        | exact rest _ rfl
        | (obtain ⟨noted, notes, alike⟩ := note_icmp_returns (p := p) { table with udp := next } (by assumption)
             fictionet_interface_datagrams.IcmpMessage.ADDRESS_UNREACHABLE6
           rw [notes, Std.bind_ok]
           exact rest _ alike)

theorem failed_lookup_returns (p : PublicProfile) : FailedLookupReturns p := fun {m ss} now hop some_ tables => by
  obtain ⟨tcp, tells, live⟩ := tables.tcp.failed_v6 now hop some_
  obtain ⟨udp, fails, reads⟩ := udp_failed_reads (udpRowsOkOfLawful p.storage.udpLayer.rows) tables.udp now hop
  obtain ⟨last, changed, loop, after⟩ :=
    report_loop_returns (p := p) now (table := { ss.udp with udp }) ss.arrived_changed reads
  refine ⟨{ ss with tcp := { ss.tcp with host := tcp }, udp := last, arrived_changed := changed }, ?_, live, after⟩
  unfold sockets.upper.SocketSet.report_failed_v6
  rw [tells, Std.bind_ok, fails, Std.bind_ok, loop, Std.bind_ok]
  rfl

#print axioms TcpTableLive.failed_v6
#print axioms failed_lookup_returns

end StackGlue.Poll
