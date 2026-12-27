import StackProofs.Top.Accept.RunAhead
import StackProofs.Top.Accept.TcpRecordAfter
import StackProofs.Top.Glue.PollTcpHostRanRuns

/-! # The octets shown of a connection, after the host calls of one TCP call

`RunAhead.ran`: calls that receive nothing on the row leave the octets shown where they were. `StandsWith.ahead_received`:
a RECEIVE leaves the octets it did not give. `StandsWith.shown_fits`: what was shown fits in the ring while octets
wait.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName)
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer TcpSettleEv)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll
open StackAcceptJoin (HoldsSettings)

variable {p : PublicProfile} {before after : p.State} {s : Settings} {n : Nat} {m : PublicModel p} {g : Program}
  {r r' : Records} {steps : List TcpSettleEv} {calls : List (TcpSettleCall × TcpSettleAnswer)} {opens : Usize → Prop}
  {nm : TcpName}

local notation "Memory" => p.tcp.fictionet_layer_tcpmemoryMemoryInst

theorem RunAhead.ran {one two : p.TcpTable} {log log' : List TcpSettleEv} {shown marked : Nat}
    (ahead : RunAhead Memory s.tcp log one.host nm shown marked) (live : TcpTableLive p m one) (holds : HoldsSettings s m)
    (ran : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu opens one calls two) (grown : log <+: log')
    (apart : ∀ who count data answer, (.inl (.ReceiveRead who count, data), answer) ∈ calls → who.row ≠ nm.row) :
    RunAhead Memory s.tcp log' two.host nm shown marked := by
  refine ahead.after (fun k fits run => ?_) grown le_rfl
  rw [holds.tcp] at fits run ⊢
  simpa [takenOf_eq_zero apart] using live.runs ran nm.row k fits run

/-- While octets wait, what was shown fits in the ring. -/
theorem StandsWith.shown_fits (stands : StandsWith codeOffsets s n before m g r) {k : sockets.TcpHandle}
    (has : g.nm k = some nm) {first second : Slice U8}
    (runs : fictionet_layer_tcp.stream.Tcp.readable Memory (tcpAtMtu before.sockets.tcp.host s.mtu) nm =
      ok (first, second)) (waiting : first.val ++ second.val ≠ []) :
    (g.shown k).length ≤ s.tcp.receive_bytes.val := by
  have rel := tcpRel_of_reached stands.reached stands.records stands.holds
  by_cases none_ : g.shown k = []
  · simp [none_]
  obtain ⟨_, is, waits⟩ := stands.program.shown k none_
  obtain rfl := Option.some.inj (has.symm.trans is)
  have front := readable_prefix_of_receivable rel (stands.program.row_owns stands.table has) runs
    (waits.resolve_right fun ended => ended.1 _ waiting (receivable_of_readable rel runs List.prefix_rfl waiting))
  have fits := TcpTop.readable_fits rel runs
  have length := front.length_le
  rw [List.length_append] at length
  exact length.trans fits

theorem StandsWith.ahead_received (stands : StandsWith codeOffsets s n before m g r)
    (reached : PublicReached p after (m.tcpRan steps calls))
    (ran : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu opens before.sockets.tcp calls after.sockets.tcp)
    (log : r'.tcpLog = r.tcpLog ++ steps) (events : r'.tcpEvents = r.tcpEvents ++ tcpHostEvents calls)
    {k : sockets.TcpHandle} {e : sockets.TcpEntry} (named : TcpNamed before.sockets k e) (has : g.nm k = some nm)
    {taken : List U8} (gave : TcpTop.Gave nm (tcpHostEvents calls) taken) (took : takenOf calls nm.row ≤ taken.length)
    {marked : Nat} (marks : e.shown.val ≤ marked + taken.length) :
    RunAhead Memory s.tcp r'.tcpLog after.sockets.tcp.host nm ((g.shown k).drop taken.length).length marked := by
  have rel := tcpRel_of_reached stands.reached stands.records stands.holds
  have rel' := rel_after stands.records stands.holds reached log events
  rw [log, events] at rel'
  rw [List.length_drop, log]
  refine (stands.program.ahead k e nm named has).step (fun i fits run => ?_) ?_ marks ?_
  · rw [stands.holds.tcp] at fits run ⊢
    exact (stands.reached.tcpLive.runs ran nm.row i fits run).mono (by omega)
  · rw [TcpTop.receivedOn_append, List.length_append, gave.received rel.1 rel'.1]
    simp [TcpProtoSpec.HostCalls.tcpOcts]
  · obtain ⟨first, second, runs⟩ := TcpTop.readable_ok rel nm
    have waited := gave.waited rel rel' (stands.program.row_owns stands.table has) runs
    refine (Nat.eq_zero_or_pos _).imp_right fun some_ => stands.shown_fits has runs fun none_ => ?_
    rw [none_, List.prefix_nil] at waited
    simp [waited] at some_

#print axioms RunAhead.ran
#print axioms StandsWith.shown_fits
#print axioms StandsWith.ahead_received

end StackAccept
