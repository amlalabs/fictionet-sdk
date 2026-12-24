import StackProofs.Top.Accept.TcpRecordAfter
import StackProofs.Top.Glue.PollTcpCloseAtRow
import TcpLayer.Top.Calls.CloseShuts

/-! # `close` on a socket, against the record

RFC 9293 3.10.4. With no connection left `close` is refused, and the connection the socket had is over. Else the CLOSE
is on the connection of the ledger, which its user ended then. It is taken, or refused because the user had closed the
connection already. The program had not aborted that connection, and its peer had not reset it.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer)
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {s : Settings} {n : Nat} {m : PublicModel p} {g : Program} {r : Records}
  {calls : List (TcpSettleCall × TcpSettleAnswer)} {opens : Usize → Prop} {timed : Bool} {handle : sockets.TcpHandle}
  {at_ : Usize} {answer : core.result.Result Unit sockets.tcp.CloseError} {next : p.TcpTable}

theorem StandsWith.close_asked (stands : StandsWith codeOffsets s n before m g r) (minted : handle.tag ≠ 0#u64)
    (made : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu opens timed before.sockets.tcp calls next)
    (ran : sockets.tcp_calls.TcpSockets.close p.tcp before.sockets.tcp handle = ok (answer, next))
    (named : tcpCloseCalls p.tcp before.sockets.tcp handle = ok calls)
    (slot : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Ok at_)) :
    ∃ who said, calls = [(.inl (.Close who, tcpNoOctets), .inl (said, []))] ∧
      ((answer = .Err .InvalidState ∧ (∃ e, said = .Refused e) ∧
          ∀ {steps} {r' : Records}, PublicReached p (before.withTcp next) (m.tcpRan steps calls) →
            r'.tcpLog = r.tcpLog ++ steps → r'.tcpEvents = r.tcpEvents ++ tcpHostEvents calls →
            ∀ {nm}, g.nm handle = some nm → Over codeOffsets s r' nm) ∨
        (answer = .Ok () ∧ g.nm handle = some who ∧
          (g.over handle ≠ some .aborted ∧ g.over handle ≠ some .reset) ∧
          ∀ {steps} {r' : Records}, PublicReached p (before.withTcp next) (m.tcpRan steps calls) →
            r'.tcpLog = r.tcpLog ++ steps → r'.tcpEvents = r.tcpEvents ++ tcpHostEvents calls →
            ConnectionNow codeOffsets s r' who
                (fun _ log => ended (proj (entries log)) = true ∨ userEnded log = true) ∧
              (said = .Taken ∨ (∃ e, said = .Refused e) ∧ ConnectionNow codeOffsets s r' who fun _ log =>
                ended (proj (entries log)) = false ∧ userEnded log = true))) := by
  obtain ⟨row, read, owner⟩ := stands.row_at minted slot
  by_cases closed : row.incarnation.state = .Closed
  · obtain ⟨rfl, who, rfl⟩ := public_tcp_close_closed p.storage.tcpLayer.rows ran named slot read closed
    refine ⟨who, _, rfl, .inl ⟨rfl, ⟨_, rfl⟩, fun reached log events nm has => ?_⟩⟩
    obtain ⟨held, -⟩ | ⟨held, -⟩ := owner
    · exact nomatch held.symm.trans has
    · obtain rfl := Option.some.inj (held.symm.trans has)
      exact stands.over_of_closed reached made log events has read closed
  obtain ⟨has, numbered, owned⟩ := owner.resolve_left fun is => closed is.2
  obtain ⟨said, rfl, call, answered⟩ := public_tcp_close_open p.storage.tcpLayer.rows ran named slot read closed owned
  have rel := tcpRel_of_reached stands.reached stands.records stands.holds
  have onRecord := TcpTop.row_named (nm := ⟨_, row.generation⟩) rel read rfl numbered
  obtain ⟨_, there, same, shut, outcome⟩ := TcpTop.close_open_row rel read ⟨rfl, owned⟩ closed
    ((tcp_host_call_ignores_mtu before.sockets.tcp.now (.Close _) nofun).at call s.mtu)
  obtain rfl : answer = .Ok () := answered.resolve_right (by rcases outcome with rfl | ⟨rfl, -⟩ <;> nofun)
  have closing {how : Ending} (over : g.over handle = some how) : how = .closing := by
    obtain ⟨_, _, _, -, reads, now, -, over | is⟩ := stands.program.over handle _ over has
    · rw [tcpHost_code, codeOffsets_cookie] at reads
      exact nomatch (TcpTop.open_row_going rel read rfl closed _ reads _ _ now).symm.trans over
    · exact is.1
  refine ⟨_, said, rfl, .inr ⟨rfl, has, ⟨fun is => (nomatch closing is), fun is => nomatch closing is⟩,
    fun reached log events => ?_⟩⟩
  have rel' := rel_after stands.records stands.holds reached log events
  have now := connectionNow_of_log (TcpTop.NameShut.log rel' (named_after log onRecord) fun _ slot _ => by
    obtain rfl := Option.some.inj (Library.ok_inj (there.symm.trans slot.choose_spec.2.2))
    exact shut)
  refine ⟨now, outcome.imp_right fun ⟨is, open_⟩ => ⟨⟨_, is⟩, ?_⟩⟩
  obtain ⟨cs, c, clog, inNames, reads, now, first, by_⟩ := now
  have going : ended (proj (entries clog)) = false := by
    rw [tcpHost_code, codeOffsets_cookie] at reads
    exact TcpTop.open_row_going rel' there same open_ _ reads _ _ now
  exact ⟨cs, c, clog, inNames, reads, now, first, going, by_.resolve_left (by rw [going]; nofun)⟩

#print axioms StandsWith.close_asked

end StackAccept
