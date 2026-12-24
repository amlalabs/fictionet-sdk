import StackProofs.Top.Glue.PollTcpHostRan
import TcpLayer.Top.Calls.LeftEntry
import TcpLayer.Top.Calls.OpenedEntry
import TcpLayer.Top.Calls.SentEntry
import TcpLayer.Top.Join.RowsHeldRel
import TcpLayer.Top.Join.ResolutionSettleMeets
import TcpLayer.Top.Join.InPlace.Send
import TcpLayer.Top.Join.InPlace.Receive
import StackProofs.Top.Glue.PollTcpRowsAgree
import LayerOnTime

/-! # The TCP relation after the host calls of one call on the table -/

open Aeneas Aeneas.Std Result fictionet_core
open Machines Machines.Calls
open TcpProtoSpec.HostCalls (tcpNameId tcpReading toHostLog toHostLog_append)
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer LayerEvSettle tcpHostApiWithSettleOn)

set_option autoImplicit false

namespace StackGlue.Poll

/-- What the entries among the steps have to do with the calls. -/
structure CallsOnRecord (calls : List (TcpSettleCall × TcpSettleAnswer)) (steps : List TcpLayerTopJoin.TcpSettleEv) :
    Prop where
  /-- Each name that a host call answered with is on the entry of that very OPEN. -/
  opened : ∀ (call : fictionet_interface_streams.tcp.TcpHostCall × Slice U8)
    (nm : fictionet_interface_streams.tcp.TcpName) (out : List U8), (.inl call, .inl (.Named nm, out)) ∈ calls →
    ∃ pair opens user t, tcpReading.above [] (.call call) = .opens opens user.toAsk ∧
      .conn (tcpNameId nm) ⟨pair, some opens, .entry (.user t user)⟩ ∈ toHostLog (TcpLayerTopJoin.project steps)
  /-- Each CLOSE, RELEASE, ABORT or new R2 on record was asked of that connection by a host call that TCP took. -/
  left : ∀ (nm : Nat) (x : TcpProtoSpec.HostForm.Tagged fictionet_interface_datagrams.IcmpMessage) (t : Nat)
    (user : TcpProtoSpec.UserCall), .conn nm x ∈ toHostLog (TcpLayerTopJoin.project steps) →
    x.ev = .entry (.user t user) → TcpTop.Leaves user.toAsk →
    ∃ n call data out, (.inl (call, data), .inl (.Taken, out)) ∈ calls ∧ tcpNameId n = nm ∧ TcpTop.LeavesCall n call
  /-- The SENDs on record are those that TCP took, in order. -/
  sent : ∀ nm, TcpTop.sendsOf (TcpProtoSpec.HostForm.subLog nm (toHostLog (TcpLayerTopJoin.project steps))) =
    calls.flatMap (TcpTop.sentBy nm)

theorem CallsOnRecord.nil : CallsOnRecord [] [] :=
  ⟨fun _ _ _ here => (List.not_mem_nil here).elim, fun _ _ _ _ entry => (List.not_mem_nil entry).elim, fun _ => rfl⟩

variable {TM B G C O : Type}

variable {mem : fictionet_layer_tcp.memory.Memory TM B G C O}
  {laws : TcpLayerTopInv.TcpStorageLaws mem} {config : fictionet_layer_tcp.memory.Config}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {opens : Usize → Prop}
    {timed : Bool} {now : U64}
  {host last : fictionet_layer_tcp.Tcp TM B G C O} {calls : List (TcpSettleCall × TcpSettleAnswer)}
  {log : List TcpLayerTopJoin.TcpSettleEv} {events : List LayerEvSettle}

/-- One call more, before the others. -/
theorem CallsOnRecord.cons {next : fictionet_layer_tcp.Tcp TM B G C O} {question : TcpSettleCall}
    {answer : TcpSettleAnswer} {es steps : List TcpLayerTopJoin.TcpSettleEv}
    (live : TcpTop.TcpRel mem laws config key cookieKey deviceMtu host log events)
    (after : TcpTop.TcpRel mem laws config key cookieKey deviceMtu next (log ++ es)
      (events ++ [.above (.call question), .up (.answer answer)]))
    (rest : CallsOnRecord calls steps) : CallsOnRecord ((question, answer) :: calls) (es ++ steps) where
  opened call nm out here := by
    rw [TcpLayerTopJoin.project_append, toHostLog_append]
    rcases List.mem_cons.mp here with is | later
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj is
      obtain ⟨_, pair, opens, user, t, asked, reads, entry⟩ :=
        TcpTop.opened_entry live after (List.mem_singleton_self _)
      obtain rfl : _ = call := by simpa using asked
      exact ⟨pair, opens, user, t, reads, List.mem_append_left _ entry⟩
    · obtain ⟨pair, opens, user, t, reads, entry⟩ := rest.opened call nm out later
      exact ⟨pair, opens, user, t, reads, List.mem_append_right _ entry⟩
  left nm x t user entry is leaves := by
    rw [TcpLayerTopJoin.project_append, toHostLog_append] at entry
    rcases List.mem_append.mp entry with one | later
    · obtain ⟨n, call, data, out, asked, taken, named, left⟩ := TcpTop.left_entry live after one is leaves
      exact ⟨n, call, data, out, by simp_all, named, left⟩
    · obtain ⟨n, call, data, out, here, named, left⟩ := rest.left nm x t user later is leaves
      exact ⟨n, call, data, out, List.mem_cons_of_mem _ here, named, left⟩
  sent nm := by
    rw [TcpLayerTopJoin.project_append, TcpLayerTopJoin.subLog_hostLog_append, TcpTop.sendsOf_append,
      TcpTop.sent_entry live after, rest.sent, List.flatMap_cons]

/-- The relation after the calls, with the steps they added to TCP's log: none for no call. A log that went
on from `from_` on the clock at `now` still does after them. `CallsOnRecord` says what the calls put on
record.

NOT PROVED: that after a SEND or a RECEIVE made on a row by its place (`timed = false`). These two take no
time and leave TCP's own clock where it was, so no fact of the TCP layer has their step on the clock at `now`. -/
theorem TcpHostRan.stepped (ran : TcpHostRan mem laws deviceMtu opens timed now host calls last)
    (live : TcpLayerTopJoin.OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu host log events) :
    ∃ steps, TcpLayerTopJoin.OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu last (log ++ steps)
        (events ++ tcpHostEvents calls) ∧ (calls = [] → steps = []) ∧ CallsOnRecord calls steps ∧
      (timed = true → ∀ from_,
        Stamped (TcpLayerTopJoin.openResolutionFormWithSettle config deviceMtu key cookieKey) from_ now log →
        Stamped (TcpLayerTopJoin.openResolutionFormWithSettle config deviceMtu key cookieKey) from_ now
          (log ++ steps)) := by
  induction ran generalizing log events with
  | nil host =>
    exact ⟨[], by simpa [tcpHostEvents] using live, fun _ => rfl, .nil,
      fun _ _ so_far => by simpa using so_far⟩
  | call admitted _ ran _ ih =>
    obtain ⟨_, _, es, native, after, at', onTime⟩ :=
      (TcpLayerTopJoin.tcp_meets_open_resolution_with_settle (laws := laws) (config := config) (key := key)
        (cookieKey := cookieKey)).call now _ admitted live
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans native)
    obtain ⟨steps, done, _, onRecord, stamped⟩ := ih after
    exact ⟨es ++ steps, by simpa [tcpHostEvents, List.append_assoc] using done, nofun, .cons live after onRecord,
      fun at_ from_ so_far => by
        simpa only [List.append_assoc] using stamped at_ from_ (so_far.grow at' onTime)⟩
  | rows same _ ih => exact ih (openResolutionRelWithSettle_of_rowsAgree same live)
  | room held _ ih => exact ih (live.of_rowsHeld held)
  | sent untimed place owned ran written _ ih =>
    obtain ⟨_, after, -⟩ :=
      TcpLayerTopJoin.send_in_place_open (now := 0#u64) (Nat.zero_le _) live place owned ran written
    obtain ⟨steps, done, _, onRecord, _⟩ := ih after
    exact ⟨_, by simpa [tcpHostEvents, List.append_assoc] using done, nofun,
      .cons live after onRecord,
      fun at_ => nomatch untimed.symm.trans at_⟩
  | received untimed place owned some_ held consumed _ ih =>
    obtain ⟨_, after⟩ := TcpLayerTopJoin.consume_in_place_open live _ place owned some_ held consumed
    obtain ⟨steps, done, _, onRecord, _⟩ := ih after
    exact ⟨_, by simpa [tcpHostEvents, List.append_assoc] using done, nofun,
      .cons live after onRecord,
      fun at_ => nomatch untimed.symm.trans at_⟩

theorem TcpHostRan.related (ran : TcpHostRan mem laws deviceMtu opens timed now host calls last)
    (live : TcpLayerTopJoin.OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu host log events) :
    ∃ steps, TcpLayerTopJoin.OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu last (log ++ steps)
      (events ++ tcpHostEvents calls) :=
  let ⟨steps, after, _⟩ := ran.stepped live
  ⟨steps, after⟩

#print axioms TcpHostRan.stepped

end StackGlue.Poll
