import StackProofs.Top.Glue.PollTcpHostRan
import TcpLayer.Top.Calls.OpenedEntry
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

/-- Each name that a host call answered with is on the entry of that very OPEN, among the steps. -/
def NamesOpened (calls : List (TcpSettleCall × TcpSettleAnswer)) (steps : List TcpLayerTopJoin.TcpSettleEv) : Prop :=
  ∀ (call : fictionet_interface_streams.tcp.TcpHostCall × Slice U8) (nm : fictionet_interface_streams.tcp.TcpName)
    (out : List U8), (.inl call, .inl (.Named nm, out)) ∈ calls → ∃ pair opens user t,
      tcpReading.above [] (.call call) = .opens opens user.toAsk ∧
      .conn (tcpNameId nm) ⟨pair, some opens, .entry (.user t user)⟩ ∈ toHostLog (TcpLayerTopJoin.project steps)

theorem NamesOpened.after {calls : List (TcpSettleCall × TcpSettleAnswer)} {steps : List TcpLayerTopJoin.TcpSettleEv}
    (opened : NamesOpened calls steps) (before : List TcpLayerTopJoin.TcpSettleEv) :
    NamesOpened calls (before ++ steps) := fun call nm out here =>
  let ⟨pair, opens, user, t, reads, entry⟩ := opened call nm out here
  ⟨pair, opens, user, t, reads, by
    rw [TcpLayerTopJoin.project_append, toHostLog_append]; exact List.mem_append_right _ entry⟩

variable {TM B G C O : Type}

variable {mem : fictionet_layer_tcp.memory.Memory TM B G C O}
  {laws : TcpLayerTopInv.TcpStorageLaws mem} {config : fictionet_layer_tcp.memory.Config}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {opens : Usize → Prop}
    {timed : Bool} {now : U64}
  {host last : fictionet_layer_tcp.Tcp TM B G C O} {calls : List (TcpSettleCall × TcpSettleAnswer)}
  {log : List TcpLayerTopJoin.TcpSettleEv} {events : List LayerEvSettle}

/-- The relation after the calls, with the steps they added to TCP's log: none for no call. A log that went
on from `from_` on the clock at `now` still does after them. A name that a call answered with is on its OPEN's entry.

NOT PROVED: that after a SEND or a RECEIVE made on a row by its place (`timed = false`). These two take no
time and leave TCP's own clock where it was, so no fact of the TCP layer has their step on the clock at `now`. -/
theorem TcpHostRan.stepped (ran : TcpHostRan mem laws deviceMtu opens timed now host calls last)
    (live : TcpLayerTopJoin.OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu host log events) :
    ∃ steps, TcpLayerTopJoin.OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu last (log ++ steps)
        (events ++ tcpHostEvents calls) ∧ (calls = [] → steps = []) ∧ NamesOpened calls steps ∧
      (timed = true → ∀ from_,
        Stamped (TcpLayerTopJoin.openResolutionFormWithSettle config deviceMtu key cookieKey) from_ now log →
        Stamped (TcpLayerTopJoin.openResolutionFormWithSettle config deviceMtu key cookieKey) from_ now
          (log ++ steps)) := by
  induction ran generalizing log events with
  | nil host =>
    exact ⟨[], by simpa [tcpHostEvents] using live, fun _ => rfl, nofun, fun _ _ so_far => by simpa using so_far⟩
  | call admitted _ ran _ ih =>
    obtain ⟨_, _, es, native, after, at', onTime⟩ :=
      (TcpLayerTopJoin.tcp_meets_open_resolution_with_settle (laws := laws) (config := config) (key := key)
        (cookieKey := cookieKey)).call now _ admitted live
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans native)
    obtain ⟨steps, done, _, opened, stamped⟩ := ih after
    refine ⟨es ++ steps, by simpa [tcpHostEvents, List.append_assoc] using done, nofun, ?_,
      fun at_ from_ so_far => by
        simpa only [List.append_assoc] using stamped at_ from_ (so_far.grow at' onTime)⟩
    intro call nm out here
    rcases List.mem_cons.mp here with is | later
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj is
      obtain ⟨_, pair, opens, user, t, asked, reads, entry⟩ :=
        TcpTop.opened_entry live after (List.mem_singleton_self _)
      obtain rfl : _ = call := by simpa using asked
      refine ⟨pair, opens, user, t, reads, ?_⟩
      rw [TcpLayerTopJoin.project_append, toHostLog_append]
      exact List.mem_append_left _ entry
    · exact opened.after es call nm out later
  | rows same _ ih => exact ih (openResolutionRelWithSettle_of_rowsAgree same live)
  | room held _ ih => exact ih (live.of_rowsHeld held)
  | sent untimed place owned ran written _ ih =>
    obtain ⟨_, after, -⟩ := TcpLayerTopJoin.send_in_place_open (now := 0#u64) (Nat.zero_le _) live place owned ran written
    obtain ⟨steps, done, _, opened, _⟩ := ih after
    exact ⟨_, by simpa [tcpHostEvents, List.append_assoc] using done, nofun,
      fun call nm out here => opened.after _ call nm out (by simpa using here),
      fun at_ => nomatch untimed.symm.trans at_⟩
  | received untimed place owned some_ held consumed _ ih =>
    obtain ⟨_, after⟩ := TcpLayerTopJoin.consume_in_place_open live _ place owned some_ held consumed
    obtain ⟨steps, done, _, opened, _⟩ := ih after
    exact ⟨_, by simpa [tcpHostEvents, List.append_assoc] using done, nofun,
      fun call nm out here => opened.after _ call nm out (by simpa using here),
      fun at_ => nomatch untimed.symm.trans at_⟩

theorem TcpHostRan.related (ran : TcpHostRan mem laws deviceMtu opens timed now host calls last)
    (live : TcpLayerTopJoin.OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu host log events) :
    ∃ steps, TcpLayerTopJoin.OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu last (log ++ steps)
      (events ++ tcpHostEvents calls) :=
  let ⟨steps, after, _⟩ := ran.stepped live
  ⟨steps, after⟩

#print axioms TcpHostRan.stepped

end StackGlue.Poll
