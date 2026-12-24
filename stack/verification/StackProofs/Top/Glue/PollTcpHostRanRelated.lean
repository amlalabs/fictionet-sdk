import StackProofs.Top.Glue.PollTcpHostRan
import TcpLayer.Top.Join.RowsHeldRel
import TcpLayer.Top.Join.ResolutionSettleMeets
import TcpLayer.Top.Join.InPlace.Send
import TcpLayer.Top.Join.InPlace.Receive
import StackProofs.Top.Glue.PollTcpRowsAgree
import LayerOnTime

/-! # The TCP relation after the host calls of one call on the table -/

open Aeneas Aeneas.Std Result fictionet_core
open Machines Machines.Calls
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer LayerEvSettle tcpHostApiWithSettleOn)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM B G C O : Type}

variable {mem : fictionet_layer_tcp.memory.Memory TM B G C O}
  {laws : TcpLayerTopInv.TcpStorageLaws mem} {config : fictionet_layer_tcp.memory.Config}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {opens : Usize → Prop} {now : U64}
  {host last : fictionet_layer_tcp.Tcp TM B G C O} {calls : List (TcpSettleCall × TcpSettleAnswer)}
  {log : List TcpLayerTopJoin.TcpSettleEv} {events : List LayerEvSettle}

/-- The relation after the calls, with the steps they added to TCP's log: none for no call. A log that went
on from `from_` on the clock at `now` still does after them.

NOT PROVED: that at a SEND or a RECEIVE (`TcpCallTimed`). The two that are made on a row by its place take no
time and leave TCP's own clock where it was, so no fact of the TCP layer has their step on the clock at `now`. -/
theorem TcpHostRan.stepped (ran : TcpHostRan mem laws deviceMtu opens now host calls last)
    (live : TcpLayerTopJoin.OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu host log events) :
    ∃ steps, TcpLayerTopJoin.OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu last (log ++ steps)
        (events ++ tcpHostEvents calls) ∧ (calls = [] → steps = []) ∧
      ((∀ call ∈ calls, TcpCallTimed call.1) → ∀ from_,
        Stamped (TcpLayerTopJoin.openResolutionFormWithSettle config deviceMtu key cookieKey) from_ now log →
        Stamped (TcpLayerTopJoin.openResolutionFormWithSettle config deviceMtu key cookieKey) from_ now (log ++ steps)) := by
  induction ran generalizing log events with
  | nil host =>
    exact ⟨[], by simpa [tcpHostEvents] using live, fun _ => rfl, fun _ _ so_far => by simpa using so_far⟩
  | call admitted _ ran _ ih =>
    obtain ⟨_, _, es, native, after, at_, onTime⟩ :=
      (TcpLayerTopJoin.tcp_meets_open_resolution_with_settle (laws := laws) (config := config) (key := key)
        (cookieKey := cookieKey)).call now _ admitted live
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans native)
    obtain ⟨steps, done, _, stamped⟩ := ih after
    exact ⟨es ++ steps, by simpa [tcpHostEvents, List.append_assoc] using done, nofun, fun timed from_ so_far => by
      simpa only [List.append_assoc] using
        stamped (fun call here => timed call (.tail _ here)) from_ (so_far.grow at_ onTime)⟩
  | rows same _ ih => exact ih (openResolutionRelWithSettle_of_rowsAgree same live)
  | room held _ ih => exact ih (live.of_rowsHeld held)
  | sent place owned ran written _ ih =>
    obtain ⟨_, after, -⟩ := TcpLayerTopJoin.send_in_place_open (now := 0#u64) (Nat.zero_le _) live place owned ran written
    obtain ⟨steps, done, _, _⟩ := ih after
    exact ⟨_, by simpa [tcpHostEvents, List.append_assoc] using done, nofun, fun timed => (timed _ (.head _)).elim⟩
  | received place owned some_ held consumed _ ih =>
    obtain ⟨_, after⟩ := TcpLayerTopJoin.consume_in_place_open live _ place owned some_ held consumed
    obtain ⟨steps, done, _, _⟩ := ih after
    exact ⟨_, by simpa [tcpHostEvents, List.append_assoc] using done, nofun, fun timed => (timed _ (.head _)).elim⟩

theorem TcpHostRan.related (ran : TcpHostRan mem laws deviceMtu opens now host calls last)
    (live : TcpLayerTopJoin.OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu host log events) :
    ∃ steps, TcpLayerTopJoin.OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu last (log ++ steps)
      (events ++ tcpHostEvents calls) :=
  let ⟨steps, after, _⟩ := ran.stepped live
  ⟨steps, after⟩

#print axioms TcpHostRan.stepped

end StackGlue.Poll
