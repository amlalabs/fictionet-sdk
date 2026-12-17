import StackProofs.Top.Glue.PollTcpHostRan
import StackProofs.Top.Glue.PollTcpHeldRows
import TcpLayer.Top.Join.ResolutionSettleMeets
import TcpLayer.Top.Join.InPlace.Send
import TcpLayer.Top.Join.InPlace.Receive
import StackProofs.Top.Glue.PollTcpRowsAgree

/-! # The TCP relation after the host calls of one call on the table -/

open Aeneas Aeneas.Std Result fictionet_core
open Machines Machines.Calls
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer LayerEvSettle tcpHostApiWithSettleOn)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM B G C O : Type}

theorem TcpHostRan.related {mem : fictionet_layer_tcp.memory.Memory TM B G C O}
    {laws : TcpLayerTopInv.TcpStorageLaws mem} {config : fictionet_layer_tcp.memory.Config}
    {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {host last : fictionet_layer_tcp.Tcp TM B G C O} {calls : List (TcpSettleCall × TcpSettleAnswer)}
    (ran : TcpHostRan mem laws deviceMtu host calls last) {log : List TcpLayerTopJoin.TcpSettleEv} {events : List LayerEvSettle}
    (live : TcpLayerTopJoin.OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu host log events) :
    ∃ steps, TcpLayerTopJoin.OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu last (log ++ steps)
      (events ++ tcpHostEvents calls) := by
  induction ran generalizing log events with
  | nil host => exact ⟨[], by simpa [tcpHostEvents] using live⟩
  | call admitted ran _ ih =>
    obtain ⟨_, _, _, native, after, _, _⟩ :=
      (TcpLayerTopJoin.tcp_meets_open_resolution_with_settle (laws := laws) (config := config) (key := key)
        (cookieKey := cookieKey)).call _ _ admitted live
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans native)
    obtain ⟨steps, done⟩ := ih after
    exact ⟨_, by simpa [tcpHostEvents, List.append_assoc] using done⟩
  | rows same _ ih => exact ih (openResolutionRelWithSettle_of_rowsAgree same live)
  | room held _ ih => exact ih (openResolutionRelWithSettle_of_rowsHeld held live)
  | sent place owned ran written _ ih =>
    obtain ⟨_, after⟩ := TcpLayerTopJoin.send_in_place_open live place owned ran written
    obtain ⟨steps, done⟩ := ih after
    exact ⟨_, by simpa [tcpHostEvents, List.append_assoc] using done⟩
  | received place owned some_ held consumed _ ih =>
    obtain ⟨_, after⟩ := TcpLayerTopJoin.receive_in_place_open live _ place owned some_ held consumed
    obtain ⟨steps, done⟩ := ih after
    exact ⟨_, by simpa [tcpHostEvents, List.append_assoc] using done⟩

#print axioms TcpHostRan.related

end StackGlue.Poll
