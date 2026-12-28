import StackProofs.Top.Glue.PollPublicUdpLifecycleCloseNative
import UdpLayer.Lemmas.QueueEntries
import StackProofs.Top.Glue.PollPublicUdpLifecycleAddScan
import StackProofs.Top.Glue.PollPublicUdpLifecycleOccupancyBridge
import FictionetStack.Groups.sockets_udp_UdpSockets_handle_at
import FictionetStack.Groups.sockets_SocketSet_udp_at

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- A public close changes only the chosen row backing, entry backing and
occupied count. All native UDP host-wide fields stay at the original values. -/
theorem UdpNativeClose.facade_fields
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : UdpSocks} {h : sockets.UdpHandle}
    {capacity : Usize} {answer : core.result.Result Unit sockets.InvalidHandle}
    (closed : UdpNativeClose udp before after h capacity answer) :
    after = { before with
      udp := { before.udp with rows := after.udp.rows }
      entries := after.entries
      count := after.count } := by
  cases closed with
  | refused _ same => subst after; cases before; rfl
  | @closed mid slot entries entry oldRow _ _ _ _ marked reclaim _ =>
      cases reclaim with
      | kept _ same =>
          subst after
          calc
            mid = { before with udp := { before.udp with rows := mid.udp.rows }, entries := mid.entries } :=
              marked.fields
            _ = _ := by
              have saved := congrArg sockets.udp.UdpSockets.count marked.fields
              rw [saved]
      | freed _ _ final _ _ _ =>
          have count : after.count = core.num.Usize.saturating_sub mid.count 1#usize := by
            have actual := congrArg sockets.udp.UdpSockets.count final
            exact actual
          let common (us : UdpSocks) : UdpSocks :=
            { us with udp := { us.udp with rows := after.udp.rows }, entries := after.entries, count := after.count }
          have midFrame : after = common mid := by
            unfold common
            rw [count]
            exact final
          have beforeFrame := congrArg common marked.fields
          exact midFrame.trans beforeFrame

#print axioms UdpNativeClose.facade_fields
end StackGlue.Poll
