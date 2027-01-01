import StackProofs.Top.Glue.PollPublicReachedSettingsPolls
import StackProofs.Top.Glue.PollTcpPullNumbers
import TcpLayer.Top.Calls.NoneEnds

/-! # What the stack tells TCP outside a poll ends no connection

The word that it may send, the settings of the interface and its addresses leave each row let go and in its state as it
was (`TcpTop.NoneEnds`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open TcpLayerTopInv (TcpStorageLaws)
open TcpTop (NoneEnds)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
  {before after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {s next : ifaceOn! lm im}

local notation "Mem" => tcp.fictionet_layer_tcpmemoryMemoryInst

variable (laws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
include laws

theorem unblocked_none_ends (run : (socketUpper tcp udp).unblocked before = ok after) :
    NoneEnds Mem before.tcp.host after.tcp.host := by
  change sockets.upper.SocketSet.unblocked_cold tcp udp before = ok after at run
  unfold sockets.upper.SocketSet.unblocked_cold sockets.tcp.TcpSockets.mark_input at run
  rw [Std.bind_ok] at run
  obtain ⟨_, cleared, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  exact .of_unblocked laws cleared

private theorem sync_sockets_slow_none_ends
    (run : iface.InterfaceOf.sync_sockets_slow lm.mem im.mem tcp udp s before = ok after) :
    NoneEnds Mem before.tcp.host after.tcp.host := by
  obtain ⟨_, _, _, _, sync⟩ := sync_sockets_slow_iff.1 run
  have told : (socketUpper tcp udp).unblocked _ = ok after := sync.unblocked
  have ends := unblocked_none_ends laws told
  exact .trans (.of_rows rfl) ends

theorem sync_sockets_none_ends (run : iface.InterfaceOf.sync_sockets lm.mem im.mem tcp udp s before = ok after) :
    NoneEnds Mem before.tcp.host after.tcp.host := by
  unfold iface.InterfaceOf.sync_sockets at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · exact sync_sockets_slow_none_ends laws run
  · cases Library.ok_inj run; exact .refl _

theorem tell_ip_addrs_none_ends
    (run : iface.InterfaceOf.tell_ip_addrs lm.mem im.mem tcp udp s before = ok (next, after)) :
    NoneEnds Mem before.tcp.host after.tcp.host := by
  obtain ⟨_, _, told, pull⟩ := tell_ip_addrs_ran run
  have told := sync_sockets_none_ends laws told
  refine TcpPhaseFrame.pull_phase_of (I := fun table => NoneEnds Mem before.tcp.host table.host) pull
    (.trans (.of_rows rfl) told) (fun run held => held.trans (unblocked_none_ends laws run)) (fun run held => ?_)
    (fun run held => ?_) fun run held => held.trans (sync_sockets_slow_none_ends laws run)
  · obtain ⟨_, _, failed, -, rfl⟩ := StackEffect.socket_failed_v6_iff.mp run
    exact held.trans (.of_failed (now := s.stack.last_now) laws failed)
  · exact TcpPhaseFrame.pull_transports_of (I := fun table => NoneEnds Mem before.tcp.host table.host) run held
      (fun pulled held => held.trans ((tcp_pull_reports_to_run tcp pulled).1.none_ends laws)) fun held _ is _ => is ▸ held

#print axioms tell_ip_addrs_none_ends

end StackGlue.Poll
