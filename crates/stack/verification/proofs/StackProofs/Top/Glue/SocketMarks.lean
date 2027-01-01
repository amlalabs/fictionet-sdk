import StackProofs.Effect.Sockets.FailedV6
import StackProofs.Effect.Sockets.Unblocked
import StackProofs.Top.Glue.PollReceiveLoopFrame

/-! # The marks a socket set carries to the end of a poll

The end of a poll says that a socket changed when one of three marks is set. What Link and IP tell the sockets
clears none of them. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- A mark the end of the poll reads as a socket that changed. -/
def SocketsMarked (ss : Socks) : Prop :=
  ss.arrived_changed = true ∨ (ss.tcp.touched = true ∧ ss.tcp.reported = true)

/-- A step that clears none of the three marks. -/
structure SocketMarksKept (before after : Socks) : Prop where
  arrived : before.arrived_changed = true → after.arrived_changed = true
  touched : before.tcp.touched = true → after.tcp.touched = true
  reported : before.tcp.reported = true → after.tcp.reported = true

theorem SocketMarksKept.refl (ss : Socks) : SocketMarksKept ss ss := ⟨id, id, id⟩

theorem SocketMarksKept.trans {a b c : Socks} (first : SocketMarksKept a b) (second : SocketMarksKept b c) :
    SocketMarksKept a c :=
  ⟨second.arrived ∘ first.arrived, second.touched ∘ first.touched, second.reported ∘ first.reported⟩

theorem SocketMarksKept.marked {before after : Socks} (kept : SocketMarksKept before after)
    (mark : SocketsMarked before) : SocketsMarked after :=
  mark.imp kept.arrived fun both => ⟨kept.touched both.1, kept.reported both.2⟩

/-- A step that clears none of the three marks and leaves what the entries hold. -/
structure SocketsKept (before after : Socks) : Prop extends SocketMarksKept before after where
  tcpEntries : after.tcp.entries = before.tcp.entries
  udpEntries : after.udp.entries = before.udp.entries

theorem SocketsKept.refl (ss : Socks) : SocketsKept ss ss := ⟨.refl ss, rfl, rfl⟩

theorem SocketsKept.trans {a b c : Socks} (first : SocketsKept a b) (second : SocketsKept b c) : SocketsKept a c :=
  ⟨first.toSocketMarksKept.trans second.toSocketMarksKept, second.tcpEntries.trans first.tcpEntries,
    second.udpEntries.trans first.udpEntries⟩

theorem unblocked_kept {before after : Socks} (run : (socketUpper tcp udp).unblocked before = ok after) :
    SocketsKept before after := by
  obtain ⟨_, _, _, unblocks, rfl⟩ := StackEffect.socket_unblocked_ran run
  exact ⟨⟨id, fun _ => rfl, id⟩, rfl, StackEffect.udp_unblock_entries unblocks⟩

theorem failed_v6_kept {before after : Socks} {now : U64} {hop : U128}
    (run : (socketUpper tcp udp).failed_v6 before now hop = ok after) : SocketsKept before after := by
  obtain ⟨_, _, -, -, rfl⟩ := StackEffect.socket_failed_v6_iff.mp run
  exact ⟨⟨id, id, id⟩, rfl, rfl⟩

end StackGlue.Poll
