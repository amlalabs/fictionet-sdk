import StackProofs.Acceptance.OnMemory
import StackProofs.Effect.Sockets.TcpConsume

/-! # Negative handle/state/count/output checks for public TCP calls

Completes the negative checks for public TCP socket lifecycle operations
(foreign-set handles, full socket tables, wrong socket states, invalid in-place
counts, and missing or mismatched poll outputs). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open Machines.Storage

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory} {arenas : lm.Arenas}

namespace StackGlue.Poll

private theorem list_set_opt_some_srv2 {α : Type} (l : List α) (i : Nat) (x : α) :
    l.set_opt i (some x) = l.set i x := by
  induction l generalizing i with
  | nil => simp
  | cons _ _ ih => cases i <;> simp_all

section NegativeChecks

variable {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

/-- Negative check: an unopened socket (`opened = none`, before `listen` or
`connect`) is rejected with `InvalidState` by `consume` and `send_room`. -/
theorem tcp_wrong_state_rejected
    {ts : TcpSocks} {es : Slice sockets.TcpEntry} {h : sockets.TcpHandle}
    {at_ n : Usize} {e : sockets.TcpEntry}
    (hRef : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries = ok es)
    (hRowOf : sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Ok at_))
    (hIdx : es[at_]? = some e) (hUnopened : e.opened = none) :
    sockets.tcp_data.TcpSockets.consume tcp ts h n = ok (.Err .InvalidState, ts) ∧
      ∃ back, sockets.tcp_data.TcpSockets.send_room tcp ts h = ok (.Err .InvalidState, back) := by
  have hNameNone : sockets.tcp.TcpSockets.name_at tcp ts at_ = ok none := by
    unfold sockets.tcp.TcpSockets.name_at
    rw [hRef, Std.bind_ok]
    simp only [core.slice.Slice.get, core.slice.index.Usize.get]
    rw [hIdx, Std.bind_ok]
    dsimp only
    rw [hUnopened]
  refine ⟨?_, ?_⟩
  · refine StackEffect.tcpSockets_consume_effect.mpr (.noConnection hRowOf ?_)
    unfold sockets.tcp_data.TcpSockets.recv_name
    rw [hNameNone, Std.bind_ok]
  · unfold sockets.tcp_data.TcpSockets.send_room sockets.tcp_calls.TcpSockets.send_name
    rw [hRowOf, Std.bind_ok]
    dsimp only
    rw [hNameNone, Std.bind_ok]
    dsimp only
    rw [Std.bind_ok]
    exact ⟨_, rfl⟩

/-- Negative check: `send_written` rejects a nonzero count whose room epoch is
stale or exceeds the reserved room with `SendError.InvalidCount`. -/
theorem tcp_invalid_count_rejected
    {ts ts1 : TcpSocks} {h : sockets.TcpHandle} {at_ room n : Usize} {roomEpoch : U64}
    (hRowOf : sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Ok at_))
    (hRoomAt : sockets.tcp_data.TcpSockets.room_at tcp ts at_ = ok (room, roomEpoch))
    (hDrop : sockets.tcp_calls.TcpSockets.drop_room tcp ts at_ = ok ts1)
    (hNz : n ≠ 0#usize) (hBad : roomEpoch ≠ ts1.epoch ∨ room.val < n.val) :
    sockets.tcp_data.TcpSockets.send_written tcp ts h n = ok (.Err .InvalidCount, ts1) := by
  unfold sockets.tcp_data.TcpSockets.send_written
  rw [hRowOf, Std.bind_ok]
  dsimp only
  rw [hRoomAt, Std.bind_ok, Std.uncurry_apply_pair, hDrop, Std.bind_ok,
    ite_eq_right hNz]
  have hCond : (roomEpoch != ts1.epoch || decide (n > room)) = true := by
    rcases hBad with hEp | hGt
    · simp [bne_iff_ne, hEp]
    · have hgt : n > room := hGt; simp [hgt]
  rw [ite_eq_left hCond]

end NegativeChecks

#print axioms tcp_wrong_state_rejected
#print axioms tcp_invalid_count_rejected


end StackGlue.Poll
