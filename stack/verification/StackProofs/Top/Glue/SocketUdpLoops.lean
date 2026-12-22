import StackProofs.Top.Glue.SocketUdpDrains
import FictionetStack.Groups.sockets_udp_UdpSockets_pull_heads_loop
import FictionetStack.Groups.sockets_udp_UdpSockets_pull_single_loop0

/-! # The loops of `pull_all`, step by step

`pull_single` has one Rust loop, which the translation gives five times, and `pull_heads` has one.
All six pull UDP until a pull answers nothing and keeps the turn. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack
open sockets.udp.UdpSockets

set_option autoImplicit false

namespace StackGlue

variable {UM UE U P Rows Addr : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "UdpSet" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- The six loops leave the same set. -/
structure SocketUdpLoops (udp : sockets.UdpMemory UM UE U P Rows Addr) (s : UdpSet) (now : U64) (s' : UdpSet) :
    Prop where
  heads : pull_heads udp s now = ok s'
  noRow : pull_single_loop0 udp s now = ok s'
  noHead : pull_single_loop1 udp s now = ok s'
  notReady : pull_single_loop2 udp s now = ok s'
  deferred : pull_single_loop3 udp s now = ok s'
  pending : pull_single_loop4 udp s now = ok s'

namespace SocketUdpLoops

variable {s mid s' : sockets.udp.UdpSockets UM UE U P Rows Addr} {now : U64}

/-- A pull that answers nothing and keeps the turn ends them. -/
theorem stop (read : pull_once udp s now = ok (false, s')) (turn : s'.udp.turn = s.udp.turn) :
    SocketUdpLoops udp s now s' := by
  constructor
  · rw [pull_heads_eq, pull_heads_loop.eq_def]
    simp only [read, Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, turn]
    rw [← turn]
  · rw [pull_single_loop0.eq_def]
    simp only [read, Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
  · rw [pull_single_loop1.eq_def]
    simp only [read, Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
  · rw [pull_single_loop2.eq_def]
    simp only [read, Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
  · rw [pull_single_loop3.eq_def]
    simp only [read, Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
  · rw [pull_single_loop4.eq_def]
    simp only [read, Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]

/-- A pull that answers something is followed by the next. -/
theorem next (read : pull_once udp s now = ok (true, mid)) (tail : SocketUdpLoops udp mid now s') :
    SocketUdpLoops udp s now s' := by
  constructor
  · have rest := tail.heads
    rw [pull_heads_eq] at rest ⊢
    rw [pull_heads_loop.eq_def]
    simp only [read, Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte]
    exact rest
  · rw [pull_single_loop0.eq_def]
    simp only [read, Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte]
    exact tail.noRow
  · rw [pull_single_loop1.eq_def]
    simp only [read, Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte]
    exact tail.noHead
  · rw [pull_single_loop2.eq_def]
    simp only [read, Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte]
    exact tail.notReady
  · rw [pull_single_loop3.eq_def]
    simp only [read, Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte]
    exact tail.deferred
  · rw [pull_single_loop4.eq_def]
    simp only [read, Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte]
    exact tail.pending

/-- They have one answer. -/
theorem unique (one : SocketUdpLoops udp s now mid) (two : SocketUdpLoops udp s now s') : s' = mid :=
  Library.ok_inj (two.noRow.symm.trans one.noRow)

end SocketUdpLoops

#print axioms SocketUdpLoops.stop
#print axioms SocketUdpLoops.next

end StackGlue
