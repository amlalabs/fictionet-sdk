import Library
import FictionetStack.Groups.sockets_udp_UdpSockets_add

/-! # How the UDP table adds a socket

`add` takes a free row. When there is none it asks the storage for one more, and takes that. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {UM UE U P Rows Addr : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "Table" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- What `add` did from `before`. -/
inductive UdpAddRan (udp : sockets.UdpMemory UM UE U P Rows Addr) (before : Table) :
    core.result.Result sockets.UdpHandle sockets.Full → Table → Prop
  /-- A row was free. -/
  | free {h after} (ran : sockets.udp.UdpSockets.add_from udp before 0#usize = ok (.Ok h, after)) :
      UdpAddRan udp before (.Ok h) after
  /-- None was, and there was no more. -/
  | full {searched after} (ran : sockets.udp.UdpSockets.add_from udp before 0#usize = ok (.Err (), searched))
      (refused : sockets.udp.UdpSockets.grow udp searched = ok (false, after)) : UdpAddRan udp before (.Err ()) after
  /-- None was, and the storage made one more. -/
  | made {rows searched larger answer after} (counted : sockets.udp.UdpSockets.rows udp before = ok rows)
      (ran : sockets.udp.UdpSockets.add_from udp before 0#usize = ok (.Err (), searched))
      (grew : sockets.udp.UdpSockets.grow udp searched = ok (true, larger))
      (last : sockets.udp.UdpSockets.add_from udp larger rows = ok (answer, after)) : UdpAddRan udp before answer after

theorem udp_add_ran {before after : Table} {answer} (ran : sockets.udp.UdpSockets.add udp before = ok (answer, after)) :
    UdpAddRan udp before answer after := by
  unfold sockets.udp.UdpSockets.add at ran
  obtain ⟨rows, counted, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨free, searched⟩, first, ran⟩ := Library.bind_ok_inv ran
  cases free with
  | Ok h =>
    simp only [core.result.Result.is_ok, Std.bind_ok, uncurry_apply_pair, ↓reduceIte] at ran
    cases Library.ok_inj ran
    exact .free first
  | Err full =>
    simp only [core.result.Result.is_ok, Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at ran
    obtain ⟨⟨more, larger⟩, grew, ran⟩ := Library.bind_ok_inv ran
    cases more with
    | false =>
      cases Library.ok_inj ran
      exact .full first grew
    | true => exact .made counted first grew ran

/-- A free row is taken. -/
theorem udp_add_of_free {before after : Table} {rows : Usize} {h}
    (counted : sockets.udp.UdpSockets.rows udp before = ok rows)
    (ran : sockets.udp.UdpSockets.add_from udp before 0#usize = ok (.Ok h, after)) :
    sockets.udp.UdpSockets.add udp before = ok (.Ok h, after) := by
  unfold sockets.udp.UdpSockets.add
  simp only [counted, ran, core.result.Result.is_ok, Std.bind_ok, uncurry_apply_pair, ↓reduceIte]

end StackEffect
