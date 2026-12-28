import StackProofs.Top.Glue.PollUdpColdWildcardArrivalShadow
import StackProofs.Top.Glue.PollUdpUnblocked

/-! # UDP table facts under a change made to every socket

`UdpNonTxBody.with_sockets` is the frame for a native loop that applies one
function to every populated row, when the function keeps the socket's name and
receive queue. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section UdpEverySocket

variable {UM U P Rows Addr : Type}
private abbrev uRowsEv (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

namespace UdpEverySocket

variable {mem : memory.Memory UM U P Rows Addr} {f : Socket U P → Socket U P} {before after : Rows}

theorem fwd (all : UdpEverySocket mem f before after) {i : Usize} {sock : Socket U P}
    (read : (uRowsEv mem).row before i = ok (some sock)) :
    (uRowsEv mem).row after i = ok (some (f sock)) := by
  rw [all.row, read, Std.bind_ok, Option.map_some]

theorem back (all : UdpEverySocket mem f before after) {i : Usize} {sock : Socket U P}
    (read : (uRowsEv mem).row after i = ok (some sock)) :
    ∃ old, (uRowsEv mem).row before i = ok (some old) ∧ sock = f old := by
  rw [all.row] at read
  obtain ⟨place, old, read⟩ := Library.bind_ok_inv read
  cases place with
  | none => cases Library.ok_inj read
  | some sk => exact ⟨sk, old, (Option.some.inj (Library.ok_inj read)).symm⟩

theorem none_back (all : UdpEverySocket mem f before after) {i : Usize}
    (read : (uRowsEv mem).row after i = ok none) : (uRowsEv mem).row before i = ok none := by
  rw [all.row] at read
  obtain ⟨place, old, read⟩ := Library.bind_ok_inv read
  cases place with
  | none => exact old
  | some sk => cases Library.ok_inj read

end UdpEverySocket

end UdpEverySocket

end StackGlue.Poll
