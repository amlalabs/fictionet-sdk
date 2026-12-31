import StackProofs.Top.Accept.MemoryFrom
import StackProofs.Top.Glue.PollNetTraceCallSaw
import StackProofs.Top.Glue.PollTcpPlacesGrow

/-! # A public call leaves the memory of a TCP row

Unless it brings the row memory, or takes it.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpLayerTopInv (SlotSome)
open TcpProtoSpec.HostCalls (rowPlaces)

set_option autoImplicit false

namespace StackGlue.Poll

open StackAccept

variable {p : PublicProfile} {before after : p.State} {m next : PublicModel p} {i : Usize}
  {row : fictionet_layer_tcp.conn.Conn p.B p.G}

local notation "places" => rowPlaces p.tcp.fictionet_layer_tcpmemoryMemoryInst

/-- A row whose memory the log does not change has what it had. -/
theorem PublicCall.Saw.tcp_memory_kept {call : PublicCall p before after} {seen : List (PublicObservation p)}
    (saw : call.Saw m next seen) (reached : PublicReached p before m) (follows : m.Follows seen next)
    (there : PublicReached p after next) (kept : PublicTcpTableKept p before.sockets.tcp)
    (slot : SlotSome p.tcp.fictionet_layer_tcpmemoryMemoryInst before.sockets.tcp.host i row)
    (none_ : p.tcp.AT_OPEN = ok true → ∀ memory, ¬ MemoryFrom call i.val memory) :
    places after.sockets.tcp.host.rows i.val = places before.sockets.tcp.host.rows i.val := by
  have seated := (reached.tcpTableKept kept call).seated
  obtain ⟨_, was, counted, read, length, -⟩ := kept.seated.sized
  obtain ⟨_, now, _, readNow, -⟩ := seated.sized
  obtain ⟨_, again, inside, held⟩ := slot
  cases Library.ok_inj (counted.symm.trans again)
  have inside := (inside.trans_eq length.symm).trans_le (call.tcp_entries_from kept read readNow).1
  obtain ⟨_, _, _, _, holds⟩ :=
    seated.row now readNow i _ ((slice_getElem?_eq_val _ _).trans (List.getElem?_eq_getElem inside))
  have rel := there.tcp.1
  rw [follows.base, follows.tcpLog] at rel
  rw [show places after.sockets.tcp.host.rows i.val = _ from TcpTop.row_places_unnumbered rel holds,
    show places before.sockets.tcp.host.rows i.val = _ from TcpTop.row_places_unnumbered reached.tcp.1 held]
  refine (TcpLayerTopJoin.placesAfter_name_cases _ _ _ _).resolve_right fun ⟨_, member, fitted⟩ => ?_
  obtain ⟨gives, from_⟩ := saw.memory_from reached follows there kept.seated.sized seated member fitted
  exact none_ gives _ from_

/-- A call on one socket leaves the memory of the row, unless a row takes its memory at an open and the call opens or
ends the socket on it. -/
theorem PublicReached.tcp_memory_kept (reached : PublicReached p before m) (kept : PublicTcpTableKept p before.sockets.tcp)
    (call : PublicCall p before after) (one : call.onListener = false) (still : call.handsUp = false)
    (slot : SlotSome p.tcp.fictionet_layer_tcpmemoryMemoryInst before.sockets.tcp.host i row)
    (away : p.tcp.AT_OPEN = ok true → ∀ h, (shownBy call).newTcp = some h ∨ (shownBy call).goneTcp = some h → h.row.val ≠ i.val) :
    places after.sockets.tcp.host.rows i.val = places before.sockets.tcp.host.rows i.val := by
  obtain ⟨_, _, _, _, saw, ordered, there⟩ := public_call_saw reached call one
  refine saw.tcp_memory_kept reached ordered.valid.follows there kept slot fun gives _ from_ => ?_
  cases from_ with
  | fresh made at_ => exact away gives _ (.inl made) at_
  | gone left at_ => exact away gives _ (.inr left) at_
  | left up => cases still.symm.trans up

end StackGlue.Poll
