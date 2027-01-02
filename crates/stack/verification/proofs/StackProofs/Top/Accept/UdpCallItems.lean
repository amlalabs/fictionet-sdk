import StackProofs.Top.Accept.QuietRecords
import StackProofs.Top.Accept.CallItems
import StackProofs.Top.Accept.UdpItemsOnce
import StackProofs.Top.Accept.ProgramOf

/-! # What one call of UDP's user adds to the calls on record

A call with its answer comes last in the items. What the records say of a slot after it is what they said before, and
then what the call says.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim UdpLayerTop UdpLayerRfc

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {call : UdpLayerSim.Qy} {answer : UdpLayerSim.An}

/-- The items of one call and its answer. -/
abbrev udpCallItems (call : UdpLayerSim.Qy) (answer : UdpLayerSim.An) : List UdpItem :=
  [.ordinary (.above (.call (.inl (.inl call)))), .ordinary (.up (.answer (.inl (.inl answer))))]

theorem udpCalls_append_call (old : List UdpItem) :
    udpCalls (ordinaryIn (old ++ udpCallItems call answer)) =
      udpCalls (ordinaryIn old) ++ (udpCallOf call answer).toList := by
  rw [ordinaryIn_append, udpCalls_append_of_start (by rintro _ ⟨⟩)]
  simp [udpCalls, ordinaryIn]

theorem boundAt_append_call (slot : Usize) (old : List UdpItem) :
    boundAt slot (udpCalls (ordinaryIn (old ++ udpCallItems call answer))) =
      match udpCallOf call answer with
      | some (.bound _ port at_) =>
        if at_ = slot then some (port.address, port.port) else boundAt slot (udpCalls (ordinaryIn old))
      | some (.closed at_) => if at_ = slot then none else boundAt slot (udpCalls (ordinaryIn old))
      | _ => boundAt slot (udpCalls (ordinaryIn old)) := by
  rw [udpCalls_append_call, boundAt, List.foldl_append, ← boundAt]
  cases udpCallOf call answer with
  | none => rfl
  | some said => cases said <;> rfl

/-- A close that the slot asked answers. -/
theorem udpCalls_close (slot : Usize) (out out' : Slice U8) :
    udpCalls (ordinaryIn (udpCallItems (.Close slot, out) (some (.Closed slot), out'))) = [.closed slot] := by
  simp [udpCalls, udpCallOf, ordinaryIn]

/-- A RECEIVE that the slot asked answers with a datagram. -/
theorem udpCalls_receive (slot : Usize) (out out' : Slice U8) (held : fictionet_interface_datagrams_with_ports.Held Usize) :
    udpCalls (ordinaryIn (udpCallItems (.Receive slot, out) (some (.Received slot (some held)), out'))) =
      [.received slot held (out'.val.take held.datagram.data.val)
        ((out'.val.drop held.datagram.data.val).take held.options.val)] := by
  simp [udpCalls, udpCallOf, ordinaryIn]

theorem boundAt_append_receive (slot asked : Usize) (old : List UdpItem) (out out' : Slice U8)
    (held : fictionet_interface_datagrams_with_ports.Held Usize) :
    boundAt slot (udpCalls (ordinaryIn (old ++ udpCallItems (.Receive asked, out) (some (.Received asked (some held)), out')))) =
      boundAt slot (udpCalls (ordinaryIn old)) := by
  rw [boundAt_append_call]
  simp [udpCallOf]

theorem boundAt_append_close (slot closed : Usize) (old : List UdpItem) (out out' : Slice U8) :
    boundAt slot (udpCalls (ordinaryIn (old ++ udpCallItems (.Close closed, out) (some (.Closed closed), out')))) =
      if closed = slot then none else boundAt slot (udpCalls (ordinaryIn old)) := by
  rw [boundAt_append_call]
  simp [udpCallOf]

theorem permittedAt_append_call (slot : Usize) (old : List UdpItem) (now : Bool) :
    permittedAt slot (ordinaryIn (old ++ udpCallItems call answer)) now =
      permittedAt slot (ordinaryIn (udpCallItems call answer)) (permittedAt slot (ordinaryIn old) now) := by
  rw [ordinaryIn_append]
  generalize ordinaryIn old = log
  fun_induction permittedAt slot log now with
  | case1 _ _ _ _ ih => simpa [permittedAt] using ih
  | case2 e rest now single ih =>
    rw [List.cons_append, permittedAt.eq_6, ih]
    intro call' answer' tail is was
    cases rest with
    | nil => cases was
    | cons b tail' => exact single call' answer' tail' is (by rw [(List.cons.inj was).1])
  | case3 => rfl

/-- The items of steps of UDP are what passed at its upper side. -/
theorem items_of_ran {run : List RetainedUdpEvent} {passed : List UdpPullHistoryItem} {items : List UdpItem}
    (read : UdpItemsOf (PublicObservation.udps (udpRanSeen (p := p) run passed)) items) :
    items = (passed.map PublicUdpHistoryItem.layerEvent).map .ordinary :=
  read.unique (.of_ran run passed)

end StackAccept
