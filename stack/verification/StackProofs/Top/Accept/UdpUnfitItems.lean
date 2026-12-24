import StackProofs.Top.Accept.ProgramOf
import StackProofs.Top.Accept.RecordsOf
import StackProofs.Top.Accept.UdpCrossedOnce
import StackProofs.Top.Glue.PollPublicUdpUnfitLog

/-! # Items of UDP that only say that datagrams no longer fit

A slow sync that starts with nothing owed shows such items and no others (`UdpUnfitLog.items`). They hold no call of
the program, no accepted datagram and no error of a socket.

Nothing here is a clause of the whole-stack statement. -/

open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

/-- UDP accepted no datagram, and all that passed says that a datagram no longer fits. -/
structure UnfitItems (items : List UdpItem) : Prop where
  accepted : acceptedIn items = []
  passed : ∀ e ∈ passedIn items, UdpUnfitItem e

theorem _root_.StackGlue.Poll.UdpUnfitLog.items {log : PublicUdpLog} {items : List UdpItem} (unfit : UdpUnfitLog log)
    (read : UdpItemsOf log items) : UnfitItems items where
  accepted := by rw [read.accepted_eq, unfit.sends]; rfl
  passed := by
    obtain ⟨crossed, crossing, all⟩ := unfit.passed
    rw [(read.crossing crossing.taken).unique crossing]
    exact all

/-- The calls of the program in the items, each with its answer. -/
def callsIn : List UdpEv → List UdpEv
  | .above (.call (.inl (.inl call))) :: .up (.answer (.inl (.inl answer))) :: rest =>
    .above (.call (.inl (.inl call))) :: .up (.answer (.inl (.inl answer))) :: callsIn rest
  | _ :: rest => callsIn rest
  | [] => []

theorem udpCalls_callsIn (log : List UdpEv) : udpCalls (callsIn log) = udpCalls log := by
  fun_induction callsIn log <;> simp_all [udpCalls]

theorem permittedAt_callsIn (slot : Usize) (log : List UdpEv) :
    ∀ now, permittedAt slot (callsIn log) now = permittedAt slot log now := by
  fun_induction callsIn log <;> intro now <;> simp_all [permittedAt]

/-- Such items add no call. -/
theorem callsIn_unfit {more : List UdpEv} (unfit : ∀ e ∈ more, UdpUnfitItem e) (log : List UdpEv) :
    callsIn (log ++ more) = callsIn log := by
  fun_induction callsIn log with
  | case1 call answer rest ih => rw [List.cons_append, List.cons_append, callsIn, ih]
  | case2 e rest single ih =>
    rw [List.cons_append, callsIn.eq_2, ih]
    intro call answer tail is was
    cases rest with
    | nil => exact nomatch unfit _ ((show more = _ from was) ▸ List.mem_cons_self)
    | cons b tail' => exact single call answer tail' is (by rw [(List.cons.inj was).1])
  | case3 =>
    rw [List.nil_append]
    induction more with
    | nil => rfl
    | cons e rest ih =>
      have later := ih fun e here => unfit e (.tail _ here)
      cases unfit e (.head _) <;> simpa [callsIn] using later

namespace UnfitItems

variable {items : List UdpItem} (unfit : UnfitItems items)
include unfit

theorem ordinary : ∀ e ∈ ordinaryIn items, UdpUnfitItem e := fun e here => by
  obtain ⟨item, there, is⟩ := List.mem_filterMap.mp here
  refine unfit.passed e (List.mem_filterMap.mpr ⟨item, there, ?_⟩)
  cases item <;> first | exact is | exact nomatch is

theorem errorsOn (slot : Usize) : errorsOn slot (passedIn items) = [] :=
  List.filterMap_eq_nil_iff.mpr fun e here => by cases unfit.passed e here <;> rfl

theorem callsIn_append (log : List UdpItem) : callsIn (ordinaryIn (log ++ items)) = callsIn (ordinaryIn log) := by
  rw [show ordinaryIn (log ++ items) = _ from List.filterMap_append]
  exact callsIn_unfit unfit.ordinary _

theorem udpCalls_append (log : List UdpItem) : udpCalls (ordinaryIn (log ++ items)) = udpCalls (ordinaryIn log) := by
  rw [← udpCalls_callsIn, unfit.callsIn_append, udpCalls_callsIn]

theorem permittedAt_append (slot : Usize) (log : List UdpItem) (now : Bool) :
    permittedAt slot (ordinaryIn (log ++ items)) now = permittedAt slot (ordinaryIn log) now := by
  rw [← permittedAt_callsIn, unfit.callsIn_append, permittedAt_callsIn]

theorem udpCalls : udpCalls (ordinaryIn items) = [] := unfit.udpCalls_append []

end UnfitItems

end StackAccept
