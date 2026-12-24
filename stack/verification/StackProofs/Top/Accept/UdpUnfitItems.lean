import StackProofs.Top.Accept.ProgramOfRecords
import StackProofs.Top.Accept.RecordsOf
import StackProofs.Top.Accept.QuietRecords
import StackProofs.Top.Accept.UdpCrossedOnce
import StackProofs.Top.Glue.PollPublicUdpUnfitLog

/-! # Items of UDP that only say that datagrams no longer fit

A slow sync that starts with nothing owed shows such items and no others (`UdpUnfitLog.items`). They hold no call of
the program, no accepted datagram and no error of a socket.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std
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

namespace UnfitItems

variable {items : List UdpItem} (unfit : UnfitItems items)
include unfit

theorem ordinary : ∀ e ∈ ordinaryIn items, UdpUnfitItem e := fun e here => by
  obtain ⟨item, there, is⟩ := List.mem_filterMap.mp here
  refine unfit.passed e (List.mem_filterMap.mpr ⟨item, there, ?_⟩)
  cases item <;> first | exact is | exact nomatch is

theorem errorsOn (slot : Usize) : errorsOn slot (passedIn items) = [] :=
  List.filterMap_eq_nil_iff.mpr fun e here => by cases unfit.passed e here <;> rfl

theorem noCall : NoUdpCall (ordinaryIn items) :=
  ⟨fun _ here => (nomatch unfit.ordinary _ here), fun _ here => (nomatch unfit.ordinary _ here)⟩

theorem udpCalls_append (log : List UdpItem) : udpCalls (ordinaryIn (log ++ items)) = udpCalls (ordinaryIn log) := by
  rw [ordinaryIn_append, unfit.noCall.udpCalls_append]

theorem permittedAt_append (slot : Usize) (log : List UdpItem) (now : Bool) :
    permittedAt slot (ordinaryIn (log ++ items)) now = permittedAt slot (ordinaryIn log) now := by
  rw [ordinaryIn_append, unfit.noCall.permittedAt_append]

theorem udpCalls : udpCalls (ordinaryIn items) = [] := unfit.udpCalls_append []

end UnfitItems

/-- The ledger over records that grew by such items, with nothing of TCP. -/
theorem ProgramOf.and_unfit {p : PublicProfile} {o : Offsets} {s : Settings} {state : p.State} {g : Program}
    {r more : Records} (before : ProgramOf o s state g r) (tcpLog : more.tcpLog = []) (tcpEvents : more.tcpEvents = [])
    (unfit : UnfitItems more.udpLog) :
    ProgramOf o s state g (r.and more) :=
  before.with_udp_records (by simp [Records.and, tcpLog]) (by simp [Records.and, tcpEvents])
    (fun h mem slot at_ => (congrArg (boundAt slot) (unfit.udpCalls_append _)).trans (before.bound h mem slot at_))
    (fun h mem slot at_ => (before.permitted h mem slot at_).trans (unfit.permittedAt_append slot _ _).symm)
    (fun h => (before.drafted h).trans (by simp [Records.and]))

#print axioms ProgramOf.and_unfit

end StackAccept
