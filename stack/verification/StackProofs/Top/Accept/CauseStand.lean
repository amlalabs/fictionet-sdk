import StackProofs.Top.Accept.GotGave
import StackProofs.Top.Accept.SentToldCalls
import StackProofs.Top.Accept.UdpUnused
import StackProofs.Top.Glue.PollReturnsNeighbour

/-! # What the cause of a long frame reads stands between two calls

`CauseStand iface g r` is what `CallShows.cause` needs of the state before a call beside `StandsWith`: calls lead to
the interface's link, the ledger's frames and octets are on record (`GotGaveOf`), a program that was given no UDP row
sent no datagram (`UdpUnused`), and the octets on TCP's log are octets the program gave (`SentTold`). It holds before
the first call (`CauseStand.start`) and every public call keeps it (`CauseStand.step`). It reads no device.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

structure CauseStand {R MB : Usize} (iface : iface.InterfaceOf R MB) (g : Program) (r : Records) : Prop where
  link : IfaceLinkCalled iface
  ledger : GotGaveOf g r
  udp : UdpUnused g r
  sent : SentTold r.tcpLog r.tcpEvents

variable {p : PublicProfile}

/-- Before the first call. -/
theorem CauseStand.start {state : p.State} (start : PublicNetStart p state) (limit : Usize) (started : Int) :
    CauseStand state.ifaceState { limit := limit, now := started } {} :=
  ⟨start.linkCalled, .start limit started, .start limit started, .start⟩

variable {before after : p.State} {call : PublicCall p before after} {m next : PublicModel p}
  {seen : List (PublicObservation p)} {o : Offsets} {s : Settings} {n : Nat} {g told : Program} {r : Records}
  {step : Step} {items : List UdpItem} {tcpNow : Nat}

/-- **Every public call keeps it.** -/
theorem CauseStand.step (stand : CauseStand before.ifaceState g r) (stands : StandsWith o s n before m g r)
    (saw : call.Saw m next seen) (valid : call.Valid p m next seen) (reached : PublicReached p after next)
    (shown : StepOf call step)
    (frames : framesPassed (recordsSeen seen items).linkEvents =
      (step.read.filter (·.length ≤ g.limit.val)).map .came ++ step.wrote.map .went)
    (tells : Tells o s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step)
    (program : ProgramOf o s after (told.after o s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (r.and (recordsSeen seen items))) :
    CauseStand after.ifaceState (told.after o s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (r.and (recordsSeen seen items)) where
  link := call.keeps_linkCalled stand.link
  ledger := stand.ledger.step frames tells (by rw [shown.said]; exact stands.program.accept_known call)
    (stands.program.names_apart stand.ledger.gone) program.names_apart
  udp := stand.udp.step tells
  sent := stand.sent.of_call stands stand.ledger.answered saw valid reached shown tells

#print axioms CauseStand.start
#print axioms CauseStand.step

end StackAccept
