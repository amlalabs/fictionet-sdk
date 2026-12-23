import StackProofs.Top.Accept.RecordsOf
import StackProofs.Top.Glue.PollNetTraceReplay
import StackProofs.Top.Glue.PollNetTraceStart

/-! # The records a run carries are those of its model

`RunFrom` (RunRecords.lean) carries the records as what the calls added from the empty records, and the
map reads `RecordsOf n m r` off the model. They agree: at the start the empty records are those of the
start model after its own Link events, and each step of the model adds to both alike.

`RecordsOf.start` takes two facts of the start model that `InitialModel` does not say and the model
built in `public_net_start_reached_of_udp` has: TCP's log and UDP's ordinary run are empty.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile}

/-- The empty records are those of the start model after its own Link events. -/
theorem RecordsOf.start {state : p.State} {start : PublicNetStart p state} {m : PublicModel p}
    (made : p.InitialModel start m) (tcpLog : m.tcpLog = []) (ordinary : m.udp.ordinary = []) :
    RecordsOf m.linkLog.length m {} where
  started := Nat.le_refl _
  linkLog := by simp
  linkEvents := made.link.symm
  ipLog := made.ipLog.symm
  ipEvents := made.ip.symm
  tcpLog := tcpLog.symm
  tcpEvents := made.tcp.symm
  udpRun := ordinary.symm
  udpLog := by rw [made.udp]; exact .nil
  ended := by simp [made.ended]

/-- A step of the model adds to the records what was seen in it. -/
theorem RecordsOf.step {before after : p.State} {call : PublicCall p before after} {m next : PublicModel p}
    {seen : List (PublicObservation p)} {n : Nat} {r : Records} {items : List UdpItem}
    (records : RecordsOf n m r) (valid : call.Valid p m next seen)
    (reads : UdpItemsOf (PublicObservation.udps seen) items) :
    RecordsOf n next (r.and (recordsSeen seen items)) :=
  records.and valid.follows reads

end StackAccept
