import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Accept.DatagramsRead

/-! # Datagram records after a public call -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {s : Settings} {n : Nat} {before after : p.State} {call : PublicCall p before after}
  {m next : PublicModel p} {seen : List (PublicObservation p)} {entries : List (PublicDeviceEntry p.D)}
  {calls : List (PublicDeviceCall p.D)} {items : List UdpItem} {g : Program} {r : Records} {step : Step}

/-- The records of the state reached by the call certify all three datagram clauses together. -/
theorem CallRan.datagramsRead (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    DatagramsRead (r.and (recordsSeen seen items)).udpLog (r.and (recordsSeen seen items)).ended :=
  datagrams_read_reached c.there c.records

namespace FinalOpen

theorem datagramsEnds (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    List.Forall₂ (fun e item => ∃ d, (acceptedIn (r.and (recordsSeen seen items)).udpLog)[e.1]? = some d ∧ Finishes d e.2 item)
      (r.and (recordsSeen seen items)).ended ((passedIn (r.and (recordsSeen seen items)).udpLog).filter ends) := c.datagramsRead.ends

theorem datagramsApart (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    ∀ before item after, (r.and (recordsSeen seen items)).udpLog = before ++ .apart item :: after → MayPass (acceptedIn before) item :=
  c.datagramsRead.apart

end FinalOpen

end StackAccept
