import StackProofs.Top.Accept.FinalStands

/-! # OPEN: the fields of `RecordsHold` that no theorem gives for one call

NOT PROVED. Each lemma is one field (or one part of `Crossed`) of `RecordsHold` for the records after one
call of a program, from what stands before it. Nothing else is in this file. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerHost IpLayerTop UdpLayerTop Machines Machines.Calls

set_option autoImplicit false

namespace StackAccept.FinalOpen

open StackGlue.Poll StackAccept

variable {p : PublicProfile} {s : Settings} {n : Nat} {before after : p.State} {call : PublicCall p before after}
  {m next : PublicModel p} {seen : List (PublicObservation p)} {entries : List (PublicDeviceEntry p.D)}
  {calls : List (PublicDeviceCall p.D)} {items : List UdpItem} {g : Program} {r : Records} {step : Step}

theorem crossedLower (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    Joined (linkRules s) _root_.Link.Calls.linkReading (ipRules s) RfcFormIpReading.ipReading
      (r.and (recordsSeen seen items)).linkLog (r.and (recordsSeen seen items)).linkEvents (r.and (recordsSeen seen items)).ipLog (r.and (recordsSeen seen items)).ipEvents := sorry

theorem datagramsEnds (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    List.Forall₂ (fun e item => ∃ d, (acceptedIn (r.and (recordsSeen seen items)).udpLog)[e.1]? = some d ∧ Finishes d e.2 item)
      (r.and (recordsSeen seen items)).ended ((passedIn (r.and (recordsSeen seen items)).udpLog).filter ends) := sorry

theorem datagramsApart (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    ∀ before item after, (r.and (recordsSeen seen items)).udpLog = before ++ .apart item :: after → MayPass (acceptedIn before) item := sorry

theorem control (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    IpNow s (r.and (recordsSeen seen items)) fun _ => True := sorry

theorem linkLeft (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    LeftOnly (linkRules s) _root_.Link.Calls.linkReading
      (fun log _ => ¬ (linkRules s).Finished log) (r.and (recordsSeen seen items)).linkLog (r.and (recordsSeen seen items)).linkEvents := sorry

theorem ipLeft (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    LeftOnly (ipRules s) RfcFormIpReading.ipReading (IpBusy s.ip (ipStart s)) (r.and (recordsSeen seen items)).ipLog (r.and (recordsSeen seen items)).ipEvents := sorry

theorem tcpLeft (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    LeftOnly (tcpRules codeOffsets s) TcpLayerTopJoin.tcpReadingWithSettle
      (fun log _ => ¬ (tcpRules codeOffsets s).Finished log) (r.and (recordsSeen seen items)).tcpLog (r.and (recordsSeen seen items)).tcpEvents := sorry

end StackAccept.FinalOpen
