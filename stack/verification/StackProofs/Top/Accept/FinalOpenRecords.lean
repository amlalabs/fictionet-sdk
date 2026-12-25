import StackProofs.Top.Accept.FinalStands

/-! # OPEN: the fields of `RecordsHold` that no theorem gives for one call

NOT PROVED. Each lemma is one field of `RecordsHold` for the records after one
call of a program, from what stands before it. Nothing else is in this file. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerHost IpLayerTop UdpLayerTop Machines Machines.Calls

set_option autoImplicit false

namespace StackAccept.FinalOpen

open StackGlue.Poll StackAccept

variable {p : PublicProfile} {s : Settings} {n : Nat} {before after : p.State} {call : PublicCall p before after}
  {m next : PublicModel p} {seen : List (PublicObservation p)} {entries : List (PublicDeviceEntry p.D)}
  {calls : List (PublicDeviceCall p.D)} {items : List UdpItem} {g : Program} {r : Records} {step : Step}

theorem control (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    IpNow s (r.and (recordsSeen seen items)) fun _ => True := sorry

theorem ipLeft (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    LeftOnly (ipRules s) RfcFormIpReading.ipReading (IpBusy s.ip (ipStart s)) (r.and (recordsSeen seen items)).ipLog (r.and (recordsSeen seen items)).ipEvents := sorry

end StackAccept.FinalOpen
