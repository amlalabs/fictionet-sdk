import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Accept.ReadsOfStep
import StackProofs.Top.Accept.ReadsOptions
import StackProofs.Top.Accept.ReadsSource
import StackProofs.Top.Accept.ReadsTcpRefused
import StackProofs.Top.Accept.ReadsTcpStatus
import StackProofs.Top.Accept.ReadsUdpRefused
import StackProofs.Top.Accept.ReadsUdpStatus

/-! # The field `reads` of `CallShows`, for the readings `readJoined` leaves

The clock, the addressing, a source where there is none, and the options and the status of a socket, for one call of a
program from what stands before it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept.CallRan

open StackGlue.Poll StackAccept StackAcceptJoin

variable {p : PublicProfile} {s : Settings} {n : Nat} {before after : p.State} {call : PublicCall p before after}
  {m next : PublicModel p} {seen : List (PublicObservation p)} {entries : List (PublicDeviceEntry p.D)}
  {calls : List (PublicDeviceCall p.D)} {items : List UdpItem} {g : Program} {r : Records} {step : Step}

/-- The readings whose clause a theorem gives from what the join carries. -/
def readJoined : Reading → Bool
  | .group .. | .anyIp _ | .receiveLimit _ | .addresses _ | .routes _ | .medium _ | .mtu _ | .broadcast ..
  | .hardware _ | .reassemblyTimeout _ | .source _ (some _) => true
  | _ => false

theorem readsRest (c : CallRan codeOffsets s n call m next seen entries calls items g r step) {what : Reading}
    (said : step.call = .reads what) (rest : readJoined what = false) :
    ReadsTrue codeOffsets s (r.and (recordsSeen seen items)) g step what := by
  have shown := c.ran.shown
  have stands := c.stood.with_
  have named := shown.said.symm.trans said
  have free : call.layerFree = true := by cases call <;> first | rfl | cases named
  obtain ⟨rfl, rfl⟩ := c.saw.of_free free
  obtain rfl := no_items c.items rfl
  rw [show r.and (recordsSeen [] []) = r from r.and_nothing]
  cases call <;> cases named <;> try cases rest
  case readNow => exact readsTrue_clock codeOffsets s r g shown
  case readAddressing => exact readsTrue_addressing codeOffsets s r g shown
  case sourceFor => exact sourceReadTrue codeOffsets s c.stood.settings.addresses _ shown r g _ _ said
  case tcpOptions minted _ ran => exact readsTrue_tcpOptions stands.program stands.table minted ran r step
  case udpOptions minted _ ran => exact readsTrue_udpOptions stands.program minted ran r step
  case tcpStatus minted answer ran =>
    cases answer with
    | Ok _ => exact readsTrue_tcpStatus stands c.stood.sizes minted ran step
    | Err _ => exact readsTrue_tcpStatus_refused stands.program ran r step
  case udpStatus minted answer ran =>
    cases answer with
    | Ok _ => exact readsTrue_udpStatus stands c.stood.with_.idle c.stood.sizes minted ran step
    | Err _ => exact readsTrue_udpStatus_refused stands.reached stands.program ran r step

#print axioms readsRest

end StackAccept.CallRan
