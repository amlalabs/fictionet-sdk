import StackProofs.Top.Accept.UdpItemsCrossed
import StackProofs.Top.Glue.PollNetTraceSawOne

/-! # What the calls that set the interface show of TCP and UDP

They show nothing of TCP, and nothing passes UDP's sides. `setsInterface` names the calls. The step their code made (`PublicCall.Saw`) is the one `SettingOf`
names.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll LinkLayerForm IpLayerTop

variable {p : PublicProfile} {before after : p.State} {call : PublicCall p before after} {m next : PublicModel p}
  {seen : List (PublicObservation p)}

/-- The calls that set the interface, but for a list of addresses that is taken, which the sockets and IP hear of too. -/
def setsInterface : ProgramCall → Bool
  | .addresses _ answer => !answer
  | .routes .. | .routesApplied | .anyIp .. | .group .. | .reassemblyTimeout .. | .receiveLimit .. | .hardware ..
  | .learn4 .. => true
  | _ => false

/-- A step that shows nothing of TCP, and nothing past UDP's sides. -/
structure QuietTransports (seen : List (PublicObservation p)) : Prop where
  tcpSteps : PublicObservation.tcpSteps seen = []
  tcps : PublicObservation.tcps seen = []
  udps : UdpSilentLog (PublicObservation.udps seen)

/-- A step that shows nothing of either. -/
theorem QuietTransports.of_nothing (tcpSteps : PublicObservation.tcpSteps seen = [])
    (tcps : PublicObservation.tcps seen = []) (udps : PublicObservation.udps seen = []) : QuietTransports seen :=
  ⟨tcpSteps, tcps, by rw [udps]; exact ⟨rfl, rfl, fun _ => .nil⟩⟩

theorem QuietTransports.no_items (quiet : QuietTransports seen) {items : List UdpItem}
    (read : UdpItemsOf (PublicObservation.udps seen) items) : items = [] :=
  read.unique quiet.udps.items

theorem QuietTransports.nil : QuietTransports (p := p) [] := .of_nothing rfl rfl rfl

theorem quiet_of_saw (sets : setsInterface (shownBy call) = true) (saw : call.Saw m next seen) :
    QuietTransports seen := by
  have still : call.handsUp = false := by
    cases call with
    | setIpAddrs _ answer => cases answer with | false => rfl | true => exact nomatch sets
    | _ => first | rfl | exact nomatch sets
  rcases saw.cases still with ⟨_, rfl, _⟩ | ⟨_, _, named, _⟩ | ⟨_, named, _⟩ | named | named
  · exact .nil
  · cases call <;> first | exact (named : False).elim | exact nomatch sets
  · cases call <;> first | exact (named : False).elim | exact nomatch sets
  · exact ⟨named.quiet.tcpSteps, named.quiet.tcps, named.quiet.udpSilent⟩
  · cases call <;> first | exact (named : False).elim | exact nomatch sets

#print axioms quiet_of_saw

end StackAccept
