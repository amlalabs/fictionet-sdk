import StackProofs.Top.Accept.RecordsOf
import StackProofs.Top.Glue.PollNetTraceSawOne

/-! # What the calls that set the interface show of TCP and UDP

They show nothing of TCP. Of UDP `syncSockets` shows the datagrams that no longer fit the sizes it brings, and the
others nothing. `setsInterface` names the others. The step their code made (`PublicCall.Saw`) is the one `SettingOf`
names.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll LinkLayerForm IpLayerTop

variable {p : PublicProfile} {before after : p.State} {call : PublicCall p before after} {m next : PublicModel p}
  {seen : List (PublicObservation p)}

/-- The calls that set the interface alone. -/
def setsInterface : ProgramCall → Bool
  | .addresses .. | .routes .. | .anyIp .. | .group .. | .reassemblyTimeout .. | .receiveLimit .. | .hardware ..
  | .learn4 .. => true
  | _ => false

/-- A step that shows nothing of TCP, and of UDP at most that datagrams no longer fit. -/
structure QuietTransports (seen : List (PublicObservation p)) : Prop where
  tcpSteps : PublicObservation.tcpSteps seen = []
  tcps : PublicObservation.tcps seen = []
  udps : UdpUnfitLog (PublicObservation.udps seen)

/-- A step that shows nothing of either. -/
theorem QuietTransports.of_nothing (tcpSteps : PublicObservation.tcpSteps seen = [])
    (tcps : PublicObservation.tcps seen = []) (udps : PublicObservation.udps seen = []) : QuietTransports seen :=
  ⟨tcpSteps, tcps, by rw [udps]; exact .nil⟩

theorem QuietTransports.nil : QuietTransports (p := p) [] := .of_nothing rfl rfl rfl

private theorem quiet_configuration (link : List LinkConfigEv) (ip : List IpNativeRoutedEv) :
    QuietTransports (p := p) (configurationSeen link ip) :=
  let ⟨_, _, _, _, tcpSteps, tcps, _, udps, _⟩ := configurationSeen_reads link ip
  .of_nothing tcpSteps tcps udps

private theorem quiet_of_setting (sets : setsInterface (shownBy call) = true) (named : call.SettingOf m next seen) :
    QuietTransports seen := by
  cases call with
  | setHardwareAddr => rcases named with ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact .of_nothing rfl rfl rfl
  | setIpAddrs =>
    rcases named with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
    · exact .nil
    · exact quiet_configuration _ _
  | learnNeighbour4 =>
    obtain ⟨_, _, _, rfl⟩ := named
    apply QuietTransports.of_nothing <;> simp [PublicObservation.tcpSteps, PublicObservation.tcps,
      PublicObservation.udps, List.filterMap_map]
  | setReassemblyTimeout =>
    obtain ⟨_, rfl⟩ := named
    apply QuietTransports.of_nothing <;> simp [lowerSeen, PublicObservation.tcpSteps, PublicObservation.tcps,
      PublicObservation.udps, List.filterMap_map]
  | syncSockets => exact nomatch sets
  | _ =>
    first
      | exact (named : False).elim
      | (obtain ⟨_, rfl⟩ := named
         exact quiet_configuration _ _)

theorem quiet_of_saw (sets : setsInterface (shownBy call) = true) (saw : call.Saw m next seen) :
    QuietTransports seen := by
  have noPoll : call.isPoll = false := by cases call <;> first | rfl | exact nomatch sets
  rcases saw.cases noPoll with ⟨_, rfl, _⟩ | ⟨_, _, named, _⟩ | ⟨_, named, _⟩ | named | named
  · exact .nil
  · cases call <;> first | exact (named : False).elim | exact nomatch sets
  · cases call <;> first | exact (named : False).elim | exact nomatch sets
  · exact quiet_of_setting sets named
  · cases call <;> first | exact (named : False).elim | exact nomatch sets

theorem quiet_of_sync {synced : p.Sockets}
    {ran : iface.InterfaceOf.sync_sockets p.tcp p.udp before.ifaceState before.sockets = ok synced}
    (unowed : before.sockets.udp.udp.send_error = none)
    (saw : (PublicCall.syncSockets (p := p) (before := before) synced ran).Saw m next seen) : QuietTransports seen := by
  rcases saw.of_setting rfl with ⟨_, _, rfl⟩ | ⟨_, _, _, _, tcpSteps, tcps, _, unfit, _⟩
  · exact .nil
  · exact ⟨tcpSteps, tcps, unfit unowed⟩

#print axioms quiet_of_saw
#print axioms quiet_of_sync

end StackAccept
