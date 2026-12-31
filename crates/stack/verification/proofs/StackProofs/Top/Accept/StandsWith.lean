import StackProofs.Top.Accept.DialsAnswered
import StackProofs.Top.Accept.DialsHeard
import StackProofs.Top.Accept.DialsNotLeft
import StackProofs.Top.Accept.DialsSent
import StackProofs.Top.Accept.DialsTimed
import StackProofs.Top.Accept.DialSyns
import StackProofs.Top.Accept.DraftsHeld
import StackProofs.Top.Accept.IpTimes
import StackProofs.Top.Accept.LinkSent
import StackProofs.Top.Accept.ListensPassive
import StackProofs.Top.Accept.OpensAway
import StackProofs.Top.Accept.PermitsHeld
import StackProofs.Top.Accept.PermittedRows
import StackProofs.Top.Accept.RoomsLent
import StackProofs.Top.Accept.SettingReadsRun
import StackProofs.Top.Accept.SettingsKept
import StackProofs.Top.Accept.SettledPollDue
import StackProofs.Top.Accept.SizesHeld
import StackProofs.Top.Accept.StandsAt
import StackProofs.Top.Accept.SynsFrom
import StackProofs.Top.Accept.TcpFreeBare
import StackProofs.Top.Accept.TcpNamesCounted
import StackProofs.Top.Accept.TcpPlacesHeld
import StackProofs.Top.Accept.TcpSetsNamed
import StackProofs.Top.Accept.UdpNamesHeld
import StackProofs.Top.Glue.PollPublicUdpUnboundIdle
import StackProofs.Top.Glue.PollReturnsTcpTable
import StackProofs.Top.Glue.PollTcpLeavingKept

/-! # What stands between two calls

`StandsWith` is what a replay carries along a trace, with the model named. `StandsWith.step` (StandsStep) is its
step. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll
open StackAcceptJoin (HoldsSettings)

variable {p : PublicProfile}

/-- What a replay carries at a state, with the model named. -/
structure StandsWith (o : Offsets) (s : Settings) (n : Nat) (state : p.State) (m : PublicModel p) (g : Program)
    (r : Records) : Prop where
  reached : PublicReached p state m
  records : RecordsOf n m r
  program : ProgramOf o s state g r
  table : PublicTcpTableKept p state.sockets.tcp
  tcpDue : TcpDueKept state
  places : TcpPlacesHeld s state g r
  freeBare : TcpFreeBare state m
  settings : SettingsHeld state g
  holds : HoldsSettings s m
  unowed : state.sockets.udp.udp.send_error = none
  sets : SetsNamed r
  opens : OpensAway r
  listens : ListensPassive g r
  lent : RoomsLent state g
  leaving : TcpLeavingKept p.tcp state.sockets.tcp
  counted : NamesCounted r
  names : UdpNamesHeld state g
  sizes : SizesHeld s g state
  idle : UdpUnboundIdle p.udp state.sockets.udp
  dials : DialsKept s g r
  syns : DialSyns s.medium g r
  sent : DialsSent s.medium g r
  heard : DialsHeard s g r
  answered : DialsAnswered s state g r
  drafts : DraftsHeld state g r
  permits : PermitsHeld state g
  permitted : PermittedRows state g
  from_ : SynsFrom s state g
  made : LinkSent g r
  notLeft : DialsNotLeft g r
  dated : DialsDated g
  ipTimes : IpTimes s r.ipLog (msOf g.now)

theorem StandsWith.standsAt {o : Offsets} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p}
    {g : Program} {r : Records} (stands : StandsWith o s n state m g r) : StandsAt o s n state g r :=
  ⟨m, stands.reached, stands.records, stands.program, stands.table.ready⟩

/-- The program knows of the memory that each of its sockets has. -/
theorem StandsWith.memory_known {o : Offsets} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p}
    {g : Program} {r : Records} (stands : StandsWith o s n state m g r) : ∀ h ∈ g.tcps, g.memory s r h = g.tcpMemory h :=
  stands.places.known stands.program stands.table stands.reached stands.records stands.holds

end StackAccept
