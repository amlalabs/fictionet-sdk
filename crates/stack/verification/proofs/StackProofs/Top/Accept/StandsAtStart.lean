import StackProofs.Top.Accept.ProgramOfStart
import StackProofs.Top.Accept.StandsStep
import StackProofs.Top.Accept.TcpPlacesAtStart
import StackProofs.Top.Accept.UdpNamesStart
import StackProofs.Top.Accept.UdpUnboundIdleCall

/-! # What stands at a fresh network

At the first ledger and with no record, a network the constructors made has with its model everything of
`StandsWith`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {state : p.State}

/-- Everything that stands between two calls stands at a fresh network, for the settings it was made and runs with. -/
theorem standsWith_start {start : PublicNetStart p state} {s : Settings} (run : MadeAsRun codeOffsets start s)
    {m : PublicModel p} (initial : p.InitialModel start m) (reached : PublicReached p state m) :
    StandsWith codeOffsets s m.linkLog.length state m { limit := s.receiveLimit, now := s.started } {} where
  reached := reached
  records := .start initial initial.tcpLog initial.udpOrdinary
  program := programOf_start run initial reached
  table := start.tcpTableKept reached
  tcpDue := .start start reached
  places := .start run.asked initial reached
  freeBare := start.tcpFreeBare initial
  settings := .start run.asked initial reached
  holds := .of_start run initial
  unowed := start.udpUnowed
  sets := nofun
  opens := .start
  listens := nofun
  lent := fun _ some_ => (some_ rfl).elim
  leaving := start.leaving_kept
  counted := Nat.le_refl _
  names := .start start rfl fun _ => rfl
  sizes := .start run rfl
  idle := start.udp_unbound_idle
  dials := .start s
  syns := .start s
  sent := .start s
  heard := .start s
  answered := .start s state
  drafts := nofun
  permits := nofun
  permitted := nofun
  from_ := .start s state
  made := .start s
  notLeft := fun _ dialled => (List.not_mem_nil dialled).elim
  dated := fun _ dialled => (List.not_mem_nil dialled).elim
  ipTimes := .start s _

#print axioms standsWith_start

end StackAccept
