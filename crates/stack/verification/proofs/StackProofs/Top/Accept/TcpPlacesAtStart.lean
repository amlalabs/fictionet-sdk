import StackProofs.Top.Accept.TcpPlacesHeld

/-! # The places of the TCP table at a fresh network -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {state : p.State}

theorem TcpPlacesHeld.start {start : PublicNetStart p state} {s : Settings} (asked : MadeAsAsked codeOffsets start s)
    {m : PublicModel p} (initial : p.InitialModel start m) (reached : PublicReached p state m) :
    TcpPlacesHeld s state { limit := s.receiveLimit, now := s.started } {} where
  atOpen := asked.tcpAtOpen
  given := nofun
  reaches es read := by
    obtain ⟨_, _, counted, again, length, -⟩ := (start.tcpTableKept reached).seated.sized
    obtain ⟨_, given, counted', -⟩ := TcpTop.new_rows_count_installed p.storage.tcpLayer.rows start.tcpNew start.installed
    rw [(socket_set_new_fields start.socketsNew).tcpHostEq] at counted
    cases Library.ok_inj (counted.symm.trans counted')
    cases Library.ok_inj (read.symm.trans again)
    obtain ⟨_, given', places, -⟩ := asked.tcpPlaces
    cases Library.ok_inj (given.symm.trans given')
    exact ⟨(places.trans length.symm).le, fun _ => length.trans places.symm⟩
  filled := start.tcpRowsFilled initial reached
  memory := nofun
  has := nofun

end StackAccept
