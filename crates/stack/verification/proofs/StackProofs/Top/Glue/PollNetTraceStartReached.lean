import StackProofs.Top.Glue.PollNetTraceStartLower
import StackProofs.Top.Glue.PollNetTraceStartUdp
import StackProofs.Top.Glue.PollNetTraceUdpSendRoomsStart

/-! # What UDP starts from, and the reached state a public trace starts from -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- A fresh socket set has no datagram and no lookup on record, and no source check made. -/
theorem publicUdpStart_of_new {state : p.State} (start : PublicNetStart p state) :
    Nonempty (PublicUdpStart start) := by
  obtain ⟨capacity, occupied, source, _⟩ :=
    initial_socket_set_udp_history p.storage.udpLayer.rows p.storage.udpEntries start.udpNew start.socketsNew
  have host := (socket_set_new_fields start.socketsNew).udpLayerEq
  have made := udp_new_made _ _ _ _ _ start.udpNew
  let history : PublicSourceHistory := ⟨[], [], [], none⟩
  have rows : history.OnRows p.udp _ _ capacity state.sockets := ⟨fun _ no => (nomatch no), _, [], source⟩
  exact ⟨
    { udpCfg := _, udpFacts := _, udpLayer := made.layerFacts, made := by rw [host]; exact made
      udpRows := capacity, history
      rows := occupied.rowCount, log := rfl, ordinary := rfl
      reached := by
        intro m cfgEq factsEq rowsEq historyEq accepted ended
        refine ⟨?_, ?_, ?_, udpRoomsMade_of_new p.storage.udpLayer.rows p.storage.udpEntries start.udpNew
          start.socketsNew, by rw [accepted]; exact fun _ => rfl⟩
        · rw [cfgEq, factsEq, rowsEq, historyEq, accepted]
          exact rows.carrier occupied ⟨rfl, rfl⟩
        · rw [cfgEq, factsEq, rowsEq, historyEq, accepted]
          exact ⟨_, [], source, ⟨rfl, rfl, rfl, rfl⟩⟩
        · rw [accepted, ended]
          refine ⟨none, ⟨List.nodup_nil, fun _ _ member => (by simp at member), fun _ owes => (by cases owes),
            fun _ _ member => (by simp at member), fun _ member => (by simp at member),
            fun _ member => (by simp at member)⟩,
            ⟨?_, fun _ owes => (by cases owes)⟩, by rw [historyEq]; exact .start (by rw [host]; exact made.layerSendError)⟩
          rw [historyEq]
          change false = (_ && true)
          rw [host, made.layerSendError]
          rfl }⟩

/-- Every successful construction is a reached state. -/
theorem public_net_constructed_reached {state : p.State} (start : PublicNetStart p state) :
    ∃ m, p.InitialModel start m ∧ PublicReached p state m :=
  (publicUdpStart_of_new start).elim (public_net_start_reached_of_udp start)

#print axioms publicUdpStart_of_new
#print axioms public_net_constructed_reached

end StackGlue.Poll
