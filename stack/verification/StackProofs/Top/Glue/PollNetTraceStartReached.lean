import StackProofs.Top.Glue.PollNetTraceStartLower
import StackProofs.Top.Glue.PollNetTraceStartUdp
import StackProofs.Top.Glue.PollNetTraceUdpSendRoomsStart
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryEmbed

/-! # What UDP starts from, and the reached state a public trace starts from -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- A fresh UDP layer holds no report. -/
theorem udp_new_no_report {UM U P Rows Addr : Type} {mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr}
    {cfg : fictionet_layer_udp.memory.Config} {host : fictionet_layer_udp.memory.HostConfig}
    {arenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {u : fictionet_layer_udp.Udp UM U P Rows Addr}
    (ran : fictionet_layer_udp.Udp.new mem cfg host arenas = ok (some u)) : u.send_error = none := by
  unfold fictionet_layer_udp.Udp.new at ran
  repeat' first
    | (cases Library.ok_inj ran; done)
    | (obtain rfl := Option.some.inj (Library.ok_inj ran); rfl)
    | split at ran
    | obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran

/-- A fresh socket set has no datagram and no lookup on record, and no source check made. -/
theorem publicUdpStart_of_new {state : p.State} (start : PublicNetStart p state) :
    Nonempty (PublicUdpStart start) := by
  obtain ⟨cfg, capacity, facts, run, layer, made, _, occupied, cold, checks⟩ :=
    initial_socket_set_udp_history p.storage.udpLayer.rows p.storage.udpEntries start.udpNew start.socketsNew
  let history : PublicSourceHistory := ⟨[], [], [], none, fun _ => .none⟩
  have owing : ColdWildcardManyOwingState p.udp.fictionet_layer_udpmemoryMemoryInst cfg facts capacity
      state.sockets.udp.udp [] [] run [] [] none :=
    ⟨cold.run, cold.kept, coldWildcardManyBody_nil_iff.mpr cold.body, fun _ => cold.slotSound⟩
  have checked : UdpTableChecksTrue p.udp.fictionet_layer_udpmemoryMemoryInst (cfgWithLive cfg run.live)
      state.sockets.udp.udp := by
    intro i sock read
    obtain ⟨check4, check6, off, _⟩ := checks i sock read
    refine ⟨fun on => (nomatch off.symm.trans on), ?_⟩
    split
    · exact ⟨.inl check4, .inl check6⟩
    · exact ⟨.inl check4, check6⟩
    · exact ⟨check4, .inl check6⟩
  have none_ : UdpSendQueuesSound p.udp.fictionet_layer_udpmemoryMemoryInst state.sockets.udp.udp := by
    intro n i sock es met pay _ _ read view
    have empty := (checks i sock read).2.2.2
    have none_ : es = [] := List.eq_nil_of_length_eq_zero (by rw [← view.len, empty]; rfl)
    rw [none_]; exact ⟨fun _ here => (nomatch here), trivial⟩
  have source : PublicSourceState p.udp.fictionet_layer_udpmemoryMemoryInst cfg facts capacity
      state.sockets.udp.udp [] [] run [] [] (fun _ => .none) none :=
    publicSourceState_wildcards_iff.mpr ⟨coldWildcardManyResolving_none_iff.mpr owing, checked, none_, rfl⟩
  have rows : history.OnRows p.udp cfg facts capacity state.sockets :=
    ⟨(fun _ _ waits => nomatch waits), run, [], source⟩
  exact ⟨
    { udpCfg := cfg, udpFacts := facts, udpLayer := layer, made, udpRows := capacity, history
      rows := occupied.rowCount, log := rfl, ordinary := rfl
      reached := by
        intro m cfgEq factsEq rowsEq historyEq accepted ended
        refine ⟨?_, ?_, ?_, udpRoomsMade_of_new p.storage.udpLayer.rows p.storage.udpEntries start.udpNew
          start.socketsNew, by rw [accepted]; exact fun _ => rfl⟩
        · rw [cfgEq, factsEq, rowsEq, historyEq, accepted]
          exact rows.carrier occupied ⟨rfl, rfl⟩
        · rw [cfgEq, factsEq, rowsEq, historyEq, accepted]
          exact ⟨run, [], source, ⟨rfl, rfl, rfl, rfl⟩⟩
        · rw [accepted, ended]
          refine ⟨none, ⟨List.nodup_nil, fun _ _ member => (by simp at member), fun _ owes => (by cases owes),
            fun _ _ member => (by simp at member), fun _ member => (by simp at member),
            fun _ member => (by simp at member)⟩,
            ⟨?_, fun _ owes => (by cases owes)⟩⟩
          rw [historyEq]
          change false = (_ && true)
          rw [(socket_set_new_fields start.socketsNew).udpLayerEq, udp_new_no_report start.udpNew]
          rfl }⟩

/-- Every successful construction is a reached state. -/
theorem public_net_constructed_reached {state : p.State} (start : PublicNetStart p state) :
    ∃ m, p.InitialModel start m ∧ PublicReached p state m :=
  (publicUdpStart_of_new start).elim (public_net_start_reached_of_udp start)

#print axioms publicUdpStart_of_new
#print axioms public_net_constructed_reached

end StackGlue.Poll
