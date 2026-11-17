import Connections
import ControlRun

namespace EndToEnd.Control
open Connections Ingress DnsEngine.Satisfiable

private noncomputable def script (cs : List Call) := cs.flatMap (moves Reply.host.write)

private theorem script_append (a b : List Call) : script (a ++ b) = script a ++ script b :=
  List.flatMap_append

private theorem writable (t : Turn) : (output t).wire?.isSome = true := by cases t <;> rfl

private theorem command (t : Turn) :
    DnsLayers.destination (output t) (bytes t) = some (.udp (Reply.commandFor (bytes t))) := by
  cases t <;> rfl

private theorem ipRequest (t : Turn) :
    UdpIpBoundary.send (UdpSpec.outgoing (Reply.commandFor (bytes t)) serverAddress) =
      .ok (req t) := rfl

private theorem fromIp (k : Sample) : UdpSpec.FromIp [serverAddress] (datagram k) := by
  cases k <;> rfl

private theorem setup_checks :
    Check empty (script [.dns (.replaceZones [zone]) none, .udp listen (.stepped true),
      .udp .drainAnswer boundAnswer]) ∧
      Connections.finish empty (script [.dns (.replaceZones [zone]) none, .udp listen (.stepped true),
        .udp .drainAnswer boundAnswer]) = empty := by
  exact ⟨⟨rfl, ⟨⟨rfl, rfl⟩, trivial⟩⟩, rfl⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem cycle_checks (t : Turn) :
    Check empty (script (cycle t)) ∧ Connections.finish empty (script (cycle t)) = empty := by
  have transfer := udp_to_dns (sample t)
  have convert := ip_to_udp (sample t)
  have wrote := writer t
  have wire := writable t
  have cmd := command t
  have reqOk := ipRequest t
  have fromHost := fromIp (sample t)
  cases t <;>
    simp [cycle, script, networkLeg, moves, movesWith, network, ip, toUdp, release, udp,
      dns, write, offerWire, takeOne, admitted, transmitted, incoming, convert, transfer,
      wrote, wire, cmd, reqOk, fromHost, Check, Local, accepted, Connections.finish, next,
      empty, Function.update] <;>
    constructor
  all_goals first
    | (funext ch; cases ch <;> rfl)
    | (repeat' constructor)

private theorem joined (cs ds : List Call) (a : Check empty (script cs) ∧
    Connections.finish empty (script cs) = empty) (b : Check empty (script ds) ∧
    Connections.finish empty (script ds) = empty) :
    Check empty (script (cs ++ ds)) ∧ Connections.finish empty (script (cs ++ ds)) = empty := by
  rw [script_append, check_append]
  refine ⟨⟨a.1, by rw [a.2]; exact b.1⟩, ?_⟩
  unfold Connections.finish
  rw [List.foldl_append]
  change Connections.finish (Connections.finish empty (script cs)) (script ds) = empty
  rw [a.2, b.2]

theorem connected : Connected history := by
  apply connected_of_checks Reply.host.write
    ⟨Reply.host_laws.writeSound, Reply.host_laws.writeComplete⟩
  have all := joined _ _ (joined _ _ (joined _ _ setup_checks (cycle_checks .first))
    (cycle_checks .malformed)) (cycle_checks .repeatQuery)
  simpa [historyMoves, history, calls, List.flatMap_map, Function.comp_def, schedule, script] using all.1

#print axioms connected
end EndToEnd.Control
