import Connections
import Reply

namespace EndToEnd
open Connections

private theorem checked_fact {ms : List Move} {q : Queues} {fact : Prop}
    (checks : Check q ms) (member : Move.check fact ∈ ms) : fact := by
  induction ms generalizing q with
  | nil => cases member
  | cons m rest ih =>
    rcases List.mem_cons.mp member with eq | tail
    · subst m
      exact checks.1
    · exact ih checks.2 tail

private theorem input_from_ip {i : UdpSpec.IpInput} {o : UdpSpec.Observation}
    (facts : ∀ p, Move.check p ∈ udp (.ipStep (some i)) o → p) :
    i.FromIp [serverAddress] := by
  cases i with
  | icmp e =>
    cases o <;> exact False.elim (facts False (by simp [udp]))
  | datagram d =>
    cases o with
    | stepped took =>
      cases took with
      | false => exact False.elim (facts False (by simp [udp]))
      | true => exact facts (UdpSpec.FromIp [serverAddress] d) (by simp [udp])
    | _ => exact False.elim (facts False (by simp [udp]))

theorem Connected.inputs_from_ip {h : History} (connected : Connected h) (i : UdpSpec.IpInput)
    (member : UdpSpec.Action.ipStep (some i) ∈ (udpCalls h).map Prod.fst) :
    i.FromIp [serverAddress] := by
  obtain ⟨w, calls, _, visible, checks, _⟩ := connected
  obtain ⟨⟨a, o⟩, located, same⟩ := List.mem_map.mp member
  change a = _ at same
  subst a
  obtain ⟨e, recorded, event⟩ := List.mem_filterMap.mp located
  rw [← visible] at recorded
  obtain ⟨⟨et, original⟩, atCall, rfl⟩ := List.mem_map.mp recorded
  have actual : et.call = .udp (.ipStep (some i)) o := by
    cases he : et.call <;> simp [udpEvent, he] at event
    simp_all
  apply input_from_ip (o := o)
  intro p hp
  apply checked_fact checks
  exact List.mem_flatMap.mpr ⟨(et, original), atCall, by simpa [movesWith, actual] using hp⟩

/-- Every datagram read by the application has a valid UDP receive witness,
and every datagram passed down to IP has a UDP encoding witness. -/
theorem udp_on_wire {h : History} (conforms : Conforms h) (connected : Connected h) :
    ∀ o ∈ (udpCalls h).map Prod.snd, o.OnWire [serverAddress] udpConfig.requireChecksum := by
  obtain ⟨_, run⟩ := conforms.udp
  exact (UdpSpec.run_refines_protocol udpConfig [serverAddress] services Reply.ip_below
    run connected.inputs_from_ip).1

#print axioms udp_on_wire
end EndToEnd
