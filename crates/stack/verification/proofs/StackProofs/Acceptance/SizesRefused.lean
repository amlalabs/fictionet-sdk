import StackProofs.Acceptance.Rules
import StackProofs.Lemmas.TookMem

/-! # A size that IP refused, as TCP has it on record

A connection's path gets smaller after an ICMP error or a size that IP refused (`IcmpPathMtuOk`). TCP can't write such a refusal
by itself: each one on its log is IP's, with the size that IP named. -/

open fictionet_core fictionet_stack
open Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpLayerTopJoin

set_option autoImplicit false

namespace StackAccept

variable {o : Offsets} {s : Settings} {r : Records}

/-- A refusal on a connection's log is of a unit that TCP logs as too large, or IP would have handed it to the connection itself. -/
theorem sizeRefusal_below {log : List (CallsEv fictionet_interface_datagrams.IcmpMessage)} {nm t limit : Nat}
    {x : Tagged fictionet_interface_datagrams.IcmpMessage} (is : x.ev = .entry (.sizeRefusal t limit))
    (there : .conn nm x ∈ toHostLog log) :
    .sizeRefusal limit ∈ log.flatMap CallsEv.below ∨ .host (.conn nm (.sizeRefusal limit)) ∈ log.flatMap CallsEv.below := by
  induction log with
  | nil => cases there
  | cons e log ih =>
    rw [List.flatMap_cons, List.mem_append, List.mem_append]
    suffices .conn nm x ∈ toHostLog log ∨ .sizeRefusal limit ∈ e.below ∨ .host (.conn nm (.sizeRefusal limit)) ∈ e.below by
      rcases this with old | new
      · exact (ih old).imp .inr .inr
      · exact new.imp .inl .inl
    cases e with
    | host e =>
      rcases List.mem_cons.mp there with rfl | old
      · exact .inr (.inr (by simp [CallsEv.below, HostEv.below, Tagged.below, is, TcpProtoSpec.Ev.below, hostBelowToCalls]))
      · exact .inl old
    | _ => grind [toHostLog, CallsEv.below]

/-- **Each size that a connection's log has as refused is one that IP refused.** -/
theorem Crossed.size_refused (crossed : Crossed o s r) {nm t limit : Nat} {x : Tagged fictionet_interface_datagrams.IcmpMessage}
    (is : x.ev = .entry (.sizeRefusal t limit)) (there : .conn nm x ∈ toHostLog (project r.tcpLog)) :
    ∃ size, size.val = limit ∧ .up (.never (.TooLarge size)) ∈ r.ipEvents := by
  have tooLarge : ∀ took : CallsBelow _, took = .sizeRefusal limit ∨ took = .host (.conn nm (.sizeRefusal limit)) →
      took ∈ (project r.tcpLog).flatMap CallsEv.below → ∃ size, size.val = limit ∧ .unsent (.TooLarge size) ∈ r.tcpEvents := by
    intro took kind here
    rw [← base_below (config := s.tcp) (deviceMtu := s.mtu) (key := s.tcpKey) (cookieKey := none)] at here
    obtain ⟨x, came, _, rfl⟩ | ⟨_, no | no | no⟩ := mem_tookBelow (crossed.tcp.below ▸ here : _ ∈ tookBelow _ _ r.tcpEvents)
    · rcases x with ((⟨_, _⟩ | _) | _) | why
      on_goal 4 => cases why
      all_goals rcases kind with kind | kind <;> cases kind
      exact ⟨_, rfl, mem_came_never.mp came⟩
    all_goals rcases kind with rfl | rfl <;> cases no
  obtain ⟨size, rfl, refused⟩ : ∃ size, size.val = limit ∧ .unsent (.TooLarge size) ∈ r.tcpEvents :=
    (sizeRefusal_below is there).elim (tooLarge _ (.inl rfl)) (tooLarge _ (.inr rfl))
  obtain ⟨_, linked, merged, -⟩ := crossed.upper
  have crossedBoth := mem_came_never.mpr (merged.first_sublist.subset (List.mem_map_of_mem refused))
  have told := linked.up ▸ List.mem_map_of_mem (f := Took.told) crossedBoth
  exact ⟨size, rfl, (List.mem_filter.mp (mem_ups.mp told)).1⟩

end StackAccept

#print axioms StackAccept.Crossed.size_refused
