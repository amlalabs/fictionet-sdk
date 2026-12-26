import StackProofs.Acceptance.HopOctets

/-! # A host asks its link for an IPv4 hop from an address it has

IP asks the link for the next hop of a TCP segment that has a source: an address of the host, or one that it takes in, and it
takes one in only by a route to an address it has. So the host has an IPv4 address (`request_from_address`). -/

open Aeneas Aeneas.Std Result fictionet_core IpLayerWire
open fictionet_layer_ip IpLayerHost IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackAccept

/-- What asks the link for a next hop for a transport is one of two events. -/
private theorem unsent_event {H : Whole.Hosts} {ch : Whole.Choices} {e : Whole.Ev} {req : Whole.SendRequest}
    {hop : List UInt8} {bytes tos : Nat} (asked : .request req ∈ (Whole.whole H ch).above e)
    (gave : .request hop bytes tos ∈ (Whole.whole H ch).down e) :
    (∃ now clock why, e = .send4Unsent now clock req why hop bytes tos) ∨
      ∃ now why, e = .send6Unsent now req why hop bytes tos := by
  cases e <;> rcases asked with _ | ⟨_, ⟨⟩⟩ <;> rcases gave with _ | ⟨_, ⟨⟩⟩
  · exact .inl ⟨_, _, _, rfl⟩
  · exact .inr ⟨_, _, rfl⟩

private theorem unsent_from {cfg : HostConfig} {ch : Whole.Choices} {q q' : Whole.State} {now clock : Nat}
    {why : StackBoundary.SendRefusal} {req : Whole.SendRequest} {hop : List UInt8} {bytes tos : Nat}
    (step : Whole.Step cfg ch q (.send4Unsent now clock req why hop bytes tos) q') (tcp : req.protocol = 6) :
    (∃ a, cfg.local4 a = true) ∧ FirstHop cfg q.paths ⟨req.ipv6, req.source, req.destination, req.tos⟩ hop ∧
      req.destination.length = 4 := by
  obtain ⟨-, -, goes, _, ⟨-, -, long, -, -, protocol, -, -, -, -, -, -, -, -, -, from_, -⟩, -, -⟩ :=
    step.1 (List.replicate _ 0) List.length_replicate
  refine ⟨?_, goes, long⟩
  rcases from_ with ⟨own, -⟩ | ⟨-, -, -, udp⟩
  · exact ⟨_, own⟩
  · exact absurd (udp.symm.trans (protocol.trans tcp)) (by decide)

variable {c : fictionet_layer_ip.Config} {st st' : IpEvolvedState} {e : IpNativeRoutedEv}

private theorem has_address {a : List UInt8} (own : (st.hostConfig c).local4 a = true) : st.addrs4 ≠ [] := by
  intro none_
  obtain ⟨_, among, -⟩ := List.any_eq_true.mp (show (st.addrs4.map _).any _ = true from own)
  rw [none_] at among
  cases among

/-- **IP asks the link for the hop of a TCP segment over IPv4** when the host has an IPv4 address, and the hop is one. -/
theorem request_from_address (four : Four st) (step : IpNativeRoutedStep c st e st') {req : Whole.SendRequest}
    {hop : List UInt8} {bytes tos : Nat} (asked : .request req ∈ ipNativeRoutedAbove c e)
    (gave : .request hop bytes tos ∈ ipNativeRoutedDown c e) (v4 : req.ipv6 = false) (tcp : req.protocol = 6) :
    st.addrs4 ≠ [] ∧ hop.length = 4 := by
  have routers := four.routers c
  have not_six {P : List UInt8 → Prop}
      (six : ∀ payload : List UInt8, payload.length = req.length → req.ipv6 = true ∧ P payload) : False :=
    absurd (v4.symm.trans (six (List.replicate _ 0) List.length_replicate).1) (by decide)
  cases e with
  | evolved e =>
    obtain ⟨step, -, -⟩ := step
    cases e with
    | normal e =>
      obtain ⟨⟨-, _, ⟨⟨_, step, -⟩, -⟩, -⟩, -⟩ := step
      rcases unsent_event asked gave with ⟨_, _, why, rfl⟩ | ⟨_, _, rfl⟩
      · obtain ⟨⟨_, own⟩, goes, long⟩ := unsent_from (ch := ipChoices) (why := why) step tcp
        exact ⟨has_address own, firstHop_four routers four.named goes v4 long⟩
      · exact (not_six step.1).elim
    | routed e _ sg4 sg6 =>
      obtain ⟨-, -, -, -, -, _, ⟨⟨_, step, -⟩, -⟩, -⟩ := step
      rcases unsent_event asked gave with ⟨_, _, why, rfl⟩ | ⟨_, _, rfl⟩
      · obtain ⟨⟨_, own⟩, goes, long⟩ := unsent_from (ch := ipChoices) (why := why) step tcp
        exact ⟨has_address (c := c) own, firstHop_four (static_four routers sg4 sg6) four.named goes v4 long⟩
      · exact (not_six step.1).elim
    | taken e _ address sg4 sg6 =>
      obtain ⟨-, -, -, taking, -, -, _, ⟨⟨_, step, -⟩, -⟩, -⟩ := step
      rcases unsent_event asked gave with ⟨_, _, why, rfl⟩ | ⟨_, _, rfl⟩
      · obtain ⟨⟨_, own⟩, goes, long⟩ := unsent_from (ch := ipChoices) (why := why) step tcp
        refine ⟨?_, firstHop_four (cfg := hostConfigTaking (hostConfigWithStatic (st.hostConfig c) sg4 sg6) address)
          (static_four routers sg4 sg6) four.named goes v4 long⟩
        rcases Bool.or_eq_true_iff.mp own with own | named
        · exact has_address (c := c) own
        · obtain ⟨own, is, -⟩ := (Option.any_eq_true _ _).mp named
          obtain ⟨_, -, held⟩ := (Option.any_eq_true _ _).mp (Bool.and_eq_true_iff.mp (taking.v4 own is).1).2
          obtain ⟨_, among, -⟩ := List.any_eq_true.mp held
          exact List.ne_nil_of_mem among
      · exact (not_six step.1).elim
    | routedWrap4 =>
      obtain ⟨_, _, _, _, _, _, _, rfl, -⟩ := step
      exact absurd (List.mem_singleton.mp asked) nofun
    | routedWrap6 =>
      obtain ⟨_, _, _, _, rfl, -⟩ := step
      exact absurd (List.mem_singleton.mp asked) nofun
    | setting => cases gave
    | _ => cases asked
  | _ => cases asked

#print axioms request_from_address

end StackAccept
