import IpLayer.Top.Form.MarkedAddresses
import IpLayer.Top.Runs.LinkRefused
import StackProofs.Acceptance.HopOctets

/-! # A host asks its link for a hop from an address it has

IP asks the link for the next hop of a TCP segment that has a source: an address of the host, or one that it takes in, and it
takes one in only by a route to an address it has. So the host has an IPv4 address when the segment is IPv4
(`request_from_address`), and one that the link told it is assigned when it is IPv6 (`request_from_marked`). -/

open Aeneas Aeneas.Std Result fictionet_core IpLayerWire
open fictionet_layer_ip IpLayerHost IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackAccept

private theorem unsent_from {cfg : HostConfig} {ch : Whole.Choices} {q q' : Whole.State} {now clock : Nat}
    {why : StackBoundary.SendRefusal} {req : Whole.SendRequest} {hop : List UInt8} {bytes tos : Nat}
    (step : Whole.Step cfg ch q (.send4Unsent now clock req why hop bytes tos) q') (tcp : req.protocol = 6) :
    (∃ a, cfg.local4 a = true) ∧ FirstHop cfg q.paths ⟨req.ipv6, req.source, req.destination, req.tos⟩ hop ∧
      req.destination.length = 4 := by
  obtain ⟨-, -, goes, _, ⟨-, -, long, -, -, protocol, -, -, -, -, -, -, -, -, -, -, from_, -⟩, -, -⟩ :=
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
      obtain ⟨⟨-, _, ⟨_, step, -⟩, -⟩, -⟩ := step
      rcases unsent_event asked gave with ⟨_, _, why, rfl⟩ | ⟨_, _, rfl⟩
      · obtain ⟨⟨_, own⟩, goes, long⟩ := unsent_from (ch := ipChoices) (why := why) step tcp
        exact ⟨has_address own, firstHop_four routers four.named goes v4 long⟩
      · exact (not_six step.1).elim
    | routed e _ sg4 sg6 =>
      obtain ⟨-, -, -, -, -, _, ⟨_, step, -⟩, -⟩ := step
      rcases unsent_event asked gave with ⟨_, _, why, rfl⟩ | ⟨_, _, rfl⟩
      · obtain ⟨⟨_, own⟩, goes, long⟩ := unsent_from (ch := ipChoices) (why := why) step tcp
        exact ⟨has_address (c := c) own, firstHop_four (static_four routers sg4 sg6) four.named goes v4 long⟩
      · exact (not_six step.1).elim
    | taken e _ address sg4 sg6 =>
      obtain ⟨-, -, -, taking, -, -, _, ⟨_, step, -⟩, -⟩ := step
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
  | inHost => cases gave
  | _ => cases asked

private theorem unsent_from6 {cfg : HostConfig} {ch : Whole.Choices} {q q' : Whole.State} {now : Nat}
    {why : StackBoundary.SendRefusal} {req : Whole.SendRequest} {hop : List UInt8} {bytes tos : Nat}
    (step : Whole.Step cfg ch q (.send6Unsent now req why hop bytes tos) q') (tcp : req.protocol = 6) :
    ∃ a : U128, cfg.own6 (natBytes 16 a.val) = true := by
  obtain ⟨-, -, -, -, _, ⟨-, long, -, named, packet, _, -, ⟨from_, -, -, -, away⟩, -, -, -, source, -⟩, -, -⟩ :=
    step.1 (List.replicate _ 0) List.length_replicate
  rcases from_ with own | none_ | ⟨no, -⟩
  · exact ⟨⟨packet.header.src⟩, own⟩
  · rw [source, addr6, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ((beNat_lt _ _ 16).trans_eq (by norm_num))] at none_
    have octets := beNat_of_wire_length _ 16 long
    rw [none_] at octets
    have := named (octets ▸ by decide)
    simp [Initialization6Send, Whole.SendRequest.send, tcp] at this
  · cases no

private theorem marked_own {a : U128} (held : ∀ cidr ∈ st.q.six.held, Marked st.q.six cidr.1)
    (own : (st.hostConfig c).own6 (natBytes 16 a.val) = true) : ∃ a : U128, Marked st.q.six (natBytes 16 a.val) := by
  obtain ⟨cidr, here, same⟩ := List.any_eq_true.mp (show st.q.six.held.any _ = true from own)
  exact ⟨a, (beq_iff_eq.mp same) ▸ held cidr here⟩

/-- **IP asks the link for the hop of a TCP segment over IPv6** when the link told it that an address is assigned. -/
theorem request_from_marked (held : ∀ cidr ∈ st.q.six.held, Marked st.q.six cidr.1) (step : IpNativeRoutedStep c st e st')
    {req : Whole.SendRequest} {hop : List UInt8} {bytes tos : Nat} (asked : .request req ∈ ipNativeRoutedAbove c e)
    (gave : .request hop bytes tos ∈ ipNativeRoutedDown c e) (v6 : req.ipv6 = true) (tcp : req.protocol = 6) :
    ∃ a : U128, Marked st.q.six (natBytes 16 a.val) := by
  have not_four {cfg : HostConfig} {q q' : Whole.State} {now clock : Nat} {why : StackBoundary.SendRefusal}
      (step : Whole.Step cfg ipChoices q (.send4Unsent now clock req why hop bytes tos) q') : False := by
    obtain ⟨-, -, -, _, ⟨four, -⟩, -⟩ := step.1 (List.replicate _ 0) List.length_replicate
    exact absurd (four.symm.trans v6) (by decide)
  cases e with
  | evolved e =>
    obtain ⟨step, -, -⟩ := step
    cases e with
    | normal e =>
      obtain ⟨⟨-, _, ⟨_, step, -⟩, -⟩, -⟩ := step
      rcases unsent_event asked gave with ⟨now, clock, why, rfl⟩ | ⟨now, why, rfl⟩
      · exact (not_four (now := now) (clock := clock) (why := why) step).elim
      · obtain ⟨_, own⟩ := unsent_from6 (ch := ipChoices) (now := now) (why := why) step tcp
        exact marked_own held own
    | routed e =>
      obtain ⟨-, -, -, -, -, _, ⟨_, step, -⟩, -⟩ := step
      rcases unsent_event asked gave with ⟨now, clock, why, rfl⟩ | ⟨now, why, rfl⟩
      · exact (not_four (now := now) (clock := clock) (why := why) step).elim
      · obtain ⟨_, own⟩ := unsent_from6 (ch := ipChoices) (now := now) (why := why) step tcp
        exact marked_own (c := c) held own
    | taken =>
      obtain ⟨-, -, -, taking, -, -, _, ⟨_, step, -⟩, -⟩ := step
      rcases unsent_event asked gave with ⟨now, clock, why, rfl⟩ | ⟨now, why, rfl⟩
      · exact (not_four (now := now) (clock := clock) (why := why) step).elim
      · obtain ⟨_, own⟩ := unsent_from6 (ch := ipChoices) (now := now) (why := why) step tcp
        rcases Bool.or_eq_true_iff.mp own with own | named
        · exact marked_own (c := c) held own
        · obtain ⟨own, is, -⟩ := (Option.any_eq_true _ _).mp named
          obtain ⟨router, -, among⟩ := (Option.any_eq_true _ _).mp (Bool.and_eq_true_iff.mp (taking.v6 own is).1).2
          obtain ⟨cidr, here, same⟩ := List.any_eq_true.mp among
          exact ⟨router, (beq_iff_eq.mp same) ▸ held cidr here⟩
    | routedWrap4 =>
      obtain ⟨_, _, _, _, _, _, _, rfl, -⟩ := step
      exact absurd (List.mem_singleton.mp asked) nofun
    | routedWrap6 =>
      obtain ⟨_, _, _, _, rfl, -⟩ := step
      exact absurd (List.mem_singleton.mp asked) nofun
    | setting => cases gave
    | _ => cases asked
  | inHost => cases gave
  | _ => cases asked

end StackAccept
