import LinkLayer.Effect.DestinationForSend
import LinkLayer.Lemmas.Arp.Hint.Header
import LinkLayer.Lemmas.PlainFrame
import LinkLayer.Top.Form.DisabledV6.Rel
import LinkLayer.Top.Form.Ethernet.Rel
import LinkLayer.Top.LinksHeard
import LinkLayer.Top.SendTo

/-! # The destination station of an IPv6 packet on Ethernet

For a group it is the address that RFC 2464 7 makes of it, for any other next hop one that a message of Neighbor Discovery
gave for that hop (`LinkConfigRel.send_to_station6`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerArp LinkLayerNdCore LinkLayerNdRecv LinkLayerState
open _root_.Link.Nd (Ip6 IpFields Message)

set_option autoImplicit false

namespace LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory}

variable {c₀ : _root_.Link.Calls.Config} {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed} {cs : LinkConfigState}

/-- A frame that came from below has the message `m` of Neighbor Discovery, in a packet with the fields `ip`, and a host may act
on it. -/
def Came (h : LinkCrossed) (ip : IpFields) (m : Message) : Prop :=
  ∃ frame, .below frame ∈ h ∧ ∃ receiver ether icmp,
    _root_.Link.Calls.CarriesNd (frame.bytes.val.map _root_.Link.ofWire) ether ip icmp ∧ _root_.Link.Nd.Valid receiver ip icmp m

/-- A message that came gives the link address `mac` for `a`: an advertisement or a Redirect for its target, any other message for
its sender. -/
def Named6 (h : LinkCrossed) (a : Ip6) (mac : _root_.Link.Eth.Mac) : Prop :=
  ∃ ip m address, Came h ip m ∧ _root_.Link.Nd.ethLinkAddr address = some mac ∧
    match m.body with
    | .na _ _ _ target | .redirect target _ => a = target ∧ .targetLinkAddr address ∈ m.options
    | _ => a = ip.src ∧ .sourceLinkAddr address ∈ m.options

/-- The message of an event of the log came in a frame from below. -/
private theorem came (kept : Machines.Calls.Kept (linkConfigRfc c₀) linkReading l h) {b f t ip icmp body os d x r}
    (inside : .normal (.nd b f t ip icmp (.accept body os) d x r) ∈ l) (took : Took (.nd b f t ip icmp (.accept body os) d x r)) :
    ∃ m, Came h ip m ∧ m.body = body ∧ os ⊆ m.options := by
  have below : _root_.Link.Calls.Below.frame b ∈ l.flatMap (linkConfigRfc c₀).below :=
    List.mem_flatMap_of_mem inside List.mem_cons_self
  rw [kept.below] at below
  obtain ⟨frame, crossed, rfl⟩ := frame_of_tookBelow below
  obtain ⟨carried, _, _, _, -, receives⟩ := took
  rw [ite_eq_right (by simp [_root_.Link.Calls.NdState.rx])] at receives
  obtain ⟨-, no⟩ | ⟨m, valid, ⟨_, -, is⟩ | ⟨-, no⟩⟩ := receives
  · cases no
  · cases is
    exact ⟨m, ⟨frame, crossed, _, _, _, carried, valid⟩, rfl, fun _ there => List.mem_of_mem_filter (List.mem_of_mem_filter there)⟩
  · cases no

private theorem named (bound : c₀.configuredMtuBound = true)
    (runs : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs)
    (kept : Machines.Calls.Kept (linkConfigRfc c₀) linkReading l h) : ∀ a mac, linkOf cs.state.nd a = some mac → Named6 h a mac := by
  refine linkConfigRuns_linked bound runs fun n inside took a mac is => ?_
  unfold Brings at is
  split at is
  · obtain ⟨m, there, body, options⟩ := came kept inside took
    cases ‹_root_.Link.Nd.Body›
    all_goals
      obtain ⟨is, option⟩ := is
      obtain ⟨o, listed, value⟩ := List.exists_of_findSome?_eq_some option
      split at value
      · exact ⟨_, m, _, there, value, by rw [body]; exact ⟨is, options listed⟩⟩
      · cases value
  · cases is

/-- The link address of a neighbor came in a message for it. -/
private theorem LinkConfigRel.resolved_named (rel : LinkConfigRel c₀ s l h) (bound : c₀.configuredMtuBound = true) {hop : U128}
    {mac : Std.Array U8 6#usize} (known : nd.Nd.resolved lm.mem s.nd hop = ok (some mac)) : Named6 h (ip6Of hop) (macOf mac) := by
  obtain ⟨_, body⟩ := rel
  refine named bound body.runs body.kept _ _ ?_
  obtain ⟨_, run, value⟩ := resolved_spec s.nd hop
  cases Library.ok_inj (run.symm.trans known)
  obtain ⟨row, found, value⟩ := Option.bind_eq_some_iff.mp value.symm
  rw [linkOf, body.inv.cache_eq, found]
  split at value
  · cases value
  next some_ =>
    simp only [Option.bind_some, some_, Bool.false_eq_true, ↓reduceIte, readEntry]
    split at value <;> cases value
    split <;> first | rfl | contradiction

/-- The station of the next hop `hop`. -/
def Station6 (h : LinkCrossed) (hop : Std.Array U8 16#usize) (mac : Std.Array U8 6#usize) : Prop :=
  if hop.val.head? = some 255#u8 then mac.val = 51#u8 :: 51#u8 :: hop.val.drop 12
  else Named6 h (ip6Of (core.num.U128.from_be_bytes hop)) (macOf mac)

/-- **The address `send_to` answers is the station of the next hop**, whatever limit Link has on what it receives. -/
theorem LinkConfigRel.send_to_station6 {ready : lm.State} {limit : Usize}
    (rel : LinkConfigRel c₀ { s with receive_limit := limit } l h)
    (bound : c₀.configuredMtuBound = true) {hop : Std.Array U8 16#usize} {mac : Std.Array U8 6#usize}
    (ethernet : s.medium = .Ethernet) {request : fictionet_interface_packets.Frame U32} (to_ : request.next_hop = .V6 hop)
    (sent : Link.send_to lm.mem s request = ok (.Now mac, ready)) : Station6 h hop mac := by
  obtain ⟨_, body⟩ := id rel
  have coherent : LinkCoherent s := { LinkCoherent.of_stateInv body.inv with }
  have prepared := ethernet_send_to_prepared ethernet sent
  have chosen := (ethernet_header_destination coherent ethernet prepared).2.1
  have same : ready.nd = s.nd := by
    rw [(header_preserves_coherent coherent (send_to_header_now lm.mem s ready request _ _ mac prepared).2).1]
  obtain ⟨slot, slotted⟩ : ∃ slot, Link.destination_slot lm.mem ready (.V6 hop) = ok (some mac, slot) := by
    cases (destination_for_send_effect lm.mem _ _ _).mp (to_ ▸ chosen) with
    | kept slotted _ | remembered slotted _ _ => exact ⟨_, slotted⟩
  have is := destination_slot_v6_inv slotted
  unfold Station6
  split at is
  next group => rwa [ite_eq_left group]
  next host => rw [ite_eq_right host]; exact rel.resolved_named bound (same ▸ is)

/-- With IPv6 off (RFC 8200 section 5) Link sends nothing to an IPv6 next hop. -/
theorem DisabledV6EthConfigRel.never_sends6 {ready : lm.State} {limit : Usize}
    (rel : DisabledV6EthConfigRel c₀ { s with receive_limit := limit } l h)
    {hop : Std.Array U8 16#usize} {mac : Std.Array U8 6#usize} {request : fictionet_interface_packets.Frame U32}
    (to_ : request.next_hop = .V6 hop) : Link.send_to lm.mem s request ≠ ok (.Now mac, ready) := by
  intro sent
  obtain ⟨_, body⟩ := rel
  obtain ⟨_, _, _, headed⟩ := LinkLayerTop.send_to_prepared sent
  have off : v6DisabledHop s request.next_hop := ⟨⟨hop, to_⟩, by
    show s.device_mtu.val < nd.MIN_LINK_MTU.val
    rw [min_link_mtu_eq]; exact body.inv.device_mtu_lt⟩
  cases (header_effect lm.mem s request _).mp (header_answer_of_ok lm.mem s _ request _ headed) with
  | bare on => exact on off
  | v4 _ _ four => cases to_.symm.trans four
  | v6 on => exact on off.2

#print axioms LinkConfigRel.send_to_station6

end LinkLayerForm
