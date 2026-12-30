import LinkLayer.Lemmas.Arp.ArriveHeard
import LinkLayer.Lemmas.NoIpOwed
import LinkLayer.Top.Form.BareIp.Rel
import LinkLayer.Top.Form.DisabledV6.Rel
import LinkLayer.Top.Form.Ethernet.Rel
import LinkLayer.Top.Mtu.Ipv6Up

/-! # An IPv4 packet the link hands up is of a frame that came

On Ethernet its data, under EtherType 0800; on bare IP the whole frame. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory}

variable {c₀ : _root_.Link.Calls.Config} {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed} {cs : LinkConfigState}

private theorem noIpOwed (runs : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs) :
    NoIpOwed cs.state.nd := by
  induction runs with
  | nil start => rw [start]; exact fun _ => nofun
  | @snoc _ _ _ e _ step ih =>
    cases e with
    | normal _ | directAddress4 _ | directRequest6 _ _ _ _ => exact noIpOwed_of_step step.1 ih
    | directSetIpv4Broadcasts _ | directSetAddress _ => rw [step]; exact ih
    | directLearn4 _ _ _ => rw [step.2]; exact ih

private theorem ipv4_up
    (runs : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs)
    (kept : Machines.Calls.Kept (linkConfigRfc c₀) linkReading l h) (plain : c₀.bareIp = false → PlainLog l) {packet : Slice U8}
        {cast}
    (up : .up (.record (.Packet (.Ipv4 packet cast))) ∈ h) :
    ∃ frame, .below frame ∈ h ∧ if c₀.bareIp then packet.val = frame.bytes.val else
      _root_.Link.Eth.carried (frame.bytes.val.map _root_.Link.ofWire) =
        some (_root_.Link.Eth.etherTypeIPv4, packet.val.map _root_.Link.ofWire) := by
  have took {raw} (there : _root_.Link.Calls.Below.frame raw ∈ l.flatMap (linkConfigRfc c₀).below) :=
    frame_of_tookBelow (kept.below ▸ there)
  obtain ⟨u, made, is⟩ := LinkMtu.forall₂_mem_left kept.up (List.mem_filterMap.mpr ⟨_, up, rfl⟩)
  cases (show u = .ip (.ipv4 (packet.val.map _root_.Link.ofWire) _) from is)
  obtain ⟨e, logged, made⟩ := List.mem_flatMap.mp made
  obtain ⟨_, before, _, reached, step⟩ := LinkMtu.runs_mem runs logged
  cases e with
  | normal e =>
    cases e with
    | station e =>
      cases e with
      | ip wire f out =>
        obtain ⟨_, there, same⟩ := List.mem_map.mp made
        cases same
        cases Option.mem_toList.mp there
        obtain ⟨⟨_, _, ⟨received, _, up, _⟩, _, _, _, medium, _⟩, _⟩ := step
        have ethernet : c₀.bareIp = false := medium.resolve_left nofun
        have free : f.NoVlan := by unfold _root_.Link.Eth.HandsUp at up; grind
        obtain ⟨frame, crossed, rfl⟩ := took (List.mem_flatMap_of_mem logged List.mem_cons_self)
        rw [ethernet]
        exact ⟨frame, crossed, _root_.Link.Eth.carried_iff.mpr ⟨f, received, free, plain ethernet _ logged, by decide⟩⟩
      | _ => cases made
    | bareIpIn wire out =>
      obtain ⟨_, there, same⟩ := List.mem_map.mp made
      cases same
      cases Option.mem_toList.mp there
      obtain ⟨⟨bare, -, up⟩, _⟩ := step
      have whole : packet.val.map _root_.Link.ofWire = wire := by grind
      obtain ⟨frame, crossed, rfl⟩ := took (List.mem_flatMap_of_mem logged List.mem_cons_self)
      rw [show c₀.bareIp = true from bare]
      exact ⟨frame, crossed, LinkLayerReceive.map_ofWire_inj whole⟩
    | up _ _ =>
      cases List.mem_singleton.mp made
      obtain ⟨⟨_, _, owed, _⟩, _⟩ := step
      exact absurd rfl (noIpOwed reached _ (owed ▸ List.mem_append_right _ List.mem_cons_self) _)
    | _ => simp [linkConfigRfc, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at made
  | _ => cases made

theorem LinkConfigRel.ipv4_up (ethernet : c₀.bareIp = false) (rel : LinkConfigRel c₀ s l h) {packet : Slice U8} {cast}
    (up : .up (.record (.Packet (.Ipv4 packet cast))) ∈ h) :
    ∃ frame, .below frame ∈ h ∧ _root_.Link.Eth.carried (frame.bytes.val.map _root_.Link.ofWire) =
      some (_root_.Link.Eth.etherTypeIPv4, packet.val.map _root_.Link.ofWire) :=
  let ⟨_, body⟩ := rel
  by simpa [ethernet] using LinkLayerForm.ipv4_up body.runs body.kept (fun _ => body.plain) up

/-- The same without IPv6. -/
theorem DisabledV6EthConfigRel.ipv4_up (ethernet : c₀.bareIp = false) (rel : DisabledV6EthConfigRel c₀ s l h)
    {packet : Slice U8} {cast} (up : .up (.record (.Packet (.Ipv4 packet cast))) ∈ h) :
    ∃ frame, .below frame ∈ h ∧ _root_.Link.Eth.carried (frame.bytes.val.map _root_.Link.ofWire) =
      some (_root_.Link.Eth.etherTypeIPv4, packet.val.map _root_.Link.ofWire) :=
  let ⟨_, body⟩ := rel
  by simpa [ethernet] using LinkLayerForm.ipv4_up body.runs (linkReading_eq_core ▸ body.kept) (fun _ => body.plain) up

/-- On bare IP the packet is the frame. -/
theorem BareIpLogRel.ipv4_up {ahead : Prop} (rel : BareIpLogRel ahead c₀ s l h) {packet : Slice U8} {cast}
    (up : .up (.record (.Packet (.Ipv4 packet cast))) ∈ h) : ∃ frame, .below frame ∈ h ∧ packet.val = frame.bytes.val :=
  let ⟨_, body⟩ := rel
  have bare : c₀.bareIp = true := body.inv.bareIp_true
  by simpa [bare] using LinkLayerForm.ipv4_up body.runs (linkReading_eq_core ▸ body.kept) (fun no => by rw [bare] at no; cases no) up

/-- On bare IP the rules hand up every IPv4 packet that they took, whole. -/
theorem bare_ipv4_up {log more : List LinkConfigEv} (allowed : (linkConfigRfc c₀).Allowed (log ++ more)) (bare : c₀.bareIp = true)
    {first : UInt8} {rest : List UInt8} (four : first.toNat / 16 = 4)
    (took : .frame (first :: rest) ∈ more.flatMap (linkConfigRfc c₀).below) :
    .ip (.ipv4 (first :: rest) .unicast) ∈ more.flatMap (linkConfigRfc c₀).up := by
  obtain ⟨_, runs⟩ := allowed
  obtain ⟨e, logged, is⟩ := List.mem_flatMap.mp took
  obtain ⟨_, cs, _, -, step⟩ := LinkMtu.runs_mem runs (List.mem_append_right log logged)
  refine List.mem_flatMap_of_mem logged ?_
  have never : (effectiveConfig c₀ cs).bareIp ≠ false := by
    rw [show (effectiveConfig c₀ cs).bareIp = c₀.bareIp from rfl, bare]; nofun
  cases e with
  | normal e =>
    cases e with
    | station e =>
      obtain ⟨⟨_, _, _, _, _, _, medium, _⟩, _⟩ := step
      obtain rfl := medium.resolve_right never
      cases is
    | bareIpIn wire out =>
      obtain rfl := _root_.Link.Calls.Below.frame.inj (List.mem_singleton.mp is)
      obtain ⟨⟨-, -, up⟩, _⟩ := step
      simp only [four, ↓reduceIte] at up
      subst up
      exact List.mem_singleton_self _
    | nd => exact absurd step.1.2.1 never
    | ipv6DisabledDrop => exact absurd step.1.1 never
    | _ => first | (cases is; done) | exact nomatch List.mem_singleton.mp is
  | _ => cases is

end LinkLayerForm
