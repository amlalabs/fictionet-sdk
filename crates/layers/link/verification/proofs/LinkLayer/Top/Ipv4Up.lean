import LinkLayer.Lemmas.Arp.ArriveHeard
import LinkLayer.Lemmas.NoIpOwed
import LinkLayer.Top.Form.DisabledV6.Rel
import LinkLayer.Top.Form.Ethernet.Rel
import LinkLayer.Top.Mtu.Ipv6Up

/-! # An IPv4 packet the link hands up is the data of a frame that came

On Ethernet, under EtherType 0800. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkLayerForm

variable {c₀ : _root_.Link.Calls.Config} {s : ArrayLink} {l : List LinkConfigEv} {h : LinkCrossed} {cs : LinkConfigState}

private theorem noIpOwed (runs : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs) :
    NoIpOwed cs.state.nd := by
  induction runs with
  | nil start => rw [start]; exact fun _ => nofun
  | @snoc _ _ _ e _ step ih =>
    cases e with
    | normal _ | directAddress4 _ | directRequest6 _ _ _ _ => exact noIpOwed_of_step step.1 ih
    | directSetIpv4Broadcasts _ | directSetAddress _ => rw [step]; exact ih
    | directLearn4 _ _ _ => rw [step.2]; exact ih

private theorem ipv4_up (ethernet : c₀.bareIp = false)
    (runs : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs)
    (kept : Machines.Calls.Kept (linkConfigRfc c₀) linkReading l h) (plain : PlainLog l) {packet : Slice U8} {cast}
    (up : .up (.record (.Packet (.Ipv4 packet cast))) ∈ h) :
    ∃ frame, .below frame ∈ h ∧ _root_.Link.Eth.carried (frame.bytes.val.map _root_.Link.ofWire) =
      some (_root_.Link.Eth.etherTypeIPv4, packet.val.map _root_.Link.ofWire) := by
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
        obtain ⟨⟨_, _, ⟨received, _, up, _⟩, _⟩, _⟩ := step
        have untagged : f.tag = none := by unfold _root_.Link.Eth.HandsUp at up; grind
        have came : _root_.Link.Calls.Below.frame wire ∈ l.flatMap (linkConfigRfc c₀).below :=
          List.mem_flatMap_of_mem logged List.mem_cons_self
        rw [kept.below] at came
        obtain ⟨frame, crossed, rfl⟩ := frame_of_tookBelow came
        obtain ⟨kind, data⟩ := typed_received received untagged (plain _ logged)
        exact ⟨frame, crossed, (word_eq _ 12).trans kind.symm,
          LinkLayerReceive.map_ofWire_inj (data.trans List.map_drop.symm)⟩
      | _ => cases made
    | bareIpIn _ _ => cases ethernet.symm.trans step.1.1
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
  LinkLayerForm.ipv4_up ethernet body.runs body.kept body.plain up

/-- The same without IPv6. -/
theorem DisabledV6EthConfigRel.ipv4_up (ethernet : c₀.bareIp = false) (rel : DisabledV6EthConfigRel c₀ s l h)
    {packet : Slice U8} {cast} (up : .up (.record (.Packet (.Ipv4 packet cast))) ∈ h) :
    ∃ frame, .below frame ∈ h ∧ _root_.Link.Eth.carried (frame.bytes.val.map _root_.Link.ofWire) =
      some (_root_.Link.Eth.etherTypeIPv4, packet.val.map _root_.Link.ofWire) :=
  let ⟨_, body⟩ := rel
  LinkLayerForm.ipv4_up ethernet body.runs (linkReading_eq_core ▸ body.kept) body.plain up

end LinkLayerForm
