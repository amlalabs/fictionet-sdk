import LinkLayer.Lemmas.Arp.ArriveHeard
import LinkLayer.Lemmas.Arp.TableTaught
import LinkLayer.Lemmas.Arp.ToldPacket
import LinkLayer.Top.Form.DisabledV6.Rel
import LinkLayer.Top.Form.Ethernet.Rel

/-! # The rows in date hold pairs that the log of the link names

A row of the ARP table in date at the time of the link has the pair of a call of `Link::learn`, or of
an ARP frame that came from below. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory}

variable {c₀ : _root_.Link.Calls.Config} {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed} {cs : LinkConfigState}

/-- A call of `Link::learn` names the pair, or an ARP frame that came from below does. -/
def Named (l : List LinkConfigEv) (h : LinkCrossed) (pair : Nat × List U8) : Prop :=
  (∃ address mac clock, .directLearn4 address mac clock ∈ l ∧ pair = (address.val, mac.val)) ∨
    ∃ frame, .below frame ∈ h ∧ LinkLayerTop.claim frame.bytes.val = some pair

/-- An event of the log brought the entry. -/
private def Brought (l : List LinkConfigEv) (ea : _root_.Link.Arp.Entry × _root_.Link.Arp.Times) : Prop :=
  (∃ address mac clock, .directLearn4 address mac clock ∈ l ∧
      ea.1 = ⟨0x0800, bytes4 address, mac.val.map _root_.Link.ofWire⟩) ∨
    ∃ e, .normal e ∈ l ∧ TakenFrom ea e

private theorem brought (runs : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs) :
    ∀ ea ∈ cs.state.arp.table, Brought l ea := by
  induction runs with
  | nil start => rw [start]; exact fun _ => nofun
  | @snoc l _ _ e _ step ih =>
    intro ea there
    have before (old : Brought l ea) : Brought (l ++ [e]) ea := old.imp
      (fun ⟨address, mac, clock, inside, same⟩ => ⟨address, mac, clock, List.mem_append_left _ inside, same⟩)
      (fun ⟨e, inside, same⟩ => ⟨e, List.mem_append_left _ inside, same⟩)
    cases e with
    | normal e =>
      exact (table_of_step step.1 there).elim (before ∘ ih ea) fun new => .inr ⟨e, List.mem_concat_self, new⟩
    | directAddress4 _ | directRequest6 _ _ _ _ =>
      exact before (ih ea ((table_of_step step.1 there).resolve_right id))
    | directSetIpv4Broadcasts _ | directSetAddress _ =>
      rw [step] at there
      exact before (ih ea there)
    | directLearn4 address mac clock =>
      rw [step.2] at there
      rcases List.mem_append.mp there with old | new
      · exact before (ih ea (List.mem_of_mem_filter old))
      · exact .inl ⟨address, mac, clock, List.mem_concat_self, by rw [List.mem_singleton.mp new]⟩

/-- An ARP packet taken from a frame is the claim of the frame. -/
private theorem claim_of_taken {frame : List U8} {f : _root_.Link.Eth.Frame} {packet : _root_.Link.Arp.Packet}
    {address : U32} {mac : Std.Array U8 6#usize}
    (received : _root_.Link.Eth.Receives (frame.map _root_.Link.ofWire) (.ok f))
    (typed : ∃ data, f.payload = .typed _root_.Link.Eth.etherTypeArp data)
    (taken : _root_.Link.Arp.ofFrame f = some (.ok packet)) (spa : packet.spa = bytes4 address)
    (sha : packet.sha = mac.val.map _root_.Link.ofWire) :
    LinkLayerTop.claim frame = some (address.val, mac.val) := by
  obtain ⟨data, typed⟩ := typed
  simp only [_root_.Link.Arp.ofFrame, _root_.Link.Eth.Frame.client, typed, ↓reduceIte] at taken
  split at taken
  · rename_i free
    have back : data = (data.map _root_.Link.toWire).map _root_.Link.ofWire := by
      simp only [List.map_map, Function.comp_def, LinkWire.ofWire_toWire, List.map_id']
    rw [Option.some.injEq, back] at taken
    rw [claim_of_carried (_root_.Link.Eth.carried_iff.mpr ⟨f, received, free, back ▸ typed, by decide⟩),
      packetClaim_of_decode taken spa sha mac.property]
  · cases taken

private theorem named (runs : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs)
    (kept : Machines.Calls.Kept (linkConfigRfc c₀) linkReading l h) (plain : PlainLog l) {address : U32}
    {mac : Std.Array U8 6#usize} {t : _root_.Link.Arp.Times}
    (there : (⟨0x0800, bytes4 address, mac.val.map _root_.Link.ofWire⟩, t) ∈ cs.state.arp.table) :
    Named l h (address.val, mac.val) := by
  rcases brought runs _ there with ⟨other, mac_, clock, inside, same⟩ | ⟨e, inside, taken⟩
  · cases bytes4_inj (congrArg _root_.Link.Arp.Entry.spa same)
    exact .inl ⟨address, mac_, clock, inside,
      by rw [LinkLayerReceive.map_ofWire_inj (congrArg _root_.Link.Arp.Entry.sha same)]⟩
  · have named := plain e inside
    unfold PlainFrame at named
    unfold TakenFrom at taken
    split at taken
    · obtain ⟨same, received, packet⟩ := taken
      have came : _root_.Link.Calls.Below.frame _ ∈ l.flatMap (linkConfigRfc c₀).below :=
        List.mem_flatMap_of_mem inside List.mem_cons_self
      rw [kept.below] at came
      obtain ⟨frame, crossed, rfl⟩ := frame_of_tookBelow came
      exact .inr ⟨frame, crossed, claim_of_taken received named packet
        (congrArg _root_.Link.Arp.Entry.spa same).symm (congrArg _root_.Link.Arp.Entry.sha same).symm⟩
    · exact taken.elim

/-- **A row in date holds a pair that the log names.** -/
theorem LinkConfigRel.row_named (rel : LinkConfigRel c₀ s l h) {row : Neighbour} (member : row ∈ LinkLearn.rows s)
    (live : LinkLearn.Live row s.now) : Named l h (row.address.val, row.link.val) := by
  obtain ⟨_, body⟩ := rel
  obtain ⟨_, held⟩ := body.inv.nb_resolved_in_table row member live.1 live.2
  exact named body.runs body.kept body.plain held.mem

/-- The same without IPv6. -/
theorem DisabledV6EthConfigRel.row_named (rel : DisabledV6EthConfigRel c₀ s l h) {row : Neighbour}
    (member : row ∈ LinkLearn.rows s) (live : LinkLearn.Live row s.now) :
    Named l h (row.address.val, row.link.val) := by
  obtain ⟨_, body⟩ := rel
  obtain ⟨_, held⟩ := body.inv.shadow.nb_resolved_in_table row member live.1 live.2
  exact named body.runs (linkReading_eq_core ▸ body.kept) body.plain held.mem

#print axioms LinkConfigRel.row_named
#print axioms DisabledV6EthConfigRel.row_named

end LinkLayerForm
