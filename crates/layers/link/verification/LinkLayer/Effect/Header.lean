import Library
import FictionetLayerLink
import LinkLayer.Effect.Decide
import LinkLayer.Effect.RememberNeighbour

/-! # Link send preparation and its neighbour hint

Both translated entry points make the same prepared decision. The stack
reads the destination MAC from it and the layer join reads the header
lengths. Their resulting Link states are identical. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

private def asSendTo : layer.Sending (Std.Array U8 6#usize) fictionet_interface_datagrams.SendRefusal → SendTo
  | .Now header => .Now header.requested
  | .Later => .Later
  | .Never why => .Never why

private def asDevice : layer.Sending (Std.Array U8 6#usize) fictionet_interface_datagrams.SendRefusal → Sending
  | .Now header => .Now { len := header.len, requested := (), least := header.least }
  | .Later => .Later
  | .Never why => .Never why

/-- The answer of the Link decision before recording a neighbour hint.
Proofs about MTU, resolution and frame lengths use this readout. -/
def headerAnswer (s : Link M A N O N6 R6 D6 Ow OU) (rq : fictionet_interface_packets.Frame U32) :
    Result Sending := do
  let decision ← Link.decide mem s rq
  match decision with
  | .Now header => ok (.Now ⟨header.len, (), header.least⟩)
  | .Later => ok .Later
  | .Never why => ok (.Never why)

theorem header_effect (s : Link M A N O N6 R6 D6 Ow OU) (rq : fictionet_interface_packets.Frame U32)
    (o : Sending) : headerAnswer mem s rq = ok o ↔ HeaderRun mem s rq o := by
  unfold headerAnswer
  constructor
  · intro h
    obtain ⟨d, decided, h⟩ := Library.bind_ok_inv h
    cases decide_to_run mem decided with
    | @answer o' run _ =>
      cases o' <;> cases Result.ok_injective h <;> exact run
    | now run _ _ =>
      cases Result.ok_injective h
      exact run
  · intro run
    obtain ⟨mac, slot, decided⟩ := decide_of_header mem run
    rw [decide_of_run mem decided, Std.bind_ok]
    cases o <;> rfl

/-- The native send and layer header return the same complete Link state
from one translated preparation, including the resolved neighbour hint. -/
theorem send_to_header (s : Link M A N O N6 R6 D6 Ow OU) (rq : fictionet_interface_packets.Frame U32)
    (answer : layer.Sending (Std.Array U8 6#usize) fictionet_interface_datagrams.SendRefusal)
    (next : Link M A N O N6 R6 D6 Ow OU)
    (prepared : Link.prepare_header mem s rq = ok (answer, next)) :
    Link.send_to mem s rq = ok (asSendTo answer, next) ∧
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header mem s rq = ok (asDevice answer, next) := by
  unfold Link.send_to Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
  cases answer <;> simp only [prepared, bind_ok, uncurry_apply_pair, asSendTo, asDevice, and_self]

theorem send_to_header_now (s next : Link M A N O N6 R6 D6 Ow OU)
    (rq : fictionet_interface_packets.Frame U32) (len least : Usize) (mac : Std.Array U8 6#usize)
    (prepared : Link.prepare_header mem s rq = ok (.Now ⟨len, mac, least⟩, next)) :
    Link.send_to mem s rq = ok (.Now mac, next) ∧
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header mem s rq =
      ok (.Now ⟨len, (), least⟩, next) :=
  send_to_header mem s rq _ next prepared

/-- `send_to` answers what `header` answers, with the destination in place of the lengths. -/
theorem send_to_of_header {s next : Link M A N O N6 R6 D6 Ow OU}
    {rq : fictionet_interface_packets.Frame U32} {answer : Sending}
    (run : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header mem s rq = ok (answer, next)) :
    match answer with
    | .Now hd => ∃ mac, Link.prepare_header mem s rq = ok (.Now ⟨hd.len, mac, hd.least⟩, next) ∧
        Link.send_to mem s rq = ok (.Now mac, next)
    | .Later => Link.send_to mem s rq = ok (.Later, next)
    | .Never why => Link.send_to mem s rq = ok (.Never why, next) := by
  have opened := run
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header at opened
  obtain ⟨⟨ready, after⟩, prepared, _⟩ := Library.bind_ok_inv opened
  obtain ⟨sent, headed⟩ := send_to_header mem s rq ready after prepared
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (headed.symm.trans run)
  cases ready with
  | Now hd => exact ⟨hd.requested, prepared, sent⟩
  | Later | Never _ => exact sent

/-- Planning a ready header records the resolved row when the decision
carries one and leaves the state alone for an already known address. -/
theorem header_prepared_now
    (s : Link M A N O N6 R6 D6 Ow OU) (rq : fictionet_interface_packets.Frame U32)
    (len least : Usize) (mac : Std.Array U8 6#usize) (slot : Usize)
    (decided : Link.decide mem s rq = ok (.Now ⟨len, (mac, slot), least⟩)) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header mem s rq =
      Std.bind (if (slot != core.num.Usize.MAX) = true
        then Link.remember_neighbour mem s slot else ok s)
        (fun next => ok (.Now ⟨len, (), least⟩, next)) := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header Link.prepare_header
  rw [decided, bind_ok]
  by_cases h : (slot != core.num.Usize.MAX) = true
  · simp only [h, ↓reduceIte, Std.bind_assoc, bind_ok, uncurry_apply_pair]
  · simp only [h, Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair]

/-- The header's state change either leaves Link alone or writes only the
hint built from the slot that resolved the IPv4 destination. -/
theorem prepare_header_frame (s next : Link M A N O N6 R6 D6 Ow OU)
    (rq : fictionet_interface_packets.Frame U32) (answer : _)
    (prepared : Link.prepare_header mem s rq = ok (answer, next)) :
    s = next ∨ ∃ slot, RememberNeighbourRun mem s slot next := by
  unfold Link.prepare_header at prepared
  obtain ⟨decision, _, step⟩ := Library.bind_ok_inv prepared
  cases decision with
  | Later => simp at step; exact Or.inl step.2
  | Never why => simp at step; exact Or.inl step.2
  | Now header =>
    obtain ⟨len, ⟨mac, slot⟩, least⟩ := header
    change (if (slot != core.num.Usize.MAX) = true then
        Std.bind (Link.remember_neighbour mem s slot)
          (fun remembered => ok (.Now ⟨len, mac, least⟩, remembered))
      else ok (.Now ⟨len, mac, least⟩, s)) = ok (answer, next) at step
    split at step
    ·
      obtain ⟨_, remembered, result⟩ := Library.bind_ok_inv step
      cases Result.ok_injective result
      exact Or.inr ⟨slot, (remember_neighbour_effect mem _ _ _).mp remembered⟩
    · simp at step
      exact Or.inl step.2

/-- On Ethernet a frame whose destination no row holds goes there and leaves the link as it was. -/
theorem send_to_unplaced {s next : Link M A N O N6 R6 D6 Ow OU} {rq : fictionet_interface_packets.Frame U32}
    {mac sentTo : Std.Array U8 6#usize} (eth : s.medium = .Ethernet)
    (slotted : Link.destination_slot mem s rq.next_hop = ok (some mac, core.num.Usize.MAX))
    (sent : Link.send_to mem s rq = ok (.Now sentTo, next)) : sentTo = mac ∧ next = s := by
  unfold Link.send_to Link.prepare_header at sent
  obtain ⟨⟨ready, after⟩, prepared, sent⟩ := Library.bind_ok_inv sent
  obtain ⟨decision, decided, prepared⟩ := Library.bind_ok_inv prepared
  cases decide_to_run mem decided with
  | @answer o _ bare =>
    cases o with
    | Now hd => cases eth.symm.trans (bare hd rfl)
    | Later | Never _ => cases Library.ok_inj prepared; cases (Library.ok_pair_inj sent).1
  | now _ _ placedAt =>
    cases Library.ok_inj (slotted.symm.trans placedAt)
    simp only [placed, uncurry_apply_pair, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at prepared
    cases Library.ok_inj prepared
    cases Library.ok_inj sent
    exact ⟨rfl, rfl⟩

/-- `Link::send_to` leaves the link `header` leaves. -/
theorem header_of_send_to (s next : Link M A N O N6 R6 D6 Ow OU)
    (rq : fictionet_interface_packets.Frame U32) (answer : SendTo)
    (run : Link.send_to mem s rq = ok (answer, next)) :
    ∃ sent, Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header mem s rq = ok (sent, next) := by
  unfold Link.send_to at run
  obtain ⟨⟨ready, after⟩, prepared, returned⟩ := Library.bind_ok_inv run
  refine ⟨asDevice ready, ?_⟩
  rw [(send_to_header mem s rq ready after prepared).2]
  cases ready <;> (cases (Library.ok_pair_inj returned).2; rfl)

/-- A successful native header has the answer returned by the pure
decision, including when it warms the hint. -/
theorem header_answer_of_ok (s next : Link M A N O N6 R6 D6 Ow OU)
    (rq : fictionet_interface_packets.Frame U32) (answer : Sending)
    (run : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header mem s rq = ok (answer, next)) :
    headerAnswer mem s rq = ok answer := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header at run
  obtain ⟨⟨ready, s₁⟩, prepared, returned⟩ := Library.bind_ok_inv run
  have output : answer = asDevice ready := by
    cases ready <;> simp_all [asDevice]
  subst answer
  unfold Link.prepare_header at prepared
  obtain ⟨decision, decided, prep⟩ := Library.bind_ok_inv prepared
  unfold headerAnswer
  rw [decided, bind_ok]
  cases decision with
  | Later =>
    cases Result.ok_injective prep
    rfl
  | Never why =>
    cases Result.ok_injective prep
    rfl
  | Now header =>
    obtain ⟨len, ⟨mac, slot⟩, least⟩ := header
    change (if (slot != core.num.Usize.MAX) = true then
        Std.bind (Link.remember_neighbour mem s slot)
          (fun remembered => ok (.Now ⟨len, mac, least⟩, remembered))
      else ok (.Now ⟨len, mac, least⟩, s)) = ok (ready, s₁) at prep
    split at prep
    · obtain ⟨_, _, h⟩ := Library.bind_ok_inv prep
      cases Result.ok_injective h
      rfl
    · cases Result.ok_injective prep
      rfl

/-- A waiting or refused decision leaves the neighbour hint and all other
Link state unchanged. -/
theorem header_without_destination
    (s : Link M A N O N6 R6 D6 Ow OU) (rq : fictionet_interface_packets.Frame U32)
    (answer : Sending) (run : HeaderRun mem s rq answer)
    (noFrame : ∀ hd, answer ≠ .Now hd) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header mem s rq = ok (answer, s) := by
  obtain ⟨mac, slot, decided⟩ := decide_of_header mem run
  have decision := decide_of_run mem decided
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header Link.prepare_header
  cases answer with
  | Now hd => exact False.elim (noFrame hd rfl)
  | Later => simp only [decision, placed, bind_ok, uncurry_apply_pair]
  | Never why => simp only [decision, placed, bind_ok, uncurry_apply_pair]

#print axioms send_to_header_now
#print axioms prepare_header_frame
#print axioms header_without_destination

end LinkEffect
