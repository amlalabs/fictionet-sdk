import LinkLayer.Lemmas.Arp.Emit
import LinkLayer.Lemmas.Arp.Told
import LinkLayer.Lemmas.Receive.Octets
import LinkLayer.Top.Told

/-! # `Link::arp` teaches the pair of the sender in its packet -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerState LinkLayerTop

set_option autoImplicit false

namespace LinkLayerArp

variable {lm : _root_.Link.Calls.LinkMemory}

/-- The sender in an ARP packet: `ar$spa` at octet 14 and `ar$sha` at octet 8. -/
def packetClaim (p : List U8) : Nat × List U8 := (word p 14 * 65536 + word p 16, (p.drop 8).take 6)

private theorem four_octets (l : List U8) (i : Nat) (room : i + 4 ≤ l.length) :
    Wire.beNat ((l.drop i).take 4) = word l i * 65536 + word l (i + 2) := by
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
    List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
  simp only [List.take_succ_cons, List.take_zero, Wire.beNat, List.foldl_cons, List.foldl_nil, word, octet,
    List.getElem?_eq_getElem (show i < l.length by omega),
    List.getElem?_eq_getElem (show i + 1 < l.length by omega),
    List.getElem?_eq_getElem (show i + 2 < l.length by omega),
    List.getElem?_eq_getElem (show i + 2 + 1 < l.length by omega), Option.map_some, Option.getD_some,
    Nat.add_assoc, Nat.reduceAdd]
  omega

theorem word_eq (frame : List U8) (i : Nat) :
    word frame i = _root_.Link.be16At (frame.map _root_.Link.ofWire) i := by
  rw [LinkLayerReceive.be16At_map]
  simp only [word, octet, List.getD_eq_getElem?_getD]
  cases frame[i]? <;> cases frame[i + 1]? <;> rfl

/-- The claim of a frame that carries an ARP packet is that of the packet. -/
theorem claim_of_carried {frame p : List U8}
    (carries : _root_.Link.Eth.carried (frame.map _root_.Link.ofWire) =
      some (_root_.Link.Eth.etherTypeArp, p.map _root_.Link.ofWire)) :
    claim frame = some (packetClaim p) := by
  simp only [claim, carries, ↓reduceIte, packetClaim, word_eq, ← List.map_drop, ← List.map_take, List.map_map,
    Function.comp_def, LinkWire.toWire_ofWire, List.map_id', Option.some.injEq, Prod.mk.injEq, and_true,
    _root_.Link.be32At, _root_.Link.be16At, Nat.reduceAdd]
  omega

/-- The sender that the rules read in a packet, when its addresses have four and six octets. -/
theorem packetClaim_of_decode {p : List U8} {packet : _root_.Link.Arp.Packet} {address : U32} {mac : List U8}
    (decoded : _root_.Link.Arp.decode (p.map _root_.Link.ofWire) = .ok packet) (spa : packet.spa = bytes4 address)
    (sha : packet.sha = mac.map _root_.Link.ofWire) (six : mac.length = 6) :
    packetClaim p = (address.val, mac) := by
  unfold _root_.Link.Arp.decode at decoded
  split at decoded
  · cases decoded
  simp only at decoded
  split at decoded
  · cases decoded
  rename_i room
  cases decoded
  simp only [List.length_map] at room
  have lens := congrArg List.length sha
  have lens_ := congrArg List.length spa
  simp only [_root_.Link.slice, List.length_take, List.length_drop, List.length_map, six, bytes4_length] at lens lens_
  have hln : _root_.Link.byteAt (p.map _root_.Link.ofWire) 4 = 6 := by omega
  have pln : _root_.Link.byteAt (p.map _root_.Link.ofWire) 5 = 4 := by omega
  rw [hln, pln] at room
  simp only [hln, pln, _root_.Link.slice, ← List.map_drop, ← List.map_take, Nat.reduceAdd] at sha spa
  have number : (p.drop 14).take 4 = Wire.beBytes 4 address.val := LinkLayerReceive.map_ofWire_inj spa
  have value : address.val = Wire.beNat ((p.drop 14).take 4) := by
    rw [number, Wire.beNat_beBytes]
    exact (Nat.mod_eq_of_lt (by scalar_tac)).symm
  rw [packetClaim, value, four_octets _ _ (by omega), LinkLayerReceive.map_ofWire_inj sha]

private theorem reads {s : lm.State} {p : Slice U8} {d : fictionet_proto_link.arp.Decoded} {hardware protocol : U16}
    {mac : Std.Array U8 6#usize} {sender : U32} (header : ArpHeader s p d hardware protocol mac)
    (spa : be32 p d.sender_protocol.start = ok sender) : (sender.val, mac.val) = packetClaim p.val := by
  have accepted := header.accepted
  simp only [arpHeaderRefused, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at accepted
  obtain ⟨⟨-, six_⟩, four⟩ := accepted
  obtain ⟨decoded, -, -, -, hwIn, hwSpan, prIn, prSpan, -⟩ := arp_decode_spans p d header.decode
  have six_ : d.header.hardware_len.val = 6 := by rw [six_]; rfl
  have four : d.header.protocol_len.val = 4 := by rw [four]; rfl
  rw [six_] at hwIn hwSpan
  rw [four] at prIn prSpan
  obtain ⟨read, run, octets⟩ := LinkStationSend.ok_of_spec
    (LinkStationSend.six_spec p d.sender_hardware.start (by simp only [Slice.length]; omega))
  obtain rfl := Library.ok_inj (run.symm.trans header.link)
  obtain ⟨_, run, octets_⟩ := be32_spec p d.sender_protocol.start prIn
  obtain rfl := Library.ok_inj (run.symm.trans spa)
  rw [hwSpan, prSpan, ← octets, ← octets_] at decoded
  exact (packetClaim_of_decode decoded rfl rfl read.property).symm

theorem ToldRows.arp {told : List (Nat × List U8)} {a b : lm.State} {now : U64} {p : Slice U8}
    (h : ToldRows told a) (ready : LinkCoherent a ∧ Distinct a) (named : packetClaim p.val ∈ told)
    (ran : Link.arp lm.mem a now p = ok b) : ToldRows told b := by
  cases (arp_effect lm.mem a now p b).mp ran with
  | undecoded _ | refused _ _ _ _ | unaddressed _ _ _ _ _ | badSender _ _ | groupSender _ _ _ _ _
  | groupTarget _ _ _ _ _ _ => exact h
  | elsewhere header _ spa _ _ _ merge _ => exact h.learn ready (reads header spa ▸ named) merge
  | @toUs _ _ _ _ _ _ _ s1 s2 _ _ header _ spa _ _ _ merge _ add answer =>
    have pair := reads header spa ▸ named
    have first := h.learn ready pair merge
    have second : ToldRows told s2 := by
      cases add with
      | merged => exact first
      | added more => exact first.learn (merge_table ready merge) pair more
    cases answer with
    | other _ _ => exact second
    | request _ owe =>
      have kept := owe_step_kept owe
      exact second.step (congrArg (·.val) kept.clock).ge kept.broadcasts fun n member => .inl (kept.unchanged.1 ▸ member)

end LinkLayerArp
