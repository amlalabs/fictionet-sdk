import IpLayer.Top.Form.AloneUp4
import StackProofs.Top.Accept.MessagesHop
import StackProofs.Top.Accept.MessagesRefusal
import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV4WholeLocal

/-! # What IP hands up for a packet it takes that carries no ICMP message

It is the packet without its padding (`hands_plain`), and it came to this host alone (`hands_alone`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerTop IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host
open RfcFormIpReading (ipWire)
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128} {p : Slice U8}
  {dg : fictionet_interface_datagrams.Datagram (Slice U8)}

/-- What IP hands up for a packet it takes that carries no ICMP message is the packet to its total length. -/
theorem hands_plain (plain : TakenPacket (netsOf e4) p.val)
    (up : HandsUp4 c e4 e6 g4 g6 p .Unicast dg) :
    dg.packet.val = p.val.take (word p.val 2) ∧ dg.start.val = 20 ∧ dg.«end».val = dg.packet.val.length ∧
      dg.endpoints = .V4 (wordAt p.val 12) (wordAt p.val 16) := by
  have packet : dg.packet.val = p.val.take (word p.val 2) := ipWire_inj (up.packet.trans (datagram_cut _))
  obtain ⟨_, _, read⟩ := up.read
  obtain ⟨source, destination, ends⟩ := read.read.fields.endpoints
  obtain ⟨here, -⟩ := read.read.fields.wire
  rw [ends, packet] at here
  obtain ⟨-, from_, to_, -⟩ := here
  obtain ⟨src, dst⟩ := addresses_wire (p := p.val.take (word p.val 2)) (by
    rw [List.length_take, Nat.min_eq_left plain.total]; exact plain.least)
  rw [plain.cut (by decide)] at src dst
  refine ⟨packet, up.start.trans (headerLen_plain plain.first), up.stop.trans ?_, ends.trans ?_⟩
  · rw [show wire p.val = ipWire p.val from rfl, v4TotalLength, be16_ipWire, packet, List.length_take,
      Nat.min_eq_left plain.total]
  · rw [UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) (from_.trans (src.trans (by rw [wordAt_val])))),
      UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) (to_.trans (dst.trans (by rw [wordAt_val]))))]

theorem hands_alone (ok : RoutedConfigOk c e4 e6 g4 g6) (plain : TakenPacket (netsOf e4) p.val)
    (up : HandsUp4 c e4 e6 g4 g6 p .Unicast dg) :
    dg.specific ≠ .Acquiring ∧ dg.directed_broadcast = false ∧ dg.delivery = .Unicast ∧
      dg.source_class = if (wordAt p.val 12).val / 2 ^ 24 = 0 then .Unspecified else .Unicast := by
  obtain ⟨-, -, -, ends⟩ := hands_plain plain up
  obtain ⟨specific, _, read⟩ := up.read
  have fields := read.read.fields
  obtain ⟨notAll, low, -⟩ := local4_facts _ e4 e6 g4 g6 (ok.at1280 (any := false)) _ (plain_held plain)
  obtain ⟨src, dst⟩ := addresses_wire plain.long
  obtain ⟨-, noGroup, notLast⟩ := plain.single
  rw [← wordAt_val] at noGroup notLast
  have narrow : dg.directed_broadcast = false := by
    rw [← fields.directed_broadcast_eq]
    change ((hostOf c e4 e6 g4 g6).broadcast4 (destination4 (ipWire p.val)) || zero4 (destination4 (ipWire p.val))) = false
    rw [dst, plain_no_broadcast ok plain _ (by simp), Bool.false_or, ← wordAt_val, Bool.eq_false_iff, Ne, zero4_natBytes]
    exact fun none_ => notAll (.inr (.inl none_))
  have from_ : dg.source_directed_broadcast = false := by
    rw [← fields.source_directed_broadcast_eq]
    change (hostOf c e4 e6 g4 g6).broadcast4 (source4 (ipWire p.val)) = false
    rw [src, plain_no_broadcast ok plain _ (by simp)]
  have own : dg.specific ≠ .Acquiring := fun acquiring => by
    have named := read.spec_dest
    have reads : specific = specOf _ dg.specific := fields.specific_eq
    rw [reads, acquiring] at named
    unfold SpecDest specOf at named
    rw [show destination4 (wire p.val) = _ from dst, ← wordAt_val,
      Bool.eq_false_iff.mpr (mt (broadcastTo4_hostOf_iff c e4 e6 g4 g6 _).mp notAll),
      Bool.eq_false_iff.mpr (mt (multicast4_natBytes _).mp (by omega))] at named
    simp at named
  exact ⟨own, narrow, read.read.alone ends own up.cast narrow from_ fields.source_anycast_eq.symm
    (by omega) notLast noGroup⟩

end StackAccept
