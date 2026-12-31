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

variable {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128} {p : Slice U8}
  {dg : fictionet_interface_datagrams.Datagram (Slice U8)}

/-- What IP hands up for a packet it takes that carries no ICMP message is the packet to its total length. -/
theorem hands_plain (plain : TakenPacket (netsOf e4) p.val)
    (up : HandsUp4 c e4 e6 g4 g6 p .Unicast dg) :
    dg.packet.val = p.val.take (word p.val 2) ∧ dg.start.val = 20 ∧ dg.«end».val = dg.packet.val.length ∧
      dg.endpoints = .V4 (wordAt p.val 12) (wordAt p.val 16) := by
  have packet : dg.packet.val = p.val.take (word p.val 2) := ipWire_inj (up.packet.trans (datagram_cut _))
  obtain ⟨_, _, read⟩ := up.read
  obtain ⟨source, destination, ends, from_, to_⟩ := read.addresses
  rw [packet] at from_ to_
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
  obtain ⟨_, _, read⟩ := up.read
  obtain ⟨notAll, low, some_, -⟩ := local4_facts _ e4 e6 g4 g6 (ok.at1280 (any := false)) _ (plain_held plain)
  obtain ⟨src, dst⟩ := addresses_wire plain.long
  obtain ⟨-, noGroup, notLast, -⟩ := plain.single
  rw [← wordAt_val] at noGroup notLast
  have quiet := plain_no_broadcast ok plain
  exact read.alone up.cast ends (by rw [wordAt_val]; exact src.symm) (by rw [wordAt_val]; exact dst.symm)
    (by rw [wordAt_val]; exact quiet _ (by simp))
    (by rw [wordAt_val]; exact quiet _ (by simp))
    (Bool.eq_false_iff.mpr (mt (broadcastTo4_hostOf_iff c e4 e6 g4 g6 _).mp notAll)) (by omega) (by omega) notLast noGroup

end StackAccept
