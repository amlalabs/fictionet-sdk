import RfcFormTcpReading
import StackProofs.Top.Accept.PlainHanded
import StackProofs.Top.Accept.ResetWire

/-! # What TCP reads of a segment that IP hands up

`tcp_reads`: the datagram of a packet that IP takes is the packet's segment, between its two addresses, for this host
alone and from an address that a segment may come from. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_ip IpLayerHost IpLayerTop IpLayerV4
open TcpLayerTopJoin (tcpReadingWithSettle)
open TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128} {p : Slice U8}

theorem tcp_reads (ok : RoutedConfigOk c e4 e6 g4 g6) (plain : TakenPacket (netsOf e4) p.val)
    {dg : fictionet_interface_datagrams.Datagram (Slice U8)} (up : HandsUp4 c e4 e6 g4 g6 p .Unicast dg) :
    ∃ x : TcpProtoSpec.SegmentIn, x.bytes = segmentOf (p.val.take (word p.val 2)) ∧ x.facts.broadcastDestination = false ∧
      x.facts.sourceValid = true ∧
      x.facts.sourceUnspecified = TcpProtoSpec.unspecifiedSource (.v4 (wordAt p.val 12).bv) ∧
      ∀ proto done, tcpReadingWithSettle.below done (.record (.Upward (.Transport proto dg))) =
        .host (.segment (.v4 (wordAt p.val 12).bv) (.v4 (wordAt p.val 16).bv) x) := by
  obtain ⟨packet, start, stop, ends⟩ := hands_plain plain up
  obtain ⟨-, -, delivery, class_⟩ := hands_alone ok plain up
  obtain ⟨-, low, -⟩ := local4_facts _ e4 e6 g4 g6 (ok.at1280 (any := false)) _ (plain_held plain)
  obtain ⟨-, noGroup, notLast, -⟩ := plain.single
  rw [← wordAt_val] at noGroup notLast
  refine ⟨_, ?_, ?_, ?_, ?_, fun _ _ => by
    change CallsBelow.host (.segment (tcpDgSource dg.endpoints) (tcpDgDestination dg.endpoints) _) = _
    rw [ends]; rfl⟩
  · have least : 20 ≤ dg.packet.val.length := by
      rw [packet, List.length_take, Nat.min_eq_left plain.total]; exact plain.least
    rw [← packet]
    simp only [start, stop]
    simp only [least, le_refl, and_self, ↓reduceIte, List.slice]
    rw [List.take_of_length_le (by simp)]
    rfl
  · have noSelf : TcpProtoSpec.Network.localGroup (tcpDgNetwork (.V4 (wordAt p.val 12) (wordAt p.val 16))) = false := by
      simp only [tcpDgNetwork, TcpProtoSpec.Network.localGroup, decide_eq_false_iff_not]
      change ¬ ((_ ≤ (wordAt p.val 16).val ∧ (wordAt p.val 16).val < _) ∨ (wordAt p.val 16).val = _)
      omega
    simp [delivery, noSelf]
  · have noPeer : TcpProtoSpec.Network.remoteGroup (tcpDgNetwork (.V4 (wordAt p.val 12) (wordAt p.val 16))) =
      false := by
      simp only [tcpDgNetwork, TcpProtoSpec.Network.remoteGroup, decide_eq_false_iff_not]
      change ¬ ((_ ≤ (wordAt p.val 12).val ∧ (wordAt p.val 12).val < _) ∨ (wordAt p.val 12).val = _)
      omega
    dsimp only
    rw [noPeer, class_]
    split_ifs <;> rfl
  · rfl

#print axioms tcp_reads

end StackAccept
