import LayerLinkAcceptance.InUse
import LinkLayer.Effect.Advance
import LinkLayer.Effect.ArriveIp
import LinkLayer.Effect.ReceiveLimit.Drops
import LinkLayer.Lemmas.Eth.ArriveDecode

/-! # Frames the link drops, and IPv4 packets it hands up as they are -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkCalls

set_option autoImplicit false

namespace LinkInUse

variable {lm : _root_.Link.Calls.LinkMemory}

variable {s : lm.State} {now : U64} {frame : Received}

/-- `arrive` tells an Ethernet link the time first, as `advance` does. -/
theorem advance_of_arrive (medium : s.medium = .Ethernet) :
    Link.advance lm.mem { s with medium := .Ethernet } (Machines.callNow now) = Link.advance lm.mem s now := by
  have same : ({ s with medium := .Ethernet } : lm.State) = s := by rw [← medium]
  rw [same, LinkEffect.advance_eq, LinkEffect.advance_eq, LinkEffect.advancedLink, LinkEffect.advancedLink,
    LinkEffect.advancedNow, LinkEffect.advancedNow, Machines.callNow_callNow]

theorem arrive_over_ethernet (medium : s.medium = .Ethernet) (over : s.receive_limit.val < frame.bytes.length)
    {s' : lm.State} (told : Link.advance lm.mem s now = ok s') :
    lm.takes.arrive s now frame = ok (.Done, s') :=
  (LinkEffect.arrive_effect lm.mem s now frame _).mpr
    (.overLimitEth (Machines.call_time_eq now) medium ((advance_of_arrive medium).trans told) over)

theorem arrive_over_bare (medium : s.medium = .Ip) (over : s.receive_limit.val < frame.bytes.length) :
    lm.takes.arrive s now frame = ok (.Done, s) := by
  have same : ({ s with medium := .Ip } : lm.State) = s := by rw [← medium]
  have ran := (LinkEffect.arrive_effect lm.mem s now frame _).mpr
    (.overLimitIp (Machines.call_time_eq now) medium over)
  rwa [same] at ran

theorem arrive_bare_four (medium : s.medium = .Ip) (fits : frame.bytes.length ≤ s.receive_limit.val)
    (four : ∃ first ∈ frame.bytes.val.head?, first.val / 16 = 4) :
    lm.takes.arrive s now frame = ok (.Up (.Packet (.Ipv4 frame.bytes .Unicast)), s) := by
  have same : ({ s with medium := .Ip } : lm.State) = s := by rw [← medium]
  have ran := (LinkEffect.arrive_effect lm.mem s now frame _).mpr
    (.ip (Machines.call_time_eq now) medium (Nat.not_lt.mpr fits) (LinkEffect.arrive_ip_four four _))
  rwa [same] at ran

theorem arrive_ethernet_four (medium : s.medium = .Ethernet) (fits : frame.bytes.length ≤ s.receive_limit.val)
    (individual : _root_.Link.Eth.isGroup (macOf s.address) = false) (least : 60 ≤ frame.bytes.length)
    (most : frame.bytes.length ≤ 1996) (own : frame.bytes.val.take 6 = s.address.val)
    (kind : (frame.bytes.val.drop 12).take 2 = [0x08#u8, 0x00#u8]) :
    ∃ s' packet, Link.advance lm.mem s now = ok s' ∧ packet.val = frame.bytes.val.drop 14 ∧
      lm.takes.arrive s now frame = ok (.Up (.Packet (.Ipv4 packet .Unicast)), s') := by
  have long : 60 ≤ frame.bytes.val.length := least
  have at_ (i : Nat) (lt : i < 6) : frame.bytes.val[i]! = s.address.val[i]! := by
    rw [← own]
    simp [List.getElem!_eq_getElem?_getD, lt]
  have twelve : frame.bytes.val[12]! = 0x08#u8 := by
    have := congrArg (·[0]?) kind
    simp [List.getElem?_drop] at this
    simp [List.getElem!_eq_getElem?_getD, this]
  have thirteen : frame.bytes.val[13]! = 0x00#u8 := by
    have := congrArg (·[1]?) kind
    simp [List.getElem?_drop] at this
    simp [List.getElem!_eq_getElem?_getD, this]
  have even : frame.bytes.val[0]! &&& 1#u8 = 0#u8 := by
    apply UScalar.eq_of_val_eq
    rw [at_ 0 (by omega), UScalar.val_and, show (1#u8).val = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    rw [LinkLayerEthArrive.isGroup_macOf, decide_eq_false_iff_not, List.getD_eq_getElem?_getD] at individual
    rw [List.getElem!_eq_getElem?_getD]
    have : (0#u8 : U8).val = 0 := rfl
    have default : (default : U8) = 0#u8 := rfl
    rw [default]
    omega
  have header : HEADER.val = 14 := by simp [HEADER]
  have whole : (Slice.len frame.bytes).val = frame.bytes.val.length := by simp [Slice.len]
  obtain ⟨packet, read, octets⟩ := LinkLayerEthArrive.eth_slice_range_spec frame.bytes HEADER
    (Slice.len frame.bytes) (by rw [header, whole]; omega) (Nat.le_of_eq whole)
  have data := (LinkLayerNdBridge.rangeToEnd frame.bytes HEADER
    (by rw [header]; omega)).trans read
  refine ⟨_, packet, LinkEffect.advance_eq lm.mem s now, ?_, ?_⟩
  · rw [octets, header, whole, ← List.length_drop, List.take_length]
  · refine (LinkEffect.arrive_effect lm.mem s now frame _).mpr (.fast4 (Machines.call_time_eq now) medium
      ((advance_of_arrive medium).trans (LinkEffect.advance_eq lm.mem s now)) (Nat.not_lt.mpr fits) ?_ data)
    rw [LinkLayerNdBridge.unicast4_here_spec, ok.injEq, decide_eq_true_eq]
    exact ⟨long, most, twelve, thirteen, even, at_ 0 (by omega), at_ 1 (by omega), at_ 2 (by omega),
      at_ 3 (by omega), at_ 4 (by omega), at_ 5 (by omega)⟩

end LinkInUse
