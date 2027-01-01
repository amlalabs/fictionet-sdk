import LinkLayer.Effect.Arrive
import LinkLayer.Inv.State.Memory

/-! # The receive limit at an arrival

A longer frame is dropped on either medium, and on bare IP one within the limit is read as under any other. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkReceiveLimit

variable {lm : _root_.Link.Calls.LinkMemory}

/-- A frame longer than the limit is dropped on either medium. Bare IP changes nothing; Ethernet
moves the link's clock as for any arrival. -/
theorem receive_limit_drops {l out : lm.State} {limit : Usize} {now : U64}
    {frame : fictionet_interface_frames.Wire (Slice U8)}
    {answer : layer.Arrival (fictionet_interface_packets.ToIp (Slice U8))
      fictionet_interface_frames.Device}
    (over : limit.val < frame.bytes.length)
    (ran : Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
      lm.mem { l with receive_limit := limit } now frame = ok (answer, out)) :
    answer = .Done ∧
      ((l.medium = .Ip ∧ out = { l with receive_limit := limit }) ∨
        (l.medium = .Ethernet ∧ ∃ clock, layer.call_time now = ok clock ∧
          Link.advance lm.mem { l with receive_limit := limit } clock = ok out)) := by
  cases (LinkEffect.arrive_effect lm.mem _ now frame _).mp ran with
  | overLimitIp _ medium _ =>
    refine ⟨rfl, .inl ⟨medium, ?_⟩⟩
    simp only [← medium]
  | overLimitEth time medium advanced _ =>
    refine ⟨rfl, .inr ⟨medium, _, time, ?_⟩⟩
    simpa only [← medium] using advanced
  | ip _ _ fits _ => exact absurd over fits
  | fast4 _ _ _ fits _ _ => exact absurd over fits
  | short _ _ _ fits _ _ _ => exact absurd over fits
  | eth _ _ _ fits _ _ _ => exact absurd over fits

/-- On bare IP a frame within the limit is read exactly as with any other limit that admits it:
a frame of exactly `limit` octets is admitted. -/
theorem receive_limit_admits_ip {l out : lm.State} {limit : Usize} {now : U64}
    {frame : fictionet_interface_frames.Wire (Slice U8)}
    {answer : layer.Arrival (fictionet_interface_packets.ToIp (Slice U8))
      fictionet_interface_frames.Device}
    (medium : l.medium = .Ip) (fits : frame.bytes.length ≤ limit.val)
    (ran : Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
      lm.mem { l with receive_limit := limit } now frame = ok (answer, out)) :
    arrive_ip frame.bytes (decide (l.device_mtu < nd.MIN_LINK_MTU)) = ok answer ∧
      out = { l with receive_limit := limit } := by
  cases (LinkEffect.arrive_effect lm.mem _ now frame _).mp ran with
  | overLimitIp _ _ over => exact absurd over (Nat.not_lt.mpr fits)
  | ip _ _ _ read =>
    refine ⟨read, ?_⟩
    simp only [← medium]
  | overLimitEth _ other _ _ => exact absurd (medium.symm.trans other) nofun
  | fast4 _ other _ _ _ _ => exact absurd (medium.symm.trans other) nofun
  | short _ other _ _ _ _ _ => exact absurd (medium.symm.trans other) nofun
  | eth _ other _ _ _ _ _ => exact absurd (medium.symm.trans other) nofun

end LinkReceiveLimit
