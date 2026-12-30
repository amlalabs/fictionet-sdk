import StackProofs.Acceptance.OnMemory
import FictionetStack
import LinkLayer.Effect.Arrive
import LinkLayer.Inv.State.Memory
import LinkLayer.Top.ReceiveLimit
import StackProofs.Effect.Tx.InsideRun

/-! The public receive limit: the setter stores the octet count it is given, with no bound of its
own, and the link drops a longer frame on either medium. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_link
open _root_.Ip.Calls (IpMemory)
open LinkLayerState

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

/-- `i` with the receive limit `limit` and everything else kept. -/
abbrev withReceiveLimit (i : ifaceOn! lm im) (limit : Usize) : ifaceOn! lm im :=
  { i with stack := { i.stack with link := { i.stack.link with receive_limit := limit } } }

/-- The stack's call is the link's. -/
theorem stack_set_receive_limit_call {before after : stackOn! lm im} {limit : Usize}
    (ran : Stack.set_receive_limit lm.mem im.mem before limit = ok after) :
    Link.set_receive_limit lm.mem before.link limit = ok after.link := by
  unfold Stack.set_receive_limit at ran
  obtain ⟨_, set, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj ran
  exact set

/-- The public call stores exactly `limit`. -/
theorem interface_set_receive_limit (i : ifaceOn! lm im) (limit : Usize) :
    iface.settings.InterfaceOf.set_receive_limit lm.mem im.mem i limit = ok (withReceiveLimit i limit) := by
  simp only [iface.settings.InterfaceOf.set_receive_limit, Stack.set_receive_limit, LinkLayerTop.set_receive_limit_eq,
    bind_ok]

/-- The public observer reads the stored limit. -/
theorem interface_receive_limit (i : ifaceOn! lm im) :
    iface.settings.InterfaceOf.receive_limit lm.mem im.mem i = ok i.stack.link.receive_limit := by
  simp only [iface.settings.InterfaceOf.receive_limit, Stack.receive_limit, Link.impl.receive_limit]

theorem receive_limit_keeps_wake (i : ifaceOn! lm im) (limit : Usize) :
    Stack.lower_wake lm.mem im.mem (withReceiveLimit i limit).stack = Stack.lower_wake lm.mem im.mem i.stack := by
  unfold Stack.lower_wake tx.Stack.owes_inside
  rw [tx.Stack.first_owed_inside, tx.Stack.first_owed_inside,
    StackEffect.Tx.first_owed_inside_link (s := i.stack) (t := (withReceiveLimit i limit).stack) rfl rfl]
  rfl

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

/-- On Ethernet a unicast IPv4 frame for this station, within the limit, goes up without its
header. -/
theorem receive_limit_admits_ethernet {l s : lm.State} {limit : Usize} {now clock : U64}
    {frame : fictionet_interface_frames.Wire (Slice U8)} {packet : Slice U8}
    (medium : l.medium = .Ethernet) (fits : frame.bytes.length ≤ limit.val)
    (time : layer.call_time now = ok clock)
    (advanced : Link.advance lm.mem { l with receive_limit := limit } clock = ok s)
    (here : Link.unicast4_here lm.mem s frame.bytes = ok true)
    (data : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
      frame.bytes { start := HEADER } = ok packet) :
    Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
      lm.mem { l with receive_limit := limit } now frame =
        ok (.Up (.Packet (.Ipv4 packet .Unicast)), s) := by
  refine (LinkEffect.arrive_effect lm.mem _ now frame _).mpr
    (.fast4 time medium ?_ (Nat.not_lt.mpr fits) here data)
  simpa only [← medium] using advanced

end StackGlue.Poll
