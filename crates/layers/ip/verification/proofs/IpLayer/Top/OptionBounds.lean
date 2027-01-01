import IpLayer.Lemmas.V6.Arrive.V6ArriveCarried
import Ipv6OptionBounds

/-! # IPv6 option count and padding bounds on `Ip::arrive`

`ip_arrive_rejects_excess_options_or_padding`: any IPv6 packet where
`ipv6OptionLimitAt Ipv6Walk.C 8` detects a Hop-by-Hop or Destination Options
header with more than 8 non-padding options, a consecutive padding run over 7
octets, or nonzero `PadN` data before any earlier RFC error — whether or not
the packet has an `ipv6Meaning` (so covering both valid nine-option packets and
packets whose ninth option is unrecognized with action 10 or 11) — is silently
discarded by the public `Ip::arrive` call (`ok (.Done, s)` — nothing handed up,
no ICMPv6 error queued, state unchanged). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerReassemble IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- **IPv6 option count and padding bounds on public `Ip::arrive`.**
For any valid IP layer state, an incoming IPv6 packet that violates the receive
option limits before any earlier RFC error (`ipv6OptionLimitAt Ipv6Walk.C 8
(wire p.val) = some pos` — covering > 8 non-padding options, > 7 consecutive
padding octets, and nonzero `PadN` data, with or without `ipv6Meaning`,
including a ninth unrecognized action-10/11 option) is silently discarded: the
public `Ip::arrive` method returns `ok (.Done, s)` with the layer state
unchanged (nothing handed up and no ICMPv6 error queued). -/
theorem ip_arrive_rejects_excess_options_or_padding
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (now : U64) (mc : Bool) (p : Slice U8) (pos : Nat)
    (hlim : ipv6OptionLimitAt Ipv6Walk.C 8 (wire p.val) = some pos) :
    (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused mem).arrive
      s now (.Packet (.Ipv6 p mc)) = ok (.Done, s) := by
  let lc : fictionet_interface_packets.LinkCast := if mc then .Multicast else .Unicast
  have hcast6 : cast6 mc = ok lc := by unfold cast6; dsimp only [lc]; cases mc <;> rfl
  have hr6z : (s.host.routes6_len != 0#usize) = false := by rw [hinv.routes6Empty]; decide
  obtain ⟨dec, hdec_ok, hdec_pos⟩ :=
    ok_of_spec (Ipv6OptionBounds.ipv6_decode_rejects_excess_options_or_padding p pos hlim)
  obtain ⟨q_pos, -, rfl⟩ := hdec_pos
  have hv6 : v6.arrive mem s (Machines.callNow now) lc p = ok (.Done, s) :=
    v6_arrive_optionLimit_done mem c e4 e6 g4 g6 s q hinv (Machines.callNow now) lc p q_pos hdec_ok
  show Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.arrive
    mem s now (.Packet (.Ipv6 p mc)) = ok (.Done, s)
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.arrive
  simp only [Machines.call_time_eq, hr6z, Bool.false_eq_true, ↓reduceIte, bind_ok, hcast6, hv6]

end IpLayerTop
