import StackProofs.Top.Glue.PollBareIpLoopbackAddress
import StackProofs.Lemmas.StackStorageSliceVec
import StackProofs.Top.Glue.UdpSourced
import UdpLayer.Effect.Check
import UdpLayer.Top.NamedSource

/-! # The source of a datagram on the bare-IP loopback

The host has one address, so a send that names no source goes from it, wherever it goes to
(`bare_ip_loopback_picks_own`). UDP holds that address (`bare_ip_loopback_held`), and a datagram that
names it goes from it (`bare_ip_loopback_own_resolved`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev own : Array U8 4#usize := core.num.U32.to_be_bytes bareIpLoopbackCidr.address

private theorem own_nonzero : core.num.U32.from_be_bytes own ≠ 0#u32 := by
  rw [UdpLayerRfc.from_to_u32]
  decide

/-- A host whose one address is the loopback's answers it for every IPv4 destination. -/
theorem bare_ip_loopback_picks_own {R MB : Usize} {st : Stack R MB} (one : st.ip.host.v4_len = 1#usize)
    (head : st.ip.host.v4.val[0]? = some bareIpLoopbackCidr) (remote : Array U8 4#usize) :
    UdpSourceFor st (.V4 remote) (some (.V4 own)) := by
  obtain ⟨answer, run, chosen⟩ := IpLayerRoutes.select_source4_rfc (Array.to_slice st.ip.host.v4)
    st.ip.host.v4_len (core.num.U32.from_be_bytes remote)
  have single : (Array.to_slice st.ip.host.v4).val.take st.ip.host.v4_len.val = [bareIpLoopbackCidr] := by
    rw [one, Array.val_to_slice]
    exact List.take_one.trans (congrArg Option.toList (List.head?_eq_getElem?.trans head))
  rw [single] at chosen
  refine ⟨answer, run, ?_⟩
  cases answer with
  | none => exact absurd (by unfold FictionetSpec.Ip.validUnicast4; decide) (chosen _ (List.mem_singleton.mpr rfl))
  | some a =>
    obtain ⟨⟨_, member, _, same⟩, _⟩ := chosen
    obtain rfl := List.mem_singleton.mp member
    obtain rfl : bareIpLoopbackCidr.address = a := UScalar.eq_of_val_eq (congrArg BitVec.toNat same)
    rfl

/-- UDP holds the host's own address. -/
theorem bare_ip_loopback_held (ad : UdpAddresses) :
    check udpAddressListInst bareIpLoopbackCidr.address 0#u128 ad (.V4 own) = ok .Held := by
  have ordinary : UdpEffect.isGroup4 bareIpLoopbackCidr.address = false := by decide
  have nonzero : bareIpLoopbackCidr.address ≠ 0#u32 := by decide
  rw [UdpEffect.check_eq (a := ⟨ad.v4.to_slice, ad.v6.to_slice, ad.any_ip⟩) ⟨rfl, rfl, rfl⟩]
  simp [UdpEffect.checkOf, UdpEffect.checkHeld, UdpEffect.holdsOf, ordinary, nonzero]

/-- A datagram that names the host's own address goes from it. -/
theorem bare_ip_loopback_own_resolved (source4 : U32) (source6 : U128) :
    resolved (.V4 own) source4 source6 = ok (.V4 own) :=
  UdpLayerTop.named_source_kept (by simpa [UdpLayerTop.toAddress_v4_zero] using own_nonzero) source4 source6


end StackGlue.Poll
