import FictionetStack.Groups.Stack_reaches
import IpLayer.Lemmas.Host.IsDirect4
import StackProofs.Top.Glue.PollBareIpLoopbackAddress
import StackProofs.Lemmas.StackStorageSliceVec
import StackProofs.Top.Glue.UdpSourced
import UdpLayer.Effect.Check
import UdpLayer.Top.NamedSource

/-! # The source of a datagram on the bare-IP loopback

The host has one address, so a send that names no source goes from it, wherever it goes to
(`bare_ip_loopback_picks_own`), and a datagram that names that address goes from it (`bare_ip_loopback_own_resolved`). The
address is on its own network, so there is a way to it (`bare_ip_loopback_reaches_own`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open _root_.Ip.Calls (IpMemory)
open StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

private abbrev own : Array U8 4#usize := core.num.U32.to_be_bytes bareIpLoopbackCidr.address

private theorem own_nonzero : core.num.U32.from_be_bytes own ≠ 0#u32 := by
  rw [UdpLayerRfc.from_to_u32]
  decide

private theorem own_alone {im : IpMemory} {st : stackOn! lm im} (one : st.ip.host.v4_len = 1#usize)
    (head : st.ip.host.v4.val[0]? = some bareIpLoopbackCidr) :
    (Array.to_slice st.ip.host.v4).val.take st.ip.host.v4_len.val = [bareIpLoopbackCidr] := by
  rw [one, Array.val_to_slice]
  exact List.take_one.trans (congrArg Option.toList (List.head?_eq_getElem?.trans head))

/-- A host whose one address is the loopback's answers it for every IPv4 destination. -/
theorem bare_ip_loopback_picks_own {im : IpMemory} {st : stackOn! lm im} (one : st.ip.host.v4_len = 1#usize)
    (head : st.ip.host.v4.val[0]? = some bareIpLoopbackCidr) (remote : Array U8 4#usize) :
    UdpSourceFor st (.V4 remote) (some (.V4 own)) := by
  obtain ⟨answer, run, chosen⟩ := IpLayerRoutes.select_source4_rfc (Array.to_slice st.ip.host.v4)
    st.ip.host.v4_len (core.num.U32.from_be_bytes remote)
  rw [own_alone one head] at chosen
  refine ⟨answer, run, ?_⟩
  cases answer with
  | none => exact absurd (by unfold FictionetSpec.Ip.validUnicast4; decide) (chosen _ (List.mem_singleton.mpr rfl))
  | some a =>
    obtain ⟨⟨_, member, _, same⟩, _⟩ := chosen
    obtain rfl := List.mem_singleton.mp member
    obtain rfl : bareIpLoopbackCidr.address = a := UScalar.eq_of_val_eq (congrArg BitVec.toNat same)
    rfl

/-- The host has a way to its own address. -/
theorem bare_ip_loopback_reaches_own {im : IpMemory} {st : stackOn! lm im} (one : st.ip.host.v4_len = 1#usize)
    (head : st.ip.host.v4.val[0]? = some bareIpLoopbackCidr) (off : st.ip.host.config.any_ip = false) :
    Stack.reaches lm.mem im.mem st (.V4 own) (.V4 own) = ok true := by
  obtain ⟨direct, run, is⟩ := Library.ok_of_spec (IpLayerHost.is_direct4_spec im.mem
    { st.ip.host with now := st.last_now } ⟨[], [], []⟩ [] [] st.ip.host.v4.to_slice rfl (by rw [one]; simp) bareIpLoopbackCidr.address bareIpLoopbackCidr.address (.of_off _ (by exact off) _))
  rw [own_alone one head] at is
  obtain rfl : direct = true := is.trans rfl
  simp only [Stack.reaches, fictionet_layer_ip.Host.reaches4, lift, Std.bind_ok, UdpLayerRfc.from_to_u32]
  rw [show fictionet_layer_ip.Host.is_direct4_at _ st.ip.host _ _ st.last_now = ok true from run, Std.bind_ok]
  rfl

/-- A datagram that names the host's own address goes from it. -/
theorem bare_ip_loopback_own_resolved (source4 : U32) (source6 : U128) :
    resolved (.V4 own) source4 source6 = ok (.V4 own) :=
  UdpLayerTop.named_source_kept (by simpa [UdpLayerTop.toAddress_v4_zero] using own_nonzero) source4 source6

end StackGlue.Poll
