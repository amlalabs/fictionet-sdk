import FictionetStack
import TcpLayer.Effect.Conn.Constants
import Ip.Facts.ProtoSpec
import TcpProtoSpec
import StackProofs.Lemmas.IpLayerNew

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackDifftest

/-- For every configuration of the stack's arenas (`R` octets of reassembly,
    `MB` octets of ICMP messages) and every link MTU `mtu` of at least
    `FictionetSpec.Ip.ipv6MinMtu` whose limits, as `ip_layer` computes them
    from the arenas (`MB / QUEUE` octets for each message, `data_in R SLOTS`
    data octets for each slot, `Limits::new`), pass `limits_valid` (the check
    `Ip::new` makes), `fictionet_stack.ip_layer R MB mtu ipv4Key` succeeds with an `Ip`
    layer whose IPv6 `payload_max.2` is the first-hop link MTU less the fixed
    header (`payload_max.2 + 40 = mtu`; RFC 8201 5.2: "Initially, the PMTU
    value for a path is assumed to be the (known) MTU of the first-hop link")
    and fits `conn.MSS_V6 + TcpProtoSpec.fixedHeaderLen`, and for
    `1500 ≤ mtu`, `payload_max.1` fits `conn.MSS_V4 + TcpProtoSpec.fixedHeaderLen`. -/
theorem tcp_mss_fits_ip_payload_max_rfc (R MB mtu message data : Usize) (ipv4Key : Std.Array U8 32#usize)
    (limits : fictionet_layer_ip.memory.Limits)
    (hmessage : MB / fictionet_layer_ip.icmp.QUEUE = ok message)
    (hdata : fictionet_layer_ip.memory.data_in R fictionet_layer_ip.reasm.SLOTS = ok data)
    (hlimits : fictionet_layer_ip.memory.Limits.new message data = ok limits)
    (hvalid : fictionet_layer_ip.memory.limits_valid limits mtu = ok true)
    (hmin : FictionetSpec.Ip.ipv6MinMtu ≤ mtu.val) :
    ∃ ip, fictionet_stack.ip_layer R MB mtu ipv4Key = ok (some ip) ∧
      fictionet_layer_tcp.conn.MSS_V6.val + TcpProtoSpec.fixedHeaderLen ≤ ip.host.payload_max.2.val ∧
      ip.host.payload_max.2.val + 40 = mtu.val ∧
      (1500 ≤ mtu.val →
        fictionet_layer_tcp.conn.MSS_V4.val + TcpProtoSpec.fixedHeaderLen ≤ ip.host.payload_max.1.val) := by
  obtain ⟨ip, p, hrun, hp, hmax⟩ :=
    ip_layer_some_of_limits_valid R MB mtu message data limits hmessage hdata hlimits hvalid
      (Nat.le_trans (by decide : 68 ≤ 1280) hmin) ipv4Key
  have hmtu_hi : mtu.val ≤ 65535 := by
    obtain ⟨_, _, _, lok⟩ := IpLayerLimitsValid.limits_valid_true.mp hvalid
    have := lok.mtuHi
    have hL : fictionet_layer_ip.LENGTH_MAX = 65535#usize := by
      unfold fictionet_layer_ip.LENGTH_MAX; rfl
    rw [hL] at this; scalar_tac
  obtain ⟨p4, p6, hp', hp4, hp6⟩ := payload_limits_bounds mtu hmtu_hi
  rw [hp', Result.ok.injEq] at hp
  subst hp
  have hmin' : 1280 ≤ mtu.val := hmin
  refine ⟨ip, hrun, ?_, ?_, ?_⟩
  · rw [hmax, fictionet_layer_tcp.conn.MSS_V6_val]
    unfold TcpProtoSpec.fixedHeaderLen
    show _ ≤ p6.val
    omega
  · rw [hmax]
    show p6.val + 40 = mtu.val
    omega
  · intro h1500
    rw [hmax, fictionet_layer_tcp.conn.MSS_V4_val]
    unfold TcpProtoSpec.fixedHeaderLen
    show _ ≤ p4.val
    omega

end StackDifftest
