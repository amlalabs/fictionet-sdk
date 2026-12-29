import FictionetStack
import TcpLayer.Effect.Conn.Constants
import Ip.Facts.ProtoSpec
import TcpProtoSpec
import StackProofs.Lemmas.IpLayerNew

open Aeneas Aeneas.Std Result
open fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

namespace StackDifftest

/-- When the limits `ip_layer` asks for on this memory and the memory itself pass the checks `Ip::new` makes, at every
    `mtu` of at least `FictionetSpec.Ip.ipv6MinMtu`,
    `fictionet_stack.ip_layer im.mem arenas mtu ipv4Key` succeeds with an `Ip`
    layer whose IPv6 `payload_max.2` is the first-hop link MTU less the fixed
    header (`payload_max.2 + 40 = mtu`; RFC 8201 5.2: "Initially, the PMTU
    value for a path is assumed to be the (known) MTU of the first-hop link")
    and fits `conn.MSS_V6 + TcpProtoSpec.fixedHeaderLen`, and for
    `1500 ≤ mtu`, `payload_max.1` fits `conn.MSS_V4 + TcpProtoSpec.fixedHeaderLen`. -/
theorem tcp_mss_fits_ip_payload_max_rfc (im : IpMemory) (arenas : im.Arenas) (mtu : Usize)
    (ipv4Key : Std.Array U8 32#usize)
    (checked : (do
      let octets ← im.reassemblyRef.as_ref arenas.reassembly
      let places ← im.messagesRef.as_ref arenas.messages
      let limits ← fictionet_stack.ip_limits (Slice.len octets) (Slice.len places)
      let valid ← fictionet_layer_ip.memory.limits_valid limits mtu
      let layout ← fictionet_layer_ip.memory.layout limits
      let fits ← fictionet_layer_ip.memory.Arenas.fit im.mem arenas layout
      ok (valid && fits)) = ok true)
    (hmin : FictionetSpec.Ip.ipv6MinMtu ≤ mtu.val) :
    ∃ ip, fictionet_stack.ip_layer im.mem arenas mtu ipv4Key = ok (some ip) ∧
      fictionet_layer_tcp.conn.MSS_V6.val + TcpProtoSpec.fixedHeaderLen ≤ ip.host.payload_max.2.val ∧
      ip.host.payload_max.2.val + 40 = mtu.val ∧
      (1500 ≤ mtu.val →
        fictionet_layer_tcp.conn.MSS_V4.val + TcpProtoSpec.fixedHeaderLen ≤ ip.host.payload_max.1.val) := by
  have suits := (ip_checks_pass_iff arenas mtu).mp checked
  obtain ⟨made, hrun, isMade, reads⟩ := ip_layer_answers arenas mtu ipv4Key
  obtain ⟨ip, rfl⟩ := Option.isSome_iff_exists.mp
    (isMade.mpr ⟨Nat.le_trans (by decide : 68 ≤ 1280) hmin, suits⟩)
  obtain ⟨p4, p6, hp', hp4, hp6⟩ := payload_limits_bounds mtu suits.room.longest
  have hmax : ip.host.payload_max = (p4, p6) := Library.ok_inj ((reads ip rfl).symm.trans hp')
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
