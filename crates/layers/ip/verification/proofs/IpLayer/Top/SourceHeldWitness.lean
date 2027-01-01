import IpLayer.Top.SourceHeld
import LayerIpAcceptance.SendFixture

/-! A started host that holds 192.0.2.1, with `any_ip` off, seen through `header_now_source`: its own
address gets a header, and 192.0.2.9 gets none. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
open IpLayerAcceptance

set_option autoImplicit false

namespace IpLayerTop.SourceHeldWitness

theorem started_header_source {ip next : Ip Unit (Slice Cidr4) (Slice Cidr6) (Slice routes.Route4)
      (Slice routes.Route6) (Slice reasm.Slot) (Slice U8) (Slice icmp.Message) (Slice U8) (Slice PathMtu4)
      (Slice Pmtu6)}
    (start : Ip.build testMem hostCfg hostLimits hostArenas hostAddrs4 hostAddrs6 emptyG4 emptyG6 = ok (some ip))
    {send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} (running : send.initializing = false)
    {head : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)}
    (header : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.header testMem ip send =
      ok (.Now head, next)) :
    HeldSource hostAddrs4.val ⟨hostAddrs6.val, hostAddrs6.val, []⟩ send.source := by
  obtain ⟨_, _, built⟩ := IpLayerBuild.ip_build_spec testMem testMem_laws hostCfg hostLimits hostArenas
    hostAddrs4 hostAddrs6 emptyG4 emptyG6 ip start
  have inv := built.inv
  rcases header_now_source ⟨inv.addr4, inv.addr6, fun _ _ _ last => (inv.last6 _ _ _ last).1⟩ header with
    initializing | anyIp | held
  · rw [running] at initializing; cases initializing
  · rw [inv.cfgEq] at anyIp; cases anyIp
  · exact held

/-- 192.0.2.1 gets a header. The same send from 192.0.2.9 gets none. -/
theorem only_own_source_header : ∃ ip,
    (∃ head : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32),
      Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.header testMem ip testRq =
        ok (.Now head, ip)) ∧
    ∀ (head : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)) next,
      Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.header testMem ip
        { testRq with source := .V4 (Std.Array.make 4#usize [192#u8, 0#u8, 2#u8, 9#u8]) } ≠
          ok (.Now head, next) := by
  obtain ⟨ip, start⟩ := ip_starts_net_default
  refine ⟨ip, ⟨_, testRq_header ip start⟩, fun head next header => ?_⟩
  obtain ⟨e, here, same⟩ := started_header_source start rfl header
  obtain rfl : e = hostV4 := by simpa only [hostAddrs4, slOf, Slice.from_val, List.mem_singleton] using here
  have value := congrArg UScalar.val same
  rw [IpLayerWire.u32_from_be_bytes_val] at value
  revert value
  decide

end IpLayerTop.SourceHeldWitness
