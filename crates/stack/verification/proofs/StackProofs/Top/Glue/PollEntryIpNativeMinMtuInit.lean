import IpLayer.Top.Settings.Start
import LinkLayer.Top.NewStart
import StackProofs.Top.Glue.PollEntryIpNativeRouted
import StackProofs.Top.Glue.PollInitialIface

/-! # Unconditional native `Ip.new` and `InterfaceOf.new` constructor readbacks

Proves direct initialization of `IpNativeEvolvedInv`, `ReasmV6Inv`, RFC 1122
section 3.3.2 reassembly capacity (`max 576 mtu ≤ data_max + 20`),
`IpPayloadFitsMtu`, and `IpEgressMtu` from `Stack::new`'s `Ip::new` +
`Ip::configured` and from `InterfaceOf::new` across all supported media
(IPv6-capable Ethernet, IPv6-disabled Ethernet, and Bare IP) with zero caller
MTU guard. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open IpLayerBuild IpLayerLimitsValid
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open StackEffect.Tx (ipMem)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory} {arenas : lm.Arenas}

namespace StackGlue.Poll

section NativeConstructors

variable {im : IpMemory} {ipArenas : im.Arenas} {packetBytes : Usize}

/-- What `Stack::new` makes of IP with `Ip::new` and the configuration with no address: the invariant holds at the start of
the rules. -/
theorem ip_native_evolved_inv_of_stack_ip_new
    {ipv4Key : Std.Array U8 32#usize} (mtu : Usize) (loopback : Bool) (limits : memory.Limits)
    (ip0 ipCfg s : StackEffect.StackIp im)
    (hNew : Ip.new (ipMem im) (initStackIpConfig mtu loopback ipv4Key) limits
      ipArenas = ok (some ip0))
    (hCfg : Ip.configured (ipMem im) ip0 = ok ipCfg)
    (hSix : Ip.configure6 (ipMem im) ipCfg 0#u64 (initEmptySlice Cidr6) 0#u128 = ok s) :
    let cfg := initStackIpConfig mtu loopback ipv4Key
    let q₀ := { initialWholeState s.reasm.count.val s.host.icmp.most.val
      s.host.path_mtu_entries.1.val s.host.path_mtu_entries.2.val (some s.reasm.data_max.val)
      (RfcFormIpReading.ipSixOf 0#u128 []) with
        loopback := cfg.loopback, timeout4 := cfg.reassembly_timeout_ms.val,
        refused := _root_.Ip.Calls.refused im.mem s.host.icmp.bytes }
    IpNativeEvolvedInv cfg [] ⟨[], [], []⟩ [] [] [] [] s q₀ ∧
      ReasmV6Inv (hostOf cfg [] ⟨[], [], []⟩ [] []) [] ∧
      IpEgressMtu mtu s ∧
      max 576 mtu.val ≤ s.reasm.data_max.val + 20 ∧
      s.host.now = 0#u64 ∧
      0 < s.host.icmp.most.val ∧
      0 < s.reasm.count.val := by
  intro cfg q₀
  obtain ⟨configured, after, _, run, -, -, here⟩ :=
    CallsAt.of_new6 StackDriven.ipMem_laws hNew rfl (none_ := initEmptySlice Cidr6) rfl 0#u64
  cases Library.ok_inj (hCfg.symm.trans configured)
  cases Library.ok_inj (hSix.symm.trans run)
  have places := wholeStart_of_new hNew
  cases Library.ok_inj (run.symm.trans (configure6_of_new hNew rfl rfl _))
  have inv : IpNativeEvolvedInv cfg [] ⟨[], [], []⟩ [] [] [] [] _ q₀ :=
    places.subst (motive := IpNativeEvolvedInv cfg [] ⟨[], [], []⟩ [] [] [] [] _) here.native
  obtain ⟨_, table⟩ := inv.reasm
  refine ⟨inv, nofun, .of_nativeInv inv (by rw [inv.cfgEq]; rfl), ?_, UScalar.eq_of_val_eq here.aged.symm, inv.ringPos,
    table.wf.countPos⟩
  have room := inv.dataRoom.1
  have most := inv.cfgOk.mtu_le
  change mtu.val ≤ 65535 at most
  unfold FictionetSpec.Ip.Host.limit4 hostOf RfcFormIpReading.ipHostOf ipv4MinReassembly at room
  change min (max 576 mtu.val) 65535 ≤ _ at room
  omega

/-- **Unconditional `InterfaceOf::new` native IP constructor readback** with
zero caller MTU guard across all media (IPv6-capable Ethernet, IPv6-disabled
Ethernet, and Bare IP):
* derives exact native link MTU bounds `68 ≤ s.cx.device_ip_mtu.val ≤ 65535`;
* derives exact RFC 1122 section 3.3.2 reassembly capacity `max 576 mtu ≤ data_max + 20`;
* derives `IpNativeEvolvedInv`, `ReasmV6Inv`, `IpPayloadFitsMtu`, and `IpEgressMtu`;
* derives `now = 0`, positive ICMP ring count, and positive reassembly slot count. -/
theorem ip_native_evolved_inv_of_iface_new {D : Type}
    (driver : device.Device D) (address : Option (Std.Array U8 6#usize))
    (linkSources : fictionet_layer_link.Sources) (ports : fictionet_core.entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey)
    (dev dev' : D) (now : fictionet_core.Time) (s : ifaceOn! lm im)
    (hNew : iface.InterfaceOf.new lm.mem im.mem driver arenas ipArenas address linkSources ports ipv4Ids packetBytes dev now = ok (some s, dev')) :
    ∃ (mtu : Usize) (loopback : Bool),
      s.cx.device_ip_mtu.val = mtu.val ∧
      68 ≤ mtu.val ∧ mtu.val ≤ 65535 ∧
      max 576 mtu.val ≤ s.stack.ip.reasm.data_max.val + 20 ∧
      s.stack.ip.host.now = 0#u64 ∧
      0 < s.stack.ip.host.icmp.most.val ∧
      0 < s.stack.ip.reasm.count.val ∧
      IpPayloadFitsMtu s.stack.ip ∧
      IpEgressMtu mtu s.stack.ip ∧
      let cfg := initStackIpConfig mtu loopback ipv4Ids.seed
      let q₀ := { initialWholeState s.stack.ip.reasm.count.val s.stack.ip.host.icmp.most.val
        s.stack.ip.host.path_mtu_entries.1.val s.stack.ip.host.path_mtu_entries.2.val
        (some s.stack.ip.reasm.data_max.val) (RfcFormIpReading.ipSixOf 0#u128 []) with
        loopback := cfg.loopback, timeout4 := cfg.reassembly_timeout_ms.val,
        refused := _root_.Ip.Calls.refused im.mem s.stack.ip.host.icmp.bytes }
      IpNativeEvolvedInv cfg [] ⟨[], [], []⟩ [] [] [] [] s.stack.ip q₀ ∧
      ReasmV6Inv (hostOf cfg [] ⟨[], [], []⟩ [] []) [] := by
  have f := iface_new_initial_facts driver address linkSources ports ipv4Ids dev dev' now s hNew
  obtain ⟨caps, medium, linkAddr, mtu, link0, limits, ip0, ipCfg,
      _, _, hLinkNew, _, _, _, hMtuVal, _, _, hIpNew, hIpCfg, hIpEq, _, _⟩ :=
    f.readback
  have hMtuBounds := LinkLayerTop.link_new_mtu hLinkNew
  have hMtu68 : 68 ≤ mtu.val := by omega
  have hMtuHi : mtu.val ≤ 65535 := by omega
  obtain ⟨hInv, hV6, hEgress, hRoom, hNow, hIcmpPos, hSlotsPos⟩ :=
    ip_native_evolved_inv_of_stack_ip_new mtu caps.loopback limits ip0 ipCfg s.stack.ip hIpNew hIpCfg (by
      cases Library.ok_inj (hIpCfg.symm.trans (configured_of_new hIpNew))
      rw [configure6_of_new hIpNew rfl rfl, hIpEq])
  refine ⟨mtu, caps.loopback, hMtuVal, hMtu68, hMtuHi, hRoom, hNow, hIcmpPos, hSlotsPos,
    hEgress.payload, hEgress, hInv, hV6⟩

end NativeConstructors

#print axioms ip_native_evolved_inv_of_stack_ip_new
#print axioms ip_native_evolved_inv_of_iface_new

end StackGlue.Poll
