import StackProofs.Top.Glue.PollEntryIpNativePrepareOwed
import IpLayer.Lemmas.V6.Send.V6ReportInnerSpec3
import IpLayer.Top.Join.RefusedOwedOnly

/-! Native 3-piece `v6.report` specification for ICMPv6 Time Exceeded over
`IpNativeEvolvedInv` across the full `68..65535` device MTU range and arbitrary
live IPv6 static routes `r6`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV4 IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

section NativePrepareV6Report

variable {R MB : Usize}

/-- Native 3-piece `v6.report` specification for ICMPv6 Time Exceeded (code 1,
`group := false`) across ALL `68..65535` MTUs and arbitrary live static routes `r6`. -/
theorem native_v6_report_time_exceeded_3
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    (host : StackHost R MB) (q : Whole.State) (now : U64) (cast : fictionet_interface_packets.LinkCast)
    (hml : MemLaws (ipMem R MB)) (hcfg : host.config = c) (hok : RoutedConfigOk c e4 e6 g4 g6)
    (haddr6 : ∃ s6, (ipMem R MB).coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok s6 ∧
      host.v6_len.val ≤ s6.length ∧ s6.val.take host.v6_len.val = e6.held)
    (networks : e6.configured = configuredCidrs host.six)
    (howes : Owes (ipMem R MB) host.icmp q.owed)
    (hsz_ge : c.mtu.val ≤ host.icmp.size.val)
    (hadd_cap : host.icmp.count.val + host.icmp.count.val ≤ Usize.max)
    (hlim : LimitInv host.limit q.errors6) (hmono : host.limit.last.val / 100 ≤ now.val / 100)
    (inv0 inv1 inv2 : Slice U8) (h40 : 40 ≤ inv0.length) (hv6 : v6Version (wire inv0.val) = 6)
    (hdst_nl : v6Dst (wire inv0.val) ≠ 1) :
    let fullInv := wire (inv0.val ++ inv1.val ++ inv2.val)
    ∃ (h' : StackHost R MB) (owe : Option StackBoundary.Frame),
      v6.report (ipMem R MB) host now cast (Array.make 3#usize [inv0, inv1, inv2])
        { error := .V6TimeExceeded 1#u8, group := false } = ok h' ∧
      HostSameCore host h' ∧
      (h'.routes4 = host.routes4 ∧ h'.routes6 = host.routes6 ∧ h'.last6_until = host.last6_until) ∧
      h'.limit.last.val ≤ max host.limit.last.val now.val ∧
      Owes (ipMem R MB) h'.icmp (q.owed ++ owe.toList) ∧
      h'.icmp.count = host.icmp.count ∧ h'.icmp.size = host.icmp.size ∧
      LimitInv h'.limit (q.errors6 ++ (owe.map (fun _ => now.val)).toList) ∧
      ∀ f, owe = some f →
        v6Src (wire inv0.val) ≠ 0 ∧ v6Src (wire inv0.val) ≠ 1 ∧
        v6IsMulticast (v6Src (wire inv0.val)) = false ∧
        (v6IsMulticast (v6Dst (wire inv0.val)) = false ∧ cast = .Unicast) ∧
        Icmp6RateLimited 9 1 ((q.errors6 ++ [now.val]).map (· / 100)) ∧
        f.bytes.length ≤ 1280 ∧ f.bytes.length ≤ c.mtu.val ∧ f.tos = 0 ∧ trafficClass6 f.bytes = 0 ∧
        v6Dst f.bytes = v6Src (wire inv0.val) ∧
        Icmp6SourceAddress (nodeAddresses (hostOf c e4 e6 g4 g6))
          (BitVec.ofNat 128 (v6Dst (wire inv0.val))) (BitVec.ofNat 128 (v6Src f.bytes)) ∧
        ∃ pk x,
          x = .timeExceeded (1#u8).bv (fullInv.take 1232) ∧
          (∀ cfg6 : Ipv6Config, (∀ n, cfg6.recognizesOption n = false) → Ipv6Encodes cfg6 pk f.bytes) ∧
          Ipv6NodeMaySend (nodeAddresses (hostOf c e4 e6 g4 g6)) true pk.header ∧
          pk.exts = [] ∧ pk.tail = .upper nhIcmpv6 40 ∧
          Icmp6Encodes (BitVec.ofNat 128 (v6Src f.bytes)) (BitVec.ofNat 128 (v6Dst f.bytes)) x pk.body := by
  intro fullInv
  obtain ⟨addresses, read, bound, same⟩ := haddr6
  let source : U128 := ⟨BitVec.ofNat 128 (v6Src (wire inv0.val))⟩
  let tried := triedOrder (·.prefix_len) host.default6.val (host.routes6.to_slice.val.take host.routes6_len.val)
  obtain ⟨h', owe, run, core, last, owes, count, size, limit, outcome⟩ :=
    v6_report_spec_3 (ipMem R MB) c e4 e6 g4 g6 ((selectRoute6 tried source host.now).getD c.gateway6) host q now cast hml
      hcfg { hok with } ⟨addresses, read, bound, same⟩ howes hsz_ge hadd_cap hlim hmono inv0 inv1 inv2 h40 hv6 hdst_nl
      (fun src from_ => by
        rw [show src = source from
          UScalar.eq_of_val_eq (from_.trans (Nat.mod_eq_of_lt (IpLayerWire.beNat_lt _ 8 16)).symm)]
        rw [Host.next_hop6, next_hop6_at_static_exact _ host addresses host.routes6.to_slice read bound rfl, same, ← networks, hcfg])
      { error := .V6TimeExceeded 1#u8, group := false } (.inr (.inl ⟨1#u8, by decide, rfl⟩))
  have kept := kept_of_owed (v6_report_owed ..) run
  refine ⟨h', owe, run, core, ⟨by rw [kept], by rw [kept], by rw [kept]⟩, last, owes, count, size, limit, ?_⟩
  rintro f rfl
  obtain ⟨some_, other, single, allowed, rate, short, fits, ⟨src, from_, goes⟩, own, rest⟩ := outcome
  exact ⟨some_, other, single, allowed.resolve_right (by decide), rate, short, fits, goes.tos, goes.traffic_class,
    goes.destination.trans from_, own, rest⟩

end NativePrepareV6Report

#print axioms native_v6_report_time_exceeded_3

end StackGlue.Poll
