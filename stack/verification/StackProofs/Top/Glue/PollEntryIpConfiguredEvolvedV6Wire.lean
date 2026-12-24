import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedOwed
import IpLayer.Lemmas.V6.Send.V6ReportInnerSpec3
import IpLayer.Top.Join.RefusedOwedOnly
import IpLayer.Top.Routed.FirstHop6

/-! Static-route black-box wrapper for `v6.report` directly
on `IpEvolvedInv` with arbitrary live static routes `r4`/`r6`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev IpHostV6 (R MB : Usize) :=
  Host (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
    (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
    (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
    (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)

section V6SendReportEvolved

variable {R MB : Usize}

/-- The next hop of the host: by the router of the longest static route, else by the default one. -/
theorem IpEvolvedInv.next_hop6 {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State} (inv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q) (dst : U128) :
    Host.next_hop6 (StackEffect.Tx.ipMem R MB) s.host dst =
      ok ((hop6Of ((selectRoute6 r6 dst s.host.now).getD c.gateway6) e6 dst).map fun y =>
        .V6 (core.num.U128.to_be_bytes y)) := by
  obtain ⟨addresses, read, bound, same⟩ := inv.addr6
  have rows : s.host.routes6.to_slice.val.take s.host.routes6_len.val = r6 := by
    simpa only [Array.val_to_slice, liveRoutes6] using inv.routes6Take
  rw [Host.next_hop6, next_hop6_at_static_exact _ s.host addresses s.host.routes6.to_slice read bound rfl, same,
    rows, inv.cfgEq]

/-- The host picks the longest static route to the destination. -/
theorem IpEvolvedInv.longest6 {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State} (inv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q) (dst : U128) :
    LongestPrefixRoute6 (r6.map toSpecRoute6) dst.bv s.host.now.val
      ((selectRoute6 r6 dst s.host.now).map UScalar.bv) :=
  selectRoute6_longest s.host.routes6.to_slice s.host.routes6_len
    (by simpa only [Array.val_to_slice, liveRoutes6] using inv.routes6Take) dst s.host.now

/-- The router of that route, when there is one. -/
theorem IpEvolvedInv.router6 {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State} (inv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q) {dst gw : U128}
    (chosen : selectRoute6 r6 dst s.host.now = some gw) :
    gw ≠ 0#u128 ∧ LongestPrefixRoute6 (r6.map toSpecRoute6) dst.bv s.host.now.val (some gw.bv) :=
  ⟨selectRoute6_nonzero r6 dst s.host.now chosen, by have longest := inv.longest6 dst; rwa [chosen] at longest⟩

/-- Static-route black-box wrapper for 3-piece `v6.report` on `IpEvolvedInv`. -/
theorem v6_report_evolved_3
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    (s : StackDriven.IpState R MB) (q : Whole.State) (now : U64)
    (cast : fictionet_interface_packets.LinkCast)
    (hinv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (hmono : s.host.limit.last.val / 100 ≤ now.val / 100)
    (inv0 inv1 inv2 : Slice U8) (h40 : 40 ≤ inv0.length) (hv6 : v6Version (wire inv0.val) = 6)
    (hdst_nl : v6Dst (wire inv0.val) ≠ 1)
    (rep : v6.Report6)
    (hrep_msg : (∃ code : U8, code.val ≤ 6 ∧ rep.error = .V6DestinationUnreachable code) ∨
      (∃ code : U8, code.val ≤ 1 ∧ rep.error = .V6TimeExceeded code) ∨
      (∃ code : U8, ∃ ptr : U32, code.val ≤ 3 ∧ rep.error = .V6ParameterProblem code ptr)) :
    let fullInv := wire (inv0.val ++ inv1.val ++ inv2.val)
    let srcU : U128 := ⟨BitVec.ofNat 128 (v6Src (wire inv0.val))⟩
    let sg6 := selectRoute6 r6 srcU s.host.now
    let c' := { c with gateway6 := sg6.getD c.gateway6 }
    ∃ (h' : IpHostV6 R MB) (owe : Option StackBoundary.Frame),
      v6.report (StackEffect.Tx.ipMem R MB) s.host now cast (Array.make 3#usize [inv0, inv1, inv2]) rep = ok h' ∧
      HostSameCore s.host h' ∧
      h'.routes4 = s.host.routes4 ∧ h'.routes6 = s.host.routes6 ∧ h'.last6_until = s.host.last6_until ∧
      h'.limit.last.val ≤ max s.host.limit.last.val now.val ∧
      Owes (StackEffect.Tx.ipMem R MB) h'.icmp (q.owed ++ owe.toList) ∧
      h'.icmp.count = s.host.icmp.count ∧ h'.icmp.size = s.host.icmp.size ∧
      LimitInv h'.limit (q.errors6 ++ (owe.map (fun _ => now.val)).toList) ∧
      (∀ gw, sg6 = some gw → gw ≠ 0#u128 ∧
        LongestPrefixRoute6 (r6.map toSpecRoute6) srcU.bv s.host.now.val (some gw.bv)) ∧
      match owe with
      | none =>
          v6Src (wire inv0.val) = 0 ∨ v6Src (wire inv0.val) = 1 ∨ v6IsMulticast (v6Src (wire inv0.val)) = true ∨
          ((v6IsMulticast (v6Dst (wire inv0.val)) = true ∨ cast ≠ .Unicast) ∧ rep.group = false) ∨
          (e6 = [] ∧ h' = s.host) ∨
          (∃ src_ : U128, src_.val = v6Src (wire inv0.val) ∧ hop6Of c'.gateway6 e6 src_ = none ∧ h' = s.host ∧
            v6Src (wire inv0.val) ≠ 0 ∧ v6Src (wire inv0.val) ≠ 1 ∧ v6IsMulticast (v6Src (wire inv0.val)) = false ∧
            ((v6IsMulticast (v6Dst (wire inv0.val)) = false ∧ cast = .Unicast) ∨ rep.group = true) ∧
            ∃ from_, (∃ e ∈ e6, e.address = from_) ∧
              ((nodeAddresses (hostOf c' e4 e6 g4 g6)).unicastDst (BitVec.ofNat 128 (v6Dst (wire inv0.val))) →
                from_.val = v6Dst (wire inv0.val))) ∨
          (s.host.icmp.len.val = s.host.icmp.count.val ∧ h' = s.host) ∨
          ¬ Icmp6RateLimited 9 1 ((q.errors6 ++ [now.val]).map (· / 100))
      | some f =>
          v6Src (wire inv0.val) ≠ 0 ∧ v6Src (wire inv0.val) ≠ 1 ∧
          v6IsMulticast (v6Src (wire inv0.val)) = false ∧
          ((v6IsMulticast (v6Dst (wire inv0.val)) = false ∧ cast = .Unicast) ∨ rep.group = true) ∧
          Icmp6RateLimited 9 1 ((q.errors6 ++ [now.val]).map (· / 100)) ∧
          f.bytes.length ≤ 1280 ∧ f.bytes.length ≤ c.mtu.val ∧ f.tos = 0 ∧ trafficClass6 f.bytes = 0 ∧
          v6Dst f.bytes = v6Src (wire inv0.val) ∧
          OwedFrameOk c' e4 e6 g4 g6 (redirOf s.host) f ∧
          Icmp6SourceAddress (nodeAddresses (hostOf c' e4 e6 g4 g6)) (BitVec.ofNat 128 (v6Dst (wire inv0.val))) (BitVec.ofNat 128 (v6Src f.bytes)) ∧
          ∃ pk x,
            (match rep.error with
             | .V6DestinationUnreachable code => x = .destinationUnreachable code.bv (fullInv.take 1232)
             | .V6TimeExceeded code => x = .timeExceeded code.bv (fullInv.take 1232)
             | .V6ParameterProblem code ptr => x = .parameterProblem code.bv ptr.bv (fullInv.take 1232)
             | _ => False) ∧
            (∀ cfg6 : Ipv6Config, (∀ n, cfg6.recognizesOption n = false) → Ipv6Encodes cfg6 pk f.bytes) ∧
            Ipv6NodeMaySend (nodeAddresses (hostOf c' e4 e6 g4 g6)) true pk.header ∧
            pk.exts = [] ∧ pk.tail = .upper nhIcmpv6 40 ∧
            Icmp6Encodes (BitVec.ofNat 128 (v6Src f.bytes)) (BitVec.ofNat 128 (v6Dst f.bytes)) x pk.body := by
  intro fullInv srcU sg6 c'
  have source : ∀ src : U128, src.val = v6Src (wire inv0.val) → src = srcU := fun src same =>
    UScalar.eq_of_val_eq (same.trans (Nat.mod_eq_of_lt (IpLayerWire.beNat_lt _ 8 16)).symm)
  obtain ⟨h', owe, run, core, last, owes, count, size, limit, outcome⟩ :=
    v6_report_spec_3 (StackEffect.Tx.ipMem R MB) c e4 e6 g4 g6 c'.gateway6 s.host q now cast hinv.memLaws hinv.cfgEq
      hinv.cfgOk.routed hinv.addr6 hinv.owed hinv.icmpSizeMtu hinv.icmpCountHalf hinv.limit hmono inv0 inv1 inv2 h40
      hv6 hdst_nl (fun src same => by rw [source src same]; exact hinv.next_hop6 srcU) rep hrep_msg
  have kept := kept_of_owed (v6_report_owed ..) run
  refine ⟨h', owe, run, core, by rw [kept], by rw [kept], by rw [kept], last, owes, count, size, limit,
    fun _ => hinv.router6, ?_⟩
  cases owe with
  | none => exact outcome
  | some f =>
    obtain ⟨some_, other, single, allowed, rate, short, fits, ⟨src, same, goes⟩, own, rest⟩ := outcome
    exact ⟨some_, other, single, allowed, rate, short, fits, goes.tos, goes.traffic_class, goes.destination.trans same,
      goes.owed_ok (c := c') e4 g4 g6 _ fits, own, rest⟩

/-- Single-slice corollary of `v6_report_evolved_3`. -/
theorem v6_report_evolved
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    (s : StackDriven.IpState R MB) (q : Whole.State) (now : U64)
    (cast : fictionet_interface_packets.LinkCast)
    (hinv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (hmono : s.host.limit.last.val / 100 ≤ now.val / 100)
    (inv0 : Slice U8) (h40 : 40 ≤ inv0.length) (hv6 : v6Version (wire inv0.val) = 6)
    (hdst_nl : v6Dst (wire inv0.val) ≠ 1)
    (rep : v6.Report6)
    (hrep_msg : (∃ code : U8, code.val ≤ 6 ∧ rep.error = .V6DestinationUnreachable code) ∨
      (∃ code : U8, code.val ≤ 1 ∧ rep.error = .V6TimeExceeded code) ∨
      (∃ code : U8, ∃ ptr : U32, code.val ≤ 3 ∧ rep.error = .V6ParameterProblem code ptr)) :
    let srcU : U128 := ⟨BitVec.ofNat 128 (v6Src (wire inv0.val))⟩
    let sg6 := selectRoute6 r6 srcU s.host.now
    let c' := { c with gateway6 := sg6.getD c.gateway6 }
    ∃ (h' : IpHostV6 R MB) (owe : Option StackBoundary.Frame),
      v6.report (StackEffect.Tx.ipMem R MB) s.host now cast
        (Array.make 3#usize [inv0, Array.to_slice (Std.Array.empty U8), Array.to_slice (Std.Array.empty U8)]) rep = ok h' ∧
      HostSameCore s.host h' ∧
      h'.routes4 = s.host.routes4 ∧ h'.routes6 = s.host.routes6 ∧
      h'.last6_until = s.host.last6_until ∧
      h'.limit.last.val ≤ max s.host.limit.last.val now.val ∧
      Owes (StackEffect.Tx.ipMem R MB) h'.icmp (q.owed ++ owe.toList) ∧
      h'.icmp.count = s.host.icmp.count ∧ h'.icmp.size = s.host.icmp.size ∧
      LimitInv h'.limit (q.errors6 ++ (owe.map (fun _ => now.val)).toList) ∧
      (∀ gw, sg6 = some gw → gw ≠ 0#u128 ∧
        LongestPrefixRoute6 (r6.map toSpecRoute6) srcU.bv s.host.now.val (some gw.bv)) ∧
      match owe with
      | none =>
          v6Src (wire inv0.val) = 0 ∨ v6Src (wire inv0.val) = 1 ∨ v6IsMulticast (v6Src (wire inv0.val)) = true ∨
          ((v6IsMulticast (v6Dst (wire inv0.val)) = true ∨ cast ≠ .Unicast) ∧ rep.group = false) ∨
          (e6 = [] ∧ h' = s.host) ∨
          (∃ src_ : U128, src_.val = v6Src (wire inv0.val) ∧ hop6Of c'.gateway6 e6 src_ = none ∧ h' = s.host ∧
            v6Src (wire inv0.val) ≠ 0 ∧ v6Src (wire inv0.val) ≠ 1 ∧ v6IsMulticast (v6Src (wire inv0.val)) = false ∧
            ((v6IsMulticast (v6Dst (wire inv0.val)) = false ∧ cast = .Unicast) ∨ rep.group = true) ∧
            ∃ from_, (∃ e ∈ e6, e.address = from_) ∧
              ((nodeAddresses (hostOf c' e4 e6 g4 g6)).unicastDst (BitVec.ofNat 128 (v6Dst (wire inv0.val))) →
                from_.val = v6Dst (wire inv0.val))) ∨
          (s.host.icmp.len.val = s.host.icmp.count.val ∧ h' = s.host) ∨
          ¬ Icmp6RateLimited 9 1 ((q.errors6 ++ [now.val]).map (· / 100))
      | some f =>
          v6Src (wire inv0.val) ≠ 0 ∧ v6Src (wire inv0.val) ≠ 1 ∧ v6IsMulticast (v6Src (wire inv0.val)) = false ∧
          ((v6IsMulticast (v6Dst (wire inv0.val)) = false ∧ cast = .Unicast) ∨ rep.group = true) ∧
          Icmp6RateLimited 9 1 ((q.errors6 ++ [now.val]).map (· / 100)) ∧
          f.bytes.length ≤ 1280 ∧ f.bytes.length ≤ c.mtu.val ∧ f.tos = 0 ∧ trafficClass6 f.bytes = 0 ∧
          v6Dst f.bytes = v6Src (wire inv0.val) ∧
          OwedFrameOk c' e4 e6 g4 g6 (redirOf s.host) f ∧
          Icmp6SourceAddress (nodeAddresses (hostOf c' e4 e6 g4 g6))
            (BitVec.ofNat 128 (v6Dst (wire inv0.val))) (BitVec.ofNat 128 (v6Src f.bytes)) ∧
          ∃ pk x,
            (match rep.error with
             | .V6DestinationUnreachable code => x = .destinationUnreachable code.bv ((wire inv0.val).take 1232)
             | .V6TimeExceeded code => x = .timeExceeded code.bv ((wire inv0.val).take 1232)
             | .V6ParameterProblem code ptr => x = .parameterProblem code.bv ptr.bv ((wire inv0.val).take 1232)
             | _ => False) ∧
            (∀ cfg6 : Ipv6Config, (∀ n, cfg6.recognizesOption n = false) → Ipv6Encodes cfg6 pk f.bytes) ∧
            Ipv6NodeMaySend (nodeAddresses (hostOf c' e4 e6 g4 g6)) true pk.header ∧
            pk.exts = [] ∧ pk.tail = .upper nhIcmpv6 40 ∧
            Icmp6Encodes (BitVec.ofNat 128 (v6Src f.bytes)) (BitVec.ofNat 128 (v6Dst f.bytes)) x pk.body := by
  have hemp : (Array.to_slice (Std.Array.empty U8)).val = [] := rfl
  simpa only [hemp, List.append_nil] using
    v6_report_evolved_3 s q now cast hinv hmono inv0 (Array.to_slice (Std.Array.empty U8))
      (Array.to_slice (Std.Array.empty U8)) h40 hv6 hdst_nl rep hrep_msg

end V6SendReportEvolved

#print axioms v6_report_evolved_3
#print axioms v6_report_evolved

end StackGlue.Poll
