import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedOwed
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV6Shadow

/-! Static-route black-box wrappers for `v6.send` and `v6.report` directly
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

/-- An IPv6 address the host holds is neither a group nor `::` nor `::1`. -/
theorem IpEvolvedInv.held6_unicast {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State} (inv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    {e : Cidr6} (entry : e ∈ e6) :
    e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1 :=
  (inv.cfgOk.addrs6_ok e entry).2

/-- Static-route black-box wrapper for `v6.send` on `IpEvolvedInv` (or any host
with live `routes6`), returning `sg6 := selectRoute6 r6 to_ host.now` and the
exact `V6SendPost` against `{ c with gateway6 := sg6.getD c.gateway6 }`. -/
theorem v6_send_evolved_3
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    (s : StackDriven.IpState R MB) (q : Whole.State)
    (hinv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (to_ from_ : U128) (msg : fictionet_proto_ip.icmp.Message) (x : Icmp6Message)
    (d0 d1 d2 : Slice U8) (room : Usize) (hroom : room.val + 48 ≤ c.mtu.val)
    (hmsg_ok : match msg with
      | .V6EchoReply e => x = .echoReply 0 e.identifier.bv e.sequence.bv (wire (d0.val ++ d1.val ++ d2.val))
      | .V6DestinationUnreachable code => code.val ≤ 6 ∧ x = .destinationUnreachable code.bv (wire (d0.val ++ d1.val ++ d2.val))
      | .V6TimeExceeded code => code.val ≤ 1 ∧ x = .timeExceeded code.bv (wire (d0.val ++ d1.val ++ d2.val))
      | .V6ParameterProblem code ptr => code.val ≤ 3 ∧ x = .parameterProblem code.bv ptr.bv (wire (d0.val ++ d1.val ++ d2.val))
      | _ => False) :
    let sg6 := selectRoute6 r6 to_ s.host.now
    let c' := { c with gateway6 := sg6.getD c.gateway6 }
    ∃ (h' : IpHostV6 R MB) (owe : Option StackBoundary.Frame),
      v6.send (StackEffect.Tx.ipMem R MB) s.host (to_, from_) msg (Array.make 3#usize [d0, d1, d2]) room = ok h' ∧
      HostSameCore s.host h' ∧ h'.limit = s.host.limit ∧
      h'.routes4 = s.host.routes4 ∧ h'.routes6 = s.host.routes6 ∧ h'.last6_until = s.host.last6_until ∧
      Owes (StackEffect.Tx.ipMem R MB) h'.icmp (q.owed ++ owe.toList) ∧
      h'.icmp.count = s.host.icmp.count ∧ h'.icmp.size = s.host.icmp.size ∧
      (∀ gw, sg6 = some gw → gw ≠ 0#u128 ∧
        LongestPrefixRoute6 (r6.map toSpecRoute6) to_.bv s.host.now.val (some gw.bv)) ∧
      match (generalizing := false) owe with
      | none =>
          room.val < d0.length + d1.length + d2.length ∨
          hop6Of c'.gateway6 e6 to_ = none ∨
          s.host.icmp.len.val = s.host.icmp.count.val
      | some f => V6SentFrame c' e4 e6 g4 g6 s.host to_ from_ x d0 d1 d2 room f := by
  intro sg6 c'
  let mem := StackEffect.Tx.ipMem R MB
  let h_sh : IpHostV6 R MB := { s.host with config := c', routes6_len := 0#usize }
  obtain ⟨s6, hs6, hs6le, hs6eq⟩ := hinv.addr6
  have hok' : ConfigOk c' e4 e6 g4 g6 :=
    { mtu_ge := hinv.cfgOk.mtu_ge, mtu_le := hinv.cfgOk.mtu_le, hop_limit_pos := hinv.cfgOk.hop_limit_pos,
      reassembly_timeout_pos := hinv.cfgOk.reassembly_timeout_pos,
      addrs4_ok := hinv.cfgOk.addrs4_ok, addrs6_ok := hinv.cfgOk.addrs6_ok,
      groups4_ok := hinv.cfgOk.groups4_ok, groups6_ok := hinv.cfgOk.groups6_ok }
  obtain ⟨h2', owe, post⟩ := v6_send_spec_3 mem c' e4 e6 g4 g6 h_sh q
    hinv.memLaws rfl hok' ⟨s6, hs6, hs6le, hs6eq⟩ rfl hinv.owed hinv.icmpSizeMtu
    hinv.icmpCountHalf to_ from_ msg x d0 d1 d2 room hroom hmsg_ok
  have hnh : Host.next_hop6 mem s.host to_ = Host.next_hop6 mem h_sh to_ := by
    have h1 := next_hop6_at_static_exact mem s.host s6 s.host.routes6.to_slice hs6 hs6le rfl to_ s.host.now
    have h2 := next_hop6_at_static_exact mem h_sh s6 h_sh.routes6.to_slice hs6 hs6le rfl to_ h_sh.now
    have hr6t : s.host.routes6.to_slice.val.take s.host.routes6_len.val = r6 := by
      simpa only [Array.val_to_slice, liveRoutes6] using hinv.routes6Take
    have h0t : h_sh.routes6.to_slice.val.take h_sh.routes6_len.val = [] := rfl
    change Host.next_hop6_at mem s.host to_ s.host.now = Host.next_hop6_at mem h_sh to_ h_sh.now
    rw [h1, h2, hr6t, h0t, selectRoute6_nil, Option.getD_none, hinv.cfgEq]
  have hrun := v6_send_shadow_eq mem s.host h_sh h2' to_ from_ msg (Array.make 3#usize [d0, d1, d2]) room
    hnh rfl (by rw [hinv.cfgEq]) post.send_ok
  have hroute : ∀ gw, sg6 = some gw → gw ≠ 0#u128 ∧
      LongestPrefixRoute6 (r6.map toSpecRoute6) to_.bv s.host.now.val (some gw.bv) := by
    intro gw hgw
    refine ⟨selectRoute6_nonzero r6 to_ s.host.now hgw, ?_⟩
    have hlp := selectRoute6_longest_prefix s.host.routes6.to_slice s.host.routes6_len to_ s.host.now
    have hr6t : s.host.routes6.to_slice.val.take s.host.routes6_len.val = r6 := by
      simpa only [Array.val_to_slice, liveRoutes6] using hinv.routes6Take
    rw [hr6t] at hlp
    change LongestPrefixRoute6 (r6.map fun r =>
      { netPrefix := r.«prefix».bv, prefixLen := r.prefix_len.val, gateway := r.gateway.bv, expiresAt := r.expires_at.val })
      to_.bv s.host.now.val (some gw.bv)
    simpa only [sg6, hgw, Option.map_some] using hlp
  refine ⟨{ s.host with icmp := h2'.icmp }, owe, hrun, hostSameCore_with_icmp s.host h2'.icmp post.icmp_count, rfl,
    rfl, rfl, rfl, post.owes, post.icmp_count, post.icmp_size, hroute, ?_⟩
  cases owe with
  | none => exact post.outcome
  | some f => exact { post.outcome with owed_ok := post.outcome.owed_ok }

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
  let mem := StackEffect.Tx.ipMem R MB
  let h_sh : IpHostV6 R MB := { s.host with config := c', routes6_len := 0#usize }
  obtain ⟨s6, hs6, hs6le, hs6eq⟩ := hinv.addr6
  have hok' : ConfigOk c' e4 e6 g4 g6 :=
    { mtu_ge := hinv.cfgOk.mtu_ge, mtu_le := hinv.cfgOk.mtu_le, hop_limit_pos := hinv.cfgOk.hop_limit_pos,
      reassembly_timeout_pos := hinv.cfgOk.reassembly_timeout_pos,
      addrs4_ok := hinv.cfgOk.addrs4_ok, addrs6_ok := hinv.cfgOk.addrs6_ok,
      groups4_ok := hinv.cfgOk.groups4_ok, groups6_ok := hinv.cfgOk.groups6_ok }
  obtain ⟨h2', owe, hrep2, hcore2, hlast2, howes2, hcnt2, hsz2, hlim2, hpost2⟩ :=
    v6_report_spec_3 mem c' e4 e6 g4 g6 h_sh q now cast hinv.memLaws rfl hok'
      ⟨s6, hs6, hs6le, hs6eq⟩ rfl hinv.owed hinv.icmpSizeMtu hinv.icmpCountHalf hinv.limit hmono
      inv0 inv1 inv2 h40 hv6 hdst_nl rep hrep_msg
  have hnh : ∀ fixed, fictionet_proto_ip.ipv6.fixed inv0 = ok (some fixed) →
      Host.next_hop6 mem s.host fixed.source = Host.next_hop6 mem h_sh fixed.source := by
    intro fixed hfx
    obtain ⟨ofix, hfx', hspec⟩ := ok_of_spec (Ipv6Write.ipv6_fixed_read Ipv6Walk.C inv0)
    have heq := Result.ok_injective (hfx'.symm.trans hfx); subst heq
    have hfsrc : fixed.source = srcU := UScalar.eq_of_val_eq (by
      have h1 := (Ipv6FixedFields.of hspec).source_eq
      change fixed.source.val = v6Src (wire inv0.val) at h1
      rw [h1]; change v6Src (wire inv0.val) = (v6Src (wire inv0.val)) % 2 ^ 128
      exact (Nat.mod_eq_of_lt (IpLayerWire.beNat_lt _ 8 16)).symm)
    rw [hfsrc]
    have h1 := next_hop6_at_static_exact mem s.host s6 s.host.routes6.to_slice hs6 hs6le rfl srcU s.host.now
    have h2 := next_hop6_at_static_exact mem h_sh s6 h_sh.routes6.to_slice hs6 hs6le rfl srcU h_sh.now
    have hr6t : s.host.routes6.to_slice.val.take s.host.routes6_len.val = r6 := by
      simpa only [Array.val_to_slice, liveRoutes6] using hinv.routes6Take
    change Host.next_hop6_at mem s.host srcU s.host.now = Host.next_hop6_at mem h_sh srcU h_sh.now
    rw [h1, h2, hr6t, show h_sh.routes6.to_slice.val.take h_sh.routes6_len.val = [] from rfl,
      selectRoute6_nil, Option.getD_none, hinv.cfgEq]
  have hrun := v6_report_shadow_eq mem s.host h_sh h2' now cast inv0 inv1 inv2 rep
    rfl rfl rfl rfl (by rw [hinv.cfgEq]) hnh hrep2
  have hroute : ∀ gw, sg6 = some gw → gw ≠ 0#u128 ∧
      LongestPrefixRoute6 (r6.map toSpecRoute6) srcU.bv s.host.now.val (some gw.bv) := by
    intro gw hgw
    refine ⟨selectRoute6_nonzero r6 srcU s.host.now hgw, ?_⟩
    have hlp := selectRoute6_longest_prefix s.host.routes6.to_slice s.host.routes6_len srcU s.host.now
    have hr6t : s.host.routes6.to_slice.val.take s.host.routes6_len.val = r6 := by
      simpa only [Array.val_to_slice, liveRoutes6] using hinv.routes6Take
    rw [hr6t] at hlp
    change LongestPrefixRoute6 (r6.map fun r =>
      { netPrefix := r.«prefix».bv, prefixLen := r.prefix_len.val, gateway := r.gateway.bv, expiresAt := r.expires_at.val })
      srcU.bv s.host.now.val (some gw.bv)
    simpa only [sg6, hgw, Option.map_some] using hlp
  have hcore1 : HostSameCore s.host { s.host with icmp := h2'.icmp, limit := h2'.limit } :=
    { hostSameCore_refl s.host with icmp_count := hcnt2 }
  have hback_eq : h2' = h_sh → { s.host with icmp := h2'.icmp, limit := h2'.limit } = s.host := fun h => by
    rw [h]
  refine ⟨{ s.host with icmp := h2'.icmp, limit := h2'.limit }, owe, hrun, hcore1, rfl, rfl, rfl,
    hlast2, howes2, hcnt2, hsz2, hlim2, hroute, ?_⟩
  cases owe with
  | none =>
    rcases hpost2 with h | h | h | h | ⟨he, h2e⟩ | ⟨src_, hs, hh, h2e, rest⟩ | ⟨hfull, h2e⟩ | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨he, hback_eq h2e⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨src_, hs, hh, hback_eq h2e, rest⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hfull, hback_eq h2e⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
  | some f =>
    obtain ⟨h1, h2, h3, h4, h5, hlen1280, htos, htc, hdst, howok, hsrca, pk, x, hpk⟩ := hpost2
    exact ⟨h1, h2, h3, h4, h5, hlen1280, howok.1, htos, htc, hdst, howok, hsrca, pk, x, hpk⟩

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

#print axioms v6_send_evolved_3
#print axioms v6_report_evolved_3
#print axioms v6_report_evolved

end StackGlue.Poll
