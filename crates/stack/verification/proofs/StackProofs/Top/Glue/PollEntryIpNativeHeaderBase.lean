import StackProofs.Top.Glue.PollAnyIpSource4
import StackProofs.Top.Glue.PollEntryIpNativeMinMtuAdmitted
import IpLayer.Lemmas.PrepareMoves
import IpLayer.Top.SetNow

/-! Shared native `68..65535` header and send helpers on `IpNativeEvolvedInv`:
1. `ipv4_built_of_write_ge_68`: IPv4 datagram construction over `RoutedConfigOk`
   across the full `68..65535` link MTU range;
2. Live route-table lookup, `payload_max6` readback, `Last6Fresh` cache coherence,
   and monotonic `Host.set_now` preservation on `IpNativeEvolvedInv`;
3. Exact `Sending.Later` clause over the full `68..65535` range and arbitrary
   live static routes `r4`/`r6`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

section NativeHeaderBase

variable {im : IpMemory}

/-- IPv4 datagram construction over `RoutedConfigOk` across the full native
`68..65535` link MTU range (`Ipv4Built` does not depend on `c.mtu`). -/
theorem ipv4_built_of_write_ge_68
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (g4 : List U32) (g6 : List U128)
    (hok : RoutedConfigOk c e4 e6 g4 g6)
    (rq : IpSend U32 Unit) (s d : Std.Array U8 4#usize)
    (out : Slice U8) (clockMs : Nat)
    (hsrc_eq : rq.source = .V4 s) (hdst_eq : rq.destination = .V4 d)
    (h20 : 20 ≤ out.length) (hmax : out.length ≤ 65535)
    (httl : (rq.hop_limit.getD c.hop_limit).val ≠ 0)
    (hsrc_ok : ((core.num.U32.from_be_bytes s).val / 2 ^ 24 = 0 ∧ rq.initializing = true ∧
        rq.protocol.val = 17 ∧ (core.num.U32.from_be_bytes s).val = 0 ∧
        (core.num.U32.from_be_bytes d).val = 4294967295) ∨
      ((core.num.U32.from_be_bytes s).val / 2 ^ 24 ≠ 0 ∧
        e4.any (fun e => e.address == core.num.U32.from_be_bytes s) = true))
    (hdst_nz : (core.num.U32.from_be_bytes d).val / 2 ^ 24 ≠ 0)
    (hdst_nlb : (core.num.U32.from_be_bytes d).val / 2 ^ 24 ≠ 127)
    (floorHeld : Bool := false) (identification : U16 := 0#u16) :
    ∃ out' dg, Ipv4BuiltOfWrite c e4 e6 g4 g6 rq s d out clockMs out' dg floorHeld identification := by
  let c576 : Config := { c with mtu := if c.mtu.val < 576 then 576#usize else c.mtu }
  have hok576 : ConfigOk c576 e4 e6 g4 g6 := {
    mtu_ge := by
      have h1 := hok.mtu_ge
      by_cases he : e6.held = []
      · simp only [he, ↓reduceIte] at h1 ⊢
        show 576 ≤ (if c.mtu.val < 576 then 576#usize else c.mtu).val
        split_ifs <;> scalar_tac
      · simp only [he, ↓reduceIte] at h1 ⊢
        have hnl : ¬ c.mtu.val < 576 := by omega
        show 1280 ≤ (if c.mtu.val < 576 then 576#usize else c.mtu).val
        rw [ite_eq_right hnl]; exact h1
    mtu_le := by
      have h2 := hok.mtu_le
      show (if c.mtu.val < 576 then 576#usize else c.mtu).val ≤ 65535
      split_ifs <;> scalar_tac
    hop_limit_pos := hok.hop_limit_pos
    reassembly_timeout_pos := hok.reassembly_timeout_pos
    addrs4_ok := hok.addrs4_ok
    addrs6_ok := hok.addrs6_ok
    groups4_ok := hok.groups4_ok
    groups6_ok := fun g inside => by
      have ok := hok.groups6_ok g inside
      refine ⟨ok.1, ok.2.1, ok.2.2.1, ?_⟩
      show 1280 ≤ (if c.mtu.val < 576 then 576#usize else c.mtu).val
      rw [ite_eq_right (by omega)]; exact ok.2.2.2 }
  obtain ⟨out', dg, hwb⟩ := ipv4_built_of_write c576 e4 e6 g4 g6 hok576.addrs4_ok rq s d out clockMs
    hsrc_eq hdst_eq h20 hmax httl hsrc_ok hdst_nz hdst_nlb floorHeld identification
  have hbf := hwb.built.fields
  have hAddrsEq : hostAddresses (hostOf c576 e4 e6 g4 g6) = hostAddresses (hostOf c e4 e6 g4 g6) := rfl
  have hTtlEq : (hostOf c576 e4 e6 g4 g6).defaultTtl = (hostOf c e4 e6 g4 g6).defaultTtl := rfl
  refine ⟨out', dg, {
    write_eq := hwb.write_eq
    length_eq := hwb.length_eq
    drop_eq := hwb.drop_eq
    encodes := hwb.encodes
    total_length := hwb.total_length
    tos_eq := hwb.tos_eq
    identification_eq := hwb.identification_eq
    df_eq := hwb.df_eq
    key_eq := hwb.key_eq
    atomic := hwb.atomic
    built := Ipv4BuiltFields.spec {
      ipv4 := hbf.ipv4, source_len := hbf.source_len, destination_len := hbf.destination_len
      src_eq := hbf.src_eq, dst_eq := hbf.dst_eq, protocol_eq := hbf.protocol_eq
      tos_eq := hbf.tos_eq, ttl_eq := by rw [← hTtlEq]; exact hbf.ttl_eq
      df_honored := hbf.df_honored, mf_clear := hbf.mf_clear, offset_zero := hbf.offset_zero
      payload_eq := hbf.payload_eq, options := hbf.options, encodes := hbf.encodes
      may_send := by rw [← hAddrsEq]; exact hbf.may_send } }⟩

theorem IpNativeEvolvedInv.routes4_empty_iff
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState im} {q : Whole.State}
    (h : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) :
    s.host.routes4_len = 0#usize ↔ r4 = [] :=
  h.routes4Take ▸ triedRoutes4_empty

theorem IpNativeEvolvedInv.routes6_empty_iff
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState im} {q : Whole.State}
    (h : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) :
    s.host.routes6_len = 0#usize ↔ r6 = [] :=
  h.routes6Take ▸ triedRoutes6_empty

/-- Exact live IPv4 next-hop lookup on `IpNativeEvolvedInv`. -/
theorem IpNativeEvolvedInv.next_hop4_lookup
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState im} {q : Whole.State}
    (h : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (src dst : U32) (tos : U8) (now : U64)
    (own : OwnSource4 (ipMem im) s.host src) :
    ∃ hopOpt : Option U32,
      ConfiguredHop4 c e4 r4 s.host.redirect4_router (redirOf s.host) now src dst tos hopOpt ∧
      Host.next_hop4_for_at (ipMem im) s.host src dst tos now = ok hopOpt := by
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := h.addr4
  obtain ⟨sg, hlpm, hspec⟩ :=
    next_hop4_for_at_static_spec (ipMem im) s.host s4 s.host.routes4.to_slice
      hs4 hs4le rfl src dst tos now own
  obtain ⟨res, hrun, hres⟩ := ok_of_spec hspec
  rw [h.cfgEq, hs4eq] at hres
  rw [Array.val_to_slice] at hlpm
  replace hlpm := longest4_tried (ip := s) hlpm
  rw [h.routes4Take] at hlpm
  exact ⟨res, ⟨sg, hlpm, hres⟩, hrun⟩

/-- Exact live IPv6 next-hop lookup on `IpNativeEvolvedInv`. -/
theorem IpNativeEvolvedInv.next_hop6_lookup
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState im} {q : Whole.State}
    (h : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (dst : U128) (now : U64) :
    ∃ hopOpt : Option U128,
      ConfiguredHop6 c e6 r6 now dst hopOpt ∧
      Host.next_hop6_at (ipMem im) s.host dst now =
        ok (hopOpt.map fun gateway => .V6 (core.num.U128.to_be_bytes gateway)) := by
  obtain ⟨s6, hs6, hs6le, hs6eq⟩ := h.addr6
  obtain ⟨sg, hlpm, hspec⟩ :=
    next_hop6_at_static_spec (ipMem im) s.host s6 s.host.routes6.to_slice
      hs6 hs6le rfl dst now
  obtain ⟨res, hrun, hres⟩ := ok_of_spec hspec
  rw [h.cfgEq, hs6eq, ← h.six.networks, ← h.six.duplicates] at hres
  rw [Array.val_to_slice] at hlpm
  replace hlpm := longest6_tried (ip := s) hlpm
  rw [h.routes6Take] at hlpm
  exact ⟨hop6Of (sg.getD c.gateway6) e6 dst, ⟨sg, hlpm, rfl⟩, by rw [hrun, hres]⟩

/-- `Host.payload_max6` readback on `IpNativeEvolvedInv` across the full native
`68..65535` link MTU range. -/
theorem IpNativeEvolvedInv.payload_max6_at
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState im} {q : Whole.State}
    (h : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (T : U64) (aged : s.host.has_pmtu6 = true → q.aged = T.val)
    (d : U128) (src : List UInt8) (tos : Nat) :
    ∃ r : U32, Host.payload_max6 (ipMem im) { s.host with now := T } d = ok r ∧
      r.val + 40 = min 65575 (min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
        (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) ⟨true, src, natBytes 16 d.val, tos⟩)) :=
  ip_payload_max6_of_readback (nativeConfigOk_mtu4_ge_68 h.cfgOk).1 h.pmax h.pmtu T aged d src tos

/-- Under `Last6Fresh r6 s`, any cached `s.host.last6` entry matches live
`ConfiguredHop6` at `s.host.now`. -/
theorem IpConfiguredRouteCache.last6_hop_at_now
    {c : Config} {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState im}
    (hc : IpConfiguredRouteCache c e6 r4 r6 s)
    (hRoutes6 : triedRoutes6 s = r6)
    (hFresh : Last6Fresh r6 s)
    {src dst nh : U128} (hHit : s.host.last6 = (src, dst, some nh)) :
    e6.held.any (fun e => decide (e.address = src)) = true ∧
    ConfiguredHop6 c e6 r6 s.host.now dst (some nh) := by
  obtain ⟨hHeld, t₀, ht₀, hhop, hlim⟩ := hc.last6_valid src dst nh hHit
  refine ⟨hHeld, ?_⟩
  by_cases hr6 : r6 = []
  · subst hr6
    rw [selectRoute6_nil] at hhop
    exact configuredHop6_empty.mpr hhop.symm
  · obtain ⟨_, hsafe⟩ := hlim hr6
    have hlt : s.host.now.val < s.host.last6_until.val :=
      hFresh hr6 (by rw [hHit]; simp)
    exact ⟨selectRoute6 r6 dst t₀,
      longestPrefixRoute6_before_deadline r6 dst t₀ s.host.now s.host.last6_until
        ht₀ hlt hsafe _ (selectRoute6_longest r6 dst t₀),
      hhop.symm⟩

/-- What `header` owes where it answers `Sending.Later`, on
`IpNativeEvolvedInv`, unconditional across the entire `68..65535` range and
arbitrary live static routes `r4`/`r6`. -/
theorem ipNativeEvolvedInv_header_later_clause
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState im} {q : Whole.State} {rq : IpSend U32 Unit}
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (hLater : Host.header_for (ipMem im) s.host rq = ok .Later) :
    let m := ipTakes im
    ∀ (now : U64) s'', m.LayerInst.want s now rq = ok s'' →
      ((∃ s₀, m.LayerInst.prepare s₀ now = ok (none, s)) ∨
        ∃ waiting, m.LayerInst.header s'' rq = ok (.Later, waiting)) →
      Busy m s'' now ∧ ∀ s3, m.LayerInst.prepare s'' now = ok (none, s3) →
        ∃ w, m.LayerInst.wake s3 = ok w ∧ w.val ≠ U64.max := by
  intro m now s'' hWant _
  have hWantLayer : (ipLayer im).want s now rq = ok s'' := hWant
  obtain ⟨hArmed, w0, hWake0, hw0Ne⟩ :=
    header_spec_later (ipMem im) s rq (Or.inr ⟨⟨_, rfl⟩, _, rfl⟩) hLater hinv.owed now s'' hWantLayer
  have hNowEq : s''.host.now = s.host.now := by
    obtain ⟨_, rfl⟩ := IpEffect.want_only_updates_wake (ipMem im) hWantLayer
    rfl
  refine ⟨Or.inl ⟨w0, hWake0, hw0Ne⟩, fun s3 hPrep => ?_⟩
  exact IpLayerMoves.prepare_wake_of_armed StackDriven.ipMem_laws (.inr ⟨⟨_, rfl⟩, _, rfl⟩)
    (by rwa [hNowEq, callNow_val]) hPrep

end NativeHeaderBase

#print axioms ipv4_built_of_write_ge_68
#print axioms IpNativeEvolvedInv.routes4_empty_iff
#print axioms IpNativeEvolvedInv.routes6_empty_iff
#print axioms IpNativeEvolvedInv.next_hop4_lookup
#print axioms IpNativeEvolvedInv.next_hop6_lookup
#print axioms IpNativeEvolvedInv.payload_max6_at
#print axioms IpConfiguredRouteCache.last6_hop_at_now
#print axioms ipNativeEvolvedInv_header_later_clause

end StackGlue.Poll
