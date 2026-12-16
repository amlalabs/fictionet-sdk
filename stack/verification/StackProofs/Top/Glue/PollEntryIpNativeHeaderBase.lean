import StackProofs.Top.Glue.PollAnyIpSource4
import StackProofs.Top.Glue.PollEntryIpNativeMinMtuAdmitted
import StackProofs.Top.Glue.PollIpPrepareIdleLeaves

/-! Shared native `68..65535` header and send helpers on `IpNativeEvolvedInv`:
1. `ipv4_built_of_write_ge_68`: IPv4 datagram construction over `NativeConfigOk`
   across the full `68..65535` link MTU range;
2. Live route-table lookup, `payload_max6` readback, `Last6Fresh` cache coherence,
   and monotonic `Host.set_now` preservation on `IpNativeEvolvedInv`;
3. Unconditional post-`prepare` finite-wake theorem (`ipNative_prepare_none_wake_finite_of_armed`)
   and exact `Sending.Later` clause over the full `68..65535` range and arbitrary
   live static routes `r4`/`r6`;
4. Shared `IpNativeHeaderRefusal` and `IpNativeHeaderPost` predicates on
   `IpNativeEvolvedInv`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

section NativeHeaderBase

variable {R MB : Usize}

/-- IPv4 datagram construction over `NativeConfigOk` across the full native
`68..65535` link MTU range (`Ipv4Built` does not depend on `c.mtu`). -/
theorem ipv4_built_of_write_ge_68
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (hok : NativeConfigOk c e4 e6 g4 g6)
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
      by_cases he : e6 = []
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
    any_ip_off := hok.any_ip_off
    addrs4_ok := hok.addrs4_ok
    addrs6_ok := hok.addrs6_ok
    groups4_ok := hok.groups4_ok
    groups6_ok := hok.groups6_ok }
  obtain ⟨out', dg, hwb⟩ := ipv4_built_of_write c576 e4 e6 g4 g6 hok576 rq s d out clockMs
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
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (h : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) :
    s.host.routes4_len = 0#usize ↔ r4 = [] := by
  have htake := h.routes4Take
  have hle := h.routes4Len
  have hlen : r4.length = s.host.routes4_len.val := by
    rw [← htake]; simp [liveRoutes4]; omega
  constructor
  · intro hz; rw [hz] at hlen; exact List.eq_nil_of_length_eq_zero hlen
  · intro hr; rw [hr] at hlen; exact UScalar.eq_of_val_eq hlen.symm

theorem IpNativeEvolvedInv.routes6_empty_iff
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (h : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) :
    s.host.routes6_len = 0#usize ↔ r6 = [] := by
  have htake := h.routes6Take
  have hle := h.routes6Len
  have hlen : r6.length = s.host.routes6_len.val := by
    rw [← htake]; simp [liveRoutes6]; omega
  constructor
  · intro hz; rw [hz] at hlen; exact List.eq_nil_of_length_eq_zero hlen
  · intro hr; rw [hr] at hlen; exact UScalar.eq_of_val_eq hlen.symm

/-- Exact live IPv4 next-hop lookup on `IpNativeEvolvedInv`. -/
theorem IpNativeEvolvedInv.next_hop4_lookup
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (h : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (src dst : U32) (tos : U8) (now : U64)
    (own : OwnSource4 (ipMem R MB) s.host src) :
    ∃ hopOpt : Option U32,
      ConfiguredHop4 c e4 r4 (redirOf s.host) now src dst tos hopOpt ∧
      Host.next_hop4_for_at (ipMem R MB) s.host src dst tos now = ok hopOpt := by
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := h.addr4
  obtain ⟨sg, hlpm, hspec⟩ :=
    next_hop4_for_at_static_spec (ipMem R MB) s.host s4 s.host.routes4.to_slice
      hs4 hs4le rfl src dst tos now own
  obtain ⟨res, hrun, hres⟩ := ok_of_spec hspec
  rw [h.cfgEq, hs4eq] at hres
  have hr4eq : s.host.routes4.to_slice.val.take s.host.routes4_len.val = r4 := by
    simpa only [Array.val_to_slice, liveRoutes4] using h.routes4Take
  rw [hr4eq] at hlpm
  exact ⟨res, ⟨sg, hlpm, hres⟩, hrun⟩

/-- Exact live IPv6 next-hop lookup on `IpNativeEvolvedInv`. -/
theorem IpNativeEvolvedInv.next_hop6_lookup
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (h : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (dst : U128) (now : U64) :
    ∃ hopOpt : Option U128,
      ConfiguredHop6 c e6 r6 now dst hopOpt ∧
      Host.next_hop6_at (ipMem R MB) s.host dst now =
        ok (hopOpt.map fun gateway => .V6 (core.num.U128.to_be_bytes gateway)) := by
  obtain ⟨s6, hs6, hs6le, hs6eq⟩ := h.addr6
  obtain ⟨sg, hlpm, hspec⟩ :=
    next_hop6_at_static_spec (ipMem R MB) s.host s6 s.host.routes6.to_slice
      hs6 hs6le rfl dst now
  obtain ⟨res, hrun, hres⟩ := ok_of_spec hspec
  rw [h.cfgEq, hs6eq] at hres
  have hr6eq : s.host.routes6.to_slice.val.take s.host.routes6_len.val = r6 := by
    simpa only [Array.val_to_slice, liveRoutes6] using h.routes6Take
  rw [hr6eq] at hlpm
  exact ⟨hop6Of (sg.getD c.gateway6) e6 dst, ⟨sg, hlpm, rfl⟩, by rw [hrun, hres]⟩

/-- `Host.payload_max6` readback on `IpNativeEvolvedInv` across the full native
`68..65535` link MTU range. -/
theorem IpNativeEvolvedInv.payload_max6_at
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (h : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (T : U64) (aged : s.host.has_pmtu6 = true → q.aged = T.val)
    (d : U128) (src : List UInt8) (tos : Nat) :
    ∃ r : U32, Host.payload_max6 (ipMem R MB) { s.host with now := T } d = ok r ∧
      r.val + 40 = min 65575 (min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
        (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) ⟨true, src, natBytes 16 d.val, tos⟩)) :=
  ip_payload_max6_of_readback (nativeConfigOk_mtu4_ge_68 h.cfgOk).1 h.pmax h.pmtu T aged d src tos

/-- Under `Last6Fresh r6 s`, any cached `s.host.last6` entry matches live
`ConfiguredHop6` at `s.host.now`. -/
theorem IpConfiguredRouteCache.last6_hop_at_now
    {c : Config} {e6 : List Cidr6} {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB}
    (hc : IpConfiguredRouteCache c e6 r4 r6 s)
    (hRoutes6 : liveRoutes6 s = r6)
    (hFresh : Last6Fresh r6 s)
    {src dst nh : U128} (hHit : s.host.last6 = (src, dst, some nh)) :
    e6.any (fun e => decide (e.address = src)) = true ∧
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
    have hTake : s.host.routes6.to_slice.val.take s.host.routes6_len.val = r6 := by
      simpa only [Array.val_to_slice, liveRoutes6] using hRoutes6
    have hSel := selectRoute6_longest_prefix s.host.routes6.to_slice s.host.routes6_len dst t₀
    rw [hTake] at hSel
    exact ⟨selectRoute6 r6 dst t₀,
      longestPrefixRoute6_before_deadline r6 dst t₀ s.host.now s.host.last6_until
        ht₀ hlt hsafe ((selectRoute6 r6 dst t₀).map (fun x : U128 => x.bv)) hSel,
      hhop.symm⟩

/-- Monotonic `Host.set_now` preserves `IpNativeEvolvedInv` and establishes
`Last6Fresh r6` unconditionally across `68..65535`. -/
theorem IpNativeEvolvedInv.set_now_monotone
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (h : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (now : U64) (hMono : s.host.now.val ≤ Machines.callTime now) :
    ∃ h',
      Host.set_now (ipMem R MB) s.host (callNow now) = ok h' ∧
      h'.now = callNow now ∧
      h'.now.val = Machines.callTime now ∧
      Last6Fresh r6 { s with host := h' } ∧
      IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } q := by
  have hcall_eq : callNow (callNow now) = callNow now := by
    apply UScalar.eq_of_val_eq
    simp only [callNow_val, min_assoc, min_self]
  have hcall_val : (callNow now).val = Machines.callTime now := callNow_val now
  have hcall_lt : (callNow now).val < U64.max := by
    rw [hcall_val]; unfold Machines.callTime; have : 0 < U64.max := by rw [U64.max_eq]; omega
    omega
  have hle : s.host.now.val ≤ (callNow now).val := by rw [hcall_val]; exact hMono
  let h' := { s.host with
    now := callNow now
    last4 := if s.host.last4_until ≤ callNow now then (0#u32, none) else s.host.last4
    last4_until := if s.host.last4_until ≤ callNow now then core.num.U64.MAX else s.host.last4_until
    last6 := if s.host.last6_until ≤ callNow now then (0#u128, 0#u128, none) else s.host.last6
    last6_until := if s.host.last6_until ≤ callNow now then core.num.U64.MAX else s.host.last6_until }
  have hset : Host.set_now (ipMem R MB) s.host (callNow now) = ok h' := by
    rw [set_now_route_cache_eq, hcall_eq]
  have hfresh : Last6Fresh r6 { s with host := h' } := by
    intro _ hne
    by_cases hdue : s.host.last6_until ≤ callNow now
    · simp only [h', hdue, ↓reduceIte] at hne
      exact (hne rfl).elim
    · simp only [h', hdue, ↓reduceIte]
      have : ¬ s.host.last6_until.val ≤ (callNow now).val := hdue
      omega
  refine ⟨h', hset, rfl, hcall_val, hfresh, {
    h with
    pmax := h.pmax.frame rfl rfl rfl
    last4 := fun d nh hl => by
      by_cases hdue : s.host.last4_until ≤ callNow now
      · simp only [h', hdue, ↓reduceIte] at hl; cases hl
      · simp only [h', hdue, ↓reduceIte] at hl; exact h.last4 d nh hl
    last4Redir := fun hsetr => by
      by_cases hdue : s.host.last4_until ≤ callNow now
      · simp only [h', hdue, ↓reduceIte]
      · simp only [h', hdue, ↓reduceIte]; exact h.last4Redir hsetr
    routeCache := {
      last4_empty := fun hne => by
        by_cases hdue : s.host.last4_until ≤ callNow now
        · simp only [h', hdue, ↓reduceIte]
        · simp only [h', hdue, ↓reduceIte]; exact h.routeCache.last4_empty hne
      last6_valid := fun src dst nh hl => by
        by_cases hdue : s.host.last6_until ≤ callNow now
        · simp only [h', hdue, ↓reduceIte] at hl; cases hl
        · simp only [h', hdue, ↓reduceIte] at hl ⊢
          obtain ⟨hHeld, t₀, ht₀, hhop, hlim⟩ := h.routeCache.last6_valid src dst nh hl
          exact ⟨hHeld, t₀, ht₀.trans hle, hhop, hlim⟩ }
    limitLeNow := h.limitLeNow.trans hle
    nowBelowMax := hcall_lt
    ident4Clock := h.ident4Clock.advance hle
    ident4Deadline := h.ident4Deadline.trans (Nat.add_le_add_right hle _)
    sent4Ids := h.sent4Ids.advance hle
    agedLe := h.agedLe.trans hle }⟩

/-- Unconditional post-`prepare` finite-wake theorem: whenever `s.host` has a
retry armed past `max (callTime now) s.host.now.val` (from `header_spec_later`),
any `Ip.prepare s now = ok (none, s3)` preserves finite wake `w ≠ U64.max`
across the entire `68..65535` range and arbitrary live static routes `r4`/`r6`. -/
theorem ipNative_prepare_none_wake_finite_of_armed
    {s s3 : StackDriven.IpState R MB} {now : U64}
    (hNowLt : s.host.now.val < U64.max)
    (hArmed : IpEffect.RetryArmed s.host (max (Machines.callTime now) s.host.now.val))
    (hPrep : (ipLayer R MB).prepare s now = ok (none, s3)) :
    ∃ w, (ipLayer R MB).wake s3 = ok w ∧ w.val ≠ U64.max := by
  have hCallVal : (Machines.callNow now).val = Machines.callTime now := Machines.callNow_val now
  have hCallLt : (Machines.callNow now).val < U64.max := by
    rw [hCallVal]; unfold Machines.callTime; omega
  have hCallIdemp : Machines.callNow (Machines.callNow now) = Machines.callNow now := by
    apply UScalar.eq_of_val_eq; simp only [Machines.callNow_val, min_assoc, min_self]
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare (ipMem R MB) s now =
    ok (none, s3) at hPrep
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare at hPrep
  rw [Machines.call_time_eq, bind_ok] at hPrep
  obtain ⟨ww1, hStage1, hPrep⟩ := Library.bind_ok_inv hPrep
  obtain ⟨ww1', hWWPost⟩ :=
    IpLayerExpire.prepare_want_wake_spec s.host.want_wake (Machines.callNow now) s.host.now
  cases Library.ok_inj (hWWPost.run.symm.trans hStage1)
  simp only [lift, bind_ok] at hPrep
  obtain ⟨h0, hStage2, hPrep⟩ := Library.bind_ok_inv hPrep
  have h0Fields : h0.want_wake = ww1 ∧ h0.ident4_wake = s.host.ident4_wake ∧
      h0.now.val ≤ max (Machines.callNow now).val s.host.now.val ∧ h0.now.val < U64.max := by
    by_cases hRoutes : ((s.host.routes4_len ||| s.host.routes6_len) != 0#usize) = true
    · simp only [hRoutes, ↓reduceIte] at hStage2
      obtain ⟨hNow0, -, -, hWW0, hId0, -⟩ := host_set_now_fixed hStage2
      exact ⟨hWW0, hId0, by rw [hNow0]; exact Nat.le_max_left _ _, by rw [hNow0]; exact hCallLt⟩
    · simp only [hRoutes, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hStage2
      subst hStage2
      exact ⟨rfl, rfl, Nat.le_max_right _ _, hNowLt⟩
  obtain ⟨h0WW, h0Id, h0NowLe, h0NowLt⟩ := h0Fields
  obtain ⟨h0pTuple, hStage3, hPrep⟩ := Library.bind_ok_inv hPrep
  let h0p : Host (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
      (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
      (Array reasm.Slot 4#usize) (Array U8 R)
      (Array icmp.Message 4#usize) (Array U8 MB)
      (Array PathMtu4 61#usize) (Array Pmtu6 61#usize) :=
    { config := h0pTuple.1, v4 := h0pTuple.2.1, v4_len := h0pTuple.2.2.1,
      v6 := h0pTuple.2.2.2.1, v6_len := h0pTuple.2.2.2.2.1,
      last4 := h0pTuple.2.2.2.2.2.1, last6 := h0pTuple.2.2.2.2.2.2.1,
      limit := h0pTuple.2.2.2.2.2.2.2.1, limit4 := h0pTuple.2.2.2.2.2.2.2.2.1,
      icmp := h0pTuple.2.2.2.2.2.2.2.2.2.1, payload_max := h0pTuple.2.2.2.2.2.2.2.2.2.2.1,
      routes4_len := h0pTuple.2.2.2.2.2.2.2.2.2.2.2.1,
      routes6_len := h0pTuple.2.2.2.2.2.2.2.2.2.2.2.2.1,
      now := h0pTuple.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      last4_until := h0pTuple.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      last6_until := h0pTuple.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      routes4 := h0pTuple.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      routes6 := h0pTuple.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      want_wake := h0pTuple.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      redirect4_src := h0pTuple.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      redirect4_dst := h0pTuple.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      redirect4_tos := h0pTuple.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      redirect4_set := h0pTuple.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      redirect4_gw := h0pTuple.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      groups4_len := h0pTuple.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      groups6_len := h0pTuple.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      groups4 := h0pTuple.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      groups6 := h0pTuple.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      pmtu6 := h0pTuple.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      path_mtu_entries := h0pTuple.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      has_pmtu4 := h0pTuple.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      has_pmtu6 := h0pTuple.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      ident4 := h0pTuple.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      ident4_wake := h0pTuple.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      link_mtu6 := h0pTuple.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      six := h0pTuple.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      acquiring4 := h0pTuple.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      pmtu4 := h0pTuple.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      address_limits := h0pTuple.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      route_limits := h0pTuple.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 }
  have h0pFields : h0p.want_wake = ww1 ∧ h0p.now.val < U64.max ∧
      (max (Machines.callNow now).val s.host.now.val < s.host.ident4_wake.val →
        h0p.ident4_wake = s.host.ident4_wake) := by
    have hTickFields : ∀ {t1 h1}, Host.tick (ipMem R MB) h0 (Machines.callNow now) = ok (t1, h1) →
        h1.want_wake = ww1 ∧ h1.now.val < U64.max := by
      intro t1 h1 hTick
      unfold Host.tick at hTick
      rw [Machines.call_time_eq, hCallIdemp, bind_ok] at hTick
      by_cases hGt : Machines.callNow now > h0.now
      · simp only [hGt, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hTick
        cases hTick.2; exact ⟨h0WW, hCallLt⟩
      · simp only [hGt, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hTick
        cases hTick.2; exact ⟨h0WW, h0NowLt⟩
    by_cases hNz : (h0.ident4_wake != 0#u64) = true
    · simp only [hNz, ↓reduceIte] at hStage3
      by_cases hLe1 : h0.ident4_wake ≤ Machines.callNow now
      · simp only [hLe1, ↓reduceIte] at hStage3
        obtain ⟨⟨t1, h1⟩, hTick, hOk⟩ := Library.bind_ok_inv hStage3
        cases Library.ok_inj hOk
        obtain ⟨h1WW, h1NowLt⟩ := hTickFields hTick
        exact ⟨h1WW, h1NowLt, fun hGt => by
          have : h0.ident4_wake.val ≤ (Machines.callNow now).val := hLe1
          rw [h0Id] at this; omega⟩
      · simp only [hLe1, ↓reduceIte] at hStage3
        by_cases hLe2 : h0.ident4_wake ≤ h0.now
        · simp only [hLe2, ↓reduceIte] at hStage3
          obtain ⟨⟨t1, h1⟩, hTick, hOk⟩ := Library.bind_ok_inv hStage3
          cases Library.ok_inj hOk
          obtain ⟨h1WW, h1NowLt⟩ := hTickFields hTick
          exact ⟨h1WW, h1NowLt, fun hGt => by
            have : h0.ident4_wake.val ≤ h0.now.val := hLe2
            rw [h0Id] at this; omega⟩
        · simp only [hLe2, ↓reduceIte, ok.injEq] at hStage3
          cases hStage3
          exact ⟨h0WW, h0NowLt, fun _ => h0Id⟩
    · simp only [hNz, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hStage3
      cases hStage3
      exact ⟨h0WW, h0NowLt, fun _ => h0Id⟩
  obtain ⟨h0pWW, h0pNowLt, h0pId⟩ := h0pFields
  obtain ⟨h1, hStage4, hPrep⟩ := Library.bind_ok_inv hPrep
  have h1Post := path_mtu_clock_fixed (h := h0p) hStage4
  have h1WW : h1.want_wake = ww1 := by rw [h1Post.1]; exact h0pWW
  have h1Id : h1.ident4_wake = h0p.ident4_wake := by rw [h1Post.1]
  have h1NowLt : h1.now.val < U64.max := by
    have := h1Post.2.2.1; omega
  obtain ⟨h2, hStage5, hPrep⟩ := Library.bind_ok_inv hPrep
  have h2Fields : h2.want_wake = ww1 ∧ h2.ident4_wake = h0p.ident4_wake ∧ h2.now.val < U64.max := by
    by_cases hIcmp : (h1.icmp.len != 0#usize) = true
    · simp only [hIcmp, ↓reduceIte] at hStage5
      obtain ⟨h2Eq, -, -, h2Lt, -⟩ := host_settle_owed_post h1NowLt hStage5
      exact ⟨by rw [h2Eq]; exact h1WW, by rw [h2Eq]; exact h1Id, h2Lt⟩
    · simp only [hIcmp, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hStage5
      subst hStage5
      exact ⟨h1WW, h1Id, h1NowLt⟩
  obtain ⟨h2WW, h2Id, h2NowLt⟩ := h2Fields
  obtain ⟨self1, hStage6, hPrep⟩ := Library.bind_ok_inv hPrep
  have hSelf1Fields : self1.host.want_wake = ww1 ∧ self1.host.ident4_wake = h0p.ident4_wake := by
    by_cases hEar : (s.reasm.earliest != core.num.U64.MAX) = true
    · simp only [hEar, ↓reduceIte] at hStage6
      obtain ⟨eff, hEff, hStage6⟩ := Library.bind_ok_inv hStage6
      have hEffLt : eff.val < U64.max := by
        by_cases hGt : Machines.callNow now > h2.now
        · simp only [hGt, ↓reduceIte, ok.injEq] at hEff; subst hEff; exact hCallLt
        · simp only [hGt, ↓reduceIte, ok.injEq] at hEff; subst hEff; exact h2NowLt
      obtain ⟨i20, _, hStage6⟩ := Library.bind_ok_inv hStage6
      by_cases hDue : i20 ≤ eff
      · simp only [hDue, ↓reduceIte] at hStage6
        have hExpFrame := (ip_expire_post (entries := s.host.pmtu6.to_slice) hEffLt hStage6).1
        exact ⟨hExpFrame.want_wake.trans h2WW, hExpFrame.ident4_wake.trans h2Id⟩
      · simp only [hDue, ↓reduceIte, ok.injEq] at hStage6
        subst hStage6; exact ⟨h2WW, h2Id⟩
    · simp only [hEar, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hStage6
      subst hStage6; exact ⟨h2WW, h2Id⟩
  have hTail : s3 = self1 ∧ ∃ front, icmp.Icmp.front (ipMem R MB) s3.host.icmp = ok front := by
    obtain ⟨o, hFront, hPrep⟩ := Library.bind_ok_inv hPrep
    cases o with
    | none =>
      cases (Prod.mk.inj (Library.ok_inj hPrep)).2
      exact ⟨rfl, none, hFront⟩
    | some unit =>
      cases hRetry : self1.retry with
      | none =>
        rw [hRetry] at hPrep
        by_cases hDef : self1.deferred_at = core.cmp.impls.OrdU64.max (Machines.callNow now) self1.host.now
        · simp only [hDef, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hPrep
          cases hPrep.2; exact ⟨rfl, some unit, hFront⟩
        · simp only [hDef, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hPrep; cases hPrep.1
      | some p5 =>
        rcases p5 with ⟨hop, retryKind⟩
        rw [hRetry] at hPrep
        obtain ⟨b3, _, hPrep⟩ := Library.bind_ok_inv hPrep
        cases b3 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hPrep
          obtain ⟨_, _, hPrep⟩ := Library.bind_ok_inv hPrep
          cases (Prod.mk.inj (Library.ok_inj hPrep)).1
        | true =>
          simp only [↓reduceIte] at hPrep
          cases retryKind with
          | OnLowerProgress =>
            cases (Prod.mk.inj (Library.ok_inj hPrep)).2; exact ⟨rfl, some unit, hFront⟩
          | At due =>
            by_cases hGe : core.cmp.impls.OrdU64.max (Machines.callNow now) self1.host.now ≥ due
            · simp only [hGe, ↓reduceIte] at hPrep
              obtain ⟨_, _, hPrep⟩ := Library.bind_ok_inv hPrep
              cases (Prod.mk.inj (Library.ok_inj hPrep)).1
            · simp only [hGe, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hPrep
              cases hPrep.2; exact ⟨rfl, some unit, hFront⟩
  obtain ⟨rfl, hFront⟩ := hTail
  refine IpEffect.ip_wake_finite_when_armed (ipMem R MB) s3 hFront (eff := 0) ?_
  rcases hArmed with hTimer | hIdArm
  · have hNeMax : ww1 ≠ core.num.U64.MAX := by
      apply hWWPost.ne_max
      rw [hCallVal]; exact hTimer
    have hPos : 0 < ww1.val := by
      by_contra hLe
      exact hWWPost.ne_zero (UScalar.eq_of_val_eq (by change ww1.val = 0; omega))
    exact Or.inl (Or.inr ⟨by rw [hSelf1Fields.1]; exact hNeMax, by rw [hSelf1Fields.1]; exact hPos⟩)
  · have hIdEq : s3.host.ident4_wake = s.host.ident4_wake := by
      rw [hSelf1Fields.2]; exact h0pId (by rw [hCallVal]; exact hIdArm)
    exact Or.inr (by rw [hIdEq]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) hIdArm)

/-- Exact `Sending.Later` clause of `IpNativeAdmittedOperations.header` on
`IpNativeEvolvedInv`, unconditional across the entire `68..65535` range and
arbitrary live static routes `r4`/`r6`. -/
theorem ipNativeEvolvedInv_header_later_clause
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State} {rq : IpSend U32 Unit}
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (hLater : Host.header_for (ipMem R MB) s.host rq = ok .Later) :
    let m := ipTakes R MB
    ∀ (now : U64) s'', m.LayerInst.want s now rq = ok s'' →
      ((∃ s₀, m.LayerInst.prepare s₀ now = ok (none, s)) ∨
        ∃ waiting, m.LayerInst.header s'' rq = ok (.Later, waiting)) →
      Busy m s'' now ∧ ∀ s3, m.LayerInst.prepare s'' now = ok (none, s3) →
        ∃ w, m.LayerInst.wake s3 = ok w ∧ w.val ≠ U64.max := by
  intro m now s'' hWant _
  have hWantLayer : (ipLayer R MB).want s now rq = ok s'' := hWant
  obtain ⟨hArmed, w0, hWake0, hw0Ne⟩ :=
    header_spec_later (ipMem R MB) s rq hLater hinv.owed now s'' hWantLayer
  obtain ⟨s'', hWantSpec, hShape⟩ :=
    ip_want_of_header now rq hinv.cfgEq hinv.nowBelowMax hinv.ident4Clock hinv.ident4Deadline
      hinv.pmtu4 ⟨.Later, hLater⟩
  cases Library.ok_inj (hWantSpec.symm.trans hWant)
  have hNowEq : s''.host.now = s.host.now := by
    rcases hShape with rfl | ⟨_, _, _, rfl⟩ <;> rfl
  refine ⟨Or.inl ⟨w0, hWake0, hw0Ne⟩, fun s3 hPrep => ?_⟩
  exact ipNative_prepare_none_wake_finite_of_armed (by rw [hNowEq]; exact hinv.nowBelowMax)
    (by rw [hNowEq]; simpa [Machines.callTime] using hArmed) hPrep

/-- State-level `header` / `wrap` / `headerRefusal` / `Later` / `Never`
specification on `IpNativeEvolvedInv` across the entire `68..65535` device MTU
range and arbitrary live static routes `r4`/`r6`. -/
structure IpNativeHeaderPost
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6)
    (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State)
    (rq : IpSend U32 Unit)
    (o : layer.Sending (Frame U32) fictionet_interface_datagrams.SendRefusal) : Prop where
  header_eq : Host.header_for (ipMem R MB) s.host rq = ok o
  layer_header_eq : (ipLayer R MB).header s rq = ok (o, s)
  now : ∀ hd, o = .Now hd →
    hd.len.val ≤ c.mtu.val ∧ hd.len.val ≤ RfcFormIpReading.ipMaxPacketLen ∧
    hd.least.val = 0 ∧ hd.requested.bytes.val = hd.len.val + rq.payload.val ∧
    hd.requested.tos = rq.tos ∧
    (match rq.destination with
     | .V4 da =>
       ∃ sa nh, rq.source = .V4 sa ∧ hd.len = 20#usize ∧
         hd.requested.next_hop = .V4 (core.num.U32.to_be_bytes nh) ∧
         ConfiguredHop4 c e4 r4 (redirOf s.host) s.host.now
           (core.num.U32.from_be_bytes sa) (core.num.U32.from_be_bytes da) rq.tos (some nh)
     | .V6 da =>
       ∃ sa nh, rq.source = .V6 sa ∧ hd.len = 40#usize ∧
         hd.requested.next_hop = .V6 (core.num.U128.to_be_bytes nh) ∧
         ConfiguredHop6 c e6 r6 s.host.now (core.num.U128.from_be_bytes da) (some nh)) ∧
    (∀ (now : U64) (out : Slice U8),
      (match rq.destination with
       | .V4 _ => True
       | .V6 _ => r6 ≠ [] → s.host.now.val ≤ Machines.callTime now) →
      out.length = hd.len.val + rq.payload.val →
      ∃ s' out' q',
        (ipLayer R MB).wrap s now rq out = ok (s', out') ∧
        out'.length = out.length ∧
        out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
        s'.host.now.val = max (Machines.callTime now) s.host.now.val ∧
        s'.host.icmp.count = s.host.icmp.count ∧
        s'.reasm = s.reasm ∧ q'.reasm = q.reasm ∧ q'.owed = q.owed ∧
        (match rq.destination with
         | .V4 _ =>
           ∃ dg, ∃ floorHeld : Bool,
             Ipv4Built (hostOf c e4 e6 g4 g6) 0 (sendOf rq (wire (out.val.drop 20))) dg (floorHeld := floorHeld) ∧
             Ipv4Encodes dg (wire out'.val) ∧
             dg.header.totalLength.toNat = out'.length ∧
             Ipv4IdentificationUnique (hostOf c e4 e6 g4 g6).mdl q'.sent4 ∧
             q'.sent4 = q.sent4 ++ [(s'.host.now.val, dg)]
         | .V6 da =>
           ∃ sa, rq.source = .V6 sa ∧
             Ipv6Built (hostOf c e4 e6 g4 g6) (sendOf rq (wire (out.val.drop 40)))
               ⟨addrOf hd.requested.next_hop, wire out'.val, rq.tos.val⟩ ∧
             out'.length ≤ min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
               (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6))
                 ⟨true, wire sa.val, natBytes 16 (core.num.U128.from_be_bytes da).val, rq.tos.val⟩) ∧
             Last6Fresh r6 s' ∧
             q'.sent6 = q.sent6 ++ [(source6 (wire out'.val), destination6 (wire out'.val))]) ∧
        IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s' q') ∧
    (∀ (f : fictionet_interface_datagrams.SendRefusal) (selected : Bool),
      ∃ g, Machines.Calls.headerRefusal (ipLayer R MB) s hd.len selected f = ok g ∧
        sendRefusalOf g = sendRefusalOf f)
  later : o = .Later →
    let m := ipTakes R MB
    ∀ (now : U64) s'', m.LayerInst.want s now rq = ok s'' →
      ((∃ s₀, m.LayerInst.prepare s₀ now = ok (none, s)) ∨
        ∃ waiting, m.LayerInst.header s'' rq = ok (.Later, waiting)) →
      Busy m s'' now ∧ ∀ s3, m.LayerInst.prepare s'' now = ok (none, s3) →
        ∃ w, m.LayerInst.wake s3 = ok w ∧ w.val ≠ U64.max
  never : ∀ f, o = .Never f → ConfiguredHeaderRefusal c e4 e6 r4 r6 g4 g6 s q rq f

/-- Exact `Whole.Step` header/wrap/refusal/Later/Never specification on
`IpNativeEvolvedInv` across the full `68..65535` link MTU range when the
request's address family has no active static routes. -/
structure IpNativeHeaderRfcPost
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6)
    (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State)
    (rq : IpSend U32 Unit)
    (o : layer.Sending (Frame U32) fictionet_interface_datagrams.SendRefusal) : Prop where
  header_eq : Host.header_for (ipMem R MB) s.host rq = ok o
  now : ∀ hd, o = .Now hd →
    hd.len.val ≤ c.mtu.val ∧ hd.least.val = 0 ∧ hd.requested.bytes.val = hd.len.val + rq.payload.val ∧
    (∀ (now : U64) (t : Nat) (out : Slice U8),
      t = max (Machines.callTime now) s.host.now.val →
      out.length = hd.requested.bytes.val →
      ∃ s' out' e q',
        (ipLayer R MB).wrap s now rq out = ok (s', out') ∧
        out'.length = out.length ∧
        out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
        Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q e q' ∧ ¬ e.Reconfig ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).below e = [] ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).above e =
          [.send (sendOf rq (wire (out.val.drop hd.len.val)))] ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up e = [] ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).down e =
          [.frame ⟨addrOf hd.requested.next_hop, wire out'.val, hd.requested.tos.val⟩] ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time e = some t ∧
        s'.host.now.val = t ∧
        q'.reasm = q.reasm ∧ q'.aged = q.aged ∧
        IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s' q') ∧
    (∀ (_t : Nat) (why : fictionet_interface_datagrams.SendRefusal),
      ∃ e, Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q e q ∧ ¬ e.Reconfig ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).below e = [.unsent (sendRefusalOf why)] ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).above e =
          [.request (RfcFormIpReading.ipRequestOf rq)] ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up e = [.refused (sendRefusalOf why)] ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).down e =
          [.request (addrOf hd.requested.next_hop) hd.requested.bytes.val hd.requested.tos.val] ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time e = none)
  later : o = .Later →
    let m := ipTakes R MB
    ∀ (now : U64) s'', m.LayerInst.want s now rq = ok s'' →
      ((∃ s₀, m.LayerInst.prepare s₀ now = ok (none, s)) ∨
        ∃ waiting, m.LayerInst.header s'' rq = ok (.Later, waiting)) →
      Busy m s'' now ∧ ∀ s3, m.LayerInst.prepare s'' now = ok (none, s3) →
        ∃ w, m.LayerInst.wake s3 = ok w ∧ w.val ≠ U64.max
  never : ∀ f, o = .Never f → ∀ (_t : Nat),
    ∃ e, Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q e q ∧ ¬ e.Reconfig ∧
      (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).below e = [] ∧
      (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).above e =
        [.request (RfcFormIpReading.ipRequestOf rq)] ∧
      (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up e = [.refused (sendRefusalOf f)] ∧
      (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).down e = [] ∧
      (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time e = none

end NativeHeaderBase

#print axioms ipv4_built_of_write_ge_68
#print axioms IpNativeEvolvedInv.routes4_empty_iff
#print axioms IpNativeEvolvedInv.routes6_empty_iff
#print axioms IpNativeEvolvedInv.next_hop4_lookup
#print axioms IpNativeEvolvedInv.next_hop6_lookup
#print axioms IpNativeEvolvedInv.payload_max6_at
#print axioms IpConfiguredRouteCache.last6_hop_at_now
#print axioms IpNativeEvolvedInv.set_now_monotone
#print axioms ipNative_prepare_none_wake_finite_of_armed
#print axioms ipNativeEvolvedInv_header_later_clause

end StackGlue.Poll
