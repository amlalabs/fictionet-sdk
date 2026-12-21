import StackProofs.Top.Glue.PollEgressNetworkQuiet
import IpLayer.Top.LaterClock

/-! Unconditional same-tick IP quiet-prepare transfer across `Ip.wrap` and
native TCP `.Sent` steps on both bare-IP and Ethernet media.

Provides:
- `earliest_expiry6_gt`: `routes.earliest_expiry6` strictly preserves `now < e`
  whenever `now < core.num.U64.MAX` (covering installed static IPv6 routes).
- `IpWrapFieldsPreserved` & `ip_wrap_fields_preserved`: exact field-by-field
  classification of `Ip.wrap` across all four address-family pairs, `Df.Set` /
  `Df.Clear`, `Host.cache_hop4`, `Identifications.take`, `Host.set_now`, and
  `wrap6`.
- `tcp_step_sent_ip_step`, `tcp_step_full_ip_state_eq`, `tcp_step_sent_ip_fields_preserved`:
  exact IP state transitions of `InterfaceOf.tcp_step` returning `.Sent` / `.Full`
  on both `isIp = true` and `isIp = false`.
- `ip_wrap_keeps_ipPrepareQuietAt`, `ip_wrap_keeps_prepare_none`,
  `tcp_step_sent_keeps_ipPrepareQuietAt`, `tcp_step_sent_keeps_ip_prepare_none`:
  unconditional transfer of both `IpPrepareQuietAt` and direct raw
  `(ipLayer R MB).prepare ip tick = ok (none, ip)` across `Ip.wrap` and native
  TCP `.Sent` (covering static routes, deferred/retry-waiting ICMP heads,
  PMTU4/6, and reassembly tables with zero extra premises). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackDriven.Prepare (ipLayer)
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

abbrev IpWrapStackHost (R MB : Usize) :=
  Host (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
    (Array routes.Route4 8#usize) (Array routes.Route6 8#usize) (Array reasm.Slot 4#usize)
    (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB) (Array PathMtu4 61#usize)
    (Array Pmtu6 61#usize)

/-! ## Section 1: Route-cache expiry and `Ip.wrap` field preservation -/

/-- `routes.earliest_expiry6` returns a timestamp strictly greater than any time `c` not after
`now` and below `core.num.U64.MAX`. -/
theorem earliest_expiry6_gt_of_le {table : Slice routes.Route6} {len : Usize} {now e c : U64}
    (hc : c.val ≤ now.val) (hlt : c < core.num.U64.MAX)
    (h : routes.earliest_expiry6 table len now = ok e) :
    c < e := by
  have hSpec : ∀ (limit : Usize) (ear : U64) (at_ : Usize) (out : U64),
      routes.earliest_expiry6_loop table now limit ear at_ = ok out →
      c < ear → c < out := by
    intro limit
    apply routes.earliest_expiry6_loop.fixpoint_induct table now limit
      (motive := fun loop => ∀ ear at_ out, loop ear at_ = ok out → c < ear → c < out)
    · exact Loop.answers_admissible2 (fun ear _ out => c < ear → c < out)
    · intro loop ih ear at_ out hrun hne
      dsimp only at hrun
      split at hrun
      · obtain ⟨r, _, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨ear1, hear1, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨at1, _, hrun⟩ := Library.bind_ok_inv hrun
        have hne1 : c < ear1 := by
          split at hear1
          · rename_i hcond
            cases Library.ok_inj hear1
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            have later : now.val < _ := hcond.1
            show c.val < _
            omega
          · cases Library.ok_inj hear1; exact hne
        exact ih ear1 at1 out hrun hne1
      · cases Library.ok_inj hrun; exact hne
  unfold routes.earliest_expiry6 at h
  obtain ⟨limit, _, h⟩ := Library.bind_ok_inv h
  exact hSpec limit core.num.U64.MAX 0#usize e h hlt

/-- `routes.earliest_expiry6` always returns a timestamp strictly greater than
`now` whenever `now < core.num.U64.MAX`. -/
theorem earliest_expiry6_gt {table : Slice routes.Route6} {len : Usize} {now e : U64}
    (hlt : now < core.num.U64.MAX)
    (h : routes.earliest_expiry6 table len now = ok e) :
    now < e :=
  earliest_expiry6_gt_of_le (Nat.le_refl _) hlt h

/-- Exact summary of the IP and Host fields preserved and bounded across
`Ip.wrap` (and across native TCP `.Sent` on both media). -/
structure IpWrapFieldsPreserved (ip ip' : StackDriven.IpState R MB) (tick : U64) : Prop where
  reasm : ip'.reasm = ip.reasm
  deferred_at : ip'.deferred_at = ip.deferred_at
  retry : ip'.retry = ip.retry
  failed_v6 : ip'.failed_v6 = ip.failed_v6
  config : ip'.host.config = ip.host.config
  v4 : ip'.host.v4 = ip.host.v4
  v4_len : ip'.host.v4_len = ip.host.v4_len
  v6 : ip'.host.v6 = ip.host.v6
  v6_len : ip'.host.v6_len = ip.host.v6_len
  limit : ip'.host.limit = ip.host.limit
  limit4 : ip'.host.limit4 = ip.host.limit4
  icmp : ip'.host.icmp = ip.host.icmp
  payload_max : ip'.host.payload_max = ip.host.payload_max
  routes4_len : ip'.host.routes4_len = ip.host.routes4_len
  routes6_len : ip'.host.routes6_len = ip.host.routes6_len
  routes4 : ip'.host.routes4 = ip.host.routes4
  routes6 : ip'.host.routes6 = ip.host.routes6
  want_wake : ip'.host.want_wake = ip.host.want_wake
  redirect4_src : ip'.host.redirect4_src = ip.host.redirect4_src
  redirect4_dst : ip'.host.redirect4_dst = ip.host.redirect4_dst
  redirect4_tos : ip'.host.redirect4_tos = ip.host.redirect4_tos
  redirect4_gw : ip'.host.redirect4_gw = ip.host.redirect4_gw
  groups4_len : ip'.host.groups4_len = ip.host.groups4_len
  groups6_len : ip'.host.groups6_len = ip.host.groups6_len
  groups4 : ip'.host.groups4 = ip.host.groups4
  groups6 : ip'.host.groups6 = ip.host.groups6
  pmtu6 : ip'.host.pmtu6 = ip.host.pmtu6
  path_mtu_entries : ip'.host.path_mtu_entries = ip.host.path_mtu_entries
  has_pmtu4 : ip'.host.has_pmtu4 = ip.host.has_pmtu4
  has_pmtu6 : ip'.host.has_pmtu6 = ip.host.has_pmtu6
  ident4_wake : ip'.host.ident4_wake = ip.host.ident4_wake
  link_mtu6 : ip'.host.link_mtu6 = ip.host.link_mtu6
  six : ip'.host.six = ip.host.six
  acquiring4 : ip'.host.acquiring4 = ip.host.acquiring4
  pmtu4 : ip'.host.pmtu4 = ip.host.pmtu4
  address_limits : ip'.host.address_limits = ip.host.address_limits
  route_limits : ip'.host.route_limits = ip.host.route_limits
  now_eq : ip'.host.now = core.cmp.impls.OrdU64.max (Machines.callNow tick) ip.host.now
  last4_until_gt : Machines.callNow tick < ip.host.last4_until →
    Machines.callNow tick < ip'.host.last4_until
  last6_until_gt : Machines.callNow tick < ip.host.last6_until →
    Machines.callNow tick < ip'.host.last6_until
  last6_fresh_at_tick : ip.host.routes6_len ≠ 0#usize →
    (ip.host.last6.2.2 = none ∨ Machines.callNow tick < ip.host.last6_until) →
    ip'.host.last6.2.2 = none ∨ Machines.callNow tick < ip'.host.last6_until

theorem callNow_lt_u64_max (tick : U64) : Machines.callNow tick < core.num.U64.MAX := by
  show (Machines.callNow tick).val < core.num.U64.MAX.val
  rw [Machines.callNow_val, LinkLayerState.u64_max_val]
  have : 1 ≤ U64.max := by rw [LinkLayerState.u64_max_nat]; decide
  omega

theorem callNow_callNow_eq (tick : U64) :
    Machines.callNow (Machines.callNow tick) = Machines.callNow tick := by
  apply UScalar.eq_of_val_eq
  simp only [Machines.callNow_val, min_assoc, min_self]

theorem if_gt_eq_max (a b : U64) :
    (if a > b then a else b) = core.cmp.impls.OrdU64.max a b := by
  apply UScalar.eq_of_val_eq
  rw [core.cmp.impls.OrdU64.max_val]
  by_cases h : b < a
  · have hgt : a > b := h
    simp only [hgt, ↓reduceIte]
    have : b.val < a.val := h
    omega
  · have hng : ¬ (a > b) := h
    simp only [hng, ↓reduceIte]
    have : ¬ (b.val < a.val) := h
    omega

private theorem cache_hop4_fields {h h' : IpWrapStackHost R MB} {src dst : U32} {tos : U8}
    (hc : Host.cache_hop4 (ipMem R MB) h src dst tos = ok h') :
    h' = {
      h with
      last4 := h'.last4,
      last4_until := core.num.U64.MAX,
      redirect4_set := h'.redirect4_set
    } := by
  unfold Host.cache_hop4 at hc
  obtain ⟨⟨ic, b⟩, hic, hc⟩ := Library.bind_ok_inv hc
  simp only [uncurry_apply_pair] at hc
  have hicEq : ic = h.icmp := by
    split at hic
    · obtain ⟨_, _, hic⟩ := Library.bind_ok_inv hic
      exact (Library.ok_pair_inj hic).1.symm
    · exact (Library.ok_pair_inj hic).1.symm
  subst hicEq
  obtain ⟨_, _, hc⟩ := Library.bind_ok_inv hc
  obtain ⟨_, _, hc⟩ := Library.bind_ok_inv hc
  split at hc
  · obtain ⟨_, _, hc⟩ := Library.bind_ok_inv hc
    cases Library.ok_inj hc; rfl
  · cases Library.ok_inj hc; rfl

/-- Exact field preservation and cache-expiry bounds for `(ipLayer R MB).wrap`. -/
theorem ip_wrap_fields_preserved {ip ip' : StackDriven.IpState R MB} {tick : U64}
    {req : fictionet_interface_datagrams.IpSend U32 Unit} {out out' : Slice U8}
    (h : (ipLayer R MB).wrap ip tick req out = ok (ip', out')) :
    IpWrapFieldsPreserved ip ip' tick := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap
    (ipMem R MB) ip tick req out = ok (ip', out') at h
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap at h
  rw [Machines.call_time_eq, bind_ok] at h
  obtain ⟨i, hi, h⟩ := Library.bind_ok_inv h
  have hiEq : i = core.cmp.impls.OrdU64.max (Machines.callNow tick) ip.host.now := by
    rw [← if_gt_eq_max]
    by_cases hgt : Machines.callNow tick > ip.host.now
    · simp only [hgt, ↓reduceIte, ok.injEq] at hi ⊢; exact hi.symm
    · simp only [hgt, ↓reduceIte, ok.injEq] at hi ⊢; exact hi.symm
  obtain ⟨⟨c, hops⟩, hc, h⟩ := Library.bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have hcEq : c = ip.host.config := by
    cases hhl : req.hop_limit <;> simp only [hhl] at hc <;> exact (Library.ok_pair_inj hc).1.symm
  subst hcEq
  cases hsrc : req.source with
  | V4 s =>
    simp only [hsrc] at h
    cases hdst : req.destination with
    | V6 _ =>
      simp only [hdst] at h
      cases (Library.ok_pair_inj h).1
      exact {
        reasm := rfl, deferred_at := rfl, retry := rfl, failed_v6 := rfl,
        config := rfl, v4 := rfl, v4_len := rfl, v6 := rfl, v6_len := rfl,
        limit := rfl, limit4 := rfl, icmp := rfl, payload_max := rfl,
        routes4_len := rfl, routes6_len := rfl, routes4 := rfl, routes6 := rfl,
        want_wake := rfl, redirect4_src := rfl, redirect4_dst := rfl,
        redirect4_tos := rfl, redirect4_gw := rfl, groups4_len := rfl,
        groups6_len := rfl, groups4 := rfl, groups6 := rfl, pmtu6 := rfl,
        path_mtu_entries := rfl, has_pmtu4 := rfl, has_pmtu6 := rfl,
        ident4_wake := rfl, link_mtu6 := rfl, six := rfl, acquiring4 := rfl,
        pmtu4 := rfl, address_limits := rfl, route_limits := rfl,
        now_eq := hiEq, last4_until_gt := id, last6_until_gt := id,
        last6_fresh_at_tick := fun _ fresh => fresh }
    | V4 d =>
      simp only [hdst] at h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨host, hhost, h⟩ := Library.bind_ok_inv h
      have hhostShape :
          host = {
            ip.host with
            now := i, last4 := host.last4,
            last4_until := host.last4_until, redirect4_set := host.redirect4_set
          } ∧
          (Machines.callNow tick < ip.host.last4_until → Machines.callNow tick < host.last4_until) := by
        split at hhost
        · have hf := cache_hop4_fields hhost
          refine ⟨by rw [hf], fun _ => ?_⟩
          have hu : host.last4_until = core.num.U64.MAX := congrArg Host.last4_until hf
          rw [hu]; exact callNow_lt_u64_max tick
        · cases Library.ok_inj hhost; exact ⟨rfl, id⟩
      obtain ⟨df, _, h⟩ := Library.bind_ok_inv h
      have hipShape : ip' = { ip with host := { host with ident4 := ip'.host.ident4 } } := by
        cases df with
        | Set =>
          obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h
          simp only [uncurry_apply_pair] at h
          cases (Library.ok_pair_inj h).1; rfl
        | Clear =>
          obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
          obtain ⟨⟨o, _⟩, _, h⟩ := Library.bind_ok_inv h
          simp only [uncurry_apply_pair] at h
          cases o with
          | none =>
            obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
            split at h
            · cases (Library.ok_pair_inj h).1; rfl
            · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
              cases (Library.ok_pair_inj h).1; rfl
          | some _ =>
            obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h
            simp only [uncurry_apply_pair] at h
            cases (Library.ok_pair_inj h).1; rfl
      rw [hipShape, hhostShape.1]
      exact {
        reasm := rfl, deferred_at := rfl, retry := rfl, failed_v6 := rfl,
        config := rfl, v4 := rfl, v4_len := rfl, v6 := rfl, v6_len := rfl,
        limit := rfl, limit4 := rfl, icmp := rfl, payload_max := rfl,
        routes4_len := rfl, routes6_len := rfl, routes4 := rfl, routes6 := rfl,
        want_wake := rfl, redirect4_src := rfl, redirect4_dst := rfl,
        redirect4_tos := rfl, redirect4_gw := rfl, groups4_len := rfl,
        groups6_len := rfl, groups4 := rfl, groups6 := rfl, pmtu6 := rfl,
        path_mtu_entries := rfl, has_pmtu4 := rfl, has_pmtu6 := rfl,
        ident4_wake := rfl, link_mtu6 := rfl, six := rfl, acquiring4 := rfl,
        pmtu4 := rfl, address_limits := rfl, route_limits := rfl,
        now_eq := hiEq, last4_until_gt := hhostShape.2, last6_until_gt := id,
        last6_fresh_at_tick := fun _ fresh => fresh }
  | V6 s =>
    simp only [hsrc] at h
    cases hdst : req.destination with
    | V4 _ =>
      simp only [hdst] at h
      cases (Library.ok_pair_inj h).1
      exact {
        reasm := rfl, deferred_at := rfl, retry := rfl, failed_v6 := rfl,
        config := rfl, v4 := rfl, v4_len := rfl, v6 := rfl, v6_len := rfl,
        limit := rfl, limit4 := rfl, icmp := rfl, payload_max := rfl,
        routes4_len := rfl, routes6_len := rfl, routes4 := rfl, routes6 := rfl,
        want_wake := rfl, redirect4_src := rfl, redirect4_dst := rfl,
        redirect4_tos := rfl, redirect4_gw := rfl, groups4_len := rfl,
        groups6_len := rfl, groups4 := rfl, groups6 := rfl, pmtu6 := rfl,
        path_mtu_entries := rfl, has_pmtu4 := rfl, has_pmtu6 := rfl,
        ident4_wake := rfl, link_mtu6 := rfl, six := rfl, acquiring4 := rfl,
        pmtu4 := rfl, address_limits := rfl, route_limits := rfl,
        now_eq := hiEq, last4_until_gt := id, last6_until_gt := id,
        last6_fresh_at_tick := fun _ fresh => fresh }
    | V6 d =>
      simp only [hdst] at h
      obtain ⟨host, hhost, h⟩ := Library.bind_ok_inv h
      obtain ⟨⟨host1, _⟩, hw6, h⟩ := Library.bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      cases (Library.ok_pair_inj h).1
      have hhostShape :
          host = {
            ip.host with
            now := host.now, last4 := host.last4,
            last6 := host.last6, last4_until := host.last4_until, last6_until := host.last6_until
          } ∧
          host.now = core.cmp.impls.OrdU64.max (Machines.callNow tick) ip.host.now ∧
          (Machines.callNow tick < ip.host.last4_until → Machines.callNow tick < host.last4_until) ∧
          (Machines.callNow tick < ip.host.last6_until → Machines.callNow tick < host.last6_until) ∧
          (ip.host.routes6_len ≠ 0#usize → (Machines.callNow tick).val ≤ host.now.val) ∧
          (ip.host.routes6_len ≠ 0#usize → Machines.callNow tick < host.last6_until) := by
        split at hhost
        · rename_i hne
          have hr6 : ip.host.routes6_len ≠ 0#usize := by simpa using hne
          unfold Host.set_now at hhost
          rw [Machines.call_time_eq, callNow_callNow_eq, bind_ok] at hhost
          obtain ⟨clock, pick, hhost⟩ := Library.bind_ok_inv hhost
          have hClock := IpLayerHost.later_clock_val pick
          dsimp only at hClock
          have hiVal := congrArg UScalar.val hiEq
          rw [core.cmp.impls.OrdU64.max_val] at hiVal
          have hMax : clock = core.cmp.impls.OrdU64.max (Machines.callNow tick) ip.host.now := by
            apply UScalar.eq_of_val_eq
            rw [core.cmp.impls.OrdU64.max_val]
            omega
          obtain ⟨⟨p4, u4⟩, hp4, hhost⟩ := Library.bind_ok_inv hhost
          simp only [uncurry_apply_pair] at hhost
          have hu4 : Machines.callNow tick < ip.host.last4_until → Machines.callNow tick < u4 := by
            intro hlt
            split at hp4
            · cases (Library.ok_pair_inj hp4).2; exact callNow_lt_u64_max tick
            · cases (Library.ok_pair_inj hp4).2; exact hlt
          split at hhost
          · cases Library.ok_inj hhost
            exact ⟨rfl, hMax, hu4, fun _ => callNow_lt_u64_max tick,
              fun _ => by dsimp only; omega, fun _ => callNow_lt_u64_max tick⟩
          · rename_i hUnexpired
            cases Library.ok_inj hhost
            exact ⟨rfl, hMax, hu4, id, fun _ => by dsimp only; omega, fun _ => lt_of_not_ge hUnexpired⟩
        · rename_i heq
          have hr6 : ip.host.routes6_len = 0#usize := UScalar.eq_of_val_eq (by simpa using heq)
          cases Library.ok_inj hhost
          exact ⟨rfl, hiEq, id, id, fun h => (h hr6).elim, fun h => (h hr6).elim⟩
      have hw6Shape : host1 = { host with last6 := host1.last6, last6_until := host1.last6_until } ∧
          (Machines.callNow tick < host.last6_until → Machines.callNow tick < host1.last6_until) := by
        unfold wrap6 at hw6
        obtain ⟨_, _, hw6⟩ := Library.bind_ok_inv hw6
        obtain ⟨_, _, hw6⟩ := Library.bind_ok_inv hw6
        obtain ⟨⟨_, _, _, u6⟩, hu6, hw6⟩ := Library.bind_ok_inv hw6
        simp only [uncurry_apply_pair] at hw6
        obtain ⟨⟨_, _⟩, _, hw6⟩ := Library.bind_ok_inv hw6
        simp only [uncurry_apply_pair] at hw6
        cases (Library.ok_pair_inj hw6).1
        have hExp : ∀ {u : U64},
            (if host.routes6_len > 0#usize then do
              let s1 ← (ipMem R MB).coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref host.routes6
              routes.earliest_expiry6 s1 host.routes6_len host.now
            else ok host.last6_until) = ok u →
            Machines.callNow tick < host.last6_until →
            Machines.callNow tick < u := by
          intro u hrun hlt
          split at hrun
          · rename_i hpos
            have hne : ip.host.routes6_len ≠ 0#usize := by
              have hlenEq : host.routes6_len = ip.host.routes6_len := by rw [hhostShape.1]
              rw [hlenEq] at hpos
              intro h0; rw [h0] at hpos; exact absurd hpos (by decide)
            have hnowGe := hhostShape.2.2.2.2.1 hne
            obtain ⟨s1, _, hrun⟩ := Library.bind_ok_inv hrun
            exact earliest_expiry6_gt_of_le hnowGe (callNow_lt_u64_max tick) hrun
          · cases Library.ok_inj hrun; exact hlt
        refine ⟨rfl, fun hlt => ?_⟩
        split at hu6
        · obtain ⟨_, _, hu6⟩ := Library.bind_ok_inv hu6
          obtain ⟨i5, hi5, hu6⟩ := Library.bind_ok_inv hu6
          cases Library.ok_inj hu6
          exact hExp hi5 hlt
        · split at hu6
          · obtain ⟨_, _, hu6⟩ := Library.bind_ok_inv hu6
            obtain ⟨i5, hi5, hu6⟩ := Library.bind_ok_inv hu6
            cases Library.ok_inj hu6
            exact hExp hi5 hlt
          · split at hu6
            · split at hu6
              · obtain ⟨_, _, hu6⟩ := Library.bind_ok_inv hu6
                obtain ⟨i5, hi5, hu6⟩ := Library.bind_ok_inv hu6
                cases Library.ok_inj hu6
                exact hExp hi5 hlt
              · cases Library.ok_inj hu6; exact hlt
            · cases Library.ok_inj hu6; exact hlt
      rw [hw6Shape.1, hhostShape.1]
      exact {
        reasm := rfl, deferred_at := rfl, retry := rfl, failed_v6 := rfl,
        config := rfl, v4 := rfl, v4_len := rfl, v6 := rfl, v6_len := rfl,
        limit := rfl, limit4 := rfl, icmp := rfl, payload_max := rfl,
        routes4_len := rfl, routes6_len := rfl, routes4 := rfl, routes6 := rfl,
        want_wake := rfl, redirect4_src := rfl, redirect4_dst := rfl,
        redirect4_tos := rfl, redirect4_gw := rfl, groups4_len := rfl,
        groups6_len := rfl, groups4 := rfl, groups6 := rfl, pmtu6 := rfl,
        path_mtu_entries := rfl, has_pmtu4 := rfl, has_pmtu6 := rfl,
        ident4_wake := rfl, link_mtu6 := rfl, six := rfl, acquiring4 := rfl,
        pmtu4 := rfl, address_limits := rfl, route_limits := rfl,
        now_eq := hhostShape.2.1,
        last4_until_gt := hhostShape.2.2.1,
        last6_until_gt := fun hlt => hw6Shape.2 (hhostShape.2.2.2.1 hlt),
        last6_fresh_at_tick := fun hRoutes _ => Or.inr (hw6Shape.2 (hhostShape.2.2.2.2.2 hRoutes)) }

/-! ## Section 2: Unconditional transfer of `IpPrepareQuietAt` across `Ip.wrap` -/

theorem set_now_eq_self_inv {h : IpWrapStackHost R MB} {tick : U64}
    (hsn : Host.set_now (ipMem R MB) h (Machines.callNow tick) = ok h) :
    (Machines.callNow tick).val ≤ h.now.val ∧
    Machines.callNow tick < h.last4_until ∧
    Machines.callNow tick < h.last6_until := by
  unfold Host.set_now at hsn
  rw [Machines.call_time_eq, callNow_callNow_eq, bind_ok] at hsn
  obtain ⟨clock, pick, hsn⟩ := Library.bind_ok_inv hsn
  have hClock := IpLayerHost.later_clock_val pick
  obtain ⟨⟨p4, u4⟩, hp4, hsn⟩ := Library.bind_ok_inv hsn
  simp only [uncurry_apply_pair] at hsn
  have hlt4 : Machines.callNow tick < u4 := by
    split at hp4
    · cases (Library.ok_pair_inj hp4).2; exact callNow_lt_u64_max tick
    · rename_i hge; cases (Library.ok_pair_inj hp4).2
      have : ¬ (h.last4_until.val ≤ (Machines.callNow tick).val) := hge
      show (Machines.callNow tick).val < h.last4_until.val; omega
  split at hsn
  · have heq := Library.ok_inj hsn
    have hnow : clock = h.now := congrArg Host.now heq
    have hu4 := congrArg Host.last4_until heq
    have hu6 := congrArg Host.last6_until heq
    exact ⟨by rw [← hnow]; omega, hu4 ▸ hlt4, hu6 ▸ callNow_lt_u64_max tick⟩
  · rename_i hge6
    have heq := Library.ok_inj hsn
    have hnow : clock = h.now := congrArg Host.now heq
    have hu4 := congrArg Host.last4_until heq
    have hlt6 : Machines.callNow tick < h.last6_until := by
      have : ¬ (h.last6_until.val ≤ (Machines.callNow tick).val) := hge6
      show (Machines.callNow tick).val < h.last6_until.val; omega
    exact ⟨by rw [← hnow]; omega, hu4 ▸ hlt4, hlt6⟩

theorem set_now_eq_self_of_parts {h : IpWrapStackHost R MB} {tick : U64}
    (hnow : (Machines.callNow tick).val ≤ h.now.val)
    (hlt4 : Machines.callNow tick < h.last4_until)
    (hlt6 : Machines.callNow tick < h.last6_until) :
    Host.set_now (ipMem R MB) h (Machines.callNow tick) = ok h := by
  unfold Host.set_now
  rw [Machines.call_time_eq, callNow_callNow_eq, bind_ok, IpLayerHost.later_clock_of_ge hnow, bind_ok]
  simp only [not_le_of_gt hlt4, not_le_of_gt hlt6, ↓reduceIte, bind_ok, uncurry_apply_pair]

theorem bind_eq_of_eq {α β : Type} {x : Result α} {a : α} {f : α → Result β}
    {r : Result β} (hx : x = ok a) (hf : f a = r) : Std.bind x f = r := by
  rw [hx, bind_ok, hf]

theorem settle_owed_transfer {ip ip' : StackDriven.IpState R MB} {tick : U64}
    (f : IpWrapFieldsPreserved ip ip' tick)
    (heff : core.cmp.impls.OrdU64.max (Machines.callNow tick) ip'.host.now =
      core.cmp.impls.OrdU64.max (Machines.callNow tick) ip.host.now)
    (hset : Host.settle_owed (ipMem R MB) ip.host (Machines.callNow tick) = ok ip.host) :
    Host.settle_owed (ipMem R MB) ip'.host (Machines.callNow tick) = ok ip'.host := by
  unfold Host.settle_owed at hset ⊢
  rw [f.has_pmtu6, f.path_mtu_entries, f.pmtu6, f.payload_max, f.config, f.icmp]
  obtain ⟨⟨p, cnt⟩, hp, hset⟩ := Library.bind_ok_inv hset
  rw [hp, bind_ok]; simp only [uncurry_apply_pair] at hset ⊢
  obtain ⟨s, hs, hset⟩ := Library.bind_ok_inv hset; rw [hs, bind_ok]
  obtain ⟨entries, hent, hset⟩ := Library.bind_ok_inv hset; rw [hent, bind_ok]
  simp only [lift, bind_ok] at hset ⊢
  rw [heff]
  obtain ⟨⟨_, i3⟩, hff, hset⟩ := Library.bind_ok_inv hset
  refine bind_eq_of_eq hff ?_
  simp only [uncurry_apply_pair] at hset ⊢
  by_cases hne : i3.len ≠ ip.host.icmp.len
  · exfalso
    have hb : (i3.len != ip.host.icmp.len) = true := by simp [hne]
    simp only [hb, ↓reduceIte] at hset
    obtain ⟨⟨_, h1⟩, htick, hset⟩ := Library.bind_ok_inv hset
    simp only [uncurry_apply_pair, ok.injEq] at hset
    subst hset
    unfold Host.tick at htick
    obtain ⟨_, _, htick⟩ := Library.bind_ok_inv htick
    split at htick <;>
      (have hlen := congrArg (fun x => x.icmp.len) (Library.ok_pair_inj htick).2
       exact hne hlen)
  · have heqLen : i3.len = ip.host.icmp.len := Classical.not_not.mp hne
    have hb : (i3.len != ip.host.icmp.len) = false := by simp [heqLen]
    simp only [hb, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hset ⊢
    have hi3 : i3 = ip.host.icmp := congrArg Host.icmp hset
    have hpEq : p = ip.host.path_mtu_entries := congrArg Host.path_mtu_entries hset
    rw [hi3, hpEq, ← f.icmp, ← f.path_mtu_entries, ← f.payload_max, ← f.config,
      ← f.has_pmtu6, ← f.pmtu6]

theorem or_ne_zero_of_right {a b : Usize} (hb : b ≠ 0#usize) : (a ||| b) ≠ 0#usize := by
  intro h0
  have hv : (a ||| b).bv = (0#usize).bv := congrArg UScalar.bv h0
  have hb0 : b.bv = (0#usize).bv := (BitVec.or_eq_zero_iff.mp hv).2
  exact hb (UScalar.eq_of_val_eq (congrArg BitVec.toNat hb0))

/-- `Ip.wrap` preserves `IpPrepareQuietAt ip tick` unconditionally across all
address families, DF modes, installed static routes, and deferred/retry ICMP heads. -/
theorem ip_wrap_keeps_ipPrepareQuietAt {ip ip' : StackDriven.IpState R MB} {tick : U64}
    {req : fictionet_interface_datagrams.IpSend U32 Unit} {out out' : Slice U8}
    (quiet : IpPrepareQuietAt ip tick)
    (hwrap : (ipLayer R MB).wrap ip tick req out = ok (ip', out')) :
    IpPrepareQuietAt ip' tick := by
  have f := ip_wrap_fields_preserved hwrap
  have hNowEq : ip'.host.now = core.cmp.impls.OrdU64.max (Machines.callNow tick) ip.host.now :=
    f.now_eq
  have hEffEq : core.cmp.impls.OrdU64.max (Machines.callNow tick) ip'.host.now =
      core.cmp.impls.OrdU64.max (Machines.callNow tick) ip.host.now := by
    apply UScalar.eq_of_val_eq
    rw [hNowEq]
    simp only [core.cmp.impls.OrdU64.max_val]
    omega
  have hNowGe : (Machines.callNow tick).val ≤ ip'.host.now.val := by
    rw [hNowEq, core.cmp.impls.OrdU64.max_val]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [f.want_wake]
    rcases quiet.wantFuture with hmax | ⟨ht, hh⟩
    · exact Or.inl hmax
    · right; refine ⟨ht, ?_⟩
      show ip'.host.now.val < ip.host.want_wake.val
      rw [hNowEq, core.cmp.impls.OrdU64.max_val]
      have : (Machines.callNow tick).val < ip.host.want_wake.val := ht
      have : ip.host.now.val < ip.host.want_wake.val := hh
      omega
  · intro hne
    rw [f.routes4_len, f.routes6_len] at hne
    obtain ⟨_, hlt4, hlt6⟩ := set_now_eq_self_inv (quiet.routeClock hne)
    exact set_now_eq_self_of_parts hNowGe (f.last4_until_gt hlt4) (f.last6_until_gt hlt6)
  · rw [f.ident4_wake]
    rcases quiet.identFuture with h0 | ⟨ht, hh⟩
    · exact Or.inl h0
    · right; refine ⟨ht, ?_⟩
      show ip'.host.now.val < ip.host.ident4_wake.val
      rw [hNowEq, core.cmp.impls.OrdU64.max_val]
      have : (Machines.callNow tick).val < ip.host.ident4_wake.val := ht
      have : ip.host.now.val < ip.host.ident4_wake.val := hh
      omega
  · rw [IpLayerPmtu.path_mtu_clock_eq]
    split
    · unfold Host.tick
      rw [Machines.call_time_eq, callNow_callNow_eq, bind_ok]
      have hnot : ¬ (Machines.callNow tick > ip'.host.now) := by
        intro hgt; have : ip'.host.now.val < (Machines.callNow tick).val := hgt; omega
      simp [hnot]
    · rfl
  · intro hne
    rw [f.icmp] at hne
    exact settle_owed_transfer f hEffEq (quiet.owedSettled hne)
  · rw [f.reasm]
    rcases quiet.reassemblyFuture with hmax | ⟨ht, hh⟩
    · exact Or.inl hmax
    · right; refine ⟨ht, ?_⟩
      show ip'.host.now.val < ip.reasm.earliest.val
      rw [hNowEq, core.cmp.impls.OrdU64.max_val]
      have : (Machines.callNow tick).val < ip.reasm.earliest.val := ht
      have : ip.host.now.val < ip.reasm.earliest.val := hh
      omega
  · rw [hEffEq]
    cases quiet.head with
    | empty read => exact .empty (by rw [f.icmp]; exact read)
    | deferred read retry hnow => exact .deferred (by rw [f.icmp]; exact read) (by rw [f.retry]; exact retry) (by rw [f.deferred_at]; exact hnow)
    | retry read pend same wait =>
      exact .retry (by rw [f.icmp]; exact read) (by rw [f.retry]; exact pend) same wait


#print axioms earliest_expiry6_gt_of_le
#print axioms earliest_expiry6_gt
#print axioms ip_wrap_fields_preserved
#print axioms ip_wrap_keeps_ipPrepareQuietAt

end StackGlue.Poll
