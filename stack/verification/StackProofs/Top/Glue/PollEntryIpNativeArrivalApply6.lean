import StackProofs.Top.Glue.PollEntryIpNativeArrivalHighMtu
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedApply6
import IpLayer.Top.LaterClock

/-! Native `68..65535` IPv6 reconfiguration and link-parameter helpers on
`IpNativeEvolvedInv`:
- `IpNativeEvolvedInv.lower_progress` and `kept_native_evolved_append`;
- `ipNativeEvolvedInv_reconfig_static` preserving `IpNativeEvolvedInv` across
  `Ip.apply6` with arbitrary live static routes `r6` down to the 68-byte IPv4
  link MTU floor;
- `ipNativeEvolvedInv_link_parameters` preserving `IpNativeEvolvedInv` across
  `Host.link_parameters` across `68..65535`;
- `sixFitBounds_of_six_len_zero` discharging `SixFitBounds` when no IPv6
  addresses are configured. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open IpLayerSix IpLayerDropTo IpLayerReconfig
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

section NativeApply6

variable {R MB : Usize}

theorem IpNativeEvolvedInv.lower_progress {times : IpTimes}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (h : IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s q) :
    ∃ s', Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress
      (ipMem R MB) s = ok s' ∧ s'.host = s.host ∧
      IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s' q := by
  rcases IpEffect.ip_lower_progress_effect (ipMem R MB) s with kept | cleared
  · exact ⟨s, kept, rfl, h⟩
  · exact ⟨_, cleared, rfl, h.with_retry _ _⟩

theorem kept_native_evolved_append
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {l es : List IpEvolvedEv} {h xs : List IpEv} {st' : IpEvolvedState}
    (hRun' : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ es) st')
    (hKept : Kept (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l h)
    (hB : es.flatMap (ipEvolvedBelow c₀) = tookBelow RfcFormIpReading.ipReading h xs)
    (hA : es.flatMap (ipEvolvedAbove c₀) = tookAbove RfcFormIpReading.ipReading h xs)
    (hU : List.Forall₂ RfcFormIpReading.ipReading.up (ups xs) (es.flatMap (ipEvolvedUp c₀)))
    (hD : List.Forall₂ RfcFormIpReading.ipReading.down (downs xs) (es.flatMap (ipEvolvedDown c₀))) :
    Kept (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading (l ++ es) (h ++ xs) := by
  have forall2_append : ∀ {α β : Type} {P : α → β → Prop} {a₁ a₂ : List α} {b₁ b₂ : List β},
      List.Forall₂ P a₁ b₁ → List.Forall₂ P a₂ b₂ → List.Forall₂ P (a₁ ++ a₂) (b₁ ++ b₂) := by
    intro α β P a₁ a₂ b₁ b₂ h1 h2
    induction h1 with
    | nil => exact h2
    | cons hp _ ih => exact .cons hp ih
  refine ⟨⟨st', hRun'⟩, ?_, ?_, ?_, ?_⟩
  · change (l ++ es).flatMap (ipEvolvedBelow c₀) = _
    have hkb : l.flatMap (ipEvolvedBelow c₀) = tookBelow RfcFormIpReading.ipReading [] h := hKept.below
    rw [List.flatMap_append, tookBelow_append, List.nil_append, hkb, hB]
  · change (l ++ es).flatMap (ipEvolvedAbove c₀) = _
    have hka : l.flatMap (ipEvolvedAbove c₀) = tookAbove RfcFormIpReading.ipReading [] h := hKept.above
    rw [List.flatMap_append, tookAbove_append, List.nil_append, hka, hA]
  · change List.Forall₂ _ (ups (h ++ xs)) ((l ++ es).flatMap (ipEvolvedUp c₀))
    rw [List.flatMap_append, ups_append]; exact forall2_append hKept.up hU
  · change List.Forall₂ _ (downs (h ++ xs)) ((l ++ es).flatMap (ipEvolvedDown c₀))
    rw [List.flatMap_append, downs_append]; exact forall2_append hKept.down hD

/-- `IpNativeEvolvedInv` after `Ip.apply6` with arbitrary live IPv6 static
routes `r6`, across the entire native `68..65535` device MTU range. -/
theorem ipNativeEvolvedInv_reconfig_static {times : IpTimes}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s q)
    (six1 : Configured6) (haddr : six1.addresses = s.host.six.addresses) (hlen : six1.len = s.host.six.len)
    (hfit : SixFitBounds { s with host := { s.host with six := six1 } })
    (v : Whole.Six) (hconf : v.configured = configuredOf six1)
    (hvgw : v.gateway = routerOf six1.gateway) (hvrt : v.router = routerOf six1.router)
    (now : U64) {s' : StackDriven.IpState R MB}
    (post : Apply6StaticPost { s with host := { s.host with six := six1 } } now r6 q.owed s') :
    IpNativeEvolvedInv (times := times) { c with gateway6 := gatewayOf six1 } e4 (assignedFrom six1 0) r4 r6 g4 g6 s'
      { q with
        six := { v with held := v.assigned }
        paths := strip6 q.paths
        owed := q.owed.filterMap ((ipAdmissionView s'.host).recheck .V6
          (core.cmp.impls.OrdU64.max now s.host.now)) } := by
  generalize hCheck : (ipAdmissionView s'.host).recheck .V6 (core.cmp.impls.OrdU64.max now s.host.now) = check
  have hKeeps : ∀ a f, check a = some f → f.bytes = a.bytes ∧ f.tos = a.tos := fun a f kept =>
    IpAdmissionView.recheck_six_keeps (hCheck ▸ kept)
  have howes : Owes (StackEffect.Tx.ipMem R MB) s'.host.icmp (q.owed.filterMap check) := hCheck ▸ post.owes
  clear hCheck
  obtain ⟨⟨-, shape, ⟨held6, read6, fits6, -, take6⟩, hcount, hsize, -, -⟩, whole6⟩ := post
  have addrs : ∃ s6', (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref
      s'.host.v6 = ok s6' ∧ s'.host.v6_len.val ≤ s6'.length ∧
      s6'.val.take s'.host.v6_len.val = assignedFrom six1 0 := ⟨held6, read6, fits6, take6.trans whole6⟩
  clear read6 fits6 take6
  generalize hV : s'.host.v6 = V at shape addrs
  generalize hN : s'.host.v6_len = N at shape addrs
  generalize hI : s'.host.icmp = I at shape hcount hsize howes
  generalize hC : s'.host.six.changes = C at shape
  subst shape
  dsimp only at addrs hcount hsize howes ⊢
  have hMtuGe : (if assignedFrom six1 0 = [] then 68 else 1280) ≤ c.mtu.val := by
    split
    · exact (nativeConfigOk_mtu4_ge_68 hinv.cfgOk).1
    · rename_i hne
      have hl : six1.len.val ≠ 0 := fun h0 => hne (assignedFrom_nil h0)
      have := hfit.mtu hl; rw [hinv.mtuEq] at this; exact this
  have hCfgOk' : NativeConfigOk { c with gateway6 := gatewayOf six1 } e4 (assignedFrom six1 0) g4 g6 :=
    { mtu_ge := hMtuGe, mtu_le := hinv.cfgOk.mtu_le, hop_limit_pos := hinv.cfgOk.hop_limit_pos,
      reassembly_timeout_pos := hinv.cfgOk.reassembly_timeout_pos,
      addrs4_ok := hinv.cfgOk.addrs4_ok,
      addrs6_ok := fun e he => by have := mem_assignedFrom he; rw [haddr, hlen] at this; exact hinv.sixValid e this,
      groups4_ok := hinv.cfgOk.groups4_ok, groups6_ok := hinv.cfgOk.groups6_ok }
  have hOwedWire' : ∀ f ∈ q.owed.filterMap check, f.bytes.length ≤ c.mtu.val ∧ f.tos = 0 := by
    intro f hf
    obtain ⟨a, ha, hSurv⟩ := List.mem_filterMap.mp hf
    have hbt := hKeeps a f hSurv
    rw [hbt.1, hbt.2]; exact hinv.owedWire a ha
  have hSix' : SixRel { six1 with changes := C } (assignedFrom six1 0) (gatewayOf six1) { v with held := v.assigned } :=
    { configured := hconf, held := assigned_configuredOf six1 v hconf, held_assigned := rfl,
      gateway := hvgw, router := hvrt, default := gatewayOf_eq six1 }
  exact {
    memLaws := hinv.memLaws, within := ⟨hinv.within.least, hinv.within.greatest, hinv.within.life6⟩, stored := by show { s.host.config with gateway6 := gatewayOf six1 } = _; rw [hinv.stored]
    cfgOk := hCfgOk'
    pmax :=
      { payload4 := hinv.pmax.payload4
        payload6 := hinv.pmax.payload6
        mtu6_eq := hinv.pmax.mtu6_eq
        mtu6_floor := hinv.pmax.mtu6_floor
        mtu6_le := hinv.pmax.mtu6_le }
    addr4 := hinv.addr4, addr6 := addrs
    groups4Len := hinv.groups4Len, groups4Take := hinv.groups4Take
    groups6Len := hinv.groups6Len, groups6Take := hinv.groups6Take
    last4 := hinv.last4, last4Redir := hinv.last4Redir, redirGateway := hinv.redirGateway
    routeCache := ⟨hinv.routeCache.last4_empty, fun _ _ _ h => by cases h⟩
    slots := hinv.slots
    owed := howes, icmpCountHalf := by rw [hcount]; exact hinv.icmpCountHalf
    icmpSizeMtu := by rw [hsize]; exact hinv.icmpSizeMtu
    icmpSizeMax := by rw [hsize]; exact hinv.icmpSizeMax
    owedWire := hOwedWire'
    limit := hinv.limit, limit4 := hinv.limit4, limitLeNow := hinv.limitLeNow, nowBelowMax := hinv.nowBelowMax
    paths := .strip6 (c := c) (c' := { c with gateway6 := gatewayOf six1 }) rfl rfl hinv.paths
    ident4Valid := hinv.ident4Valid, ident4Clock := hinv.ident4Clock
    ident4Deadline := hinv.ident4Deadline, sent4Ids := hinv.sent4Ids, heldNone := hinv.heldNone
    routes4Len := hinv.routes4Len, routes4Take := hinv.routes4Take
    routes6Len := hinv.routes6Len, routes6Take := hinv.routes6Take
    expiry6Min := hinv.expiry6Min, expiry4Min := hinv.expiry4Min, agedLe := hinv.agedLe
    slotsFrozen := hinv.slotsFrozen, ringFrozen := by show q.ring = I.count.val; rw [hcount]; exact hinv.ringFrozen
    dataRoom := hinv.dataRoom, reassemblyData4 := hinv.reassemblyData4
    sound := hinv.sound, v4Live := hinv.v4Live
    pmtu := by
      obtain ⟨e6s, v6, hcnt, hpth, hok⟩ := hinv.pmtu
      exact ⟨e6s, v6, hcnt, by simpa [strip6] using hpth, hok⟩
    pmtu4 := hinv.pmtu4, acquiring4 := hinv.acquiring4
    sixLen := by rw [hlen]; exact hinv.sixLen, six := .of_sixRel_held hSix' (by
      have held := assignedFrom_length_le six1 (by rw [hlen]; exact hinv.sixLen)
      have room : six1.len.val ≤ s.host.address_limits.2.val := hfit.limit
      have arena : six1.len.val ≤ 4 := hfit.arena
      rw [assignedFrom, List.length_append]
      refine Nat.le_min.mpr ⟨by omega, ?_⟩
      change _ ≤ s.host.address_limits.2.val
      omega)
    sixValid := by show ∀ e ∈ six1.addresses.val.take six1.len.val, _; rw [haddr, hlen]; exact hinv.sixValid
    holdNone := hinv.holdNone }

/-- Native `Host.link_parameters` on `IpNativeEvolvedInv` across the full
`68..65535` device MTU range. -/
theorem ipNativeEvolvedInv_link_parameters {times : IpTimes}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s q)
    (p : fictionet_interface_packets.LinkParameters) :
    let seen := RfcFormIpReading.ipLinkParametersOf p
    let q' := { q with linkMtu6 := linkMtuAfter c.mtu.val q.linkMtu6 seen }
    ∃ host,
      Host.link_parameters (ipMem R MB) s.host p = ok host ∧
      host.now = s.host.now ∧ host.six = s.host.six ∧
      host.address_limits = s.host.address_limits ∧ host.config = s.host.config ∧
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.linkMtu seen) q' ∧
      IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 { s with host := host } q' := by
  intro seen q'
  obtain ⟨lo, hi⟩ := nativeConfigOk_mtu4_ge_68 hinv.cfgOk
  obtain ⟨host, run, fields⟩ := host_link_parameters_spec_ge_68 (ipMem R MB) s.host p
    (by rw [hinv.stored]; exact lo) (by rw [hinv.stored]; exact hi)
  have hStep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.linkMtu seen) q' := rfl
  by_cases valid : 1280 ≤ p.link_mtu.val
  · obtain ⟨mtu, payload, shape⟩ := ite_eq_left valid ▸ fields
    rw [hinv.mtuEq] at mtu
    have current : (q'.cfg6 (hostOf c e4 e6 g4 g6)).mtu6 = host.link_mtu6.val := by
      simp only [q', Whole.State.cfg6, HostConfig.withLinkMtu6, linkMtuAfter, seen,
        RfcFormIpReading.ipLinkParametersOf, hostOf_mtu6, valid, ↓reduceIte, Option.getD_some, mtu, Nat.min_comm]
    have nonzero : host.link_mtu6 ≠ 0#u32 := by
      intro eq; rw [eq] at mtu; have z : (0#u32 : U32).val = 0 := rfl; rw [z] at mtu; omega
    have limit : host.payload_max.2.val = min ((q'.cfg6 (hostOf c e4 e6 g4 g6)).mtu6 - 40) 65535 := by
      rw [current, payload, mtu]; omega
    have bound : min c.mtu.val 1280 ≤ (q'.cfg6 (hostOf c e4 e6 g4 g6)).mtu6 ∧
        (q'.cfg6 (hostOf c e4 e6 g4 g6)).mtu6 ≤ c.mtu.val := by rw [current, mtu]; omega
    refine ⟨host, run, by rw [shape], by rw [shape], by rw [shape], by rw [shape], hStep, ?_⟩
    rw [shape]
    exact { hinv with
      pmax :=
        { payload4 := hinv.pmax.payload4
          payload6 := limit
          mtu6_eq := by
            change (q'.cfg6 (hostOf c e4 e6 g4 g6)).mtu6 =
              if host.link_mtu6 = 0#u32 then s.host.config.mtu.val else host.link_mtu6.val
            rw [ite_eq_right nonzero]; exact current
          mtu6_floor := bound.1
          mtu6_le := bound.2 }
      routeCache := ⟨hinv.routeCache.last4_empty, hinv.routeCache.last6_valid⟩ }
  · have same : host = s.host := by simpa only [ite_eq_right valid] using fields
    subst host
    have unchanged : q' = q := by
      simp only [q', linkMtuAfter, seen, RfcFormIpReading.ipLinkParametersOf, ite_eq_right valid]
    exact ⟨s.host, run, rfl, rfl, rfl, rfl, hStep, unchanged.symm ▸ hinv⟩

/-- When no IPv6 addresses are configured (`s.host.six.len = 0#usize`),
`SixFitBounds s` holds automatically at any native MTU `68..65535`. -/
theorem sixFitBounds_of_six_len_zero {s : StackDriven.IpState R MB}
    (hZero : s.host.six.len = 0#usize) :
    SixFitBounds s where
  limit := by rw [hZero]; exact Nat.zero_le _
  arena := by rw [hZero]; decide
  mtu := fun hne => absurd (by rw [hZero]; rfl) hne

/-- Native `Host.set_now` keeps `IpNativeEvolvedInv` across the full `68..65535` device MTU range
at any call time: the clock becomes the later of itself and the call's time. `last6` stays fresh
when the clock was not ahead of the call or was fresh before. -/
theorem IpNativeEvolvedInv.with_set_now_later {times : IpTimes}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s q) (now : U64) :
    ∃ h',
      Host.set_now (ipMem R MB) s.host now = ok h' ∧
      h'.now.val = max (callNow now).val s.host.now.val ∧ h'.limit = s.host.limit ∧
      (s.host.now.val ≤ (callNow now).val ∨ Last6Fresh r6 s → Last6Fresh r6 { s with host := h' }) ∧
      IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 { s with host := h' } q := by
  have hct : fictionet_core.layer.call_time now = ok (callNow now) := call_time_eq now
  obtain ⟨moved, pick⟩ : ∃ moved : U64,
      (if callNow now > s.host.now then (ok (callNow now) : Result U64) else ok s.host.now) = ok moved := by
    split_ifs <;> exact ⟨_, rfl⟩
  have hmv : moved.val = max s.host.now.val (callNow now).val := IpLayerHost.later_clock_val pick
  have hle : s.host.now.val ≤ moved.val := by rw [hmv]; exact Nat.le_max_left _ _
  have hlt : moved.val < U64.max := by
    rw [hmv, callNow_val]; have := hinv.nowBelowMax; omega
  let p4 := if now >= s.host.last4_until then (0#u32, none) else s.host.last4
  let u4 := if now >= s.host.last4_until then core.num.U64.MAX else s.host.last4_until
  let p6 := if now >= s.host.last6_until then (0#u128, 0#u128, none) else s.host.last6
  let u6 := if now >= s.host.last6_until then core.num.U64.MAX else s.host.last6_until
  let h' : Host (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
      (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
      (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
      (Array PathMtu4 61#usize) (Array Pmtu6 61#usize) :=
    { s.host with last4 := p4, last6 := p6, now := moved, last4_until := u4, last6_until := u6 }
  have hrun : Host.set_now (ipMem R MB) s.host now = ok h' := by
    unfold Host.set_now; rw [hct, bind_ok, pick, bind_ok]
    by_cases h4 : now >= s.host.last4_until <;> by_cases h6 : now >= s.host.last6_until <;>
      simp [h4, h6, h', p4, u4, p6, u6]
  have hinvNow := hinv.with_now hle hlt
  have hrc' : IpConfiguredRouteCache c e6 r4 r6 { s with host := h' } := by
    refine ⟨fun hr => ?_, fun src dst nh h6 => ?_⟩
    · dsimp only [h', p4]; split_ifs
      · rfl
      · exact hinv.routeCache.last4_empty hr
    · dsimp only [h', p6, u6] at h6 ⊢
      split_ifs at h6 with hexp
      · cases h6
      · obtain ⟨hsrc, t₀, ht₀, hhop, hlim⟩ := hinv.routeCache.last6_valid src dst nh h6
        exact ⟨hsrc, t₀, le_trans ht₀ hle, hhop, by simp only [hexp, ↓reduceIte]; exact hlim⟩
  have hfresh : s.host.now.val ≤ (callNow now).val ∨ Last6Fresh r6 s →
      Last6Fresh r6 { s with host := h' } := by
    intro hcase hr6 hne
    dsimp only [h', p6, u6] at hne ⊢
    by_cases hexp : now >= s.host.last6_until
    · simp only [hexp, ↓reduceIte] at hne; exact absurd rfl hne
    · simp only [hexp, ↓reduceIte] at hne ⊢
      have hlt_n : now.val < s.host.last6_until.val := by scalar_tac
      have hcn_le : (callNow now).val ≤ now.val := by rw [callNow_val]; omega
      rcases hcase with hcl | hold
      · rw [hmv]; omega
      · have := hold hr6 hne
        rw [hmv]; omega
  refine ⟨h', hrun, by rw [show h'.now = moved from rfl, hmv, Nat.max_comm], rfl, hfresh, { hinvNow with
    pmax := hinv.pmax.frame rfl rfl rfl
    last4 := fun d nh h => by
      dsimp only [h', p4] at h
      split_ifs at h with h4
      · cases h
      · exact hinv.last4 d nh h
    last4Redir := fun hr => by
      dsimp only [h', p4]
      split_ifs
      · rfl
      · exact hinv.last4Redir hr
    routeCache := hrc' }⟩

/-- `Host.set_now` at a call time not behind the clock: the clock becomes the call's time. -/
theorem IpNativeEvolvedInv.with_set_now {times : IpTimes}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s q) (now : U64)
    (hle : s.host.now.val ≤ (callNow now).val) :
    ∃ h',
      Host.set_now (ipMem R MB) s.host now = ok h' ∧
      h'.now = callNow now ∧ h'.limit = s.host.limit ∧
      Last6Fresh r6 { s with host := h' } ∧
      IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 { s with host := h' } q := by
  obtain ⟨h', hrun, hnow, hlim, hfresh, hinv'⟩ := hinv.with_set_now_later now
  exact ⟨h', hrun, UScalar.eq_of_val_eq (by rw [hnow]; omega), hlim, hfresh (Or.inl hle), hinv'⟩

end NativeApply6

#print axioms IpNativeEvolvedInv.lower_progress
#print axioms kept_native_evolved_append
#print axioms ipNativeEvolvedInv_reconfig_static
#print axioms ipNativeEvolvedInv_link_parameters
#print axioms sixFitBounds_of_six_len_zero
#print axioms IpNativeEvolvedInv.with_set_now_later
#print axioms IpNativeEvolvedInv.with_set_now

end StackGlue.Poll
