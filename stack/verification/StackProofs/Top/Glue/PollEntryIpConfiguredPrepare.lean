import StackProofs.Top.Glue.PollEntryIpConfiguredPathsFit
import StackProofs.Top.Glue.PollEntryIpConfiguredExpire
import IpLayer.Lemmas.Prepare
import IpLayer.Step.Prepare

/-! Exact configured `Ip.prepare` specification (`ipConfiguredSendInv_prepare_native`)
on `IpConfiguredSendInv` with nonempty live static routes `r4`/`r6`:
- confirms exact input clock `callNow now` passed to `Host.set_now` when
  `(routes4_len ||| routes6_len) != 0`;
- requires only the exact conditional monotonic-clock guard
  `r4 ≠ [] ∨ r6 ≠ [] → s.host.now.val ≤ Machines.callTime now` (automatically
  discharged at public poll calls by `ip_clock_le_callTime_of_lowerStackReady`);
- unconditionally establishes `IpSendLast6Fresh r6 s'` after `prepare` for all `r4`/`r6`;
- proves `ipConfiguredSendInv_quiet_end` (`prepare = none` + `wake = U64.max`
  implies `QuietEnd true`). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV4 IpLayerV6 IpLayerReassemble
open IpLayerFrontFitting IpLayerExpire
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

section ConfiguredPrepare

variable {R MB : Usize}

private theorem routes_or_eq_zero_iff
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 s q) :
    (s.host.routes4_len ||| s.host.routes6_len) = 0#usize ↔ r4 = [] ∧ r6 = [] := by
  constructor
  · intro hor
    have hv : (s.host.routes4_len.val ||| s.host.routes6_len.val) = 0 := by
      have := congrArg UScalar.val hor
      simpa [UScalar.val_or] using this
    have h4 : s.host.routes4_len.val = 0 := (Nat.or_eq_zero_iff.mp hv).1
    have h6 : s.host.routes6_len.val = 0 := (Nat.or_eq_zero_iff.mp hv).2
    exact ⟨hinv.routes4_empty_iff.mp (UScalar.eq_of_val_eq h4),
           hinv.routes6_empty_iff.mp (UScalar.eq_of_val_eq h6)⟩
  · rintro ⟨hr4, hr6⟩
    rw [hinv.routes4_empty_iff.mpr hr4, hinv.routes6_empty_iff.mpr hr6]; decide

/-- Full configured `Ip.prepare` postcondition on `IpConfiguredSendInv` with
nonempty live static routes `r4`/`r6` and arbitrary legacy IPv4 owed/reasm state. -/
structure ConfiguredPreparePost
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6)
    (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State) (now : U64)
    (o : Option (layer.Header (Frame U32)))
    (s' : StackDriven.IpState R MB) (q' : Whole.State)
    (ds : List StackBoundary.Frame) (expiredCount : Nat) : Prop where
  prepare_eq : (ipLayer R MB).prepare s now = ok (o, s')
  inv : IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 s' q'
  last6_fresh : IpSendLast6Fresh r6 s'
  v6_inv : ReasmV6Inv (hostOf c e4 e6 g4 g6) q'.reasm
  want_ne_zero : s'.host.want_wake ≠ 0#u64
  want_arm : (s.host.want_wake = 0#u64 ∨
    (s.host.want_wake ≠ core.num.U64.MAX ∧ max (Machines.callTime now) s.host.now.val < s.host.want_wake.val)) →
    s'.host.want_wake ≠ core.num.U64.MAX
  want_weight : wantWeight s'.host.want_wake ≤ wantWeight s.host.want_wake
  want_gt : max (Machines.callTime now) s.host.now.val < U64.max - 1 →
    max (Machines.callTime now) s.host.now.val < s'.host.want_wake.val
  want_late : U64.max - 1 ≤ max (Machines.callTime now) s.host.now.val → U64.max - 1 ≤ s'.host.want_wake.val
  want_clear : s.host.want_wake ≠ 0#u64 → s.host.want_wake ≠ core.num.U64.MAX →
    s.host.want_wake.val ≤ max (Machines.callTime now) s.host.now.val →
    s'.host.want_wake = core.num.U64.MAX
  ident4_wake_eq : s'.host.ident4_wake =
    if identificationDue s.host (callNow now) then 0#u64 else s.host.ident4_wake
  count_eq : s'.host.icmp.count = s.host.icmp.count
  deferral : (s'.deferred_at = s.deferred_at ∧ s'.retry = s.retry) ∨
    (s'.deferred_at = core.num.U64.MAX ∧ s'.retry = none ∧ s.retry ≠ none ∧ o ≠ none)
  retry_wait : ∀ unit hop retry,
    icmp.Icmp.front (ipMem R MB) s'.host.icmp = ok (some unit) → s'.retry = some (hop, retry) →
      addrOf hop = addrOf unit.requested.next_hop ∧ RetryPending s' now retry
  deferred_none : DeferredNow s' now → o = none
  now_le : s'.host.now.val ≤ max (Machines.callTime now) s.host.now.val
  now_ge : s.host.now.val ≤ s'.host.now.val
  now_moved_routes : r4 ≠ [] ∨ r6 ≠ [] → s'.host.now.val = max (Machines.callTime now) s.host.now.val
  active_eq : activeSlots (ipMem R MB) s' + expiredCount = activeSlots (ipMem R MB) s
  owed_len_le : s'.host.icmp.len.val + ds.length ≤ s.host.icmp.len.val + expiredCount
  reasm_sub : ∀ kr ∈ q'.reasm, kr ∈ q.reasm
  earliest_gt : max (Machines.callTime now) s.host.now.val < U64.max - 1 →
    max (Machines.callTime now) s.host.now.val < s'.reasm.earliest.val
  earliest_late : U64.max - 1 ≤ max (Machines.callTime now) s.host.now.val →
    U64.max - 1 ≤ s'.reasm.earliest.val
  progress : s.reasm.earliest.val ≤ max (Machines.callTime now) s.host.now.val →
    max (Machines.callTime now) s.host.now.val < U64.max →
    (s.reasm.earliest.val < U64.max - 1 ∨ ∀ kr ∈ q.reasm, kr.2.first + timeout (hostOf c e4 e6 g4 g6) kr.1 < U64.max) →
    activeSlots (ipMem R MB) s' < activeSlots (ipMem R MB) s
  none_left : o = none → ¬ DeferredNow s' now → ¬ LeftOwed (ipMem R MB) s.host (callNow now)
  none_left_deferred : DeferredNow s' now → LeftOwed (ipMem R MB) s.host (callNow now) →
    o = none ∧ q'.owed ≠ [] ∧ s'.host.icmp.len ≠ 0#usize
  owed_nil_none : q'.owed = [] → o = none
  none_owed_nil : o = none → ¬ DeferredNow s' now → q'.owed = []
  front : ∀ f rest, q'.owed = f :: rest → ¬ DeferredNow s' now →
    ∃ hd, o = some hd ∧ hd.len.val = f.bytes.length ∧ hd.len.val ≤ c.mtu.val ∧
      addrOf hd.requested.next_hop = f.nextHop ∧
      hd.requested.bytes.val = f.bytes.length ∧
      hd.requested.tos.val = f.tos ∧ hd.least.val = 0 ∧
      (decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = true →
        f.bytes.length ≤ min (q'.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
          (q'.paths.sendLimit (q'.cfg6 (hostOf c e4 e6 g4 g6)) (Whole.key6 f.bytes)))
  not_due : ∀ kr ∈ q'.reasm, max (Machines.callTime now) s.host.now.val < kr.2.first + timeout (hostOf c e4 e6 g4 g6) kr.1

/-- Exact native `Ip.prepare` specification on `IpConfiguredSendInv` with
arbitrary live static routes `r4`/`r6`, confirming exact `Host.set_now` input
clock `callNow now` and establishing `IpSendLast6Fresh r6 s'` unconditionally. -/
theorem ipConfiguredSendInv_prepare_native
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State} (now : U64)
    (hinv : IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 s q)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm)
    (hMono : r4 ≠ [] ∨ r6 ≠ [] → s.host.now.val ≤ Machines.callTime now) :
    ∃ o s' q' ds expiredCount,
      ConfiguredPreparePost c e4 e6 r4 r6 g4 g6 s q now o s' q' ds expiredCount := by
  have hnow_lt := hinv.nowBelowMax
  have hcall_eq : (callNow now).val = Machines.callTime now := callNow_val now
  have hn_le : (callNow now).val ≤ U64.max - 1 := by rw [callNow_val]; omega
  have hmin : min (callNow now).val (U64.max - 1) = (callNow now).val := Nat.min_eq_left hn_le
  have callClockLt : max (callNow now).val s.host.now.val < U64.max :=
    max_lt (Nat.lt_of_le_of_lt hn_le (Nat.sub_lt (Nat.zero_lt_of_lt hnow_lt) (by decide))) hnow_lt
  obtain ⟨ww1, hwakePost⟩ := prepare_want_wake_spec s.host.want_wake (callNow now) s.host.now
  let h0 := { s.host with want_wake := ww1 }
  have hinv0 : IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 { s with host := h0 } q := {
    hinv with
    pmax := ⟨hinv.pmax.payload4, hinv.pmax.payload6, hinv.pmax.mtu6_eq, hinv.pmax.mtu6_floor, hinv.pmax.mtu6_le⟩
    cache := { last4Cache := hinv.cache.last4Cache, last6Cache := hinv.cache.last6Cache } }
  -- Step 1: conditional `Host.set_now` when `(routes4_len ||| routes6_len) != 0`.
  obtain ⟨h0r, hset_step, h0r_ww, h0r_idw, h0r_icmp, h0r_pm6, h0r_pme, h0r_hp6, h0r_pmax, h0r_cfg,
      h0r_ge, h0r_max, h0r_routes_now, h0r_fresh, hinv0r⟩ :
      ∃ h0r,
        (if (h0.routes4_len ||| h0.routes6_len) != 0#usize then Host.set_now (ipMem R MB) h0 (callNow now) else ok h0) = ok h0r ∧
        h0r.want_wake = ww1 ∧ h0r.ident4_wake = s.host.ident4_wake ∧ h0r.icmp = s.host.icmp ∧
        h0r.pmtu6 = s.host.pmtu6 ∧ h0r.path_mtu_entries = s.host.path_mtu_entries ∧
        h0r.has_pmtu6 = s.host.has_pmtu6 ∧ h0r.payload_max = s.host.payload_max ∧ h0r.config = s.host.config ∧
        s.host.now.val ≤ h0r.now.val ∧
        max (callNow now).val h0r.now.val = max (callNow now).val s.host.now.val ∧
        (r4 ≠ [] ∨ r6 ≠ [] → h0r.now.val = max (callNow now).val s.host.now.val) ∧
        IpSendLast6Fresh r6 { s with host := h0r } ∧
        IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 { s with host := h0r } q := by
    by_cases hempty : r4 = [] ∧ r6 = []
    · have hor0 : (h0.routes4_len ||| h0.routes6_len) = 0#usize := (routes_or_eq_zero_iff hinv).mpr hempty
      refine ⟨h0, by simp [hor0], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, le_rfl, rfl,
        (fun h => by rcases h with h | h <;> [exact absurd hempty.1 h; exact absurd hempty.2 h]),
        fun h6 => absurd hempty.2 h6, hinv0⟩
    · have hne : r4 ≠ [] ∨ r6 ≠ [] := by
        by_cases h4 : r4 = []
        · exact Or.inr (fun h6 => hempty ⟨h4, h6⟩)
        · exact Or.inl h4
      have hor_ne : ((h0.routes4_len ||| h0.routes6_len) != 0#usize) = true := by
        simp only [bne_iff_ne, ne_eq]
        intro h0z; exact hempty ((routes_or_eq_zero_iff hinv).mp h0z)
      have hmono' : h0.now.val ≤ Machines.callTime now := hMono hne
      have hmono_s : s.host.now.val ≤ Machines.callTime now := hmono'
      obtain ⟨h0r, hset, _, hnow_rv, hfresh_r, hinv_r⟩ := hinv0.set_now_monotone now hmono'
      have hmax_eq : max (callNow now).val h0r.now.val = max (callNow now).val s.host.now.val := by
        rw [hnow_rv, hcall_eq]; omega
      have hr_eq : h0r.now.val = max (callNow now).val s.host.now.val := by
        rw [hnow_rv, hcall_eq]; omega
      have hset_raw := hset
      rw [set_now_route_cache_eq] at hset
      have h0r_def := Result.ok_injective hset
      refine ⟨h0r, by rw [ite_eq_left hor_ne]; exact hset_raw,
        by rw [← h0r_def], by rw [← h0r_def], by rw [← h0r_def], by rw [← h0r_def],
        by rw [← h0r_def], by rw [← h0r_def], by rw [← h0r_def], by rw [← h0r_def],
        by omega, hmax_eq, fun _ => hr_eq, hfresh_r, hinv_r⟩
  -- Step 2: `ident4_wake` clock update.
  obtain ⟨h0p, _, idDue, idIdle⟩ := prepare_identification_clock (ipMem R MB) h0r (callNow now) (by omega)
  have idTest : identificationDue h0r (callNow now) ↔ identificationDue s.host (callNow now) := by
    unfold identificationDue; rw [h0r_idw, h0r_max]
  let idWake := if identificationDue s.host (callNow now) then 0#u64 else s.host.ident4_wake
  have idPost : h0p = { h0r with now := h0p.now, ident4_wake := idWake } := by
    by_cases due : identificationDue h0r (callNow now)
    · obtain ⟨_, _, hs⟩ := idDue due
      rw [hs, show idWake = 0#u64 from ite_eq_left (idTest.mp due)]
    · rw [idIdle due, show idWake = s.host.ident4_wake from ite_eq_right (fun d => due (idTest.mpr d)), ← h0r_idw]
  have idClockMax : max (callNow now).val h0p.now.val = max (callNow now).val s.host.now.val := by
    by_cases due : identificationDue h0r (callNow now)
    · obtain ⟨_, t, hs⟩ := idDue due; rw [hs, t, h0r_max, Nat.max_eq_right (Nat.le_max_left _ _)]
    · rw [idIdle due, h0r_max]
  have idClockLe : h0r.now.val ≤ h0p.now.val := by
    by_cases due : identificationDue h0r (callNow now)
    · obtain ⟨_, t, hs⟩ := idDue due; rw [hs, t]; exact Nat.le_max_right _ _
    · rw [idIdle due]
  have idClockLt : h0p.now.val < U64.max := by
    have hbound := callClockLt; rw [← idClockMax] at hbound; exact lt_of_le_of_lt (Nat.le_max_right _ _) hbound
  have hinv0p : IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 { s with host := h0p } q := by
    have hc := hinv0r.with_now h0p.now idClockLe idClockLt
    rw [idPost]
    exact { hc with
      pmax := ⟨hc.pmax.payload4, hc.pmax.payload6, hc.pmax.mtu6_eq, hc.pmax.mtu6_floor, hc.pmax.mtu6_le⟩
      cache := { last4Cache := hc.cache.last4Cache, last6Cache := hc.cache.last6Cache }
      ident4Deadline := by
        show idWake.val ≤ h0p.now.val + (hostOf c e4 e6 g4 g6).mdl
        dsimp only [idWake]; split_ifs
        · exact Nat.zero_le _
        · rw [← h0r_idw]; exact hc.ident4Deadline }
  have hfresh0p : IpSendLast6Fresh r6 { s with host := h0p } := fun hr6 => by
    have hnow_same : h0p.now.val = h0r.now.val := by
      have h1 := h0r_routes_now (Or.inr hr6)
      have h2 : h0p.now.val ≤ max (callNow now).val s.host.now.val := by rw [← idClockMax]; exact Nat.le_max_right _ _
      omega
    rw [idPost]; rcases h0r_fresh hr6 with hnone | hlt
    · exact Or.inl hnone
    · dsimp only at hlt; exact Or.inr (by show h0p.now.val < h0r.last6_until.val; omega)
  -- Step 3: `path_mtu_clock` and silent age.
  obtain ⟨h0c, qa, hclk, hc_shape, hinvc, hqa_shape, hqa_aged, hc_max, hc_ge, hc_fresh⟩ :
      ∃ h0c qa,
        Host.path_mtu_clock (ipMem R MB) h0p (callNow now) = ok h0c ∧
        h0c = { h0r with now := h0c.now, ident4_wake := idWake } ∧
        IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 { s with host := h0c } qa ∧
        qa = { q with pmtu4 := qa.pmtu4, paths := { q.paths with paths := qa.paths.paths }, aged := qa.aged } ∧
        (h0c.has_pmtu6 = true → qa.aged = max (callNow now).val h0c.now.val) ∧
        max (callNow now).val h0c.now.val = max (callNow now).val s.host.now.val ∧
        h0p.now.val ≤ h0c.now.val ∧ IpSendLast6Fresh r6 { s with host := h0c } := by
    by_cases learned : (h0p.has_pmtu4 || h0p.has_pmtu6) = true
    · obtain ⟨eff, hc, htickPost⟩ := host_tick_val (ipMem R MB) h0p (callNow now)
      have hhc := htickPost.host_eq; subst hc
      have heffT : eff.val = max (callNow now).val s.host.now.val := by
        rw [htickPost.eff_val, hmin, Nat.max_comm, idClockMax]
      have hgeP : h0p.now.val ≤ eff.val := by rw [← idClockMax] at heffT; omega
      have hinv_c := hinv0p.with_now eff hgeP (heffT ▸ callClockLt)
      obtain ⟨_, _, qa, _, hqa_eq, hinv_qa⟩ :=
        ipConfiguredSendInv_age hinv_c eff.val (Nat.le_trans hinv.agedLe (h0r_ge.trans (idClockLe.trans hgeP))) le_rfl
      refine ⟨{ h0p with now := eff }, qa, ?_, by rw [idPost], hinv_qa,
        by rw [hqa_eq], (fun _ => by rw [hqa_eq]; show eff.val = max (callNow now).val eff.val; omega),
        by show max (callNow now).val eff.val = max (callNow now).val s.host.now.val; omega, hgeP, fun hr6 => ?_⟩
      · rw [IpLayerPmtu.path_mtu_clock_eq, ite_eq_left learned, htickPost.run, bind_ok]; rfl
      · have hsame : eff.val = h0r.now.val := by rw [heffT, h0r_routes_now (Or.inr hr6)]
        rcases h0r_fresh hr6 with hnone | hlt
        · exact Or.inl (by rw [idPost]; exact hnone)
        · dsimp only at hlt; exact Or.inr (by show eff.val < h0p.last6_until.val; rw [idPost]; exact hsame ▸ hlt)
    · have hidle : Host.path_mtu_clock (ipMem R MB) h0p (callNow now) = ok h0p := by
        rw [IpLayerPmtu.path_mtu_clock_eq, ite_eq_right learned]
      refine ⟨h0p, q, hidle, idPost, hinv0p, rfl, fun h6 => absurd (by simp [h6]) learned,
        idClockMax, le_rfl, hfresh0p⟩
  -- Step 4: settle owed queue.
  have hc_ww : h0c.want_wake = ww1 := by rw [hc_shape, h0r_ww]
  have hc_id : h0c.ident4_wake = idWake := by rw [hc_shape]
  have hc_icmp : h0c.icmp = s.host.icmp := by rw [hc_shape, h0r_icmp]
  have hc_pm6 : h0c.pmtu6 = s.host.pmtu6 := by rw [hc_shape, h0r_pm6]
  have hc_pme : h0c.path_mtu_entries = s.host.path_mtu_entries := by rw [hc_shape, h0r_pme]
  have hc_hp6 : h0c.has_pmtu6 = s.host.has_pmtu6 := by rw [hc_shape, h0r_hp6]
  have hc_pmax : h0c.payload_max = s.host.payload_max := by rw [hc_shape, h0r_pmax]
  have hc_cfg : h0c.config = s.host.config := by rw [hc_shape, h0r_cfg]
  obtain ⟨h1, q1, ds, hset_ok, hinv1, hq1_eq, hq1_fits, h1_ww, h1_idw, h1_cnt, h1_len, h1_ge,
      h1_max, h1_left, h1_fresh⟩ :
      ∃ h1 q1, ∃ ds : List StackBoundary.Frame,
        (if h0c.icmp.len != 0#usize then Host.settle_owed (ipMem R MB) h0c (callNow now) else ok h0c) = ok h1 ∧
        IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 { s with host := h1 } q1 ∧
        q1 = { qa with owed := q1.owed } ∧
        (∀ f rest, q1.owed = f :: rest → decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = true →
          f.bytes.length ≤ min (q1.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
            (q1.paths.sendLimit (q1.cfg6 (hostOf c e4 e6 g4 g6)) (Whole.key6 f.bytes))) ∧
        h1.want_wake = ww1 ∧ h1.ident4_wake = idWake ∧ h1.icmp.count = s.host.icmp.count ∧
        h1.icmp.len.val + ds.length = s.host.icmp.len.val ∧
        h0c.now.val ≤ h1.now.val ∧
        max (callNow now).val h1.now.val = max (callNow now).val s.host.now.val ∧
        (LeftOwed (ipMem R MB) s.host (callNow now) → 0 < h1.icmp.len.val) ∧
        IpSendLast6Fresh r6 { s with host := h1 } := by
    have hleft_to_c : LeftOwed (ipMem R MB) s.host (callNow now) → LeftOwed (ipMem R MB) h0c (callNow now) := by
      intro hl; obtain ⟨entries, active, o, i, h1, h2, h3, h4⟩ := hl
      have hmax : core.cmp.impls.OrdU64.max (callNow now) h0c.now = core.cmp.impls.OrdU64.max (callNow now) s.host.now :=
        UScalar.eq_of_val_eq (by simp only [core.cmp.impls.OrdU64.max_val]; exact hc_max)
      refine ⟨entries, active, o, i, ?_, ?_, ?_, h4⟩
      · rw [hc_pm6]; exact h1
      · unfold IpLayerPmtu.owedCount; rw [hc_hp6, hc_pme]; exact h2
      · rw [hc_icmp, hc_pmax, hc_cfg, hmax]; exact h3
    by_cases hlen0 : h0c.icmp.len = 0#usize
    · have hqnil : qa.owed = [] := by
        have := hinvc.owed.frames_len; rw [hlen0] at this; exact List.eq_nil_of_length_eq_zero (by simpa using this)
      refine ⟨h0c, qa, [], by simp [hlen0], hinvc, rfl, (fun _ _ h => by rw [hqnil] at h; cases h),
        hc_ww, hc_id, by rw [hc_icmp],
        by rw [hc_icmp, List.length_nil, Nat.add_zero], le_rfl, hc_max, ?_, hc_fresh⟩
      intro hl
      obtain ⟨P⟩ := ipConfiguredSendInv_settle_owed (callNow now) (max (callNow now).val s.host.now.val) hinvc hqa_aged
      have hpos := P.ring_pos (hleft_to_c hl)
      have hlen_c := P.settled.len; rw [hlen0] at hlen_c; simp at hlen_c; omega
    · have hne0 : (h0c.icmp.len != 0#usize) = true := by simp [hlen0]
      obtain ⟨P⟩ := ipConfiguredSendInv_settle_owed (callNow now) (max (callNow now).val s.host.now.val) hinvc hqa_aged
      have hclk_ge : h0c.now.val ≤ P.clock.val := by
        by_cases hd : P.drops = []
        · rw [P.none_dropped hd]
        · rw [P.now_eq hd, hmin]; exact Nat.le_max_right _ _
      have hclk_max : max (callNow now).val P.clock.val = max (callNow now).val s.host.now.val := by
        by_cases hd : P.drops = []
        · rw [P.none_dropped hd, hc_max]
        · rw [P.now_eq hd, hmin, hc_max, Nat.max_eq_right (Nat.le_max_left _ _)]
      refine ⟨{ h0c with icmp := P.ring, now := P.clock }, P.state, P.drops, by simp [hne0, P.run],
        P.inv, P.settled.stateEq, (P.fitted trivial).fits, hc_ww, hc_id,
        by show P.ring.count = s.host.icmp.count; rw [P.settled.count, hc_icmp],
        by show P.ring.len.val + P.drops.length = s.host.icmp.len.val; rw [P.settled.len, hc_icmp],
        hclk_ge, hclk_max, fun hl => P.ring_pos (hleft_to_c hl), fun hr6 => ?_⟩
      have hsame : P.clock.val = h0c.now.val := by
        have h1 := h0r_routes_now (Or.inr hr6)
        have h2 : P.clock.val ≤ max (callNow now).val s.host.now.val := by
          have hle := Nat.le_max_right (callNow now).val P.clock.val; rw [hclk_max] at hle; exact hle
        have h3 : h0r.now.val ≤ h0c.now.val := idClockLe.trans hc_ge
        omega
      rcases hc_fresh hr6 with hnone | hlt
      · exact Or.inl hnone
      · dsimp only at hlt; exact Or.inr (by show P.clock.val < h0c.last6_until.val; omega)
  -- Step 5: reassembly expiry.
  have hq1_reasm : q1.reasm = q.reasm := by rw [hq1_eq, hqa_shape]
  have hinv6_1 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q1.reasm := by rw [hq1_reasm]; exact hinv6
  obtain ⟨s2, q2, expiredCount, hexp_ok, hinv2, hinv6_2, h2_ww, h2_idw, h2_def, h2_ret, h2_cnt,
      h2_act, h2_len, h2_sub, h2_earl_gt, h2_earl_late, h2_prog, h2_ndue, h2_grow, h2_lm6, h2_pm6,
      h2_now_le, h2_now_ge, h2_fresh⟩ :
      ∃ s2 q2 expiredCount,
        (if s.reasm.earliest != core.num.U64.MAX then do
           let eff ← if callNow now > h1.now then ok (callNow now) else ok h1.now
           let i2 ← reasm.Reassembly.wake (ipMem R MB) s.reasm
           if i2 <= eff then Ip.expire (ipMem R MB) { s with host := h1 } eff
           else ok { s with host := h1 }
         else ok { s with host := h1 }) = ok s2 ∧
        IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 s2 q2 ∧
        ReasmV6Inv (hostOf c e4 e6 g4 g6) q2.reasm ∧
        s2.host.want_wake = ww1 ∧ s2.host.ident4_wake = idWake ∧
        s2.deferred_at = s.deferred_at ∧ s2.retry = s.retry ∧
        s2.host.icmp.count = s.host.icmp.count ∧
        activeSlots (ipMem R MB) s2 + expiredCount = activeSlots (ipMem R MB) s ∧
        s2.host.icmp.len.val ≤ h1.icmp.len.val + expiredCount ∧
        (∀ kr ∈ q2.reasm, kr ∈ q1.reasm) ∧
        (max (callNow now).val s.host.now.val < U64.max - 1 → max (callNow now).val s.host.now.val < s2.reasm.earliest.val) ∧
        (U64.max - 1 ≤ max (callNow now).val s.host.now.val → U64.max - 1 ≤ s2.reasm.earliest.val) ∧
        (s.reasm.earliest.val ≤ max (callNow now).val s.host.now.val → max (callNow now).val s.host.now.val < U64.max →
          (s.reasm.earliest.val < U64.max - 1 ∨ ∀ kr ∈ q.reasm, kr.2.first + timeout (hostOf c e4 e6 g4 g6) kr.1 < U64.max) →
          activeSlots (ipMem R MB) s2 < activeSlots (ipMem R MB) s) ∧
        (∀ kr ∈ q2.reasm, max (callNow now).val s.host.now.val < kr.2.first + timeout (hostOf c e4 e6 g4 g6) kr.1) ∧
        Grows q1 q2 ∧ q2.linkMtu6 = q1.linkMtu6 ∧ q2.pmtu6Slots = q1.pmtu6Slots ∧
        s2.host.now.val ≤ max (callNow now).val s.host.now.val ∧
        h1.now.val ≤ s2.host.now.val ∧ IpSendLast6Fresh r6 s2 := by
    have hmax64 : core.num.U64.MAX.val = U64.max := by simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
    obtain ⟨rcfg1, hrcfg1_to, hreasm1⟩ := hinv1.reasm
    obtain ⟨hwake_r, hiff_r, _⟩ := reasm_wake_spec (ipMem R MB) rcfg1 s.reasm q1.reasm hreasm1
    by_cases hearl_max : s.reasm.earliest = core.num.U64.MAX
    · have hq1_nil : q1.reasm = [] := hiff_r.mpr (by rw [hearl_max, hmax64])
      have hnow1_le : h1.now.val ≤ max (callNow now).val s.host.now.val := by rw [← h1_max]; exact Nat.le_max_right _ _
      refine ⟨{ s with host := h1 }, q1, 0, by simp [hearl_max], hinv1, hinv6_1,
        h1_ww, h1_idw, rfl, rfl, h1_cnt, by simp [activeSlots], by simp, fun _ h => h,
        (fun hlt => by rw [hearl_max, hmax64]; omega),
        (fun _ => by rw [hearl_max, hmax64]; omega),
        (fun hle hlt _ => by rw [hearl_max, hmax64] at hle; omega),
        (fun kr hkr => by rw [hq1_nil] at hkr; cases hkr),
        grows_refl q1, rfl, rfl, hnow1_le, le_rfl, h1_fresh⟩
    · have hne_max : (s.reasm.earliest != core.num.U64.MAX) = true := by simp [hearl_max]
      let eff := if callNow now > h1.now then callNow now else h1.now
      have heff_ok : (if callNow now > h1.now then ok (callNow now) else ok h1.now) = ok eff := by
        dsimp only [eff]; split_ifs <;> rfl
      have heff_val : eff.val = max (callNow now).val s.host.now.val := by
        have : eff.val = max (callNow now).val h1.now.val := by
          dsimp only [eff]; split_ifs with h
          · exact (Nat.max_eq_left (Nat.le_of_lt h)).symm
          · exact (Nat.max_eq_right (Nat.le_of_not_lt h)).symm
        rw [this, h1_max]
      have heff_ge : h1.now.val ≤ eff.val := by rw [heff_val, ← h1_max]; exact Nat.le_max_right _ _
      have heff_lt : eff.val < U64.max := by rw [heff_val]; exact callClockLt
      by_cases hdue : s.reasm.earliest ≤ eff
      · obtain ⟨s2, q2, k, hp⟩ := ipConfiguredSendInv_expire eff hinv1 hinv6_1 heff_ge heff_lt
        have hnow2_le : s2.host.now.val ≤ max (callNow now).val s.host.now.val := by
          by_cases hk : k = 0
          · rw [(hp.none_expired hk).1]; rw [← h1_max]; exact Nat.le_max_right _ _
          · rw [hp.now_eq hk, heff_val]
        have hnow2_ge : h1.now.val ≤ s2.host.now.val := by
          by_cases hk : k = 0
          · rw [(hp.none_expired hk).1]
          · rw [hp.now_eq hk]; exact heff_ge
        refine ⟨s2, q2, k, by simp only [hne_max, ↓reduceIte, heff_ok, bind_ok, hwake_r, hdue, hp.run],
          hp.inv, hp.inv6, hp.want_wake_eq.trans h1_ww, hp.ident4_wake_eq.trans h1_idw,
          hp.deferred_eq, hp.retry_eq, hp.icmp_count_eq.trans h1_cnt, hp.active_slots, hp.icmp_len_le,
          hp.reasm_sub, (fun hlt => by rw [← heff_val]; exact hp.earliest_after (by rw [heff_val]; exact hlt)),
          fun hle => hp.earliest_late (by rw [heff_val]; exact hle),
          fun hle hlt hdl => hp.progress (by rw [heff_val]; exact hle) (by rw [heff_val]; exact hlt)
            (hdl.imp id (fun h kr hkr => h kr (by rw [← hq1_reasm]; exact hkr))),
          (fun kr hkr => by rw [← heff_val]; exact hp.not_due kr hkr),
          hp.grows, hp.linkMtu6_eq, hp.pmtu6Slots_eq, hnow2_le, hnow2_ge, fun hr6 => ?_⟩
        have hsame : s2.host.now.val = h1.now.val := by
          have h1' := h0r_routes_now (Or.inr hr6)
          have h3 : h0r.now.val ≤ h1.now.val := idClockLe.trans (hc_ge.trans h1_ge)
          omega
        rcases h1_fresh hr6 with hnone | hlt
        · exact Or.inl (by rw [hp.last6_eq]; exact hnone)
        · dsimp only at hlt; exact Or.inr (by show s2.host.now.val < s2.host.last6_until.val; rw [hsame, hp.last6_until_eq]; exact hlt)
      · have hgt_eff : eff.val < s.reasm.earliest.val := Nat.lt_of_not_ge hdue
        have hnow1_le : h1.now.val ≤ max (callNow now).val s.host.now.val := by rw [← h1_max]; exact Nat.le_max_right _ _
        have hndue : ∀ kr ∈ q1.reasm, eff.val < kr.2.first + timeout (hostOf c e4 e6 g4 g6) kr.1 := by
          intro kr hkr
          obtain ⟨ss0, bs0, hsl0⟩ := hreasm1.wf.memSlices
          obtain ⟨hearl0, _, hqr_act0⟩ := hreasm1.matchSlices ss0 bs0 hsl0.slots_ref hsl0.memory_ref
          obtain ⟨i, hs⟩ := hqr_act0 kr.1 kr.2 hkr
          have hmem_t : (ss0.val[i]'hs.lt_len) ∈ ss0.val.take s.reasm.count.val := by
            have hcl := hsl0.count_le; have hlt_cnt : i < s.reasm.count.val := hs.lt_count
            have htl : i < (ss0.val.take s.reasm.count.val).length := by
              rw [List.length_take]; simp only [Slice.length] at hcl; exact lt_min hlt_cnt (lt_of_lt_of_le hlt_cnt hcl)
            rw [← (List.getElem_take : (ss0.val.take s.reasm.count.val)[i]'htl = ss0.val[i]'hs.lt_len)]
            exact List.getElem_mem htl
          have hle_m := minWake_le_mem _ _ hmem_t hs.active
          have hdl := hs.slot_matches.deadlineEq
          have hwake : slotWake (ss0.val[i]'hs.lt_len).deadline ≤ (ss0.val[i]'hs.lt_len).deadline.val := by
            unfold slotWake; split_ifs with h
            · rw [h]; exact Nat.sub_le _ _
            · exact le_rfl
          have hfirst : (ss0.val[i]'hs.lt_len).deadline.val ≤ kr.2.first + timeout (hostOf c e4 e6 g4 g6) kr.1 := by
            rw [hdl, hrcfg1_to]; exact Nat.min_le_right _ _
          dsimp only at hearl0; rw [hearl0] at hgt_eff
          exact lt_of_lt_of_le hgt_eff (hle_m.trans (hwake.trans hfirst))
        refine ⟨{ s with host := h1 }, q1, 0, by simp only [hne_max, ↓reduceIte, heff_ok, bind_ok, hwake_r, hdue],
          hinv1, hinv6_1, h1_ww, h1_idw, rfl, rfl, h1_cnt, by simp [activeSlots], by simp, fun _ h => h,
          (fun _ => by rw [← heff_val]; exact hgt_eff),
          (fun hle => by rw [← heff_val] at hle; exact le_of_lt (lt_of_le_of_lt hle hgt_eff)),
          (fun hle _ _ => by rw [← heff_val] at hle; exact absurd hgt_eff (not_lt_of_ge hle)),
          (fun kr hkr => by rw [← heff_val]; exact hndue kr hkr),
          grows_refl q1, rfl, rfl, hnow1_le, le_rfl, h1_fresh⟩
  -- Step 6: assemble `Ip.prepare` body and front/retry/deferral dispatch.
  have hprep_body : (ipLayer R MB).prepare s now = (do
      let h1' ← if h0c.icmp.len != 0#usize then Host.settle_owed (ipMem R MB) h0c (callNow now) else ok h0c
      let self1 ←
        if s.reasm.earliest != core.num.U64.MAX then do
          let eff ← if (callNow now) > h1'.now then ok (callNow now) else ok h1'.now
          let i2 ← reasm.Reassembly.wake (ipMem R MB) s.reasm
          if i2 <= eff then Ip.expire (ipMem R MB) { s with host := h1' } eff
          else ok { s with host := h1' }
        else ok { s with host := h1' }
      let o ← icmp.Icmp.front (ipMem R MB) self1.host.icmp
      match o with
      | none => ok (none, self1)
      | some unit =>
        match self1.retry with
        | none =>
          if self1.deferred_at = core.cmp.impls.OrdU64.max (callNow now) self1.host.now then ok (none, self1)
          else ok (o, self1)
        | some p5 =>
          let (hop, retry) := p5
          let b3 ← icmp.same_hop hop unit.requested.next_hop
          if b3 then
            match retry with
            | .At «at» =>
              if core.cmp.impls.OrdU64.max (callNow now) self1.host.now >= «at» then do
                let self2 ← Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked (ipMem R MB) self1
                ok (o, self2)
              else ok (none, self1)
            | .OnLowerProgress => ok (none, self1)
          else do
            let self2 ← Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked (ipMem R MB) self1
            ok (o, self2)) := by
    change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare (ipMem R MB) s now = _
    unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
    rw [call_time_eq, bind_ok, hwakePost.run, bind_ok]
    simp only [lift, bind_ok]
    rw [show { s.host with want_wake := ww1 } = h0 from rfl]
    rw [show (s.host.routes4_len ||| s.host.routes6_len) = (h0.routes4_len ||| h0.routes6_len) from rfl]
    rw [hset_step, bind_ok]
    by_cases hnone : h0r.ident4_wake = 0#u64
    · have idle : h0p = h0r := idIdle (fun due => due.1 (congrArg UScalar.val hnone))
      rw [idle] at hclk
      rw [ite_eq_right (show ¬ (h0r.ident4_wake != 0#u64) = true by simp [hnone]), bind_ok]
      change (Host.path_mtu_clock (ipMem R MB) h0r (callNow now) >>= _) = _
      rw [hclk, bind_tc_ok]; rfl
    · have armed : (h0r.ident4_wake != 0#u64) = true := by simp [hnone]
      rw [ite_eq_left armed]
      obtain ⟨eff, ticked, tick⟩ := host_tick_val (ipMem R MB) h0r (callNow now)
      have tickState (due : identificationDue h0r (callNow now)) :
          h0p = { ticked with ident4_wake := 0#u64 } := by
        obtain ⟨t, ht, eq⟩ := idDue due
        have te : t = eff := UScalar.eq_of_val_eq (by rw [ht, tick.eff_val, hmin, Nat.max_comm])
        rw [eq, te, tick.host_eq]
      have nz : h0r.ident4_wake.val ≠ 0 := fun h => hnone (UScalar.eq_of_val_eq h)
      by_cases hcall : h0r.ident4_wake ≤ callNow now
      · have hs := tickState ⟨nz, Nat.le_trans hcall (Nat.le_max_left _ _)⟩
        rw [ite_eq_left hcall, tick.run, bind_ok]
        change Aeneas.Std.bind (ok _) _ = _
        rw [bind_ok]
        change (Host.path_mtu_clock (ipMem R MB) { ticked with ident4_wake := 0#u64 } (callNow now) >>= _) = _
        rw [← hs, hclk, bind_tc_ok]; rfl
      · by_cases hcur : h0r.ident4_wake ≤ h0r.now
        · have hs := tickState ⟨nz, Nat.le_trans hcur (Nat.le_max_right _ _)⟩
          rw [ite_eq_right hcall, ite_eq_left hcur, tick.run, bind_ok]
          change Aeneas.Std.bind (ok _) _ = _
          rw [bind_ok]
          change (Host.path_mtu_clock (ipMem R MB) { ticked with ident4_wake := 0#u64 } (callNow now) >>= _) = _
          rw [← hs, hclk, bind_tc_ok]; rfl
        · have idle : h0p = h0r := idIdle (by
            intro due
            have hc : ¬ h0r.ident4_wake.val ≤ (callNow now).val := hcall
            have hh : ¬ h0r.ident4_wake.val ≤ h0r.now.val := hcur
            rcases le_max_iff.mp due.2 with h1 | h2
            · exact hc h1
            · exact hh h2)
          rw [idle] at hclk
          rw [ite_eq_right hcall, ite_eq_right hcur, bind_ok]
          change (Host.path_mtu_clock (ipMem R MB) h0r (callNow now) >>= _) = _
          rw [hclk, bind_tc_ok]; rfl
  rw [hset_ok, bind_ok, hexp_ok, bind_ok] at hprep_body
  obtain ⟨o0, hfront, hnil_o, hcons_o⟩ := front_spec (ipMem R MB) s2.host.icmp q2.owed hinv2.owed
  let eff2 := core.cmp.impls.OrdU64.max (callNow now) s2.host.now
  let cleared := { s2 with deferred_at := core.num.U64.MAX, retry := none }
  have hcleared : ¬ DeferredNow cleared now := by
    have clock := hinv2.nowBelowMax
    unfold DeferredNow; change ¬ (none ≠ none ∨ _)
    simp only [ne_eq, not_true_eq_false, false_or]
    change ¬ core.num.U64.MAX.val = max (callNow now).val s2.host.now.val
    rw [show core.num.U64.MAX.val = U64.max by simp [core.num.U64.MAX, U64.max_eq, U64.rMax]]
    exact ne_of_gt (max_lt (by omega) clock)
  rw [hfront, bind_ok] at hprep_body
  let Waits (front : Option (layer.Header (Frame U32))) (next : StackDriven.IpState R MB) : Prop :=
    ∀ unit hop retry, front = some unit → next.retry = some (hop, retry) →
      addrOf hop = addrOf unit.requested.next_hop ∧ RetryPending next now retry
  obtain ⟨o, s3, hprep, hstate, ho_live, ho_dead, ho_empty, hwait⟩ :
      ∃ o s3, (ipLayer R MB).prepare s now = ok (o, s3) ∧
        (s3 = s2 ∨ (s3 = cleared ∧ s2.retry ≠ none ∧ o ≠ none)) ∧
        (¬ DeferredNow s3 now → o = o0) ∧ (DeferredNow s3 now → o = none) ∧
        (o0 = none → o = none) ∧ Waits o0 s3 := by
    cases hfc : o0 with
    | none =>
      exact ⟨none, s2, by simpa only [hfc] using hprep_body, Or.inl rfl, fun _ => rfl,
        fun _ => rfl, fun _ => rfl, fun _ _ _ p => by cases p⟩
    | some hd =>
      rw [hfc] at hprep_body
      cases hretry : s2.retry with
      | none =>
        have defer : DeferredNow s2 now ↔ s2.deferred_at = eff2 := by
          simp only [DeferredNow, hretry, ne_eq, not_true_eq_false, false_or, eff2]
          rw [← core.cmp.impls.OrdU64.max_val]
          exact ⟨UScalar.eq_of_val_eq, fun h => congrArg UScalar.val h⟩
        by_cases blocked : s2.deferred_at = eff2
        · exact ⟨none, s2, by simpa only [hretry, eff2, blocked, ↓reduceIte] using hprep_body,
            Or.inl rfl, fun h => (h (defer.mpr blocked)).elim, fun _ => rfl, fun _ => rfl,
            fun _ _ _ _ r => by rw [hretry] at r; cases r⟩
        · exact ⟨some hd, s2, by simpa only [hretry, eff2, blocked, ↓reduceIte] using hprep_body,
            Or.inl rfl, fun _ => rfl, fun h => (blocked (defer.mp h)).elim, fun h => (nomatch h),
            fun _ _ _ _ r => by rw [hretry] at r; cases r⟩
      | some held =>
        obtain ⟨hop, retry⟩ := held
        have blocked : DeferredNow s2 now := Or.inl (by simp [hretry])
        have offered (h : (ipLayer R MB).prepare s now = ok (some hd, cleared)) :
            ∃ o s3, (ipLayer R MB).prepare s now = ok (o, s3) ∧
              (s3 = s2 ∨ (s3 = cleared ∧ some (hop, retry) ≠ none ∧ o ≠ none)) ∧
              (¬ DeferredNow s3 now → o = some hd) ∧ (DeferredNow s3 now → o = none) ∧
              (some hd = none → o = none) ∧ Waits (some hd) s3 :=
          ⟨some hd, cleared, h, Or.inr ⟨rfl, by simp, by simp⟩, fun _ => rfl, fun h => (hcleared h).elim,
            fun h => (nomatch h), fun _ _ _ _ r => nomatch r⟩
        have waiting (h : (ipLayer R MB).prepare s now = ok (none, s2))
            (same : addrOf hop = addrOf hd.requested.next_hop) (pending : RetryPending s2 now retry) :
            ∃ o s3, (ipLayer R MB).prepare s now = ok (o, s3) ∧
              (s3 = s2 ∨ (s3 = cleared ∧ some (hop, retry) ≠ none ∧ o ≠ none)) ∧
              (¬ DeferredNow s3 now → o = some hd) ∧ (DeferredNow s3 now → o = none) ∧
              (some hd = none → o = none) ∧ Waits (some hd) s3 :=
          ⟨none, s2, h, Or.inl rfl, fun h => (h blocked).elim, fun _ => rfl, fun _ => rfl, fun unit hH hR uEq ret => by
            rw [hretry, Option.some.injEq, Prod.mk.injEq] at ret; obtain ⟨rfl, rfl⟩ := ret
            obtain rfl := Option.some.inj uEq; exact ⟨same, pending⟩⟩
        have hunb : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked (ipMem R MB) s2 = ok cleared :=
          IpEffect.ip_unblocked_effect (ipMem R MB) s2
        simp only [hretry, IpLayerDropTo.same_hop_spec, decide_eq_true_eq, bind_ok] at hprep_body
        cases retry with
        | At target =>
          have hpb : (ipLayer R MB).prepare s now =
              (if addrOf hop = addrOf hd.requested.next_hop then
                (if eff2 ≥ target then do let self2 ← Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked (ipMem R MB) s2; ok (some hd, self2)
                 else ok (none, s2))
               else do let self2 ← Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked (ipMem R MB) s2; ok (some hd, self2)) := hprep_body
          by_cases matching : addrOf hop = addrOf hd.requested.next_hop
          · rw [ite_eq_left matching] at hpb
            by_cases reached : eff2 ≥ target
            · rw [ite_eq_left reached, hunb, bind_ok] at hpb; exact offered hpb
            · rw [ite_eq_right reached] at hpb
              exact waiting hpb matching
                (by have : eff2.val < target.val := Nat.lt_of_not_ge reached; simpa only [RetryPending, eff2, core.cmp.impls.OrdU64.max_val] using this)
          · rw [ite_eq_right matching, hunb, bind_ok] at hpb; exact offered hpb
        | OnLowerProgress =>
          have hpb : (ipLayer R MB).prepare s now =
              (if addrOf hop = addrOf hd.requested.next_hop then ok (none, s2)
               else do let self2 ← Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked (ipMem R MB) s2; ok (some hd, self2)) := hprep_body
          by_cases matching : addrOf hop = addrOf hd.requested.next_hop
          · rw [ite_eq_left matching] at hpb; exact waiting hpb matching trivial
          · rw [ite_eq_right matching, hunb, bind_ok] at hpb; exact offered hpb
  have hhost : s3.host = s2.host := by rcases hstate with rfl | ⟨rfl, _⟩ <;> rfl
  have hreasm : s3.reasm = s2.reasm := by rcases hstate with rfl | ⟨rfl, _⟩ <;> rfl
  have hinv3 : IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 s3 q2 := by
    rcases hstate with rfl | ⟨rfl, _⟩
    · exact hinv2
    · exact hinv2.with_retry core.num.U64.MAX none
  have hfresh3 : IpSendLast6Fresh r6 s3 := fun hr6 => by rcases hstate with rfl | ⟨rfl, _⟩ <;> exact h2_fresh hr6
  obtain ⟨⟨x, hx, hxs⟩, hpaths2⟩ := h2_grow
  have hnone_nil : o = none → ¬ DeferredNow s3 now → q2.owed = [] := by
    intro ho hd; rw [ho_live hd] at ho
    cases hq2 : q2.owed with
    | nil => rfl
    | cons f rest => obtain ⟨hd, hsome, _⟩ := hcons_o f rest hq2; rw [ho] at hsome; cases hsome
  refine ⟨o, s3, q2, ds, expiredCount, {
    prepare_eq := hprep, inv := hinv3, last6_fresh := hfresh3, v6_inv := hinv6_2
    want_ne_zero := by rw [hhost, h2_ww]; exact hwakePost.ne_zero
    want_arm := by rw [hhost, h2_ww, ← hcall_eq]; exact hwakePost.ne_max
    want_weight := by rw [hhost, h2_ww]; exact hwakePost.weight_le
    want_gt := by rw [hhost, h2_ww, ← hcall_eq]; exact hwakePost.after_now
    want_late := by rw [hhost, h2_ww, ← hcall_eq]; exact hwakePost.late
    want_clear := by rw [hhost, h2_ww, ← hcall_eq]; exact hwakePost.passed
    ident4_wake_eq := by rw [hhost, h2_idw]
    count_eq := by rw [hhost, h2_cnt]
    deferral := by
      rcases hstate with rfl | ⟨rfl, hadRetry, offered⟩
      · exact Or.inl ⟨h2_def, h2_ret⟩
      · exact Or.inr ⟨rfl, rfl, by simpa only [h2_ret] using hadRetry, offered⟩
    retry_wait := fun unit hop retry readable held => by
      rw [hhost, hfront, Result.ok.injEq] at readable; exact hwait unit hop retry readable held
    deferred_none := ho_dead
    now_le := by rw [hhost, ← hcall_eq]; exact h2_now_le
    now_ge := by rw [hhost]; exact h0r_ge.trans (idClockLe.trans (hc_ge.trans (h1_ge.trans h2_now_ge)))
    now_moved_routes := fun hne => by
      have h1 := h0r_routes_now hne
      have h2 : h0r.now.val ≤ s3.host.now.val := by rw [hhost]; exact idClockLe.trans (hc_ge.trans (h1_ge.trans h2_now_ge))
      have h3 : s3.host.now.val ≤ max (callNow now).val s.host.now.val := by rw [hhost]; exact h2_now_le
      rw [← hcall_eq]; omega
    active_eq := by rcases hstate with rfl | ⟨rfl, _⟩ <;> exact h2_act
    owed_len_le := by rw [hhost]; omega
    reasm_sub := fun kr hkr => by rw [← hq1_reasm]; exact h2_sub kr hkr
    earliest_gt := by rw [hreasm, ← hcall_eq]; exact h2_earl_gt
    earliest_late := by rw [hreasm, ← hcall_eq]; exact h2_earl_late
    progress := by rw [← hcall_eq]; rcases hstate with rfl | ⟨rfl, _⟩ <;> exact h2_prog
    none_left := fun ho hdn hleft => by
      have hq2 := hnone_nil ho hdn; rw [hx] at hq2
      have hq1nil := (List.append_eq_nil_iff.mp hq2).1
      have hpos := h1_left hleft; have hlen := hinv1.owed.frames_len; rw [hq1nil] at hlen; simp at hlen; omega
    none_left_deferred := fun hdn hleft => by
      have hpos := h1_left hleft; have hlen1 := hinv1.owed.frames_len; have hlen2 := hinv2.owed.frames_len
      have hq2ne : q2.owed ≠ [] := fun hq2 => by
        rw [hx] at hq2; have hq1nil := (List.append_eq_nil_iff.mp hq2).1
        rw [hq1nil] at hlen1; simp at hlen1; omega
      refine ⟨ho_dead hdn, hq2ne, fun hz => hq2ne ?_⟩
      rw [hhost] at hz; rw [hz] at hlen2; exact List.eq_nil_of_length_eq_zero (by simpa using hlen2)
    owed_nil_none := fun hq2 => ho_empty (hnil_o hq2)
    none_owed_nil := hnone_nil
    front := fun f rest hq2 hdn => by
      obtain ⟨hd, hsome, hl, _, hnh, hby, htos, hleast⟩ := hcons_o f rest hq2
      rw [← ho_live hdn] at hsome
      have hfmem : f ∈ q2.owed := by rw [hq2]; exact List.mem_cons_self
      have hflen : f.bytes.length ≤ c.mtu.val := (hinv2.owedWire f hfmem).1
      refine ⟨hd, hsome, hl, by omega, hnh, hby, htos, hleast, fun h6 => ?_⟩
      cases hq1o : q1.owed with
      | nil =>
        rw [hq1o, List.nil_append] at hx
        have h1280 := hxs f (by rw [← hx, hq2]; exact List.mem_cons_self)
        exact hinv2.paths.fitsCurrentLink6 (q := q2) (k := Whole.key6 f.bytes) rfl
          (by omega) hinv2.pmax.mtu6_floor hinv2.pmax.mtu6_le
      | cons f1 r1 =>
        rw [hq1o, List.cons_append, hq2] at hx; injection hx with hf1 _; subst hf1
        simpa only [hpaths2, Whole.State.cfg6, HostConfig.withLinkMtu6, h2_lm6, h2_pm6] using
          hq1_fits f r1 hq1o h6
    not_due := by rw [← hcall_eq]; exact h2_ndue }⟩

/-- Quiet-end theorem on `IpConfiguredSendInv`: when `Ip.prepare` returns `none`
and `Ip.wake` returns `U64.max` (so `q.owed = []`, `q.reasm = []`,
`want_wake = U64.max`), the layer satisfies `QuietEnd true` unconditionally for
arbitrary live static routes `r4`/`r6`. -/
theorem ipConfiguredSendInv_quiet_end
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State} {w : U64}
    (hinv : IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 s q)
    (hOwedNil : q.owed = []) (hWake : (ipLayer R MB).wake s = ok w) (hMax : w.val = U64.max) :
    q.reasm = [] ∧ s.host.want_wake = core.num.U64.MAX ∧
    s.host.icmp.len = 0#usize ∧ icmp.Icmp.front (ipMem R MB) s.host.icmp = ok none := by
  obtain ⟨w', hwp⟩ := ipConfiguredSendInv_wake_native hinv
  have hweq : w' = w := Result.ok_injective (hwp.wake_eq.symm.trans hWake)
  subst hweq
  obtain ⟨hreasm_nil, hww_max⟩ := hwp.max_idle hOwedNil hMax
  have hlen0 : s.host.icmp.len = 0#usize := UScalar.eq_of_val_eq (by
    have := hinv.owed.frames_len; rw [hOwedNil] at this; simpa using this)
  obtain ⟨o0, hfront, hnil_o, _⟩ := front_spec (ipMem R MB) s.host.icmp q.owed hinv.owed
  rw [hnil_o hOwedNil] at hfront
  exact ⟨hreasm_nil, hww_max, hlen0, hfront⟩

end ConfiguredPrepare

#print axioms ipConfiguredSendInv_prepare_native
#print axioms ipConfiguredSendInv_quiet_end

end StackGlue.Poll
