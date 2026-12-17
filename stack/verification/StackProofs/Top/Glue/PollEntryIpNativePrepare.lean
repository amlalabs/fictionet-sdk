import StackProofs.Top.Glue.PollEntryIpNativePrepareStages

/-! Native `Ip.prepare` refinement over `IpNativeEvolvedRel` across the full
`68..65535` device MTU range, matching the exact `IpNativeAdmittedOperations.prepare`
obligation (`OnTime`, `IpNativePreparedFrameFits` above 1280, `¬ Due`, and
`QuietEnd true`). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV4 IpLayerV6 IpLayerReassemble
open IpLayerFrontFitting IpLayerExpire IpLayerPmtu
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

section NativePrepare

variable {R MB : Usize}

private theorem latest_all_some_native
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : Whole.Six}
    (es : List IpEvolvedEv) (t : Nat)
    (hall : ∀ e ∈ es, ipEvolvedTime c₀ e = some t) (hne : es ≠ []) :
    (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).latest es = t := by
  induction es with
  | nil => exact absurd rfl hne
  | cons e rest ih =>
    have he : (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).time e = some t := hall e List.mem_cons_self
    cases rest with
    | nil => simp [Machines.Rfc.latest, he]
    | cons e2 rest2 =>
      have hih := ih (fun x hx => hall x (List.mem_cons_of_mem _ hx)) (by simp)
      change max (((ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).time e).getD 0)
        ((ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).latest (e2 :: rest2)) = t
      rw [he, hih]; simp

private theorem kept_append_silent_native
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : Whole.Six}
    {l es : List IpEvolvedEv} {h : List IpEv} {st' : IpEvolvedState}
    (hrun : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ es) st')
    (hkept : Kept (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l h)
    (hsil : ∀ e ∈ es, ipEvolvedBelow c₀ e = [] ∧ ipEvolvedAbove c₀ e = [] ∧
      ipEvolvedUp c₀ e = [] ∧ ipEvolvedDown c₀ e = []) :
    Kept (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading (l ++ es) h := by
  refine ⟨⟨st', hrun⟩, ?_, ?_, ?_, ?_⟩
  · simpa [ipNativeEvolvedRfc, Machines.Rfc.ofSteps, List.flatMap_append,
      List.flatMap_eq_nil_iff.mpr (fun e he => (hsil e he).1)] using hkept.below
  · simpa [ipNativeEvolvedRfc, Machines.Rfc.ofSteps, List.flatMap_append,
      List.flatMap_eq_nil_iff.mpr (fun e he => (hsil e he).2.1)] using hkept.above
  · simpa [Machines.Rfc.madeUp, ipNativeEvolvedRfc, Machines.Rfc.ofSteps, List.flatMap_append,
      List.flatMap_eq_nil_iff.mpr (fun e he => (hsil e he).2.2.1)] using hkept.up
  · simpa [Machines.Rfc.madeDown, ipNativeEvolvedRfc, Machines.Rfc.ofSteps, List.flatMap_append,
      List.flatMap_eq_nil_iff.mpr (fun e he => (hsil e he).2.2.2)] using hkept.down

private theorem path_payload6_empty_clock
    (active : Slice Pmtu6) (link : U32) (d : U128) (t1 t2 expiry : U64)
    (hempty : active.length = 0) :
    path_payload6 active link d t1 expiry = path_payload6 active link d t2 expiry := by
  have his : core.slice.Slice.is_empty active = ok true := by
    unfold core.slice.Slice.is_empty; simp [hempty]
  unfold path_payload6
  rw [his, bind_ok, bind_ok]; simp

private theorem wire_injective : ∀ {a b : List U8}, wire a = wire b → a = b
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [wire, List.map_cons, List.cons.injEq] at h
    have hxy : x = y := by
      apply UScalar.eq_of_val_eq
      have hv := congrArg UInt8.toNat h.1
      simpa using hv
    rw [hxy, wire_injective h.2]

private theorem ipHeadFitsAt_of_same_first
    {q1 q2 : icmp.Icmp (IpArena R MB) (Std.Array Cidr4 4#usize) (Std.Array Cidr6 4#usize)
      (Std.Array routes.Route4 8#usize) (Std.Array routes.Route6 8#usize)
      (Std.Array reasm.Slot 4#usize) (Std.Array U8 R) (Std.Array icmp.Message 4#usize)
      (Std.Array U8 MB) (Std.Array PathMtu4 61#usize) (Std.Array Pmtu6 61#usize)}
    {active : Slice Pmtu6} {link : U32} {eff1 eff2 expiry : U64}
    {f : StackBoundary.Frame} {rest1 rest2 : List StackBoundary.Frame}
    (h1 : Owes (ipMem R MB) q1 (f :: rest1))
    (h2 : Owes (ipMem R MB) q2 (f :: rest2))
    (hFit : IpHeadFitsAt (ipMem R MB) q1 active link eff1 expiry)
    (hClock : eff1 = eff2 ∨ active.length = 0) :
    IpHeadFitsAt (ipMem R MB) q2 active link eff2 expiry := by
  rcases hFit with hlen0 | ⟨first1, _, hfirst1, hcheck1, _⟩
  · exfalso; have := h1.frames_len; rw [hlen0] at this; simp at this
  · obtain ⟨first1', hfb1', hw1⟩ := first_bytes_spec (ipMem R MB) q1 f rest1 h1
    obtain ⟨first2, hfb2, hw2⟩ := first_bytes_spec (ipMem R MB) q2 f rest2 h2
    have heq1 : first1' = first1 := Library.ok_inj (hfb1'.symm.trans hfirst1)
    subst heq1
    have hsame : first2 = first1' := Slice.ext first2 first1' (wire_injective (hw2.trans hw1.symm))
    subst hsame
    obtain ⟨o2, hfront2, _, _⟩ := front_spec (ipMem R MB) q2 (f :: rest2) h2
    refine Or.inr ⟨first2, o2, hfb2, ?_, hfront2⟩
    rcases hClock with rfl | hlen
    · exact hcheck1
    · obtain ⟨ofix, hfix, _⟩ := ok_of_spec (Ipv6Write.ipv6_fixed_read Ipv6Walk.C first2)
      simp only [hfix, bind_ok] at hcheck1 ⊢
      cases ofix with
      | none => exact hcheck1
      | some v6 =>
        dsimp only at hcheck1 ⊢
        rw [← path_payload6_empty_clock active link v6.destination eff1 eff2 expiry hlen]
        exact hcheck1

/-- Full native `Ip.prepare` specification over `IpNativeEvolvedCleanRel` across
the entire `68..65535` device MTU range, matching `IpNativeAdmittedOperations.prepare`
verbatim and preserving `IpNativeEvolvedCleanRel`. -/
theorem ipNativeEvolvedCleanRel_prepare_spec
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (now : U64)
    (rel : IpNativeEvolvedCleanRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (hClk : s.host.now.val ≤ callTime now)
    (plain4 : s.host.config.any_ip = false ∨ liveRoutes4 s = []) :
    let m := ipTakes R MB
    let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
    ∃ o s' es, m.LayerInst.prepare s now = ok (o, s') ∧
      IpNativeEvolvedCleanRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es) h ∧
      r.At (r.clock l now) es ∧
      (∀ hd, o = some hd →
        OnTime r l es (r.clock l now) (r.clock l now) ∧
        (1280 < s'.host.config.mtu.val → IpNativePreparedFrameFits c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es) h)) ∧
      (o = none → OnTime r l es (r.clock l now + 1) (r.clock l now) ∧
        ((∃ s'', m.pull s' now = ok (.Nothing, s'')) →
          (∀ w : U64, m.LayerInst.wake s' = ok w → r.clock l now < w.val →
            ¬ r.Due (l ++ es) (r.clock l now)) ∧
          ∀ w : U64, m.LayerInst.wake s' = ok w → w.val = U64.max →
            r.Recoverable (l ++ es) (r.latest (l ++ es)) →
              QuietEnd true m s' (r.Finished (l ++ es)))) := by
  intro m r
  obtain ⟨c, e4, e6, r4, r6, st, atSt, hClean⟩ := rel
  have hinv := atSt.inv
  have hMtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
  have hcall_eq : (callNow now).val = callTime now := callNow_val now
  have hn_le : (callNow now).val ≤ U64.max - 1 := by rw [hcall_eq]; unfold callTime; omega
  have hclk : r.clock l now = (callNow now).val := by
    simp only [Machines.Rfc.clock, r, ← atSt.now_eq, ← hcall_eq]; omega
  have hnow_le_call : s.host.now.val ≤ (callNow now).val := by rw [hcall_eq]; exact hClk
  have hmax64 : core.num.U64.MAX.val = U64.max := by simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
  obtain ⟨o, s3, st1, st2, E, sp⟩ := ipNativeEvolvedCleanRel_prepare_stages (plain4 := by
    rw [← atSt.inv.cfgEq, ← atSt.inv.routes4Take]; exact plain4) now atSt hClean hClk
  obtain ⟨es, st_fin, hAtFin, hCleanFin, hAt_es, hFinOwed, hFinReasm⟩ :
      ∃ es st_fin,
        IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s3 (l ++ es) h st_fin ∧
        IpNativeStaticRoutes4Clean e4 r4 s3 st_fin.q.paths ∧
        r.At (r.clock l now) es ∧
        st_fin.q.owed = st2.q.owed ∧ st_fin.q.reasm = st2.q.reasm := by
    by_cases hstill : s3.host.now = s.host.now ∧ E = []
    · have hE_nil : E = [] := hstill.2
      have hnow_same : s3.host.now = s.host.now := hstill.1
      have haged_same : st2.q.aged = s3.host.now.val := by
        rw [sp.aged_nil hE_nil, hnow_same]; exact atSt.aged
      have hrun_nil : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeEvolvedStep c₀) (l ++ []) st2 := by
        simpa [hE_nil] using sp.runs_E
      have hrunInit_nil : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ []) st2 :=
        runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hrun_nil
      exact ⟨[], st2, {
        cfgBase := by rw [sp.same.settings c₀, sp.meta_eq.1]; exact atSt.cfgBase
        addrs4Eq := sp.meta_eq.2.1.trans atSt.addrs4Eq
        routes4Eq := sp.meta_eq.2.2.1.trans atSt.routes4Eq
        routes6Eq := sp.meta_eq.2.2.2.1.trans atSt.routes6Eq
        runs := hrun_nil, inv := sp.inv3, v6_entries := sp.inv6_2
        kept := kept_append_silent_native hrunInit_nil atSt.kept (fun _ hm => nomatch hm)
        now_eq := by rw [List.append_nil, hnow_same]; exact atSt.now_eq
        aged := haged_same }, sp.clean3, (fun _ hm => nomatch hm), rfl, rfl⟩
    · have hs3_call : s3.host.now = callNow now := by
        by_cases hEne : E = []
        · rcases sp.now_or with hs | hc
          · exact absurd ⟨hs, hEne⟩ hstill
          · exact hc
        · exact sp.moves_now hEne
      obtain ⟨k4, k6, q_fin, hStepAge, hInvFin, hqFinEq⟩ :=
        sp.inv3.age_step (callNow now).val (by rw [← hs3_call]; exact sp.inv3.agedLe) (by rw [hs3_call])
      let ageEv : IpEvolvedEv := .normal (.age (callNow now).val k4 k6)
      let es := E ++ [ageEv]
      let st_fin : IpEvolvedState := { st2 with q := q_fin }
      have hStepNat : IpNativeEvolvedStep c₀ st2 ageEv st_fin :=
        ⟨q_fin, (Whole.hostStep_iff (by simp [Whole.Ev.Reconfig])).2 (by
          change Whole.Step (st2.hostConfig c₀) ipChoices st2.q _ q_fin; rw [sp.hostConfig2]; exact hStepAge), rfl⟩
      have hrun_fin : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeEvolvedStep c₀) (l ++ es) st_fin := by
        rw [show l ++ es = (l ++ E) ++ [ageEv] by simp [es, List.append_assoc]]
        exact sp.runs_E.snoc hStepNat
      have hrunInit_fin : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ es) st_fin :=
        runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hrun_fin
      have hsil_es : ∀ e ∈ es, ipEvolvedBelow c₀ e = [] ∧ ipEvolvedAbove c₀ e = [] ∧
          ipEvolvedUp c₀ e = [] ∧ ipEvolvedDown c₀ e = [] ∧ ipEvolvedTime c₀ e = some (callNow now).val := by
        intro e he
        rcases List.mem_append.mp he with h1 | h2
        · exact sp.sil_E e h1
        · simp only [List.mem_singleton] at h2; subst h2; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      have hAt_fin : r.At (r.clock l now) es := fun e he t' ht' => by
        have := (hsil_es e he).2.2.2.2
        change ipEvolvedTime c₀ e = some t' at ht'
        rw [this, Option.some.injEq] at ht'; rw [← ht', hclk]
      have hnow_fin : s3.host.now.val = r.latest (l ++ es) := by
        rw [IpLayerTop.latest_append, ← atSt.now_eq,
          latest_all_some_native es (callNow now).val (fun e he => (hsil_es e he).2.2.2.2) (by simp [es]),
          hs3_call]; omega
      exact ⟨es, st_fin, {
        cfgBase := by
          show c = { st2.settings c₀ with gateway4 := st2.gateway4, gateway6 := c.gateway6 }
          rw [sp.same.settings c₀, sp.meta_eq.1]; exact atSt.cfgBase
        addrs4Eq := sp.meta_eq.2.1.trans atSt.addrs4Eq
        routes4Eq := sp.meta_eq.2.2.1.trans atSt.routes4Eq
        routes6Eq := sp.meta_eq.2.2.2.1.trans atSt.routes6Eq
        runs := hrun_fin, inv := hInvFin
        v6_entries := by dsimp only [st_fin]; rw [hqFinEq]; exact sp.inv6_2
        kept := kept_append_silent_native hrunInit_fin atSt.kept (fun e he => ⟨(hsil_es e he).1, (hsil_es e he).2.1, (hsil_es e he).2.2.1, (hsil_es e he).2.2.2.1⟩)
        now_eq := hnow_fin
        aged := by dsimp only [st_fin]; rw [hqFinEq, hs3_call] },
        sp.clean3.of_same_redir_routes rfl (by dsimp only [st_fin]; rw [hqFinEq]),
        hAt_fin, by dsimp only [st_fin]; rw [hqFinEq], by dsimp only [st_fin]; rw [hqFinEq]⟩
  have hOnTime0 : OnTime r l es (r.clock l now) (r.clock l now) :=
    ipNativeEvolved_onTime_of_runs atSt.runsInit (fun k r0 hm _ => hinv.sound k r0 hm)
      hAtFin.runsInit hAtFin.inv.heldNone (fun f hf => by rw [← hMtu]; exact hAtFin.inv.owedWire f hf) hAt_es
  refine ⟨o, s3, es, sp.prep_ok, ⟨c, e4, e6, r4, r6, st_fin, hAtFin, hCleanFin⟩, hAt_es, ?_, ?_⟩
  · -- `o = some hd`: `OnTime` and `1280 < mtu → IpNativePreparedFrameFits`.
    intro hd ho
    refine ⟨hOnTime0, fun hgt1280 => ?_⟩
    cases hq1 : st1.q.owed with
    | nil =>
      -- Head frame came from `Ip.expire`, so its wire length is `≤ 1280 < mtu`.
      obtain ⟨extra, hextra_eq, hextra_le⟩ := sp.owed_extra
      rw [hq1, List.nil_append] at hextra_eq
      cases hq2 : st2.q.owed with
      | nil =>
        have hnone := sp.o_nil_if_owed_nil hq2; rw [ho] at hnone; cases hnone
      | cons f rest =>
        have hf1280 : f.bytes.length ≤ 1280 := hextra_le f (by rw [← hextra_eq, hq2]; exact List.mem_cons_self)
        intro c' e4' e6' r4' r6' state' related' frame rest' hq' _
        obtain ⟨fb1, hfb1, hw1⟩ := first_bytes_spec (ipMem R MB) s3.host.icmp f rest (hq2 ▸ sp.inv3.owed)
        obtain ⟨fb2, hfb2, hw2⟩ := first_bytes_spec (ipMem R MB) s3.host.icmp frame rest' (hq' ▸ related'.inv.owed)
        have hfbEq : fb1 = fb2 := Library.ok_inj (hfb1.symm.trans hfb2)
        have hbytesEq : frame.bytes = f.bytes := by rw [← hw2, ← hfbEq, hw1]
        have hmtu' : 1280 < c'.mtu.val := by rwa [related'.inv.cfgEq] at hgt1280
        have hfits := related'.inv.paths.fitsCurrentLink6 (q := state'.q) (k := Whole.key6 frame.bytes) rfl
          (show frame.bytes.length ≤ min c'.mtu.val 1280 by rw [hbytesEq]; omega)
          related'.inv.pmax.mtu6_floor related'.inv.pmax.mtu6_le
        rw [related'.hostConfig_eq]; exact Nat.le_min.mp hfits
    | cons f rest =>
      -- Head frame survived `Host.settle_owed` (`IpHeadFitsAt`).
      obtain ⟨q1, entries, active, how1, hEnt3, hAct3, hFits1, hClock⟩ := sp.head_fit f rest hq1
      obtain ⟨extra, hextra_eq, _⟩ := sp.owed_extra
      have how2 : Owes (ipMem R MB) s3.host.icmp (f :: (rest ++ extra)) := by
        have h := sp.inv3.owed; rw [hextra_eq, hq1, List.cons_append] at h; exact h
      have hFits3 : IpHeadFitsAt (ipMem R MB) s3.host.icmp active s3.host.payload_max.2
          s3.host.now s3.host.config.path_mtu_expiry_ms.2 :=
        ipHeadFitsAt_of_same_first how1 how2 hFits1 hClock
      intro c' e4' e6' r4' r6' state' rel' frame rest' hq' hv6'
      exact ipNativePreparedFrameFits_of_head_check hEnt3 hAct3 hFits3 rel' frame rest' hq' hv6'
  · -- `o = none`: `OnTime (clock + 1)`, `¬ Due`, and `QuietEnd true`.
    intro _
    refine ⟨fun hrec => ?_, fun _ => ⟨fun _ _ _ hdue => hdue, fun w hw_ok hw_max hrec => ?_⟩⟩
    · have hrec1 := hOnTime0 hrec
      obtain ⟨hlog1, _⟩ := ipNativeEvolved_not_overdue_of_recoverable hAtFin.runsInit
        (fun k r0 hm _ => hAtFin.inv.sound k r0 hm) (r.clock l now) hrec1
      refine ipNativeEvolved_recoverable_of_not_overdue hAtFin.runsInit hlog1 hAtFin.inv.heldNone
        (fun f hf => by rw [← hMtu]; exact hAtFin.inv.owedWire f hf) (r.clock l now + 1) ?_
      rintro ⟨k0, r0, hm0, _, hlt0⟩
      rw [hAtFin.hostConfig_eq, show timeout (hostOf c e4 e6 st_fin.groups4 st_fin.groups6) k0 =
        timeout (hostOf c e4 e6 st2.groups4 st2.groups6) k0 by cases k0 <;> rfl] at hlt0
      have hnd := sp.not_due (k0, r0) (by rw [← hFinReasm]; exact hm0)
      dsimp only at hnd; rw [hclk] at hlt0; omega
    · obtain ⟨w0, hwk⟩ := ipNativeEvolvedInv_wake_native hAtFin.inv
      have hw0_ok : m.LayerInst.wake s3 = ok w0 := hwk.wake_eq
      rw [hw_ok, Result.ok.injEq] at hw0_ok; subst hw0_ok
      show QuietEnd true m s3 (r.Finished (l ++ es))
      by_cases hnil_q : st_fin.q.owed = []
      · have hlog1 := (ipNativeEvolved_not_overdue_of_recoverable hAtFin.runsInit
          (fun k r0 hm _ => hAtFin.inv.sound k r0 hm) (r.latest (l ++ es)) hrec).1
        exact Or.inl (ipNativeEvolved_finished_of_nil hAtFin.runsInit hlog1 hnil_q
          (hwk.max_idle hnil_q hw_max).1 hAtFin.inv.heldNone)
      · have hpos : 0 < U64.max := by simp [U64.max, U64.numBits]
        cases hret3 : s3.retry with
        | none =>
          exfalso
          by_cases hl : IpEffect.DeferredLive s3
          · have := (hwk.owed_deferred hnil_q hret3 hl).2; omega
          · have := hwk.owed_zero hnil_q hret3 hl; omega
        | some _ =>
          obtain ⟨w1, hwk1⟩ := ipNativeEvolvedInv_wake_native (hAtFin.inv.with_retry core.num.U64.MAX none)
          have hz := hwk1.owed_zero hnil_q rfl (fun hl => hl.1 hmax64)
          exact Or.inr ⟨_, w1, IpEffect.ip_unblocked_effect (ipMem R MB) s3, hwk1.wake_eq, by omega⟩

/-- Exact `IpNativeAdmittedOperations.prepare` specialization on plain
`IpNativeEvolvedRel` across the full `68..65535` device MTU range whenever no
IPv4 static routes are installed (`s.host.routes4_len = 0#usize`). -/
theorem ipNativeEvolvedRel_prepare_spec_of_routes4_empty
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (now : U64)
    (rel : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (hClk : s.host.now.val ≤ callTime now)
    (hr4Empty : s.host.routes4_len = 0#usize) :
    let m := ipTakes R MB
    let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
    let Rel := IpNativeEvolvedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor
    ∃ o s' es, m.LayerInst.prepare s now = ok (o, s') ∧
      Rel s' (l ++ es) h ∧ r.At (r.clock l now) es ∧
      (∀ hd, o = some hd →
        OnTime r l es (r.clock l now) (r.clock l now) ∧
        (1280 < s'.host.config.mtu.val → IpNativePreparedFrameFits c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es) h)) ∧
      (o = none → OnTime r l es (r.clock l now + 1) (r.clock l now) ∧
        ((∃ s'', m.pull s' now = ok (.Nothing, s'')) →
          (∀ w : U64, m.LayerInst.wake s' = ok w → r.clock l now < w.val →
            ¬ r.Due (l ++ es) (r.clock l now)) ∧
          ∀ w : U64, m.LayerInst.wake s' = ok w → w.val = U64.max →
            r.Recoverable (l ++ es) (r.latest (l ++ es)) →
              QuietEnd true m s' (r.Finished (l ++ es)))) := by
  obtain ⟨o, s', es, hprep, hclean', hAt, hSome, hNone⟩ :=
    ipNativeEvolvedCleanRel_prepare_spec (plain4 := .inr (by simp [liveRoutes4, hr4Empty])) now (IpNativeEvolvedCleanRel.of_routes4_empty rel hr4Empty) hClk
  exact ⟨o, s', es, hprep, hclean'.toNative, hAt, hSome, hNone⟩

end NativePrepare

#print axioms ipNativeEvolvedCleanRel_prepare_spec
#print axioms ipNativeEvolvedRel_prepare_spec_of_routes4_empty

end StackGlue.Poll
