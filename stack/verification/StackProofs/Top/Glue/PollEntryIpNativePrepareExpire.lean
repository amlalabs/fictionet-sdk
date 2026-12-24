import StackProofs.Top.Glue.PollEntryIpNativeStepSettings
import StackProofs.Top.Glue.PollEntryIpNativePrepareExpire4
import StackProofs.Top.Glue.PollEntryIpNativePrepareExpire6
import StackProofs.Top.Glue.PollEntryIpConfiguredExpire

/-! Full native `Ip.expire` loop specification over `IpNativeEvolvedInv` across
the entire `68..65535` device MTU range, emitting exact silent timed
`IpEvolvedStep` traces. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV4 IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

section NativePrepareExpire

variable {R MB : Usize}

/-- Postcondition of `Ip.expire` over `IpNativeEvolvedInv` with exact silent timed
`IpEvolvedStep` trace `es`. -/
structure NativeExpirePost
    (c₀ c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6)
    (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (st : IpEvolvedState) (eff : U64)
    (s' : StackDriven.IpState R MB) (st' : IpEvolvedState) (es : List IpEvolvedEv) : Prop where
  run : Ip.expire (ipMem R MB) s eff = ok s'
  runs : Machines.Rfc.Runs (· = st) (IpEvolvedStep c₀) es st'
  silent : ∀ e ∈ es, ipEvolvedBelow c₀ e = [] ∧ ipEvolvedAbove c₀ e = [] ∧
    ipEvolvedUp c₀ e = [] ∧ ipEvolvedDown c₀ e = [] ∧ ipEvolvedTime c₀ e = some eff.val
  sameMeta : st'.gateway4 = st.gateway4 ∧ st'.addrs4 = st.addrs4 ∧
    st'.routes4 = st.routes4 ∧ st'.routes6 = st.routes6 ∧ st'.q.six = st.q.six ∧
    st'.q.aged = st.q.aged ∧ st'.q.paths = st.q.paths
  inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s' st'.q
  inv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) st'.q.reasm
  redir_eq : redirOf s'.host = redirOf s.host
  pmtu6_eq : s'.host.pmtu6 = s.host.pmtu6
  has_pmtu6_eq : s'.host.has_pmtu6 = s.host.has_pmtu6
  path_mtu_entries_eq : s'.host.path_mtu_entries = s.host.path_mtu_entries
  payload_max_eq : s'.host.payload_max = s.host.payload_max
  config_eq : s'.host.config = s.host.config
  deferred_eq : s'.deferred_at = s.deferred_at
  retry_eq : s'.retry = s.retry
  none_expired : es = [] → s' = s ∧ st' = st
  now_eq : es ≠ [] → s'.host.now = eff
  not_due : ∀ kr ∈ st'.q.reasm, eff.val < kr.2.deadline
  owed_grows : ∃ extra, st'.q.owed = st.q.owed ++ extra ∧ ∀ f ∈ extra, f.bytes.length ≤ 1280
  /-- Each event ends a reassembly of the table before, past its deadline. -/
  swept : ReasmSweep eff.val s st s' st' (es.map (·.reasmEnd))

private theorem ipNativeEvolvedInv_expire_loop
    {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    (hMtu : c.mtu = c₀.mtu)
    (eff : U64)
    (noTie : Routes4NoBcastTie e4 r4)
    (plain4 : c.any_ip = false ∨ r4 = []) :
    ∀ (fuel : Nat) (s : StackDriven.IpState R MB) (st : IpEvolvedState) (atIdx : Usize),
      atIdx.val ≤ s.reasm.count.val → s.reasm.count.val - atIdx.val ≤ fuel →
      st.hostConfig c₀ = hostOf c e4 e6 g4 g6 →
      st.routes4 = r4 → st.routes6 = r6 →
      IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s st.q →
      ReasmV6Inv (hostOf c e4 e6 g4 g6) st.q.reasm →
      (r4 = [] ∨ NoStaleRoute4 (redirOf s.host) st.q.paths) →
      (∀ kr ∈ st.q.reasm, ¬ ∃ n z, Finished kr.2 n z) →
      s.host.now.val ≤ eff.val → eff.val < U64.max →
      (∀ ss, (ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss →
        ∀ j, j < atIdx.val → ∀ (hjl : j < ss.val.length), (ss.val[j]'hjl).phase.isActive = true →
          eff.val < (ss.val[j]'hjl).first.val + (ss.val[j]'hjl).timeout_ms.val) →
      ∃ (s' : StackDriven.IpState R MB) (st' : IpEvolvedState) (es : List IpEvolvedEv),
        Ip.expire_loop (ipMem R MB) s eff atIdx =
          ok (s'.host, s'.reasm.memory, s'.reasm.slots, s'.reasm.count, s'.reasm.data_max,
              s'.reasm.holding, s'.reasm.earliest, s'.deferred_at, s'.retry, s'.failed_v6) ∧
        Machines.Rfc.Runs (· = st) (IpEvolvedStep c₀) es st' ∧
        (∀ e ∈ es, ipEvolvedBelow c₀ e = [] ∧ ipEvolvedAbove c₀ e = [] ∧
          ipEvolvedUp c₀ e = [] ∧ ipEvolvedDown c₀ e = [] ∧ ipEvolvedTime c₀ e = some eff.val) ∧
        (st'.gateway4 = st.gateway4 ∧ st'.addrs4 = st.addrs4 ∧ st'.routes4 = st.routes4 ∧
          st'.routes6 = st.routes6 ∧ st'.q.six = st.q.six ∧ st'.q.aged = st.q.aged ∧ st'.q.paths = st.q.paths) ∧
        IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s' st'.q ∧
        ReasmV6Inv (hostOf c e4 e6 g4 g6) st'.q.reasm ∧
        redirOf s'.host = redirOf s.host ∧
        s'.host.pmtu6 = s.host.pmtu6 ∧ s'.host.has_pmtu6 = s.host.has_pmtu6 ∧
        s'.host.path_mtu_entries = s.host.path_mtu_entries ∧
        s'.host.payload_max = s.host.payload_max ∧ s'.host.config = s.host.config ∧
        s'.deferred_at = s.deferred_at ∧ s'.retry = s.retry ∧
        (es = [] → s' = s ∧ st' = st) ∧ (es ≠ [] → s'.host.now = eff) ∧
        (∀ ss, (ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s'.reasm.slots = ok ss →
          ∀ j, j < s'.reasm.count.val → ∀ (hjl : j < ss.val.length), (ss.val[j]'hjl).phase.isActive = true →
            eff.val < (ss.val[j]'hjl).first.val + (ss.val[j]'hjl).timeout_ms.val) ∧
        (∃ extra, st'.q.owed = st.q.owed ++ extra ∧ ∀ f ∈ extra, f.bytes.length ≤ 1280) ∧
        ReasmSweep eff.val s st s' st' (es.map (·.reasmEnd)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro s st atIdx hle hdiff _ _ _ hinv hinv6 _ _ _ _ hscan
    have hcond : ¬ (atIdx < s.reasm.count) := by show ¬ (atIdx.val < s.reasm.count.val); omega
    have hat_eq : atIdx.val = s.reasm.count.val := by omega
    exact ⟨s, st, [], by rw [Ip.expire_loop]; simp only [hcond, ↓reduceIte],
      .nil rfl, (fun _ h => nomatch h), ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      hinv, hinv6, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun h => absurd rfl h,
      fun ss hss j hj hjl hact => hscan ss hss j (by omega) hjl hact, ⟨[], by simp, fun _ h => nomatch h⟩, .refl⟩
  | succ fuel ih =>
    intro s st atIdx hle hdiff hHost hR4 hR6 hinv hinv6 noStale hunf_all hnow_le heff_lt hscan
    by_cases hcond : atIdx < s.reasm.count
    · have hat_lt : atIdx.val < s.reasm.count.val := hcond
      obtain ⟨rcfg, hreasm⟩ := hinv.reasm
      obtain ⟨ss, bs, hsl⟩ := hreasm.wf.memSlices
      have hss := hsl.slots_ref; have hbs := hsl.memory_ref
      obtain ⟨hvl, b, hexp_ok, hb_iff⟩ := reasm_expired_wf_spec (ipMem R MB) s.reasm atIdx eff hreasm.wf hat_lt ss hss
      have hscan_after : ∀ (r1 : reasm.Reassembly (IpArena R MB) (Std.Array Cidr4 4#usize) (Std.Array Cidr6 4#usize)
            (Std.Array routes.Route4 8#usize) (Std.Array routes.Route6 8#usize)
            (Std.Array reasm.Slot 4#usize) (Std.Array U8 R) (Std.Array icmp.Message 4#usize)
            (Std.Array U8 MB) (Std.Array PathMtu4 61#usize) (Std.Array Pmtu6 61#usize)),
          (∀ ss1, (ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r1.slots = ok ss1 →
            ss1.val = ss.val.set atIdx.val { ss.val[atIdx.val]'hvl with phase := .Free }) →
          ∀ ss1, (ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r1.slots = ok ss1 →
            ∀ j, j < atIdx.val + 1 → ∀ (hjl : j < ss1.val.length), (ss1.val[j]'hjl).phase.isActive = true →
              eff.val < (ss1.val[j]'hjl).first.val + (ss1.val[j]'hjl).timeout_ms.val := by
        intro r1 hfree_sl ss1 hss1 j hj hjl hact
        have hset := hfree_sl ss1 hss1
        have hlen1 : ss1.val.length = ss.val.length := by rw [hset, List.length_set]
        by_cases hjeq : j = atIdx.val
        · subst hjeq; simp only [hset, List.getElem_set_self] at hact; cases hact
        · have hjl0 : j < ss.val.length := by omega
          have helem : ss1.val[j]'hjl = ss.val[j]'hjl0 := by simp only [hset, List.getElem_set_ne (Ne.symm hjeq)]
          rw [helem] at hact ⊢; exact hscan ss hss j (by omega) hjl0 hact
      obtain ⟨s1, st1, es1, hstep_ok, hruns1, hsil1, hmeta1, hinv1, hinv6_1, hred1, hunf1, hcnt1,
          hpm6_1, hhp6_1, hpme_1, hpmax_1, hcfg_1, hdef1, hret1, hnow1_le, hnil1, hcons1, hscan1, hextra1, hswept1⟩ :
          ∃ s1 st1 es1,
            (do let b0 ← reasm.Reassembly.expired (ipMem R MB) s.reasm atIdx eff
                if b0 then Ip.end_slot (ipMem R MB) s atIdx eff else ok s) = ok s1 ∧
            Machines.Rfc.Runs (· = st) (IpEvolvedStep c₀) es1 st1 ∧
            (∀ e ∈ es1, ipEvolvedBelow c₀ e = [] ∧ ipEvolvedAbove c₀ e = [] ∧
              ipEvolvedUp c₀ e = [] ∧ ipEvolvedDown c₀ e = [] ∧ ipEvolvedTime c₀ e = some eff.val) ∧
            (st1.gateway4 = st.gateway4 ∧ st1.addrs4 = st.addrs4 ∧ st1.routes4 = st.routes4 ∧
              st1.routes6 = st.routes6 ∧ st1.q.six = st.q.six ∧ st1.q.aged = st.q.aged ∧ st1.q.paths = st.q.paths) ∧
            IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s1 st1.q ∧
            ReasmV6Inv (hostOf c e4 e6 g4 g6) st1.q.reasm ∧
            redirOf s1.host = redirOf s.host ∧
            (∀ kr ∈ st1.q.reasm, ¬ ∃ n z, Finished kr.2 n z) ∧
            s1.reasm.count = s.reasm.count ∧
            s1.host.pmtu6 = s.host.pmtu6 ∧ s1.host.has_pmtu6 = s.host.has_pmtu6 ∧
            s1.host.path_mtu_entries = s.host.path_mtu_entries ∧
            s1.host.payload_max = s.host.payload_max ∧ s1.host.config = s.host.config ∧
            s1.deferred_at = s.deferred_at ∧ s1.retry = s.retry ∧
            s1.host.now.val ≤ eff.val ∧
            (es1 = [] → s1 = s ∧ st1 = st) ∧ (es1 ≠ [] → s1.host.now = eff) ∧
            (∀ ss1, (ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s1.reasm.slots = ok ss1 →
              ∀ j, j < atIdx.val + 1 → ∀ (hjl : j < ss1.val.length), (ss1.val[j]'hjl).phase.isActive = true →
                eff.val < (ss1.val[j]'hjl).first.val + (ss1.val[j]'hjl).timeout_ms.val) ∧
            (∃ extra, st1.q.owed = st.q.owed ++ extra ∧ ∀ f ∈ extra, f.bytes.length ≤ 1280) ∧
            ReasmSweep eff.val s st s1 st1 (es1.map (·.reasmEnd)) := by
        cases hb : b with
        | false =>
          rw [hb] at hexp_ok hb_iff
          refine ⟨s, st, [], by rw [hexp_ok, bind_ok]; simp,
            .nil rfl, (fun _ h => nomatch h), ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
            hinv, hinv6, rfl, hunf_all, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hnow_le,
            fun _ => ⟨rfl, rfl⟩, fun h => absurd rfl h, ?_, ⟨[], by simp, fun _ h => nomatch h⟩, .refl⟩
          intro ss1 hss1 j hj hjl hact
          have heq_ss : ss1 = ss := Result.ok_injective (hss1.symm.trans hss); subst ss1
          by_cases hjeq : j = atIdx.val
          · subst hjeq
            have hnot := (mt hb_iff.mpr) (by decide)
            push Not at hnot; exact hnot hact
          · exact hscan ss hss j (by omega) hjl hact
        | true =>
          rw [hb] at hexp_ok hb_iff
          obtain ⟨hsl_act, hdue_sl⟩ := hb_iff.mp rfl
          obtain ⟨_, hact_q, _⟩ := hreasm.matchSlices ss bs hss hbs
          obtain ⟨r_ent, hentry⟩ := hact_q atIdx.val hat_lt hvl hsl_act
          have hexp_rfc : r_ent.deadline ≤ eff.val := by
            rw [hentry.2.timeoutEq, ← hentry.2.firstEq]; exact hdue_sl
          have hunf_ent := hunf_all _ hentry.1
          cases hv : (ss.val[atIdx.val]'hvl).key.version with
          | V4 =>
            obtain ⟨h1, r1, owe, ev, hp⟩ := ipNativeEvolvedInv_end_slot4_of_noBcastTie (plain4 := plain4) hHost hMtu hR4 hR6
              hinv noStale noTie atIdx eff hnow_le heff_lt hat_lt ss bs hss hbs hvl hsl_act hv r_ent hentry.1
              hunf_ent hexp_rfc hreasm hentry.2
            let q1 : Whole.State :=
              { st.q with
                owed := st.q.owed ++ owe
                reasm := st.q.reasm.filter (fun p => decide (p.1 ≠ keyOf (ss.val[atIdx.val]'hvl).key)) }
            exact ⟨{ s with host := h1, reasm := r1 }, { st with q := q1 }, [ev],
              by rw [hexp_ok, bind_ok, ite_eq_left rfl]; exact hp.run,
              (Machines.Rfc.Runs.nil (init := (· = st)) rfl).snoc hp.step,
              (fun e he => by simp only [List.mem_singleton] at he; subst he; exact hp.silent),
              ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
              hp.inv, reasmV6Inv_filter hinv6 _,
              hp.redir_eq,
              fun kr hkr => hunf_all kr (List.mem_filter.mp hkr).1,
              hp.count, hp.pmtu6_eq, hp.has_pmtu6_eq, hp.path_mtu_entries_eq, hp.payload_max_eq, hp.config_eq,
              rfl, rfl, by simp [hp.now_eq], (fun h => nomatch h), (fun _ => hp.now_eq),
              hscan_after r1 hp.slots_free, ⟨owe, rfl, hp.owe_size⟩,
              .one hreasm.pairwise hp.count hp.data_max hp.holding rfl rfl rfl hp.ends hentry.1 hexp_rfc
                fun _ => hp.limit_last⟩
          | V6 =>
            obtain ⟨h1, r1, owe, hp⟩ := ipNativeEvolvedInv_end_slot6 hHost hinv hinv6 atIdx eff hnow_le heff_lt
              hat_lt ss bs hss hbs hvl hsl_act hv r_ent hentry.1 hunf_ent hexp_rfc hreasm hentry.2
            have hred1 : redirOf h1 = redirOf s.host := by
              unfold redirOf
              rw [hp.core.redirect4_set, hp.core.redirect4_src, hp.core.redirect4_dst,
                hp.core.redirect4_tos, hp.core.redirect4_gw]
            let q1 : Whole.State :=
              { st.q.owe st.q.paths owe with
                reasm := st.q.reasm.filter (fun p => decide (p.1 ≠ keyOf (ss.val[atIdx.val]'hvl).key))
                errors6 := st.q.errors6 ++ (owe.map (fun _ => eff.val)).toList }
            exact ⟨{ s with host := h1, reasm := r1 }, { st with q := q1 },
              [.normal (.expireReasm6 eff.val (keyOf (ss.val[atIdx.val]'hvl).key) owe)],
              by rw [hexp_ok, bind_ok, ite_eq_left rfl]; exact hp.run,
              (Machines.Rfc.Runs.nil (init := (· = st)) rfl).snoc hp.step,
              (fun e he => by simp only [List.mem_singleton] at he; subst he; exact ⟨rfl, rfl, rfl, rfl, rfl⟩),
              ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
              hp.inv, reasmV6Inv_filter hinv6 _,
              hred1,
              fun kr hkr => hunf_all kr (List.mem_filter.mp hkr).1,
              hp.count, hp.core.pmtu6, hp.core.has_pmtu6, hp.core.path_mtu_entries,
              hp.core.payload_max, hp.core.config, rfl, rfl, by simp [hp.core.now],
              (fun h => nomatch h), (fun _ => hp.core.now),
              hscan_after r1 hp.slots_free,
              ⟨owe.toList, rfl, fun f hf => hp.owe_size f (by
                cases owe with | none => cases hf | some g => simp only [Option.toList_some, List.mem_singleton] at hf; subst hf; rfl)⟩,
              .one hreasm.pairwise hp.count hp.data_max hp.holding rfl rfl rfl rfl hentry.1 hexp_rfc
                fun only4 => absurd (by unfold keyOf; rw [hv]) (only4 _ _ _)⟩
      obtain ⟨nextIdx, hadd, hnext_val⟩ := ok_of_spec
        (Usize.add_spec (x := atIdx) (y := 1#usize) (by clear * - hat_lt; scalar_tac))
      have hnext_v : nextIdx.val = atIdx.val + 1 := by simpa using hnext_val
      have hHost1 : st1.hostConfig c₀ = hostOf c e4 e6 g4 g6 :=
        ((ipNativeEvolvedRuns_same hruns1 fun e he => ⟨_, (hsil1 e he).2.2.2.2⟩).hostConfig hmeta1.1 hmeta1.2.1 hmeta1.2.2.2.2.1).trans hHost
      obtain ⟨s2, st2, es2, hloop2, hruns2, hsil2, hmeta2, hinv2, hinv6_2, hred2,
          hpm6_2, hhp6_2, hpme_2, hpmax_2, hcfg_2, hdef2, hret2, hnil2, hcons2, hscan2, hextra2, hswept2⟩ :=
        ih s1 st1 nextIdx (by rw [hcnt1, hnext_v]; omega) (by rw [hcnt1, hnext_v]; omega)
          hHost1 (hmeta1.2.2.1.trans hR4) (hmeta1.2.2.2.1.trans hR6)
          hinv1 hinv6_1 (by rw [hred1, hmeta1.2.2.2.2.2.2]; exact noStale) hunf1 hnow1_le heff_lt (by rw [hnext_v]; exact hscan1)
      have hruns12 : Machines.Rfc.Runs (· = st) (IpEvolvedStep c₀) (es1 ++ es2) st2 := by
        have hlift : ∀ l2 st2', Machines.Rfc.Runs (· = st1) (IpEvolvedStep c₀) l2 st2' →
            Machines.Rfc.Runs (· = st) (IpEvolvedStep c₀) (es1 ++ l2) st2' := by
          intro l2 st2' hr
          induction hr with
          | nil hi => subst hi; simpa using hruns1
          | snoc _ hs ih2 => rw [← List.append_assoc]; exact ih2.snoc hs
        exact hlift es2 st2 hruns2
      obtain ⟨x1, hx1, hxs1⟩ := hextra1
      obtain ⟨x2, hx2, hxs2⟩ := hextra2
      refine ⟨s2, st2, es1 ++ es2, ?_, hruns12,
        (fun e he => by rcases List.mem_append.mp he with h1 | h2; exact hsil1 e h1; exact hsil2 e h2),
        ⟨hmeta2.1.trans hmeta1.1, hmeta2.2.1.trans hmeta1.2.1, hmeta2.2.2.1.trans hmeta1.2.2.1,
         hmeta2.2.2.2.1.trans hmeta1.2.2.2.1, hmeta2.2.2.2.2.1.trans hmeta1.2.2.2.2.1,
         hmeta2.2.2.2.2.2.1.trans hmeta1.2.2.2.2.2.1, hmeta2.2.2.2.2.2.2.trans hmeta1.2.2.2.2.2.2⟩,
        hinv2, hinv6_2, hred2.trans hred1,
        hpm6_2.trans hpm6_1, hhp6_2.trans hhp6_1, hpme_2.trans hpme_1, hpmax_2.trans hpmax_1, hcfg_2.trans hcfg_1,
        hdef2.trans hdef1, hret2.trans hret1, ?_, ?_, hscan2,
        ⟨x1 ++ x2, by rw [hx2, hx1, List.append_assoc], fun f hf => by
          rcases List.mem_append.mp hf with h1 | h2; exact hxs1 f h1; exact hxs2 f h2⟩,
        by rw [List.map_append]; exact hswept1.trans hswept2⟩
      · rw [Ip.expire_loop]; simp only [hcond, ↓reduceIte, hexp_ok, bind_ok]
        rw [hexp_ok, bind_ok] at hstep_ok
        cases b with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at hstep_ok ⊢
          rw [Result.ok.injEq] at hstep_ok; subst hstep_ok; rw [hadd, bind_ok]; exact hloop2
        | true =>
          simp only [↓reduceIte] at hstep_ok ⊢; rw [hstep_ok, bind_ok, hadd, bind_ok]; exact hloop2
      · intro h0
        obtain ⟨he1, he2⟩ := List.append_eq_nil_iff.mp h0
        obtain ⟨hs2, hq2⟩ := hnil2 he2; obtain ⟨hs1, hq1⟩ := hnil1 he1
        exact ⟨hs2.trans hs1, hq2.trans hq1⟩
      · intro hne
        by_cases he2 : es2 = []
        · rw [(hnil2 he2).1]; exact hcons1 (by intro he1; exact hne (by simp [he1, he2]))
        · exact hcons2 he2
    · have hlt_n : ¬ (atIdx.val < s.reasm.count.val) := hcond
      have hat_eq : atIdx.val = s.reasm.count.val := by omega
      exact ⟨s, st, [], by rw [Ip.expire_loop]; simp only [hcond, ↓reduceIte],
        .nil rfl, (fun _ h => nomatch h), ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        hinv, hinv6, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun h => absurd rfl h,
        fun ss hss j hj hjl hact => hscan ss hss j (by omega) hjl hact, ⟨[], by simp, fun _ h => nomatch h⟩, .refl⟩

/-- Exact `Ip.expire` specification on `IpNativeEvolvedInv` across the full
`68..65535` device MTU range, returning the exact silent timed `IpEvolvedStep` trace. -/
theorem ipNativeEvolvedInv_expire
    {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {st : IpEvolvedState} (eff : U64)
    (hMtu : c.mtu = c₀.mtu)
    (hHost : st.hostConfig c₀ = hostOf c e4 e6 g4 g6)
    (hR4 : st.routes4 = r4) (hR6 : st.routes6 = r6)
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s st.q)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) st.q.reasm)
    (noStale : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) st.q.paths) (noTie : Routes4NoBcastTie e4 r4)
    (hunf : ∀ kr ∈ st.q.reasm, ¬ ∃ n z, Finished kr.2 n z)
    (heff_ge : s.host.now.val ≤ eff.val) (heff_lt : eff.val < U64.max)
    (plain4 : c.any_ip = false ∨ r4 = []) :
    ∃ s' st' es, NativeExpirePost c₀ c e4 e6 r4 r6 g4 g6 s st eff s' st' es := by
  obtain ⟨s', st', es, hloop, hruns, hsil, hmeta, hinv', hinv6', hred',
      hpm6', hhp6', hpme', hpmax', hcfg', hdef', hret', hnil', hcons', hscan', hextra', hswept⟩ :=
    ipNativeEvolvedInv_expire_loop (plain4 := plain4) (noTie := noTie) hMtu eff s.reasm.count.val s st 0#usize
      (by simp) (by simp) hHost hR4 hR6 hinv hinv6 noStale hunf heff_ge heff_lt (fun _ _ _ hj => by simp at hj)
  have hexp_ok : Ip.expire (ipMem R MB) s eff = ok s' := by
    unfold Ip.expire; rw [call_time_eq, bind_ok, callNow_of_lt heff_lt, hloop, bind_ok]
    cases s' with
    | mk h r d ret fv => cases r; rfl
  obtain ⟨rcfg', hreasm'⟩ := hinv'.reasm
  obtain ⟨ss', bs', hsl'⟩ := hreasm'.wf.memSlices
  obtain ⟨_, _, hqr_act'⟩ := hreasm'.matchSlices ss' bs' hsl'.slots_ref hsl'.memory_ref
  have hnot_due : ∀ kr ∈ st'.q.reasm, eff.val < kr.2.deadline := by
    intro kr hkr
    obtain ⟨i, hs⟩ := hqr_act' kr.1 kr.2 hkr
    have hlt := hscan' ss' hsl'.slots_ref i hs.lt_count hs.lt_len hs.active
    rw [hs.slot_matches.timeoutEq, ← hs.slot_matches.firstEq]; exact hlt
  exact ⟨s', st', es, {
    run := hexp_ok, runs := hruns, silent := hsil, sameMeta := hmeta, inv := hinv', inv6 := hinv6'
    redir_eq := hred', pmtu6_eq := hpm6', has_pmtu6_eq := hhp6', path_mtu_entries_eq := hpme'
    payload_max_eq := hpmax', config_eq := hcfg', deferred_eq := hdef', retry_eq := hret'
    none_expired := hnil', now_eq := hcons', not_due := hnot_due, owed_grows := hextra', swept := hswept }⟩

end NativePrepareExpire

#print axioms ipNativeEvolvedInv_expire

end StackGlue.Poll
