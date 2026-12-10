import IpLayer.Step.DropTo
import IpLayer.Lemmas.SpecFields.HostState
import IpLayer.Step.Expire
import IpLayer.Step.Prepare
import IpLayer.Step.V4.Arrive
import IpLayer.Step.V6.Arrive
import IpLayer.Top.Rfc.HeldThenV6Entries

/-! # Progress of the IP layer against `rfc/ip` (`Whole.whole`)

This file: `ip_progress_aux`, the progress half of the `IpRelCore` refinement proof. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble
open IpLayerSend IpLayerV4 IpLayerV6 IpLayerExpire
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-! ## Universal `IpRelCore` refinement proof -/

theorem ip_progress_aux
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    {ct : Whole.State → Prop} (hto_half : c.reassembly_timeout_ms.val ≤ U64.max / 2) :
    let m := Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused mem
    let r := Whole.whole (hostOf c e4 e6 g4 g6) ipChoices
    let Rel := IpRelCore mem c e4 e6 g4 g6 ct
    ∃ (rank burst : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → Nat),
      (∀ {s l h} (now : U64) s', Rel s l h → m.pull s now = ok (.Taken, s') → rank s' < rank s) ∧
      (∀ {s l h} (now : U64) s', Rel s l h → m.pull s now = ok (.Nothing, s') → rank s' ≤ rank s) ∧
      (∀ {s l h} (now : U64) s', Rel s l h → m.LayerInst.prepare s now = ok (none, s') → rank s' ≤ rank s) ∧
      (∀ {s l h} (now : U64) s' s'' (w : U64),
        Rel s l h → m.LayerInst.prepare s now = ok (none, s') →
        m.pull s' now = ok (.Nothing, s'') →
        m.LayerInst.wake s' = ok w → w.val ≠ U64.max → r.clock l now < U64.max / 2 →
        r.clock l now < w.val ∧
          ∃ o'' s3, m.LayerInst.prepare s' w = ok (o'', s3) ∧
            (o''.isSome = true ∨ (∃ x s4, m.pull s3 w = ok (.Up x, s4)) ∨
              (∃ w'' s4, m.LayerInst.wake s3 = ok w'' ∧ w''.val = U64.max ∧
                m.pull s3 w = ok (.Nothing, s4)) ∨
              rank s3 < rank s')) ∧
      (∀ {s l h} (now : U64) hd s' out s'' out',
        Rel s l h → m.LayerInst.prepare s now = ok (some hd, s') →
        out.length = hd.len.val → m.LayerInst.emit s' now out = ok (s'', out') →
        burst s'' < burst s) ∧
      (∀ {s l h} (now : U64) hd s' f s'',
        Rel s l h → m.LayerInst.prepare s now = ok (some hd, s') →
        m.LayerInst.unsent s' now f = ok s'' →
        burst s'' < burst s) := by
  intro m r Rel
  have hmax64 : core.num.U64.MAX.val = U64.max := by
    simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
  refine ⟨ipRank mem, ipBurst mem, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) `pull = .Taken`: impossible
    intro s l h now s' _ hpull; dsimp only [m] at hpull
    rw [pull_spec, Result.ok.injEq, Prod.mk.injEq] at hpull; cases hpull.1
  · -- (2a) `pull = .Nothing`
    intro s l h now s' _ hpull
    dsimp only [m] at hpull
    rw [pull_spec, Result.ok.injEq, Prod.mk.injEq] at hpull
    rw [← hpull.2]
  · -- (2b) `prepare = none` never increases `ipRank`
    intro s l h now s' hrel hprep
    dsimp only [m] at hprep
    obtain ⟨q, hrq⟩ := hrel
    have hrunC := hrq.runs
    have hrun := hrq.runsInit
    have hinv := hrq.inv
    have hinv6 := hrq.v6_entries
    obtain ⟨_, ag, ds, es, hp⟩ :=
      ip_prepare_spec_at mem c e4 e6 g4 g6 s q now hinv hinv6 (hinv.unfinished hrun) hprep
    have hww_wt := hp.want_weight
    have hact := hp.active_eq
    have hlen := hp.owed_len_le
    unfold ipRank; omega
  · -- (3) finite wake `w ≠ U64.max` with `r.clock l now < U64.max / 2`
    intro s l h now s' s'' w hrel hprep _ hwake hw_ne_max hclk_half
    dsimp only [m] at hprep hwake
    obtain ⟨q, hrq⟩ := hrel
    have hrunC := hrq.runs
    have hrun := hrq.runsInit
    have hinv := hrq.inv
    have hinv6 := hrq.v6_entries
    have hnow_eq := hrq.now_eq
    have hclk : r.clock l now = max (min now.val (U64.max - 1)) s.host.now.val := by
      simp only [Machines.Rfc.clock, Machines.callTime, r, hnow_eq]
    have hclk_lt_m1 : max (min now.val (U64.max - 1)) s.host.now.val < U64.max - 1 := by
      have h64 : 2 ≤ U64.max := by simp [U64.max, U64.numBits]
      omega
    obtain ⟨q1, ag, ds, es, hp⟩ :=
      ip_prepare_spec_at mem c e4 e6 g4 g6 s q now hinv hinv6 (hinv.unfinished hrun) hprep
    have hinv1 := hp.inv
    have hinv6_1 := hp.v6_inv
    have hww1_ne0 := hp.want_ne_zero
    have hww1_gt := hp.want_gt
    have hnow_nil := hp.now_idle
    have hnow_cons := hp.now_moved
    have hearl1 := hp.earliest_gt
    have hruns1 := hp.runs
    have hio1 := hp.silent
    have hs'_now_le : s'.host.now.val ≤ r.clock l now := by
      by_cases hde : ag = [] ∧ ds = [] ∧ es = []
      · rw [hnow_nil hde.1 hde.2.1 hde.2.2, hclk]; exact Nat.le_max_right _ _
      · rw [hnow_cons (by
          by_cases h0 : ag = []
          · by_cases h1 : ds = []
            · exact Or.inr (Or.inr (fun h2 => hde ⟨h0, h1, h2⟩))
            · exact Or.inr (Or.inl h1)
          · exact Or.inl h0), hclk]
    have hs_now_le : s.host.now.val ≤ s'.host.now.val := by
      by_cases hde : ag = [] ∧ ds = [] ∧ es = []
      · rw [hnow_nil hde.1 hde.2.1 hde.2.2]
      · rw [hnow_cons (by
          by_cases h0 : ag = []
          · by_cases h1 : ds = []
            · exact Or.inr (Or.inr (fun h2 => hde ⟨h0, h1, h2⟩))
            · exact Or.inr (Or.inl h1)
          · exact Or.inl h0)]
        exact Nat.le_max_right _ _
    have hww1_lt : r.clock l now < s'.host.want_wake.val := by
      rw [hclk]; exact hww1_gt hclk_lt_m1
    have hearl1_lt : r.clock l now < s'.reasm.earliest.val := by
      rw [hclk]; exact hearl1 hclk_lt_m1
    have hlen1_iff : q1.owed = [] ↔ s'.host.icmp.len.val = 0 := by
      have := hinv1.owed.frames_len; rw [← this]; exact List.length_eq_zero_iff.symm
    -- Owed after a `none`: the front message was deferred at this call's clock.
    have hdef_clock : q1.owed ≠ [] → s'.deferred_at.val = r.clock l now := by
      intro hne
      have hdn : DeferredNow s' now := by
        by_contra hd; exact hne (hp.none_owed_nil rfl hd)
      unfold DeferredNow at hdn
      rw [hdn, callNow_val, hclk]
      omega
    obtain ⟨w0, hwk⟩ := wake_spec mem c e4 e6 g4 g6 s' q1 hinv1
    have hw0_ok := hwk.wake_eq
    have hw0_min := hwk.min_eq
    rw [hwake, Result.ok.injEq] at hw0_ok; subst hw0_ok
    have hw_gt : r.clock l now < w.val := by
      by_cases hq1_nil : q1.owed = []
      · rw [hw0_min hq1_nil]; exact Nat.lt_min.mpr ⟨hww1_lt, hearl1_lt⟩
      · have hd := hdef_clock hq1_nil
        have hlive : IpEffect.DeferredLive s' := by
          refine ⟨by omega, by omega⟩
        have hlen0 : s'.host.icmp.len.val ≠ 0 := fun h => hq1_nil (hlen1_iff.mpr h)
        rw [hwk.effect.deferred hlen0 hlive]
        have hnext : r.clock l now < IpEffect.deferredNext s' := by
          unfold IpEffect.deferredNext; split_ifs <;> omega
        exact Nat.lt_min.mpr ⟨Nat.lt_min.mpr ⟨hnext, hearl1_lt⟩, hww1_lt⟩
    have hmax_w : max (min w.val (U64.max - 1)) s'.host.now.val = w.val := by
      have h1 : w.val ≤ U64.max := by scalar_tac
      omega
    have hw_lt_max : w.val < U64.max := by
      have h1 : w.val ≤ U64.max := by scalar_tac
      omega
    have hrun1C : Machines.Rfc.Runs (fun q₀ => Whole.State.Initial q₀ ∧ ct q₀) _ _ _ := runs_append_list hrunC hruns1
    have hrun1 := runs_start_imp (fun _ h => h.1) hrun1C
    have hlat1_le : r.latest (l ++ (ag ++ ds.map (Whole.Ev.outTooBig (max (min now.val (U64.max - 1)) s.host.now.val)) ++ es)) ≤
        r.clock l now := by
      rw [latest_append]
      cases hes : ag ++ ds.map (Whole.Ev.outTooBig (max (min now.val (U64.max - 1)) s.host.now.val)) ++ es with
      | nil => simp [Machines.Rfc.latest, Machines.Rfc.clock, Machines.callTime]
      | cons e0 rest =>
        rw [latest_all_some r (e0 :: rest) (max (min now.val (U64.max - 1)) s.host.now.val)
          (fun e he => (hio1 e (by rw [hes]; exact he)).2.2.2.2) (List.cons_ne_nil _ _)]
        simp only [Machines.Rfc.clock, Machines.callTime, r, hnow_eq]; omega
    have hdl_lt : ∀ kr ∈ q1.reasm, kr.2.first + timeout (hostOf c e4 e6 g4 g6) kr.1 < U64.max := by
      intro kr hkr
      have hfirst_le : kr.2.first ≤ r.latest (l ++ (ag ++ ds.map (Whole.Ev.outTooBig (max (min now.val (U64.max - 1)) s.host.now.val)) ++ es)) :=
        runs_reasm_first_le_latest (hostOf c e4 e6 g4 g6) ipChoices hrun1 kr hkr
      have hto_le : timeout (hostOf c e4 e6 g4 g6) kr.1 ≤ U64.max / 2 := by
        cases kr.1 with
        | v4 _ _ _ _ =>
          simp only [timeout, hostOf, RfcFormIpReading.ipHostOf]
          have h2 : 1 ≤ U64.max / 2 := by simp [U64.max, U64.numBits]
          omega
        | v6 _ _ _ =>
          simp only [timeout]
          have h60k : 60000 ≤ U64.max / 2 := by simp [U64.max, U64.numBits]
          exact h60k
      omega
    obtain ⟨P⟩ := ip_prepare_out mem c e4 e6 g4 g6 s' q1 w hinv1 hinv6_1 (hinv1.unfinished hrun1)
    have hww3_wt := P.post.want_weight
    have hww3_clr := P.post.want_clear
    have hact3 := P.post.active_eq
    have hprog3 := P.post.progress
    have hlen3 := P.post.owed_len_le
    cases ho : P.o with
    | some hd =>
      exact ⟨hw_gt, P.o, P.s', P.post.prepare_eq, Or.inl (by rw [ho]; rfl)⟩
    | none =>
    refine ⟨hw_gt, P.o, P.s', P.post.prepare_eq, Or.inr (Or.inr (Or.inr ?_))⟩
    by_cases hq1_nil : q1.owed = []
    · have hs'_len0 : s'.host.icmp.len.val = 0 := hlen1_iff.mp hq1_nil
      by_cases hearl_le : s'.reasm.earliest.val ≤ w.val
      · have hact_lt : activeSlots mem P.s' < activeSlots mem s' :=
          hprog3 (by rw [hmax_w]; exact hearl_le) (by rw [hmax_w]; exact hw_lt_max)
            (Or.inr hdl_lt)
        unfold ipRank; omega
      · have hww_eq_w : s'.host.want_wake.val = w.val := by
          have := hw0_min hq1_nil; omega
        have hww_ne_max : s'.host.want_wake ≠ core.num.U64.MAX := by
          intro h; have := congrArg UScalar.val h; rw [hmax64] at this; omega
        have hs3_max : P.s'.host.want_wake = core.num.U64.MAX :=
          hww3_clr hww1_ne0 hww_ne_max (by rw [hmax_w, hww_eq_w])
        have hwt_lt : wantWeight P.s'.host.want_wake < wantWeight s'.host.want_wake := by
          unfold wantWeight
          have hmax_ne0 : core.num.U64.MAX ≠ 0#u64 := by decide
          simp [hs3_max, hmax_ne0, hww1_ne0, hww_ne_max]
        unfold ipRank; omega
    · -- Deferred at `now`'s clock; at the later `w` nothing is deferred, so a
      -- `none` there left nothing owed.
      have hd := hdef_clock hq1_nil
      have hnd : ¬ DeferredNow P.s' w := by
        unfold DeferredNow
        rw [P.post.deferred_eq, hd, callNow_val]
        omega
      have hq3 : P.q'.owed = [] := P.post.none_owed_nil ho hnd
      have hlen3z : P.s'.host.icmp.len.val = 0 := by
        have := P.post.inv.owed.frames_len; rw [hq3] at this; simpa using this.symm
      have hlen0 : s'.host.icmp.len.val ≠ 0 := fun h => hq1_nil (hlen1_iff.mpr h)
      unfold ipRank; omega
  · -- (4a) `emit` strictly decreases `ipBurst`
    intro s l h now hd s' out s'' out' hrel hprep hout_len hemit
    dsimp only [m] at hprep hemit
    obtain ⟨q, hrq⟩ := hrel
    have hrunC := hrq.runs
    have hrun := hrq.runsInit
    have hinv := hrq.inv
    have hinv6 := hrq.v6_entries
    obtain ⟨q1, ag, ds, es, hp⟩ :=
      ip_prepare_spec_at mem c e4 e6 g4 g6 s q now hinv hinv6 (hinv.unfinished hrun) hprep
    have hinv1 := hp.inv
    have hact1 := hp.active_eq
    have hlen1 := hp.owed_len_le
    cases hq1 : q1.owed with
    | nil => have := hp.owed_nil_none hq1; cases this
    | cons f rest =>
      obtain ⟨hd0, hsome, hlen_f, _, _, _, _, _, hfit_f⟩ :=
        hp.front f rest hq1 (fun hdn => by cases hp.deferred_none hdn)
      rw [Option.some.injEq] at hsome; subst hsome
      obtain ⟨s2, out2, q2, hem⟩ :=
        emit_spec mem c e4 e6 g4 g6 s' q1 now 0 f rest out hinv1 hq1 (by omega) hfit_f
      have hemit0 := hem.emit_eq
      have hreasm2 := hem.reasm_eq
      have howed2 := hem.owed_eq
      have hinv2 := hem.inv
      rw [hemit, Result.ok.injEq, Prod.mk.injEq] at hemit0
      obtain ⟨rfl, _⟩ := hemit0
      have hact2 : activeSlots mem s'' = activeSlots mem s' := by unfold activeSlots; rw [hreasm2]
      have hlen_s' : s'.host.icmp.len.val = rest.length + 1 := by
        have := hinv1.owed.frames_len; rw [hq1] at this; simpa using this.symm
      have hlen_s'' : s''.host.icmp.len.val = rest.length := by
        have := hinv2.owed.frames_len; rw [howed2] at this; simpa using this.symm
      unfold ipBurst; omega
  · -- (4b) `unsent` strictly decreases `ipBurst`
    intro s l h now hd s' why s'' hrel hprep hunsent
    dsimp only [m] at hprep hunsent
    obtain ⟨q, hrq⟩ := hrel
    have hrunC := hrq.runs
    have hrun := hrq.runsInit
    have hinv := hrq.inv
    have hinv6 := hrq.v6_entries
    obtain ⟨q1, ag, ds, es, hp⟩ :=
      ip_prepare_spec_at mem c e4 e6 g4 g6 s q now hinv hinv6 (hinv.unfinished hrun) hprep
    have hinv1 := hp.inv
    have hact1 := hp.active_eq
    have hlen1 := hp.owed_len_le
    cases hq1 : q1.owed with
    | nil => have := hp.owed_nil_none hq1; cases this
    | cons f rest =>
      obtain ⟨s2, q2, hun⟩ :=
        unsent_spec mem c e4 e6 g4 g6 s' q1 now why f rest hinv1 hq1
      have hunsent0 := hun.unsent_eq
      have hreasm2 := hun.reasm_eq
      have howed2 := hun.owed_eq
      have hinv2 := hun.inv
      rw [hunsent, Result.ok.injEq] at hunsent0; subst hunsent0
      have hact2 : activeSlots mem s'' = activeSlots mem s' := by unfold activeSlots; rw [hreasm2]
      have hlen_s' : s'.host.icmp.len.val = rest.length + 1 := by
        have := hinv1.owed.frames_len; rw [hq1] at this; simpa using this.symm
      have hlen_s'' : s''.host.icmp.len.val = rest.length := by
        have := hinv2.owed.frames_len; rw [howed2] at this; simpa using this.symm
      unfold ipBurst; omega

end IpLayerTop
