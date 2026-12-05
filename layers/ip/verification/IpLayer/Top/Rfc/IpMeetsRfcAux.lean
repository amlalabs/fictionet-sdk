import IpLayer.Step.DropTo
import IpLayer.Lemmas.SpecFields.HostState
import IpLayer.Step.Expire
import IpLayer.Step.Prepare
import IpLayer.Step.V4.Arrive
import IpLayer.Step.V6.Arrive
import IpLayer.Top.Rfc.HeldThenV6Entries

/-! # IP layer top theorem against `rfc/ip` (`Whole.whole`)

This file: `ip_progress_aux`, `ip_meets_rfc_aux`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble
open IpLayerSend IpLayerV4 IpLayerV6 IpLayerExpire
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
open scoped Classical

/-! ## Universal `IpRelCore` refinement proof -/

private theorem ip_progress_aux
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (hto_half : c.reassembly_timeout_ms.val ≤ U64.max / 2) :
    let m := Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused mem
    let r := Whole.whole (hostOf c e4 e6 g4 g6) ipChoices
    let Rel := IpRelCore mem c e4 e6 g4 g6
    ∃ (rank burst : Ip M A4 A6 R4 R6 Sl Re Ms Mb → Nat),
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
    have hrun := hrq.runs
    have hinv := hrq.inv
    have hinv6 := hrq.v6_entries
    obtain ⟨_, ds, es, hp⟩ :=
      ip_prepare_spec_at mem c e4 e6 g4 g6 s q now hinv hinv6 (hinv.unfinished hrun) hprep
    have hww_wt := hp.want_weight
    have hact := hp.active_eq
    unfold ipRank; omega
  · -- (3) finite wake `w ≠ U64.max` with `r.clock l now < U64.max / 2`
    intro s l h now s' s'' w hrel hprep _ hwake hw_ne_max hclk_half
    dsimp only [m] at hprep hwake
    obtain ⟨q, hrq⟩ := hrel
    have hrun := hrq.runs
    have hinv := hrq.inv
    have hinv6 := hrq.v6_entries
    have hnow_eq := hrq.now_eq
    have hclk : r.clock l now = max (min now.val (U64.max - 1)) s.host.now.val := by
      simp only [Machines.Rfc.clock, Machines.callTime, r, hnow_eq]
    have hclk_lt_m1 : max (min now.val (U64.max - 1)) s.host.now.val < U64.max - 1 := by
      have h64 : 2 ≤ U64.max := by simp [U64.max, U64.numBits]
      omega
    obtain ⟨q1, ds, es, hp⟩ :=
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
    have hq1_nil : q1.owed = [] := hp.none_owed_nil rfl
    have hww1_lt : r.clock l now < s'.host.want_wake.val := by
      rw [hclk]; exact hww1_gt hclk_lt_m1
    have hearl1_lt : r.clock l now < s'.reasm.earliest.val := by
      rw [hclk]; exact hearl1 hclk_lt_m1
    obtain ⟨w0, hwk⟩ := wake_spec mem c e4 e6 g4 g6 s' q1 hinv1
    have hw0_ok := hwk.wake_eq
    have hw0_min := hwk.min_eq
    rw [hwake, Result.ok.injEq] at hw0_ok; subst hw0_ok
    have hw_gt : r.clock l now < w.val := by
      rw [hw0_min hq1_nil]; exact Nat.lt_min.mpr ⟨hww1_lt, hearl1_lt⟩
    have hs'_now_le : s'.host.now.val ≤ r.clock l now := by
      by_cases hde : ds = [] ∧ es = []
      · rw [hnow_nil hde.1 hde.2, hclk]; exact Nat.le_max_right _ _
      · rw [hnow_cons (by
          by_cases h1 : ds = []
          · exact Or.inr (fun h2 => hde ⟨h1, h2⟩)
          · exact Or.inl h1), hclk]
    have hmax_w : max (min w.val (U64.max - 1)) s'.host.now.val = w.val := by
      have h1 : w.val ≤ U64.max := by scalar_tac
      omega
    have hw_lt_max : w.val < U64.max := by
      have h1 : w.val ≤ U64.max := by scalar_tac
      omega
    have hrun1 := runs_append_list hrun hruns1
    have hlat1_le : r.latest (l ++ (ds.map (Whole.Ev.outTooBig (max (min now.val (U64.max - 1)) s.host.now.val)) ++ es)) ≤
        r.clock l now := by
      rw [latest_append]
      cases hes : ds.map (Whole.Ev.outTooBig (max (min now.val (U64.max - 1)) s.host.now.val)) ++ es with
      | nil => simp [Machines.Rfc.latest, Machines.Rfc.clock, Machines.callTime]
      | cons e0 rest =>
        rw [latest_all_some r (e0 :: rest) (max (min now.val (U64.max - 1)) s.host.now.val)
          (fun e he => (hio1 e (by rw [hes]; exact he)).2.2.2.2) (List.cons_ne_nil _ _)]
        simp only [Machines.Rfc.clock, Machines.callTime, r, hnow_eq]; omega
    have hdl_lt : ∀ kr ∈ q1.reasm, kr.2.first + timeout (hostOf c e4 e6 g4 g6) kr.1 < U64.max := by
      intro kr hkr
      have hfirst_le : kr.2.first ≤ r.latest (l ++ (ds.map (Whole.Ev.outTooBig (max (min now.val (U64.max - 1)) s.host.now.val)) ++ es)) :=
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
    refine ⟨hw_gt, P.o, P.s', P.post.prepare_eq, Or.inr (Or.inr (Or.inr ?_))⟩
    have hs'_len0 : s'.host.icmp.len.val = 0 := by
      have := hinv1.owed.frames_len; rw [hq1_nil] at this; simpa using this.symm
    by_cases hearl_le : s'.reasm.earliest.val ≤ w.val
    · have hact_lt : activeSlots mem P.s' < activeSlots mem s' :=
        hprog3 (by rw [hmax_w]; exact hearl_le) (by rw [hmax_w]; exact hw_lt_max)
          hdl_lt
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
  · -- (4a) `emit` strictly decreases `ipBurst`
    intro s l h now hd s' out s'' out' hrel hprep hout_len hemit
    dsimp only [m] at hprep hemit
    obtain ⟨q, hrq⟩ := hrel
    have hrun := hrq.runs
    have hinv := hrq.inv
    have hinv6 := hrq.v6_entries
    obtain ⟨q1, ds, es, hp⟩ :=
      ip_prepare_spec_at mem c e4 e6 g4 g6 s q now hinv hinv6 (hinv.unfinished hrun) hprep
    have hinv1 := hp.inv
    have hact1 := hp.active_eq
    have hlen1 := hp.owed_len_le
    cases hq1 : q1.owed with
    | nil => have := hp.owed_nil_none hq1; cases this
    | cons f rest =>
      obtain ⟨hd0, hsome, hlen_f, _, _, _, _, _, hfit_f⟩ := hp.front f rest hq1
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
    have hrun := hrq.runs
    have hinv := hrq.inv
    have hinv6 := hrq.v6_entries
    obtain ⟨q1, ds, es, hp⟩ :=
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

theorem ip_meets_rfc_aux
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (hto_half : c.reassembly_timeout_ms.val ≤ U64.max / 2) :
    Machines.Calls.MeetsRfc
      (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused mem)
      ({ call := fun s now qy => do
           let x ← Ip.max_sizes4 mem s now qy
           ok (x, s)
         admits := fun _ _ => True } :
        Machines.Calls.Api (Ip M A4 A6 R4 R6 Sl Re Ms Mb) (U32 × U32 × U8) (U32 × U32))
      (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices)
      RfcFormIpReading.ipReading
      RfcFormIpReading.ipMaxPacketLen
      RfcFormIpReading.ipBack
      RfcFormIpReading.ipBackUp
      (IpRelCore mem c e4 e6 g4 g6)
      (fun rq n => n = rq.payload.val)
      (fun rd n => n = rd.bytes.val) := by
  set r := Whole.whole (hostOf c e4 e6 g4 g6) ipChoices
  set m := Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused mem
  have hmax64 : core.num.U64.MAX.val = U64.max := by
    simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
  have howes_of_fits : ∀ {s q} (now : U64), IpInv mem c e4 e6 g4 g6 s q →
      ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm → (∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z) →
      q.owed.dropWhile (IpLayerFrontFitting.outgrown (q.cfg6 (hostOf c e4 e6 g4 g6)) q.paths) ≠ [] →
      Machines.Calls.OwesPrepare m s now := by
    intro s q now hinv hinv6 hunfq hfits
    obtain ⟨P⟩ := ip_prepare_out mem c e4 e6 g4 g6 s q now hinv hinv6 hunfq
    cases ho : P.o with
    | none => exact absurd (P.post.none_outgrown ho) hfits
    | some hd => exact ⟨hd, P.s', by rw [← ho]; exact P.post.prepare_eq⟩
  constructor
  · -- `kept`
    intro s l h ⟨_, hrq⟩
    exact hrq.kept
  · -- `arrive`
    intro s l h now b hrel
    obtain ⟨q, hrq⟩ := hrel
    have hrun := hrq.runs
    have hinv := hrq.inv
    have hinv6 := hrq.v6_entries
    have hkept := hrq.kept
    have hnow_eq := hrq.now_eq
    have hclk : r.clock l now = max (min now.val (U64.max - 1)) s.host.now.val := by
      simp only [Machines.Rfc.clock, Machines.callTime, r, hnow_eq]
    have hcnt_pos : 0 < s.host.icmp.count.val := hinv.owed.count_pos
    cases b with
    | Packet pkt =>
      cases pkt with
      | Ipv4 p link =>
        obtain ⟨a, s', harrive⟩ :=
          v4_arrive_spec mem c e4 e6 g4 g6 s q hinv (hinv.unfinished hrun) hcnt_pos (callNow now) (r.clock l now)
            (by rw [hclk, callNow_val]) (by rw [hclk]; have := hinv.limitNow.2; omega) link p
        have harr := harrive.run
        have ha_ok := harrive.not_refused
        obtain ⟨s1, q0, pre, hafter⟩ := harrive.after_pre
        have hpre := hafter.arrival_pre
        have hinv1 := hafter.inv
        have hs4x := hafter.sent4
        have he6x := hafter.errors6
        have hres := hafter.outcome
        have harr' : m.arrive s now (.Packet (.Ipv4 p link)) = ok (a, s') := by
          show Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
            mem s now (.Packet (.Ipv4 p link)) = ok (a, s')
          unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
          rw [call_time_eq, bind_ok]; exact harr
        refine ⟨a, s', harr', by cases a <;> exact trivial, ?_⟩
        obtain ⟨hrun_pre, hio_pre, hnow1pre⟩ := pre_of_arrival4 hpre hrun
        have hpf :=
          pre_facts mem c e4 e6 g4 g6 now (r.clock l now) hrun hinv hkept hnow_eq hclk hrun_pre hinv1 hio_pre hnow1pre
        have hkept_pre := hpf.kept
        have hnow_pre := hpf.now_eq
        have hclk_pre := hpf.clock_eq
        have hat_pre := hpf.at_clock
        have hont_pre := hpf.on_time
        have hinv6_pre : ReasmV6Inv (hostOf c e4 e6 g4 g6) q0.reasm := reasmV6Inv_of_pre4 hpre hinv6
        rcases hres with ⟨rfl, hs_eq, hp1, hfits⟩ |
          ⟨ev, q', hstep, hbel, habv, hdwn, htm, hbody⟩
        · right
          refine ⟨rfl, howes_of_fits now hinv hinv6 (hinv.unfinished hrun) hfits, hp1, pre,
            ⟨q0, { runs := hrun_pre, inv := by rw [hs_eq]; exact hinv1, v6_entries := hinv6_pre, kept := kept_offered _ hkept_pre, now_eq := by rw [hs_eq]; exact hnow_pre }⟩,
            hat_pre, hont_pre⟩
        · left
          rw [← hclk_pre] at htm hbody
          refine (arrive_goal_of_pre m r RfcFormIpReading.ipBackUp (IpRelCore mem c e4 e6 g4 g6) s' a
            (.Packet (.Ipv4 p link)) now l pre h hclk_pre hat_pre hont_pre ?_).elim
            fun es hg => ⟨es, hg.rel, hg.at_clock, hg.on_time, hg.held_then, hg.refused⟩
          -- from here on, the state the `pre` events leave plays the part of the state before the arrival
          rename' s => s_o, l => l_o, q => q_o, hrun => hrun_o, hinv => hinv_o, hinv6 => hinv6_o,
            hkept => hkept_o, hnow_eq => hnow_eq_o, hclk => hclk_o
          generalize l_o ++ pre = l at hrun_pre hkept_pre hnow_pre hclk_pre htm hbody ⊢
          rename' s1 => s, q0 => q, hrun_pre => hrun, hinv1 => hinv, hinv6_pre => hinv6,
            hkept_pre => hkept, hnow_pre => hnow_eq
          have hclk : r.clock l now = max (min now.val (U64.max - 1)) s.host.now.val := by
            simp only [Machines.Rfc.clock, Machines.callTime, r, hnow_eq]
          have hrun1 := Machines.Rfc.Runs.snoc hrun hstep
          have hnot6_1 : ∀ t p0 g0 pos0 fld0, ev ≠ .frag6 t p0 g0 pos0 fld0 := by
            intro t p0 g0 pos0 fld0 heq; rw [heq] at hbel; cases hbel
          have hinv6_1 := reasmV6Inv_of_step hstep hnot6_1 hinv6
          have hnow1 : s'.host.now.val = r.latest (l ++ [ev]) := by
            rw [latest_append, ← hnow_eq]
            rcases htm with ⟨htn, hnw⟩ | ⟨hts, hnw⟩
            · rw [hnw, latest_singleton_none _ _ htn]; simp
            · rw [hnw, latest_singleton_some _ _ _ hts, hclk]; omega
          rcases hbody with ⟨rfl, hup, hdone⟩ | ⟨u, u', rfl, hup, hru, htr, hinv', _, _⟩ | ⟨rfl, hnow_t, hup, ⟨hhd⟩, _, _⟩
          · rcases hdone with ⟨hinv', _, _⟩ | ⟨ev2, q2, hnow_t, hstep2, hbel2, habv2, hup2, hdwn2, htm2, hinv2, _, _⟩
            · have hkept' := kept_step (xs := .below (.Packet (.Ipv4 p link)) :: Machines.Calls.answer .Done) hrun1 hkept
                (by simp [Machines.Calls.tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, hbel, ipWire_eq_wire, ipCastOf_eq])
                (by simp [Machines.Calls.tookAbove, Machines.Calls.answer, habv])
                (by simp [Machines.Calls.ups, Machines.Calls.answer, hup])
                (by simp [Machines.Calls.downs, Machines.Calls.answer, hdwn])
              have hat_ev : r.At (r.clock l now) [ev] := fun x hx t' ht' => by
                  simp only [List.mem_singleton] at hx; subst hx
                  rcases htm with ⟨htn, _⟩ | ⟨hts, _⟩
                  · rw [htn] at ht'; cases ht'
                  · rw [hts, Option.some.injEq] at ht'; exact ht'.symm
              refine ⟨[ev],
                { rel := fun _ => ⟨q', { runs := hrun1, inv := hinv', v6_entries := hinv6_1, kept := hkept', now_eq := hnow1 }⟩,
                  at_clock := hat_ev,
                  on_time := (onTime_of_runs mem c e4 e6 g4 g6 s s' l _ q q' hrun hinv hrun1 hinv' _ hat_ev),
                  held_then := (fun h => by cases h),
                  refused := (fun _ h => by cases h) }⟩
            · have hrun2 : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices)
                  (l ++ [ev, ev2]) q2 := by
                rw [show l ++ [ev, ev2] = (l ++ [ev]) ++ [ev2] by simp]
                exact .snoc hrun1 hstep2
              have hnot6_2 : ∀ t p0 g0 pos0 fld0, ev2 ≠ .frag6 t p0 g0 pos0 fld0 := by
                intro t p0 g0 pos0 fld0 heq; rw [heq] at hbel2; cases hbel2
              have hinv6_2 := reasmV6Inv_of_step hstep2 hnot6_2 hinv6_1
              have hnow2 : s'.host.now.val = r.latest (l ++ [ev, ev2]) := by
                rw [show l ++ [ev, ev2] = (l ++ [ev]) ++ [ev2] by simp,
                  latest_append, ← hnow1]
                rcases htm2 with htn2 | hts2
                · rw [latest_singleton_none _ _ htn2]; simp
                · rw [latest_singleton_some _ _ _ hts2, hnow_t, Nat.max_self]
              have hkept2 := kept_step (xs := .below (.Packet (.Ipv4 p link)) :: Machines.Calls.answer .Done) hrun2 hkept
                (by simp [Machines.Calls.tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, hbel, hbel2, ipWire_eq_wire, ipCastOf_eq])
                (by simp [Machines.Calls.tookAbove, Machines.Calls.answer, habv, habv2])
                (by simp [Machines.Calls.ups, Machines.Calls.answer, hup, hup2])
                (by simp [Machines.Calls.downs, Machines.Calls.answer, hdwn, hdwn2])
              have hat_ev : r.At (r.clock l now) [ev, ev2] := fun x hx t' ht' => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                  rcases hx with rfl | rfl
                  · rcases htm with ⟨htn, _⟩ | ⟨hts, _⟩
                    · rw [htn] at ht'; cases ht'
                    · rw [hts, Option.some.injEq] at ht'; exact ht'.symm
                  · rcases htm2 with htn2 | hts2
                    · rw [htn2] at ht'; cases ht'
                    · rw [hts2, Option.some.injEq] at ht'; exact ht'.symm
              refine ⟨[ev, ev2],
                { rel := fun _ => ⟨q2, { runs := hrun2, inv := hinv2, v6_entries := hinv6_2, kept := hkept2, now_eq := hnow2 }⟩,
                  at_clock := hat_ev,
                  on_time := (onTime_of_runs mem c e4 e6 g4 g6 s s' l _ q q2 hrun hinv hrun2 hinv2 _ hat_ev),
                  held_then := (fun h => by cases h),
                  refused := (fun _ h => by cases h) }⟩
          · have hkept' := kept_step (xs := .below (.Packet (.Ipv4 p link)) :: Machines.Calls.answer (.Up u)) hrun1 hkept
              (by simp [Machines.Calls.tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, hbel, ipWire_eq_wire, ipCastOf_eq])
              (by simp [Machines.Calls.tookAbove, Machines.Calls.answer, habv])
              (by simp [Machines.Calls.ups, Machines.Calls.answer, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil,
                    hup, readUp4_to_reading u u' hru])
              (by simp [Machines.Calls.downs, Machines.Calls.answer, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil, hdwn])
            have hrel_core' : IpRelCore mem c e4 e6 g4 g6 s' (l ++ [ev])
                (h ++ .below (.Packet (.Ipv4 p link)) :: Machines.Calls.answer (.Up u)) :=
              ⟨q', { runs := hrun1, inv := hinv', v6_entries := hinv6_1, kept := hkept', now_eq := hnow1 }⟩
            have hupward : ∃ up, u = .Upward up := by
              cases hu_eq : u with
              | Upward up => exact ⟨up, rfl⟩
              | ProbeDue _ _ => rw [hu_eq] at hru; cases hru
            have herr_now : ∀ pr er, u = .Upward (.Error pr er) → min now.val (U64.max - 1) ≤ s'.host.now.val := by
              intro pr er hu_eq
              rw [hu_eq] at hru
              cases u' with
              | upward up' =>
                cases up' with
                | error pr' er' =>
                  rcases htm with ⟨htn, _⟩ | ⟨_, hnw⟩
                  · exfalso
                    cases ev with
                    | recv4 _ _ out0 =>
                      simp only [Whole.whole, Machines.Rfc.ofSteps] at hup
                      cases out0 with
                      | none | transport _ _ => cases hup
                      | error _ _ => exact hstep.1.elim
                    | icmp4 _ _ _ _ _ _ | frag4 _ _ _ => cases htn
                    | _ => cases hbel
                  · rw [hnw, hclk]; exact Nat.le_max_left _ _
                | _ => cases hru
              | _ => cases hru
            have hat_ev : r.At (r.clock l now) [ev] := fun x hx t' ht' => by
                simp only [List.mem_singleton] at hx; subst hx
                rcases htm with ⟨htn, _⟩ | ⟨hts, _⟩
                · rw [htn] at ht'; cases ht'
                · rw [hts, Option.some.injEq] at ht'; exact ht'.symm
            refine ⟨[ev],
                { rel := fun _ => hrel_core',
                  at_clock := hat_ev,
                  on_time := (onTime_of_runs mem c e4 e6 g4 g6 s s' l _ q q' hrun hinv hrun1 hinv' _ hat_ev),
                  held_then := (fun h => by cases h),
                  refused := ?_ }⟩
            intro x hx why hbu
            injection hx with hx; subst hx
            obtain ⟨s'', es', hrf⟩ := ip_refused_v4 mem c e4 e6 g4 g6 now u hrel_core' htr herr_now hupward why hbu
            exact ⟨s'', es', hrf.refused_eq, hrf.rel, hrf.at_clock, hrf.on_time⟩
          · have hkept' := kept_step (xs := [.below (.Packet (.Ipv4 p link))]) hrun1 hkept
              (by simp [Machines.Calls.tookBelow, RfcFormIpReading.ipReading, hbel, ipWire_eq_wire, ipCastOf_eq])
              (by simp [Machines.Calls.tookAbove, habv])
              (by simp [Machines.Calls.ups, hup])
              (by simp [Machines.Calls.downs, hdwn])
            have hat_ev : r.At (r.clock l now) [ev] := fun x hx t' ht' => by
                simp only [List.mem_singleton] at hx; subst hx
                rcases htm with ⟨htn, _⟩ | ⟨hts, _⟩
                · rw [htn] at ht'; cases ht'
                · rw [hts, Option.some.injEq] at ht'; exact ht'.symm
            refine ⟨[ev],
                { rel := (fun h => absurd rfl h),
                  at_clock := hat_ev,
                  on_time := (held_v4_onTime mem c e4 e6 g4 g6 hrun (fun k r hm _ => hinv.sound k r hm) hrun1 hhd _ hat_ev),
                  held_then := (fun _ => heldThen_v4 mem c e4 e6 g4 g6 now hrun1 hinv6_1 hkept' hnow1
                (by rw [hnow_t, hclk]; exact Nat.le_max_left _ _) hhd),
                  refused := (fun _ h => by cases h) }⟩
      | Ipv6 p mc =>
        let lc : fictionet_interface_packets.LinkCast := if mc then .Multicast else .Unicast
        have hcast6 : cast6 mc = ok lc := by unfold cast6; dsimp only [lc]; cases mc <;> rfl
        have hlc_ne : (lc != .Unicast) = mc := by dsimp only [lc]; cases mc <;> simp [bne]
        have hr6z : (s.host.routes6_len != 0#usize) = false := by rw [hinv.defaults.2.2]; decide
        obtain ⟨a, s', harr6, ha_ok, hres⟩ :=
          v6_arrive_spec mem c e4 e6 g4 g6 s q hinv hinv6 (hinv.unfinished hrun) hcnt_pos (callNow now) (r.clock l now)
            (by rw [hclk, callNow_val]) (by rw [hclk]; have := hinv.limitNow.2; omega) lc p
        have harr : m.arrive s now (.Packet (.Ipv6 p mc)) = ok (a, s') := by
          show Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
            mem s now (.Packet (.Ipv6 p mc)) = ok (a, s')
          unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
          simp only [call_time_eq, hr6z, Bool.false_eq_true, ↓reduceIte, bind_ok, hcast6, harr6]
        refine ⟨a, s', harr, by cases a <;> exact trivial, ?_⟩
        rcases hres with ⟨rfl, rfl, hfits, hctrl6⟩ |
          ⟨s1, q0, pre, hpre, hinv1, hinv6_pre, hs4x, ev, q', hstep, hbel, habv, hdwn, htm, hbody⟩
        · right
          refine ⟨rfl, howes_of_fits now hinv hinv6 (hinv.unfinished hrun) hfits, hctrl6, [],
            ⟨q, { runs := by simpa using hrun, inv := hinv, v6_entries := hinv6, kept := by simpa using kept_offered _ hkept, now_eq := by simpa using hnow_eq }⟩,
            (fun _ h => by cases h),
            fun hrec => by simpa using hrec⟩
        · left
          have heff_t : (if callNow now > s.host.now then callNow now else s.host.now).val = r.clock l now := by
            rw [hclk]; exact ipEff_val now s.host.now
          obtain ⟨hrun_pre, hio_pre, hnow1pre⟩ := pre_of_arrival6 hpre heff_t hrun
          have hpf :=
            pre_facts mem c e4 e6 g4 g6 now (r.clock l now) hrun hinv hkept hnow_eq hclk hrun_pre hinv1 hio_pre hnow1pre
          have hkept_pre := hpf.kept
          have hnow_pre := hpf.now_eq
          have hclk_pre := hpf.clock_eq
          have hat_pre := hpf.at_clock
          have hont_pre := hpf.on_time
          rw [← hclk_pre] at htm hbody
          refine (arrive_goal_of_pre m r RfcFormIpReading.ipBackUp (IpRelCore mem c e4 e6 g4 g6) s' a
            (.Packet (.Ipv6 p mc)) now l pre h hclk_pre hat_pre hont_pre ?_).elim
            fun es hg => ⟨es, hg.rel, hg.at_clock, hg.on_time, hg.held_then, hg.refused⟩
          -- from here on, the state the `pre` events leave plays the part of the state before the arrival
          rename' s => s_o, l => l_o, q => q_o, hrun => hrun_o, hinv => hinv_o, hinv6 => hinv6_o,
            hkept => hkept_o, hnow_eq => hnow_eq_o, hclk => hclk_o
          generalize l_o ++ pre = l at hrun_pre hkept_pre hnow_pre hclk_pre htm hbody ⊢
          rename' s1 => s, q0 => q, hrun_pre => hrun, hinv1 => hinv, hinv6_pre => hinv6,
            hkept_pre => hkept, hnow_pre => hnow_eq
          have hclk : r.clock l now = max (min now.val (U64.max - 1)) s.host.now.val := by
            simp only [Machines.Rfc.clock, Machines.callTime, r, hnow_eq]
          rw [hlc_ne] at hbel
          have hrun1 := Machines.Rfc.Runs.snoc hrun hstep
          have hnow1 : s'.host.now.val = r.latest (l ++ [ev]) := by
            rw [latest_append, ← hnow_eq]
            rcases htm with ⟨htn, hnw⟩ | ⟨hts, hnw⟩
            · rw [hnw, latest_singleton_none _ _ htn]; simp
            · rw [hnw, latest_singleton_some _ _ _ hts, hclk]; omega
          rcases hbody with ⟨rfl, hup, hdone⟩ | ⟨u, u', rfl, hup, hru, htr, hinv', hinv6', _⟩ | ⟨rfl, hnow_t, hup, ⟨hhd⟩, _⟩
          · rcases hdone with ⟨hinv', hinv6', _⟩ | ⟨ev2, q2, hnow_t, hstep2, hbel2, habv2, hup2, hdwn2, htm2, hinv2, hinv6_2, _⟩
            · have hkept' := kept_step (xs := .below (.Packet (.Ipv6 p mc)) :: Machines.Calls.answer .Done) hrun1 hkept
                (by simp [Machines.Calls.tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, hbel, ipWire_eq_wire])
                (by simp [Machines.Calls.tookAbove, Machines.Calls.answer, habv])
                (by simp [Machines.Calls.ups, Machines.Calls.answer, hup])
                (by simp [Machines.Calls.downs, Machines.Calls.answer, hdwn])
              have hat_ev : r.At (r.clock l now) [ev] := fun x hx t' ht' => by
                  simp only [List.mem_singleton] at hx; subst hx
                  rcases htm with ⟨htn, _⟩ | ⟨hts, _⟩
                  · rw [htn] at ht'; cases ht'
                  · rw [hts, Option.some.injEq] at ht'; exact ht'.symm
              refine ⟨[ev],
                { rel := fun _ => ⟨q', { runs := hrun1, inv := hinv', v6_entries := hinv6', kept := hkept', now_eq := hnow1 }⟩,
                  at_clock := hat_ev,
                  on_time := (onTime_of_runs mem c e4 e6 g4 g6 s s' l _ q q' hrun hinv hrun1 hinv' _ hat_ev),
                  held_then := (fun h => by cases h),
                  refused := (fun _ h => by cases h) }⟩
            · have hrun2 : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices)
                  (l ++ [ev, ev2]) q2 := by
                rw [show l ++ [ev, ev2] = (l ++ [ev]) ++ [ev2] by simp]
                exact .snoc hrun1 hstep2
              have hnow2 : s'.host.now.val = r.latest (l ++ [ev, ev2]) := by
                rw [show l ++ [ev, ev2] = (l ++ [ev]) ++ [ev2] by simp,
                  latest_append, ← hnow1]
                rcases htm2 with htn2 | hts2
                · rw [latest_singleton_none _ _ htn2]; simp
                · rw [latest_singleton_some _ _ _ hts2, hnow_t, Nat.max_self]
              have hkept2 := kept_step (xs := .below (.Packet (.Ipv6 p mc)) :: Machines.Calls.answer .Done) hrun2 hkept
                (by simp [Machines.Calls.tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, hbel, hbel2, ipWire_eq_wire])
                (by simp [Machines.Calls.tookAbove, Machines.Calls.answer, habv, habv2])
                (by simp [Machines.Calls.ups, Machines.Calls.answer, hup, hup2])
                (by simp [Machines.Calls.downs, Machines.Calls.answer, hdwn, hdwn2])
              have hat_ev : r.At (r.clock l now) [ev, ev2] := fun x hx t' ht' => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                  rcases hx with rfl | rfl
                  · rcases htm with ⟨htn, _⟩ | ⟨hts, _⟩
                    · rw [htn] at ht'; cases ht'
                    · rw [hts, Option.some.injEq] at ht'; exact ht'.symm
                  · rcases htm2 with htn2 | hts2
                    · rw [htn2] at ht'; cases ht'
                    · rw [hts2, Option.some.injEq] at ht'; exact ht'.symm
              refine ⟨[ev, ev2],
                { rel := fun _ => ⟨q2, { runs := hrun2, inv := hinv2, v6_entries := hinv6_2, kept := hkept2, now_eq := hnow2 }⟩,
                  at_clock := hat_ev,
                  on_time := (onTime_of_runs mem c e4 e6 g4 g6 s s' l _ q q2 hrun hinv hrun2 hinv2 _ hat_ev),
                  held_then := (fun h => by cases h),
                  refused := (fun _ h => by cases h) }⟩
          · have hkept' := kept_step (xs := .below (.Packet (.Ipv6 p mc)) :: Machines.Calls.answer (.Up u)) hrun1 hkept
              (by simp [Machines.Calls.tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, hbel, ipWire_eq_wire])
              (by simp [Machines.Calls.tookAbove, Machines.Calls.answer, habv])
              (by simp [Machines.Calls.ups, Machines.Calls.answer, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil,
                    hup, readUp6_to_reading u u' hru])
              (by simp [Machines.Calls.downs, Machines.Calls.answer, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil, hdwn])
            have hrel_core' : IpRelCore mem c e4 e6 g4 g6 s' (l ++ [ev])
                (h ++ .below (.Packet (.Ipv6 p mc)) :: Machines.Calls.answer (.Up u)) :=
              ⟨q', { runs := hrun1, inv := hinv', v6_entries := hinv6', kept := hkept', now_eq := hnow1 }⟩
            have hupward : ∃ up, u = .Upward up := by
              cases hu_eq : u with
              | Upward up => exact ⟨up, rfl⟩
              | ProbeDue _ _ => rw [hu_eq] at hru; cases hru
            have herr_now : ∀ pr er, u = .Upward (.Error pr er) → min now.val (U64.max - 1) ≤ s'.host.now.val := by
              intro pr er hu_eq
              rw [hu_eq] at hru
              cases u' with
              | upward up' =>
                cases up' with
                | error pr' er' =>
                  rcases htm with ⟨htn, _⟩ | ⟨_, hnw⟩
                  · exfalso
                    cases ev with
                    | recv6 _ _ out0 =>
                      simp only [Whole.whole, Machines.Rfc.ofSteps] at hup
                      cases out0 with
                      | none | transport _ _ => cases hup
                      | error _ _ =>
                        rcases hstep.1 with ⟨hrec, _⟩ | ⟨_, hc, _⟩
                        · exact hrec
                        · cases hc
                    | icmp6 _ _ _ _ _ _ | frag6 _ _ _ _ _ | reject6 _ _ _ _ _ => cases htn
                    | _ => cases hbel
                  · rw [hnw, hclk]; exact Nat.le_max_left _ _
                | _ => cases hru
              | _ => cases hru
            have hat_ev : r.At (r.clock l now) [ev] := fun x hx t' ht' => by
                simp only [List.mem_singleton] at hx; subst hx
                rcases htm with ⟨htn, _⟩ | ⟨hts, _⟩
                · rw [htn] at ht'; cases ht'
                · rw [hts, Option.some.injEq] at ht'; exact ht'.symm
            refine ⟨[ev],
                { rel := fun _ => hrel_core',
                  at_clock := hat_ev,
                  on_time := (onTime_of_runs mem c e4 e6 g4 g6 s s' l _ q q' hrun hinv hrun1 hinv' _ hat_ev),
                  held_then := (fun h => by cases h),
                  refused := ?_ }⟩
            intro x hx why hbu
            injection hx with hx; subst hx
            obtain ⟨s'', es', hrf⟩ := ip_refused_v6 mem c e4 e6 g4 g6 now u hrel_core' htr herr_now hupward why hbu
            exact ⟨s'', es', hrf.refused_eq, hrf.rel, hrf.at_clock, hrf.on_time⟩
          · have hkept' := kept_step (xs := [.below (.Packet (.Ipv6 p mc))]) hrun1 hkept
              (by simp [Machines.Calls.tookBelow, RfcFormIpReading.ipReading, hbel, ipWire_eq_wire])
              (by simp [Machines.Calls.tookAbove, habv])
              (by simp [Machines.Calls.ups, hup])
              (by simp [Machines.Calls.downs, hdwn])
            have hat_ev : r.At (r.clock l now) [ev] := fun x hx t' ht' => by
                simp only [List.mem_singleton] at hx; subst hx
                rcases htm with ⟨htn, _⟩ | ⟨hts, _⟩
                · rw [htn] at ht'; cases ht'
                · rw [hts, Option.some.injEq] at ht'; exact ht'.symm
            refine ⟨[ev],
                { rel := (fun h => absurd rfl h),
                  at_clock := hat_ev,
                  on_time := (held_v6_onTime mem c e4 e6 g4 g6 hrun (fun k r hm _ => hinv.sound k r hm) hrun1 hhd _ hnow_t.symm hat_ev),
                  held_then := (fun _ => heldThen_v6 mem c e4 e6 g4 g6 now hrun1 hkept' hnow1
                (by rw [hnow_t, hclk]; exact Nat.le_max_left _ _) hhd),
                  refused := (fun _ h => by cases h) }⟩
      | Failure f =>
        let f' : StackBoundary.LinkFailure :=
          { ipv6 := match f.destination with | .V6 _ => true | .V4 _ => false
            source := RfcFormIpReading.ipAddrOf f.source
            destination := RfcFormIpReading.ipAddrOf f.destination
            tos := f.tos.val
            nextHop := RfcFormIpReading.ipAddrOf f.next_hop }
        have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.linkFailure f') q :=
          ⟨q.paths, Or.inl rfl, rfl⟩
        have hrun' := Machines.Rfc.Runs.snoc hrun hstep
        have hkept' := kept_step (xs := .below (.Packet (.Failure f)) :: Machines.Calls.answer .Done) hrun' hkept
          (by simp [Machines.Calls.tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, Whole.whole, Machines.Rfc.ofSteps, f']; rfl)
          (by simp [Machines.Calls.tookAbove, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.ups, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.downs, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
        refine ⟨.Done, s, (by
          show Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive mem s now (.Packet (.Failure f)) = ok (.Done, s)
          unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
          rw [call_time_eq, bind_ok]), trivial, Or.inl ⟨[.linkFailure f'],
          fun _ => ⟨q, { runs := hrun', inv := hinv, v6_entries := hinv6, kept := hkept', now_eq := ?_ }⟩,
          (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht'),
          (onTime_of_runs mem c e4 e6 g4 g6 s s l _ q q hrun hinv hrun' hinv _
              (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht')),
          (fun h => by cases h), (fun _ h => by cases h)⟩⟩
        rw [latest_append, latest_singleton_none _ _ rfl, ← hnow_eq]; simp
    | Unreachable u_ =>
      obtain ⟨s', hunr, hnow', hinv'⟩ :=
        IpLayerDropTo.unreachable_spec mem c e4 e6 g4 g6 s q hinv u_.next_hop
      have hfil : q.owed.filter (IpLayerDropTo.Keep u_.next_hop) =
          q.owed.filter (fun f => decide (f.nextHop ≠ RfcFormIpReading.ipAddrOf u_.next_hop)) := by
        rw [ipAddrOf_eq]; rfl
      have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
          (.linkUnreachable (RfcFormIpReading.ipAddrOf u_.next_hop))
          { q with owed := q.owed.filter (IpLayerDropTo.Keep u_.next_hop) } := by
        show _ = _
        exact congrArg (fun o => ({ q with owed := o } : Whole.State)) hfil
      have hrun' := Machines.Rfc.Runs.snoc hrun hstep
      have harr : m.arrive s now (.Unreachable u_) = ok (.Done, s') := by
        show Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive mem s now (.Unreachable u_) = ok (.Done, s')
        unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
        rw [call_time_eq, bind_ok]
        change (do
          let s1 ← Ip.unreachable mem s u_.next_hop
          ok (fictionet_core.layer.Arrival.Done, s1)) = _
        rw [hunr, bind_tc_ok]
      refine ⟨.Done, s', harr, trivial, Or.inl ⟨[.linkUnreachable (RfcFormIpReading.ipAddrOf u_.next_hop)],
        fun _ => ⟨_, { runs := hrun', inv := hinv', v6_entries := hinv6, kept := ?_, now_eq := ?_ }⟩,
        (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht'),
        (onTime_of_runs mem c e4 e6 g4 g6 s s' l _ q _ hrun hinv hrun' hinv' _
            (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht')),
        (fun h => by cases h), (fun _ h => by cases h)⟩⟩
      · exact kept_step hrun' hkept
          (by simp [Machines.Calls.tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, Whole.whole, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.tookAbove, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.ups, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.downs, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
      · rw [hnow', latest_append, latest_singleton_none _ _ rfl, ← hnow_eq]; simp
    | Parameters p_ =>
      obtain ⟨host, q', hlp⟩ :=
        link_parameters_inv mem c e4 e6 g4 g6 s q hinv p_
      have native := hlp.run
      have hnow' := hlp.now_eq
      have hstep := hlp.step
      have hinv' := hlp.inv
      let s' := { s with host := host }
      let ev : Whole.Ev := .linkMtu (RfcFormIpReading.ipLinkParametersOf p_)
      have hrun' := Machines.Rfc.Runs.snoc hrun hstep
      have hqr := (IpLayerRuns.step_frame hstep (fun h => h)).1
      have hinv6' : ReasmV6Inv (hostOf c e4 e6 g4 g6) q'.reasm := by
        rw [hqr]
        exact hinv6
      have arrival : m.arrive s now (.Parameters p_) = ok (.Done, s') := by
        show Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive mem s now (.Parameters p_) = ok (.Done, s')
        unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
        rw [call_time_eq, bind_ok]
        change (do
          let updated ← Host.link_parameters mem s.host p_
          ok (fictionet_core.layer.Arrival.Done, { s with host := updated })) = _
        rw [native, bind_tc_ok]
      refine ⟨.Done, s', arrival, trivial, Or.inl ⟨[ev],
        fun _ => ⟨q', { runs := hrun', inv := hinv', v6_entries := hinv6', kept := ?_, now_eq := ?_ }⟩,
        (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht'),
        (onTime_of_runs mem c e4 e6 g4 g6 s s' l _ q q' hrun hinv hrun' hinv' _
          (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht')),
        (fun h => by cases h), (fun _ h => by cases h)⟩⟩
      · exact kept_step hrun' hkept
          (by simp [Machines.Calls.tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, Whole.whole, Machines.Rfc.ofSteps, ev])
          (by simp [Machines.Calls.tookAbove, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps, ev])
          (by simp [Machines.Calls.ups, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps, ev])
          (by simp [Machines.Calls.downs, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps, ev])
      · change host.now.val = _
        rw [hnow', latest_append, latest_singleton_none _ _ rfl, ← hnow_eq]
        simp
    | Address r_ =>
      let f' : StackBoundary.LinkFailure :=
        { ipv6 := false, source := [], destination := [], tos := 0, nextHop := [] }
      have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.linkFailure f') q :=
        ⟨q.paths, Or.inl rfl, rfl⟩
      have hrun' := Machines.Rfc.Runs.snoc hrun hstep
      refine ⟨.Done, s, (by
        show Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive mem s now (.Address r_) = ok (.Done, s)
        unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
        rw [call_time_eq, bind_ok]), trivial, Or.inl ⟨[.linkFailure f'],
        fun _ => ⟨q, { runs := hrun', inv := hinv, v6_entries := hinv6, kept := ?_, now_eq := ?_ }⟩,
        (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht'),
        (onTime_of_runs mem c e4 e6 g4 g6 s s l _ q q hrun hinv hrun' hinv _
            (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht')),
        (fun h => by cases h), (fun _ h => by cases h)⟩⟩
      · exact kept_step hrun' hkept
          (by simp [Machines.Calls.tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, Whole.whole, Machines.Rfc.ofSteps, f'])
          (by simp [Machines.Calls.tookAbove, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.ups, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.downs, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
      · rw [latest_append, latest_singleton_none _ _ rfl, ← hnow_eq]; simp
  · -- `call` (`Ip.max_sizes4`)
    intro s l h now qy _ hrel
    obtain ⟨q, hrq⟩ := hrel
    have hrun := hrq.runs
    have hinv := hrq.inv
    have hinv6 := hrq.v6_entries
    have hkept := hrq.kept
    have hnow_eq := hrq.now_eq
    obtain ⟨ans, hans_ok, hstep⟩ := max_sizes4_spec mem c e4 e6 g4 g6 s q now qy hinv
    let ev : Whole.Ev := .maxSizes ⟨false, natBytes 4 qy.1.val, natBytes 4 qy.2.1.val, qy.2.2.val⟩ ans.1.val ans.2.val
    have hrun' := Machines.Rfc.Runs.snoc hrun hstep
    have hkept' := kept_step (xs := [.above (.call qy), .up (.answer ans)]) hrun' hkept
      (by simp [Machines.Calls.tookBelow, ev, Whole.whole, Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.tookAbove, RfcFormIpReading.ipReading, ev, Whole.whole, Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil,
            RfcFormIpReading.ipReading, ev, Whole.whole, Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil,
            ev, Whole.whole, Machines.Rfc.ofSteps])
    refine ⟨ans, s, [ev], by simp [hans_ok],
      ⟨q, { runs := hrun', inv := hinv, v6_entries := hinv6, kept := hkept', now_eq := ?_ }⟩,
      (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht'),
      onTime_of_runs mem c e4 e6 g4 g6 s s l _ q q hrun hinv hrun' hinv _
          (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht')⟩
    rw [latest_append, latest_singleton_none _ _ rfl, ← hnow_eq]; simp
  · -- `pull`
    intro s l h now hrel
    obtain ⟨q, hrq⟩ := hrel
    have hrun := hrq.runs
    have hinv := hrq.inv
    have hinv6 := hrq.v6_entries
    have hkept := hrq.kept
    have hnow_eq := hrq.now_eq
    refine ⟨.Nothing, s, [], pull_spec mem s now,
      by simp only [List.append_nil, Machines.Calls.pulled]; exact ⟨q, { runs := hrun, inv := hinv, v6_entries := hinv6, kept := hkept, now_eq := hnow_eq }⟩,
      (fun _ h => by cases h),
      fun hrec => by simpa using hrec,
      fun _ h => by cases h⟩
  · -- `header`
    intro s l h rq hrel
    obtain ⟨q, hrq⟩ := hrel
    have hrun := hrq.runs
    have hinv := hrq.inv
    have hinv6 := hrq.v6_entries
    have hkept := hrq.kept
    have hnow_eq := hrq.now_eq
    obtain ⟨o, hhs⟩ := header_spec mem c e4 e6 g4 g6 s q rq hinv
    have ho_ok := hhs.header_eq
    have hnow_case := hhs.now
    have hlater_case := hhs.later
    have hnever_case := hhs.never
    refine ⟨o, ho_ok, ?_, ?_, ?_⟩
    · intro hd ho_eq
      obtain ⟨hlen_mtu, hleast0, hbytes_eq, hwrap_spec, hunsent_spec⟩ := hnow_case hd ho_eq
      have hmtu_le : c.mtu.val ≤ 65535 := hinv.cfgOk.mtu_le
      refine ⟨by simp only [RfcFormIpReading.ipMaxPacketLen]; omega, by omega, ?_, ?_⟩
      · intro now out hle_out hsized
        have hout_eq : out.length = hd.len.val + rq.payload.val := by omega
        have hclk : r.clock l now = max (min now.val (U64.max - 1)) s.host.now.val := by
          simp only [Machines.Rfc.clock, Machines.callTime, r, hnow_eq]
        obtain ⟨s', out', e, q', hwrap_ok, hout'_len, hdrop', hstep, hbel, habv, hup, hdwn, htm,
          hnow', _, _, hqr', hinv'⟩ := hwrap_spec now (r.clock l now) out hout_eq
        have hrun' := Machines.Rfc.Runs.snoc hrun hstep
        have hpad_eq : Machines.Calls.pad hd.least.val out'.val = out'.val :=
          Machines.Calls.pad_of_le (by rw [hleast0]; exact Nat.zero_le _)
        have hkept' := kept_step (xs := [.above (.unit rq (out.val.drop hd.len.val)),
            .down (.unit hd.requested (Machines.Calls.pad hd.least.val out'.val))]) hrun' hkept
          (by simp [Machines.Calls.tookBelow, hbel])
          (by simp [Machines.Calls.tookAbove, RfcFormIpReading.ipReading, habv, ipSendOf_eq, ipWire_eq_wire])
          (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil, hup])
          (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil,
                RfcFormIpReading.ipReading, hdwn, hpad_eq, ipAddrOf_eq, ipWire_eq_wire])
        have hnow_fin : s'.host.now.val = r.latest (l ++ [e]) := by
          rw [latest_append, latest_singleton_some _ _ _ htm, ← hnow_eq, hnow', hclk]
          omega
        have hat_ev : r.At (r.clock l now) [e] := by
          intro x hx t' ht'
          simp only [List.mem_singleton] at hx; subst hx
          rw [htm, Option.some.injEq] at ht'; exact ht'.symm
        refine ⟨s', out', [e], hwrap_ok, hout'_len, hdrop',
          by show (Machines.Calls.pad hd.least.val out'.val).length = hd.requested.bytes.val
             rw [hpad_eq]; show out'.length = hd.requested.bytes.val; rw [hout'_len, hout_eq, hbytes_eq],
          ⟨q', { runs := hrun', inv := hinv', v6_entries := by rw [hqr']; exact hinv6, kept := hkept', now_eq := hnow_fin }⟩,
          hat_ev,
          onTime_of_runs mem c e4 e6 g4 g6 s s' l _ q q' hrun hinv hrun' hinv' _ hat_ev⟩
      · intro now f
        obtain ⟨e, hstep, hbel, habv, hup, hdwn, htm⟩ := hunsent_spec (r.clock l now) f
        have hrun' := Machines.Rfc.Runs.snoc hrun hstep
        have hkept' := kept_step (xs := [.above (.request rq), .down (.request hd.requested),
            .unsent f, .up (.never f)]) hrun' hkept
          (by simp [Machines.Calls.tookBelow, RfcFormIpReading.ipReading, hbel, ipSendRefusalOf_eq])
          (by simp [Machines.Calls.tookAbove, RfcFormIpReading.ipReading, habv, ipSendOf_eq])
          (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil,
                RfcFormIpReading.ipReading, hup, ipSendRefusalOf_eq])
          (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil,
                RfcFormIpReading.ipReading, hdwn, ipAddrOf_eq])
        refine ⟨[e], ⟨q, { runs := hrun', inv := hinv, v6_entries := hinv6, kept := hkept', now_eq := ?_ }⟩,
          (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; rw [htm] at ht'; cases ht'),
          onTime_of_runs mem c e4 e6 g4 g6 s s l _ q q hrun hinv hrun' hinv _
              (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; rw [htm] at ht'; cases ht')⟩
        rw [latest_append, latest_singleton_none _ _ htm, ← hnow_eq]; simp
    · intro ho_eq now s' hwant _
      dsimp only [m] at hwant
      obtain ⟨hww_arm, w0, hwake0, hw0_ne⟩ := hlater_case ho_eq now s' hwant
      obtain ⟨s'_w, hwt⟩ := want_spec mem c e4 e6 g4 g6 s q now rq hinv
      have hwant_w := hwt.want_eq
      have hs'_now := hwt.now_eq
      have hinv_s' := hwt.inv
      rw [hwant, Result.ok.injEq] at hwant_w; subst hwant_w
      refine ⟨Or.inl ⟨w0, hwake0, hw0_ne⟩, ?_⟩
      intro s'' hprep_none
      dsimp only [m] at hprep_none
      obtain ⟨q1_p, _, _, hp⟩ :=
        ip_prepare_spec_at mem c e4 e6 g4 g6 s' q now hinv_s' hinv6 (hinv_s'.unfinished hrun) hprep_none
      have hinv1_p := hp.inv
      have hww1_arm := hp.want_arm
      have hq1_nil : q1_p.owed = [] := hp.none_owed_nil rfl
      have hww_ne_max : s''.host.want_wake ≠ core.num.U64.MAX :=
        hww1_arm (by rw [hs'_now]; exact hww_arm)
      obtain ⟨w, hwk⟩ := wake_spec mem c e4 e6 g4 g6 s'' q1_p hinv1_p
      have hw_ok := hwk.wake_eq
      have hw_min := hwk.min_eq
      refine ⟨w, hw_ok, ?_⟩
      intro hw_max
      have hle : w.val ≤ s''.host.want_wake.val := by rw [hw_min hq1_nil]; exact Nat.min_le_left _ _
      have hww_le : s''.host.want_wake.val ≤ U64.max := by scalar_tac
      exact hww_ne_max (UScalar.eq_of_val_eq (by rw [hmax64]; omega))
    · intro f ho_eq now
      obtain ⟨e, hstep, hbel, habv, hup, hdwn, htm⟩ := hnever_case f ho_eq (r.clock l now)
      have hrun' := Machines.Rfc.Runs.snoc hrun hstep
      have hkept' := kept_step (xs := [.above (.request rq), .up (.never f)]) hrun' hkept
        (by simp [Machines.Calls.tookBelow, hbel])
        (by simp [Machines.Calls.tookAbove, RfcFormIpReading.ipReading, habv, ipSendOf_eq])
        (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil,
              RfcFormIpReading.ipReading, hup, ipSendRefusalOf_eq])
        (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil, hdwn])
      refine ⟨[e], ⟨q, { runs := hrun', inv := hinv, v6_entries := hinv6, kept := hkept', now_eq := ?_ }⟩,
        (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; rw [htm] at ht'; cases ht'),
        onTime_of_runs mem c e4 e6 g4 g6 s s l _ q q hrun hinv hrun' hinv _
            (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; rw [htm] at ht'; cases ht')⟩
      rw [latest_append, latest_singleton_none _ _ htm, ← hnow_eq]; simp
  · -- `want`
    intro s l h now rq hrel
    obtain ⟨q, hrq⟩ := hrel
    have hrun := hrq.runs
    have hinv := hrq.inv
    have hinv6 := hrq.v6_entries
    have hkept := hrq.kept
    have hnow_eq := hrq.now_eq
    obtain ⟨s', hwt⟩ := want_spec mem c e4 e6 g4 g6 s q now rq hinv
    have hwant_ok := hwt.want_eq
    have hnow' := hwt.now_eq
    have hinv' := hwt.inv
    refine ⟨s', [], hwant_ok,
      ⟨q, { runs := by simpa using hrun, inv := hinv', v6_entries := hinv6, kept := by simpa using hkept, now_eq := by rw [hnow']; simpa using hnow_eq }⟩,
      (fun _ h => by cases h),
      fun hrec => by simpa using hrec⟩
  · -- `prepare`
    intro s l h now hrel
    obtain ⟨q, hrq⟩ := hrel
    have hrun := hrq.runs
    have hinv := hrq.inv
    have hinv6 := hrq.v6_entries
    have hkept := hrq.kept
    have hnow_eq := hrq.now_eq
    have hclk : r.clock l now = max (min now.val (U64.max - 1)) s.host.now.val := by
      simp only [Machines.Rfc.clock, Machines.callTime, r, hnow_eq]
    obtain ⟨P⟩ := ip_prepare_out mem c e4 e6 g4 g6 s q now hinv hinv6 (hinv.unfinished hrun)
    have hprep_ok := P.post.prepare_eq
    have hinv1 := P.post.inv
    have hinv6_1 := P.post.v6_inv
    have hnow_nil := P.post.now_idle
    have hnow_cons := P.post.now_moved
    have hruns1 := P.post.runs
    have hio1 := P.post.silent
    have hnil := P.post.owed_nil_none
    have honone := P.post.none_owed_nil
    have hcons := P.post.front
    have hndue1 := P.post.not_due
    set E := P.ds.map (Whole.Ev.outTooBig (max (min now.val (U64.max - 1)) s.host.now.val)) ++ P.es with hE
    have hrun1 := runs_append_list hrun hruns1
    have hkept1 := kept_step (xs := []) hrun1 hkept
      (by simp [Machines.Calls.tookBelow, List.flatMap_eq_nil_iff.mpr (fun e he => (hio1 e he).1)])
      (by simp [Machines.Calls.tookAbove, List.flatMap_eq_nil_iff.mpr (fun e he => (hio1 e he).2.1)])
      (by simp [Machines.Calls.ups, List.flatMap_eq_nil_iff.mpr (fun e he => (hio1 e he).2.2.1)])
      (by simp [Machines.Calls.downs, List.flatMap_eq_nil_iff.mpr (fun e he => (hio1 e he).2.2.2.1)])
    have hnow1 : P.s'.host.now.val = r.latest (l ++ E) := by
      rw [latest_append, ← hnow_eq]
      cases hes : E with
      | nil =>
        have hde : P.ds = [] ∧ P.es = [] := by simpa [E] using hes
        rw [hnow_nil hde.1 hde.2]; simp [Machines.Rfc.latest]
      | cons e0 rest =>
        have hde : P.ds ≠ [] ∨ P.es ≠ [] := by
          by_cases h1 : P.ds = []
          · right; intro h2; rw [hE, h1, h2] at hes; simp at hes
          · exact Or.inl h1
        rw [hnow_cons hde,
          latest_all_some r (e0 :: rest) (max (min now.val (U64.max - 1)) s.host.now.val)
            (fun e he => (hio1 e (by rw [hes]; exact he)).2.2.2.2) (List.cons_ne_nil _ _)]
        omega
    have hrel1 : IpRelCore mem c e4 e6 g4 g6 P.s' (l ++ E) h :=
      ⟨P.q', { runs := hrun1, inv := hinv1, v6_entries := hinv6_1, kept := by simpa using hkept1, now_eq := hnow1 }⟩
    have hat1 : r.At (r.clock l now) E :=
      fun e he t' ht' => by rw [(hio1 e he).2.2.2.2, Option.some.injEq] at ht'; rw [← ht', hclk]
    refine ⟨P.o, P.s', E, hprep_ok, hrel1, hat1, ?_, ?_⟩
    · intro hd ho_eq
      cases hq1 : P.q'.owed with
      | nil =>
        have hnone := hnil hq1
        rw [ho_eq] at hnone; cases hnone
      | cons f rest =>
        obtain ⟨hd0, hsome, hlen_f, hlen_mtu, hnh_f, hby_f, htos_f, _, hfit_f⟩ := hcons f rest hq1
        rw [ho_eq, Option.some.injEq] at hsome; subst hsome
        have hmtu_le : c.mtu.val ≤ 65535 := hinv1.cfgOk.mtu_le
        refine ⟨by simp only [RfcFormIpReading.ipMaxPacketLen]; omega, by show hd.len.val = hd.requested.bytes.val; omega,
          onTime_of_runs mem c e4 e6 g4 g6 s P.s' l E q P.q' hrun hinv hrun1 hinv1 _ hat1,
          ?_, ?_, ?_⟩
        · -- `emit`
          intro out hout_len
          set t2 := r.clock (l ++ E) now
          have ht2 : t2 = max (min now.val (U64.max - 1)) P.s'.host.now.val := by
            simp only [t2, Machines.Rfc.clock, Machines.callTime, r, ← hnow1]
          obtain ⟨s2, out', q2, hem⟩ :=
            emit_spec mem c e4 e6 g4 g6 P.s' P.q' now t2 f rest out hinv1 hq1 (by omega) hfit_f
          have hemit_ok := hem.emit_eq
          have hout'_len := hem.length_eq
          have hout'_w := hem.wire_eq
          have hnow2 := hem.now_val
          have hqr2 := hem.q_reasm_eq
          have hstep2 := hem.step
          have hinv2 := hem.inv
          have hrun2 := Machines.Rfc.Runs.snoc hrun1 hstep2
          have hkept2 := kept_step (xs := [.down (.unit hd.requested out'.val)]) hrun2 (by simpa using hkept1)
            (by simp [Machines.Calls.tookBelow, Whole.whole, Machines.Rfc.ofSteps])
            (by simp [Machines.Calls.tookAbove, Whole.whole, Machines.Rfc.ofSteps])
            (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil, Whole.whole, Machines.Rfc.ofSteps])
            (by
              simp only [Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil,
                List.flatMap_singleton, Whole.whole, Machines.Rfc.ofSteps, List.forall₂_cons,
                RfcFormIpReading.ipReading, ipAddrOf_eq, ipWire_eq_wire, hnh_f, hout'_w, htos_f]
              exact ⟨by cases f; trivial, List.Forall₂.nil⟩)
          have hat_ev : r.At t2 [.out t2 f] := by
            intro x hx t' ht'
            simp only [List.mem_singleton] at hx; subst hx
            simp only [r, Whole.whole, Machines.Rfc.ofSteps, Option.some.injEq] at ht'; exact ht'.symm
          refine ⟨s2, out', [.out t2 f], hemit_ok, by omega,
            ⟨q2, { runs := hrun2, inv := hinv2, v6_entries := by rw [hqr2]; exact hinv6_1, kept := hkept2, now_eq := ?_ }⟩,
            hat_ev,
            onTime_of_runs mem c e4 e6 g4 g6 P.s' s2 (l ++ E) _ P.q' q2 hrun1 hinv1 hrun2 hinv2 _ hat_ev⟩
          · rw [latest_append, latest_singleton_some _ _ t2 rfl, ← hnow1, hnow2, ht2]; omega
        · -- `unsent`
          intro why
          obtain ⟨s2, q2, hun⟩ :=
            unsent_spec mem c e4 e6 g4 g6 P.s' P.q' now why f rest hinv1 hq1
          have hunsent_ok := hun.unsent_eq
          have hnow2 := hun.now_eq
          have hqr2 := hun.q_reasm_eq
          have hstep2 := hun.step
          have hinv2 := hun.inv
          have hrun2 := Machines.Rfc.Runs.snoc hrun1 hstep2
          have hkept2 := kept_step (xs := [.down (.request hd.requested), .unsent why]) hrun2 (by simpa using hkept1)
            (by simp [Machines.Calls.tookBelow, RfcFormIpReading.ipReading, Whole.whole, Machines.Rfc.ofSteps, ipSendRefusalOf_eq])
            (by simp [Machines.Calls.tookAbove, Whole.whole, Machines.Rfc.ofSteps])
            (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil, Whole.whole, Machines.Rfc.ofSteps])
            (by
              simp only [Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil,
                List.flatMap_singleton, Whole.whole, Machines.Rfc.ofSteps, List.forall₂_cons,
                RfcFormIpReading.ipReading, ipAddrOf_eq, hnh_f, hby_f, htos_f]
              exact ⟨⟨trivial, trivial, trivial⟩, List.Forall₂.nil⟩)
          refine ⟨s2, [.outUnsent f (sendRefusalOf why)], hunsent_ok,
            ⟨q2, { runs := hrun2, inv := hinv2, v6_entries := by rw [hqr2]; exact hinv6_1, kept := hkept2, now_eq := ?_ }⟩,
            (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht'),
            onTime_of_runs mem c e4 e6 g4 g6 P.s' s2 (l ++ E) _ P.q' q2 hrun1 hinv1 hrun2 hinv2 _
                (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht')⟩
          rw [latest_append, latest_singleton_none _ _ rfl, ← hnow1, hnow2]; omega
        · -- `deferred`
          refine ⟨P.s', [], rfl,
            (by rw [List.append_nil]; exact hrel1),
            (fun _ h => by cases h),
            fun hrec => by simpa using hrec⟩
    · -- `o = none`
      intro ho_none
      have hq1_nil : P.q'.owed = [] := honone ho_none
      refine ⟨fun hrec => ?_,
        fun _ => ⟨fun _ _ _ hdue => hdue, fun w hw_ok hw_max hrec => ?_⟩⟩
      · have hrec1 := onTime_of_runs mem c e4 e6 g4 g6 s P.s' l E q P.q' hrun hinv hrun1 hinv1 (r.clock l now) hat1 hrec
        obtain ⟨hlog1, _⟩ := not_overdue_of_recoverable mem c e4 e6 g4 g6 P.s' (l ++ E) P.q' hrun1 hinv1 _ hrec1
        refine recoverable_of_not_overdue mem c e4 e6 g4 g6 P.s' (l ++ E) P.q' hrun1 hinv1.toIpInv0 hlog1 _ ?_
        intro hov
        obtain ⟨k0, r0, hov⟩ := hov.fields
        have hm0 := hov.mem
        have hlt := hov.past_deadline
        have := hndue1 (k0, r0) hm0
        rw [← hclk] at this
        dsimp only at this hlt
        omega
      dsimp only [m] at hw_ok
      obtain ⟨w0, hwk⟩ := wake_spec mem c e4 e6 g4 g6 P.s' P.q' hinv1
      have hw0_ok := hwk.wake_eq
      have hw0_max := hwk.max_idle
      rw [hw_ok, Result.ok.injEq] at hw0_ok; subst hw0_ok
      exact finished_of_nil mem c e4 e6 g4 g6 P.s' (l ++ E) P.q' hrun1
        (not_overdue_of_recoverable mem c e4 e6 g4 g6 P.s' (l ++ E) P.q' hrun1 hinv1 _ hrec).1 hq1_nil
        (hw0_max hq1_nil hw_max).1 hinv1.heldNone
  · -- `unblocked`
    intro s l h hrel
    exact ⟨s, rfl, hrel⟩
  · -- `wake`
    intro s l h hrel
    obtain ⟨q, hrq⟩ := hrel
    have hrun := hrq.runs
    have hinv := hrq.inv
    obtain ⟨w, hwk⟩ := wake_spec mem c e4 e6 g4 g6 s q hinv
    have hw_ok := hwk.wake_eq
    have hw_owed := hwk.owed_zero
    have hw_min := hwk.min_eq
    refine ⟨w, hw_ok, fun hrec t hnot => ?_⟩
    obtain ⟨hlog, _⟩ := not_overdue_of_recoverable mem c e4 e6 g4 g6 s l q hrun hinv _ hrec
    -- the log kept its deadlines, so `¬ Recoverable l t` means a reassembly is overdue at `t`
    have hov : q.Overdue (hostOf c e4 e6 g4 g6) t := by
      by_contra hno
      exact hnot (recoverable_of_not_overdue mem c e4 e6 g4 g6 s l q hrun hinv.toIpInv0 hlog t hno)
    obtain ⟨k, r0, hov⟩ := hov.fields
    have hm := hov.mem
    have hlt := hov.past_deadline
    obtain ⟨hle, hlt_max⟩ := earliest_le_first_timeout mem c e4 e6 g4 g6 s q hinv (k, r0) hm
    have hle' : s.reasm.earliest.val ≤ r0.first + timeout (hostOf c e4 e6 g4 g6) k := hle
    have hmax_pos : 0 < U64.max := by simp [U64.max, U64.numBits]
    by_cases hnil : q.owed = []
    · have hwm := hw_min hnil
      exact ⟨fun h => by omega, by omega⟩
    · have h0 := hw_owed hnil
      exact ⟨fun h => by omega, by omega⟩
  · -- `progress`
    exact ip_progress_aux mem c e4 e6 g4 g6 hto_half

end IpLayerTop
