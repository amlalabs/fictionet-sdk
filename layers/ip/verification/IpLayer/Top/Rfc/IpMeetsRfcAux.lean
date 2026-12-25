import IpLayer.Top.Rfc.IpMeetsRfcAux.Prepare
import IpLayer.Top.Rfc.PreparedRefusal
import IpLayer.Step.ArriveCall
import IpLayer.Lemmas.SpecFields.StepArrive
import IpLayer.Top.Rfc.IpProgressAux
import IpLayer.Top.Rfc.ArrivalPre
import IpLayer.Top.Rfc.IpRefusedV6
import IpLayer.Top.Rfc.IpRelDeferred
import IpLayer.Effect.Ip.Deferred
import IpLayer.Effect.Ip.Unblocked
import LayerDeferred
import IpLayer.Top.Rfc.CallPathTooBig
import IpLayer.Lemmas.FitAfterAge
import IpLayer.Top.Rfc.Hosts
import IpLayer.Top.Rfc.NoticeLink
import IpLayer.Top.Rfc.NoticeAddress

/-! # IP layer top theorem against `rfc/ip` (`Whole.whole`)

This file: `ip_meets_rfc_aux`, the `IpRelCore` refinement proof. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble
open IpLayerSend IpLayerV4 IpLayerV6 IpLayerExpire
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-- The ordinary two-event API is for transport requests. The interface's
one-way acquisition command has its own addressed replay. -/
def ipTransportApi (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    Machines.Calls.Api (Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
      RfcFormIpReading.IpCall RfcFormIpReading.IpAnswer where
  admits _ request := match request with
    | .maxSizes _ | .pathTooBig _ => True
    | .acquiring _ | .loopback _ | .reassemblyTimeout _ | .anyIp _ | .gateway4 _ _ => False
  call s now request := match request with
    | .maxSizes q => do
      let sizes ← Ip.max_sizes4 mem s now q
      ok (.sizes sizes, s)
    | .pathTooBig report => do
      let written ← Ip.path_too_big mem s now report
      ok (.taken, written)
    | .acquiring _ | .loopback _ | .reassemblyTimeout _ | .anyIp _ | .gateway4 _ _ => fail .assertionFailure

theorem ip_meets_rfc_aux
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (H : Whole.Hosts)
    (c₀ : Config) (e4 : List Cidr4) (g4 : List U32) (g6 : List U128)
    {ct : Whole.State → Prop} (hH : HostsOf H c₀ e4 g4 g6) :
    Machines.Calls.MeetsRfc
      (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused mem)
      (IpLayerTop.ipTransportApi mem)
      (Whole.whole H ipChoices)
      RfcFormIpReading.ipReading
      RfcFormIpReading.ipMaxPacketLen
      RfcFormIpReading.ipBack
      RfcFormIpReading.ipBackUp
      (IpRelHosts mem H c₀ e4 g4 g6 ct)
      (fun rq n => n = rq.payload.val)
      (fun rd n => n = rd.bytes.val) true := by
  set r := Whole.whole H ipChoices
  set m := Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused mem
  have howes_of_fits := @ip_owes_of_fits M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 mem e4 g4 g6
  constructor
  · -- `kept`
    intro s l h ⟨_, _, _, _, hrq⟩
    exact hrq.kept
  · -- `arrive`
    intro s l h now b hrel
    obtain ⟨c, e6, hc, q, hrq⟩ := hrel
    have hHq := hrq.host
    have hrunC := hrq.runs
    have hrun := hrq.runsInit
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
          v4_arrive_spec mem c e4 e6 g4 g6 s q hinv hinv6 (hinv.unfinished hrun) (callNow now) (r.clock l now)
            (by rw [hclk, callNow_val]) (by rw [hclk]; have := hinv.nowBelowMax; omega) link p
        have harr := harrive.run
        have ha_ok := harrive.not_refused
        obtain ⟨s1, q0, pre, hafter⟩ := harrive.after_pre
        have hpre := hafter.arrival_pre
        have hinv1 := hafter.inv
        have hs4x := hafter.sent4
        have hres := hafter.outcome
        have harr' : m.arrive s now (.Packet (.Ipv4 p link)) = ok (a, s') :=
          (arrive_ipv4 hinv.routes4Empty now p link).trans harr
        refine ⟨a, s', harr', by cases a <;> exact trivial, ?_⟩
        obtain ⟨hrun_preC, hH_pre, hio_pre, hnow1pre, haged_pre⟩ := pre_of_arrival hpre hHq hrunC
        have hrun_pre := runs_start_imp (fun _ h => h.1) hrun_preC
        have hpf :=
          pre_facts mem H c e4 e6 g4 g6 now (r.clock l now) hrun hinv hkept hnow_eq hclk hrun_pre hH_pre hinv1 hio_pre hnow1pre
        have hkept_pre := hpf.kept
        have hnow_pre := hpf.now_eq
        have hclk_pre := hpf.clock_eq
        have hat_pre := hpf.at_clock
        have hont_pre := hpf.on_time
        have hinv6_pre : ReasmV6Inv (hostOf c e4 e6 g4 g6) q0.reasm := reasmV6Inv_of_pre4 hpre hinv6
        have hmove_pre : ∀ aged n : Nat, aged ≤ n → (aged = q0.aged ∨ aged = r.clock (l ++ pre) now) →
            (n = s1.host.now.val ∨ n = r.clock (l ++ pre) now) → aged = n ∨ n = r.clock (l ++ pre) now := by
          intro aged n hle haged hn
          generalize hC : r.clock (l ++ pre) now = C at haged hn ⊢
          rw [hclk_pre] at hC
          have hb := hrq.aged
          have hc : s.host.now.val ≤ C := by rw [← hC, hclk]; exact Nat.le_max_right _ _
          have hs1 : s1.host.now.val = s.host.now.val ∨ s1.host.now.val = C := by
            rcases hnow1pre with ⟨_, h1⟩ | ⟨_, h1⟩
            · exact Or.inl h1
            · exact Or.inr (by rw [← hC]; exact h1)
          have hq0 : q0.aged = q.aged ∨ q0.aged = C := by
            rcases haged_pre with h2 | h2
            · exact Or.inl h2
            · exact Or.inr (by rw [← hC]; exact h2)
          clear hC
          omega
        rcases hres with ⟨rfl, hs_eq, _, hp1, hfits⟩ |
          ⟨ev, q', hstep, hbel, habv, hdwn, htm, hbody⟩
        · right
          obtain ⟨es_c, q_c, hrel_c, hat_c, hon_c, -⟩ := IpRelPre.close (s := s') hrun
            (fun k r hm _ => hinv.sound k r hm)
            { runs := hrun_preC, host := hH_pre, inv := by rw [hs_eq]; exact hinv1, v6_entries := hinv6_pre,
              kept := kept_offered _ hkept_pre, now_eq := by rw [hs_eq]; exact hnow_pre }
            hat_pre (by rw [hs_eq, ← hclk_pre]; exact hmove_pre _ _ hinv1.agedLe (Or.inl rfl) (Or.inl rfl))
          exact ⟨rfl, howes_of_fits now hinv hinv6 (hinv.unfinished hrun) hfits, controlOnly_of_now hrun hHq.now hp1, es_c, ⟨c, e6, hc, q_c, hrel_c⟩,
            hat_c, hon_c⟩
        · left
          rw [← hclk_pre] at htm hbody
          refine (arrive_goal_of_pre m r RfcFormIpReading.ipBackUp (IpRelHosts mem H c₀ e4 g4 g6 ct) s' a
            (.Packet (.Ipv4 p link)) now l pre h hclk_pre hat_pre hont_pre ?_).elim
            fun es hg => ⟨es, hg.rel, hg.at_clock, hg.on_time, hg.held_then, hg.refused⟩
          -- from here on, the state the `pre` events leave plays the part of the state before the arrival
          rename' s => s_o, l => l_o, q => q_o, hrun => hrun_o, hrunC => hrunC_o, hinv => hinv_o, hinv6 => hinv6_o,
            hkept => hkept_o, hnow_eq => hnow_eq_o, hclk => hclk_o
          generalize l_o ++ pre = l at hrun_pre hrun_preC hkept_pre hnow_pre hclk_pre htm hbody hmove_pre ⊢
          rename' s1 => s, q0 => q, hrun_pre => hrun, hrun_preC => hrunC, hinv1 => hinv, hinv6_pre => hinv6,
            hkept_pre => hkept, hnow_pre => hnow_eq
          have hclk : r.clock l now = max (min now.val (U64.max - 1)) s.host.now.val := by
            simp only [Machines.Rfc.clock, Machines.callTime, r, hnow_eq]
          obtain ⟨hrun1C, hrun1CH⟩ := runs_snoc_nr hrunC hH_pre hstep (by not_reconfig) (by not_sets_host)
          have hrun1 := runs_start_imp (fun _ h => h.1) hrun1C
          have hnot6_1 : ∀ t p0 g0 pos0 fld0, ev ≠ .frag6 t p0 g0 pos0 fld0 := by
            intro t p0 g0 pos0 fld0 heq; rw [heq] at hbel; cases hbel
          have hinv6_1 := reasmV6Inv_of_step hstep hnot6_1 (by rintro _ _ _ _ _ _ rfl; cases hbel) hinv6
          have hnow1 : s'.host.now.val = r.latest (l ++ [ev]) := by
            rw [latest_append, ← hnow_eq]
            rcases htm with ⟨htn, hnw⟩ | ⟨hts, hnw⟩
            · erw [hnw, latest_singleton_none _ _ htn]; simp
            · erw [hnw, latest_singleton_some _ _ _ hts, hclk]; omega
          rcases hbody with ⟨rfl, hup, hdone⟩ | ⟨u, u', rfl, hup, hru, htr, hinv', _, _⟩ | ⟨rfl, hnow_t, hup, ⟨hhd⟩, _, _⟩
          · rcases hdone with ⟨hinv', _, _⟩ | ⟨drops, left, ev2, q2, hnow_t, room, hstep2, hbel2, habv2, hup2, hdwn2, htm2, hinv2, _, _, _, hnotKept⟩
            · have hkept' := kept_step (xs := .below (.Packet (.Ipv4 p link)) :: Machines.Calls.answer .Done) hrun1 hkept
                (by simp [Whole.below_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, hbel, ipWire_eq_wire, ipCastOf_eq])
                (by simp [Whole.above_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.tookAbove, Machines.Calls.answer, habv])
                (by simp [Whole.up_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.ups, Machines.Calls.answer, hup])
                (by simp [Whole.down_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.downs, Machines.Calls.answer, hdwn])
              have hat_ev : r.At (r.clock l now) [ev] := fun x hx t' ht' => by
                  simp only [List.mem_singleton] at hx; subst hx
                  rcases htm with ⟨htn, _⟩ | ⟨hts, _⟩
                  · erw [htn] at ht'; cases ht'
                  · erw [hts, Option.some.injEq] at ht'; exact ht'.symm
              obtain ⟨es_c, q_c, hrel_c, hat_c, hon_c, -⟩ := IpRelPre.close (s := s') hrun
                (fun k r hm _ => hinv.sound k r hm)
                { runs := hrun1C, host := hrun1CH, inv := hinv', v6_entries := hinv6_1, kept := hkept', now_eq := hnow1 } hat_ev
                (hmove_pre _ _ hinv'.agedLe (IpLayerRuns.step_aged_at hstep (htm.imp (·.1) (·.1)))
                  (htm.imp (fun h => by rw [h.2]) (fun h => h.2)))
              refine ⟨es_c,
                { rel := fun _ => ⟨c, e6, hc, q_c, hrel_c⟩,
                  at_clock := hat_c,
                  on_time := hon_c,
                  held_then := (fun h => by cases h),
                  refused := (fun _ h => by cases h) }⟩
            · have hag := IpLayerV6.SilentRun6.nil.drops (t := r.clock l now) room room.full
              rw [List.nil_append] at hag
              generalize drops.map (Whole.Ev.outTooBig (r.clock l now)) = ag at hag
              have hagio := hag.silent
              have hrunAg := runs_append_steps hrun1C hrun1CH hag.runs
                (fun e he => Whole.not_reconfig_of_below_nil (H := H) (ch := ipChoices) (hagio e he).1 (hagio e he).2.1)
                (fun e he => Whole.not_setsHost_of_above_nil (H := H) (ch := ipChoices) (hagio e he).2.1)
              have hrun2 := runs_snoc_nr hrunAg.1 hrunAg.2 hstep2 (by not_reconfig) (by not_sets_host)
              have hrun2C : Machines.Rfc.Runs (fun q₀ => IpLayerRuns.Start H q₀ ∧ ct q₀) (Whole.HostStep H ipChoices)
                  (l ++ ([ev] ++ ag ++ [ev2])) q2 := by
                rw [show l ++ ([ev] ++ ag ++ [ev2]) = ((l ++ [ev]) ++ ag) ++ [ev2] by simp]
                exact hrun2.1
              have hrun2CH := hrun2.2
              have hrun2 := runs_start_imp (fun _ h => h.1) hrun2C
              have hat_ev : r.At (r.clock l now) ([ev] ++ ag ++ [ev2]) := fun x hx t' ht' => by
                  simp only [List.mem_append, List.mem_singleton] at hx
                  rcases hx with (rfl | hx) | rfl
                  · rcases htm with ⟨htn, _⟩ | ⟨hts, _⟩
                    · erw [htn] at ht'; cases ht'
                    · erw [hts, Option.some.injEq] at ht'; exact ht'.symm
                  · erw [(hagio x hx).2.2.2.2.1, Option.some.injEq] at ht'; exact ht'.symm
                  · rcases htm2 with htn2 | hts2
                    · erw [htn2] at ht'; cases ht'
                    · erw [hts2, Option.some.injEq] at ht'; exact ht'.symm
              have hnow2 : s'.host.now.val = r.latest (l ++ ([ev] ++ ag ++ [ev2])) := by
                have h1 := latest_le_of_at r _ ag (fun x hx t' ht' => hat_ev x (by simp [hx]) t' ht')
                have h2 := latest_le_of_at r _ [ev2] (fun x hx t' ht' => hat_ev x (by simp_all) t' ht')
                have e1 : r.latest ag ≤ s'.host.now.val := by rw [hnow_t]; exact h1
                have e2 : r.latest [ev2] ≤ s'.host.now.val := by rw [hnow_t]; exact h2
                rw [show l ++ ([ev] ++ ag ++ [ev2]) = ((l ++ [ev]) ++ ag) ++ [ev2] by simp,
                  latest_append, latest_append, ← hnow1]
                omega
              have hkept2 := kept_step (xs := .below (.Packet (.Ipv4 p link)) :: Machines.Calls.answer .Done) hrun2 hkept
                (by simp [Whole.below_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, hbel, hbel2,
                  ipWire_eq_wire, ipCastOf_eq, List.flatMap_eq_nil_iff.mpr (fun e he => (hagio e he).1)])
                (by simp [Whole.above_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.tookAbove, Machines.Calls.answer, habv, habv2,
                  List.flatMap_eq_nil_iff.mpr (fun e he => (hagio e he).2.1)])
                (by simp [Whole.up_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.ups, Machines.Calls.answer, hup, hup2,
                  List.flatMap_eq_nil_iff.mpr (fun e he => (hagio e he).2.2.1)])
                (by simp [Whole.down_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.downs, Machines.Calls.answer, hdwn, hdwn2,
                  List.flatMap_eq_nil_iff.mpr (fun e he => (hagio e he).2.2.2.1)])
              have hnot6_2 : ∀ t p0 g0 pos0 fld0, ev2 ≠ .frag6 t p0 g0 pos0 fld0 := by
                intro t p0 g0 pos0 fld0 heq; rw [heq] at hbel2; cases hbel2
              have hinv6_2 := reasmV6Inv_of_step hstep2 hnot6_2 hnotKept (by rw [hag.reasm_eq]; exact hinv6_1)
              obtain ⟨es_c, q_c, hrel_c, hat_c, hon_c, -⟩ := IpRelPre.close (s := s') hrun
                (fun k r hm _ => hinv.sound k r hm)
                { runs := hrun2C, host := hrun2CH, inv := hinv2, v6_entries := hinv6_2, kept := hkept2, now_eq := hnow2 } hat_ev
                (Or.inr hnow_t)
              refine ⟨es_c,
                { rel := fun _ => ⟨c, e6, hc, q_c, hrel_c⟩,
                  at_clock := hat_c,
                  on_time := hon_c,
                  held_then := (fun h => by cases h),
                  refused := (fun _ h => by cases h) }⟩
          · have hkept' := kept_step (xs := .below (.Packet (.Ipv4 p link)) :: Machines.Calls.answer (.Up u)) hrun1 hkept
              (by simp [Whole.below_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, hbel, ipWire_eq_wire, ipCastOf_eq])
              (by simp [Whole.above_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.tookAbove, Machines.Calls.answer, habv])
              (by simp [Whole.up_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.ups, Machines.Calls.answer, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil,
                    hup, readUp4_to_reading u u' hru])
              (by simp [Whole.down_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.downs, Machines.Calls.answer, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil, hdwn])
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
                      | error _ _ =>
                        rcases (step_recv4_facts hstep).receive with accepted | refused
                        · exact accepted.right.left
                        · cases refused.right
                    | icmp4 _ _ _ _ _ _ | frag4 _ _ _ | discardOverlap4 _ _ _
                    | dropFull4 _ _ _ => cases htn
                    | _ => cases hbel
                  · rw [hnw, hclk]; exact Nat.le_max_left _ _
                | _ => cases hru
              | _ => cases hru
            have hat_ev : r.At (r.clock l now) [ev] := fun x hx t' ht' => by
                simp only [List.mem_singleton] at hx; subst hx
                rcases htm with ⟨htn, _⟩ | ⟨hts, _⟩
                · erw [htn] at ht'; cases ht'
                · erw [hts, Option.some.injEq] at ht'; exact ht'.symm
            obtain ⟨es_c, q_c, hrel_c, hat_c, hon_c, -⟩ := IpRelPre.close (s := s') hrun
              (fun k r hm _ => hinv.sound k r hm)
              { runs := hrun1C, host := hrun1CH, inv := hinv', v6_entries := hinv6_1, kept := hkept', now_eq := hnow1 } hat_ev
              (hmove_pre _ _ hinv'.agedLe (IpLayerRuns.step_aged_at hstep (htm.imp (·.1) (·.1)))
                (htm.imp (fun h => by rw [h.2]) (fun h => h.2)))
            have hrel_core' : IpRelCore mem H c e4 e6 g4 g6 ct s' (l ++ es_c)
                (h ++ .below (.Packet (.Ipv4 p link)) :: Machines.Calls.answer (.Up u)) := ⟨q_c, hrel_c⟩
            refine ⟨es_c,
                { rel := fun _ => ⟨c, e6, hc, hrel_core'⟩,
                  at_clock := hat_c,
                  on_time := hon_c,
                  held_then := (fun h => by cases h),
                  refused := ?_ }⟩
            intro x hx why hbu
            injection hx with hx; subst hx
            obtain ⟨s'', es', hrf⟩ := ip_refused_v4 mem c e4 e6 g4 g6 now u hrel_core' htr herr_now hupward why hbu
            exact ⟨s'', es', hrf.refused_eq, ⟨c, e6, hc, hrf.rel⟩, hrf.at_clock, hrf.on_time⟩
          · have hkept' := kept_step (xs := [.below (.Packet (.Ipv4 p link))]) hrun1 hkept
              (by simp [Whole.below_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.tookBelow, RfcFormIpReading.ipReading, hbel, ipWire_eq_wire, ipCastOf_eq])
              (by simp [Whole.above_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.tookAbove, habv])
              (by simp [Whole.up_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.ups, hup])
              (by simp [Whole.down_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.downs, hdwn])
            have hat_ev : r.At (r.clock l now) [ev] := fun x hx t' ht' => by
                simp only [List.mem_singleton] at hx; subst hx
                rcases htm with ⟨htn, _⟩ | ⟨hts, _⟩
                · erw [htn] at ht'; cases ht'
                · erw [hts, Option.some.injEq] at ht'; exact ht'.symm
            refine ⟨[ev],
                { rel := (fun h => absurd rfl h),
                  at_clock := hat_ev,
                  on_time := (held_v4_onTime mem c e4 e6 g4 g6 hrun (fun k r hm _ => hinv.sound k r hm) hrun1 hrun1CH hhd _ hat_ev),
                  held_then := (fun _ => (heldThen_v4 mem c e4 e6 g4 g6 now hrun1C hrun1CH hinv6_1 hkept' hnow1
                (by rw [hnow_t, hclk]; exact Nat.le_max_left _ _) hhd).mono (fun _ _ _ hr => ⟨c, e6, hc, hr⟩)),
                  refused := (fun _ h => by cases h) }⟩
      | Ipv6 p mc =>
        let lc : fictionet_interface_packets.LinkCast := if mc then .Multicast else .Unicast
        have hlc_ne : (lc != .Unicast) = mc := by dsimp only [lc]; cases mc <;> simp [bne]
        obtain ⟨a, s', harr6, ha_ok, hres⟩ :=
          v6_arrive_spec mem c e4 e6 g4 g6 s q hinv hinv6 (hinv.unfinished hrun) hcnt_pos (callNow now) (r.clock l now)
            (by rw [hclk, callNow_val]) (by rw [hclk]; have := hinv.nowBelowMax; omega) lc p
        have harr : m.arrive s now (.Packet (.Ipv6 p mc)) = ok (a, s') :=
          (arrive_ipv6 hinv.routes6Empty now p mc).trans harr6
        refine ⟨a, s', harr, by cases a <;> exact trivial, ?_⟩
        rcases hres with ⟨rfl, rfl, hfits, hctrl6⟩ |
          ⟨s1, q0, pre, hpre, hinv1, hinv6_pre, hs4x, ev, q', hstep, hbel, habv, hdwn, htm, hbody⟩
        · right
          refine ⟨rfl, howes_of_fits now hinv hinv6 (hinv.unfinished hrun) hfits, controlOnly_of_now hrun hHq.now hctrl6, [],
            ⟨c, e6, hc, q, { aged := by simpa using hrq.aged, runs := by simpa using hrunC, host := hHq, inv := hinv, v6_entries := hinv6, kept := by simpa using kept_offered _ hkept, now_eq := by simpa using hnow_eq }⟩,
            (fun _ h => by cases h),
            fun hrec => by simpa using hrec⟩
        · left
          obtain ⟨hrun_preC, hH_pre, hio_pre, hnow1pre, haged_pre⟩ := pre_of_arrival hpre hHq hrunC
          have hrun_pre := runs_start_imp (fun _ h => h.1) hrun_preC
          have hpf :=
            pre_facts mem H c e4 e6 g4 g6 now (r.clock l now) hrun hinv hkept hnow_eq hclk hrun_pre hH_pre hinv1 hio_pre hnow1pre
          have hkept_pre := hpf.kept
          have hnow_pre := hpf.now_eq
          have hclk_pre := hpf.clock_eq
          have hat_pre := hpf.at_clock
          have hont_pre := hpf.on_time
          have hmove_pre : ∀ aged n : Nat, aged ≤ n → (aged = q0.aged ∨ aged = r.clock (l ++ pre) now) →
              (n = s1.host.now.val ∨ n = r.clock (l ++ pre) now) → aged = n ∨ n = r.clock (l ++ pre) now := by
            intro aged n hle haged hn
            generalize hC : r.clock (l ++ pre) now = C at haged hn ⊢
            rw [hclk_pre] at hC
            have hb := hrq.aged
            have hc : s.host.now.val ≤ C := by rw [← hC, hclk]; exact Nat.le_max_right _ _
            have hs1 : s1.host.now.val = s.host.now.val ∨ s1.host.now.val = C := by
              rcases hnow1pre with ⟨_, h1⟩ | ⟨_, h1⟩
              · exact Or.inl h1
              · exact Or.inr (by rw [← hC]; exact h1)
            have hq0 : q0.aged = q.aged ∨ q0.aged = C := by
              rcases haged_pre with h2 | h2
              · exact Or.inl h2
              · exact Or.inr (by rw [← hC]; exact h2)
            clear hC
            omega
          rw [← hclk_pre] at htm hbody
          refine (arrive_goal_of_pre m r RfcFormIpReading.ipBackUp (IpRelHosts mem H c₀ e4 g4 g6 ct) s' a
            (.Packet (.Ipv6 p mc)) now l pre h hclk_pre hat_pre hont_pre ?_).elim
            fun es hg => ⟨es, hg.rel, hg.at_clock, hg.on_time, hg.held_then, hg.refused⟩
          -- from here on, the state the `pre` events leave plays the part of the state before the arrival
          rename' s => s_o, l => l_o, q => q_o, hrun => hrun_o, hrunC => hrunC_o, hinv => hinv_o, hinv6 => hinv6_o,
            hkept => hkept_o, hnow_eq => hnow_eq_o, hclk => hclk_o
          generalize l_o ++ pre = l at hrun_pre hrun_preC hkept_pre hnow_pre hclk_pre htm hbody hmove_pre ⊢
          rename' s1 => s, q0 => q, hrun_pre => hrun, hrun_preC => hrunC, hinv1 => hinv, hinv6_pre => hinv6,
            hkept_pre => hkept, hnow_pre => hnow_eq
          have hclk : r.clock l now = max (min now.val (U64.max - 1)) s.host.now.val := by
            simp only [Machines.Rfc.clock, Machines.callTime, r, hnow_eq]
          rw [hlc_ne] at hbel
          obtain ⟨hrun1C, hrun1CH⟩ := runs_snoc_nr hrunC hH_pre hstep (by not_reconfig) (by not_sets_host)
          have hrun1 := runs_start_imp (fun _ h => h.1) hrun1C
          have hnow1 : s'.host.now.val = r.latest (l ++ [ev]) := by
            rw [latest_append, ← hnow_eq]
            rcases htm with ⟨htn, hnw⟩ | ⟨hts, hnw⟩
            · erw [hnw, latest_singleton_none _ _ htn]; simp
            · erw [hnw, latest_singleton_some _ _ _ hts, hclk]; omega
          rcases hbody with ⟨hup, ⟨rfl, hinv', hinv6', _⟩ | ⟨hnow_t, es, qn, turns, hends⟩⟩ |
            ⟨u, u', rfl, hup, hru, htr, hinv', hinv6', _⟩
          · -- the packet is refused, or changes nothing further
            have hkept' := kept_step (xs := .below (.Packet (.Ipv6 p mc)) :: Machines.Calls.answer .Done) hrun1 hkept
              (by simp [Whole.below_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, hbel, ipWire_eq_wire])
              (by simp [Whole.above_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.tookAbove, Machines.Calls.answer, habv])
              (by simp [Whole.up_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.ups, Machines.Calls.answer, hup])
              (by simp [Whole.down_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.downs, Machines.Calls.answer, hdwn])
            have hat_ev : r.At (r.clock l now) [ev] := fun x hx t' ht' => by
                simp only [List.mem_singleton] at hx; subst hx
                rcases htm with ⟨htn, _⟩ | ⟨hts, _⟩
                · erw [htn] at ht'; cases ht'
                · erw [hts, Option.some.injEq] at ht'; exact ht'.symm
            obtain ⟨es_c, q_c, hrel_c, hat_c, hon_c, -⟩ := IpRelPre.close (s := s') hrun
              (fun k r hm _ => hinv.sound k r hm)
              { runs := hrun1C, host := hrun1CH, inv := hinv', v6_entries := hinv6', kept := hkept', now_eq := hnow1 } hat_ev
              (hmove_pre _ _ hinv'.agedLe (IpLayerRuns.step_aged_at hstep (htm.imp (·.1) (·.1)))
                (htm.imp (fun h => by rw [h.2]) (fun h => h.2)))
            refine ⟨es_c,
              { rel := fun _ => ⟨c, e6, hc, q_c, hrel_c⟩,
                at_clock := hat_c,
                on_time := hon_c,
                held_then := (fun h => by cases h),
                refused := (fun _ h => by cases h) }⟩
          · -- a fragment is taken in: the turns `es`, then it waits, its reassembly ends or its packet is held
            let Silent (e : Whole.Ev) : Prop := (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).below e = [] ∧
              (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).above e = [] ∧
              (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up e = [] ∧
              (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).down e = [] ∧
              (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time e = some (r.clock l now)
            have hquiet : ∀ e ∈ es, Silent e := fun e he =>
              have s := turns.quiet (c := c) (e4 := e4) (e6 := e6) (g4 := g4) (g6 := g6) e he
              ⟨s.below, s.above, s.up, s.down, s.time⟩
            obtain ⟨hrunEC, hrunECH⟩ := runs_append_steps hrun1C hrun1CH turns.runs
              (fun e he => Whole.not_reconfig_of_below_nil (H := H) (ch := ipChoices) (hquiet e he).1 (hquiet e he).2.1)
              (fun e he => Whole.not_setsHost_of_above_nil (H := H) (ch := ipChoices) (hquiet e he).2.1)
            rw [List.append_assoc] at hrunEC
            have hrunE := runs_start_imp (fun _ h => h.1) hrunEC
            have hat_es : r.At (r.clock l now) ([ev] ++ es) := fun x hx t' ht' => by
              simp only [List.mem_append, List.mem_singleton] at hx
              rcases hx with rfl | hx
              · rcases htm with ⟨htn, _⟩ | ⟨hts, _⟩
                · erw [htn] at ht'; cases ht'
                · erw [hts, Option.some.injEq] at ht'; exact ht'.symm
              · erw [(hquiet x hx).2.2.2.2, Option.some.injEq] at ht'; exact ht'.symm
            have hnowE : s'.host.now.val = r.latest (l ++ ([ev] ++ es)) := by
              have h1 := latest_le_of_at r _ es (fun x hx t' ht' => hat_es x (by simp [hx]) t' ht')
              have e1 : r.latest es ≤ s'.host.now.val := by rw [hnow_t]; exact h1
              rw [← List.append_assoc, latest_append, ← hnow1]
              omega
            rcases hends with ⟨rfl, hinv', hinv6', _⟩ | ⟨rfl, ag, qa, ev2, q2, hag, hsilent⟩ | ⟨rfl, ⟨hhd⟩, _⟩
            · have hkept' := kept_step (xs := .below (.Packet (.Ipv6 p mc)) :: Machines.Calls.answer .Done) hrunE hkept
                (by simp [Whole.below_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, hbel, ipWire_eq_wire,
                  List.flatMap_eq_nil_iff.mpr (fun e he => (hquiet e he).1)])
                (by simp [Whole.above_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.tookAbove, Machines.Calls.answer, habv,
                  List.flatMap_eq_nil_iff.mpr (fun e he => (hquiet e he).2.1)])
                (by simp [Whole.up_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.ups, Machines.Calls.answer, hup,
                  List.flatMap_eq_nil_iff.mpr (fun e he => (hquiet e he).2.2.1)])
                (by simp [Whole.down_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.downs, Machines.Calls.answer, hdwn,
                  List.flatMap_eq_nil_iff.mpr (fun e he => (hquiet e he).2.2.2.1)])
              obtain ⟨es_c, q_c, hrel_c, hat_c, hon_c, -⟩ := IpRelPre.close (s := s') hrun
                (fun k r hm _ => hinv.sound k r hm)
                { runs := hrunEC, host := hrunECH, inv := hinv', v6_entries := hinv6', kept := hkept', now_eq := hnowE } hat_es
                (Or.inr hnow_t)
              refine ⟨es_c,
                { rel := fun _ => ⟨c, e6, hc, q_c, hrel_c⟩,
                  at_clock := hat_c,
                  on_time := hon_c,
                  held_then := (fun h => by cases h),
                  refused := (fun _ h => by cases h) }⟩
            · obtain ⟨ag', hagRuns, hagio⟩ : ∃ ag', Machines.Rfc.Runs (· = q') (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) ag' qa ∧
                  ∀ e ∈ ag', Silent e :=
                ⟨es ++ ag, IpLayerExpire.runs_append turns.runs hag.runs, fun e he => (List.mem_append.mp he).elim (hquiet e)
                  fun inside => have s := hag.silent e inside; ⟨s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1⟩⟩
              have hstep2 := hsilent.step; have hbel2 := hsilent.below; have habv2 := hsilent.above
              have hup2 := hsilent.up; have hdwn2 := hsilent.down; have htm2 := hsilent.time
              have hinv2 := hsilent.inv; have hinv6_2 := hsilent.table
              clear hag
              rename' ag => ag_o, ag' => ag
              have hrunAg := runs_append_steps hrun1C hrun1CH hagRuns
                (fun e he => Whole.not_reconfig_of_below_nil (H := H) (ch := ipChoices) (hagio e he).1 (hagio e he).2.1)
                (fun e he => Whole.not_setsHost_of_above_nil (H := H) (ch := ipChoices) (hagio e he).2.1)
              have hrun2 := runs_snoc_nr hrunAg.1 hrunAg.2 hstep2 (by not_reconfig) (by not_sets_host)
              have hrun2C : Machines.Rfc.Runs (fun q₀ => IpLayerRuns.Start H q₀ ∧ ct q₀) (Whole.HostStep H ipChoices)
                  (l ++ ([ev] ++ ag ++ [ev2])) q2 := by
                rw [show l ++ ([ev] ++ ag ++ [ev2]) = ((l ++ [ev]) ++ ag) ++ [ev2] by simp]
                exact hrun2.1
              have hrun2CH := hrun2.2
              have hrun2 := runs_start_imp (fun _ h => h.1) hrun2C
              have hat_ev : r.At (r.clock l now) ([ev] ++ ag ++ [ev2]) := fun x hx t' ht' => by
                  simp only [List.mem_append, List.mem_singleton] at hx
                  rcases hx with (rfl | hx) | rfl
                  · rcases htm with ⟨htn, _⟩ | ⟨hts, _⟩
                    · erw [htn] at ht'; cases ht'
                    · erw [hts, Option.some.injEq] at ht'; exact ht'.symm
                  · erw [(hagio x hx).2.2.2.2, Option.some.injEq] at ht'; exact ht'.symm
                  · rcases htm2 with htn2 | hts2
                    · erw [htn2] at ht'; cases ht'
                    · erw [hts2, Option.some.injEq] at ht'; exact ht'.symm
              have hnow2 : s'.host.now.val = r.latest (l ++ ([ev] ++ ag ++ [ev2])) := by
                have h1 := latest_le_of_at r _ ag (fun x hx t' ht' => hat_ev x (by simp [hx]) t' ht')
                have h2 := latest_le_of_at r _ [ev2] (fun x hx t' ht' => hat_ev x (by simp_all) t' ht')
                have e1 : r.latest ag ≤ s'.host.now.val := by rw [hnow_t]; exact h1
                have e2 : r.latest [ev2] ≤ s'.host.now.val := by rw [hnow_t]; exact h2
                rw [show l ++ ([ev] ++ ag ++ [ev2]) = ((l ++ [ev]) ++ ag) ++ [ev2] by simp,
                  latest_append, latest_append, ← hnow1]
                omega
              have hkept2 := kept_step (xs := .below (.Packet (.Ipv6 p mc)) :: Machines.Calls.answer .Done) hrun2 hkept
                (by simp [Whole.below_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, hbel, hbel2,
                  ipWire_eq_wire, List.flatMap_eq_nil_iff.mpr (fun e he => (hagio e he).1)])
                (by simp [Whole.above_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.tookAbove, Machines.Calls.answer, habv, habv2,
                  List.flatMap_eq_nil_iff.mpr (fun e he => (hagio e he).2.1)])
                (by simp [Whole.up_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.ups, Machines.Calls.answer, hup, hup2,
                  List.flatMap_eq_nil_iff.mpr (fun e he => (hagio e he).2.2.1)])
                (by simp [Whole.down_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.downs, Machines.Calls.answer, hdwn, hdwn2,
                  List.flatMap_eq_nil_iff.mpr (fun e he => (hagio e he).2.2.2.1)])
              obtain ⟨es_c, q_c, hrel_c, hat_c, hon_c, -⟩ := IpRelPre.close (s := s') hrun
                (fun k r hm _ => hinv.sound k r hm)
                { runs := hrun2C, host := hrun2CH, inv := hinv2, v6_entries := hinv6_2, kept := hkept2, now_eq := hnow2 } hat_ev
                (Or.inr hnow_t)
              refine ⟨es_c,
                { rel := fun _ => ⟨c, e6, hc, q_c, hrel_c⟩,
                  at_clock := hat_c,
                  on_time := hon_c,
                  held_then := (fun h => by cases h),
                  refused := (fun _ h => by cases h) }⟩
            · have hkept' := kept_step (xs := [.below (.Packet (.Ipv6 p mc))]) hrunE hkept
                (by simp [Whole.below_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.tookBelow, RfcFormIpReading.ipReading, hbel, ipWire_eq_wire,
                  List.flatMap_eq_nil_iff.mpr (fun e he => (hquiet e he).1)])
                (by simp [Whole.above_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.tookAbove, habv,
                  List.flatMap_eq_nil_iff.mpr (fun e he => (hquiet e he).2.1)])
                (by simp [Whole.up_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.ups, hup,
                  List.flatMap_eq_nil_iff.mpr (fun e he => (hquiet e he).2.2.1)])
                (by simp [Whole.down_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.downs, hdwn,
                  List.flatMap_eq_nil_iff.mpr (fun e he => (hquiet e he).2.2.2.1)])
              refine ⟨[ev] ++ es,
                  { rel := (fun h => absurd rfl h),
                    at_clock := hat_es,
                    on_time := (held_v6_onTime mem c e4 e6 g4 g6 hrun (fun k r hm _ => hinv.sound k r hm) hrunE hrunECH hhd _ hnow_t.symm hat_es),
                    held_then := (fun _ => (heldThen_v6 mem c e4 e6 g4 g6 now hrunEC hrunECH hkept' hnowE
                  (by rw [hnow_t, hclk]; exact Nat.le_max_left _ _) hhd).mono (fun _ _ _ hr => ⟨c, e6, hc, hr⟩)),
                    refused := (fun _ h => by cases h) }⟩
          · have hkept' := kept_step (xs := .below (.Packet (.Ipv6 p mc)) :: Machines.Calls.answer (.Up u)) hrun1 hkept
              (by simp [Whole.below_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, hbel, ipWire_eq_wire])
              (by simp [Whole.above_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.tookAbove, Machines.Calls.answer, habv])
              (by simp [Whole.up_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.ups, Machines.Calls.answer, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil,
                    hup, readUp6_to_reading u u' hru])
              (by simp [Whole.down_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.downs, Machines.Calls.answer, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil, hdwn])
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
                    | icmp6 _ _ _ _ _ _ | frag6 _ _ _ _ _ | dropFull6 _ _ _ | reject6 _ _ _ _ _ => cases htn
                    | _ => cases hbel
                  · rw [hnw, hclk]; exact Nat.le_max_left _ _
                | _ => cases hru
              | _ => cases hru
            have hat_ev : r.At (r.clock l now) [ev] := fun x hx t' ht' => by
                simp only [List.mem_singleton] at hx; subst hx
                rcases htm with ⟨htn, _⟩ | ⟨hts, _⟩
                · erw [htn] at ht'; cases ht'
                · erw [hts, Option.some.injEq] at ht'; exact ht'.symm
            obtain ⟨es_c, q_c, hrel_c, hat_c, hon_c, -⟩ := IpRelPre.close (s := s') hrun
              (fun k r hm _ => hinv.sound k r hm)
              { runs := hrun1C, host := hrun1CH, inv := hinv', v6_entries := hinv6', kept := hkept', now_eq := hnow1 } hat_ev
              (hmove_pre _ _ hinv'.agedLe (IpLayerRuns.step_aged_at hstep (htm.imp (·.1) (·.1)))
                (htm.imp (fun h => by rw [h.2]) (fun h => h.2)))
            have hrel_core' : IpRelCore mem H c e4 e6 g4 g6 ct s' (l ++ es_c)
                (h ++ .below (.Packet (.Ipv6 p mc)) :: Machines.Calls.answer (.Up u)) := ⟨q_c, hrel_c⟩
            refine ⟨es_c,
                { rel := fun _ => ⟨c, e6, hc, hrel_core'⟩,
                  at_clock := hat_c,
                  on_time := hon_c,
                  held_then := (fun h => by cases h),
                  refused := ?_ }⟩
            intro x hx why hbu
            injection hx with hx; subst hx
            obtain ⟨s'', es', hrf⟩ := ip_refused_v6 mem c e4 e6 g4 g6 now u hrel_core' htr herr_now hupward why hbu
            exact ⟨s'', es', hrf.refused_eq, ⟨c, e6, hc, hrf.rel⟩, hrf.at_clock, hrf.on_time⟩
      | Failure f => exact notice_failure mem H c₀ e4 g4 g6 now f ⟨c, e6, hc, q, hrq⟩
    | Unreachable u_ => exact notice_unreachable mem H c₀ e4 g4 g6 now u_ ⟨c, e6, hc, q, hrq⟩
    | Parameters p_ => exact notice_parameters mem H c₀ e4 g4 g6 hH now p_ ⟨c, e6, hc, q, hrq⟩
    | Address r_ => exact notice_address mem H c₀ e4 g4 g6 hH now r_ ⟨c, e6, hc, q, hrq⟩
  · -- `call`: `Ip.max_sizes4`, or `Ip.path_too_big`
    intro s l h now qy' admitted hrel
    obtain ⟨c, e6, hc, q, hrq⟩ := hrel
    have hHq := hrq.host
    cases qy' with
    | acquiring _ | loopback _ | reassemblyTimeout _ | anyIp _ | gateway4 _ _ => exact (show False from admitted).elim
    | pathTooBig t =>
      obtain ⟨s', es, h1, h2, h3, h4⟩ := call_path_too_big mem H c₀ e4 g4 g6 now t ⟨c, e6, hc, q, hrq⟩
      exact ⟨.taken, s', es, by show (do let s' ← Ip.path_too_big mem s now t; ok (_, s')) = _; rw [h1, bind_tc_ok],
        h2, h3, h4⟩
    | maxSizes qy =>
      have hrunC := hrq.runs
      have hrun := hrq.runsInit
      have hinv := hrq.inv
      have hinv6 := hrq.v6_entries
      have hkept := hrq.kept
      have hnow_eq := hrq.now_eq
      obtain ⟨ans, hans_ok, hstep⟩ := max_sizes4_spec mem c e4 e6 g4 g6 s q now qy hinv hrq.aged
      let ev : Whole.Ev := .maxSizes ⟨false, natBytes 4 qy.1.val, natBytes 4 qy.2.1.val, qy.2.2.val⟩ ans.1.val ans.2.val
      obtain ⟨hrun'C, hrun'CH⟩ := hrq.snoc hstep (by not_reconfig) (by not_sets_host)
      have hrun' := runs_start_imp (fun _ h => h.1) hrun'C
      have hkept' := kept_step (xs := [.above (.call (.maxSizes qy)), .up (.answer (.sizes ans))]) hrun' hkept
        (by simp [Machines.Calls.tookBelow, Whole.whole, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.tookAbove, RfcFormIpReading.ipReading, Whole.whole, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil,
              RfcFormIpReading.ipReading, Whole.whole, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil,
              Whole.whole, Machines.Rfc.ofSteps])
      refine ⟨.sizes ans, s, [ev], by simp [ipTransportApi, hans_ok],
        ⟨c, e6, hc, q, { runs := hrun'C, host := hrun'CH, inv := hinv, v6_entries := hinv6, kept := hkept', now_eq := ?_, aged := hrq.aged }⟩,
        (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht'),
        onTime_of_runs mem H c e4 e6 g4 g6 s s l _ q q hrun hinv (HostIs.now (by assumption)) hrun' hinv _
            (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht')⟩
      rw [latest_append, latest_singleton_none _ _ rfl, ← hnow_eq]; simp
  · -- `pull`
    intro s l h now hrel
    obtain ⟨c, e6, hc, q, hrq⟩ := hrel
    have hHq := hrq.host
    have hrunC := hrq.runs
    have hrun := hrq.runsInit
    have hinv := hrq.inv
    have hinv6 := hrq.v6_entries
    have hkept := hrq.kept
    have hnow_eq := hrq.now_eq
    refine ⟨.Nothing, s, [], pull_spec mem s now,
      by simp only [List.append_nil, Machines.Calls.pulled]; exact ⟨c, e6, hc, q, hrq⟩,
      (fun _ h => by cases h),
      fun hrec => by simpa using hrec,
      fun _ h => by cases h⟩
  · -- `header`
    intro s l h rq hrel
    obtain ⟨c, e6, hc, q, hrq⟩ := hrel
    have hHq := hrq.host
    have hrunC := hrq.runs
    have hrun := hrq.runsInit
    have hinv := hrq.inv
    have hinv6 := hrq.v6_entries
    have hkept := hrq.kept
    have hnow_eq := hrq.now_eq
    obtain ⟨o, hhs⟩ := header_spec mem c e4 e6 g4 g6 s q rq hinv hrq.aged
    have ho_ok := hhs.header_eq
    have hnow_case := hhs.now
    have hlater_case := hhs.later
    have hnever_case := hhs.never
    have header : m.LayerInst.header s rq = ok (o, s) := by
      simp only [m, Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header,
        ho_ok, bind_ok]
    refine ⟨o, s, header, ⟨c, e6, hc, q, hrq⟩, header, ?_, ?_, ?_⟩
    · intro hd ho_eq
      obtain ⟨hlen_mtu, hleast0, hbytes_eq, hwrap_spec, hunsent_spec⟩ := hnow_case hd ho_eq
      have hmtu_le : c.mtu.val ≤ 65535 := hinv.cfgOk.mtu_le
      refine ⟨by simp only [RfcFormIpReading.ipMaxPacketLen]; omega, by omega, ?_, ?_⟩
      · intro now out hle_out hsized
        have hout_eq : out.length = hd.len.val + rq.payload.val := by omega
        have hclk : r.clock l now = max (min now.val (U64.max - 1)) s.host.now.val := by
          simp only [Machines.Rfc.clock, Machines.callTime, r, hnow_eq]
        obtain ⟨s', out', e, q', hwrap_ok, hout'_len, hdrop', hstep, hbel, habv, hup, hdwn, htm,
          hnow', _, _, hqr', hinv'⟩ := hwrap_spec now (r.clock l now) out hclk hout_eq
        obtain ⟨hrun'C, hrun'CH⟩ := hrq.snoc hstep (by intro hr; cases e <;> simp only [Ev.Reconfig] at hr <;> cases habv) (by intro hs; cases e <;> simp only [Ev.SetsHost] at hs <;> cases habv)
        have hrun' := runs_start_imp (fun _ h => h.1) hrun'C
        have hpad_eq : Machines.Calls.pad hd.least.val out'.val = out'.val :=
          Machines.Calls.pad_of_le (by rw [hleast0]; exact Nat.zero_le _)
        have hkept' := kept_step (xs := [.above (.unit rq (out.val.drop hd.len.val)),
            .down (.unit hd.requested (Machines.Calls.pad hd.least.val out'.val))]) hrun' hkept
          (by simp [Whole.below_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.tookBelow, hbel])
          (by simp [Whole.above_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.tookAbove, RfcFormIpReading.ipReading, habv, ipSendOf_eq, ipWire_eq_wire])
          (by simp [Whole.up_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil, hup])
          (by simp [Whole.down_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil,
                RfcFormIpReading.ipReading, hdwn, hpad_eq, ipAddrOf_eq, ipWire_eq_wire])
        have hnow_fin : s'.host.now.val = r.latest (l ++ [e]) := by
          erw [latest_append, latest_singleton_some _ _ _ htm, ← hnow_eq, hnow', hclk]
          omega
        have hat_ev : r.At (r.clock l now) [e] := by
          intro x hx t' ht'
          simp only [List.mem_singleton] at hx; subst hx
          erw [htm, Option.some.injEq] at ht'; exact ht'.symm
        obtain ⟨es_c, q_c, hrel_c, hat_c, hon_c, -⟩ := IpRelPre.close (s := s') hrun
          (fun k r hm _ => hinv.sound k r hm)
          { runs := hrun'C, host := hrun'CH, inv := hinv', v6_entries := by rw [hqr']; exact hinv6, kept := hkept',
            now_eq := hnow_fin } hat_ev
          (Or.inr (now_of_timed hnow_fin hat_ev ⟨e, List.mem_singleton_self _, htm⟩ (latest_le_clock r l now)))
        refine ⟨s', out', es_c, hwrap_ok, hout'_len, hdrop',
          by show (Machines.Calls.pad hd.least.val out'.val).length = hd.requested.bytes.val
             rw [hpad_eq]; show out'.length = hd.requested.bytes.val; rw [hout'_len, hout_eq, hbytes_eq],
          ⟨c, e6, hc, q_c, hrel_c⟩, hat_c, hon_c⟩
      · intro f selected
        have mapped : ∃ g, Machines.Calls.headerRefusal m.LayerInst s hd.len selected f = ok g ∧
            sendRefusalOf g = sendRefusalOf f := by
          cases selected
          · exact ⟨f, rfl, rfl⟩
          · cases f with
            | TooLarge limit =>
              obtain ⟨payloadLimit, effect, _⟩ := prepared_size_refusal_rfc mem s limit hd.len
              exact ⟨.TooLarge payloadLimit, effect, rfl⟩
            | Arguments | NoRoute | LocalNetwork | AddressUnreachable6 => exact ⟨_, rfl, rfl⟩
        obtain ⟨g, forward, sameReason⟩ := mapped
        refine ⟨g, forward, fun now => ?_⟩
        obtain ⟨e, hstep, hbel, habv, hup, hdwn, htm⟩ := hunsent_spec (r.clock l now) f
        obtain ⟨hrun'C, hrun'CH⟩ := hrq.snoc hstep (by intro hr; cases e <;> simp only [Ev.Reconfig] at hr <;> cases habv) (by intro hs; cases e <;> simp only [Ev.SetsHost] at hs <;> cases habv)
        have hrun' := runs_start_imp (fun _ h => h.1) hrun'C
        have hkept' := kept_step (xs := [.above (.request rq), .down (.request hd.requested),
            .unsent f, .up (.never g)]) hrun' hkept
          (by simp [Whole.below_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.tookBelow, RfcFormIpReading.ipReading, hbel, ipSendRefusalOf_eq])
          (by simp [Whole.above_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.tookAbove, RfcFormIpReading.ipReading, habv, ipSendOf_eq])
          (by simp [Whole.up_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil,
                RfcFormIpReading.ipReading, hup, ipSendRefusalOf_eq, sameReason])
          (by simp [Whole.down_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil,
                RfcFormIpReading.ipReading, hdwn, ipAddrOf_eq])
        refine ⟨[e], ⟨c, e6, hc, q, { aged := hrq.aged, runs := hrun'C, host := hrun'CH, inv := hinv, v6_entries := hinv6, kept := hkept', now_eq := ?_ }⟩,
          (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; erw [htm] at ht'; cases ht'),
          onTime_of_runs mem H c e4 e6 g4 g6 s s l _ q q hrun hinv (HostIs.now (by assumption)) hrun' hinv _
              (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; erw [htm] at ht'; cases ht')⟩
        erw [latest_append, latest_singleton_none _ _ htm, ← hnow_eq]; simp
    · intro ho_eq now s' hwant _
      dsimp only [m] at hwant
      obtain ⟨hww_arm, w0, hwake0, hw0_ne⟩ := hlater_case ho_eq now s' hwant
      obtain ⟨s'_w, hwt⟩ := want_spec mem c e4 e6 g4 g6 s q now rq hinv hrq.aged
      have hwant_w := hwt.want_eq
      have hs'_now := hwt.now_eq
      have hinv_s' := hwt.inv
      rw [hwant, Result.ok.injEq] at hwant_w; subst hwant_w
      refine ⟨Or.inl ⟨w0, hwake0, hw0_ne⟩, ?_⟩
      intro s'' hprep_none
      dsimp only [m] at hprep_none
      obtain ⟨q1_p, _, _, _, hp⟩ :=
        ip_prepare_spec_at mem c e4 e6 g4 g6 s' q now hinv_s' hinv6 (hinv_s'.unfinished hrun) hprep_none
      have hinv1_p := hp.inv
      obtain ⟨front, readable, _, _⟩ := front_spec mem s''.host.icmp q1_p.owed hinv1_p.owed
      refine IpEffect.ip_wake_finite_when_armed mem s'' (Or.inl ⟨hinv1_p.routes4Empty, hinv1_p.routes6Empty⟩) ⟨front, readable⟩ (eff := 0) ?_
      rcases hww_arm with timer | id
      · have finite := hp.want_arm (by rw [hs'_now]; exact timer)
        have positive : 0 < s''.host.want_wake.val := by
          by_contra! nonpositive
          exact hp.want_ne_zero (UScalar.eq_of_val_eq (Nat.le_zero.mp nonpositive))
        exact Or.inl (Or.inr ⟨finite, positive⟩)
      · have stays : ¬ identificationDue s'.host (callNow now) := by
          unfold identificationDue
          rw [callNow_val, hs'_now]
          omega
        rw [IpEffect.RetryArmed, hp.ident4_wake_eq, ite_eq_right stays]
        exact Or.inr (by omega)
    · intro f ho_eq now
      obtain ⟨e, hstep, hbel, habv, hup, hdwn, htm⟩ := hnever_case f ho_eq (r.clock l now)
      obtain ⟨hrun'C, hrun'CH⟩ := hrq.snoc hstep (by intro hr; cases e <;> simp only [Ev.Reconfig] at hr <;> cases habv) (by intro hs; cases e <;> simp only [Ev.SetsHost] at hs <;> cases habv)
      have hrun' := runs_start_imp (fun _ h => h.1) hrun'C
      have hkept' := kept_step (xs := [.above (.request rq), .up (.never f)]) hrun' hkept
        (by simp [Whole.below_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.tookBelow, hbel])
        (by simp [Whole.above_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.tookAbove, RfcFormIpReading.ipReading, habv, ipSendOf_eq])
        (by simp [Whole.up_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil,
              RfcFormIpReading.ipReading, hup, ipSendRefusalOf_eq])
        (by simp [Whole.down_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil, hdwn])
      refine ⟨[e], ⟨c, e6, hc, q, { aged := hrq.aged, runs := hrun'C, host := hrun'CH, inv := hinv, v6_entries := hinv6, kept := hkept', now_eq := ?_ }⟩,
        (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; erw [htm] at ht'; cases ht'),
        onTime_of_runs mem H c e4 e6 g4 g6 s s l _ q q hrun hinv (HostIs.now (by assumption)) hrun' hinv _
            (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; erw [htm] at ht'; cases ht')⟩
      erw [latest_append, latest_singleton_none _ _ htm, ← hnow_eq]; simp
  · -- `want`
    intro s l h now rq hrel
    obtain ⟨c, e6, hc, q, hrq⟩ := hrel
    have hHq := hrq.host
    have hrunC := hrq.runs
    have hrun := hrq.runsInit
    have hinv := hrq.inv
    have hinv6 := hrq.v6_entries
    have hkept := hrq.kept
    have hnow_eq := hrq.now_eq
    obtain ⟨s', hwt⟩ := want_spec mem c e4 e6 g4 g6 s q now rq hinv hrq.aged
    have hwant_ok := hwt.want_eq
    have hnow' := hwt.now_eq
    have hinv' := hwt.inv
    refine ⟨s', [], hwant_ok,
      ⟨c, e6, hc, q, { aged := by rw [hnow']; exact hrq.aged, runs := by simpa using hrunC, host := hHq, inv := hinv', v6_entries := hinv6, kept := by simpa using hkept, now_eq := by rw [hnow']; simpa using hnow_eq }⟩,
      (fun _ h => by cases h),
      fun hrec => by simpa using hrec⟩
  · -- `prepare`
    exact fun now hrel => ip_meets_rfc_prepare mem H c₀ e4 g4 g6 now hrel
  · -- `unblocked`
    intro s l h hrel
    exact ⟨_, IpEffect.ip_unblocked_effect mem s, IpRelHosts.with_retry hrel core.num.U64.MAX none⟩
  · -- `wake`
    intro s l h hrel
    obtain ⟨c, e6, hc, q, hrq⟩ := hrel
    have hHq := hrq.host
    have hrunC := hrq.runs
    have hrun := hrq.runsInit
    have hinv := hrq.inv
    obtain ⟨w, hwk⟩ := wake_spec mem c e4 e6 g4 g6 s q hinv
    have hw_ok := hwk.wake_eq
    refine ⟨w, hw_ok, fun hrec t hnot => ?_⟩
    obtain ⟨hlog, _⟩ := not_overdue_of_recoverable mem H c e4 e6 g4 g6 s l q hrun hinv _ hrec
    -- the log kept its deadlines, so `¬ Recoverable l t` means a reassembly is overdue at `t`
    have hov : q.Overdue t := by
      by_contra hno
      exact hnot (recoverable_of_not_overdue mem H c e4 e6 g4 g6 s l q (HostIs.now (by assumption)) hrun hinv.toIpInv0 hlog t hno)
    obtain ⟨k, r0, hov⟩ := hov.fields
    have hm := hov.mem
    have hlt := hov.past_deadline
    obtain ⟨hle, hlt_max⟩ := earliest_le_first_timeout mem c e4 e6 g4 g6 s q hinv (k, r0) hm
    have hle' : s.reasm.earliest.val ≤ r0.deadline := hle
    have hmax_pos : 0 < U64.max := by simp [U64.max, U64.numBits]
    have hwe := hwk.le_earliest
    exact ⟨fun h => by omega, by omega⟩
  · -- `progress`
    exact ip_progress_aux mem H c₀ e4 g4 g6

end IpLayerTop
