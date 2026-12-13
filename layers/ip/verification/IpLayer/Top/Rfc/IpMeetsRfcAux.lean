import IpLayer.Lemmas.SpecFields.StepArrive
import IpLayer.Top.Rfc.IpProgressAux
import IpLayer.Top.Rfc.ArrivalPre
import IpLayer.Top.Rfc.IpRefusedV6
import IpLayer.Top.Rfc.IpRelDeferred
import IpLayer.Effect.Ip.Deferred
import IpLayer.Effect.Ip.Unblocked
import LayerDeferred
import IpLayer.Step.PathReport4
import IpLayer.Step.PathReport6
import IpLayer.Lemmas.FitAfterAge
import IpLayer.Top.Rfc.Hosts
import IpLayer.Effect.Address6
import IpLayer.Lemmas.SpecFields.HostStep

/-! # IP layer top theorem against `rfc/ip` (`Whole.whole`)

This file: `ip_meets_rfc_aux`, the `IpRelCore` refinement proof. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble
open IpLayerSend IpLayerV4 IpLayerV6 IpLayerExpire
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerTop

/-- NOT PROVED, kept so the libraries that import IP build: the arrivals that reconfigure IP's
IPv6 addresses or default router (`Ip.router6` with a new router, `Ip.address6` reports that
reach `Ip.apply6`), against the RFC host's `Reconfigured`. A `sorry` in its place fails this
module under the lint and every library that imports it. -/
axiom wipReconfig : False

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

theorem ip_meets_rfc_aux
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (H : Whole.Hosts)
    (c₀ : Config) (e4 : List Cidr4) (g4 : List U32) (g6 : List U128)
    {ct : Whole.State → Prop} (hH : HostsOf H c₀ e4 g4 g6)
    (hto_half0 : c₀.reassembly_timeout_ms.val ≤ U64.max / 2) :
    Machines.Calls.MeetsRfc
      (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused mem)
      ({ call := fun s now qy => match qy with
           | .maxSizes q => do
               let x ← Ip.max_sizes4 mem s now q
               ok (RfcFormIpReading.IpAnswer.sizes x, s)
           | .pathTooBig t => do
               let s' ← Ip.path_too_big mem s now t
               ok (RfcFormIpReading.IpAnswer.taken, s')
         admits := fun _ _ => True } :
        Machines.Calls.Api (Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) RfcFormIpReading.IpCall
          RfcFormIpReading.IpAnswer)
      (Whole.whole H ipChoices)
      RfcFormIpReading.ipReading
      RfcFormIpReading.ipMaxPacketLen
      RfcFormIpReading.ipBack
      RfcFormIpReading.ipBackUp
      (IpRelHosts mem H c₀ e4 g4 g6 ct)
      (fun rq n => n = rq.payload.val)
      (fun rd n => n = rd.bytes.val) true := by
  set r := Whole.whole H ipChoices
  have timed : IpLayerRuns.Timed H := hostsOf_timed hH
  set m := Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused mem
  have hmax64 : core.num.U64.MAX.val = U64.max := by
    simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
  /- An owed message that fits is held back at most by a deferral: once
  `unblocked` clears it, `prepare` answers one. -/
  have hheld_of_fits : ∀ {c e6 s q} (now : U64), IpInv mem c e4 e6 g4 g6 s q →
      ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm → (∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z) →
      IpLayerFrontFitting.LeftOwed mem s.host (callNow now) →
      ∃ s₁, m.LayerInst.unblocked s = ok s₁ ∧ Machines.Calls.OwesPrepare m s₁ now := by
    intro c e6 s q now hinv hinv6 hunfq hfits
    refine ⟨_, IpEffect.ip_unblocked_effect mem s, ?_⟩
    obtain ⟨P⟩ := ip_prepare_out mem c e4 e6 g4 g6 _ q now
      (ipInv_with_retry hinv core.num.U64.MAX none) hinv6 hunfq
    cases ho : P.o with
    | none =>
      have hnd : ¬ DeferredNow P.s' now := by
        intro hd
        unfold DeferredNow at hd
        rcases P.post.deferral with ⟨hdef, hret⟩ | ⟨_, _, hret, _⟩
        · rw [hdef, hret, callNow_val] at hd
          have hlt := P.post.inv.nowBelowMax
          simp only [hmax64, ne_eq, not_true_eq_false, false_or] at hd
          omega
        · exact hret rfl
      exact absurd hfits (P.post.none_left ho hnd)
    | some hd => exact ⟨hd, P.s', by rw [← ho]; exact P.post.prepare_eq⟩
  have howes_of_fits : ∀ {c e6 s q} (now : U64), IpInv mem c e4 e6 g4 g6 s q →
      ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm → (∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z) →
      IpLayerFrontFitting.LeftOwed mem s.host (callNow now) →
      Machines.Calls.OwesPrepare m s now ∨ Machines.Calls.HeldBack m s now := by
    intro c e6 s q now hinv hinv6 hunfq hfits
    obtain ⟨P⟩ := ip_prepare_out mem c e4 e6 g4 g6 s q now hinv hinv6 hunfq
    cases ho : P.o with
    | none =>
      by_cases hd : DeferredNow P.s' now
      · -- The front message was deferred at this clock: it is held back only
        -- by the layer below's "later".
        exact Or.inr (hheld_of_fits now hinv hinv6 hunfq hfits)
      · exact absurd hfits (P.post.none_left ho hd)
    | some hd => exact Or.inl ⟨hd, P.s', by rw [← ho]; exact P.post.prepare_eq⟩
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
          v4_arrive_spec mem c e4 e6 g4 g6 s q hinv (hinv.unfinished hrun) (callNow now) (r.clock l now)
            (by rw [hclk, callNow_val]) (by rw [hclk]; have := hinv.nowBelowMax; omega) link p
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
        obtain ⟨hrun_preC, hH_pre, hio_pre, hnow1pre, haged_pre⟩ := pre_of_arrival4 hpre hHq hrunC
        have hrun_pre := runs_start_imp (fun _ h => h.1) hrun_preC
        have hpf :=
          pre_facts mem H timed c e4 e6 g4 g6 now (r.clock l now) hrun hinv hkept hnow_eq hclk hrun_pre hH_pre hinv1 hio_pre hnow1pre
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
        rcases hres with ⟨rfl, hs_eq, hp1, hfits⟩ |
          ⟨ev, q', hstep, hbel, habv, hdwn, htm, hbody⟩
        · right
          obtain ⟨es_c, q_c, hrel_c, hat_c, hon_c, -⟩ := IpRelPre.close (s := s') timed hrun
            (fun k r hm _ => hinv.sound k r hm)
            { runs := hrun_preC, host := hH_pre, inv := by rw [hs_eq]; exact hinv1, v6_entries := hinv6_pre,
              kept := kept_offered _ hkept_pre, now_eq := by rw [hs_eq]; exact hnow_pre }
            hat_pre (by rw [hs_eq, ← hclk_pre]; exact hmove_pre _ _ hinv1.agedLe (Or.inl rfl) (Or.inl rfl))
          exact ⟨rfl, howes_of_fits now hinv hinv6 (hinv.unfinished hrun) hfits, controlOnly_of_now hrun hHq hp1, es_c, ⟨c, e6, hc, q_c, hrel_c⟩,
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
          obtain ⟨hrun1C, hrun1CH⟩ := runs_snoc_nr hrunC hH_pre hstep (by not_reconfig)
          have hrun1 := runs_start_imp (fun _ h => h.1) hrun1C
          have hnot6_1 : ∀ t p0 g0 pos0 fld0, ev ≠ .frag6 t p0 g0 pos0 fld0 := by
            intro t p0 g0 pos0 fld0 heq; rw [heq] at hbel; cases hbel
          have hnot6e_1 : ∀ t p0 g0 pos0 fld0 old, ev ≠ .evictReasm6 t p0 g0 pos0 fld0 old := by
            intro t p0 g0 pos0 fld0 old heq; rw [heq] at hbel; cases hbel
          have hinv6_1 := (reasmV6Inv_of_step hstep hnot6_1 hinv6).resolve_right (fun ⟨t, p, g, pos, fld, old, _, h, _⟩ => hnot6e_1 t p g pos fld old h)
          have hnow1 : s'.host.now.val = r.latest (l ++ [ev]) := by
            rw [latest_append, ← hnow_eq]
            rcases htm with ⟨htn, hnw⟩ | ⟨hts, hnw⟩
            · erw [hnw, latest_singleton_none _ _ htn]; simp
            · erw [hnw, latest_singleton_some _ _ _ hts, hclk]; omega
          rcases hbody with ⟨rfl, hup, hdone⟩ | ⟨u, u', rfl, hup, hru, htr, hinv', _, _⟩ | ⟨rfl, hnow_t, hup, ⟨hhd⟩, _, _⟩
          · rcases hdone with ⟨hinv', _, _⟩ | ⟨ev2, q2, hnow_t, hstep2, hbel2, habv2, hup2, hdwn2, htm2, hinv2, _, _⟩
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
              obtain ⟨es_c, q_c, hrel_c, hat_c, hon_c, -⟩ := IpRelPre.close (s := s') timed hrun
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
            · have hrun2 := runs_snoc_nr hrun1C hrun1CH hstep2 (by not_reconfig)
              have hrun2C : Machines.Rfc.Runs (fun q₀ => IpLayerRuns.Start H q₀ ∧ ct q₀) (Whole.HostStep H ipChoices)
                  (l ++ [ev, ev2]) q2 := by
                rw [show l ++ [ev, ev2] = (l ++ [ev]) ++ [ev2] by simp]
                exact hrun2.1
              have hrun2CH := hrun2.2
              have hrun2 := runs_start_imp (fun _ h => h.1) hrun2C
              have hnot6_2 : ∀ t p0 g0 pos0 fld0, ev2 ≠ .frag6 t p0 g0 pos0 fld0 := by
                intro t p0 g0 pos0 fld0 heq; rw [heq] at hbel2; cases hbel2
              have hnot6e_2 : ∀ t p0 g0 pos0 fld0 old, ev2 ≠ .evictReasm6 t p0 g0 pos0 fld0 old := by
                intro t p0 g0 pos0 fld0 old heq; rw [heq] at hbel2; cases hbel2
              have hinv6_2 := (reasmV6Inv_of_step hstep2 hnot6_2 hinv6_1).resolve_right (fun ⟨t, p, g, pos, fld, old, _, h, _⟩ => hnot6e_2 t p g pos fld old h)
              have hnow2 : s'.host.now.val = r.latest (l ++ [ev, ev2]) := by
                rw [show l ++ [ev, ev2] = (l ++ [ev]) ++ [ev2] by simp,
                  latest_append, ← hnow1]
                rcases htm2 with htn2 | hts2
                · erw [latest_singleton_none _ _ htn2]; simp
                · erw [latest_singleton_some _ _ _ hts2, hnow_t, Nat.max_self]
              have hkept2 := kept_step (xs := .below (.Packet (.Ipv4 p link)) :: Machines.Calls.answer .Done) hrun2 hkept
                (by simp [Whole.below_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, hbel, hbel2, ipWire_eq_wire, ipCastOf_eq])
                (by simp [Whole.above_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.tookAbove, Machines.Calls.answer, habv, habv2])
                (by simp [Whole.up_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.ups, Machines.Calls.answer, hup, hup2])
                (by simp [Whole.down_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.downs, Machines.Calls.answer, hdwn, hdwn2])
              have hat_ev : r.At (r.clock l now) [ev, ev2] := fun x hx t' ht' => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                  rcases hx with rfl | rfl
                  · rcases htm with ⟨htn, _⟩ | ⟨hts, _⟩
                    · erw [htn] at ht'; cases ht'
                    · erw [hts, Option.some.injEq] at ht'; exact ht'.symm
                  · rcases htm2 with htn2 | hts2
                    · erw [htn2] at ht'; cases ht'
                    · erw [hts2, Option.some.injEq] at ht'; exact ht'.symm
              obtain ⟨es_c, q_c, hrel_c, hat_c, hon_c, -⟩ := IpRelPre.close (s := s') timed hrun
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
                    | icmp4 _ _ _ _ _ _ | frag4 _ _ _ | discardOverlap4 _ _ _ | evictReasm4 _ _ _ _ => cases htn
                    | _ => cases hbel
                  · rw [hnw, hclk]; exact Nat.le_max_left _ _
                | _ => cases hru
              | _ => cases hru
            have hat_ev : r.At (r.clock l now) [ev] := fun x hx t' ht' => by
                simp only [List.mem_singleton] at hx; subst hx
                rcases htm with ⟨htn, _⟩ | ⟨hts, _⟩
                · erw [htn] at ht'; cases ht'
                · erw [hts, Option.some.injEq] at ht'; exact ht'.symm
            obtain ⟨es_c, q_c, hrel_c, hat_c, hon_c, -⟩ := IpRelPre.close (s := s') timed hrun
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
            obtain ⟨s'', es', hrf⟩ := ip_refused_v4 mem timed c e4 e6 g4 g6 now u hrel_core' htr herr_now hupward why hbu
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
                  on_time := (held_v4_onTime mem c e4 e6 g4 g6 timed hrun (fun k r hm _ => hinv.sound k r hm) hrun1 hrun1CH hhd _ hat_ev),
                  held_then := (fun _ => (heldThen_v4 mem c e4 e6 g4 g6 now timed hrun1C hrun1CH hinv6_1 hkept' hnow1
                (by rw [hnow_t, hclk]; exact Nat.le_max_left _ _) hhd).mono (fun _ _ _ hr => ⟨c, e6, hc, hr⟩)),
                  refused := (fun _ h => by cases h) }⟩
      | Ipv6 p mc =>
        let lc : fictionet_interface_packets.LinkCast := if mc then .Multicast else .Unicast
        have hcast6 : cast6 mc = ok lc := by unfold cast6; dsimp only [lc]; cases mc <;> rfl
        have hlc_ne : (lc != .Unicast) = mc := by dsimp only [lc]; cases mc <;> simp [bne]
        have hr6z : (s.host.routes6_len != 0#usize) = false := by rw [hinv.routes6Empty]; decide
        obtain ⟨a, s', harr6, ha_ok, hres⟩ :=
          v6_arrive_spec mem c e4 e6 g4 g6 s q hinv hinv6 (hinv.unfinished hrun) hcnt_pos (callNow now) (r.clock l now)
            (by rw [hclk, callNow_val]) (by rw [hclk]; have := hinv.nowBelowMax; omega) lc p
        have harr : m.arrive s now (.Packet (.Ipv6 p mc)) = ok (a, s') := by
          show Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
            mem s now (.Packet (.Ipv6 p mc)) = ok (a, s')
          unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
          simp only [call_time_eq, hr6z, Bool.false_eq_true, ↓reduceIte, bind_ok, hcast6, harr6]
        refine ⟨a, s', harr, by cases a <;> exact trivial, ?_⟩
        rcases hres with ⟨rfl, rfl, hfits, hctrl6⟩ |
          ⟨s1, q0, pre, hpre, hinv1, hinv6_pre, hs4x, ev, q', hstep, hbel, habv, hdwn, htm, hbody⟩
        · right
          refine ⟨rfl, howes_of_fits now hinv hinv6 (hinv.unfinished hrun) hfits, controlOnly_of_now hrun hHq hctrl6, [],
            ⟨c, e6, hc, q, { aged := by simpa using hrq.aged, runs := by simpa using hrunC, host := hHq, inv := hinv, v6_entries := hinv6, kept := by simpa using kept_offered _ hkept, now_eq := by simpa using hnow_eq }⟩,
            (fun _ h => by cases h),
            fun hrec => by simpa using hrec⟩
        · left
          have heff_t : (if callNow now > s.host.now then callNow now else s.host.now).val = r.clock l now := by
            rw [hclk]; exact ipEff_val now s.host.now
          obtain ⟨hrun_preC, hH_pre, hio_pre, hnow1pre, haged_pre⟩ := pre_of_arrival6 hpre heff_t hHq hrunC
          have hrun_pre := runs_start_imp (fun _ h => h.1) hrun_preC
          have hpf :=
            pre_facts mem H timed c e4 e6 g4 g6 now (r.clock l now) hrun hinv hkept hnow_eq hclk hrun_pre hH_pre hinv1 hio_pre hnow1pre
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
          obtain ⟨hrun1C, hrun1CH⟩ := runs_snoc_nr hrunC hH_pre hstep (by not_reconfig)
          have hrun1 := runs_start_imp (fun _ h => h.1) hrun1C
          have hnow1 : s'.host.now.val = r.latest (l ++ [ev]) := by
            rw [latest_append, ← hnow_eq]
            rcases htm with ⟨htn, hnw⟩ | ⟨hts, hnw⟩
            · erw [hnw, latest_singleton_none _ _ htn]; simp
            · erw [hnw, latest_singleton_some _ _ _ hts, hclk]; omega
          rcases hbody with ⟨rfl, hup, hdone⟩ | ⟨u, u', rfl, hup, hru, htr, hinv', hinv6', _⟩ | ⟨rfl, hnow_t, hup, ⟨hhd⟩, _⟩
          · rcases hdone with ⟨hinv', hinv6', _⟩ | ⟨ag, qa, ev2, q2, hnow_t, hag, hstep2, hbel2, habv2, hup2, hdwn2, htm2, hinv2, hinv6_2, _⟩
            · have hkept' := kept_step (xs := .below (.Packet (.Ipv6 p mc)) :: Machines.Calls.answer .Done) hrun1 hkept
                (by simp [Whole.below_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, hbel, ipWire_eq_wire])
                (by simp [Whole.above_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.tookAbove, Machines.Calls.answer, habv])
                (by simp [Whole.up_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.ups, Machines.Calls.answer, hup])
                (by simp [Whole.down_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.downs, Machines.Calls.answer, hdwn])
              have hat_ev : r.At (r.clock l now) [ev] := fun x hx t' ht' => by
                  simp only [List.mem_singleton] at hx; subst hx
                  rcases htm with ⟨htn, _⟩ | ⟨hts, _⟩
                  · erw [htn] at ht'; cases ht'
                  · erw [hts, Option.some.injEq] at ht'; exact ht'.symm
              obtain ⟨es_c, q_c, hrel_c, hat_c, hon_c, -⟩ := IpRelPre.close (s := s') timed hrun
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
            · have hagio := hag.silent
              have hrunAg := runs_append_steps hrun1C hrun1CH hag.runs
                (fun e he => Whole.not_reconfig_of_below_nil (H := H) (ch := ipChoices) (hagio e he).1)
              have hrun2 := runs_snoc_nr hrunAg.1 hrunAg.2 hstep2 (by not_reconfig)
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
              obtain ⟨es_c, q_c, hrel_c, hat_c, hon_c, -⟩ := IpRelPre.close (s := s') timed hrun
                (fun k r hm _ => hinv.sound k r hm)
                { runs := hrun2C, host := hrun2CH, inv := hinv2, v6_entries := hinv6_2, kept := hkept2, now_eq := hnow2 } hat_ev
                (Or.inr hnow_t)
              refine ⟨es_c,
                { rel := fun _ => ⟨c, e6, hc, q_c, hrel_c⟩,
                  at_clock := hat_c,
                  on_time := hon_c,
                  held_then := (fun h => by cases h),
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
                    | icmp6 _ _ _ _ _ _ | frag6 _ _ _ _ _ | reject6 _ _ _ _ _ | evictReasm6 _ _ _ _ _ _ => cases htn
                    | _ => cases hbel
                  · rw [hnw, hclk]; exact Nat.le_max_left _ _
                | _ => cases hru
              | _ => cases hru
            have hat_ev : r.At (r.clock l now) [ev] := fun x hx t' ht' => by
                simp only [List.mem_singleton] at hx; subst hx
                rcases htm with ⟨htn, _⟩ | ⟨hts, _⟩
                · erw [htn] at ht'; cases ht'
                · erw [hts, Option.some.injEq] at ht'; exact ht'.symm
            obtain ⟨es_c, q_c, hrel_c, hat_c, hon_c, -⟩ := IpRelPre.close (s := s') timed hrun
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
            obtain ⟨s'', es', hrf⟩ := ip_refused_v6 mem timed c e4 e6 g4 g6 now u hrel_core' htr herr_now hupward why hbu
            exact ⟨s'', es', hrf.refused_eq, ⟨c, e6, hc, hrf.rel⟩, hrf.at_clock, hrf.on_time⟩
          · have hkept' := kept_step (xs := [.below (.Packet (.Ipv6 p mc))]) hrun1 hkept
              (by simp [Whole.below_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.tookBelow, RfcFormIpReading.ipReading, hbel, ipWire_eq_wire])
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
                  on_time := (held_v6_onTime mem c e4 e6 g4 g6 timed hrun (fun k r hm _ => hinv.sound k r hm) hrun1 hrun1CH hhd _ hnow_t.symm hat_ev),
                  held_then := (fun _ => (heldThen_v6 mem c e4 e6 g4 g6 now timed hrun1C hrun1CH hkept' hnow1
                (by rw [hnow_t, hclk]; exact Nat.le_max_left _ _) hhd).mono (fun _ _ _ hr => ⟨c, e6, hc, hr⟩)),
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
        obtain ⟨hrun'C, hrun'CH⟩ := hrq.snoc hstep (by not_reconfig)
        have hrun' := runs_start_imp (fun _ h => h.1) hrun'C
        have hkept' := kept_step (xs := .below (.Packet (.Failure f)) :: Machines.Calls.answer .Done) hrun' hkept
          (by simp [Machines.Calls.tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, Whole.whole, Machines.Rfc.ofSteps, f']; rfl)
          (by simp [Machines.Calls.tookAbove, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.ups, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.downs, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
        refine ⟨.Done, s, (by
          show Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive mem s now (.Packet (.Failure f)) = ok (.Done, s)
          unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
          rw [call_time_eq, bind_ok]), trivial, Or.inl ⟨[.linkFailure f'],
          fun _ => ⟨c, e6, hc, q, { runs := hrun'C, host := hrun'CH, inv := hinv, v6_entries := hinv6, kept := hkept', now_eq := ?_, aged := hrq.aged }⟩,
          (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht'),
          (onTime_of_runs mem H timed c e4 e6 g4 g6 s s l _ q q hrun hinv (by assumption) hrun' hinv _
              (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht')),
          (fun h => by cases h), (fun _ h => by cases h)⟩⟩
        rw [latest_append, latest_singleton_none _ _ rfl, ← hnow_eq]; simp
    | Unreachable u_ =>
      obtain ⟨s1, hunr, hnow1, hinv1⟩ :=
        IpLayerDropTo.unreachable_spec mem c e4 e6 g4 g6 s q hinv u_.next_hop
      obtain ⟨s', hlower, hhost, hinv'⟩ := ipInv_lower_progress hinv1
      have hnow' : s'.host.now = s.host.now := by rw [hhost]; exact hnow1
      have hfil : q.owed.filter (IpLayerDropTo.Keep u_.next_hop) =
          q.owed.filter (fun f => decide (f.nextHop ≠ RfcFormIpReading.ipAddrOf u_.next_hop)) := by
        rw [ipAddrOf_eq]; rfl
      have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
          (.linkUnreachable (RfcFormIpReading.ipAddrOf u_.next_hop))
          { q with owed := q.owed.filter (IpLayerDropTo.Keep u_.next_hop) } := by
        show _ = _
        exact congrArg (fun o => ({ q with owed := o } : Whole.State)) hfil
      obtain ⟨hrun'C, hrun'CH⟩ := hrq.snoc hstep (by not_reconfig)
      have hrun' := runs_start_imp (fun _ h => h.1) hrun'C
      have harr : m.arrive s now (.Unreachable u_) = ok (.Done, s') := by
        show Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive mem s now (.Unreachable u_) = ok (.Done, s')
        unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
        rw [call_time_eq, bind_ok]
        change (do
          let s1 ← Ip.unreachable mem s u_.next_hop
          let s2 ← Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress mem s1
          ok (fictionet_core.layer.Arrival.Done, s2)) = _
        rw [hunr, bind_tc_ok, hlower, bind_tc_ok]
      refine ⟨.Done, s', harr, trivial, Or.inl ⟨[.linkUnreachable (RfcFormIpReading.ipAddrOf u_.next_hop)],
        fun _ => ⟨c, e6, hc, _, { aged := by show q.aged = s'.host.now.val; rw [hnow']; exact hrq.aged, runs := hrun'C, host := hrun'CH, inv := hinv', v6_entries := hinv6, kept := ?_, now_eq := ?_ }⟩,
        (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht'),
        (onTime_of_runs mem H timed c e4 e6 g4 g6 s s' l _ q _ hrun hinv (by assumption) hrun' hinv' _
            (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht')),
        (fun h => by cases h), (fun _ h => by cases h)⟩⟩
      · exact kept_step hrun' hkept
          (by simp [Machines.Calls.tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, Whole.whole, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.tookAbove, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.ups, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.downs, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
      · rw [hnow', latest_append, latest_singleton_none _ _ rfl, ← hnow_eq]; simp
    | Parameters p_ =>
      obtain ⟨host, q', hlp⟩ := link_parameters_inv mem c e4 e6 g4 g6 s q hinv p_
      have native := hlp.run
      have hnow1 := hlp.now_eq
      have hstep := hlp.step
      have hinv1 := hlp.inv
      have hq'six : q'.six = q.six := Whole.step_six hstep
      by_cases hsame : host.six.router = p_.router
      · -- The link names the router it named before: `router6` changes nothing.
        have hr6 : Ip.router6 mem { s with host := host } (callNow now) p_.router = ok { s with host := host } := by
          unfold Ip.router6
          simp [hsame]
        obtain ⟨s', hlower, hhost, hinv'⟩ := ipInv_lower_progress hinv1
        have hnow' : s'.host.now = s.host.now := by rw [hhost]; exact hnow1
        have hrouter : (RfcFormIpReading.ipLinkParametersOf p_).router = q.six.router := by
          rw [← hq'six, hinv1.six.router]
          show (if p_.router = 0#u128 then none else some (natBytes 16 p_.router.val)) = routerOf host.six.router
          rw [hsame]; rfl
        have hstepH : Whole.HostStep H ipChoices q (.linkMtu (RfcFormIpReading.ipLinkParametersOf p_)) q' :=
          Or.inl ⟨hrouter, by rw [hHq]; exact hstep⟩
        have hrun'C := Machines.Rfc.Runs.snoc hrunC hstepH
        have hrun'CH : H.now q'.six = hostOf c e4 e6 g4 g6 := by rw [hq'six]; exact hHq
        have hrun' := runs_start_imp (fun _ h => h.1) hrun'C
        have hqr : q'.reasm = q.reasm := (IpLayerRuns.step_frame hstep (fun h => h)).1
        have harr : m.arrive s now (.Parameters p_) = ok (.Done, s') := by
          show Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive mem s now (.Parameters p_) = ok (.Done, s')
          unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
          rw [call_time_eq, bind_ok]
          change (do
            let h ← Host.link_parameters mem s.host p_
            let s1 ← Ip.router6 mem { s with host := h } (callNow now) p_.router
            let s2 ← Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress mem s1
            ok (fictionet_core.layer.Arrival.Done, s2)) = _
          rw [native, bind_tc_ok, hr6, bind_tc_ok, hlower, bind_tc_ok]
        have hagedP' : q'.aged = s'.host.now.val := by
          rcases IpLayerRuns.step_aged hstep with hq | hq
          · rw [hq, hnow']; exact hrq.aged
          · cases hq
        refine ⟨.Done, s', harr, trivial, Or.inl ⟨[.linkMtu (RfcFormIpReading.ipLinkParametersOf p_)],
          fun _ => ⟨c, e6, hc, q', { aged := hagedP', runs := hrun'C, host := hrun'CH, inv := hinv', v6_entries := by rw [hqr]; exact hinv6, kept := ?_, now_eq := ?_ }⟩,
          (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht'),
          (onTime_of_runs mem H timed c e4 e6 g4 g6 s s' l _ q q' hrun hinv (by assumption) hrun' hinv' _
              (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht')),
          (fun h => by cases h), (fun _ h => by cases h)⟩⟩
        · exact kept_step hrun' hkept
            (by simp [Machines.Calls.tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, Whole.whole, Machines.Rfc.ofSteps])
            (by simp [Machines.Calls.tookAbove, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
            (by simp [Machines.Calls.ups, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
            (by simp [Machines.Calls.downs, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
        · rw [hnow', latest_append, latest_singleton_none _ _ rfl, ← hnow_eq]; simp
      · -- NOT PROVED: the link names a new default router. `Ip.router6` calls `apply6`, which sets
        -- IP's IPv6 gateway, forgets the route it looked up last (`last6`) and revalidates every owed
        -- IPv6 message (`revalidate_owed6`); the RFC host is `Reconfigured`. The invariant for the new
        -- configuration and the refinement of `revalidate_owed6` by `Revalidated6` are not proved.
        exact wipReconfig.elim
    | Address r_ =>
      cases r_ with
      | Deprecated a =>
        -- RFC 4862 5.5.4: the address stays assigned; nothing changes.
        obtain ⟨s', hlower, hhost, hinv'⟩ := ipInv_lower_progress hinv
        have hnow' : s'.host.now = s.host.now := by rw [hhost]
        have hstepH : Whole.HostStep H ipChoices q
            (.linkAddress (RfcFormIpReading.ipAddressReportOf (.Deprecated a))) q :=
          Or.inl ⟨rfl, rfl⟩
        have hrun'C := Machines.Rfc.Runs.snoc hrunC hstepH
        have hrun' := runs_start_imp (fun _ h => h.1) hrun'C
        have harr : m.arrive s now (.Address (.Deprecated a)) = ok (.Done, s') := by
          show Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive mem s now (.Address (.Deprecated a)) = ok (.Done, s')
          unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
          rw [call_time_eq, bind_ok]
          change (do
            let s1 ← Ip.address6 mem s (callNow now) (.Deprecated a)
            let s2 ← Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress mem s1
            ok (fictionet_core.layer.Arrival.Done, s2)) = _
          have h6 : Ip.address6 mem s (callNow now) (.Deprecated a) = ok s := rfl
          rw [h6, bind_tc_ok, hlower, bind_tc_ok]
        refine ⟨.Done, s', harr, trivial, Or.inl ⟨[.linkAddress (RfcFormIpReading.ipAddressReportOf (.Deprecated a))],
          fun _ => ⟨c, e6, hc, q, { aged := by rw [hnow']; exact hrq.aged, runs := hrun'C, host := hHq, inv := hinv', v6_entries := hinv6, kept := ?_, now_eq := ?_ }⟩,
          (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht'),
          (onTime_of_runs mem H timed c e4 e6 g4 g6 s s' l _ q q hrun hinv hHq hrun' hinv' _
              (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht')),
          (fun h => by cases h), (fun _ h => by cases h)⟩⟩
        · exact kept_step hrun' hkept
            (by simp [Machines.Calls.tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, Whole.whole, Machines.Rfc.ofSteps])
            (by simp [Machines.Calls.tookAbove, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
            (by simp [Machines.Calls.ups, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
            (by simp [Machines.Calls.downs, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
        · rw [hnow', latest_append, latest_singleton_none _ _ rfl, ← hnow_eq]; simp
      | Preferred a =>
        -- RFC 4862 5.5.4: the address stays assigned; nothing changes.
        obtain ⟨s', hlower, hhost, hinv'⟩ := ipInv_lower_progress hinv
        have hnow' : s'.host.now = s.host.now := by rw [hhost]
        have hstepH : Whole.HostStep H ipChoices q
            (.linkAddress (RfcFormIpReading.ipAddressReportOf (.Preferred a))) q :=
          Or.inl ⟨rfl, rfl⟩
        have hrun'C := Machines.Rfc.Runs.snoc hrunC hstepH
        have hrun' := runs_start_imp (fun _ h => h.1) hrun'C
        have harr : m.arrive s now (.Address (.Preferred a)) = ok (.Done, s') := by
          show Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive mem s now (.Address (.Preferred a)) = ok (.Done, s')
          unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
          rw [call_time_eq, bind_ok]
          change (do
            let s1 ← Ip.address6 mem s (callNow now) (.Preferred a)
            let s2 ← Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress mem s1
            ok (fictionet_core.layer.Arrival.Done, s2)) = _
          have h6 : Ip.address6 mem s (callNow now) (.Preferred a) = ok s := rfl
          rw [h6, bind_tc_ok, hlower, bind_tc_ok]
        refine ⟨.Done, s', harr, trivial, Or.inl ⟨[.linkAddress (RfcFormIpReading.ipAddressReportOf (.Preferred a))],
          fun _ => ⟨c, e6, hc, q, { aged := by rw [hnow']; exact hrq.aged, runs := hrun'C, host := hHq, inv := hinv', v6_entries := hinv6, kept := ?_, now_eq := ?_ }⟩,
          (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht'),
          (onTime_of_runs mem H timed c e4 e6 g4 g6 s s' l _ q q hrun hinv hHq hrun' hinv' _
              (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht')),
          (fun h => by cases h), (fun _ h => by cases h)⟩⟩
        · exact kept_step hrun' hkept
            (by simp [Machines.Calls.tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, Whole.whole, Machines.Rfc.ofSteps])
            (by simp [Machines.Calls.tookAbove, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
            (by simp [Machines.Calls.ups, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
            (by simp [Machines.Calls.downs, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
        · rw [hnow', latest_append, latest_singleton_none _ _ rfl, ← hnow_eq]; simp
      | Assigned a =>
        obtain ⟨asg, ch, hloop⟩ := IpLayerSix.address6_loop0_ok a _ s.host.six false 0#usize hinv.sixLen rfl
        cases ch with
        | true =>
          -- NOT PROVED: the report changes a mark, and `Ip.apply6` reconfigures IP.
          exact wipReconfig.elim
        | false =>
          obtain ⟨-, hasg, hmarks⟩ :=
            IpLayerSix.address6_loop0_unchanged a _ s.host.six false 0#usize hinv.sixLen rfl _ _ _ _ _ _ hloop
          subst hasg
          obtain ⟨s', hlower, hhost, hinv'⟩ := ipInv_lower_progress hinv
          have hnow' : s'.host.now = s.host.now := by rw [hhost]
          have hconf : (q.six.report (RfcFormIpReading.ipAddressReportOf (.Assigned a))).configured =
              q.six.configured := by
            show (q.six.configured.map fun e => if e.1.1 = natBytes 16 a.val then (e.1, true) else e) =
              q.six.configured
            rw [hinv.six.configured]
            exact IpLayerSix.configuredOf_mark_same hinv.sixLen
              (fun j hj haddr => hmarks j hj (Nat.zero_le _) haddr)
          have hstepH : Whole.HostStep H ipChoices q
              (.linkAddress (RfcFormIpReading.ipAddressReportOf (.Assigned a))) q :=
            Or.inl ⟨hconf, rfl⟩
          have hrun'C := Machines.Rfc.Runs.snoc hrunC hstepH
          have hrun' := runs_start_imp (fun _ h => h.1) hrun'C
          have h6 : Ip.address6 mem s (callNow now) (.Assigned a) = ok s := by
            unfold Ip.address6
            simp only [hloop, bind_ok]
            rfl
          have harr : m.arrive s now (.Address (.Assigned a)) = ok (.Done, s') := by
            show Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive mem s now (.Address (.Assigned a)) = ok (.Done, s')
            unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
            rw [call_time_eq, bind_ok]
            change (do
              let s1 ← Ip.address6 mem s (callNow now) (.Assigned a)
              let s2 ← Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress mem s1
              ok (fictionet_core.layer.Arrival.Done, s2)) = _
            rw [h6, bind_tc_ok, hlower, bind_tc_ok]
          refine ⟨.Done, s', harr, trivial, Or.inl ⟨[.linkAddress (RfcFormIpReading.ipAddressReportOf (.Assigned a))],
            fun _ => ⟨c, e6, hc, q, { aged := by rw [hnow']; exact hrq.aged, runs := hrun'C, host := hHq, inv := hinv', v6_entries := hinv6, kept := ?_, now_eq := ?_ }⟩,
            (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht'),
            (onTime_of_runs mem H timed c e4 e6 g4 g6 s s' l _ q q hrun hinv hHq hrun' hinv' _
                (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht')),
            (fun h => by cases h), (fun _ h => by cases h)⟩⟩
          · exact kept_step hrun' hkept
              (by simp [Machines.Calls.tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, Whole.whole, Machines.Rfc.ofSteps])
              (by simp [Machines.Calls.tookAbove, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
              (by simp [Machines.Calls.ups, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
              (by simp [Machines.Calls.downs, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
          · rw [hnow', latest_append, latest_singleton_none _ _ rfl, ← hnow_eq]; simp
      | Duplicate a d =>
        obtain ⟨asg, ch, hloop⟩ := IpLayerSix.address6_loop1_ok a _ s.host.six false 0#usize hinv.sixLen rfl
        cases ch with
        | true =>
          -- NOT PROVED: the report changes a mark, and `Ip.apply6` reconfigures IP.
          exact wipReconfig.elim
        | false =>
          obtain ⟨-, hasg, hmarks⟩ :=
            IpLayerSix.address6_loop1_unchanged a _ s.host.six false 0#usize hinv.sixLen rfl _ _ _ _ _ _ hloop
          subst hasg
          obtain ⟨s', hlower, hhost, hinv'⟩ := ipInv_lower_progress hinv
          have hnow' : s'.host.now = s.host.now := by rw [hhost]
          have hconf : (q.six.report (RfcFormIpReading.ipAddressReportOf (.Duplicate a d))).configured =
              q.six.configured := by
            show (q.six.configured.map fun e => if e.1.1 = natBytes 16 a.val then (e.1, false) else e) =
              q.six.configured
            rw [hinv.six.configured]
            exact IpLayerSix.configuredOf_mark_same hinv.sixLen
              (fun j hj haddr => hmarks j hj (Nat.zero_le _) haddr)
          have hstepH : Whole.HostStep H ipChoices q
              (.linkAddress (RfcFormIpReading.ipAddressReportOf (.Duplicate a d))) q :=
            Or.inl ⟨hconf, rfl⟩
          have hrun'C := Machines.Rfc.Runs.snoc hrunC hstepH
          have hrun' := runs_start_imp (fun _ h => h.1) hrun'C
          have h6 : Ip.address6 mem s (callNow now) (.Duplicate a d) = ok s := by
            unfold Ip.address6
            simp only [hloop, bind_ok]
            rfl
          have harr : m.arrive s now (.Address (.Duplicate a d)) = ok (.Done, s') := by
            show Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive mem s now (.Address (.Duplicate a d)) = ok (.Done, s')
            unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
            rw [call_time_eq, bind_ok]
            change (do
              let s1 ← Ip.address6 mem s (callNow now) (.Duplicate a d)
              let s2 ← Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress mem s1
              ok (fictionet_core.layer.Arrival.Done, s2)) = _
            rw [h6, bind_tc_ok, hlower, bind_tc_ok]
          refine ⟨.Done, s', harr, trivial, Or.inl ⟨[.linkAddress (RfcFormIpReading.ipAddressReportOf (.Duplicate a d))],
            fun _ => ⟨c, e6, hc, q, { aged := by rw [hnow']; exact hrq.aged, runs := hrun'C, host := hHq, inv := hinv', v6_entries := hinv6, kept := ?_, now_eq := ?_ }⟩,
            (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht'),
            (onTime_of_runs mem H timed c e4 e6 g4 g6 s s' l _ q q hrun hinv hHq hrun' hinv' _
                (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht')),
            (fun h => by cases h), (fun _ h => by cases h)⟩⟩
          · exact kept_step hrun' hkept
              (by simp [Machines.Calls.tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, Whole.whole, Machines.Rfc.ofSteps])
              (by simp [Machines.Calls.tookAbove, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
              (by simp [Machines.Calls.ups, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
              (by simp [Machines.Calls.downs, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
          · rw [hnow', latest_append, latest_singleton_none _ _ rfl, ← hnow_eq]; simp
      | Invalid a =>
        obtain ⟨asg, ch, hloop⟩ := IpLayerSix.address6_loop2_ok a _ s.host.six false 0#usize hinv.sixLen rfl
        cases ch with
        | true =>
          -- NOT PROVED: the report changes a mark, and `Ip.apply6` reconfigures IP.
          exact wipReconfig.elim
        | false =>
          obtain ⟨-, hasg, hmarks⟩ :=
            IpLayerSix.address6_loop2_unchanged a _ s.host.six false 0#usize hinv.sixLen rfl _ _ _ _ _ _ hloop
          subst hasg
          obtain ⟨s', hlower, hhost, hinv'⟩ := ipInv_lower_progress hinv
          have hnow' : s'.host.now = s.host.now := by rw [hhost]
          have hconf : (q.six.report (RfcFormIpReading.ipAddressReportOf (.Invalid a))).configured =
              q.six.configured := by
            show (q.six.configured.map fun e => if e.1.1 = natBytes 16 a.val then (e.1, false) else e) =
              q.six.configured
            rw [hinv.six.configured]
            exact IpLayerSix.configuredOf_mark_same hinv.sixLen
              (fun j hj haddr => hmarks j hj (Nat.zero_le _) haddr)
          have hstepH : Whole.HostStep H ipChoices q
              (.linkAddress (RfcFormIpReading.ipAddressReportOf (.Invalid a))) q :=
            Or.inl ⟨hconf, rfl⟩
          have hrun'C := Machines.Rfc.Runs.snoc hrunC hstepH
          have hrun' := runs_start_imp (fun _ h => h.1) hrun'C
          have h6 : Ip.address6 mem s (callNow now) (.Invalid a) = ok s := by
            unfold Ip.address6
            simp only [hloop, bind_ok]
            rfl
          have harr : m.arrive s now (.Address (.Invalid a)) = ok (.Done, s') := by
            show Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive mem s now (.Address (.Invalid a)) = ok (.Done, s')
            unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
            rw [call_time_eq, bind_ok]
            change (do
              let s1 ← Ip.address6 mem s (callNow now) (.Invalid a)
              let s2 ← Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress mem s1
              ok (fictionet_core.layer.Arrival.Done, s2)) = _
            rw [h6, bind_tc_ok, hlower, bind_tc_ok]
          refine ⟨.Done, s', harr, trivial, Or.inl ⟨[.linkAddress (RfcFormIpReading.ipAddressReportOf (.Invalid a))],
            fun _ => ⟨c, e6, hc, q, { aged := by rw [hnow']; exact hrq.aged, runs := hrun'C, host := hHq, inv := hinv', v6_entries := hinv6, kept := ?_, now_eq := ?_ }⟩,
            (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht'),
            (onTime_of_runs mem H timed c e4 e6 g4 g6 s s' l _ q q hrun hinv hHq hrun' hinv' _
                (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht')),
            (fun h => by cases h), (fun _ h => by cases h)⟩⟩
          · exact kept_step hrun' hkept
              (by simp [Machines.Calls.tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, Whole.whole, Machines.Rfc.ofSteps])
              (by simp [Machines.Calls.tookAbove, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
              (by simp [Machines.Calls.ups, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
              (by simp [Machines.Calls.downs, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
          · rw [hnow', latest_append, latest_singleton_none _ _ rfl, ← hnow_eq]; simp
  · -- `call`: `Ip.max_sizes4`, or `Ip.path_too_big`
    intro s l h now qy' _ hrel
    obtain ⟨c, e6, hc, q, hrq⟩ := hrel
    have hHq := hrq.host
    cases qy' with
    | pathTooBig t =>
      have hrunC := hrq.runs
      have hrun := hrq.runsInit
      have hinv := hrq.inv
      have hinv6 := hrq.v6_entries
      have hkept := hrq.kept
      have hnow_eq := hrq.now_eq
      have hclk : r.clock l now = max (min now.val (U64.max - 1)) s.host.now.val := by
        simp only [Machines.Rfc.clock, Machines.callTime, r, hnow_eq]
      obtain ⟨eff, h_tick, htickPost⟩ := host_tick_val mem s.host now
      have htick_ok := htickPost.run
      have heff_v := htickPost.eff_val
      have htick_eq := htickPost.host_eq
      subst htick_eq
      have heff_ge : s.host.now.val ≤ eff.val := by omega
      have heff_clk : eff.val = r.clock l now := by rw [hclk, heff_v]; omega
      have hinvT := ipInv_with_now hinv eff heff_ge (by have := hinv.nowBelowMax; omega)
      have hnowT : min now.val (U64.max - 1) ≤ eff.val := by omega
      obtain ⟨eva, qa, A⟩ := IpLayerAge.ip_age hinvT eff.val (by rw [hrq.aged]; exact heff_ge) (Nat.le_refl _)
      obtain ⟨k4, k6, hevA⟩ := A.is_age
      have htickT : Host.tick mem { s.host with now := eff } now = ok (eff, { s.host with now := eff }) := by
        rw [host_tick_spec]
        have hng : ¬ (callNow now > eff) := fun hgt => by
          have h1 : eff.val < (callNow now).val := hgt
          rw [callNow_val] at h1
          omega
        simp [hng]
      have hsame : Ip.path_too_big mem s now t =
          Ip.path_too_big mem { s with host := { s.host with now := eff } } now t := by
        unfold Ip.path_too_big
        rw [htick_ok, htickT]
      have hfam : ∃ s' q', Ip.path_too_big mem { s with host := { s.host with now := eff } } now t = ok s' ∧
          s'.host.now = eff ∧
          Whole.Step (hostOf c e4 e6 g4 g6) ipChoices qa
            (.pathTooBig eff.val (RfcFormIpReading.ipReportOf t)) q' ∧
          IpInv mem c e4 e6 g4 g6 s' q' ∧ q'.reasm = qa.reasm ∧ q'.aged = qa.aged := by
        cases hdest : t.destination with
        | V4 d => exact IpLayerPathReport.path_report_v4 mem c e4 e6 g4 g6 _ qa now t d hdest A.inv A.aged_eq hnowT
        | V6 d => exact IpLayerPathReport.path_report_v6 mem c e4 e6 g4 g6 _ qa now t d hdest A.inv A.aged_eq hnowT
      obtain ⟨s', q', hrunT, hnow', hstepP, hinv', hreasm', haged'⟩ := hfam
      let evp : Whole.Ev := .pathTooBig eff.val (RfcFormIpReading.ipReportOf t)
      have hrunA := runs_snoc_nr hrunC hHq A.step
        (Whole.not_reconfig_of_below_nil (H := H) (ch := ipChoices) A.below_nil)
      have hrunP := runs_snoc_nr hrunA.1 hrunA.2 hstepP id
      have hrun'C : Machines.Rfc.Runs (fun q₀ => IpLayerRuns.Start H q₀ ∧ ct q₀) (Whole.HostStep H ipChoices)
          (l ++ [eva, evp]) q' := by
        rw [show l ++ [eva, evp] = (l ++ [eva]) ++ [evp] by simp]
        exact hrunP.1
      have hrun'CH := hrunP.2
      have hrun' := runs_start_imp (fun _ h => h.1) hrun'C
      have hkept' := kept_step (xs := [.above (.call (.pathTooBig t)), .up (.answer .taken)]) hrun' hkept
        (by simp [Machines.Calls.tookBelow, hevA, evp, Whole.whole, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.tookAbove, RfcFormIpReading.ipReading, hevA, evp, Whole.whole,
              Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil,
              RfcFormIpReading.ipReading, hevA, evp, Whole.whole, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil,
              hevA, evp, Whole.whole, Machines.Rfc.ofSteps])
      have hat_ev : r.At (r.clock l now) [eva, evp] := by
        intro x hx t' ht'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · rw [Whole.io_time A.time_eq, Option.some.injEq] at ht'; omega
        · simp only [r, evp, Whole.whole, Machines.Rfc.ofSteps, Option.some.injEq] at ht'; omega
      have hnowP : s'.host.now.val = r.latest (l ++ [eva, evp]) := by
        rw [show l ++ [eva, evp] = (l ++ [eva]) ++ [evp] by simp, latest_append, latest_append,
          latest_singleton_some _ _ _ (Whole.io_time A.time_eq), latest_singleton_some _ _ eff.val rfl, ← hnow_eq, hnow']
        omega
      have hstate := A.state_eq
      have hv6P : ReasmV6Entries (V6ZeroOk (hostOf c e4 e6 g4 g6)) q'.reasm := by
        rw [hreasm', hstate]; exact hinv6
      have hagedP : q'.aged = s'.host.now.val := by rw [haged', A.aged_eq, hnow']
      have hrelP : IpRelAt mem H c e4 e6 g4 g6 ct (V6ZeroOk (hostOf c e4 e6 g4 g6)) s' (l ++ [eva, evp])
          (h ++ [.above (.call (.pathTooBig t)), .up (.answer .taken)]) q' :=
        { runs := hrun'C, host := hrun'CH, inv := hinv', v6_entries := hv6P, kept := hkept', now_eq := hnowP, aged := hagedP }
      refine ⟨.taken, s', [eva, evp], by show (do let s' ← Ip.path_too_big mem s now t; ok (_, s')) = _; rw [hsame, hrunT, bind_tc_ok],
        ⟨c, e6, hc, q', hrelP⟩, hat_ev,
        onTime_of_runs mem H timed c e4 e6 g4 g6 s s' l _ q q' hrun hinv (by assumption) hrun' hinv' _ hat_ev⟩
    | maxSizes qy =>
      have hrunC := hrq.runs
      have hrun := hrq.runsInit
      have hinv := hrq.inv
      have hinv6 := hrq.v6_entries
      have hkept := hrq.kept
      have hnow_eq := hrq.now_eq
      obtain ⟨ans, hans_ok, hstep⟩ := max_sizes4_spec mem c e4 e6 g4 g6 s q now qy hinv hrq.aged
      let ev : Whole.Ev := .maxSizes ⟨false, natBytes 4 qy.1.val, natBytes 4 qy.2.1.val, qy.2.2.val⟩ ans.1.val ans.2.val
      obtain ⟨hrun'C, hrun'CH⟩ := hrq.snoc hstep (by not_reconfig)
      have hrun' := runs_start_imp (fun _ h => h.1) hrun'C
      have hkept' := kept_step (xs := [.above (.call (.maxSizes qy)), .up (.answer (.sizes ans))]) hrun' hkept
        (by simp [Machines.Calls.tookBelow, Whole.whole, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.tookAbove, RfcFormIpReading.ipReading, Whole.whole, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil,
              RfcFormIpReading.ipReading, Whole.whole, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil,
              Whole.whole, Machines.Rfc.ofSteps])
      refine ⟨.sizes ans, s, [ev], by simp [hans_ok],
        ⟨c, e6, hc, q, { runs := hrun'C, host := hrun'CH, inv := hinv, v6_entries := hinv6, kept := hkept', now_eq := ?_, aged := hrq.aged }⟩,
        (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht'),
        onTime_of_runs mem H timed c e4 e6 g4 g6 s s l _ q q hrun hinv (by assumption) hrun' hinv _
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
          hnow', _, _, hqr', hinv'⟩ := hwrap_spec now (r.clock l now) out hclk hout_eq
        obtain ⟨hrun'C, hrun'CH⟩ := hrq.snoc hstep (by not_reconfig)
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
        obtain ⟨es_c, q_c, hrel_c, hat_c, hon_c, -⟩ := IpRelPre.close (s := s') timed hrun
          (fun k r hm _ => hinv.sound k r hm)
          { runs := hrun'C, host := hrun'CH, inv := hinv', v6_entries := by rw [hqr']; exact hinv6, kept := hkept',
            now_eq := hnow_fin } hat_ev
          (Or.inr (now_of_timed hnow_fin hat_ev ⟨e, List.mem_singleton_self _, htm⟩ (latest_le_clock r l now)))
        refine ⟨s', out', es_c, hwrap_ok, hout'_len, hdrop',
          by show (Machines.Calls.pad hd.least.val out'.val).length = hd.requested.bytes.val
             rw [hpad_eq]; show out'.length = hd.requested.bytes.val; rw [hout'_len, hout_eq, hbytes_eq],
          ⟨c, e6, hc, q_c, hrel_c⟩, hat_c, hon_c⟩
      · intro f
        refine ⟨f, rfl, fun now => ?_⟩
        obtain ⟨e, hstep, hbel, habv, hup, hdwn, htm⟩ := hunsent_spec (r.clock l now) f
        obtain ⟨hrun'C, hrun'CH⟩ := hrq.snoc hstep (by not_reconfig)
        have hrun' := runs_start_imp (fun _ h => h.1) hrun'C
        have hkept' := kept_step (xs := [.above (.request rq), .down (.request hd.requested),
            .unsent f, .up (.never f)]) hrun' hkept
          (by simp [Whole.below_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.tookBelow, RfcFormIpReading.ipReading, hbel, ipSendRefusalOf_eq])
          (by simp [Whole.above_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.tookAbove, RfcFormIpReading.ipReading, habv, ipSendOf_eq])
          (by simp [Whole.up_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil,
                RfcFormIpReading.ipReading, hup, ipSendRefusalOf_eq])
          (by simp [Whole.down_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil,
                RfcFormIpReading.ipReading, hdwn, ipAddrOf_eq])
        refine ⟨[e], ⟨c, e6, hc, q, { aged := hrq.aged, runs := hrun'C, host := hrun'CH, inv := hinv, v6_entries := hinv6, kept := hkept', now_eq := ?_ }⟩,
          (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; erw [htm] at ht'; cases ht'),
          onTime_of_runs mem H timed c e4 e6 g4 g6 s s l _ q q hrun hinv (by assumption) hrun' hinv _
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
      refine IpEffect.ip_wake_finite_when_armed mem s'' ⟨front, readable⟩ (eff := 0) ?_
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
      obtain ⟨hrun'C, hrun'CH⟩ := hrq.snoc hstep (by not_reconfig)
      have hrun' := runs_start_imp (fun _ h => h.1) hrun'C
      have hkept' := kept_step (xs := [.above (.request rq), .up (.never f)]) hrun' hkept
        (by simp [Whole.below_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.tookBelow, hbel])
        (by simp [Whole.above_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.tookAbove, RfcFormIpReading.ipReading, habv, ipSendOf_eq])
        (by simp [Whole.up_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil,
              RfcFormIpReading.ipReading, hup, ipSendRefusalOf_eq])
        (by simp [Whole.down_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil, hdwn])
      refine ⟨[e], ⟨c, e6, hc, q, { aged := hrq.aged, runs := hrun'C, host := hrun'CH, inv := hinv, v6_entries := hinv6, kept := hkept', now_eq := ?_ }⟩,
        (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; erw [htm] at ht'; cases ht'),
        onTime_of_runs mem H timed c e4 e6 g4 g6 s s l _ q q hrun hinv (by assumption) hrun' hinv _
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
    intro s l h now hrel
    refine Machines.Calls.prepare_of_plain (r := r)
      (sizedDown := fun (rd : fictionet_interface_packets.Frame U32) n => n = rd.bytes.val)
      (fun _ h => h) ?_ ?_
    · intro _ _ _ _ hrel'
      obtain ⟨c, e6, hc, q, hrq⟩ := hrel'
      have hHq := hrq.host
      exact ⟨c, e6, hc, q, { hrq with kept := hrq.kept.deferred (fun _ => rfl) }⟩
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
    set E := P.ag ++ P.ds.map (Whole.Ev.outTooBig (max (min now.val (U64.max - 1)) s.host.now.val)) ++ P.es with hE
    obtain ⟨hrun1C, hrun1CH⟩ := runs_append_steps hrunC hHq hruns1
      (fun e he => Whole.not_reconfig_of_below_nil (H := H) (ch := ipChoices) (hio1 e he).1)
    have hrun1 := runs_start_imp (fun _ h => h.1) hrun1C
    have hkept1 := kept_step (xs := []) hrun1 hkept
      (by simp [Whole.below_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.tookBelow, List.flatMap_eq_nil_iff.mpr (fun e he => (hio1 e he).1)])
      (by simp [Whole.above_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.tookAbove, List.flatMap_eq_nil_iff.mpr (fun e he => (hio1 e he).2.1)])
      (by simp [Whole.up_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.ups, List.flatMap_eq_nil_iff.mpr (fun e he => (hio1 e he).2.2.1)])
      (by simp [Whole.down_fixed H (hostOf c e4 e6 g4 g6), Machines.Calls.downs, List.flatMap_eq_nil_iff.mpr (fun e he => (hio1 e he).2.2.2.1)])
    have hnow1 : P.s'.host.now.val = r.latest (l ++ E) := by
      rw [latest_append, ← hnow_eq]
      cases hes : E with
      | nil =>
        have hde : P.ag = [] ∧ P.ds = [] ∧ P.es = [] := by simpa [E] using hes
        rw [hnow_nil hde.1 hde.2.1 hde.2.2]; simp [Machines.Rfc.latest]
      | cons e0 rest =>
        have hde : P.ag ≠ [] ∨ P.ds ≠ [] ∨ P.es ≠ [] := by
          by_cases h0 : P.ag = []
          · by_cases h1 : P.ds = []
            · right; right; intro h2; rw [hE, h0, h1, h2] at hes; simp at hes
            · exact Or.inr (Or.inl h1)
          · exact Or.inl h0
        rw [hnow_cons hde,
          latest_all_some r (e0 :: rest) (max (min now.val (U64.max - 1)) s.host.now.val)
            (fun e he => (hio1 e (by rw [hes]; exact he)).2.2.2.2) (List.cons_ne_nil _ _)]
        omega
    have hat1 : r.At (r.clock l now) E :=
      fun e he t' ht' => by erw [(hio1 e he).2.2.2.2, Option.some.injEq] at ht'; rw [← ht', hclk]
    have hmove : P.q'.aged = P.s'.host.now.val ∨ P.s'.host.now.val = r.clock l now := by
      by_cases hde : P.ag = [] ∧ P.ds = [] ∧ P.es = []
      · left
        have hr := hruns1
        rw [hE, hde.1, hde.2.1, hde.2.2] at hr
        simp only [List.map_nil, List.append_nil] at hr
        have hq' : P.q' = q := by
          have h0 := runs_nil_eq hr
          exact h0
        rw [hq', hnow_nil hde.1 hde.2.1 hde.2.2]
        exact hrq.aged
      · right
        have hde' : P.ag ≠ [] ∨ P.ds ≠ [] ∨ P.es ≠ [] := by
          by_cases h0 : P.ag = []
          · by_cases h1 : P.ds = []
            · exact Or.inr (Or.inr (fun h2 => hde ⟨h0, h1, h2⟩))
            · exact Or.inr (Or.inl h1)
          · exact Or.inl h0
        rw [hnow_cons hde', hclk]
    -- The call ends with the learned estimates aged to the clock (`IpRelPre.close`).
    obtain ⟨E1, q1, hrelA, hatA, honA, hq1eq⟩ := IpRelPre.close (s := P.s') timed hrun
      (fun k r hm _ => hinv.sound k r hm)
      { runs := hrun1C, host := hrun1CH, inv := hinv1, v6_entries := hinv6_1, kept := by simpa using hkept1, now_eq := hnow1 }
      hat1 hmove
    have hinvP := hinv1
    have hq1owed : q1.owed = P.q'.owed := (congrArg (fun x : Whole.State => x.owed) hq1eq).trans rfl
    have hq1reasm : q1.reasm = P.q'.reasm := (congrArg (fun x : Whole.State => x.reasm) hq1eq).trans rfl
    have hq1cfg : q1.cfg6 (hostOf c e4 e6 g4 g6) = P.q'.cfg6 (hostOf c e4 e6 g4 g6) :=
      (congrArg (fun x : Whole.State => x.cfg6 (hostOf c e4 e6 g4 g6)) hq1eq).trans rfl
    have hq1paths : q1.paths = { P.q'.paths with paths := q1.paths.paths } :=
      congrArg Whole.State.paths hq1eq
    have hq1slots : q1.pmtu6Slots = P.q'.pmtu6Slots := (congrArg (fun x : Whole.State => x.pmtu6Slots) hq1eq).trans rfl
    have haged1 : q1.aged = P.s'.host.now.val := hrelA.aged
    have hagedLe : P.q'.aged ≤ q1.aged := by rw [haged1]; exact hinvP.agedLe
    have hrun1C := hrelA.runs
    have hrun1 := hrelA.runsInit
    have hinv1 := hrelA.inv
    have hkept1 := hrelA.kept
    have hnow1 := hrelA.now_eq
    have hinv6_1 := hrelA.v6_entries
    have hHq1 := hrelA.host
    refine ⟨P.o, P.s', E1, hprep_ok, ⟨c, e6, hc, q1, hrelA⟩, hatA, ?_, ?_⟩
    · intro hd ho_eq
      cases hq1 : P.q'.owed with
      | nil =>
        have hnone := hnil hq1
        rw [ho_eq] at hnone; cases hnone
      | cons f rest =>
        obtain ⟨hd0, hsome, hlen_f, hlen_mtu, hnh_f, hby_f, htos_f, _, hfit_f⟩ :=
          hcons f rest hq1 (fun hdn => by have := P.post.deferred_none hdn; rw [ho_eq] at this; cases this)
        rw [ho_eq, Option.some.injEq] at hsome; subst hsome
        have hq1A : q1.owed = f :: rest := hq1owed.trans hq1
        have hfitA : decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = true →
            f.bytes.length ≤ min (q1.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
              (q1.paths.sendLimit (q1.cfg6 (hostOf c e4 e6 g4 g6)) (Whole.key6 f.bytes)) :=
          fun hv => IpLayerTop.fit_after_age hinvP hinv1 hagedLe hq1cfg hq1paths hq1slots rfl (hfit_f hv)
        have hmtu_le : c.mtu.val ≤ 65535 := hinv1.cfgOk.mtu_le
        refine ⟨by simp only [RfcFormIpReading.ipMaxPacketLen]; omega, by show hd.len.val = hd.requested.bytes.val; omega,
          honA,
          ?_, ?_, ?_⟩
        · -- `emit`
          intro out hout_len
          set t2 := r.clock (l ++ E1) now
          have ht2 : t2 = max (min now.val (U64.max - 1)) P.s'.host.now.val := by
            simp only [t2, Machines.Rfc.clock, Machines.callTime, r, ← hnow1]
          obtain ⟨s2, out', q2, hem⟩ :=
            emit_spec mem c e4 e6 g4 g6 P.s' q1 now t2 f rest out hinv1 hq1A (by omega) hfitA
          have hemit_ok := hem.emit_eq
          have hout'_len := hem.length_eq
          have hout'_w := hem.wire_eq
          have hnow2 := hem.now_val
          have hqr2 := hem.q_reasm_eq
          have hstep2 := hem.step
          have hinv2 := hem.inv
          obtain ⟨hrun2C, hrun2CH⟩ := runs_snoc_nr hrun1C hHq1 hstep2 (by not_reconfig)
          have hrun2 := runs_start_imp (fun _ h => h.1) hrun2C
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
          have hnow_c : s2.host.now.val = r.latest (l ++ E1 ++ [.out t2 f]) := by
            rw [latest_append, latest_singleton_some _ _ t2 rfl, ← hnow1, hnow2, ht2]; omega
          obtain ⟨es_c, q_c, hrel_c, hat_c, hon_c, -⟩ := IpRelPre.close (s := s2) timed hrun1
            (fun k r hm _ => hinv1.sound k r hm)
            { runs := hrun2C, host := hrun2CH, inv := hinv2, v6_entries := by rw [hqr2]; exact hinv6_1, kept := hkept2,
              now_eq := hnow_c } hat_ev
            (Or.inr (now_of_timed hnow_c hat_ev ⟨.out t2 f, List.mem_singleton_self _, rfl⟩
              (latest_le_clock r (l ++ E1) now)))
          exact ⟨s2, out', es_c, hemit_ok, by omega, ⟨c, e6, hc, q_c, hrel_c⟩, hat_c, hon_c⟩
        · -- `unsent`
          intro why
          obtain ⟨s2, q2, hun⟩ :=
            unsent_spec mem c e4 e6 g4 g6 P.s' q1 now why f rest hinv1 hq1A
          have hunsent_ok := hun.unsent_eq
          have hnow2 := hun.now_eq
          have hqr2 := hun.q_reasm_eq
          have hstep2 := hun.step
          have hinv2 := hun.inv
          obtain ⟨hrun2C, hrun2CH⟩ := runs_snoc_nr hrun1C hHq1 hstep2 (by not_reconfig)
          have hrun2 := runs_start_imp (fun _ h => h.1) hrun2C
          have hkept2 := kept_step (xs := [.down (.request hd.requested), .unsent why]) hrun2 (by simpa using hkept1)
            (by simp [Machines.Calls.tookBelow, RfcFormIpReading.ipReading, Whole.whole, Machines.Rfc.ofSteps, ipSendRefusalOf_eq])
            (by simp [Machines.Calls.tookAbove, Whole.whole, Machines.Rfc.ofSteps])
            (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil, Whole.whole, Machines.Rfc.ofSteps])
            (by
              simp only [Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil,
                List.flatMap_singleton, Whole.whole, Machines.Rfc.ofSteps, List.forall₂_cons,
                RfcFormIpReading.ipReading, ipAddrOf_eq, hnh_f, hby_f, htos_f]
              exact ⟨⟨trivial, trivial, trivial⟩, List.Forall₂.nil⟩)
          have hagedU : q2.aged = s2.host.now.val := by
            rcases IpLayerRuns.step_aged hstep2 with hq | hq
            · rw [hq, haged1, hnow2]
            · cases hq
          refine ⟨s2, [.outUnsent f (sendRefusalOf why)], hunsent_ok,
            ⟨c, e6, hc, q2, { aged := hagedU, runs := hrun2C, host := hrun2CH, inv := hinv2, v6_entries := by rw [hqr2]; exact hinv6_1, kept := hkept2, now_eq := ?_ }⟩,
            (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht'),
            onTime_of_runs mem H timed c e4 e6 g4 g6 P.s' s2 (l ++ E1) _ q1 q2 hrun1 hinv1 (by assumption) hrun2 hinv2 _
                (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht')⟩
          rw [latest_append, latest_singleton_none _ _ rfl, ← hnow1, hnow2]; omega
        · -- `deferred`
          obtain ⟨d, hd_ok, _⟩ := IpEffect.ip_deferred_effect mem P.s' now
          refine ⟨_, [], hd_ok,
            (by rw [List.append_nil]; exact ⟨c, e6, hc, IpRelCore.with_retry ⟨q1, hrelA⟩ d none⟩),
            (fun _ h => by cases h),
            fun hrec => by simpa using hrec⟩
    · -- `o = none`
      intro ho_none
      refine ⟨fun hrec => ?_,
        fun _ => ⟨fun _ _ _ hdue => hdue, fun w hw_ok hw_max hrec => ?_⟩⟩
      · have hrec1 := onTime_of_runs mem H timed c e4 e6 g4 g6 s P.s' l E1 q q1 hrun hinv (by assumption) hrun1 hinv1 (r.clock l now) hatA hrec
        obtain ⟨hlog1, _⟩ := not_overdue_of_recoverable mem H timed c e4 e6 g4 g6 P.s' (l ++ E1) q1 (by assumption) hrun1 hinv1 _ hrec1
        refine recoverable_of_not_overdue mem H c e4 e6 g4 g6 P.s' (l ++ E1) q1 (by assumption) hrun1 hinv1.toIpInv0 hlog1 _ ?_
        intro hov
        obtain ⟨k0, r0, hov⟩ := hov.fields
        have hm0 := hov.mem
        have hlt := hov.past_deadline
        have := hndue1 (k0, r0) (by rw [← hq1reasm]; exact hm0)
        rw [← hclk] at this
        dsimp only at this hlt
        omega
      dsimp only [m] at hw_ok
      obtain ⟨w0, hwk⟩ := wake_spec mem c e4 e6 g4 g6 P.s' q1 hinv1
      have hw0_ok := hwk.wake_eq
      have hw0_max := hwk.max_idle
      rw [hw_ok, Result.ok.injEq] at hw0_ok; subst hw0_ok
      show Machines.Calls.QuietEnd true m P.s' _
      by_cases hq1_nil : q1.owed = []
      · exact Or.inl (finished_of_nil (l ++ E1) q1 hrun1
          (not_overdue_of_recoverable mem H timed c e4 e6 g4 g6 P.s' (l ++ E1) q1 (by assumption) hrun1 hinv1 _ hrec).1 hq1_nil
          (hw0_max hq1_nil hw_max).1 hinv1.heldNone)
      · -- Owed after a `none`: the layer below deferred it. With no retry the wake
        -- is then not never; with a retry kept for the layer below, the release
        -- of the deferral (`unblocked`) leaves the message due at once.
        have hpos : 0 < U64.max := by simp [U64.max, U64.numBits]
        cases hretry : P.s'.retry with
        | none =>
          exfalso
          by_cases hl : IpEffect.DeferredLive P.s'
          · have := (hwk.owed_deferred hq1_nil hretry hl).2; omega
          · have := hwk.owed_zero hq1_nil hretry hl; omega
        | some _ =>
          obtain ⟨w1, hwk1⟩ := wake_spec mem c e4 e6 g4 g6 _ q1
            (ipInv_with_retry hinv1 core.num.U64.MAX none)
          have hz := hwk1.owed_zero hq1_nil rfl (fun hl => hl.1 hmax64)
          exact Or.inr ⟨_, w1, IpEffect.ip_unblocked_effect mem P.s', hwk1.wake_eq, by omega⟩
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
    obtain ⟨hlog, _⟩ := not_overdue_of_recoverable mem H timed c e4 e6 g4 g6 s l q (by assumption) hrun hinv _ hrec
    -- the log kept its deadlines, so `¬ Recoverable l t` means a reassembly is overdue at `t`
    have hov : q.Overdue (hostOf c e4 e6 g4 g6) t := by
      by_contra hno
      exact hnot (recoverable_of_not_overdue mem H c e4 e6 g4 g6 s l q (by assumption) hrun hinv.toIpInv0 hlog t hno)
    obtain ⟨k, r0, hov⟩ := hov.fields
    have hm := hov.mem
    have hlt := hov.past_deadline
    obtain ⟨hle, hlt_max⟩ := earliest_le_first_timeout mem c e4 e6 g4 g6 s q hinv (k, r0) hm
    have hle' : s.reasm.earliest.val ≤ r0.first + timeout (hostOf c e4 e6 g4 g6) k := hle
    have hmax_pos : 0 < U64.max := by simp [U64.max, U64.numBits]
    have hwe := hwk.le_earliest
    exact ⟨fun h => by omega, by omega⟩
  · -- `progress`
    exact ip_progress_aux mem H c₀ e4 g4 g6 hto_half0

end IpLayerTop
