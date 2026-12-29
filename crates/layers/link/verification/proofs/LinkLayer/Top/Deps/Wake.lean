import LinkLayer.Effect.Prepare
import LinkLayer.Inv.State.Builders
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Emit
import LinkLayer.Lemmas.Arp.Request
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.Nd.Core.NextDue
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.Nd.Wire.NextDue
import LinkLayer.Lemmas.Nd.Wire.Octets
import LinkLayer.Lemmas.Nd.Wire.Write
import LinkLayer.Lemmas.Progress.Encode
import LinkLayer.Lemmas.Progress.OnTime
import LinkLayer.Lemmas.Progress.Weight
import LinkLayer.Lemmas.StationSend
import LinkLayer.Lemmas.WakeProgress.Burst
import LinkLayer.Lemmas.WakeProgress.Rank
import LinkLayer.Step.Arp.Free
import LinkLayer.Top.Deps.Emit
import LinkLayer.Top.Deps.Clock
import LinkLayer.Top.Deps.Now
import LinkLayer.Top.Deps.SolicitAtInv
import LinkLayer.Top.Deps.Takes
import LinkLayer.Top.Deps.TopDeps
import LinkLayer.Top.Deps.Wrap
import LinkLayer.Effect.Constants

/-! # Top-level RFC refinement proof for a host's link

This file: `link_wake_spec`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

/-- `MeetsRfc.wake` for `lm.State`. -/
theorem link_wake_spec {c : _root_.Link.Calls.Config}
    {s : lm.State} {l h} (hrel : TopRel c s l h) :
    ∃ w : U64, lm.layer.wake s = ok w ∧
      ((_root_.Link.Calls.rfc c).Recoverable l ((_root_.Link.Calls.rfc c).latest l) →
        ∀ t, ¬ (_root_.Link.Calls.rfc c).Recoverable l t → w.val ≠ U64.max ∧ w.val < t) := by
  obtain ⟨_, body⟩ := hrel
  exact LinkLayerProgress.wake_spec body.inv body.runs body.quiet_next

/-- Shared burst-decrease proof for `emit` and `unsent` after `prepare = ok (some hd, s')`. -/
theorem prepare_some_burst_lt {c : _root_.Link.Calls.Config} (deps : TopDeps (lm := lm) c)
    {s s' : lm.State} {q : _root_.Link.Calls.State} (now : U64)
    (hd : fictionet_core.layer.Header fictionet_interface_frames.Device)
    (inv : StateInv c s q) (hsol : SolicitAtInv s)
    (hprep : lm.layer.prepare s now = ok (some hd, s')) :
    (∀ out s'' out', out.length = hd.len.val →
      lm.layer.emit s' now out = ok (s'', out') →
      LinkLayerWakeProgress.linkBurst s'' < LinkLayerWakeProgress.linkBurst s) ∧
    (∀ f s'',
      lm.layer.unsent s' now f = ok s'' →
      LinkLayerWakeProgress.linkBurst s'' < LinkLayerWakeProgress.linkBurst s ∨
      (LinkLayerWakeProgress.linkBurst s'' ≤ LinkLayerWakeProgress.linkBurst s ∧
        LinkLayerWakeProgress.dadRetryRank s'' < LinkLayerWakeProgress.dadRetryRank s ∧
        -- the frame was the ready DAD solicitation of `s'`, after the prefix of `prepare`
        ∃ (s1 s2 : lm.State) (q' : _root_.Link.Calls.State) (idx : Usize) (o : nd.Own),
          LinkEffect.PrepareSettle lm.mem s now s1 s2 s' ∧ StateInv c s' q' ∧
          idx.val < s'.nd.own_len.val ∧ s'.nd.own.val[idx.val]? = some o ∧
          o.state = .Tentative ∧ o.dad.sent.val < s'.nd.dad_transmits.val ∧
          LinkLayerNdWire.dadRefusedPassed s'.nd.retrans_ms s'.now o ∧
          discovery.Link.dad_refused lm.mem s' s'.now idx = ok s'')) ∧
    (LinkLayerWakeProgress.linkBurst s' ≤ LinkLayerWakeProgress.linkBurst s ∧
      LinkLayerWakeProgress.dadRetryRank s' ≤ LinkLayerWakeProgress.dadRetryRank s) := by
  let now1 : U64 := if callNow now > s.now then callNow now else s.now
  let s1 : lm.State := { s with now := now1 }
  have hnow1_val : now1.val = max s.now.val (min now.val (U64.max - 1)) := advance_now_val s now
  have hle : s.now.val ≤ now1.val := by rw [hnow1_val]; exact le_max_left _ _
  have hnow_le_now1 : min now.val (U64.max - 1) ≤ now1.val := by rw [hnow1_val]; exact le_max_right _ _
  have inv1 : StateInv c s1 (q.at now1.val) := inv.tick now1 hle
  have hsol1 : SolicitAtInv s1 := solicitAtInv_tick hsol now1
  have hb1 : LinkLayerWakeProgress.linkBurst s1 = LinkLayerWakeProgress.linkBurst s :=
    LinkLayerWakeProgress.linkBurst_advance_eq s now1
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare lm.mem s now = _ at hprep
  have run := (LinkEffect.prepare_effect lm.mem s now (some hd) s').mp hprep
  obtain ⟨s2, q2, htm, inv2, hsol2, hs2_now, hb2, hr2⟩ : ∃ s2 q2,
      LinkEffect.PrepareTimers lm.mem s1 s2 ∧
      StateInv c s2 q2 ∧ SolicitAtInv s2 ∧ s2.now = now1 ∧
      LinkLayerWakeProgress.linkBurst s2 ≤ LinkLayerWakeProgress.linkBurst s1 ∧
      LinkLayerWakeProgress.dadRetryRank s2 ≤ LinkLayerWakeProgress.dadRetryRank s1 := by
    by_cases hge : s1.now >= s1.due
    · obtain ⟨s2, -, q2, htm, -, -, -, -, -, -, inv2, -, hs2n, -⟩ := deps.timers_spec inv1 hge
      exact ⟨s2, q2, .due hge htm, inv2, (timers_now_solicit htm).2 hsol1, hs2n,
        (LinkLayerWakeProgress.linkBurst_timers_le inv1 htm).1,
        ((LinkLayerWakeProgress.linkBurst_timers_le inv1 htm).2.2.2 _
          LinkLayerWakeProgress.dadRetryWeight_tentOnly :
          LinkLayerWakeProgress.dadRetryRank _ ≤ LinkLayerWakeProgress.dadRetryRank _)⟩
    · exact ⟨s1, q.at now1.val, .early hge, inv1, hsol1, rfl, le_refl _, le_refl _⟩
  obtain ⟨s3, q3, hpr, inv3, hsol3, hs3_now, hb3, hr3⟩ : ∃ s3 q3,
      LinkEffect.PreparePrune lm.mem s2 s1.now s3 ∧
      StateInv c s3 q3 ∧ SolicitAtInv s3 ∧ s3.now = now1 ∧
      LinkLayerWakeProgress.linkBurst s3 ≤ LinkLayerWakeProgress.linkBurst s2 ∧
      LinkLayerWakeProgress.dadRetryRank s3 ≤ LinkLayerWakeProgress.dadRetryRank s2 := by
    by_cases hpos : s2.owed_len > 0#usize
    · have h2n : s1.now = s2.now := hs2_now.symm; rw [h2n]
      obtain ⟨s3, -, q3, hpr, -, -, -, -, -, -, inv3, -, hs3n, -⟩ := deps.prune_owed_spec inv2
      exact ⟨s3, q3, .owed hpos hpr, inv3, (prune_owed_now_solicit hpr).2 hsol2, hs3n.trans hs2_now,
        (LinkLayerWakeProgress.linkBurst_prune_owed_le inv2 hpr).1,
        ((LinkLayerWakeProgress.linkBurst_prune_owed_le inv2 hpr).2 _
          LinkLayerWakeProgress.dadRetryWeight_tentOnly :
          LinkLayerWakeProgress.dadRetryRank _ ≤ LinkLayerWakeProgress.dadRetryRank _)⟩
    · exact ⟨s2, q2, .empty hpos, inv2, hsol2, hs2_now, le_refl _, le_refl _⟩
  have hb3_le : LinkLayerWakeProgress.linkBurst s3 ≤ LinkLayerWakeProgress.linkBurst s := by omega
  have hr1 : LinkLayerWakeProgress.dadRetryRank s1 = LinkLayerWakeProgress.dadRetryRank s := rfl
  have hr3_le : LinkLayerWakeProgress.dadRetryRank s3 ≤ LinkLayerWakeProgress.dadRetryRank s := by omega
  have settle : LinkEffect.PrepareSettle lm.mem s now s1 s2 s3 :=
    { advance := advance_spec s now, timers := htm, prune := hpr }
  have hdef := run.not_held_of_some settle
  have hadv3 : fictionet_layer_link.Link.advance lm.mem s3 now = ok s3 := by
    rw [advance_spec]
    have hnot : ¬ (callNow now > s3.now) := by intro h; have : s3.now.val < (callNow now).val := h; rw [hs3_now, callNow_val] at this; omega
    simp only [hnot, ↓reduceIte]
  by_cases hreq_eq : s3.owed_len = 0#usize
  · by_cases hge_due : s1.now >= s3.due
    · obtain ⟨len, dad, ns, src, rs, nd_ready_len_post⟩ :=
        LinkLayerNdWire.nd_ready_len_spec s3 s1.now inv3.own_len_le
      have hdad := nd_ready_len_post.dad_run
      have hns := nd_ready_len_post.ns_run
      have hsrc := nd_ready_len_post.assigned
      have hrs := nd_ready_len_post.rs_run
      have hrl := nd_ready_len_post.len_run
      have hlen_le86 := nd_ready_len_post.len_le
      have hdad_l := nd_ready_len_post.len_dad
      have hns_l := nd_ready_len_post.len_ns
      have hrs_l := nd_ready_len_post.len_rs
      have h0_l := nd_ready_len_post.len_idle
      have hiff0 := nd_ready_len_post.len_zero_iff
      by_cases hpos : len > 0#usize
      · -- Branch A1: ND ready frame
        obtain ⟨hhd_eq, hs'_eq⟩ := run.nd_of settle hdef hreq_eq hge_due hrl hpos
        cases hhd_eq; subst hs'_eq
        have hlen_s3 : discovery.Link.nd_ready_len lm.mem s3 s3.now = ok len := by rw [hs3_now]; exact hrl
        have hdad_s3 : discovery.Link.ready_dad lm.mem s3 s3.now = ok dad := by rw [hs3_now]; exact hdad
        have hns_s3 : discovery.Link.ready_ns lm.mem s3 s3.now = ok ns := by rw [hs3_now]; exact hns
        have hrs_s3 : discovery.Link.ready_rs lm.mem s3 s3.now = ok rs := by rw [hs3_now]; exact hrs
        have hemit_lt : ∀ out s'' out', lm.layer.emit s3 now out = ok (s'', out') →
            LinkLayerWakeProgress.linkBurst s'' < LinkLayerWakeProgress.linkBurst s := by
          intro out s'' out' hemit
          change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit lm.mem s3 now out = _ at hemit
          unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit at hemit
          rw [hadv3, Std.bind_ok, ite_eq_left hreq_eq] at hemit
          obtain ⟨⟨b_nd, s_nd, o_nd⟩, hwnr, hemit⟩ := bind_ok_elim hemit
          unfold discovery.Link.write_nd_ready at hwnr
          rw [hdad_s3, Std.bind_ok] at hwnr
          obtain ⟨dad', ready_dad_post⟩ := LinkLayerNdWire.ready_dad_spec s3 s3.now inv3.own_len_le
          have hdad' := ready_dad_post.run
          have hdad_le := ready_dad_post.le
          have hdad_found := ready_dad_post.found
          rw [hdad_s3, ok.injEq] at hdad'; subst hdad'
          obtain ⟨ns', src', ready_ns_post⟩ := LinkLayerNdWire.ready_ns_spec s3 s3.now inv3.own_len_le
          have hsrc' := ready_ns_post.assigned
          have hns' := ready_ns_post.run
          have hns_le := ready_ns_post.idx_le
          have hns_found := ready_ns_post.found
          rw [hsrc, ok.injEq] at hsrc'; subst hsrc'; rw [hns_s3, ok.injEq] at hns'; subst hns'
          obtain ⟨rs', hrs', hrs_iff⟩ := LinkLayerNdWire.ready_rs_spec s3 s3.now
          rw [hrs_s3, ok.injEq] at hrs'; subst hrs'
          by_cases h1 : dad < s3.nd.own_len
          · have h1v : dad.val < s3.nd.own_len.val := h1
            rw [ite_eq_left_of_eq_true _ _ (eq_true h1)] at hwnr
            obtain ⟨⟨s1', o1'⟩, hem, hwnr⟩ := bind_ok_elim hwnr
            simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hwnr
            obtain ⟨rfl, rfl, rfl⟩ := hwnr
            simp only [uncurry_apply_pair, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hemit
            obtain ⟨rfl, rfl⟩ := hemit
            obtain ⟨o, ho, hst, hsent, -⟩ := hdad_found h1v
            have hlt := emit_dad_burst_lt inv3 dad out o1' h1v o ho hst hsent hem
            omega
          · have h1v : dad.val = s3.nd.own_len.val := by
              have : ¬ dad.val < s3.nd.own_len.val := fun h => h1 h; omega
            rw [ite_eq_right_of_eq_false _ _ (eq_false h1), hns_s3, Std.bind_ok,
              LinkLayerNdCore.cache_len_eq, Std.bind_ok] at hwnr
            by_cases h2 : ns < s3.nd.cache.to_slice.len
            · have h2v : ns.val < s3.nd.cache.val.length := by simpa [UScalar.lt_equiv] using h2
              rw [ite_eq_left_of_eq_true _ _ (eq_true h2)] at hwnr
              obtain ⟨⟨s1', o1'⟩, hem, hwnr⟩ := bind_ok_elim hwnr
              simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hwnr
              obtain ⟨rfl, rfl, rfl⟩ := hwnr
              simp only [uncurry_apply_pair, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hemit
              obtain ⟨rfl, rfl⟩ := hemit
              obtain ⟨-, n, hn, hns_p⟩ := hns_found h2v
              have hlt := emit_ns_burst_lt inv3 ns out o1' h2v n hn hns_p hem
              omega
            · have h2v : ns.val = s3.nd.cache.val.length := by have : ¬ ns.val < s3.nd.cache.val.length := (by simpa [UScalar.lt_equiv] using h2); omega
              rw [ite_eq_right_of_eq_false _ _ (eq_false h2), hrs_s3, Std.bind_ok] at hwnr
              cases hrs_val : rs with
              | false => exfalso; have h0v := h0_l h1v h2v hrs_val; have : 0 < len.val := hpos; omega
              | true =>
                rw [hrs_val] at hwnr; simp only [↓reduceIte] at hwnr
                obtain ⟨⟨s1', o1'⟩, hem, hwnr⟩ := bind_ok_elim hwnr
                simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hwnr
                obtain ⟨rfl, rfl, rfl⟩ := hwnr
                simp only [uncurry_apply_pair, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hemit
                obtain ⟨rfl, rfl⟩ := hemit
                have hlt := emit_rs_burst_lt out o1' (hrs_iff.mp hrs_val) hem
                omega
        refine ⟨fun out s'' out' _ hemit => hemit_lt out s'' out' hemit, fun f s'' huns => ?_,
          ⟨hb3_le, hr3_le⟩⟩
        change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent lm.mem s3 now f = _ at huns
        unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent at huns
        rw [hadv3, Std.bind_ok, ite_eq_left hreq_eq,
          hdad_s3, Std.bind_ok] at huns
        by_cases h1d : dad < s3.nd.own_len
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h1d)] at huns
          have h1v : dad.val < s3.nd.own_len.val := h1d
          obtain ⟨dad', ready_dad_post⟩ := LinkLayerNdWire.ready_dad_spec s3 s3.now inv3.own_len_le
          have hdad' := ready_dad_post.run
          have hfound := ready_dad_post.found
          rw [hdad_s3, ok.injEq] at hdad'; subst hdad'
          obtain ⟨o, ho, hst, hsent, -, hpass⟩ := hfound h1v
          obtain ⟨hlb, hrr⟩ := dad_refused_burst inv3 dad h1v o ho hst hsent hpass huns
          exact Or.inr ⟨by omega, by omega, _, _, _, dad, o, settle, inv3, h1v, ho, hst, hsent, hpass, huns⟩
        rw [ite_eq_right_of_eq_false _ _ (eq_false h1d)] at huns
        unfold fictionet_layer_link.Link.drop_unsent at huns
        rw [ite_eq_left hreq_eq,
          hlen_s3, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hpos)] at huns
        have hle_scr : len ≤ Slice.len (Array.repeat 96#usize 0#u8).to_slice := by
          have : (Slice.len (Array.repeat 96#usize 0#u8).to_slice).val = 96 := by
            simp [Slice.len, Array.val_to_slice, Array.repeat_val]
          scalar_tac
        obtain ⟨s_scr, back, hscr, -⟩ := scratch_slice_ok len (by omega)
        simp only [lift, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hle_scr)] at huns
        rw [hscr, Std.bind_ok] at huns
        simp only [uncurry_apply_pair] at huns
        obtain ⟨⟨s2', out2'⟩, hem, huns⟩ := bind_ok_elim huns
        simp only [uncurry_apply_pair, ok.injEq] at huns; subst huns
        have hem' : lm.layer.emit s3 now s_scr = ok (s2', out2') := by
          rw [← emit_eq_at_now s3 now (by rw [hs3_now]; exact hnow_le_now1)]; exact hem
        exact Or.inl (hemit_lt s_scr s2' out2' hem')
      · -- Branch A2: `len = 0`, `due := next_due`, ARP request
        obtain ⟨d, hd_ok, hd_bound, -⟩ := LinkLayerNdCore.next_due_spec s3 inv3.own_len_le
        have tail := run.due_of settle hdef hreq_eq hge_due hrl hpos hd_ok
        let s3d : lm.State := { s3 with due := d }
        have inv3d : StateInv c s3d q3 := inv3.with_due hd_bound
        have hb3d : LinkLayerWakeProgress.linkBurst s3d = LinkLayerWakeProgress.linkBurst s3 :=
          LinkLayerWakeProgress.linkBurst_with_due_eq s3 d
        by_cases hlt_arp : s1.now < s3.arp_due
        · cases (tail.quiet_of hlt_arp).1
        · have hprep := tail.request_of hlt_arp
          obtain ⟨o_r, s4, _, _, request_header_post⟩ := request_header_spec inv3d
          have hreq := request_header_post.run
          have hfields4 := request_header_post.frame
          have inv4 := request_header_post.inv
          have hsome_r := request_header_post.some_header
          rw [hreq, ok.injEq, Prod.mk.injEq] at hprep
          obtain ⟨ho_eq, hs4_eq⟩ := hprep; subst hs4_eq
          obtain ⟨rfl, idx, hwanted, hidx_lt⟩ := hsome_r hd ho_eq
          obtain ⟨hreq4, failed4, hscan4⟩ := request_header_some_post inv3d (ho_eq ▸ hreq)
          have hb4 : LinkLayerWakeProgress.linkBurst s4 ≤ LinkLayerWakeProgress.linkBurst s3d := by
            have hscan_le : ∀ {now0 : U64} {k0 : Nat} {sa sf : lm.State} {fl : List U32},
                ArpFailureScan now0 k0 sa sf fl →
                LinkLayerWakeProgress.linkBurst sf ≤ LinkLayerWakeProgress.linkBurst sa := by
              intro now0 k0 sa sf fl hsc
              induction hsc with
              | done _ => exact le_refl _
              | skip _ _ _ ih => exact ih
              | @expire j sb su sf' rw0 _ st _ ih =>
                have hcore : LinkLayerWakeProgress.coreWakeRank su = LinkLayerWakeProgress.coreWakeRank sb := by
                  unfold LinkLayerWakeProgress.coreWakeRank LinkLayerWakeProgress.knownNdCount
                  rw [st.fields]
                have howed : su.owed_len = sb.owed_len := by rw [st.fields]
                have hdad : LinkLayerWakeProgress.dadUnsentCount su = LinkLayerWakeProgress.dadUnsentCount sb := by
                  unfold LinkLayerWakeProgress.dadUnsentCount; rw [st.fields]
                have hrs : LinkLayerWakeProgress.rsBurst su = LinkLayerWakeProgress.rsBurst sb := by
                  unfold LinkLayerWakeProgress.rsBurst; rw [st.fields]
                have harp : LinkLayerWakeProgress.arpBurst su ≤ LinkLayerWakeProgress.arpBurst sb := by
                  unfold LinkLayerWakeProgress.arpBurst
                  rw [st.neighbours]
                  have hj : j < sb.neighbours.val.length := (List.getElem?_eq_some_iff.mp st.entry).1
                  have hsum_set : ∀ (l : List Neighbour) (m : Nat) (x : Neighbour) (hm : m < l.length),
                      ((l.set m x).map LinkLayerWakeProgress.arpSlotBurst).sum +
                        LinkLayerWakeProgress.arpSlotBurst (l[m]'hm) =
                      (l.map LinkLayerWakeProgress.arpSlotBurst).sum +
                        LinkLayerWakeProgress.arpSlotBurst x := by
                    intro l; induction l with
                    | nil => intro _ _ hm; simp at hm
                    | cons a tl iht =>
                      intro m x hm
                      cases m with
                      | zero => simp; omega
                      | succ m' =>
                        have hm' : m' < tl.length := Nat.lt_of_succ_lt_succ hm
                        have := iht m' x hm'
                        simp only [List.set_cons_succ, List.map_cons, List.sum_cons, List.getElem_cons_succ]
                        omega
                  have hset := hsum_set sb.neighbours.val j
                    (LinkEffect.failedRow rw0 (core.num.U64.saturating_add now0 sb.unreachable_ms)) hj
                  have h0 : LinkLayerWakeProgress.arpSlotBurst
                      (LinkEffect.failedRow rw0 (core.num.U64.saturating_add now0 sb.unreachable_ms)) = 0 := rfl
                  omega
                have hle : LinkLayerWakeProgress.linkBurst su ≤ LinkLayerWakeProgress.linkBurst sb := by
                  unfold LinkLayerWakeProgress.linkBurst; rw [hcore, howed, hdad, hrs]; omega
                exact ih.trans hle
            exact hscan_le hscan4
          have hs4_nd : s4.nd = s3d.nd := by rw [hfields4]
          have hs4_now : s4.now = s3d.now := by rw [hfields4]
          have hs4_ow : s4.owed = s3d.owed ∧ s4.owed_start = s3d.owed_start ∧ s4.owed_len = s3d.owed_len := by
            rw [hfields4]; exact ⟨rfl, rfl, rfl⟩
          have hlen0 : len.val = 0 := by have : ¬ 0 < len.val := fun h => hpos h; omega
          have hrl_d0 : discovery.Link.nd_ready_len lm.mem s4 s4.now = ok 0#usize := by
            have h0 : discovery.Link.nd_ready_len lm.mem s3 s3.now = ok 0#usize := by
              rw [hs3_now, hrl]; congr 1; exact UScalar.eq_of_val_eq hlen0
            obtain ⟨len4, dad4, ns4, src4, rs4, nd_ready_len_post⟩ :=
              LinkLayerNdWire.nd_ready_len_spec s4 s4.now inv4.own_len_le
            have hdad4 := nd_ready_len_post.dad_run
            have hns4 := nd_ready_len_post.ns_run
            have hsrc4 := nd_ready_len_post.assigned
            have hrs4 := nd_ready_len_post.rs_run
            have hrl4 := nd_ready_len_post.len_run
            have h0_4 := nd_ready_len_post.len_idle
            obtain ⟨len3, dad3, ns3, src3, rs3, nd_ready_len_post⟩ :=
              LinkLayerNdWire.nd_ready_len_spec s3 s3.now inv3.own_len_le
            have hdad3 := nd_ready_len_post.dad_run
            have hns3 := nd_ready_len_post.ns_run
            have hsrc3 := nd_ready_len_post.assigned
            have hrs3 := nd_ready_len_post.rs_run
            have hrl3 := nd_ready_len_post.len_run
            have hiff3 := nd_ready_len_post.len_zero_iff
            rw [h0, ok.injEq] at hrl3; subst hrl3
            obtain ⟨hd3, hns3_eq, hrs3_eq⟩ := hiff3.mp rfl
            have hs4_nd3 : s4.nd = s3.nd := hs4_nd
            have hs4_now3 : s4.now = s3.now := hs4_now
            have hdad4_eq : dad4.val = s4.nd.own_len.val := by
              obtain ⟨d4', ready_dad_post⟩ := LinkLayerNdWire.ready_dad_spec s4 s4.now inv4.own_len_le
              have hd4' := ready_dad_post.run
              have hd4'_le := ready_dad_post.le
              have hd4'_f := ready_dad_post.found
              rw [hdad4, ok.injEq] at hd4'; subst hd4'
              obtain ⟨d3', ready_dad_post⟩ := LinkLayerNdWire.ready_dad_spec s3 s3.now inv3.own_len_le
              have hd3' := ready_dad_post.run
              have hd3'_p := ready_dad_post.before
              rw [hdad3, ok.injEq] at hd3'; subst hd3'
              by_contra hne
              have hlt4 : dad4.val < s4.nd.own_len.val := by omega
              obtain ⟨o, ho, hst, hs1, hs2, hpass⟩ := hd4'_f hlt4
              rw [hs4_nd3] at hlt4 ho hs1 hs2 hpass; rw [hs4_now3] at hs2 hpass
              exact hd3'_p dad4.val (by omega) o ho ⟨hst, hs1, hs2, hpass⟩
            have hns4_eq : ns4.val = s4.nd.cache.val.length := by
              obtain ⟨n4', s4', ready_ns_post⟩ := LinkLayerNdWire.ready_ns_spec s4 s4.now inv4.own_len_le
              have hs4' := ready_ns_post.assigned
              have hn4' := ready_ns_post.run
              have hn4'_le := ready_ns_post.idx_le
              have hn4'_f := ready_ns_post.found
              rw [hns4, ok.injEq] at hn4'; subst hn4'; rw [hsrc4, ok.injEq] at hs4'; subst hs4'
              obtain ⟨n3', s3', ready_ns_post⟩ := LinkLayerNdWire.ready_ns_spec s3 s3.now inv3.own_len_le
              have hs3' := ready_ns_post.assigned
              have hn3' := ready_ns_post.run
              have hn3'_n := ready_ns_post.none
              rw [hns3, ok.injEq] at hn3'; subst hn3'; rw [hsrc3, ok.injEq] at hs3'; subst hs3'
              by_contra hne
              have hlt4 : ns4.val < s4.nd.cache.val.length := by omega
              obtain ⟨hsrc_nz, nb, hnb, hpred⟩ := hn4'_f hlt4
              unfold LinkLayerNdWire.nsReadyPred at hpred
              rw [hs4_nd3] at hlt4 hsrc4 hnb hpred; rw [hs4_now3] at hpred
              rw [hsrc3, ok.injEq] at hsrc4; subst hsrc4
              rcases hn3'_n hns3_eq with h0s | hnone_ns
              · exact hsrc_nz h0s
              · exact hnone_ns ns4.val hlt4 nb hnb hpred
            have hrs4_eq : rs4 = false := by
              obtain ⟨r4', hr4', hr4'_iff⟩ := LinkLayerNdWire.ready_rs_spec s4 s4.now
              rw [hrs4, ok.injEq] at hr4'; subst hr4'
              obtain ⟨r3', hr3', hr3'_iff⟩ := LinkLayerNdWire.ready_rs_spec s3 s3.now
              rw [hrs3, ok.injEq] at hr3'; subst hr3'
              cases hrv : rs4 with
              | false => rfl
              | true =>
                have hcond := hr4'_iff.mp hrv
                unfold LinkLayerNdWire.rsReadyPred at hcond
                rw [hs4_nd3, hs4_now3] at hcond
                have := hr3'_iff.mpr hcond
                rw [hrs3_eq] at this; cases this
            have hlen4_0 : len4 = 0#usize := UScalar.eq_of_val_eq (h0_4 hdad4_eq hns4_eq hrs4_eq)
            rw [← hlen4_0]; exact hrl4
          have hadv4 : fictionet_layer_link.Link.advance lm.mem s4 now = ok s4 := by
            rw [advance_spec]
            have hnot : ¬ (callNow now > s4.now) := by intro h; have : s4.now.val < (callNow now).val := h; rw [hs4_now] at this; change s3.now.val < (callNow now).val at this; rw [hs3_now, callNow_val] at this; omega
            simp only [hnot, ↓reduceIte]
          have hready_d_eq : s4.owed_len = 0#usize := by rw [hs4_ow.2.2]; exact hreq_eq
          have hwnr_f : ∀ out : Slice U8, discovery.Link.write_nd_ready lm.mem s4 s4.now out = ok (false, s4, out) := by
            intro out
            obtain ⟨len', dad', ns', src', rs', nd_ready_len_post⟩ :=
              LinkLayerNdWire.nd_ready_len_spec s4 s4.now inv4.own_len_le
            have hdad' := nd_ready_len_post.dad_run
            have hns' := nd_ready_len_post.ns_run
            have hsrc' := nd_ready_len_post.assigned
            have hrs' := nd_ready_len_post.rs_run
            have hrl' := nd_ready_len_post.len_run
            have hiff0' := nd_ready_len_post.len_zero_iff
            rw [hrl_d0, ok.injEq] at hrl'; subst hrl'
            obtain ⟨hdad_eq, hns_eq, hrs_f⟩ := hiff0'.mp rfl
            unfold discovery.Link.write_nd_ready
            rw [hdad', Std.bind_ok]
            have h1 : ¬ (dad' < s4.nd.own_len) := fun h => by have : dad'.val < s4.nd.own_len.val := h; omega
            have h2 : ¬ (ns' < s4.nd.cache.to_slice.len) := fun h => by have : ns'.val < s4.nd.cache.val.length := (by simpa [UScalar.lt_equiv] using h); omega
            rw [ite_eq_right_of_eq_false _ _ (eq_false h1), hns', Std.bind_ok,
              LinkLayerNdCore.cache_len_eq, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false h2),
              hrs', Std.bind_ok, hrs_f]; simp
          have hemit_lt : ∀ out s'' out', lm.layer.emit s4 now out = ok (s'', out') →
              LinkLayerWakeProgress.linkBurst s'' < LinkLayerWakeProgress.linkBurst s := by
            intro out s'' out' hemit
            change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit lm.mem s4 now out = _ at hemit
            unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit at hemit
            rw [hadv4, Std.bind_ok, ite_eq_left hready_d_eq,
              hwnr_f out, Std.bind_ok] at hemit
            simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hemit
            have hlt := write_request_burst_lt idx out out' hwanted hidx_lt hemit
            omega
          refine ⟨fun out s'' out' _ hemit => hemit_lt out s'' out' hemit, fun f s'' huns => ?_,
          ⟨by omega, by
            have e : LinkLayerWakeProgress.dadRetryRank s4 = LinkLayerWakeProgress.dadRetryRank s3 := by
              unfold LinkLayerWakeProgress.dadRetryRank; rw [hs4_nd]
            omega⟩⟩
          have hnot_gt0 : ¬ (0#usize > 0#usize) := by intro h; have : (0 : Nat) < 0 := h; omega
          have h60 : MIN_FRAME.val = 60 := by simp [LinkEffect.min_frame_eq]
          change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent lm.mem s4 now f = _ at huns
          unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent at huns
          rw [hadv4, Std.bind_ok, ite_eq_left hready_d_eq] at huns
          obtain ⟨lenx, dadx, _, _, _, nd_ready_len_post⟩ :=
            LinkLayerNdWire.nd_ready_len_spec s4 s4.now inv4.own_len_le
          have hdadx := nd_ready_len_post.dad_run
          have hlenx := nd_ready_len_post.len_run
          have hiffx := nd_ready_len_post.len_zero_iff
          have hl0 : lenx.val = 0 := by rw [hrl_d0, ok.injEq] at hlenx; rw [← hlenx]; rfl
          have hdx : dadx.val = s4.nd.own_len.val := (Iff.mp hiffx hl0).1
          have hnx : ¬ (dadx < s4.nd.own_len) := by
            intro h; have : dadx.val < s4.nd.own_len.val := h; omega
          rw [hdadx, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hnx)] at huns
          unfold fictionet_layer_link.Link.drop_unsent at huns
          rw [ite_eq_left hready_d_eq,
            hrl_d0, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hnot_gt0), hreq4, Std.bind_ok] at huns
          have hle_scr : MIN_FRAME ≤ Slice.len (Array.repeat 96#usize 0#u8).to_slice := by
            have size : (Slice.len (Array.repeat 96#usize 0#u8).to_slice).val = 96 := by
              simp [Slice.len, Array.val_to_slice, Array.repeat_val]
            change MIN_FRAME.val ≤ _
            rw [size, h60]; decide
          obtain ⟨s_scr, back, hscr, -⟩ := scratch_slice_ok MIN_FRAME (by omega)
          simp only [uncurry_apply_pair, core.option.Option.is_some, Option.isSome_some,
            ↓reduceIte, lift, Std.bind_ok] at huns
          rw [ite_eq_left_of_eq_true _ _ (eq_true hle_scr), hscr, Std.bind_ok] at huns
          simp only [uncurry_apply_pair] at huns
          obtain ⟨⟨s2', out2'⟩, hem, huns⟩ := bind_ok_elim huns
          simp only [uncurry_apply_pair, ok.injEq] at huns; subst huns
          have hem' : lm.layer.emit s4 now s_scr = ok (s2', out2') := by
            rw [← emit_eq_at_now s4 now (by rw [hs4_now]; change min now.val (U64.max - 1) ≤ s3.now.val; rw [hs3_now]; exact hnow_le_now1)]; exact hem
          exact Or.inl (hemit_lt s_scr s2' out2' hem')
    · -- Branch A3: `s1.now < s3.due`, ARP request
      have tail := run.idle_of settle hdef hreq_eq hge_due
      by_cases hlt_arp : s1.now < s3.arp_due
      · cases (tail.quiet_of hlt_arp).1
      · have hprep := tail.request_of hlt_arp
        obtain ⟨o_r, s4, _, _, request_header_post⟩ := request_header_spec inv3
        have hreq := request_header_post.run
        have hfields4 := request_header_post.frame
        have inv4 := request_header_post.inv
        have hsome_r := request_header_post.some_header
        rw [hreq, ok.injEq, Prod.mk.injEq] at hprep
        obtain ⟨ho_eq, hs4_eq⟩ := hprep; subst hs4_eq
        obtain ⟨rfl, idx, hwanted, hidx_lt⟩ := hsome_r hd ho_eq
        obtain ⟨hreq4, failed4, hscan4⟩ := request_header_some_post inv3 (ho_eq ▸ hreq)
        have hb4 : LinkLayerWakeProgress.linkBurst s4 ≤ LinkLayerWakeProgress.linkBurst s3 := by
          have hscan_le : ∀ {now0 : U64} {k0 : Nat} {sa sf : lm.State} {fl : List U32},
              ArpFailureScan now0 k0 sa sf fl →
              LinkLayerWakeProgress.linkBurst sf ≤ LinkLayerWakeProgress.linkBurst sa := by
            intro now0 k0 sa sf fl hsc
            induction hsc with
            | done _ => exact le_refl _
            | skip _ _ _ ih => exact ih
            | @expire j sb su sf' rw0 _ st _ ih =>
              have hcore : LinkLayerWakeProgress.coreWakeRank su = LinkLayerWakeProgress.coreWakeRank sb := by
                unfold LinkLayerWakeProgress.coreWakeRank LinkLayerWakeProgress.knownNdCount
                rw [st.fields]
              have howed : su.owed_len = sb.owed_len := by rw [st.fields]
              have hdad : LinkLayerWakeProgress.dadUnsentCount su = LinkLayerWakeProgress.dadUnsentCount sb := by
                unfold LinkLayerWakeProgress.dadUnsentCount; rw [st.fields]
              have hrs : LinkLayerWakeProgress.rsBurst su = LinkLayerWakeProgress.rsBurst sb := by
                unfold LinkLayerWakeProgress.rsBurst; rw [st.fields]
              have harp : LinkLayerWakeProgress.arpBurst su ≤ LinkLayerWakeProgress.arpBurst sb := by
                unfold LinkLayerWakeProgress.arpBurst
                rw [st.neighbours]
                have hj : j < sb.neighbours.val.length := (List.getElem?_eq_some_iff.mp st.entry).1
                have hsum_set : ∀ (l : List Neighbour) (m : Nat) (x : Neighbour) (hm : m < l.length),
                    ((l.set m x).map LinkLayerWakeProgress.arpSlotBurst).sum +
                      LinkLayerWakeProgress.arpSlotBurst (l[m]'hm) =
                    (l.map LinkLayerWakeProgress.arpSlotBurst).sum +
                      LinkLayerWakeProgress.arpSlotBurst x := by
                  intro l; induction l with
                  | nil => intro _ _ hm; simp at hm
                  | cons a tl iht =>
                    intro m x hm
                    cases m with
                    | zero => simp; omega
                    | succ m' =>
                      have hm' : m' < tl.length := Nat.lt_of_succ_lt_succ hm
                      have := iht m' x hm'
                      simp only [List.set_cons_succ, List.map_cons, List.sum_cons, List.getElem_cons_succ]
                      omega
                have hset := hsum_set sb.neighbours.val j
                  (LinkEffect.failedRow rw0 (core.num.U64.saturating_add now0 sb.unreachable_ms)) hj
                have h0 : LinkLayerWakeProgress.arpSlotBurst
                    (LinkEffect.failedRow rw0 (core.num.U64.saturating_add now0 sb.unreachable_ms)) = 0 := rfl
                omega
              have hle : LinkLayerWakeProgress.linkBurst su ≤ LinkLayerWakeProgress.linkBurst sb := by
                unfold LinkLayerWakeProgress.linkBurst; rw [hcore, howed, hdad, hrs]; omega
              exact ih.trans hle
          exact hscan_le hscan4
        have hs4_nd : s4.nd = s3.nd := by rw [hfields4]
        have hs4_now : s4.now = s3.now := by rw [hfields4]
        have hs4_due : s4.due = s3.due := by rw [hfields4]
        have hs4_ow : s4.owed = s3.owed ∧ s4.owed_start = s3.owed_start ∧ s4.owed_len = s3.owed_len := by
          rw [hfields4]; exact ⟨rfl, rfl, rfl⟩
        have hsol4 : SolicitAtInv s4 := by unfold SolicitAtInv; rw [hs4_nd]; exact hsol3
        have hlt_due : s4.now.val < s4.due.val := by
          have : ¬ (s1.now.val ≥ s3.due.val) := fun h => hge_due h
          dsimp only [s1] at this; rw [hs4_now, hs4_due, hs3_now]; omega
        obtain ⟨len', dad', ns', src', rs', nd_ready_len_post⟩ :=
          LinkLayerNdWire.nd_ready_len_spec s4 s4.now inv4.own_len_le
        have hdad' := nd_ready_len_post.dad_run
        have hns' := nd_ready_len_post.ns_run
        have hsrc' := nd_ready_len_post.assigned
        have hrs' := nd_ready_len_post.rs_run
        have hrl' := nd_ready_len_post.len_run
        have hiff0' := nd_ready_len_post.len_zero_iff
        have hlen0 : len'.val = 0 := nd_ready_len_zero_of_lt_due inv4 hsol4 hlt_due len' hrl'
        have hrl_0 : discovery.Link.nd_ready_len lm.mem s4 s4.now = ok 0#usize := by
          rw [hrl']; congr 1; exact UScalar.eq_of_val_eq hlen0
        obtain ⟨hdad_eq, hns_eq, hrs_f⟩ := hiff0'.mp hlen0
        have hadv4 : fictionet_layer_link.Link.advance lm.mem s4 now = ok s4 := by
          rw [advance_spec]
          have hnot : ¬ (callNow now > s4.now) := by intro h; have : s4.now.val < (callNow now).val := h; rw [hs4_now, hs3_now, callNow_val] at this; omega
          simp only [hnot, ↓reduceIte]
        have hready4_eq : s4.owed_len = 0#usize := by rw [hs4_ow.2.2]; exact hreq_eq
        have hwnr_f : ∀ out : Slice U8, discovery.Link.write_nd_ready lm.mem s4 s4.now out = ok (false, s4, out) := by
          intro out
          unfold discovery.Link.write_nd_ready
          rw [hdad', Std.bind_ok]
          have h1 : ¬ (dad' < s4.nd.own_len) := fun h => by have : dad'.val < s4.nd.own_len.val := h; omega
          have h2 : ¬ (ns' < s4.nd.cache.to_slice.len) := fun h => by have : ns'.val < s4.nd.cache.val.length := (by simpa [UScalar.lt_equiv] using h); omega
          rw [ite_eq_right_of_eq_false _ _ (eq_false h1), hns', Std.bind_ok,
            LinkLayerNdCore.cache_len_eq, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false h2),
            hrs', Std.bind_ok, hrs_f]; simp
        have hemit_lt : ∀ out s'' out', lm.layer.emit s4 now out = ok (s'', out') →
            LinkLayerWakeProgress.linkBurst s'' < LinkLayerWakeProgress.linkBurst s := by
          intro out s'' out' hemit
          change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit lm.mem s4 now out = _ at hemit
          unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit at hemit
          rw [hadv4, Std.bind_ok, ite_eq_left hready4_eq,
            hwnr_f out, Std.bind_ok] at hemit
          simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hemit
          have hlt := write_request_burst_lt idx out out' hwanted hidx_lt hemit
          omega
        refine ⟨fun out s'' out' _ hemit => hemit_lt out s'' out' hemit, fun f s'' huns => ?_,
          ⟨by omega, by
          have e : LinkLayerWakeProgress.dadRetryRank s4 = LinkLayerWakeProgress.dadRetryRank s3 := by
            unfold LinkLayerWakeProgress.dadRetryRank; rw [hs4_nd]
          omega⟩⟩
        have hnot_gt0 : ¬ (0#usize > 0#usize) := by intro h; have : (0 : Nat) < 0 := h; omega
        have h60 : MIN_FRAME.val = 60 := by simp [LinkEffect.min_frame_eq]
        change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent lm.mem s4 now f = _ at huns
        unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent at huns
        rw [hadv4, Std.bind_ok, ite_eq_left hready4_eq] at huns
        obtain ⟨lenx, dadx, _, _, _, nd_ready_len_post⟩ :=
          LinkLayerNdWire.nd_ready_len_spec s4 s4.now inv4.own_len_le
        have hdadx := nd_ready_len_post.dad_run
        have hlenx := nd_ready_len_post.len_run
        have hiffx := nd_ready_len_post.len_zero_iff
        have hl0 : lenx.val = 0 := by rw [hrl_0, ok.injEq] at hlenx; rw [← hlenx]; rfl
        have hdx : dadx.val = s4.nd.own_len.val := (Iff.mp hiffx hl0).1
        have hnx : ¬ (dadx < s4.nd.own_len) := by
          intro h; have : dadx.val < s4.nd.own_len.val := h; omega
        rw [hdadx, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hnx)] at huns
        unfold fictionet_layer_link.Link.drop_unsent at huns
        rw [ite_eq_left hready4_eq,
          hrl_0, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hnot_gt0), hreq4, Std.bind_ok] at huns
        have hle_scr : MIN_FRAME ≤ Slice.len (Array.repeat 96#usize 0#u8).to_slice := by
          have size : (Slice.len (Array.repeat 96#usize 0#u8).to_slice).val = 96 := by
            simp [Slice.len, Array.val_to_slice, Array.repeat_val]
          change MIN_FRAME.val ≤ _
          rw [size, h60]; decide
        obtain ⟨s_scr, back, hscr, -⟩ := scratch_slice_ok MIN_FRAME (by omega)
        simp only [uncurry_apply_pair, core.option.Option.is_some, Option.isSome_some,
          ↓reduceIte, lift, Std.bind_ok] at huns
        rw [ite_eq_left_of_eq_true _ _ (eq_true hle_scr), hscr, Std.bind_ok] at huns
        simp only [uncurry_apply_pair] at huns
        obtain ⟨⟨s2', out2'⟩, hem, huns⟩ := bind_ok_elim huns
        simp only [uncurry_apply_pair, ok.injEq] at huns; subst huns
        have hem' : lm.layer.emit s4 now s_scr = ok (s2', out2') := by
          rw [← emit_eq_at_now s4 now (by rw [hs4_now, hs3_now]; exact hnow_le_now1)]; exact hem
        exact Or.inl (hemit_lt s_scr s2' out2' hem')
  · -- Branch B: queued `owed` entry popped
    have hready_lt : 0 < s3.owed_len.val := by
      have : s3.owed_len.val ≠ 0 := fun e => hreq_eq (UScalar.eq_of_val_eq e); omega
    have hidx_lt : s3.owed_start.val < 8 := inv3.owed_start_lt
    obtain ⟨item, hitem, hitemv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s3.owed.to_slice s3.owed_start
        (by simp [Slice.length, Array.val_to_slice, s3.owed.property]; exact hidx_lt))
    obtain ⟨n_len, owed_len_of_post⟩ := LinkLayerNdWire.owed_len_of_spec (lm := lm) item
    have hn_ok := owed_len_of_post.run
    have hn_arp := owed_len_of_post.arp_len
    obtain ⟨hhd_eq, hs'_eq⟩ :=
      run.owed_of settle hdef hreq_eq (mem_owed_ref s3.owed) hitem hn_ok
    cases hhd_eq; subst hs'_eq
    have hring_get : (ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8)[0]? = some item := by
      unfold ringElems
      rw [List.getElem?_map, List.getElem?_range hready_lt, Option.map_some]
      congr 1
      rw [Nat.add_zero, Nat.mod_eq_of_lt hidx_lt,
        LinkStationSend.getD_eq _ _ _ (by rw [s3.owed.property]; exact hidx_lt)]
      simpa [Array.val_to_slice] using hitemv.symm
    have hn_le96 : n_len.val ≤ 96 := by
      cases hitem_case : item with
      | Arp arp =>
        have hn60 : n_len = MIN_FRAME := hn_arp arp hitem_case
        rw [hn60]; simp [LinkEffect.min_frame_eq]
      | Nd out_nd =>
        have hmem_nd : Owed.Nd out_nd ∈ ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8 :=
          List.mem_of_getElem? (by rwa [hitem_case] at hring_get)
        obtain ⟨_, live, -, -, hlive⟩ := inv3.owed_nd_rel
        have hout_mem : out_nd ∈ owedNds (ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8) :=
          List.mem_filterMap.mpr ⟨.Nd out_nd, hmem_nd, rfl⟩
        obtain ⟨sol, -, hrel_nd⟩ := LinkLayerNdCore.list_forall2_mem_left hlive hout_mem
        obtain ⟨target, -, hhdr, -⟩ := hrel_nd.header_source
        exact nd_na_len_le_96 out_nd n_len ⟨_, _, _, target, hhdr⟩ (by rwa [hitem_case] at hn_ok)
    have hemit_lt : ∀ out s'' out', lm.layer.emit s3 now out = ok (s'', out') →
        LinkLayerWakeProgress.linkBurst s'' < LinkLayerWakeProgress.linkBurst s := by
      intro out s'' out' hemit
      change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit lm.mem s3 now out = _ at hemit
      unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit at hemit
      rw [hadv3, Std.bind_ok, ite_eq_right hreq_eq] at hemit
      obtain ⟨item', s_pop, pop_owed_post⟩ :=
        pop_owed_spec s3 0#usize inv3.owed_start_lt inv3.owed_len_le hready_lt
      have hpop := pop_owed_post.run
      have hs_pop_len := pop_owed_post.owed_len_dec
      have hs_pop_eq := pop_owed_post.frame
      have hsplit := pop_owed_post.split
      have hring_pop := pop_owed_post.ring
      rw [hpop, Std.bind_ok] at hemit
      have hs''_pop : s'' = s_pop := by
        cases item' with
        | Arp _ =>
          obtain ⟨_, -, hemit⟩ := bind_ok_elim hemit
          rw [ok.injEq, Prod.mk.injEq] at hemit; exact hemit.1.symm
        | Nd _ =>
          obtain ⟨_, -, hemit⟩ := bind_ok_elim hemit
          obtain ⟨⟨_, _⟩, -, hemit⟩ := bind_ok_elim hemit
          obtain ⟨_, -, hemit⟩ := bind_ok_elim hemit
          rw [ok.injEq, Prod.mk.injEq] at hemit; exact hemit.1.symm
      rw [hs''_pop]
      have hcore_le : LinkLayerWakeProgress.coreWakeRank s_pop ≤ LinkLayerWakeProgress.coreWakeRank s3 := by
        have hnd_eq : s_pop.nd = s3.nd := by rw [hs_pop_eq]
        have hkn_le : LinkLayerWakeProgress.knownNdCount s_pop ≤ LinkLayerWakeProgress.knownNdCount s3 := by
          unfold LinkLayerWakeProgress.knownNdCount
          rw [hring_pop]
          conv_rhs => rw [hsplit]
          simp only [List.countP_append, List.countP_cons]
          omega
        unfold LinkLayerWakeProgress.coreWakeRank
        rw [hnd_eq]; omega
      have hrest_eq : LinkLayerWakeProgress.dadUnsentCount s_pop = LinkLayerWakeProgress.dadUnsentCount s3 ∧
          LinkLayerWakeProgress.rsBurst s_pop = LinkLayerWakeProgress.rsBurst s3 ∧
          LinkLayerWakeProgress.arpBurst s_pop = LinkLayerWakeProgress.arpBurst s3 := by
        unfold LinkLayerWakeProgress.dadUnsentCount LinkLayerWakeProgress.rsBurst LinkLayerWakeProgress.arpBurst
        rw [hs_pop_eq]; exact ⟨rfl, rfl, rfl⟩
      have hlt_s3 : LinkLayerWakeProgress.linkBurst s_pop < LinkLayerWakeProgress.linkBurst s3 := by
        unfold LinkLayerWakeProgress.linkBurst
        rw [hrest_eq.1, hrest_eq.2.1, hrest_eq.2.2, hs_pop_len]; omega
      exact Nat.lt_of_lt_of_le hlt_s3 hb3_le
    refine ⟨fun out s'' out' _ hemit => hemit_lt out s'' out' hemit, fun f s'' huns => ?_,
          ⟨hb3_le, hr3_le⟩⟩
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent lm.mem s3 now f = _ at huns
    unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent at huns
    rw [hadv3, Std.bind_ok, ite_eq_right hreq_eq] at huns
    unfold fictionet_layer_link.Link.drop_unsent at huns
    rw [ite_eq_right hreq_eq, mem_owed_ref, Std.bind_ok] at huns
    dsimp only at huns
    rw [hitem, Std.bind_ok, hn_ok, Std.bind_ok] at huns
    have hle_scr : n_len ≤ Slice.len (Array.repeat 96#usize 0#u8).to_slice := by
      have : (Slice.len (Array.repeat 96#usize 0#u8).to_slice).val = 96 := by
        simp [Slice.len, Array.val_to_slice, Array.repeat_val]
      scalar_tac
    obtain ⟨s_scr, back, hscr, -⟩ := scratch_slice_ok n_len hn_le96
    simp only [lift, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hle_scr)] at huns
    rw [hscr, Std.bind_ok] at huns
    simp only [uncurry_apply_pair] at huns
    obtain ⟨⟨s2', out2'⟩, hem, huns⟩ := bind_ok_elim huns
    simp only [uncurry_apply_pair, ok.injEq] at huns; subst huns
    have hem' : lm.layer.emit s3 now s_scr = ok (s2', out2') := by
      rw [← emit_eq_at_now s3 now (by rw [hs3_now]; exact hnow_le_now1)]; exact hem
    exact Or.inl (hemit_lt s_scr s2' out2' hem')

end LinkLayerTop
