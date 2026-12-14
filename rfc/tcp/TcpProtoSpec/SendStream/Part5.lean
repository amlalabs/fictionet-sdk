import TcpProtoSpec.SendStream.Part4

namespace TcpProtoSpec.SendStream

open TcpProtoSpec
open PrivateHelpers

section Outstanding

namespace PrivateHelpers

theorem sndOctetsInv_of_eventOk {net : Network} {cfg : LocalConfig} {a : Agreed}
    {p : List Event} (hevs : ∀ pe ∈ withPrefix p, EventOk net cfg a pe) :
    SndOctetsInv a p := by
  induction p using List.reverseRecOn with
  | nil =>
    refine ⟨fun _ => ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => Or.inl ⟨rfl, fun _ h => by cases h⟩⟩,
      (fun _ h => by cases h), (fun h => by cases h),
      (fun _ h => by simp [ourFinSeq, txs] at h), (fun _ _ _ h => by cases h), (fun h => by cases h)⟩
  | append_singleton pre ev ih =>
    have hpre_evs : ∀ pe ∈ withPrefix pre, EventOk net cfg a pe := fun pe hpe =>
      hevs pe (by rw [Progress.withPrefix_append]; exact List.mem_append_left _ hpe)
    have hev_ok : EventOk net cfg a (pre, ev) :=
      hevs (pre, ev) (by rw [Progress.withPrefix_append]; exact List.mem_append_right _ List.mem_cons_self)
    obtain ⟨hnone, hiss_eq, hsyn_ps, hfin_nxt, hwnd_le, hsome⟩ := ih hpre_evs
    set st := sndState a pre
    set st' := sndState a (pre ++ [ev])
    have hst'_eq : st' = sndStep a st (pre, ev) := ZeroWindow.sndState_append a pre ev
    have hfin'_eq := ourFinSeq_append pre ev
    have hnoop : ∀ (e0 : Event),
        (∀ t, e0 ≠ .sent t) → (∀ r, e0 ≠ .received r) →
        sndState a (pre ++ [e0]) = st →
        ourFinSeq (pre ++ [e0]) = ourFinSeq pre →
        EventOk net cfg a (pre, e0) →
        SndOctetsInv a (pre ++ [e0]) := by
      intro e0 hns hnr hst_id hfin_id hev0
      have hso_id : sentOctets a (pre ++ [e0]) = sentOctets a pre := by
        rw [sentOctets_snoc]
        cases e0 with
        | sent t => exact False.elim (hns t rfl)
        | received r => exact False.elim (hnr r rfl)
        | _ => rfl
      have hps_id : peerSyn (pre ++ [e0]) = peerSyn pre := by
        unfold peerSyn rxs; rw [List.filterMap_append]
        cases e0 with
        | sent t => exact False.elim (hns t rfl)
        | received r => exact False.elim (hnr r rfl)
        | _ => simp [Event.rx?]
      have hos_id : ourSyns (pre ++ [e0]) = ourSyns pre := by
        unfold ourSyns txs; rw [List.filterMap_append]
        cases e0 with
        | sent t => exact False.elim (hns t rfl)
        | received r => exact False.elim (hnr r rfl)
        | _ => simp [Event.tx?]
      unfold SndOctetsInv; dsimp only
      rw [hst_id, hso_id, hps_id, hfin_id, hos_id]
      refine ⟨fun hni => ?_, hiss_eq, hsyn_ps, hfin_nxt, hwnd_le, hsome⟩
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hnone hni
      refine ⟨a1, a2, a3, a4, a5, fun hend' hpa' => ?_⟩
      have how_or : (∃ t c, e0 = .closed t c) ∨ owedReplies a (pre ++ [e0]) = owedReplies a pre := by
        cases e0 with
        | sent t => exact False.elim (hns t rfl)
        | received r => exact False.elim (hnr r rfl)
        | closed t c => exact Or.inl ⟨t, c, rfl⟩
        | _ => right; rw [owedReplies_snoc]; rfl
      rcases how_or with ⟨t, c, rfl⟩ | how_id
      · rw [ended_snoc] at hend'; simp at hend'
      · have hpa_pre : pendingAbort a pre = false := by
          by_contra hc
          have ⟨_, hcl⟩ := hev0.2.2.2.1 (Bool.eq_true_of_not_eq_false hc)
          dsimp only at hcl
          rw [hcl, ended_snoc] at hend'; simp at hend'
        have ha6 := a6 hev0.2.1 hpa_pre
        have hrc_f : awaitingRstClose pre = false := by
          by_contra hc
          have ⟨t, htx⟩ := hev0.2.2.1 (Bool.eq_true_of_not_eq_false hc)
          exact hns t htx
        rw [how_id]
        rcases ha6 with h1 | ⟨h2, _⟩ | h3
        · exact Or.inl h1
        · rw [hrc_f] at h2; cases h2
        · exact Or.inr (Or.inr h3)
    cases ev with
    | cwndReduced _ | closeRequested _ | pathMtuReduced _ _ | pathMtuConfirmed _ _ | pathProbeRequested _ _ _ | closed _ _ =>
      exact hnoop _ (fun _ h => by cases h) (fun _ h => by cases h) hst'_eq
        (by rw [hfin'_eq]; cases ourFinSeq pre <;> rfl) hev_ok
    | received r =>
      have hfin_id : ourFinSeq (pre ++ [.received r]) = ourFinSeq pre := by
        rw [hfin'_eq]; cases ourFinSeq pre <;> rfl
      have hps_mono : (peerSyn pre).isSome = true → (peerSyn (pre ++ [.received r])).isSome = true := by
        intro h
        unfold peerSyn rxs at h ⊢
        rw [List.filterMap_append, List.find?_append]
        cases h0 : (List.filterMap Event.rx? pre).find? (fun x => x.seg.isSyn && x.d.action == .process) with
        | none => rw [h0] at h; cases h
        | some _ => simp
      have hso_eq := sentOctets_snoc a pre (.received r)
      have hsh_le : sndShiftNow a pre ≤ 14 := sndShift_le pre hpre_evs
      have hpw_le : peerWindow r.seg (sndShiftNow a pre) ≤ 1073725440 :=
        peerWindow_le_of_shift_le r.seg (sndShiftNow a pre) hsh_le
      have hpw0_le : peerWindow r.seg 0 ≤ 1073725440 :=
        peerWindow_le_of_shift_le r.seg 0 (by omega)
      -- Analyze `sndStep` on `.received r`
      by_cases hcond1 : (r.d.action == .process && r.seg.header.flags.ack && st.iss.isSome) = true
      · simp only [sndStep, hcond1, ↓reduceIte] at hst'_eq
        have hiss_some : st.iss.isSome = true := by
          simp only [Bool.and_eq_true] at hcond1; exact hcond1.2
        obtain ⟨iss, hiss⟩ := Option.isSome_iff_exists.mp hiss_some
        obtain ⟨hnxt_le, hheld⟩ := hsome hiss_some
        have hst'_iss : st'.iss = some iss := by rw [hst'_eq, hiss]
        have hst'_nxt : st'.nxt = st.nxt := by rw [hst'_eq]
        have hst'_iss_some : st'.iss.isSome = true := by rw [hst'_iss]; rfl
        have hps_on_ack : (r.d.action == .process && r.seg.header.flags.ack) = true →
            (peerSyn (pre ++ [.received r])).isSome = true := by
          intro hpa
          by_cases hps0 : (peerSyn pre).isSome = true
          · exact hps_mono hps0
          · have hact : r.d.action = .process := by
              simp only [Bool.and_eq_true, beq_iff_eq] at hpa; exact hpa.1
            have hr_syn : r.seg.isSyn = true := isSyn_of_process_of_peerSyn_none hev_ok hps0 hact
            unfold peerSyn rxs
            rw [List.filterMap_append, List.find?_append]
            cases h0 : (List.filterMap Event.rx? pre).find? (fun x => x.seg.isSyn && x.d.action == .process) with
            | some _ => simp
            | none => simp [Event.rx?, hr_syn, hact]
        let ak := r.seg.header.ack
        let adv := lt32 st.una ak && le32 ak st.nxt
        have hst'_una : st'.una = if adv then ak else st.una := by rw [hst'_eq]
        unfold SndOctetsInv
        rw [show sndState a (pre ++ [.received r]) = st' from rfl, hfin_id]
        refine ⟨(fun h => by rw [hst'_iss] at h; cases h), ?_, ?_, ?_, ?_, ?_⟩
        · intro iss' hiss'
          obtain rfl := Option.some.inj (hiss'.symm.trans hst'_iss)
          refine ⟨fun hnsa => ?_, fun hnw => ?_⟩
          · have hnsa0 : st.synAcked = false := by
              rw [hst'_eq] at hnsa; simp only [Bool.or_eq_false_iff] at hnsa; exact hnsa.1
            have huna0 : st.una = iss' := ((hiss_eq iss' hiss).1 hnsa0).1
            have hpos0 : 1 ≤ (st.nxt - st.una).toNat := ((hiss_eq iss' hiss).1 hnsa0).2
            have hnadv : adv = false := by
              rw [hst'_eq] at hnsa; simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hnsa
              rcases hnsa.2 with h1 | h2
              · exfalso; simp [hiss, huna0] at h1
              · exact Bool.and_eq_false_iff.mpr h2
            rw [hst'_una, hst'_nxt, hnadv]; exact ⟨huna0, hpos0⟩
          · have hnw0 : st.wnd = none := by
              rw [hst'_eq] at hnw; dsimp only at hnw; split_ifs at hnw
              exact hnw
            have hnadv : adv = false := by
              by_contra hadv
              have hadv_t : adv = true := Bool.eq_true_of_not_eq_false hadv
              have h1 : (le32 st.una r.seg.header.ack && le32 r.seg.header.ack st.nxt) = true := by
                simp only [adv, ak, Bool.and_eq_true, lt32_iff, le32_iff] at hadv_t ⊢
                exact ⟨hadv_t.1.2, hadv_t.2⟩
              have hsaF : st.synAcked = false := synAcked_false_of_wnd_none a pre hnw0
              have hadv' : (lt32 st.una r.seg.header.ack && le32 r.seg.header.ack st.nxt) = true :=
                hadv_t
              rw [hst'_eq] at hnw; dsimp only at hnw
              simp only [h1, hnw0, hsaF, hadv', Bool.not_false, Bool.true_or,
                Bool.and_true, ↓reduceIte] at hnw
              cases hnw
            rw [hst'_una, hnadv]; exact (hiss_eq iss' hiss).2 hnw0
        · intro _
          exact hps_on_ack (Bool.and_eq_true _ _ |>.mp hcond1).1
        · intro f hf
          exact ⟨hst'_iss_some, hst'_nxt.trans (hfin_nxt f hf).2.1, hps_mono (hfin_nxt f hf).2.2⟩
        · intro w1 w2 w hw
          rw [hst'_eq] at hw; dsimp only at hw; split_ifs at hw
          · simp only [Option.some.injEq, Prod.mk.injEq] at hw; rw [← hw.2.2]; exact hpw_le
          · exact hwnd_le w1 w2 w hw
        · intro _
          by_cases hadv : adv = true
          · have huna_eq : st'.una = ak := by rw [hst'_una, hadv]; rfl
            have hlt_ak : lt32 st.una ak = true := (Bool.and_eq_true _ _ |>.mp hadv).1
            have hle_ak : le32 ak st.nxt = true := (Bool.and_eq_true _ _ |>.mp hadv).2
            have hak_lt := (lt32_iff st.una ak).mp hlt_ak
            have hnxt_split := u32_sub_add_split st.una ak st.nxt
            have hnxt_ak_lt := (le32_iff ak st.nxt).mp hle_ak
            have hnxt_b : (st.nxt - st.una).toNat ≤ 1073725442 := by
              cases h0 : (ourFinSeq pre).isSome <;> simp [h0] at hnxt_le <;> omega
            have hnxt'_le : (st'.nxt - st'.una).toNat < (st.nxt - st.una).toNat := by
              rw [hst'_nxt, huna_eq]; omega
            refine ⟨by omega, fun h hh => ?_⟩
            dsimp only at hso_eq
            rw [hso_eq, show sndState a pre = st from rfl, show sndState a (pre ++ [.received r]) = st' from rfl,
              huna_eq, hlt_ak] at hh
            simp only [↓reduceIte, List.mem_filter, Bool.not_eq_true'] at hh
            obtain ⟨h1, h2, h3, h4⟩ := hheld h hh.1
            have hnot_le : ¬ (ak - h.keepUntil).toNat < 2147483648 := by
              intro hc; have := (le32_iff h.keepUntil ak).mpr hc; rw [hh.2] at this; cases this
            have hlt_ka : (ak - h.keepUntil).toNat < 4294967296 := (ak - h.keepUntil).toBitVec.isLt
            have hlt_ku : (h.keepUntil - ak).toNat < 4294967296 := (h.keepUntil - ak).toBitVec.isLt
            have hsplit_h := u32_sub_add_split st.una h.keepUntil ak
            have hka_gt : (ak - st.una).toNat < (h.keepUntil - st.una).toNat := by
              have hku_lt : (h.keepUntil - st.una).toNat < 2147483648 := by omega
              have hdiff := u32_sub_add_split st.una ak h.keepUntil
              by_contra hle_ku
              have hsub_eq : (ak - h.keepUntil).toNat = (ak - st.una).toNat - (h.keepUntil - st.una).toNat := by omega
              omega
            have hdiff2 := u32_sub_add_split st.una ak h.keepUntil
            have hku_ak : (h.keepUntil - ak).toNat = (h.keepUntil - st.una).toNat - (ak - st.una).toNat := by omega
            rw [hst'_nxt, huna_eq]
            exact ⟨h1, h2, by omega, by omega⟩
          · have hadv_f : adv = false := Bool.eq_false_iff.mpr hadv
            have huna_eq : st'.una = st.una := by rw [hst'_una, hadv_f]; rfl
            have hlt_f : lt32 st.una st'.una = false := by rw [huna_eq]; exact lt32_self st.una
            dsimp only at hso_eq
            rw [hso_eq, show sndState a pre = st from rfl, show sndState a (pre ++ [.received r]) = st' from rfl, hlt_f]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hst'_nxt, huna_eq]
            exact ⟨hnxt_le, hheld⟩
      · simp only [sndStep, hcond1, Bool.false_eq_true, ↓reduceIte] at hst'_eq
        have hso_id : sentOctets a (pre ++ [.received r]) = sentOctets a pre := by
          dsimp only at hso_eq; rw [hso_eq]
          have huna_eq : st'.una = st.una := by
            rw [hst'_eq]; split <;> rfl
          have hlt_f : lt32 st.una st'.una = false := by rw [huna_eq]; exact lt32_self st.una
          simp only [show sndState a pre = st from rfl, show sndState a (pre ++ [.received r]) = st' from rfl,
            hlt_f, Bool.false_eq_true, ↓reduceIte]
        have hst'_iss : st'.iss = st.iss := by rw [hst'_eq]; split <;> rfl
        have hst'_una : st'.una = st.una := by rw [hst'_eq]; split <;> rfl
        have hst'_nxt : st'.nxt = st.nxt := by rw [hst'_eq]; split <;> rfl
        have hst'_sa : st'.synAcked = st.synAcked := by rw [hst'_eq]; split <;> rfl
        have hos_id : ourSyns (pre ++ [.received r]) = ourSyns pre := by
          unfold ourSyns txs; rw [List.filterMap_append]; simp [Event.tx?]
        unfold SndOctetsInv
        dsimp only
        rw [show sndState a (pre ++ [.received r]) = st' from rfl, hso_id, hfin_id, hst'_iss, hst'_una, hst'_nxt, hst'_sa]
        refine ⟨?_, ?_, fun h => hps_mono (hsyn_ps h),
          fun f hf => ⟨(hfin_nxt f hf).1, (hfin_nxt f hf).2.1, hps_mono (hfin_nxt f hf).2.2⟩, ?_, hsome⟩
        · intro hni
          obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hnone hni
          refine ⟨h1, h2, ?_, h4, by rw [hos_id]; exact h5, fun hend' hpa' => ?_⟩
          · rw [hst'_eq]; simp [hni, h3]
          · have hpa_pre : pendingAbort a pre = false := by
              by_contra hc; have ⟨_, hcl⟩ := hev_ok.2.2.2.1 (Bool.eq_true_of_not_eq_false hc); cases hcl
            have hrc_pre : awaitingRstClose pre = false := by
              by_contra hc; have ⟨_, htx⟩ := hev_ok.2.2.1 (Bool.eq_true_of_not_eq_false hc); cases htx
            have hend_step : (r.d.action == .reset || r.d.action == .toListen || r.d.action == .reopen) = false := by
              rw [ended_snoc] at hend'; cases h : (r.d.action == .reset || r.d.action == .toListen || r.d.action == .reopen)
              · rfl
              · simp [h] at hend'
            have how' : owedReplies a (pre ++ [.received r]) =
                match demandedReply a pre r with
                | some rep => if r.d.action == .rstClose then [rep] else
                    queueDemand (owedReplies a pre) rep (r.d.action == .replyAck)
                | none => owedReplies a pre := by
              rw [owedReplies_snoc]; unfold TcpProtoSpec.owedStep; dsimp only
              rw [settleOwed_of_ourSyns_nil r _ h5]; simp [hend_step]; rfl
            rcases h6 hev_ok.2.1 hpa_pre with ⟨hps0, hall_rst⟩ | ⟨hrc0, _⟩ | ⟨rsts, tail, hall_rst, how0⟩
            · by_cases hact : r.d.action = .process
              · have hsyn_r := isSyn_of_process_of_peerSyn_none hev_ok (by rw [hps0]; simp) hact
                have hph0 : phase a pre = .start := by
                  unfold phase established
                  have hps_f : (peerSyn pre).isSome = false := hps0
                  simp [hps_f, h5]
                have hdem : demandedReply a pre r = some .synAck := by
                  unfold demandedReply; rw [hact, hph0]
                have hnr : (r.d.action == .rstClose) = false := by rw [hact]; rfl
                right; right; refine ⟨owedReplies a pre, [], hall_rst, ?_⟩
                rw [how', hdem, hnr]; simp [queueDemand, hact]
              · have hps_same : (peerSyn (pre ++ [.received r])).isSome = false := by
                  unfold peerSyn rxs at hps0 ⊢
                  rw [List.filterMap_append, List.find?_append]
                  cases h0 : (List.filterMap Event.rx? pre).find? (fun x => x.seg.isSyn && x.d.action == .process) with
                  | some _ => rw [h0] at hps0; cases hps0
                  | none =>
                    have hne : (r.d.action == .process) = false := beq_false_of_ne hact
                    simp [Event.rx?, hne]
                have hact_or : r.d.action = .dropSilent ∨ r.d.action = .replyRst := by
                  have hph0 : phase a pre = .start := by unfold phase established; simp [hps0, h5]
                  have hro := hev_ok.2.2.2.2.2.2
                  have h1 := hro.2.2.2.2.2.2.2.1
                  by_cases hd : (discardsSyn r.arrival || (r.seg.header.flags.syn && net.localGroup)) = true
                  · simp only [hd, ↓reduceIte] at h1; exact Or.inl h1
                  · simp only [hd, Bool.false_eq_true, ↓reduceIte] at h1
                    unfold ActionOk at h1
                    rw [hph0] at h1
                    simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h1
                    split_ifs at h1
                    · exact Or.inl h1
                    · exact Or.inr h1
                    · exact Or.inl h1
                    · rcases h1 with hp | ⟨_, hrr⟩
                      · exact False.elim (hact hp)
                      · exact Or.inr hrr
                    · exact Or.inl h1
                left; refine ⟨hps_same, fun q hq => ?_⟩
                rcases hact_or with hds | hrr
                · have hdem : demandedReply a pre r = none := by unfold demandedReply; rw [hds]
                  rw [how', hdem] at hq
                  exact hall_rst q hq
                · have hdem : demandedReply a pre r = some (.rst r.seg) := by unfold demandedReply; rw [hrr]
                  have hnr : (r.d.action == .rstClose) = false := by rw [hrr]; rfl
                  rw [how', hdem, hnr] at hq
                  simp only [Bool.false_eq_true, ↓reduceIte, mem_queueDemand] at hq
                  rcases hq with hq0 | rfl
                  · exact hall_rst q hq0
                  · exact ⟨r.seg, rfl⟩
            · rw [hrc_pre] at hrc0; cases hrc0
            · rw [how', how0]
              cases hdem : demandedReply a pre r with
              | none => right; right; exact ⟨rsts, tail, hall_rst, rfl⟩
              | some rep =>
                by_cases hrc : (r.d.action == .rstClose) = true
                · right; left
                  have hrc_eq : r.d.action = .rstClose := beq_iff_eq.mp hrc
                  have hrep_eq : rep = .rst r.seg := by
                    unfold demandedReply at hdem; rw [hrc_eq] at hdem; exact (Option.some.inj hdem).symm
                  refine ⟨?_, r.seg, by simp [hrc, hrep_eq]⟩
                  unfold awaitingRstClose lastRxTx
                  rw [List.filter_append]
                  simp [hrc_eq]
                · obtain ⟨extra, append⟩ := queueDemand_append (rsts ++ .synAck :: tail) rep
                      (r.d.action == .replyAck)
                  right; right; exact ⟨rsts, tail ++ extra, hall_rst, by simp [hrc, append, List.append_assoc]⟩
        · intro iss hiss
          refine ⟨(hiss_eq iss hiss).1, fun hnw => (hiss_eq iss hiss).2 ?_⟩
          rw [hst'_eq] at hnw; split at hnw
          · cases hnw
          · exact hnw
        · intro w1 w2 w hw
          rw [hst'_eq] at hw; split at hw
          · simp only [Option.some.injEq, Prod.mk.injEq] at hw; rw [← hw.2.2]; exact hpw0_le
          · exact hwnd_le w1 w2 w hw
    | sent t =>
      exact sndOctetsInv_step_sent t hev_ok (ih hpre_evs)

end PrivateHelpers
open PrivateHelpers

/-- The outstanding sequence space fits the largest scaled peer window,
with one sequence position for an initial SYN or a probe and one for FIN. -/
theorem sndFlight_le_window_max_of_eventOk {net : Network} {cfg : LocalConfig} {a : Agreed}
    {p : List Event} (events : ∀ pe ∈ withPrefix p, EventOk net cfg a pe)
    (selected : (sndState a p).iss.isSome = true) :
    ((sndState a p).nxt - (sndState a p).una).toNat ≤
      1073725441 + (if (ourFinSeq p).isSome then 1 else 0) :=
  ((sndOctetsInv_of_eventOk events).2.2.2.2.2 selected).1

theorem sndFlight_lt_half_of_eventOk {net : Network} {cfg : LocalConfig} {a : Agreed}
    {p : List Event} (events : ∀ pe ∈ withPrefix p, EventOk net cfg a pe)
    (selected : (sndState a p).iss.isSome = true) :
    ((sndState a p).nxt - (sndState a p).una).toNat < 2147483648 := by
  have bound := sndFlight_le_window_max_of_eventOk events selected
  split_ifs at bound <;> omega

/-- Before the first peer SYN, the local SYN occupies a positive flight
strictly within one serial half-space. -/
theorem synSentFlight_of_eventOk {net : Network} {cfg : LocalConfig} {a : Agreed} {p : List Event}
    (events : ∀ pe ∈ withPrefix p, EventOk net cfg a pe) (phaseRead : phase a p = .synSent) :
    ∃ iss, (sndState a p).iss = some iss ∧ (sndState a p).una = iss ∧
      0 < ((sndState a p).nxt - iss).toNat ∧ ((sndState a p).nxt - iss).toNat < 2 ^ 31 := by
  obtain ⟨beforeIss, afterIss, ackedPeer, _⟩ := sndOctetsInv_of_eventOk events
  cases selected : (sndState a p).iss with
  | none =>
    obtain ⟨_, _, _, _, noSyns, _⟩ := beforeIss selected
    unfold phase at phaseRead
    rw [noSyns] at phaseRead
    split at phaseRead <;> try contradiction
    split at phaseRead <;> contradiction
  | some iss =>
    cases acked : (sndState a p).synAcked with
    | true =>
      have establishedNow : established a p = true := by
        simp [established, ackedPeer acked, acked]
      rw [phase_synchronized_of_established establishedNow] at phaseRead
      contradiction
    | false =>
      obtain ⟨una, lower⟩ := ((afterIss iss selected).1 acked)
      have upper := sndFlight_lt_half_of_eventOk events (by simp [selected])
      rw [una] at lower upper
      exact ⟨iss, rfl, una, lower, upper⟩

/-- A FIN can be recorded only after the peer's SYN. -/
theorem ourFinSeq_none_of_peerSyn_none {net : Network} {cfg : LocalConfig} {a : Agreed}
    {p : List Event} (events : ∀ pe ∈ withPrefix p, EventOk net cfg a pe)
    (noPeer : (peerSyn p).isSome = false) : ourFinSeq p = none := by
  cases fin : ourFinSeq p with
  | none => rfl
  | some n =>
    have peer := ((sndOctetsInv_of_eventOk events).2.2.2.1 n fin).2.2
    rw [noPeer] at peer
    cases peer

/-- Before ISS is chosen, no send window is set. -/
theorem wnd_none_of_iss_none {net : Network} {cfg : LocalConfig} {a : Agreed}
    {p : List Event} (events : ∀ pe ∈ withPrefix p, EventOk net cfg a pe)
    (h : (sndState a p).iss = none) : (sndState a p).wnd = none :=
  ((sndOctetsInv_of_eventOk events).1 h).2.2.1

/-- Before this side sends a SYN, its reply queue contains only resets,
or resets followed by the pending first SYN,ACK. -/
theorem owedReplies_of_iss_none {net : Network} {cfg : LocalConfig} {a : Agreed} {p : List Event}
    (events : ∀ pe ∈ withPrefix p, EventOk net cfg a pe)
    (iss : (sndState a p).iss = none) (live : ended p = false)
    (settled : awaitingRstClose p = false) (noAbort : pendingAbort a p = false) :
    ((peerSyn p).isSome = false ∧ ∀ q ∈ owedReplies a p, ∃ o, q = .rst o) ∨
    ∃ rsts tail, (∀ q ∈ rsts, ∃ o, q = .rst o) ∧ owedReplies a p = rsts ++ .synAck :: tail := by
  obtain ⟨_, _, _, _, _, owed⟩ := (sndOctetsInv_of_eventOk events).1 iss
  rcases owed live noAbort with resets | ⟨waiting, _⟩ | synAck
  · exact Or.inl resets
  · rw [settled] at waiting
    cases waiting
  · exact Or.inr synAck

/-- Before ISS is chosen, the retransmission queue is empty. -/
theorem sentOctets_nil_of_iss_none {net : Network} {cfg : LocalConfig} {a : Agreed}
    {p : List Event} (events : ∀ pe ∈ withPrefix p, EventOk net cfg a pe)
    (h : (sndState a p).iss = none) : sentOctets a p = [] :=
  ((sndOctetsInv_of_eventOk events).1 h).1

/-- Every retained octet's `keepUntil` lies 1 to 65535 past its own sequence
number, and 1 to SND.NXT - SND.UNA past SND.UNA. -/
theorem sentOctets_held_of_eventOk {net : Network} {cfg : LocalConfig} {a : Agreed}
    {p : List Event} (events : ∀ pe ∈ withPrefix p, EventOk net cfg a pe)
    (selected : (sndState a p).iss.isSome = true) :
    ∀ h ∈ sentOctets a p,
      1 ≤ (h.keepUntil - h.seq).toNat ∧ (h.keepUntil - h.seq).toNat ≤ 65535 ∧
      1 ≤ (h.keepUntil - (sndState a p).una).toNat ∧
      (h.keepUntil - (sndState a p).una).toNat ≤ ((sndState a p).nxt - (sndState a p).una).toNat :=
  ((sndOctetsInv_of_eventOk events).2.2.2.2.2 selected).2

end Outstanding

end TcpProtoSpec.SendStream
