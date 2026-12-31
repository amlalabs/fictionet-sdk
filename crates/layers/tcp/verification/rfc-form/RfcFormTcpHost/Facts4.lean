import RfcFormTcpHost.Facts3

open Machines

namespace TcpProtoSpec

variable {Message : Type}

namespace HostForm

open Lookup
open PrivateHelpers

section Facts

variable {Secret : Type} {cfgOf : Secret → HostForm.NamedConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig}

/-- Upgrade `Inc.Ok` for all incarnations of record `nm` across a reincarnating
step `init ++ [c] ↦ init ++ [c', d]` where `d.own = []` and no new `.received`
event of `c'` is a silent TIME-WAIT `<SYN>` drop (`hnot_drop`). -/
theorem recReads_reincarnate_ok_sub {cfgOf : Secret → LocalConfig} {log suf : List (HostEv Message)}
    {cs cs' : Nat → List (Inc Message)} {nm : Nat}
    {init : List (Inc Message)} {c c' d : Inc Message} {tail : List (Ev Message)}
    {s_old : Nat → List (Option Bool)}
    (hcs : cs nm = init ++ [c]) (hcs' : cs' nm = init ++ [c', d])
    (hd_own : d.own = [])
    (hflat : (subLog nm log).map Tagged.ev = ((cs nm).map fun u => u.own).flatten)
    (hcar : c'.carried = c.carried) (hag : c'.agreed = c.agreed)
    (hpair : c'.pair = c.pair) (hstart : c'.start = c.start)
    (hown : c'.own = c.own ++ tail)
    (hok_old : ∀ u ∈ cs nm, u.Ok cfgOf secret tolPpm cfg (hostStaleOffer log cs nm u) (hostHandedOff log cs nm u))
    (hok_c' : c'.Ok cfgOf secret tolPpm cfg s_old (hostHandedOff log cs nm c))
    (hok_d : d.Ok cfgOf secret tolPpm cfg)
    (hcomp : ∀ i twNm x t, log[i]? = some (.conn twNm x) →
      x.ev = .entry (.wire (.closed t .handOff)) → i + 1 < log.length)
    (hno_ho : ∀ m x t, HostEv.conn m x ∈ suf → x.ev ≠ .entry (.wire (.closed t .handOff)))
    (htw_cur : ∀ i twNm x t, i + 1 < log.length → log[i]? = some (.conn twNm x) →
      x.ev = .entry (.wire (.closed t .handOff)) →
      (current (cs' twNm) (subLog twNm (log.take i)).length).map
        (fun p => (p.1.pair, p.1.agreed, entries p.2)) =
      (current (cs twNm) (subLog twNm (log.take i)).length).map
        (fun p => (p.1.pair, p.1.agreed, entries p.2)))
    (hrec : ∀ hIdx, hIdx < log.length → ∀ m ∈ names (log.take hIdx),
      (recordAt cs' (log.take hIdx) m).listening = (recordAt cs (log.take hIdx) m).listening ∧
      tsForNewAt cs' (log.take hIdx) m = tsForNewAt cs (log.take hIdx) m)
    (hnot_drop : ∀ i r m, (entries c.log).length ≤ i → (entries c'.log)[i]? = some (.received r m) →
      isTwSynDrop c'.agreed (proj ((entries c'.log).take i)) r = false) :
    ∀ u ∈ cs' nm, u.Ok cfgOf secret tolPpm cfg (hostStaleOffer (log ++ suf) cs' nm u) (hostHandedOff (log ++ suf) cs' nm u) := by
  have hno_init : ∀ j twNm x t y, log.length ≤ j →
      (log ++ suf)[j]? = some (.conn twNm x) → x.ev = .entry (.wire (.closed t .handOff)) →
      (log ++ suf)[j + 1]? = some (.conn nm y) →
      init.foldl (fun a d => a + d.own.length) 0 ≤ (subLog nm ((log ++ suf).take (j + 1))).length := by
    intro j twNm x t _ hj hi hx _
    exfalso; rw [List.getElem?_append_right hj] at hi; exact hno_ho twNm x t (List.mem_of_getElem? hi) hx
  have hrec_l : ∀ hIdx, hIdx < log.length → ∀ m ∈ names (log.take hIdx),
      (recordAt cs' (log.take hIdx) m).listening = (recordAt cs (log.take hIdx) m).listening :=
    fun hIdx hlt m hm => (hrec hIdx hlt m hm).1
  have hlen_sub : (subLog nm log).length = (init ++ [c]).foldl (fun a u => a + u.own.length) 0 := by
    rw [foldl_own_length_eq, Nat.zero_add, ← hcs]
    simpa using congrArg List.length hflat
  have hsum : (init ++ [c]).foldl (fun a u => a + u.own.length) 0 =
      init.foldl (fun a u => a + u.own.length) 0 + c.own.length := by
    rw [List.foldl_append]; simp
  intro u hu
  rw [hcs'] at hu
  have hu_mem := hu
  rcases List.mem_append.mp hu with hu_init | hu_tail
  · have hok_u := hok_old u (by rw [hcs]; exact List.mem_append_left _ hu_init)
    obtain ⟨net, hnet, hev, htr⟩ := hok_u
    have hts_u : TimestampOfferOkWith (hostStaleOffer (log ++ suf) cs' nm u) u.agreed (entries u.log) u.start.isReopened := by
      refine ⟨htr.timestampOfferOk.1, fun i x m hget hcond => ?_⟩
      have h2 := htr.timestampOfferOk.2 i x m hget hcond
      by_cases hdrop : isTwSynDrop u.agreed (proj ((entries u.log).take i)) x = true
      · simp only [hdrop, ↓reduceIte] at h2 ⊢
        have hst_ne : hostStaleOffer (log ++ suf) cs' nm u i ≠ [] := by
          unfold hostStaleOffer
          rw [hcs']
          intro hemp
          obtain ⟨p0, hp0⟩ := List.exists_mem_of_ne_nil _ (incPriorLens_ne_nil_of_mem hu_mem)
          exact absurd (List.mem_map_of_mem (f := fun p => hostOfferAtOffset (log ++ suf) cs' nm p u i) hp0)
            (by rw [hemp]; simp)
        cases hst' : hostStaleOffer (log ++ suf) cs' nm u i with
        | nil => exact absurd hst' hst_ne
        | cons _ _ =>
          intro o ho
          have ho' : o ∈ hostStaleOffer (log ++ suf) cs' nm u i := by rw [hst']; exact ho
          unfold hostStaleOffer at ho'
          rw [hcs', show init ++ [c', d] = (init ++ [c']) ++ [d] by simp,
            incPriorLens_append_singleton, List.mem_map] at ho'
          obtain ⟨prior, hpr, rfl⟩ := ho'
          rcases List.mem_append.mp hpr with hpr_mid | hpr_d
          · rw [incPriorLens_append_singleton] at hpr_mid
            rcases List.mem_append.mp hpr_mid with hpr_init | hpr_c'
            · have ho_eq : hostOfferAtOffset (log ++ suf) cs' nm prior u i =
                  hostOfferAtOffset log cs nm prior u i := by
                refine hostOfferAtOffset_append_congr (fun ownEvIdx _ hev => ?_) hrec
                have hown_lt := (evIdxOfEntry_spec u.own _ ownEvIdx hev).1
                have hlt_init := incPriorLens_mem_lt_total hpr_init hown_lt
                rw [hlen_sub, hsum]; omega
              rw [ho_eq]
              have hpr_old : prior ∈ incPriorLens (cs nm) u := by
                rw [hcs, incPriorLens_append_singleton]; exact List.mem_append_left _ hpr_init
              have hst_old_ne : hostStaleOffer log cs nm u i ≠ [] := by
                unfold hostStaleOffer
                intro hemp
                exact absurd (List.mem_map_of_mem (f := fun p => hostOfferAtOffset log cs nm p u i) hpr_old)
                  (by rw [hemp]; simp)
              cases hst_old : hostStaleOffer log cs nm u i with
              | nil => exact absurd hst_old hst_old_ne
              | cons _ _ =>
                rw [hst_old] at h2
                exact h2 _ (hst_old ▸ List.mem_map_of_mem hpr_old)
            · split at hpr_c'
              · rename_i heq_uc
                simp only [List.mem_singleton] at hpr_c'
                subst heq_uc; subst hpr_c'
                have hent_eq : entries u.log = entries c.log ++ entries tail := by
                  unfold Conn.log; rw [hcar, hown, ← List.append_assoc, HostCalls.Uniq.entries_append]
                by_cases hi_lt : i < (entries c.log).length
                · have ho_eq : hostOfferAtOffset (log ++ suf) cs' nm
                      (init.foldl (fun a x => a + x.own.length) 0) u i =
                      hostOfferAtOffset log cs nm (init.foldl (fun a x => a + x.own.length) 0) c i := by
                    refine hostOfferAtOffset_extendLast_eq_old hcar hpair hown hi_lt (fun ownEvIdx _ hev => ?_) hrec
                    have hown_lt := (evIdxOfEntry_spec c.own _ ownEvIdx hev).1
                    rw [hlen_sub, hsum]; omega
                  rw [ho_eq]
                  obtain ⟨_, _, _, htr_c⟩ := hok_old c (by rw [hcs]; exact List.mem_append_right _ (by simp))
                  have hget_c : (entries c.log)[i]? = some (.received x m) := by
                    rwa [hent_eq, List.getElem?_append_left hi_lt] at hget
                  have htake_c : (entries u.log).take i = (entries c.log).take i := by
                    rw [hent_eq, List.take_append_of_le_length (Nat.le_of_lt hi_lt)]
                  have hdrop_c : isTwSynDrop c.agreed (proj ((entries c.log).take i)) x = true := by
                    rwa [← hag, ← htake_c]
                  have h2c := htr_c.timestampOfferOk.2 i x m hget_c (by
                    simpa [hag, htake_c, hstart] using hcond)
                  simp only [hdrop_c, ↓reduceIte] at h2c
                  have hpr_c : init.foldl (fun a x => a + x.own.length) 0 ∈ incPriorLens (cs nm) c := by
                    rw [hcs, incPriorLens_append_singleton]; simp
                  have hst_c_ne : hostStaleOffer log cs nm c i ≠ [] := by
                    unfold hostStaleOffer
                    intro hemp
                    exact absurd (List.mem_map_of_mem (f := fun p => hostOfferAtOffset log cs nm p c i) hpr_c)
                      (by rw [hemp]; simp)
                  cases hst_c : hostStaleOffer log cs nm c i with
                  | nil => exact absurd hst_c hst_c_ne
                  | cons _ _ =>
                    rw [hst_c] at h2c
                    simpa [hag, htake_c, hstart] using h2c _ (hst_c ▸ List.mem_map_of_mem hpr_c)
                · exact absurd hdrop (by rw [hnot_drop i x m (Nat.le_of_not_lt hi_lt) hget]; decide)
              · cases hpr_c'
          · split at hpr_d
            · rename_i heq_ud
              simp only [List.mem_singleton] at hpr_d
              subst heq_ud; subst hpr_d
              rw [hostOfferAtOffset_of_own_nil hd_own]
              have hst_old_ne : hostStaleOffer log cs nm u i ≠ [] := by
                unfold hostStaleOffer
                rw [hcs]
                intro hemp
                obtain ⟨p0, hp0⟩ := List.exists_mem_of_ne_nil _
                  (incPriorLens_ne_nil_of_mem (List.mem_append_left _ hu_init))
                exact absurd (List.mem_map_of_mem (f := fun p => hostOfferAtOffset log cs nm p u i) hp0)
                  (by rw [hemp]; simp)
              cases hst_old : hostStaleOffer log cs nm u i with
              | nil => exact absurd hst_old hst_old_ne
              | cons o₀ _ =>
                have ho_old : o₀ ∈ hostStaleOffer log cs nm u i := by rw [hst_old]; exact List.mem_cons_self
                unfold hostStaleOffer at ho_old
                obtain ⟨p0, _, ho_eq⟩ := List.mem_map.mp ho_old
                rw [hostOfferAtOffset_of_own_nil hd_own] at ho_eq
                subst ho_eq
                rw [hst_old] at h2
                exact h2 none List.mem_cons_self
            · cases hpr_d
      · simpa [hdrop] using h2
    have hok_c'_full : c'.Ok cfgOf secret tolPpm cfg s_old (hostHandedOff (log ++ suf) cs' nm c') :=
      incOk_replace_handedOff_extendLast (tail' := [d]) hcs hcs'
        (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hd_own)
        hflat hcar hag hpair hown hok_old hok_c' hcomp hno_init htw_cur hrec_l
    have hisn_u : IsnClockDrivenOkWith (hostHandedOff (log ++ suf) cs' nm u) (u.own.any Ev.isRebuilt) net
        (cfgOf secret)
        u.agreed (entries u.log) u.start.isReopened := by
      intro hf
      by_cases heq_uc' : u = c'
      · subst heq_uc'
        obtain ⟨net', hnet', -, htr'⟩ := hok_c'_full
        rw [hnet] at hnet'; obtain rfl := Option.some.inj hnet'
        exact htr'.isnClockDrivenOk hf
      · by_cases heq_ud : u = d
        · subst heq_ud
          have h_old_nil : hostHandedOff log cs nm u = false := hostHandedOff_of_own_nil hd_own
          exact htr.isnClockDrivenOk h_old_nil
        · have hold_false : hostHandedOff log cs nm u = false := by
            cases hh : hostHandedOff log cs nm u
            · rfl
            · exfalso
              obtain ⟨_, hall⟩ := hostHandedOff_eq_true_iff.mp hh
              have hpr_ne : incPriorLens (cs' nm) u ≠ [] :=
                incPriorLens_ne_nil_of_mem (by rw [hcs']; exact hu_mem)
              have hf' : ¬ (incPriorLens (cs' nm) u ≠ [] ∧
                  ∀ prior ∈ incPriorLens (cs' nm) u, hostHandedOffAtOffset (log ++ suf) cs' nm prior u = true) :=
                fun h => by rw [hostHandedOff_eq_true_iff.mpr h] at hf; cases hf
              have hex : ∃ prior ∈ incPriorLens (cs' nm) u,
                  hostHandedOffAtOffset (log ++ suf) cs' nm prior u = false := by
                by_contra hno; push Not at hno
                exact hf' ⟨hpr_ne, fun p hp => Bool.eq_true_of_not_eq_false (hno p hp)⟩
              obtain ⟨prior, hpr, hp_f⟩ := hex
              rw [hcs', show init ++ [c', d] = (init ++ [c']) ++ [d] by simp,
                incPriorLens_append_singleton] at hpr
              simp only [heq_ud, ↓reduceIte, List.append_nil, incPriorLens_append_singleton,
                heq_uc'] at hpr
              have h_eq := hostHandedOffAtOffset_init_congr (tail₁ := [c]) (tail₂ := [c', d])
                hcs hcs' hpr (handoff_init_recipient_in_prefix hcomp hno_init) htw_cur hrec_l
              rw [h_eq] at hp_f
              have hpr_old : prior ∈ incPriorLens (cs nm) u := by
                rw [hcs, incPriorLens_append_singleton]; exact List.mem_append_left _ hpr
              exact absurd (hall prior hpr_old) (by rw [hp_f]; simp)
          exact htr.isnClockDrivenOk hold_false
    exact ⟨net, hnet, hev, (htr.replace_timestampOfferOk hts_u).replace_isnClockDrivenOk hisn_u⟩
  · rcases List.mem_cons.mp hu_tail with rfl | hu_tail'
    · have hok_c'_ho := incOk_replace_handedOff_extendLast (tail' := [d]) hcs hcs'
        (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hd_own)
        hflat hcar hag hpair hown hok_old hok_c' hcomp hno_init htw_cur hrec_l
      obtain ⟨net0, hnet0, hev0, htr0⟩ := hok_c'_ho
      refine ⟨net0, hnet0, hev0, htr0.replace_timestampOfferOk ?_⟩
      refine ⟨htr0.timestampOfferOk.1, fun i x m hget hcond => ?_⟩
      by_cases hdrop : isTwSynDrop u.agreed (proj ((entries u.log).take i)) x = true
      · simp only [hdrop, ↓reduceIte]
        have hent_eq : entries u.log = entries c.log ++ entries tail := by
          unfold Conn.log; rw [hcar, hown, ← List.append_assoc, HostCalls.Uniq.entries_append]
        by_cases hi_lt : i < (entries c.log).length
        · have hst_ne : hostStaleOffer (log ++ suf) cs' nm u i ≠ [] := by
            unfold hostStaleOffer
            rw [hcs']
            intro hemp
            obtain ⟨p0, hp0⟩ := List.exists_mem_of_ne_nil _ (incPriorLens_ne_nil_of_mem hu_mem)
            exact absurd (List.mem_map_of_mem (f := fun p => hostOfferAtOffset (log ++ suf) cs' nm p u i) hp0)
              (by rw [hemp]; simp)
          cases hst' : hostStaleOffer (log ++ suf) cs' nm u i with
          | nil => exact absurd hst' hst_ne
          | cons _ _ =>
            intro o ho
            have ho' : o ∈ hostStaleOffer (log ++ suf) cs' nm u i := by rw [hst']; exact ho
            unfold hostStaleOffer at ho'
            rw [hcs', show init ++ [u, d] = (init ++ [u]) ++ [d] by simp,
              incPriorLens_append_singleton, List.mem_map] at ho'
            obtain ⟨prior, hpr, rfl⟩ := ho'
            rcases List.mem_append.mp hpr with hpr_mid | hpr_d
            · rw [incPriorLens_append_singleton] at hpr_mid
              rcases List.mem_append.mp hpr_mid with hpr_init | hpr_c'
              · have hu_in : u ∈ init := mem_incPriorLens_init_mem hpr_init
                obtain ⟨_, _, _, htr_u⟩ := hok_old u (by rw [hcs]; exact List.mem_append_left _ hu_in)
                have h2u := htr_u.timestampOfferOk.2 i x m hget hcond
                simp only [hdrop, ↓reduceIte] at h2u
                have ho_eq : hostOfferAtOffset (log ++ suf) cs' nm prior u i =
                    hostOfferAtOffset log cs nm prior u i := by
                  refine hostOfferAtOffset_append_congr (fun ownEvIdx _ hev => ?_) hrec
                  have hown_lt := (evIdxOfEntry_spec u.own _ ownEvIdx hev).1
                  have hlt_init := incPriorLens_mem_lt_total hpr_init hown_lt
                  rw [hlen_sub, hsum]; omega
                rw [ho_eq]
                have hpr_old : prior ∈ incPriorLens (cs nm) u := by
                  rw [hcs, incPriorLens_append_singleton]; exact List.mem_append_left _ hpr_init
                have hst_old_ne : hostStaleOffer log cs nm u i ≠ [] := by
                  unfold hostStaleOffer
                  intro hemp
                  exact absurd (List.mem_map_of_mem (f := fun p => hostOfferAtOffset log cs nm p u i) hpr_old)
                    (by rw [hemp]; simp)
                cases hst_old : hostStaleOffer log cs nm u i with
                | nil => exact absurd hst_old hst_old_ne
                | cons _ _ =>
                  rw [hst_old] at h2u
                  exact h2u _ (hst_old ▸ List.mem_map_of_mem hpr_old)
              · split at hpr_c'
                · simp only [List.mem_singleton] at hpr_c'
                  subst hpr_c'
                  have ho_eq : hostOfferAtOffset (log ++ suf) cs' nm
                      (init.foldl (fun a x => a + x.own.length) 0) u i =
                      hostOfferAtOffset log cs nm (init.foldl (fun a x => a + x.own.length) 0) c i := by
                    refine hostOfferAtOffset_extendLast_eq_old hcar hpair hown hi_lt (fun ownEvIdx _ hev => ?_) hrec
                    have hown_lt := (evIdxOfEntry_spec c.own _ ownEvIdx hev).1
                    rw [hlen_sub, hsum]; omega
                  rw [ho_eq]
                  obtain ⟨_, _, _, htr_c⟩ := hok_old c (by rw [hcs]; exact List.mem_append_right _ (by simp))
                  have hget_c : (entries c.log)[i]? = some (.received x m) := by
                    rwa [hent_eq, List.getElem?_append_left hi_lt] at hget
                  have htake_c : (entries u.log).take i = (entries c.log).take i := by
                    rw [hent_eq, List.take_append_of_le_length (Nat.le_of_lt hi_lt)]
                  have hdrop_c : isTwSynDrop c.agreed (proj ((entries c.log).take i)) x = true := by
                    rwa [← hag, ← htake_c]
                  have h2c := htr_c.timestampOfferOk.2 i x m hget_c (by
                    simpa [hag, htake_c, hstart] using hcond)
                  simp only [hdrop_c, ↓reduceIte] at h2c
                  have hpr_c : init.foldl (fun a x => a + x.own.length) 0 ∈ incPriorLens (cs nm) c := by
                    rw [hcs, incPriorLens_append_singleton]; simp
                  have hst_c_ne : hostStaleOffer log cs nm c i ≠ [] := by
                    unfold hostStaleOffer
                    intro hemp
                    exact absurd (List.mem_map_of_mem (f := fun p => hostOfferAtOffset log cs nm p c i) hpr_c)
                      (by rw [hemp]; simp)
                  cases hst_c : hostStaleOffer log cs nm c i with
                  | nil => exact absurd hst_c hst_c_ne
                  | cons _ _ =>
                    rw [hst_c] at h2c
                    simpa [hag, htake_c, hstart] using h2c _ (hst_c ▸ List.mem_map_of_mem hpr_c)
                · cases hpr_c'
            · split at hpr_d
              · rename_i heq_ud
                simp only [List.mem_singleton] at hpr_d
                subst hpr_d
                have hu_nil : u.own = [] := by rw [heq_ud, hd_own]
                rw [hostOfferAtOffset_of_own_nil hu_nil]
                have hc_nil : c.own = [] := by
                  have := congrArg List.length hown
                  rw [hu_nil] at this
                  simp only [List.length_nil, List.length_append] at this
                  exact List.eq_nil_of_length_eq_zero (by omega)
                obtain ⟨_, _, _, htr_c⟩ := hok_old c (by rw [hcs]; exact List.mem_append_right _ (by simp))
                have hget_c : (entries c.log)[i]? = some (.received x m) := by
                  rwa [hent_eq, List.getElem?_append_left hi_lt] at hget
                have htake_c : (entries u.log).take i = (entries c.log).take i := by
                  rw [hent_eq, List.take_append_of_le_length (Nat.le_of_lt hi_lt)]
                have hdrop_c : isTwSynDrop c.agreed (proj ((entries c.log).take i)) x = true := by
                  rwa [← hag, ← htake_c]
                have h2c := htr_c.timestampOfferOk.2 i x m hget_c (by
                  simpa [hag, htake_c, hstart] using hcond)
                simp only [hdrop_c, ↓reduceIte] at h2c
                have hpr_c : init.foldl (fun a x => a + x.own.length) 0 ∈ incPriorLens (cs nm) c := by
                  rw [hcs, incPriorLens_append_singleton]; simp
                have hst_c_ne : hostStaleOffer log cs nm c i ≠ [] := by
                  unfold hostStaleOffer
                  intro hemp
                  exact absurd (List.mem_map_of_mem (f := fun p => hostOfferAtOffset log cs nm p c i) hpr_c)
                    (by rw [hemp]; simp)
                cases hst_c : hostStaleOffer log cs nm c i with
                | nil => exact absurd hst_c hst_c_ne
                | cons o₀ _ =>
                  have ho_old : o₀ ∈ hostStaleOffer log cs nm c i := by rw [hst_c]; exact List.mem_cons_self
                  unfold hostStaleOffer at ho_old
                  obtain ⟨p0, _, ho_eq⟩ := List.mem_map.mp ho_old
                  rw [hostOfferAtOffset_of_own_nil hc_nil] at ho_eq
                  subst ho_eq
                  rw [hst_c] at h2c
                  simpa [hag, htake_c, hstart] using h2c none List.mem_cons_self
              · cases hpr_d
        · exact absurd hdrop (by rw [hnot_drop i x m (Nat.le_of_not_lt hi_lt) hget]; decide)
      · have h0 := htr0.timestampOfferOk.2 i x m hget hcond
        simpa [hdrop] using h0
    · obtain rfl := List.mem_singleton.mp hu_tail'
      obtain ⟨net1, hnet1, hev1, htr1⟩ := hok_d
      refine ⟨net1, hnet1, hev1, ((EndpointTraceUntimed.iff_of_all_none (s := hostStaleOffer (log ++ suf) cs' nm u) ?_).mpr
        ((EndpointTraceUntimed.iff_of_all_none (s := fun _ => []) (fun _ _ _ _ _ _ h => by cases h)).mp htr1)).replace_isnClockDrivenOk
        (fun _ => htr1.isnClockDrivenOk rfl)⟩
      intro i x m hget _ o ho
      unfold hostStaleOffer at ho
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp ho
      exact hostOfferAtOffset_of_own_nil hd_own

/-- A host log of one record, with no CLOSED, LISTEN or refused events, all
its events naming one pair `p`, is allowed exactly when its events, read as
connection logs all for `p`, are read by the connection form over `p`'s IP
layer, its events fit `p`, and the host rules hold. -/
theorem allowed_one_record_iff {nm : Nat} {tl : List (Tagged Message)} {p : Pair Address}
    {net : Network} (hnet : network p = some net) (hne : tl ≠ [])
    (hp : ∀ x ∈ tl, x.pair = some p) :
    (form Message cfgOf secret tolPpm cfg).Allowed (tl.map (HostEv.conn nm)) ↔
      ∃ cs : Nat → List (Inc Message), (∀ c ∈ cs nm, c.pair = p) ∧
        Reads (HostForm.ownConfig cfgOf nm) secret net tolPpm cfg (tl.map Tagged.ev) ((cs nm).map Inc.toConn) ∧
        (∀ x ∈ tl, Fits p x) ∧ HostRules (cfgOf secret).host.mmsSAtOpen (tl.map (HostEv.conn nm)) cs (cfgOf secret).host.dropListenSynFin := by
  constructor
  · rintro ⟨cs, recs, rules⟩
    have h := recs nm ((mem_names_conn hne).mpr rfl)
    rw [subLog_conn] at h
    have hvalid : ∀ c ∈ cs nm, ∃ n, ValidTraceUntimed (HostForm.ownConfig cfgOf nm) secret n tolPpm c.agreed c.proto := by
      intro c hc
      obtain ⟨n, -, -, htr⟩ := h.2.2.2.2.2.2.2.2 c hc
      exact ⟨n, htr.valid_trace⟩
    have hrec_canon := recReads_replace_handedOff (h₂ := fun _ => false)
      (fun c _ _ => hostHandedOff_one_record_false c)
      ((recReads_iff_of_all_none (hostStaleOffer_one_record_agree (tl := tl) hvalid)).mp h)
    obtain ⟨hall, r, f⟩ := reads_of_recReads hnet hne hp hrec_canon
    exact ⟨cs, hall, r, f, rules⟩
  · rintro ⟨cs, hall, r, f, rules⟩
    refine ⟨cs, fun n hn => ?_, rules⟩
    rw [(mem_names_conn hne).mp hn, subLog_conn]
    have hcanon := recReads_of_reads hnet hp hall r f
    have hvalid : ∀ c ∈ cs nm, ∃ n, ValidTraceUntimed (HostForm.ownConfig cfgOf nm) secret n tolPpm c.agreed c.proto := by
      intro c hc
      obtain ⟨n, -, -, htr⟩ := hcanon.2.2.2.2.2.2.2.2 c hc
      exact ⟨n, htr.valid_trace⟩
    exact recReads_replace_handedOff (fun c _ hf => rfl)
      ((recReads_iff_of_all_none (hostStaleOffer_one_record_agree (tl := tl) hvalid)).mpr hcanon)

/-- The same for finished logs. -/
theorem finished_one_record_iff {nm : Nat} {tl : List (Tagged Message)} {p : Pair Address}
    {net : Network} (hnet : network p = some net) (hne : tl ≠ [])
    (hp : ∀ x ∈ tl, x.pair = some p) :
    (form Message cfgOf secret tolPpm cfg).Finished (tl.map (HostEv.conn nm)) ↔
      ∃ cs : Nat → List (Inc Message), (∀ c ∈ cs nm, c.pair = p) ∧
        Reads (HostForm.ownConfig cfgOf nm) secret net tolPpm cfg (tl.map Tagged.ev) ((cs nm).map Inc.toConn) ∧
        (∀ c ∈ cs nm, AckDeadlinesOk c.agreed c.proto) ∧
        AllLive (fun c => EndpointFinished (HostForm.ownConfig cfgOf nm) secret net tolPpm cfg c.agreed (entries c.log)
          c.start.isReopened (cookie := c.own.any Ev.isRebuilt))
          ((cs nm).map Inc.toConn) ∧
        (∀ x ∈ tl, Fits p x) ∧ HostRules (cfgOf secret).host.mmsSAtOpen (tl.map (HostEv.conn nm)) cs (cfgOf secret).host.dropListenSynFin := by
  constructor
  · rintro ⟨cs, ⟨recs, rules⟩, hack, live⟩
    have h := recs nm ((mem_names_conn hne).mpr rfl)
    rw [subLog_conn] at h
    have hvalid : ∀ c ∈ cs nm, ∃ n, ValidTraceUntimed (HostForm.ownConfig cfgOf nm) secret n tolPpm c.agreed c.proto := by
      intro c hc
      obtain ⟨n, -, -, htr⟩ := h.2.2.2.2.2.2.2.2 c hc
      exact ⟨n, htr.valid_trace⟩
    have hnone := hostStaleOffer_one_record_agree (tl := tl) hvalid
    have hrec_canon := recReads_replace_handedOff (h₂ := fun _ => false)
      (fun c _ _ => hostHandedOff_one_record_false c)
      ((recReads_iff_of_all_none hnone).mp h)
    obtain ⟨hall, r, f⟩ := reads_of_recReads hnet hne hp hrec_canon
    have hlive_canon := incLive_replace_handedOff (h₂ := fun _ => false) (cs nm)
      (fun c _ _ => hostHandedOff_one_record_false c)
      ((incLive_iff_of_all_none (cs nm) hnone).mp (live nm ((mem_names_conn hne).mpr rfl)))
    exact ⟨cs, hall, r, hack nm ((mem_names_conn hne).mpr rfl),
      (incLive_iff hnet _ hall).mp hlive_canon, f, rules⟩
  · rintro ⟨cs, hall, r, hack, live, f, rules⟩
    have hcanon := recReads_of_reads hnet hp hall r f
    have hvalid : ∀ c ∈ cs nm, ∃ n, ValidTraceUntimed (HostForm.ownConfig cfgOf nm) secret n tolPpm c.agreed c.proto := by
      intro c hc
      obtain ⟨n, -, -, htr⟩ := hcanon.2.2.2.2.2.2.2.2 c hc
      exact ⟨n, htr.valid_trace⟩
    have hnone := hostStaleOffer_one_record_agree (tl := tl) hvalid
    refine ⟨cs, ⟨fun n hn => ?_, rules⟩, fun n hn => ?_, fun n hn => ?_⟩
    · rw [(mem_names_conn hne).mp hn, subLog_conn]
      exact recReads_replace_handedOff (fun c _ _ => rfl) ((recReads_iff_of_all_none hnone).mpr hcanon)
    · rw [(mem_names_conn hne).mp hn]
      exact hack
    · rw [(mem_names_conn hne).mp hn]
      exact incLive_replace_handedOff (cs nm) (fun c _ _ => rfl)
        ((incLive_iff_of_all_none (cs nm) hnone).mpr ((incLive_iff hnet _ hall).mpr live))

/-- In an allowed host log, a record all of whose events name one pair `p`,
whose silent stale-SYN drops in TIME-WAIT read only its own row's setting
(`o = none`), and whose incarnations received no host TIME-WAIT hand-off
exemption is allowed by the connection form over `p`'s IP layer. -/
theorem allowed_record {log : List (HostEv Message)}
    (h : (form Message cfgOf secret tolPpm cfg).Allowed log) {nm : Nat} (hn : nm ∈ names log)
    {p : Pair Address} {net : Network} (hnet : network p = some net)
    (hp : ∀ x ∈ subLog nm log, x.pair = some p)
    (hnone : ∀ cs, HostReads cfgOf secret tolPpm cfg log cs →
      ∀ c ∈ cs nm, ∀ i x m, (entries c.log)[i]? = some (.received x m) →
        isTwSynDrop c.agreed (proj ((entries c.log).take i)) x = true →
        ∀ o ∈ hostStaleOffer log cs nm c i, o = none)
    (hno_ho : ∀ cs, HostReads cfgOf secret tolPpm cfg log cs →
      ∀ c ∈ cs nm, hostHandedOff log cs nm c = false) :
    (TcpProtoSpec.form Message (ownConfig cfgOf nm) secret net tolPpm cfg).Allowed
      ((subLog nm log).map Tagged.ev) := by
  obtain ⟨cs, hrs⟩ := h
  have hrec := recReads_replace_handedOff (h₂ := fun _ => false)
    (fun c hc _ => hno_ho cs hrs c hc)
    ((recReads_iff_of_all_none (hnone cs hrs)).mp (hrs.1 nm hn))
  exact ((record_iff_form hnet (subLog_ne_nil log hn) hp).mp ⟨cs nm, hrec⟩).1

end Facts

#print axioms form_allowed_nil
#print axioms form_finished_nil
#print axioms record_iff_form
#print axioms record_finished_iff
#print axioms allowed_one_record_iff
#print axioms finished_one_record_iff
#print axioms allowed_record

end HostForm

end TcpProtoSpec
