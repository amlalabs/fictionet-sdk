import RfcFormTcpHost
import TcpLayer.Lemmas.Handshake.Host.Log.HostReadsSnocFreshConn
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin

open TcpProtoSpec TcpProtoSpec.HostForm

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeHostLog

theorem current_snoc_own_extend_le {M : Type} (init : List (Inc M)) (inc : Inc M) (ev : Ev M)
    {k : Nat} (hk : k ≤ totalOwn (init ++ [inc])) :
    current (init ++ [{ inc with own := inc.own ++ [ev] }]) k =
      (current (init ++ [inc]) k).map fun (c, l) =>
        if k < totalOwn init then (c, l) else ({ inc with own := inc.own ++ [ev] }, l) := by
  by_cases hlt : k < totalOwn init
  · rw [current_append_left init [{ inc with own := inc.own ++ [ev] }] hlt,
      current_append_left init [inc] hlt]
    cases current init k <;> simp [hlt]
  · have hge : totalOwn init ≤ k := by omega
    rw [current_append_right init [{ inc with own := inc.own ++ [ev] }] (by simp) hge,
      current_append_right init [inc] (by simp) hge]
    simp only [current, Option.map_some, hlt, ↓reduceIte]
    have hkle : k - totalOwn init ≤ inc.own.length := by
      rw [totalOwn_append, totalOwn_cons, totalOwn_nil] at hk; omega
    simp [List.take_append_of_le_length hkle]

/-- Extending the last connection log's own events keeps the connection log
the record is in after its first `k` events, up to its events: its agreed
values are the same. -/
theorem tsForNew_current_snoc_own_extend_le {M : Type} (init : List (Inc M)) (inc : Inc M)
    (ev : Ev M) {k : Nat} (hk : k ≤ totalOwn (init ++ [inc])) :
    (match current (init ++ [{ inc with own := inc.own ++ [ev] }]) k with
      | some (c, log) => timestampOfferNow c.agreed (entries log)
      | none => false) =
    (match current (init ++ [inc]) k with
      | some (c, log) => timestampOfferNow c.agreed (entries log)
      | none => false) := by
  rw [current_snoc_own_extend_le init inc ev hk]
  cases hc : current (init ++ [inc]) k with
  | none => rfl
  | some p =>
    rcases p with ⟨c, l⟩
    by_cases hlt : k < totalOwn init
    · simp [hlt]
    · simp only [Option.map_some, hlt, ↓reduceIte]
      rw [current_append_right init [inc] (by simp) (by omega)] at hc
      simp only [current, Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      rfl

theorem stateOf_snoc_own_extend_le {M : Type} (init : List (Inc M)) (inc : Inc M) (ev : Ev M)
    {k : Nat} (hk : k ≤ totalOwn (init ++ [inc]))
    (aw : Option (Lookup.Awaits AddressesRoutes.Address)) :
    stateOf (init ++ [{ inc with own := inc.own ++ [ev] }]) k aw =
      stateOf (init ++ [inc]) k aw := by
  unfold stateOf
  rw [current_snoc_own_extend_le init inc ev hk]
  cases hc : current (init ++ [inc]) k with
  | none => rfl
  | some p =>
    rcases p with ⟨c, l⟩
    dsimp only
    by_cases hlt : k < totalOwn init
    · simp [hlt]
    · simp only [hlt, ↓reduceIte]
      have hge : totalOwn init ≤ k := by omega
      rw [current_append_right init [inc] (by simp) hge] at hc
      simp only [current, Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      rfl

theorem hardIcmpKey_current_snoc_own_extend_le {M : Type}
    (init : List (Inc M)) (inc : Inc M) (ev : Ev M) {j : Nat}
    (hle : j ≤ totalOwn (init ++ [inc])) :
    (current (init ++ [{ inc with own := inc.own ++ [ev] }]) j).map hardIcmpKey =
      (current (init ++ [inc]) j).map hardIcmpKey := by
  rw [current_snoc_own_extend_le init inc ev hle]
  by_cases hj : j < totalOwn init
  · cases current (init ++ [inc]) j <;> simp [hj]
  · rw [current_append_right init [inc] (by simp) (by omega)]
    simp [current, hj, hardIcmpKey]

/-! ## `hostReads_snoc_existing_conn`: extend current live incarnation of `nm ∈ names log` -/

theorem hostReads_snoc_existing_conn {Secret M : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (HostEv M)} {cs : Nat → List (Inc M)}
    (hreads : HostReads cfgOf secret tolPpm cfg log cs)
    (nm : Nat) (x : Tagged M) (init : List (Inc M)) (inc : Inc M)
    (hmem : nm ∈ names log)
    (hcs_nm : cs nm = init ++ [inc])
    (hend_ns : ended (({ inc with own := inc.own ++ [x.ev] } : Inc M).proto) = true →
      nextStart ({ inc with own := inc.own ++ [x.ev] } : Inc M).toConn = .fresh)
    (hreop : IncReopens cfgOf secret tolPpm (init ++ [{ inc with own := inc.own ++ [x.ev] }]))
    (htag : TagOk inc.pair x)
    (hok : ({ inc with own := inc.own ++ [x.ev] } : Inc M).Ok cfgOf secret tolPpm cfg)
    (hev : EvOk cs log (.conn nm x))
    (hnot_pass : ∀ t la, x.ev ≠ .entry (.user t (.openPassive la)))
    (htime : ∀ a ∈ log, ∀ ta tb, a.time = some ta → x.ev.time = some tb → ta ≤ tb)
    (huniq_tcb : ∀ nm' p, nm' ≠ nm →
      p ∈ (stateOf (init ++ [{ inc with own := inc.own ++ [x.ev] }])
        ((subLog nm log).length + 1) (awaitsAt nm (log ++ [.conn nm x]))).tcbs →
      p ∉ (recordAt cs log nm').tcbs)
    (hact : ∀ t l b r p, x.ev = .entry (.user t (.openActive l b r)) →
      (x.pair = some p ∨ p = inc.pair) →
      ∀ nm', nm' ≠ nm → p ∉ (recordAt cs log nm').tcbs) :
    HostReads cfgOf secret tolPpm cfg (log ++ [.conn nm x])
      (fun n => if n = nm then init ++ [{ inc with own := inc.own ++ [x.ev] }] else cs n) := by
  obtain ⟨hrecs, hev_all, hopen_ok, huniq_all, hact_all, hlisU, htoL, hpw⟩ := hreads
  set inc' : Inc M := { inc with own := inc.own ++ [x.ev] }
  set cs' : Nat → List (Inc M) := fun n => if n = nm then init ++ [inc'] else cs n
  have hrec_nm := hrecs nm hmem
  rw [hcs_nm] at hrec_nm
  obtain ⟨hfirst, hlink, hplink, _, _, hflat, hpw_sub, htag_sub, hok_sub⟩ := hrec_nm
  have htot : (subLog nm log).length = totalOwn (init ++ [inc]) := by
    have hlen := congrArg List.length hflat
    simpa [totalOwn] using hlen
  have hrec_pre : ∀ k, ∀ n, recordAt cs' (log.take k) n = recordAt cs (log.take k) n := by
    intro k n
    unfold recordAt
    by_cases hn : n = nm
    · subst n
      simp only [cs', ↓reduceIte, hcs_nm]
      have hle : (subLog nm (log.take k)).length ≤ totalOwn (init ++ [inc]) := by
        rw [← htot]; exact subLog_length_take_le nm log k
      exact stateOf_snoc_own_extend_le init inc x.ev hle (awaitsAt nm (log.take k))
    · simp [cs', hn]
  have hts_pre : ∀ k, ∀ n, tsForNewAt cs' (log.take k) n = tsForNewAt cs (log.take k) n := by
    intro k n
    unfold tsForNewAt
    by_cases hn : n = nm
    · subst n
      simp only [cs', ↓reduceIte, hcs_nm]
      have hle : (subLog nm (log.take k)).length ≤ totalOwn (init ++ [inc]) := by
        rw [← htot]; exact subLog_length_take_le nm log k
      exact tsForNew_current_snoc_own_extend_le init inc x.ev hle
    · simp [cs', hn]
  have hcurrent_pre : ∀ k n,
      (current (cs' n) (subLog n (log.take k)).length).map hardIcmpKey =
        (current (cs n) (subLog n (log.take k)).length).map hardIcmpKey := by
    intro k n
    by_cases hn : n = nm
    · subst n
      simp only [cs', ↓reduceIte, hcs_nm]
      generalize hk : (subLog nm (log.take k)).length = j
      have hle : j ≤ totalOwn (init ++ [inc]) := by
        rw [← hk, ← htot]
        exact subLog_length_take_le nm log k
      exact hardIcmpKey_current_snoc_own_extend_le init inc x.ev hle
    · simp [cs', hn]
  have hheld_pre : ∀ k, held cs' (log.take k) = held cs (log.take k) := by
    intro k
    unfold held
    congr 1
    · apply List.flatMap_congr; intro n _; rw [hrec_pre k n]
    · apply List.flatMap_congr; intro n _; rw [hrec_pre k n]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  -- 1. RecReads
  · intro n hn
    rw [names_append] at hn
    by_cases hne : n = nm
    · subst n
      simp only [cs', ↓reduceIte]
      rw [subLog_snoc_eq]
      refine ⟨?_, ?_, ?_, hreop, ?_, ?_, ?_, ?_, ?_⟩
      · cases init with
        | nil =>
          rcases hfirst with ⟨c, rest, heq, hst, hcr⟩
          simp only [List.nil_append, List.cons.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          exact ⟨inc', [], rfl, hst, hcr⟩
        | cons a ds =>
          rcases hfirst with ⟨c, rest, heq, hst, hcr⟩
          simp only [List.cons_append, List.cons.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          exact ⟨a, ds ++ [inc'], rfl, hst, hcr⟩
      · rw [List.map_append] at hlink ⊢
        simpa [Inc.toConn, inc'] using linked_snoc_own_extend none (init.map Inc.toConn) inc.toConn x.ev hlink
      · exact pairsLinked_snoc_own_extend init inc x.ev hplink
      · intro c hc
        rw [List.getLast?_append_of_ne_nil _ (by simp)] at hc
        simp only [List.getLast?_singleton, Option.some.injEq] at hc
        subst hc
        exact fun he => Or.inl (hend_ns he)
      · simp only [List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton,
          inc', ← List.append_assoc]
        rw [List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton] at hflat
        rw [hflat]
      · simp only [List.map_append, List.map_singleton]
        rw [List.pairwise_append]
        refine ⟨hpw_sub, List.pairwise_singleton _ _, fun a ha b hb ta tb hta htb => ?_⟩
        rw [List.mem_singleton] at hb; subst hb
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
        exact htime (.conn nm y) (mem_conn_of_mem_subLog hy) ta tb hta htb
      · intro k y hk
        by_cases hlt : k < (subLog nm log).length
        · rw [List.getElem?_append_left hlt] at hk
          obtain ⟨c, hc, ht⟩ := htag_sub k y hk
          by_cases hki : k < totalOwn init
          · rw [incAt_append_left init [inc'] hki]
            rw [incAt_append_left init [inc] hki] at hc
            exact ⟨c, hc, ht⟩
          · have hge : totalOwn init ≤ k := by omega
            rw [incAt_append_right init [inc'] hge]
            rw [incAt_append_right init [inc] hge] at hc
            have hlt_own : k - totalOwn init < inc.own.length := by
              rw [htot, totalOwn_append, totalOwn_cons, totalOwn_nil] at hlt; omega
            simp only [incAt, hlt_own, ↓reduceIte, Option.some.injEq] at hc
            subst hc
            have hlt_own' : k - totalOwn init < inc'.own.length := by simp [inc']; omega
            exact ⟨inc', by simp [incAt, hlt_own'], ht⟩
        · have heq : k = (subLog nm log).length := by
            have hlen := (List.getElem?_eq_some_iff.mp hk).1
            simp only [List.length_append, List.length_singleton] at hlen; omega
          subst heq
          rw [List.getElem?_append_right (Nat.le_refl _)] at hk
          simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hk
          subst hk
          have hge : totalOwn init ≤ (subLog nm log).length := by
            rw [htot, totalOwn_append]; omega
          rw [incAt_append_right init [inc'] hge]
          have hsub_eq : (subLog nm log).length - totalOwn init = inc.own.length := by
            rw [htot, totalOwn_append, totalOwn_cons, totalOwn_nil]; omega
          have hlt_own' : (subLog nm log).length - totalOwn init < inc'.own.length := by
            simp [inc', hsub_eq]
          exact ⟨inc', by simp [incAt, hlt_own'], htag⟩
      · intro c hc
        rcases List.mem_append.mp hc with hci | hcl
        · exact hok_sub c (List.mem_append_left _ hci)
        · rw [List.mem_singleton] at hcl; subst hcl; exact hok
    · simp only [cs', hne, ↓reduceIte]
      rw [subLog_snoc_ne (Ne.symm hne)]
      rcases List.mem_append.mp hn with hn_old | hn_new
      · exact hrecs n hn_old
      · simp only [names, List.mem_singleton] at hn_new
        exact False.elim (hne hn_new)
  -- 2. EvOk
  · intro i e hi
    by_cases hlt : i < log.length
    · rw [List.getElem?_append_left hlt] at hi
      rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
      exact evOk_congr (hheld_pre i).symm (fun n _ => (hrec_pre i n).symm)
        (fun n _ _ => (hrec_pre i n).symm) (fun n _ => (hts_pre i n).symm)
        (fun n _ _ => (hts_pre i n).symm) (fun n _ _ => (hcurrent_pre i n).symm)
        (hev_all i e hi)
    · have heq : i = log.length := by
        have hlen := (List.getElem?_eq_some_iff.mp hi).1
        simp only [List.length_append, List.length_singleton] at hlen; omega
      subst heq
      rw [List.getElem?_append_right (Nat.le_refl _)] at hi
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
      exact evOk_congr (by simpa using (hheld_pre log.length).symm)
        (fun n _ => by simpa using (hrec_pre log.length n).symm)
        (fun n _ _ => by simpa using (hrec_pre log.length n).symm)
        (fun n _ => by simpa using (hts_pre log.length n).symm)
        (fun n _ _ => by simpa using (hts_pre log.length n).symm)
        (fun n _ _ => by simpa using (hcurrent_pre log.length n).symm) hev
  -- 3. IncHostOpenOk
  · refine ⟨?_, ?_⟩
    · intro i n y hi hpass j hji y' hj
      by_cases hilt : i < log.length
      · rw [List.getElem?_append_left hilt] at hi
        rw [List.getElem?_append_left (by omega)] at hj
        exact hopen_ok.1 i n y hi hpass j hji y' hj
      · have heq : i = log.length := by
          have hlen := (List.getElem?_eq_some_iff.mp hi).1
          simp only [List.length_append, List.length_singleton] at hlen; omega
        subst heq
        rw [List.getElem?_append_right (Nat.le_refl _)] at hi
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq,
          HostEv.conn.injEq] at hi
        obtain ⟨rfl, rfl⟩ := hi
        rcases hpass with ⟨t0, la, heq⟩
        exact False.elim (hnot_pass t0 la heq)
    · intro i t0 l la hi
      have hilt : i < log.length := by
        by_contra hge
        have hlen := (List.getElem?_eq_some_iff.mp hi).1
        simp only [List.length_append, List.length_singleton] at hlen
        have heq : i = log.length := by omega
        subst heq
        rw [List.getElem?_append_right (Nat.le_refl _)] at hi
        simp at hi
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (Nat.le_of_lt hilt)]
      obtain ⟨n, hn, c, evs, hcur, hend, hns, hnr, hdisj⟩ := hopen_ok.2 i t0 l la hi
      by_cases hne : n = nm
      · subst n
        simp only [cs', ↓reduceIte]
        have hle : (subLog nm (log.take i)).length ≤ totalOwn (init ++ [inc]) := by
          rw [← htot]; exact subLog_length_take_le nm log i
        rw [hcs_nm] at hcur
        have hcur' := current_snoc_own_extend_le init inc x.ev hle
        rw [hcur] at hcur'
        simp only [Option.map_some] at hcur'
        by_cases hlt_init : (subLog nm (log.take i)).length < totalOwn init
        · simp only [hlt_init, ↓reduceIte] at hcur'
          exact ⟨nm, hn, c, evs, by simpa [cs'] using hcur', hend, hns, hnr, hdisj⟩
        · simp only [hlt_init, ↓reduceIte] at hcur'
          have hge_init : totalOwn init ≤ (subLog nm (log.take i)).length := by omega
          rw [current_append_right init [inc] (by simp) hge_init] at hcur
          simp only [current, Option.some.injEq, Prod.mk.injEq] at hcur
          obtain ⟨rfl, rfl⟩ := hcur
          exact ⟨nm, hn, inc', _, by simpa [cs'] using hcur', hend, hns, hnr, hdisj⟩
      · exact ⟨n, hn, c, evs, by simpa [cs', hne] using hcur, hend, hns, hnr, hdisj⟩
  -- 4. unique_tcb
  · intro i nm₁ nm₂ p hne hp1
    by_cases hle : i ≤ log.length
    · rw [List.take_append_of_le_length hle] at hp1 ⊢
      rw [hrec_pre i nm₁] at hp1
      rw [hrec_pre i nm₂]
      exact huniq_all i nm₁ nm₂ p hne hp1
    · have hge : (log ++ [HostEv.conn nm x]).length ≤ i := by simp; omega
      rw [List.take_of_length_le hge] at hp1 ⊢
      by_cases h1 : nm₁ = nm
      · subst nm₁
        have hne2 : nm₂ ≠ nm := Ne.symm hne
        have hr1 : recordAt cs' (log ++ [.conn nm x]) nm =
            stateOf (init ++ [inc']) ((subLog nm log).length + 1) (awaitsAt nm (log ++ [.conn nm x])) := by
          simp [recordAt, cs', subLog_snoc_eq]
        rw [hr1] at hp1
        have hr2 : recordAt cs' (log ++ [.conn nm x]) nm₂ = recordAt cs log nm₂ := by
          simp [recordAt, cs', hne2, subLog_snoc_ne (Ne.symm hne2), awaitsAt_snoc_ne (Ne.symm hne2)]
        rw [hr2]
        exact huniq_tcb nm₂ p hne2 hp1
      · by_cases h2 : nm₂ = nm
        · subst nm₂
          have hr1 : recordAt cs' (log ++ [.conn nm x]) nm₁ = recordAt cs log nm₁ := by
            simp [recordAt, cs', h1, subLog_snoc_ne (Ne.symm h1), awaitsAt_snoc_ne (Ne.symm h1)]
          rw [hr1] at hp1
          have hr2 : recordAt cs' (log ++ [.conn nm x]) nm =
              stateOf (init ++ [inc']) ((subLog nm log).length + 1) (awaitsAt nm (log ++ [.conn nm x])) := by
            simp [recordAt, cs', subLog_snoc_eq]
          rw [hr2]
          intro hp2
          exact huniq_tcb nm₁ p h1 hp2 hp1
        · have hr1 : recordAt cs' (log ++ [.conn nm x]) nm₁ = recordAt cs log nm₁ := by
            simp [recordAt, cs', h1, subLog_snoc_ne (Ne.symm h1), awaitsAt_snoc_ne (Ne.symm h1)]
          have hr2 : recordAt cs' (log ++ [.conn nm x]) nm₂ = recordAt cs log nm₂ := by
            simp [recordAt, cs', h2, subLog_snoc_ne (Ne.symm h2), awaitsAt_snoc_ne (Ne.symm h2)]
          rw [hr1] at hp1
          rw [hr2]
          have := huniq_all log.length nm₁ nm₂ p hne
          simpa using this (by simpa using hp1)
  -- 5. active open collision freedom
  · intro i n y t0 l b r p hi hy hp nm' hne
    by_cases hlt : i < log.length
    · rw [List.getElem?_append_left hlt] at hi
      rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hp ⊢
      rw [hrec_pre i nm']
      have hp' : y.pair = some p ∨ ∃ c, incAt (cs n) (subLog n (log.take i)).length = some c ∧ c.pair = p := by
        rcases hp with hx | ⟨c, hc, hcp⟩
        · exact Or.inl hx
        · right
          by_cases hn : n = nm
          · subst n
            simp only [cs', ↓reduceIte] at hc
            rw [hcs_nm]
            have hle_lt : (subLog nm (log.take i)).length < (subLog nm log).length := by
              have hsp : log = log.take i ++ (log.drop i) := (List.take_append_drop i log).symm
              have hdrop : ∃ rest, log.drop i = .conn nm y :: rest := by
                have hd := List.drop_eq_getElem_cons (l := log) (i := i) (by omega)
                have hget : log[i]'(by omega) = .conn nm y := by
                  rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hi; exact hi
                exact ⟨log.drop (i + 1), by rw [hd, hget]⟩
              obtain ⟨rest, hrest⟩ := hdrop
              conv_rhs => rw [hsp, subLog_append, hrest]
              simp [subLog]
            by_cases hki : (subLog nm (log.take i)).length < totalOwn init
            · rw [incAt_append_left init [inc'] hki] at hc
              rw [incAt_append_left init [inc] hki]
              exact ⟨c, hc, hcp⟩
            · have hge : totalOwn init ≤ (subLog nm (log.take i)).length := by omega
              rw [incAt_append_right init [inc'] hge] at hc
              rw [incAt_append_right init [inc] hge]
              have hlt_own : (subLog nm (log.take i)).length - totalOwn init < inc.own.length := by
                rw [htot, totalOwn_append, totalOwn_cons, totalOwn_nil] at hle_lt; omega
              have hlt_own' : (subLog nm (log.take i)).length - totalOwn init < inc'.own.length := by
                simp [inc']; omega
              simp only [incAt, hlt_own', ↓reduceIte, Option.some.injEq] at hc
              subst hc
              exact ⟨inc, by simp [incAt, hlt_own], hcp⟩
          · simp only [cs', hn, ↓reduceIte] at hc
            exact ⟨c, hc, hcp⟩
      exact hact_all i n y t0 l b r p hi hy hp' nm' hne
    · have heq : i = log.length := by
        have hlen := (List.getElem?_eq_some_iff.mp hi).1
        simp only [List.length_append, List.length_singleton] at hlen; omega
      subst heq
      rw [List.getElem?_append_right (Nat.le_refl _)] at hi
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq,
        HostEv.conn.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length] at hp ⊢
      have hrec_log : recordAt cs' log nm' = recordAt cs log nm' := by
        simpa using hrec_pre log.length nm'
      rw [hrec_log]
      have hp' : x.pair = some p ∨ p = inc.pair := by
        rcases hp with hx | ⟨c, hc, hcp⟩
        · exact Or.inl hx
        · simp only [cs', ↓reduceIte] at hc
          have hge : totalOwn init ≤ (subLog nm log).length := by rw [htot, totalOwn_append]; omega
          rw [incAt_append_right init [inc'] hge] at hc
          have hsub_eq : (subLog nm log).length - totalOwn init = inc.own.length := by
            rw [htot, totalOwn_append, totalOwn_cons, totalOwn_nil]; omega
          have hlt_own' : (subLog nm log).length - totalOwn init < inc'.own.length := by
            simp [inc', hsub_eq]
          simp only [incAt, hlt_own', ↓reduceIte, Option.some.injEq] at hc
          subst hc
          exact Or.inr hcp.symm
      exact hact t0 l b r p hy hp' nm' hne
  refine ⟨?_, ?_, ?_⟩
  -- 6. Listener uniqueness: the event is no passive OPEN, so `nm` listens on
  -- nothing new after it.
  · intro i n1 n2 aw1 aw2 hne h1 h2
    by_cases hle : i ≤ log.length
    · rw [List.take_append_of_le_length hle, hrec_pre i n1] at h1
      rw [List.take_append_of_le_length hle, hrec_pre i n2] at h2
      exact hlisU i n1 n2 aw1 aw2 hne h1 h2
    · have hge : (log ++ [HostEv.conn nm x]).length ≤ i := by simp; omega
      rw [List.take_of_length_le hge] at h1 h2
      have hlis_end : ∀ n' w, w ∈ (recordAt cs' (log ++ [.conn nm x]) n').listening →
          w ∈ (recordAt cs (log.take log.length) n').listening := by
        intro n' w hw
        rw [List.take_length]
        by_cases hn' : n' = nm
        · subst n'
          have hr1 : recordAt cs' (log ++ [.conn nm x]) nm =
              stateOf (init ++ [inc']) (totalOwn (init ++ [inc]) + 1)
                (awaitsAt nm (log ++ [.conn nm x])) := by
            simp only [recordAt, cs', ↓reduceIte]
            rw [subLog_snoc_eq, List.length_append, List.length_singleton, htot]
          have hr0 : recordAt cs log nm =
              stateOf (init ++ [inc]) (totalOwn (init ++ [inc])) (awaitsAt nm log) := by
            simp only [recordAt]; rw [hcs_nm, htot]
          rw [hr1] at hw; rw [hr0]
          exact listening_snoc_extend_sub init inc x.ev _ _ hnot_pass
            (awaitsAt_snoc_non_open nm log x) w hw
        · have hr : recordAt cs' (log ++ [.conn nm x]) n' = recordAt cs log n' := by
            simp [recordAt, cs', hn', subLog_snoc_ne (Ne.symm hn'), awaitsAt_snoc_ne (Ne.symm hn')]
          rw [hr] at hw; exact hw
      exact hlisU log.length n1 n2 aw1 aw2 hne (hlis_end n1 aw1 h1) (hlis_end n2 aw2 h2)
  -- 7. `ToListenOk`: the extended log has not ended with `toListen`; every
  -- earlier log and every prefix state is as before.
  · intro n hn idx c hget hend hns
    by_cases heqn : n = nm
    · subst n
      simp only [cs', ↓reduceIte] at hget ⊢
      by_cases hidx : idx < init.length
      · have hget_old : (init ++ [inc])[idx]? = some c := by
          rw [List.getElem?_append_left hidx]; rwa [List.getElem?_append_left hidx] at hget
        have htake_eq : (init ++ [inc']).take (idx + 1) = (init ++ [inc]).take (idx + 1) := by
          rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
        obtain ⟨hk1, hkle⟩ := toListen_k_bounds (subLog nm log) (init ++ [inc]) idx c hfirst hlink
          hflat hget_old hend
        have hbe := blocked_snoc_iff log (.conn nm x) cs cs' nm _ hk1 hkle
          (fun m _ n' _ => hrec_pre m n')
        have h0 := htoL nm hmem idx c (by rw [hcs_nm]; exact hget_old) hend hns
        rw [hcs_nm] at h0
        rw [htake_eq]
        dsimp only at h0 ⊢
        by_cases hnext : idx + 1 < init.length
        · rw [List.getElem?_append_left hnext] at h0 ⊢
          cases h2 : init[idx + 1]? with
          | none => rw [h2] at h0; exact hbe.mpr h0
          | some d =>
            rw [h2] at h0
            exact ⟨h0.1.trans hbe.symm, h0.2.trans (not_congr hbe.symm)⟩
        · have hidx_eq : idx + 1 = init.length := by omega
          have hg1 : (init ++ [inc'])[idx + 1]? = some inc' := by
            rw [hidx_eq, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
          have hg0 : (init ++ [inc])[idx + 1]? = some inc := by
            rw [hidx_eq, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
          rw [hg0] at h0
          rw [hg1]
          exact ⟨h0.1.trans hbe.symm, h0.2.trans (not_congr hbe.symm)⟩
      · have hidx_eq : idx = init.length := by
          have hlt := (List.getElem?_eq_some_iff.mp hget).1
          simp only [List.length_append, List.length_singleton] at hlt; omega
        subst hidx_eq
        rw [List.getElem?_append_right (le_refl _), Nat.sub_self] at hget
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
        subst hget
        cases ((hend_ns hend).symm.trans hns)
    · have hn_log : n ∈ names log := by
        rw [names_append] at hn
        rcases List.mem_append.mp hn with h | h
        · exact h
        · simp [names] at h; exact absurd h heqn
      exact toListenOk_at_old (.conn nm x) n (hrecs n hn_log) htoL hn_log (by simp [cs', heqn])
        (fun m _ n' _ => hrec_pre m n') idx c hget hend hns
  -- 8. Pairwise timestamps
  · rw [List.pairwise_append]
    refine ⟨hpw, List.pairwise_singleton _ _, fun a ha b hb ta tb hta htb => ?_⟩
    rw [List.mem_singleton] at hb; subst hb
    exact htime a ha ta tb hta htb

end TcpLayerTopHandshakeHostLog
