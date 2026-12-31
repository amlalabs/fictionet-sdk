import RfcFormTcpHost
import RfcFormTcpHost.Facts4
import TcpLayer.Lemmas.Handshake.Host.Log.HostReadsSnocFreshConn
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin
import TcpLayer.Lemmas.Frame.ToListen
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.Cookie.OpensFrame

open TcpProtoSpec TcpProtoSpec.HostForm

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeHostLog

theorem current_append_own_extend_le {M : Type} (init : List (Inc M)) (inc : Inc M) (events : List (Ev M))
    {k : Nat} (hk : k ≤ totalOwn (init ++ [inc])) :
    current (init ++ [{ inc with own := inc.own ++ events }]) k =
      (current (init ++ [inc]) k).map fun (c, l) =>
        if k < totalOwn init then (c, l) else ({ inc with own := inc.own ++ events }, l) := by
  by_cases hlt : k < totalOwn init
  · rw [current_append_left init [{ inc with own := inc.own ++ events }] hlt,
      current_append_left init [inc] hlt]
    cases current init k <;> simp [hlt]
  · have hge : totalOwn init ≤ k := by omega
    rw [current_append_right init [{ inc with own := inc.own ++ events }] (by simp) hge,
      current_append_right init [inc] (by simp) hge]
    simp only [current, Option.map_some, hlt, ↓reduceIte]
    have hkle : k - totalOwn init ≤ inc.own.length := by
      rw [totalOwn_append, totalOwn_cons, totalOwn_nil] at hk; omega
    simp [List.take_append_of_le_length hkle]

theorem current_snoc_own_extend_le {M : Type} (init : List (Inc M)) (inc : Inc M) (ev : Ev M)
    {k : Nat} (hk : k ≤ totalOwn (init ++ [inc])) :
    current (init ++ [{ inc with own := inc.own ++ [ev] }]) k =
      (current (init ++ [inc]) k).map fun (c, l) =>
        if k < totalOwn init then (c, l) else ({ inc with own := inc.own ++ [ev] }, l) :=
  current_append_own_extend_le init inc [ev] hk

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

theorem hostReads_snoc_existing_conn {cookies : Option TcpProtoSpec.Cookie.Tag} {Secret M : Type}
    {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (HostEv M)} {cs : Nat → List (Inc M)}
    (hreads : HostReads cfgOf secret tolPpm cfg log cs cookies)
    (nm : Nat) (x : Tagged M) (init : List (Inc M)) (inc : Inc M)
    (hmem : nm ∈ names log)
    (hcs_nm : cs nm = init ++ [inc])
    (hend_ns : ended (({ inc with own := inc.own ++ [x.ev] } : Inc M).proto) = true →
      nextStart ({ inc with own := inc.own ++ [x.ev] } : Inc M).toConn = .fresh)
    (hreop : IncReopens (ownConfig cfgOf nm) secret tolPpm (init ++ [{ inc with own := inc.own ++ [x.ev] }]))
    (htag : TagOk inc.pair x)
    (complete : TcpLayerTopFrameToListen.HandOffsComplete log)
    (handoffTail : ∀ t, x.ev = .entry (.wire (.closed t .handOff)) →
      ∃ listener ∈ (held cs log).listening, listener.takes inc.pair)
    (issChange : TcpLayerTopRecoverable.HandoffIssChange log cs nm inc
      { inc with own := inc.own ++ [x.ev] })
    (hok : let extended : Inc M := { inc with own := inc.own ++ [x.ev] }
      let records := fun n => if n = nm then init ++ [extended] else cs n
      extended.Ok (ownConfig cfgOf nm) secret tolPpm cfg (hostStaleOffer (log ++ [.conn nm x]) records nm extended)
        (hostHandedOff (log ++ [.conn nm x]) records nm extended))
    (hev : EvOk (cfgOf secret).host.mmsSAtOpen cs log (.conn nm x) (cfgOf secret).host.dropListenSynFin)
    (hnot_pass : ∀ t la, x.ev ≠ .entry (.user t (.openPassive la)))
    (htime : ∀ a ∈ log, ∀ ta tb, a.time = some ta → x.ev.time = some tb → ta ≤ tb)
    (huniq_tcb : ∀ nm' p, nm' ≠ nm →
      p ∈ (stateOf (init ++ [{ inc with own := inc.own ++ [x.ev] }])
        ((subLog nm log).length + 1) (awaitsAt nm (log ++ [.conn nm x]))).tcbs →
      p ∉ (recordAt cs log nm').tcbs)
    (hact : ∀ t l b r p, x.ev = .entry (.user t (.openActive l b r)) →
      (x.pair = some p ∨ p = inc.pair) →
      ∀ nm', nm' ≠ nm → p ∉ (recordAt cs log nm').tcbs)
    (notRebuilt : ∀ en, x.ev ≠ .rebuilt en := by
      intro _ h; first | cases h | simp (config := { zetaDelta := true }) at h) :
    HostReads cfgOf secret tolPpm cfg (log ++ [.conn nm x])
      (fun n => if n = nm then init ++ [{ inc with own := inc.own ++ [x.ev] }] else cs n) cookies := by
  obtain ⟨hrecs, hev_all, hopen_ok, huniq_all, hact_all, htoL, hpw, oldHandoffs, cookieOpens⟩ := hreads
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
  have hheld_pre : ∀ k, held cs' (log.take k) = held cs (log.take k) :=
    fun i => held_eq_of_recordAt (fun n _ => hrec_pre i n)
  have records : cs' nm = init ++ [inc'] := ite_eq_left rfl
  have other : ∀ n, n ≠ nm → cs' n = cs n := fun n ne => ite_eq_right ne
  have length : (subLog nm log).length = TcpLayerTopRecoverable.total init + inc.own.length := by
    change (subLog nm log).length = totalOwn init + inc.own.length
    rw [htot, totalOwn_append, totalOwn_cons, totalOwn_nil, Nat.add_zero]
  have currentFrame : ∀ i n, (current (cs' n) (subLog n (log.take i)).length).map TcpLayerTopRecoverable.key =
      (current (cs n) (subLog n (log.take i)).length).map TcpLayerTopRecoverable.key := by
    intro i n
    by_cases named : n = nm
    · subst n
      rw [records, hcs_nm]
      apply TcpLayerTopRecoverable.current_key_extend
      rw [← length]
      exact subLog_length_take_le nm log i
    · rw [other n named]
  have prefixHandoffs : HandOffsOk log cs' := by
    simpa only [List.append_nil] using
      TcpLayerTopRecoverable.handOffsOk_append_extend_own (suffix := []) oldHandoffs complete
        (by simp) hcs_nm records other length (by simp [inc']) currentFrame hrec_pre issChange
  have donorRead : current (cs' nm) (subLog nm log).length = some (inc', inc.log) := by
    rw [records, htot, current_snoc_own_extend_le init inc x.ev (Nat.le_refl _), current_end]
    have afterEarlier : ¬totalOwn (init ++ [inc]) < totalOwn init := by
      rw [totalOwn_append, totalOwn_cons, totalOwn_nil]; omega
    simp [afterEarlier, inc', Conn.log_eq]
  have sameHeld : held cs' log = held cs log := by
    simpa only [List.take_length] using hheld_pre log.length
  have newHandoffs := TcpLayerTopFrameToListen.handOffsOk_append_snoc prefixHandoffs complete
    donorRead (fun t closes => by rw [sameHeld]; exact handoffTail t closes)
  have donorFrame : ∀ i n y t, i + 1 < log.length → log[i]? = some (.conn n y) →
      y.ev = .entry (.wire (.closed t .handOff)) →
      (current (cs' n) (subLog n (log.take i)).length).map
        (fun p => (p.1.pair, p.1.agreed, entries p.2)) =
      (current (cs n) (subLog n (log.take i)).length).map
        (fun p => (p.1.pair, p.1.agreed, entries p.2)) :=
    fun i n _ _ _ _ _ => TcpLayerTopRecoverable.handoffRead_eq_of_current_key (currentFrame i n)
  have prefixFrame : ∀ i < log.length, ∀ n ∈ names (log.take i),
      (recordAt cs' (log.take i) n).listening = (recordAt cs (log.take i) n).listening ∧
      tsForNewAt cs' (log.take i) n = tsForNewAt cs (log.take i) n :=
    fun i _ n _ => ⟨congrArg (·.listening) (hrec_pre i n), hts_pre i n⟩
  have nextOk := recReads_extendLast_preserve_init (suf := [HostEv.conn nm x]) hcs_nm records
    (by rwa [hcs_nm]) (by rwa [hcs_nm]) hok
    (handoff_init_recipient_in_prefix complete (fun i _ _ _ _ after _ _ next => by
      have bound := (List.getElem?_eq_some_iff.mp next).1
      simp only [List.length_append, List.length_singleton] at bound
      omega))
    donorFrame prefixFrame
  rw [records] at nextOk
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, newHandoffs,
    TcpLayerCookie.cookieOpensOk_snoc cookieOpens (fun i _ n _ => hrec_pre i n) (fun _ _ en same => by
      cases same; exact notRebuilt en)⟩⟩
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
      · exact nextOk
    · rcases List.mem_append.mp hn with hn_old | hn_new
      · exact TcpLayerTopFrameToListen.recReads_append_same (hrecs n hn_old)
          (subLog_snoc_ne (Ne.symm hne) log x) (other n hne) donorFrame prefixFrame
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
        (TcpLayerCookie.KeptAlike.of_current (fun n _ => hcurrent_pre i n)).symm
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
        (fun n _ _ => by simpa using (hcurrent_pre log.length n).symm)
        (by simpa using (TcpLayerCookie.KeptAlike.of_current
          (fun n _ => hcurrent_pre log.length n)).symm) hev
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
  -- 7. `ToListenOk`: the extended log has not ended toward LISTEN; every other
  -- record keeps its logs.
  · exact TcpLayerTopFrameToListen.toListenOk_snoc_conn htoL x (fun n hn => by simp [cs', hn])
      (by
        simp only [cs', ↓reduceIte]
        exact TcpLayerTopFrameToListen.listenNext_snoc
          (TcpLayerTopFrameToListen.listenNext_of_last htoL hmem hcs_nm) rfl
          (fun he h => by cases ((hend_ns he).symm.trans h)))
  -- 8. Pairwise timestamps
  · rw [List.pairwise_append]
    refine ⟨hpw, List.pairwise_singleton _ _, fun a ha b hb ta tb hta htb => ?_⟩
    rw [List.mem_singleton] at hb; subst hb
    exact htime a ha ta tb hta htb

end TcpLayerTopHandshakeHostLog
