import TcpLayerTopHandshakeHostLog

/-! # A record's log ends and the next one starts empty

Pure `RfcFormTcpHost` lemma for the SYN-RECEIVED arrivals that end the
record's connection log and start the next one without own events:

* a passive SYN-RECEIVED returning to LISTEN (`RxAction.toListen`, the next
  log starts `.listen` with `listenCarried`), and
* a SYN-RECEIVED reopened from TIME-WAIT going back to TIME-WAIT
  (`RxAction.toListen` on a reopened log, the next log starts `.resumed`
  with the TIME-WAIT log again).

`hostReads_snoc_end_next` appends the arriving event `x` to the record's last
log `inc` and the next log `d` (with `d.own = []`) after it.
`hostReads_snoc_existing_conn` (`TcpLayerTopHandshakeHostLog`) covers the
events that do not end the log; this is its counterpart for the ones that do.
-/

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopHandshakeHostLog

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvHostReads

/-! ## `Linked`, `PairsLinked`, `current`, `stateOf` with an empty next log -/

theorem linked_snoc_follows {M : Type} (before : Option (Conn M))
    (init : List (Conn M)) (c d : Conn M)
    (h : Linked before (init ++ [c]))
    (hf : Follows (match init.getLast? with | some y => some y | none => before) c d) :
    Linked before (init ++ [c, d]) := by
  induction init generalizing before with
  | nil =>
    simp only [List.nil_append, Linked]
    exact ⟨hf, trivial⟩
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append, Linked] at h ⊢
      exact ⟨h.1, hf, trivial⟩
    | cons b ds =>
      simp only [List.cons_append, Linked] at h ⊢
      have hlast : (a :: b :: ds).getLast? = (b :: ds).getLast? := List.getLast?_cons_cons
      rw [hlast] at hf
      exact ⟨h.1, ih (some a) h.2 hf⟩

theorem pairsLinked_snoc_same {M : Type} (init : List (Inc M)) (c d : Inc M)
    (h : PairsLinked (init ++ [c])) (hp : d.pair = c.pair) :
    PairsLinked (init ++ [c, d]) := by
  induction init with
  | nil =>
    simp only [List.nil_append, PairsLinked]
    exact ⟨Or.inl hp, trivial⟩
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append, PairsLinked] at h ⊢
      exact ⟨h.1, Or.inl hp, trivial⟩
    | cons b ds =>
      simp only [List.cons_append, PairsLinked] at h ⊢
      exact ⟨h.1, ih h.2⟩

theorem totalOwn_snoc_empty {M : Type} (xs : List (Inc M)) (d : Inc M) (hd : d.own = []) :
    totalOwn (xs ++ [d]) = totalOwn xs := by
  rw [totalOwn_append, totalOwn_cons, totalOwn_nil, hd]; rfl

theorem stateOf_append_left {M : Type} (xs ys : List (Inc M)) {k : Nat}
    (hk : k < totalOwn xs) (aw : Option (Lookup.Awaits AddressesRoutes.Address)) :
    stateOf (xs ++ ys) k aw = stateOf xs k aw := by
  unfold stateOf
  rw [current_append_left xs ys hk]

/-- The record's states before the new event do not see the extended log nor
the next one. -/
theorem stateOf_end_next_le {M : Type} (init : List (Inc M)) (inc d : Inc M) (ev : Ev M)
    {k : Nat} (hk : k ≤ totalOwn (init ++ [inc]))
    (aw : Option (Lookup.Awaits AddressesRoutes.Address)) :
    stateOf (init ++ [{ inc with own := inc.own ++ [ev] }, d]) k aw =
      stateOf (init ++ [inc]) k aw := by
  have hlt : k < totalOwn (init ++ [{ inc with own := inc.own ++ [ev] }]) := by
    rw [totalOwn_append, totalOwn_cons, totalOwn_nil] at hk ⊢
    simp only [List.length_append, List.length_singleton]
    omega
  have heq : init ++ [{ inc with own := inc.own ++ [ev] }, d] =
      (init ++ [{ inc with own := inc.own ++ [ev] }]) ++ [d] := by simp
  rw [heq, stateOf_append_left _ [d] hlt aw]
  exact stateOf_snoc_own_extend_le init inc ev hk aw

theorem current_end_next_le {M : Type} (init : List (Inc M)) (inc d : Inc M) (ev : Ev M)
    {k : Nat} (hk : k ≤ totalOwn (init ++ [inc])) :
    current (init ++ [{ inc with own := inc.own ++ [ev] }, d]) k =
      current (init ++ [{ inc with own := inc.own ++ [ev] }]) k := by
  have hlt : k < totalOwn (init ++ [{ inc with own := inc.own ++ [ev] }]) := by
    rw [totalOwn_append, totalOwn_cons, totalOwn_nil] at hk ⊢
    simp only [List.length_append, List.length_singleton]
    omega
  have heq : init ++ [{ inc with own := inc.own ++ [ev] }, d] =
      (init ++ [{ inc with own := inc.own ++ [ev] }]) ++ [d] := by simp
  rw [heq, current_append_left _ [d] hlt]

theorem incAt_end_next {M : Type} (init : List (Inc M)) (inc d : Inc M) (ev : Ev M)
    {k : Nat} (hk : k < totalOwn (init ++ [{ inc with own := inc.own ++ [ev] }])) :
    incAt (init ++ [{ inc with own := inc.own ++ [ev] }, d]) k =
      incAt (init ++ [{ inc with own := inc.own ++ [ev] }]) k := by
  have heq : init ++ [{ inc with own := inc.own ++ [ev] }, d] =
      (init ++ [{ inc with own := inc.own ++ [ev] }]) ++ [d] := by simp
  rw [heq, incAt_append_left _ [d] hk]

/-! ## `EvOk` depends only on what the records hold -/

private theorem evOk_congr' {M : Type} {cs1 cs2 : Nat → List (Inc M)} {pre : List (HostEv M)}
    {e : HostEv M}
    (hheld : held cs1 pre = held cs2 pre)
    (hrec : ∀ n, recordAt cs1 pre n = recordAt cs2 pre n)
    (hts : ∀ n, tsForNewAt cs1 pre n = tsForNewAt cs2 pre n) :
    EvOk cs1 pre e → EvOk cs2 pre e := by
  intro hev
  cases e with
  | conn n x =>
    have hr := hrec n
    rcases x with ⟨xp, xo, xev⟩
    unfold EvOk at hev ⊢
    dsimp only at hev ⊢
    cases xev with
    | entry ent =>
      cases ent with
      | received r m =>
        cases xp with
        | none => exact hev
        | some p =>
          obtain ⟨w, hdisp, hhold, hlis⟩ := hev
          refine ⟨w, by rwa [← hheld], ?_, by rw [← hts n]; exact hlis⟩
          cases w with
          | tcb q => unfold Holds at hhold ⊢; rwa [← hr]
          | listen l => unfold Holds at hhold ⊢; rwa [← hr]
          | _ => exact hhold
      | icmp t ie =>
        obtain ⟨p, hpr, hqp, hhold, hpq⟩ := hev
        refine ⟨p, hpr, hqp, ?_, hpq⟩
        unfold Holds at hhold ⊢; rwa [← hr]
      | _ => exact hev
    | dropped t bs e' =>
      cases xp with
      | none => exact hev
      | some p => unfold Holds at hev ⊢; rwa [← hr]
    | reset t bs e' =>
      cases xp with
      | none => exact hev
      | some p => unfold Holds at hev ⊢; rwa [← hr]
  | closed t a r =>
    unfold EvOk at hev ⊢
    rwa [← hheld]
  | listen t n a r =>
    unfold EvOk at hev ⊢
    obtain ⟨h1, h2, h3, l, hdisp, hhold, hok⟩ := hev
    refine ⟨h1, h2, h3, l, by rwa [← hheld], ?_, by rw [← hts n]; exact hok⟩
    unfold Holds at hhold ⊢; rwa [← hrec n]
  | ignored t a =>
    unfold EvOk at hev ⊢
    rwa [← hheld]
  | discarded t src dst s e' => exact hev
  | refused t l la why => exact hev

/-- The host events before record `nm`'s event just appended are the log
before it. -/
theorem hostPrefixAt_snoc_self {M : Type} (nm : Nat) (log : List (HostEv M)) (x : Tagged M) :
    hostPrefixAt nm (log ++ [.conn nm x]) ((subLog nm log).length + 1) = log := by
  induction log with
  | nil => simp [hostPrefixAt, subLog]
  | cons e rest ih =>
    cases e
    case conn n y =>
      by_cases hn : n = nm
      · subst hn
        have hk : ¬ ((subLog n rest).length + 1 + 1 ≤ 1) := by omega
        simp only [List.cons_append, hostPrefixAt, subLog, ↓reduceIte, List.length_cons, hk,
          Nat.add_sub_cancel, ih]
      · simp only [List.cons_append, hostPrefixAt, subLog, hn, ↓reduceIte, ih]
    all_goals simp only [List.cons_append, hostPrefixAt, subLog, ih]

/-! ## `hostReads_snoc_end_next` -/

/-- Record `nm`'s connection logs are `init ++ [inc]`. Appending its event
`x` to `inc` (giving `inc'`) and the next log `d`, which `inc'` is followed by
(`Follows`) and which has no own events yet, keeps the host reading, given that
both logs meet the connection's rules and that `x` meets the host's arrival
rules. -/
theorem hostReads_snoc_end_next {Secret M : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (HostEv M)} {cs : Nat → List (Inc M)}
    (hreads : HostReads cfgOf secret tolPpm cfg log cs)
    (nm : Nat) (x : Tagged M) (init : List (Inc M)) (inc d : Inc M)
    (hmem : nm ∈ names log)
    (hcs_nm : cs nm = init ++ [inc])
    (hd_own : d.own = [])
    (hfol : Follows (init.getLast?.map Inc.toConn)
      ({ inc with own := inc.own ++ [x.ev] } : Inc M).toConn d.toConn)
    (hd_pair : d.pair = inc.pair)
    (hd_not_ended : ended d.proto = false)
    (hreop : IncReopens cfgOf secret tolPpm (init ++ [{ inc with own := inc.own ++ [x.ev] }, d]))
    (htag : TagOk inc.pair x)
    (hok : ({ inc with own := inc.own ++ [x.ev] } : Inc M).Ok cfgOf secret tolPpm cfg)
    (hok_d : d.Ok cfgOf secret tolPpm cfg)
    (hev : EvOk cs log (.conn nm x))
    (hnot_pass : ∀ t la, x.ev ≠ .entry (.user t (.openPassive la)))
    (htime : ∀ a ∈ log, ∀ ta tb, a.time = some ta → x.ev.time = some tb → ta ≤ tb)
    (huniq_tcb : ∀ nm' p, nm' ≠ nm →
      p ∈ (stateOf (init ++ [{ inc with own := inc.own ++ [x.ev] }, d])
        ((subLog nm log).length + 1) (awaitsAt nm (log ++ [.conn nm x]))).tcbs →
      p ∉ (recordAt cs log nm').tcbs)
    (hact : ∀ t l b r p, x.ev = .entry (.user t (.openActive l b r)) →
      (x.pair = some p ∨ p = inc.pair) →
      ∀ nm', nm' ≠ nm → p ∉ (recordAt cs log nm').tcbs)
    (hlist_end : ∀ aw ∈ (stateOf (init ++ [{ inc with own := inc.own ++ [x.ev] }, d])
        ((subLog nm log).length + 1) (awaitsAt nm (log ++ [.conn nm x]))).listening,
      ∀ nm', nm' ≠ nm → ∀ aw' ∈ (recordAt cs log nm').listening,
        awaitsOverlap aw aw' = false ∧ awaitsOverlap aw' aw = false)
    (hto_end : nextStart ({ inc with own := inc.own ++ [x.ev] } : Inc M).toConn = .listen →
      (d.start = .fresh ↔ ∃ aw, awaitsAt nm log = some aw ∧ otherListenerAt cs log nm aw) ∧
      (d.start = .listen ↔ ¬ ∃ aw, awaitsAt nm log = some aw ∧ otherListenerAt cs log nm aw)) :
    HostReads cfgOf secret tolPpm cfg (log ++ [.conn nm x])
      (fun n => if n = nm then init ++ [{ inc with own := inc.own ++ [x.ev] }, d] else cs n) := by
  obtain ⟨hrecs, hev_all, hopen_ok, huniq_all, hact_all, hlistUniq, htoListen, hpw⟩ := hreads
  set inc' : Inc M := { inc with own := inc.own ++ [x.ev] }
  set cs' : Nat → List (Inc M) := fun n => if n = nm then init ++ [inc', d] else cs n
  have hrec_nm := hrecs nm hmem
  rw [hcs_nm] at hrec_nm
  obtain ⟨hfirst, hlink, hplink, _, _, hflat, hpw_sub, htag_sub, hok_sub⟩ := hrec_nm
  have htot : (subLog nm log).length = totalOwn (init ++ [inc]) := by
    have hlen := congrArg List.length hflat
    simpa [totalOwn] using hlen
  have htot' : totalOwn (init ++ [inc']) = totalOwn (init ++ [inc]) + 1 := by
    simp only [totalOwn_append, totalOwn_cons, totalOwn_nil, inc', List.length_append,
      List.length_singleton]
    omega
  have hrec_pre : ∀ k, ∀ n, recordAt cs' (log.take k) n = recordAt cs (log.take k) n := by
    intro k n
    unfold recordAt
    by_cases hn : n = nm
    · subst n
      simp only [cs', ↓reduceIte, hcs_nm]
      have hle : (subLog nm (log.take k)).length ≤ totalOwn (init ++ [inc]) := by
        rw [← htot]; exact subLog_length_take_le nm log k
      exact stateOf_end_next_le init inc d x.ev hle (awaitsAt nm (log.take k))
    · simp [cs', hn]
  have hts_pre : ∀ k, ∀ n, tsForNewAt cs' (log.take k) n = tsForNewAt cs (log.take k) n := by
    intro k n
    unfold tsForNewAt
    by_cases hn : n = nm
    · subst n
      simp only [cs', ↓reduceIte, hcs_nm]
      have hle : (subLog nm (log.take k)).length ≤ totalOwn (init ++ [inc]) := by
        rw [← htot]; exact subLog_length_take_le nm log k
      rw [current_end_next_le init inc d x.ev hle]
      exact tsForNew_current_snoc_own_extend_le init inc x.ev hle
    · simp [cs', hn]
  have hheld_pre : ∀ k, held cs' (log.take k) = held cs (log.take k) := by
    intro k
    unfold held
    congr 1
    · apply List.flatMap_congr; intro n _; rw [hrec_pre k n]
    · apply List.flatMap_congr; intro n _; rw [hrec_pre k n]
  have hrec_log : ∀ n, recordAt cs' log n = recordAt cs log n := by
    intro n; simpa using hrec_pre log.length n
  have hheld_log : held cs' log = held cs log := by simpa using hheld_pre log.length
  have hr_ne : ∀ n, n ≠ nm → recordAt cs' (log ++ [.conn nm x]) n = recordAt cs log n := by
    intro n hn
    simp [recordAt, cs', hn, subLog_snoc_ne (Ne.symm hn), awaitsAt_snoc_ne (Ne.symm hn)]
  have hr_nm : recordAt cs' (log ++ [.conn nm x]) nm =
      stateOf (init ++ [inc', d]) ((subLog nm log).length + 1) (awaitsAt nm (log ++ [.conn nm x])) := by
    simp [recordAt, cs', subLog_snoc_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
          exact ⟨inc', [d], rfl, hst, hcr⟩
        | cons a ds =>
          rcases hfirst with ⟨c, rest, heq, hst, hcr⟩
          simp only [List.cons_append, List.cons.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          exact ⟨a, ds ++ [inc', d], rfl, hst, hcr⟩
      · have h1 : Linked none (init.map Inc.toConn ++ [inc'.toConn]) := by
          rw [List.map_append] at hlink
          simpa [Inc.toConn, inc'] using
            linked_snoc_own_extend none (init.map Inc.toConn) inc.toConn x.ev hlink
        have h2 := linked_snoc_follows none (init.map Inc.toConn) inc'.toConn d.toConn h1
          (by
            rw [List.getLast?_map]
            cases hl : init.getLast? with
            | none => rw [hl] at hfol; exact hfol
            | some y => rw [hl] at hfol; exact hfol)
        simpa [List.map_append] using h2
      · exact pairsLinked_snoc_same init inc' d (pairsLinked_snoc_own_extend init inc x.ev hplink)
          hd_pair
      · intro c hc
        have hc' : c = d := by
          have : (init ++ [inc', d]).getLast? = some d := by simp
          rw [this] at hc; exact (Option.some.inj hc).symm
        subst hc'
        intro hend; rw [hd_not_ended] at hend; cases hend
      · rw [List.map_append, hflat]
        simp [inc', hd_own]
      · simp only [List.map_append, List.map_singleton]
        rw [List.pairwise_append]
        refine ⟨hpw_sub, List.pairwise_singleton _ _, fun a ha b hb ta tb hta htb => ?_⟩
        rw [List.mem_singleton] at hb; subst hb
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
        exact htime (.conn nm y) (mem_conn_of_mem_subLog hy) ta tb hta htb
      · intro k y hk
        have hk_lt : k < totalOwn (init ++ [inc']) := by
          have hlen := (List.getElem?_eq_some_iff.mp hk).1
          simp only [List.length_append, List.length_singleton] at hlen
          omega
        rw [incAt_end_next init inc d x.ev hk_lt]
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
        · rcases List.mem_cons.mp hcl with rfl | hcd
          · exact hok
          · rw [List.mem_singleton] at hcd; subst hcd; exact hok_d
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
      exact evOk_congr' (hheld_pre i).symm (fun n => (hrec_pre i n).symm)
        (fun n => (hts_pre i n).symm) (hev_all i e hi)
    · have heq : i = log.length := by
        have hlen := (List.getElem?_eq_some_iff.mp hi).1
        simp only [List.length_append, List.length_singleton] at hlen; omega
      subst heq
      rw [List.getElem?_append_right (Nat.le_refl _)] at hi
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
      exact evOk_congr' hheld_log.symm (fun n => (hrec_log n).symm)
        (fun n => by simpa using (hts_pre log.length n).symm) hev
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
        have hle : (subLog nm (log.take i)).length ≤ totalOwn (init ++ [inc]) := by
          rw [← htot]; exact subLog_length_take_le nm log i
        have hcur_end := current_end_next_le init inc d x.ev hle
        rw [hcs_nm] at hcur
        have hcur' := current_snoc_own_extend_le init inc x.ev hle
        rw [hcur] at hcur'
        simp only [Option.map_some] at hcur'
        by_cases hlt_init : (subLog nm (log.take i)).length < totalOwn init
        · simp only [hlt_init, ↓reduceIte] at hcur'
          exact ⟨nm, hn, c, evs, by simp only [cs', ↓reduceIte]; exact hcur_end.trans hcur',
            hend, hns, hnr, hdisj⟩
        · simp only [hlt_init, ↓reduceIte] at hcur'
          have hge_init : totalOwn init ≤ (subLog nm (log.take i)).length := by omega
          rw [current_append_right init [inc] (by simp) hge_init] at hcur
          simp only [current, Option.some.injEq, Prod.mk.injEq] at hcur
          obtain ⟨rfl, rfl⟩ := hcur
          exact ⟨nm, hn, inc', _, by simp only [cs', ↓reduceIte]; exact hcur_end.trans hcur',
            hend, hns, hnr, hdisj⟩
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
            stateOf (init ++ [inc', d]) ((subLog nm log).length + 1)
              (awaitsAt nm (log ++ [.conn nm x])) := by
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
              stateOf (init ++ [inc', d]) ((subLog nm log).length + 1)
                (awaitsAt nm (log ++ [.conn nm x])) := by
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
      have hp' : y.pair = some p ∨
          ∃ c, incAt (cs n) (subLog n (log.take i)).length = some c ∧ c.pair = p := by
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
            have hk_lt : (subLog nm (log.take i)).length < totalOwn (init ++ [inc']) := by
              rw [htot']; omega
            rw [incAt_end_next init inc d x.ev hk_lt] at hc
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
      rw [hrec_log]
      have hp' : x.pair = some p ∨ p = inc.pair := by
        rcases hp with hx | ⟨c, hc, hcp⟩
        · exact Or.inl hx
        · simp only [cs', ↓reduceIte] at hc
          have hk_lt : (subLog nm log).length < totalOwn (init ++ [inc']) := by
            rw [htot', htot]; omega
          rw [incAt_end_next init inc d x.ev hk_lt] at hc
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
  -- 6. Listener uniqueness
  · intro i n1 n2 aw1 aw2 hne h1 h2
    by_cases hle : i ≤ log.length
    · rw [List.take_append_of_le_length hle] at h1 h2
      rw [hrec_pre i n1] at h1
      rw [hrec_pre i n2] at h2
      exact hlistUniq i n1 n2 aw1 aw2 hne h1 h2
    · have hge : (log ++ [HostEv.conn nm x]).length ≤ i := by simp; omega
      rw [List.take_of_length_le hge] at h1 h2
      have hold : ∀ n aw, n ≠ nm → aw ∈ (recordAt cs' (log ++ [.conn nm x]) n).listening →
          aw ∈ (recordAt cs (log.take log.length) n).listening := by
        intro n aw hn h
        rw [hr_ne n hn] at h
        simpa using h
      by_cases h1n : n1 = nm
      · subst h1n
        have hn2 : n2 ≠ n1 := Ne.symm hne
        rw [hr_nm] at h1
        rw [hr_ne n2 hn2] at h2
        exact (hlist_end aw1 h1 n2 hn2 aw2 h2).1
      · by_cases h2n : n2 = nm
        · subst h2n
          rw [hr_nm] at h2
          rw [hr_ne n1 h1n] at h1
          exact (hlist_end aw2 h2 n1 h1n aw1 h1).2
        · exact hlistUniq log.length n1 n2 aw1 aw2 hne (hold n1 aw1 h1n h1) (hold n2 aw2 h2n h2)
  -- 7. ToListenOk
  · intro n hn idx c hget hend hns
    have hn_log : n ∈ names log := by
      rw [names_append] at hn
      rcases List.mem_append.mp hn with h | h
      · exact h
      · simp only [names, List.mem_singleton] at h
        rw [h]; exact hmem
    have hrec_n := hrecs n hn_log
    have hblocked_eq : ∀ (k : Nat), 1 ≤ k → k ≤ (subLog n log).length →
        ((∃ aw, awaitsAt n (hostPrefixAt n (log ++ [.conn nm x]) k) = some aw ∧
          otherListenerAt cs' (hostPrefixAt n (log ++ [.conn nm x]) k) n aw) ↔
        (∃ aw, awaitsAt n (hostPrefixAt n log k) = some aw ∧
          otherListenerAt cs (hostPrefixAt n log k) n aw)) := by
      intro k hk1 hkle
      rw [hostPrefixAt_append_left n log [.conn nm x] k hk1 hkle]
      obtain ⟨m, _, htk⟩ := hostPrefixAt_eq_take n log k
      rw [htk]
      constructor
      · rintro ⟨aw, haw, nm', hnm', hne', aw', hmem', hov⟩
        exact ⟨aw, haw, nm', hnm', hne', aw', by rwa [← hrec_pre m nm'], hov⟩
      · rintro ⟨aw, haw, nm', hnm', hne', aw', hmem', hov⟩
        exact ⟨aw, haw, nm', hnm', hne', aw', by rwa [hrec_pre m nm'], hov⟩
    have hkle_of : ∀ (ys : List (Inc M)) (j : Nat), cs n = ys →
        (ys.take (j + 1)).foldl (fun acc y => acc + y.own.length) 0 ≤ (subLog n log).length := by
      intro ys j hys
      rw [foldl_own_length_eq, Nat.zero_add]
      have hm := congrArg List.length hrec_n.2.2.2.2.2.1
      simp only [List.length_map] at hm
      rw [hm, hys]
      conv_rhs => rw [← List.take_append_drop (j + 1) ys]
      simp only [List.map_append, List.flatten_append, List.length_append]
      omega
    by_cases heqn : n = nm
    · subst n
      simp only [cs', ↓reduceIte] at hget ⊢
      by_cases hidx : idx < init.length
      · have hget_old : (cs nm)[idx]? = some c := by
          rw [hcs_nm, List.getElem?_append_left hidx]
          rwa [List.getElem?_append_left hidx] at hget
        have htake_eq : (init ++ [inc', d]).take (idx + 1) = (cs nm).take (idx + 1) := by
          rw [hcs_nm, List.take_append_of_le_length (by omega),
            List.take_append_of_le_length (by omega)]
        have hk1 : 1 ≤ ((cs nm).take (idx + 1)).foldl (fun acc x => acc + x.own.length) 0 :=
          foldl_own_length_pos_of_ended hrec_n.1 hrec_n.2.1 hget_old hend
        have h0 := htoListen nm hn_log idx c hget_old hend hns
        have hbe := hblocked_eq _ hk1 (hkle_of (cs nm) idx rfl)
        rw [htake_eq]
        by_cases hnext_lt : idx + 1 < init.length
        · have h1 : (init ++ [inc', d])[idx + 1]? = (cs nm)[idx + 1]? := by
            rw [hcs_nm, List.getElem?_append_left hnext_lt, List.getElem?_append_left hnext_lt]
          rw [h1]
          cases h2 : (cs nm)[idx + 1]? with
          | none => rw [h2] at h0; exact hbe.mpr h0
          | some d' =>
            rw [h2] at h0
            exact ⟨h0.1.trans hbe.symm, h0.2.trans (not_congr hbe.symm)⟩
        · have hidx_eq : idx + 1 = init.length := by omega
          have h1 : (init ++ [inc', d])[idx + 1]? = some inc' := by
            rw [hidx_eq, List.getElem?_append_right (le_refl _)]; simp
          have h2 : (cs nm)[idx + 1]? = some inc := by
            rw [hcs_nm, hidx_eq, List.getElem?_append_right (le_refl _)]; simp
          rw [h1]; rw [h2] at h0
          exact ⟨h0.1.trans hbe.symm, h0.2.trans (not_congr hbe.symm)⟩
      · have hlt := (List.getElem?_eq_some_iff.mp hget).1
        simp only [List.length_append, List.length_cons, List.length_nil] at hlt
        by_cases hidx' : idx = init.length
        · subst hidx'
          have hci : (init ++ [inc', d])[init.length]? = some inc' := by simp
          rw [hci] at hget
          cases hget
          have htake : (init ++ [inc', d]).take (init.length + 1) = init ++ [inc'] := by
            rw [show init ++ [inc', d] = (init ++ [inc']) ++ [d] by simp]
            exact List.take_left' (by simp)
          have hk : ((init ++ [inc', d]).take (init.length + 1)).foldl
              (fun acc x => acc + x.own.length) 0 = (subLog nm log).length + 1 := by
            rw [htake, foldl_own_length_eq, Nat.zero_add]
            have h3 : ((init ++ [inc']).map fun x => x.own).flatten.length =
                totalOwn (init ++ [inc']) := rfl
            rw [h3, htot', htot]
          have hnext : (init ++ [inc', d])[init.length + 1]? = some d := by simp
          rw [hk, hnext, hostPrefixAt_snoc_self]
          have hB : (∃ aw, awaitsAt nm log = some aw ∧ otherListenerAt cs' log nm aw) ↔
              (∃ aw, awaitsAt nm log = some aw ∧ otherListenerAt cs log nm aw) := by
            have hr := hrec_pre log.length
            simp only [List.take_length] at hr
            constructor
            · rintro ⟨aw, haw, nm', hnm', hne', aw', hmem', hov⟩
              exact ⟨aw, haw, nm', hnm', hne', aw', by rwa [← hr nm'], hov⟩
            · rintro ⟨aw, haw, nm', hnm', hne', aw', hmem', hov⟩
              exact ⟨aw, haw, nm', hnm', hne', aw', by rwa [hr nm'], hov⟩
          obtain ⟨h1, h2⟩ := hto_end hns
          exact ⟨h1.trans hB.symm, h2.trans (not_congr hB.symm)⟩
        · have hidx2 : idx = init.length + 1 := by omega
          subst hidx2
          have hd' : (init ++ [inc', d])[init.length + 1]? = some d := by simp
          rw [hd'] at hget
          cases hget
          rw [hd_not_ended] at hend
          cases hend
    · simp only [cs', heqn, ↓reduceIte] at hget ⊢
      have hk1 : 1 ≤ ((cs n).take (idx + 1)).foldl (fun acc x => acc + x.own.length) 0 :=
        foldl_own_length_pos_of_ended hrec_n.1 hrec_n.2.1 hget hend
      have h0 := htoListen n hn_log idx c hget hend hns
      have hbe := hblocked_eq _ hk1 (hkle_of (cs n) idx rfl)
      cases h2 : (cs n)[idx + 1]? with
      | none => rw [h2] at h0; exact hbe.mpr h0
      | some d' =>
        rw [h2] at h0
        exact ⟨h0.1.trans hbe.symm, h0.2.trans (not_congr hbe.symm)⟩
  -- 8. Pairwise timestamps
  · rw [List.pairwise_append]
    refine ⟨hpw, List.pairwise_singleton _ _, fun a ha b hb ta tb hta htb => ?_⟩
    rw [List.mem_singleton] at hb; subst hb
    exact htime a ha ta tb hta htb

end TcpLayerTopHandshakeSynRecvHostReads
