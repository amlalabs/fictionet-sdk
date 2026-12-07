import RfcFormTcpHost
import TcpLayer.Lemmas.Handshake.Host.Log.HostReadsSnocExistingConn
import TcpLayer.Lemmas.Handshake.Host.Log.HostReadsSnocFreshConn
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin
import TcpLayer.Lemmas.Frame.ToListen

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
open TcpLayerTopFrameToListen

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
    (hev : EvOk cs log (.conn nm x) (cfgOf secret).dropListenSynFin)
    (hnot_pass : ∀ t la, x.ev ≠ .entry (.user t (.openPassive la)))
    (htime : ∀ a ∈ log, ∀ ta tb, a.time = some ta → x.ev.time = some tb → ta ≤ tb)
    (huniq_tcb : ∀ nm' p, nm' ≠ nm →
      p ∈ (stateOf (init ++ [{ inc with own := inc.own ++ [x.ev] }, d])
        ((subLog nm log).length + 1) (awaitsAt nm (log ++ [.conn nm x]))).tcbs →
      p ∉ (recordAt cs log nm').tcbs)
    (hact : ∀ t l b r p, x.ev = .entry (.user t (.openActive l b r)) →
      (x.pair = some p ∨ p = inc.pair) →
      ∀ nm', nm' ≠ nm → p ∉ (recordAt cs log nm').tcbs)
    (hto_end : nextStart ({ inc with own := inc.own ++ [x.ev] } : Inc M).toConn = .listen →
      d.start = .listen) :
    HostReads cfgOf secret tolPpm cfg (log ++ [.conn nm x])
      (fun n => if n = nm then init ++ [{ inc with own := inc.own ++ [x.ev] }, d] else cs n) := by
  obtain ⟨hrecs, hev_all, hopen_ok, huniq_all, hact_all, htoListen, hpw⟩ := hreads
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
  have hcurrent_pre : ∀ k n,
      (current (cs' n) (subLog n (log.take k)).length).map hardIcmpKey =
        (current (cs n) (subLog n (log.take k)).length).map hardIcmpKey := by
    intro k n
    by_cases hn : n = nm
    · subst n
      simp only [cs', ↓reduceIte, hcs_nm]
      have hle : (subLog nm (log.take k)).length ≤ totalOwn (init ++ [inc]) := by
        rw [← htot]; exact subLog_length_take_le nm log k
      rw [current_end_next_le init inc d x.ev hle]
      exact hardIcmpKey_current_snoc_own_extend_le init inc x.ev hle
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
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
      exact evOk_congr (hheld_pre i).symm (fun n _ => (hrec_pre i n).symm)
        (fun n _ _ => (hrec_pre i n).symm)
        (fun n _ => (hts_pre i n).symm) (fun n _ _ => (hts_pre i n).symm)
        (fun n _ _ => (hcurrent_pre i n).symm) (hev_all i e hi)
    · have heq : i = log.length := by
        have hlen := (List.getElem?_eq_some_iff.mp hi).1
        simp only [List.length_append, List.length_singleton] at hlen; omega
      subst heq
      rw [List.getElem?_append_right (Nat.le_refl _)] at hi
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
      exact evOk_congr hheld_log.symm (fun n _ => (hrec_log n).symm)
        (fun n _ _ => (hrec_log n).symm)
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
  -- 7. ToListenOk
  · exact toListenOk_snoc_conn htoListen x (fun n hn => by simp [cs', hn])
      (by
        simp only [cs', ↓reduceIte]
        exact listenNext_snoc_pair (listenNext_of_last htoListen hmem hcs_nm) rfl
          (fun _ h => hto_end h) (fun h => by rw [hd_not_ended] at h; cases h))
  -- 8. Pairwise timestamps
  · rw [List.pairwise_append]
    refine ⟨hpw, List.pairwise_singleton _ _, fun a ha b hb ta tb hta htb => ?_⟩
    rw [List.mem_singleton] at hb; subst hb
    exact htime a ha ta tb hta htb

end TcpLayerTopHandshakeSynRecvHostReads
