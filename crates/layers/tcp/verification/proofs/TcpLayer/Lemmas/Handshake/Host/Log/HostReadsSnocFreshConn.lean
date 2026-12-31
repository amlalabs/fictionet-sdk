import RfcFormTcpHost
import RfcFormTcpHost.Facts4
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin
import TcpLayer.Lemmas.Frame.ToListen
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.Cookie.OpensFrame
import TcpLayer.Lemmas.Cookie.KeptAlike

open TcpProtoSpec TcpProtoSpec.HostForm

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeHostLog

/-- A cleared RTT estimate in a connection log must come from an actual event of the
record. Reopen only synthesizes a received segment. -/
theorem rtt_cleared_origin {Secret M : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {tolerance : Nat} {cfg : EndpointConfig}
    {log : List (Tagged M)} {incs : List (Inc M)} {inc : Inc M} {t : Nat}
    {staleOffer : Inc M → Nat → List (Option Bool)} {handedOff : Inc M → Bool}
    (reads : RecReads cfgOf secret tolerance cfg log incs staleOffer handedOff) (present : inc ∈ incs)
    (wireClose : Entry.rttCleared t ∈ entries inc.log) :
    ∃ event ∈ log, event.ev = .entry (.rttCleared t) := by
  by_contra absent
  have own : ∀ c ∈ incs, Ev.entry (.rttCleared t) ∉ c.own := by
    intro c member bad
    have flattened : Ev.entry (.rttCleared t) ∈ (incs.map fun d => d.own).flatten :=
      List.mem_flatten.mpr ⟨c.own, List.mem_map.mpr ⟨c, member, rfl⟩, bad⟩
    rw [← reads.2.2.2.2.2.1] at flattened
    exact absent (List.mem_map.mp flattened)
  have carried : ∀ c rest, incs = c :: rest → Ev.entry (.rttCleared t) ∉ c.carried := by
    intro c rest shape
    obtain ⟨first, tail, tracked, _, empty⟩ := reads.1
    rw [shape] at tracked
    cases tracked
    rw [empty]
    simp
  obtain ⟨k, atK⟩ := List.mem_iff_getElem?.mp present
  exact linked_no_rtt_cleared none incs reads.2.1 (fun _ impossible => by cases impossible)
    own carried inc present
    (rtt_cleared_mem_of_entries (TcpProtoSpec.HostCalls.Uniq.rebuilt_rttCleared_not_mem reads atK) wireClose)

#print axioms rtt_cleared_origin

theorem evOk_congr {mmsS : TcpProtoSpec.IpVersion → Nat} {M : Type} {cs1 cs2 : Nat → List (Inc M)} {pre : List (HostEv M)}
    {e : HostEv M}
    (hheld : held cs1 pre = held cs2 pre)
    (hrec : ∀ n, n ∈ names pre → recordAt cs1 pre n = recordAt cs2 pre n)
    (hconn : ∀ n x, e = .conn n x → recordAt cs1 pre n = recordAt cs2 pre n)
    (hts : ∀ n, n ∈ names pre → tsForNewAt cs1 pre n = tsForNewAt cs2 pre n)
    (hts_conn : ∀ n x, e = .conn n x → tsForNewAt cs1 pre n = tsForNewAt cs2 pre n)
    (hcurrent : ∀ n x, e = .conn n x →
      (current (cs1 n) (subLog n pre).length).map hardIcmpKey =
        (current (cs2 n) (subLog n pre).length).map hardIcmpKey)
    (hkept : TcpLayerCookie.KeptAlike cs1 cs2 pre)
    {dropSynFin : Bool} {ck : Option Cookie.Keyed} :
    EvOk mmsS cs1 pre e dropSynFin ck → EvOk mmsS cs2 pre e dropSynFin ck := by
  intro hev
  cases e with
  | conn n x =>
    have hr := hconn n x rfl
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
          refine ⟨w, by rwa [← hheld], ?_, hlis⟩
          cases w with
          | tcb q => unfold Holds at hhold ⊢; rwa [← hr]
          | listen l => unfold Holds at hhold ⊢; rwa [← hr]
          | _ => exact hhold
      | icmp t ie =>
        obtain ⟨p, hpr, hqp, hhold, hpq⟩ := hev
        refine ⟨p, hpr, hqp, ?_, hpq⟩
        unfold Holds at hhold ⊢; rwa [← hr]
      | wire event =>
        cases event with
        | closed t cause =>
          cases cause with
          | hardIcmp passive => exact hardIcmpCloseOk_congr (hcurrent n _ rfl) hev
          | _ => exact hev
        | _ => exact hev
      | _ => exact hev
    | dropped t bs e' =>
      cases xp with
      | none => exact hev
      | some p => unfold Holds at hev ⊢; rwa [← hr]
    | reset t bs e' =>
      cases xp with
      | none => exact hev
      | some p => unfold Holds at hev ⊢; rwa [← hr]
    | rebuilt _ => exact hev
  | closed t a r =>
    unfold EvOk at hev ⊢
    rwa [← hheld]
  | listen t n a r =>
    unfold EvOk at hev ⊢
    obtain ⟨h1, h2, h3, l, hdisp, hhold, hok⟩ := hev
    have hn_mem : n ∈ names pre := by
      unfold Holds recordAt stateOf at hhold
      cases hc : current (cs1 n) (subLog n pre).length with
      | none => rw [hc] at hhold; simp at hhold
      | some p =>
        rcases p with ⟨c, lv⟩
        rw [hc] at hhold; dsimp only at hhold
        split at hhold
        · simp at hhold
        · split at hhold
          · split at hhold
            · cases haw : awaitsAt n pre with
              | none => rw [haw] at hhold; simp at hhold
              | some w => exact mem_names_of_awaitsAt_some haw
            · split at hhold <;> simp at hhold
          · simp at hhold
    refine ⟨h1, h2, h3, l, by rwa [← hheld], ?_, by rw [← hts n hn_mem]; exact hok⟩
    unfold Holds at hhold ⊢; rwa [← hrec n hn_mem]
  | ignored t a =>
    unfold EvOk at hev ⊢
    rwa [← hheld]
  | discarded t src dst s e' => exact hev
  | refused t l la why => exact hev
  | cookie t a diffserv r =>
    unfold EvOk at hev ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hev
    exact ⟨h1, h2, h3, h4, by rwa [← hheld], by rwa [← hheld], by rwa [← hkept.kept],
      by simpa only [hkept.service] using h8⟩
  | cookieHeld t a =>
    unfold EvOk at hev ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hev
    exact ⟨h1, h2, h3, by rwa [← hheld], by rwa [← hheld], by rwa [← hkept.kept], h7⟩
  | dropped t a why =>
    cases why with
    | mappedSyn =>
      unfold EvOk at hev ⊢
      rwa [← hheld, ← hkept.kept]

/-! ## `hostReads_snoc_fresh_conn`: append `.conn nm x` for fresh `nm ∉ names log` -/

theorem hostReads_snoc_fresh_conn {cookies : Option TcpProtoSpec.Cookie.Tag} {Secret M : Type}
    {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (HostEv M)} {cs : Nat → List (Inc M)}
    (hreads : HostReads cfgOf secret tolPpm cfg log cs cookies)
    (nm : Nat) (x : Tagged M) (inc : Inc M)
    (hfresh : nm ∉ names log)
    (hstart : inc.start = .fresh) (hcar : inc.carried = []) (hown : inc.own = [x.ev])
    (hend_ns : ended inc.proto = true → nextStart inc.toConn = .fresh)
    (htag : TagOk inc.pair x)
    (hok : inc.Ok (ownConfig cfgOf nm) secret tolPpm cfg)
    (hev : EvOk (cfgOf secret).host.mmsSAtOpen (fun n => if n = nm then [inc] else cs n) log (.conn nm x) (cfgOf secret).host.dropListenSynFin)
    (htime : ∀ a ∈ log, ∀ ta tb, a.time = some ta → x.ev.time = some tb → ta ≤ tb)
    (huniq_tcb : ∀ nm' p, nm' ≠ nm →
      p ∈ (stateOf [inc] 1 (awaitsAt nm (log ++ [.conn nm x]))).tcbs →
      p ∉ (recordAt cs log nm').tcbs)
    (hact : ∀ t l b r p, x.ev = .entry (.user t (.openActive l b r)) →
      (x.pair = some p ∨ p = inc.pair) →
      ∀ nm', nm' ≠ nm → p ∉ (recordAt cs log nm').tcbs)
    (complete : TcpLayerTopFrameToListen.HandOffsComplete log)
    (notHandoff : ∀ t, x.ev ≠ .entry (.wire (.closed t .handOff)))
    (hnorb : ∀ en, x.ev ≠ .rebuilt en := by
      intro _ h; first | cases h | simp (config := { zetaDelta := true }) at h) :
    HostReads cfgOf secret tolPpm cfg (log ++ [.conn nm x])
      (fun n => if n = nm then [inc] else cs n) cookies := by
  obtain ⟨hrecs, hev_all, hopen_ok, huniq_all, hact_all, htoL, hpw, handoffs, cookieOpens⟩ := hreads
  set cs' : Nat → List (Inc M) := fun n => if n = nm then [inc] else cs n
  have hrec_ne : ∀ pre n, n ≠ nm → recordAt cs' pre n = recordAt cs pre n := by
    intro pre n hne; simp [recordAt, cs', hne]
  have other : ∀ n ∈ names log, cs' n = cs n := by
    intro n hn
    have hne : n ≠ nm := fun he => hfresh (he ▸ hn)
    simp [cs', hne]
  have notHandoffEvent : ∀ n y t, HostEv.conn n y ∈ [.conn nm x] →
      y.ev ≠ .entry (.wire (.closed t .handOff)) := by
    intro n y t member
    obtain rfl := (HostEv.conn.inj (List.mem_singleton.mp member)).2
    exact notHandoff t
  have hrec_nm_pre : ∀ k, recordAt cs' (log.take k) nm = ⟨[], []⟩ := by
    intro k
    have hnf : nm ∉ names (log.take k) := fun hm => hfresh (mem_names_take hm)
    have hsub : subLog nm (log.take k) = [] := subLog_eq_nil_of_not_mem_names hnf
    have haw : awaitsAt nm (log.take k) = none := by simp [awaitsAt, hsub]
    simp [recordAt, cs', hsub, haw, stateOf_singleton_zero_empty inc hcar]
  have hheld_pre : ∀ k, held cs' (log.take k) = held cs (log.take k) := by
    intro k
    apply held_eq_of_recordAt
    intro n named
    exact hrec_ne (log.take k) n (fun equal => hfresh (equal ▸ mem_names_take named))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  -- 1. RecReads for all n ∈ names (log ++ [.conn nm x])
  · intro n hn
    rw [names_append] at hn
    rcases List.mem_append.mp hn with hn_old | hn_new
    · have hne : n ≠ nm := fun he => hfresh (he ▸ hn_old)
      refine TcpLayerTopFrameToListen.recReads_append_same (hrecs n hn_old)
        (subLog_snoc_ne (Ne.symm hne) log x) (other n hn_old) ?_ ?_
      · intro i donor y t _ hy _
        rw [other donor (mem_names_of_getElem?_conn hy)]
      · intro i _ m named
        have oldName := mem_names_take named
        exact ⟨congrArg (·.listening) (hrec_ne (log.take i) m
          (fun equal => hfresh (equal ▸ oldName))), by simp [tsForNewAt, other m oldName]⟩
    · simp only [names, List.mem_singleton] at hn_new
      subst n
      simp only [cs', ↓reduceIte]
      have hsub : subLog nm (log ++ [.conn nm x]) = [x] := by
        rw [subLog_snoc_eq, subLog_eq_nil_of_not_mem_names hfresh]; rfl
      rw [hsub]
      refine ⟨⟨inc, [], rfl, hstart, hcar⟩, trivial, trivial, trivial, ?_, ?_, ?_, ?_, ?_⟩
      · intro c hc; simp at hc; subst hc; exact fun he => Or.inl (hend_ns he)
      · simp [hown]
      · exact List.pairwise_singleton _ _
      · intro k y hk
        match k with
        | 0 =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
          subst hk
          exact ⟨inc, by simp [incAt, hown], htag⟩
        | _ + 1 => simp at hk
      · intro c hc
        simp at hc
        subst hc
        obtain ⟨net, hnet, hev, htr⟩ := hok
        have offers := htr.timestampOfferOk
        refine ⟨net, hnet, hev, (htr.replace_timestampOfferOk ⟨offers.1, ?_⟩).replace_isnClockDrivenOk
          (fun _ ck => htr.isnClockDrivenOk rfl ck)⟩
        intro i rx msg hi hcond
        have ilen := (List.getElem?_eq_some_iff.mp hi).1
        have bound : (entries c.log).length ≤ 1 := by
          unfold Conn.log
          rw [hcar, hown]
          cases x.ev <;> simp [entries]
        have izero : i = 0 := by omega
        subst i
        have noDrop : isTwSynDrop c.agreed (proj ([] : List (Entry M))) rx = false := by
          unfold isTwSynDrop
          have noWait : timeWait c.agreed (proj ([] : List (Entry M))) = false := rfl
          simp [noWait]
        simpa only [List.take_zero, noDrop, Bool.false_eq_true, ↓reduceIte] using
          offers.2 0 rx msg hi hcond
  -- 2. EvOk at every index i
  · intro i e hi
    by_cases hlt : i < log.length
    · rw [List.getElem?_append_left hlt] at hi
      rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
      apply evOk_congr (hheld_pre i).symm
      · intro n hn; exact (hrec_ne (log.take i) n (fun he => hfresh (he ▸ mem_names_take hn))).symm
      · intro n y heq
        subst heq
        have hn_mem : n ∈ names log := mem_names_of_getElem?_conn hi
        exact (hrec_ne (log.take i) n (fun he => hfresh (he ▸ hn_mem))).symm
      · intro n hn
        have hne : n ≠ nm := fun he => hfresh (he ▸ mem_names_take hn)
        simp [tsForNewAt, cs', hne]
      · intro n y heq
        subst heq
        have hn_mem : n ∈ names log := mem_names_of_getElem?_conn hi
        have hne : n ≠ nm := fun he => hfresh (he ▸ hn_mem)
        simp [tsForNewAt, cs', hne]
      · intro n y heq
        subst heq
        have hn_mem : n ∈ names log := mem_names_of_getElem?_conn hi
        have hne : n ≠ nm := fun he => hfresh (he ▸ hn_mem)
        simp [cs', hne]
      · exact (TcpLayerCookie.KeptAlike.of_current (cs := cs') (cs' := cs) (fun n named => by
          have hne : n ≠ nm := fun he => hfresh (he ▸ mem_names_take named)
          simp [cs', hne])).symm
      · exact hev_all i e hi
    · have heq : i = log.length := by
        have hlen := (List.getElem?_eq_some_iff.mp hi).1
        simp only [List.length_append, List.length_singleton] at hlen; omega
      subst heq
      rw [List.getElem?_append_right (Nat.le_refl _)] at hi
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
      exact hev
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
        rw [List.getElem?_append_left hji] at hj
        exact hfresh (mem_names_of_getElem?_conn hj)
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
      have hne : n ≠ nm := fun he => hfresh (he ▸ mem_names_take hn)
      exact ⟨n, hn, c, evs, by simpa [cs', hne] using hcur, hend, hns, hnr, hdisj⟩
  -- 4. unique_tcb
  · intro i nm₁ nm₂ p hne hp1
    by_cases hle : i ≤ log.length
    · rw [List.take_append_of_le_length hle] at hp1 ⊢
      by_cases h1 : nm₁ = nm
      · subst h1; rw [hrec_nm_pre i] at hp1; cases hp1
      · by_cases h2 : nm₂ = nm
        · subst h2; rw [hrec_nm_pre i]; simp
        · rw [hrec_ne (log.take i) nm₁ h1] at hp1
          rw [hrec_ne (log.take i) nm₂ h2]
          exact huniq_all i nm₁ nm₂ p hne hp1
    · have hge : (log ++ [HostEv.conn nm x]).length ≤ i := by simp; omega
      rw [List.take_of_length_le hge] at hp1 ⊢
      by_cases h1 : nm₁ = nm
      · subst nm₁
        have hne2 : nm₂ ≠ nm := Ne.symm hne
        have hsub1 : subLog nm (log ++ [.conn nm x]) = [x] := by
          rw [subLog_snoc_eq, subLog_eq_nil_of_not_mem_names hfresh]; rfl
        have hr1 : recordAt cs' (log ++ [.conn nm x]) nm =
            stateOf [inc] 1 (awaitsAt nm (log ++ [.conn nm x])) := by
          simp [recordAt, cs', hsub1]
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
          have hsub2 : subLog nm (log ++ [.conn nm x]) = [x] := by
            rw [subLog_snoc_eq, subLog_eq_nil_of_not_mem_names hfresh]; rfl
          have hr2 : recordAt cs' (log ++ [.conn nm x]) nm =
              stateOf [inc] 1 (awaitsAt nm (log ++ [.conn nm x])) := by
            simp [recordAt, cs', hsub2]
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
      have hn_ne : n ≠ nm := fun he => hfresh (he ▸ mem_names_of_getElem?_conn hi)
      have hp' : y.pair = some p ∨ ∃ c, incAt (cs n) (subLog n (log.take i)).length = some c ∧ c.pair = p := by
        simpa [cs', hn_ne] using hp
      by_cases hnm' : nm' = nm
      · subst hnm'; rw [hrec_nm_pre i]; simp
      · rw [hrec_ne (log.take i) nm' hnm']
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
      rw [hrec_ne log nm' hne]
      have hp' : x.pair = some p ∨ p = inc.pair := by
        rcases hp with hx | ⟨c, hc, hcp⟩
        · exact Or.inl hx
        · have hsub : subLog nm log = [] := subLog_eq_nil_of_not_mem_names hfresh
          simp only [cs', ↓reduceIte, hsub, List.length_nil, incAt, hown, List.length_singleton,
            Nat.zero_lt_one, ↓reduceIte, Option.some.injEq] at hc
          subst hc
          exact Or.inr hcp.symm
      exact hact t0 l b r p hy hp' nm' hne
  refine ⟨?_, ?_⟩
  -- 7. `ToListenOk`: the fresh record's one log has not ended toward LISTEN;
  -- the other records keep their logs.
  · refine TcpLayerTopFrameToListen.toListenOk_frame htoL (nm := nm) ?_
      (fun n hne => by simp [cs', hne]) ?_
    · intro n hn hne
      rw [names_append] at hn
      rcases List.mem_append.mp hn with h | h
      · exact h
      · simp [names] at h; exact absurd h hne
    · simp only [cs', ↓reduceIte]
      exact TcpLayerTopFrameToListen.listenNext_single
        (fun hend hns => by rw [hend_ns hend] at hns; cases hns)
  -- 8. Pairwise timestamps and completed handoffs
  · refine ⟨?_, TcpLayerTopFrameToListen.handOffsOk_append_same handoffs complete
        notHandoffEvent other (fun k _ => hheld_pre k),
      TcpLayerCookie.cookieOpensOk_snoc cookieOpens
        (fun i _ n named => hrec_ne (log.take i) n (fun he => hfresh (he ▸ mem_names_take named)))
        (fun _ _ en same => by cases same; exact hnorb en)⟩
    rw [List.pairwise_append]
    refine ⟨hpw, List.pairwise_singleton _ _, fun a ha b hb ta tb hta htb => ?_⟩
    rw [List.mem_singleton] at hb; subst hb
    exact htime a ha ta tb hta htb

end TcpLayerTopHandshakeHostLog
