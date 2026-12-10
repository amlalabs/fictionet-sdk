import TcpLayer.Lemmas.Handshake.Cookie.Host.Frame

/-!
# The record whose log in LISTEN opens by several events reads its events

A record in LISTEN takes several events at once (a cookie open, RFC 4987
§3.6), and its last log becomes `opened inc p a evs`. Its events read as its
connection logs as before (`RecReads`): the logs before the last one are
unchanged; the last starts as it did; its earlier events (the listener's
entries) name no pair and fit any; the new events fit `p`, come at one time
`t` no earlier than the record's events, and the opened log has not ended.

`recReads_opened`: that, given every log of the record meets its rules
(`Inc.Ok`, `hok`).
-/

open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopHandshakeHostLog (totalOwn totalOwn_append totalOwn_cons totalOwn_nil
  incAt_append_left incAt_append_right)
open TcpLayerTopHandshakeListenSynTrace (ListenEntryOk inc_start_fresh_or_listen
  linked_congr_last_listen pairsLinked_congr_last_listen incReopens_congr_last_listen)
open TcpLayerTopTimersTickReads (entry_mem_entries)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerCookieHost

variable {M : Type}

/-- An event of the record at or after the offset of its last log is one of
that log's own events. -/
theorem mem_last_own {tl : List (Tagged M)} {init : List (Inc M)} {inc : Inc M} {k : Nat}
    {y : Tagged M}
    (events : tl.map Tagged.ev = ((init ++ [inc]).map fun c => c.own).flatten)
    (at_k : tl[k]? = some y) (after : totalOwn init ≤ k) : y.ev ∈ inc.own := by
  have appended : tl.map Tagged.ev = (init.map fun c => c.own).flatten ++ inc.own := by
    simpa [List.map_append, List.flatten_append] using events
  have atEvent : (tl.map Tagged.ev)[k]? = some y.ev := by
    rw [List.getElem?_map, at_k]
    rfl
  rw [appended, List.getElem?_append_right (by simpa [totalOwn] using after)] at atEvent
  exact List.mem_of_getElem? atEvent

/-- An event of the record's last log in LISTEN read at the pair `p`: it
names no pair, takes and gives no segment, and an OPEN it names is a passive
one. -/
theorem tagOk_listen_event {bound : conn.Bound} {inc : Inc M} {y : Tagged M}
    {q p : Lookup.Pair AddressesRoutes.Address}
    (hent : ∀ e ∈ entries inc.log, ListenEntryOk bound e)
    (hno_addr : ∀ e ∈ inc.own, e.addressed = false ∧ e.ends = none)
    (inOwn : y.ev ∈ inc.own) (noPair : y.pair = none) (old : TagOk q y) : TagOk p y := by
  have hy_log : y.ev ∈ inc.log := List.mem_append_right _ inOwn
  obtain ⟨haddr_f, hends_n⟩ := hno_addr y.ev inOwn
  refine ⟨(fun r hr => by rw [noPair] at hr; cases hr),
    (fun ha => by rw [haddr_f] at ha; cases ha),
    (fun lp rp la he => by rw [hends_n] at he; cases he), ?_⟩
  have hop := old.2.2.2
  cases hye : y.ev with
  | entry ent =>
    have hok_e := hent ent (entry_mem_entries (by rwa [hye] at hy_log))
    cases ent with
    | user t0 uc =>
      cases uc <;> simp [ListenEntryOk, UserCall.isSetting] at hok_e
      all_goals (cases hyo : y.opens with
        | none => simp [hyo, hye, Ev.openCall, OpensOk] at hop ⊢
        | some op => cases op <;> (simp [hyo, hye, Ev.openCall, OpensOk] at hop ⊢; try exact hop))
    | refused t0 uc ec =>
      cases uc <;> simp [ListenEntryOk, UserCall.isSetting] at hok_e
      all_goals (cases hyo : y.opens with
        | none => simp [hyo, hye, Ev.openCall, OpensOk] at hop ⊢
        | some op => cases op <;> (simp [hyo, hye, Ev.openCall, OpensOk] at hop ⊢; try exact hop))
    | _ => simp [ListenEntryOk, UserCall.isSetting] at hok_e
  | _ =>
    cases hyo : y.opens with
    | none => simp [hyo, hye, Ev.openCall, OpensOk] at hop ⊢
    | some op => cases op <;> simp [hyo, hye, Ev.openCall, OpensOk] at hop ⊢

/-- The log the record is in after `k` of its events, for `k` in the opened log. -/
theorem incAt_opened_last (init : List (Inc M)) (inc : Inc M)
    (p : Lookup.Pair AddressesRoutes.Address) (a : Agreed) (evs : List (Ev M)) {k : Nat}
    (hge : totalOwn init ≤ k) (hlt : k < totalOwn init + inc.own.length + evs.length) :
    incAt (init ++ [opened inc p a evs]) k = some (opened inc p a evs) := by
  rw [incAt_append_right _ _ hge]
  have hin : k - totalOwn init < inc.own.length + evs.length := by omega
  simp [incAt, opened, hin]

/-- **The opened record reads its events.** -/
theorem recReads_opened {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} {tl : List (Tagged M)} {bound : conn.Bound}
    {p : Lookup.Pair AddressesRoutes.Address} {a : Agreed} {init : List (Inc M)} {inc : Inc M}
    {xs : List (Tagged M)} {t : Nat}
    {so so' : Inc M → Nat → List (Option Bool)} {ho ho' : Inc M → Bool}
    (old : RecReads cfgOf secret tolPpm cfg tl (init ++ [inc]) so ho)
    (hproto : inc.proto = [])
    (hno_addr : ∀ e ∈ inc.own, e.addressed = false ∧ e.ends = none)
    (hent : ∀ e ∈ entries inc.log, ListenEntryOk bound e)
    (hpair_none : ∀ y ∈ tl.drop (tl.length - inc.own.length), y.pair = none)
    (hxs : xs ≠ [])
    (htime : ∀ y ∈ tl, ∀ ta, y.ev.time = some ta → ta ≤ t)
    (hxt : ∀ x ∈ xs, x.ev.time = some t) (htag : ∀ x ∈ xs, TagOk p x)
    (hlive : ended (opened inc p a (xs.map Tagged.ev)).proto = false)
    (hok : ∀ d ∈ init ++ [opened inc p a (xs.map Tagged.ev)], d.Ok cfgOf secret tolPpm cfg (so' d) (ho' d)) :
    RecReads cfgOf secret tolPpm cfg (tl ++ xs) (init ++ [opened inc p a (xs.map Tagged.ev)]) so' ho' := by
  set c' := opened inc p a (xs.map Tagged.ev) with hc'
  have hfl : inc.start = .fresh ∨ inc.start = .listen := inc_start_fresh_or_listen old hproto
  obtain ⟨hfirst, hlink, hplink, hreop, _, hflat, hpw_sub, htag_sub, _⟩ := old
  have htot : tl.length = totalOwn (init ++ [inc]) := by
    have hlen := congrArg List.length hflat
    simpa [totalOwn] using hlen
  have htot' : totalOwn (init ++ [inc]) = totalOwn init + inc.own.length := by
    rw [totalOwn_append, totalOwn_cons, totalOwn_nil, Nat.add_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hok⟩
  · cases init with
    | nil =>
      rcases hfirst with ⟨c, rest, heq, hst, hcr⟩
      simp only [List.nil_append, List.cons.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact ⟨c', [], rfl, hst, hcr⟩
    | cons d ds =>
      rcases hfirst with ⟨c, rest, heq, hst, hcr⟩
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact ⟨d, ds ++ [c'], rfl, hst, hcr⟩
  · rw [List.map_append] at hlink ⊢
    exact linked_congr_last_listen none (init.map Inc.toConn) inc.toConn c'.toConn rfl rfl hfl hlink
  · refine pairsLinked_congr_last_listen init inc c' hfl.symm ?_ hplink
    obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil hxs
    simp [c']
  · exact incReopens_congr_last_listen init inc c' hfl rfl hreop
  · intro c hc
    rw [List.getLast?_append_of_ne_nil _ (by simp)] at hc
    simp only [List.getLast?_singleton, Option.some.injEq] at hc
    subst hc
    intro he; rw [hlive] at he; cases he
  · rw [List.map_append, hflat]
    simp [c', opened]
  · rw [List.map_append, List.pairwise_append]
    refine ⟨hpw_sub, ?_, ?_⟩
    · have hall_t : ∀ e ∈ xs.map Tagged.ev, e.time = some t := by
        intro e he; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he; exact hxt x hx
      generalize xs.map Tagged.ev = ys at hall_t ⊢
      induction ys with
      | nil => exact List.Pairwise.nil
      | cons e tl' ih =>
        refine List.Pairwise.cons ?_ (ih (fun y hy => hall_t y (List.mem_cons_of_mem _ hy)))
        intro b hb ta tb hta htb
        rw [hall_t e List.mem_cons_self] at hta; rw [hall_t b (List.mem_cons_of_mem _ hb)] at htb
        cases hta; cases htb; exact Nat.le_refl _
    · intro e he b hb ta tb hta htb
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp he
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
      rw [hxt x hx] at htb; cases htb
      exact htime y hy ta hta
  · intro k y hk
    by_cases hlt : k < tl.length
    · rw [List.getElem?_append_left hlt] at hk
      obtain ⟨c, hc, ht⟩ := htag_sub k y hk
      by_cases hki : k < totalOwn init
      · rw [incAt_append_left init [c'] hki]
        rw [incAt_append_left init [inc] hki] at hc
        exact ⟨c, hc, ht⟩
      · have hge : totalOwn init ≤ k := by omega
        rw [incAt_append_right init [inc] hge] at hc
        have hlt_own : k - totalOwn init < inc.own.length := by omega
        simp only [incAt, hlt_own, ↓reduceIte, Option.some.injEq] at hc
        rw [← hc] at ht
        refine ⟨c', incAt_opened_last init inc p a _ hge (by omega), ?_⟩
        have hy_drop : y ∈ tl.drop (tl.length - inc.own.length) := by
          have hsub_tot : tl.length - inc.own.length = totalOwn init := by omega
          rw [hsub_tot]
          have hget : (tl.drop (totalOwn init))[k - totalOwn init]? = some y := by
            rw [List.getElem?_drop, Nat.add_sub_of_le hge]; exact hk
          exact List.mem_of_getElem? hget
        exact tagOk_listen_event hent hno_addr (mem_last_own hflat hk hge) (hpair_none y hy_drop) ht
    · rw [List.getElem?_append_right (by omega)] at hk
      have hk_lt : k - tl.length < xs.length := (List.getElem?_eq_some_iff.mp hk).1
      refine ⟨c', incAt_opened_last init inc p a _ (by omega) (by simp only [List.length_map]; omega),
        htag y (List.mem_of_getElem? hk)⟩

end TcpLayerCookieHost
