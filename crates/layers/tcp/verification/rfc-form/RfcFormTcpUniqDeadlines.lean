import RfcFormTcpUniqOwnExt
import RfcFormTcpUniqProtoAlign

/-! # ACK deadlines from `HostCalls.form.Recoverable` -/

open Machines
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpProtoSpec
namespace HostCalls
namespace Uniq

variable {settled : Nat → Nat → Prop}

/-- Every `CallsEv.deferred t_def nm ∈ l ++ ext` with `t_def < r.t + ackDelayMs`,
when `r.From t' ext` and `r.t + ackDelayMs ≤ t'`, must already be in `l`. -/
theorem ackDeferredBelow_of_from {Secret Message : Type}
    {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {cookies : Option Cookie.Tag}
    {l ext : List (CallsEv Message)} {nm : Nat} {r : Rx} {t' : Nat}
    (hfrom : (HostCalls.form Message cfgOf secret tolPpm cfg cookies settled).From t' ext)
    (hdef : AckDeferredBelow (l ++ ext) nm r)
    (hle : r.t + ackDelayMs ≤ t') :
    AckDeferredBelow l nm r := by
  obtain ⟨t_def, hmem, h1, h2⟩ := hdef
  rcases List.mem_append.mp hmem with hm1 | hm2
  · exact ⟨t_def, hm1, h1, h2⟩
  · have := hfrom (.deferred t_def nm) hm2 t_def rfl
    omega

theorem mem_subLog_time_of_pevs {Message : Type} {tl : List (Tagged Message)}
    {xs : List (Inc Message)}
    (hfl : tl.map Tagged.ev = (xs.map fun c => c.own).flatten)
    {c : Inc Message} (hc : c ∈ xs) {ev : Event} (hev : ev ∈ pevs c) :
    ∃ x ∈ tl, x.ev.time = some ev.time := by
  obtain ⟨ent, hent, hev_eq⟩ := List.mem_filterMap.mp hev
  have hmem_own : ∃ e ∈ c.own, e.time = some ev.time := by
    have hgo : ∀ (es : List (Ev Message)), ent ∈ entries es → ∃ e ∈ es, e.time = some ev.time := by
      intro es
      induction es with
      | nil => intro h; cases h
      | cons e rest ih =>
        intro h
        cases e with
        | entry e0 =>
          simp only [entries, List.mem_cons] at h
          rcases h with rfl | hr
          · refine ⟨.entry ent, List.mem_cons_self, ?_⟩
            cases ent with
            | user _ uc =>
              cases uc <;> simp [Entry.event?] at hev_eq
              subst hev_eq; rfl
            | _ =>
              simp [Entry.event?] at hev_eq
              all_goals subst hev_eq; rfl
          · obtain ⟨e', he', ht'⟩ := ih hr
            exact ⟨e', List.mem_cons_of_mem _ he', ht'⟩
        | rebuilt e0 =>
          simp only [entries, List.mem_cons] at h
          rcases h with rfl | hr
          · refine ⟨.rebuilt ent, List.mem_cons_self, ?_⟩
            cases ent with
            | user _ uc =>
              cases uc <;> simp [Entry.event?] at hev_eq
              subst hev_eq; rfl
            | _ =>
              simp [Entry.event?] at hev_eq
              all_goals subst hev_eq; rfl
          · obtain ⟨e', he', ht'⟩ := ih hr
            exact ⟨e', List.mem_cons_of_mem _ he', ht'⟩
        | dropped t s err =>
          obtain ⟨e', he', ht'⟩ := ih h
          exact ⟨e', List.mem_cons_of_mem _ he', ht'⟩
        | reset t s err =>
          simp only [entries, List.mem_cons] at h
          rcases h with rfl | hr
          · simp [Entry.event?] at hev_eq
          · obtain ⟨e', he', ht'⟩ := ih hr
            exact ⟨e', List.mem_cons_of_mem _ he', ht'⟩
    exact hgo c.own hent
  obtain ⟨e, he_own, he_t⟩ := hmem_own
  have he_flat : e ∈ (xs.map fun d => d.own).flatten := by
    rw [List.mem_flatten]
    exact ⟨c.own, List.mem_map.mpr ⟨c, hc, rfl⟩, he_own⟩
  rw [← hfl] at he_flat
  obtain ⟨x, hx, hxe⟩ := List.mem_map.mp he_flat
  exact ⟨x, hx, by rw [hxe]; exact he_t⟩

theorem mem_subLog_time_of_proto_aux {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl : List (Tagged Message)}
    {s : Inc Message → Nat → List (Option Bool)} {h₀ : Inc Message → Bool} :
    ∀ (b? : Option (Inc Message)) (xs : List (Inc Message)),
      (∀ b, b? = some b → ∀ ev ∈ b.proto, ∃ x ∈ tl, x.ev.time = some ev.time) →
      Linked (b?.map Inc.toConn) (xs.map Inc.toConn) →
      IncReopens cfgOf secret tolPpm xs →
      (∀ c ∈ xs, c.Ok cfgOf secret tolPpm cfg (s c) (h₀ c)) →
      (∀ c ∈ xs, ∀ ev ∈ pevs c, ∃ x ∈ tl, x.ev.time = some ev.time) →
      (∀ c r, xs = c :: r → ∀ ev ∈ proj (entries c.carried), ∃ x ∈ tl, x.ev.time = some ev.time) →
      ∀ c ∈ xs, ∀ ev ∈ c.proto, ∃ x ∈ tl, x.ev.time = some ev.time := by
  intro b? xs
  induction xs generalizing b? with
  | nil => intro _ _ _ _ _ _ _ hc; cases hc
  | cons c rest ih =>
    intro hb hL hRe hOk hpevs hhead
    have hc_all : ∀ ev ∈ c.proto, ∃ x ∈ tl, x.ev.time = some ev.time := by
      intro ev hev
      rw [proto_eq_carried_append_pevs c, List.mem_append] at hev
      rcases hev with hcar | hp
      · exact hhead c rest rfl ev hcar
      · exact hpevs c List.mem_cons_self ev hp
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd_rest
    · exact hc_all
    · cases rest with
      | nil => cases hd_rest
      | cons d0 rest' =>
        refine ih (some c) (fun b hb' => by cases hb'; exact hc_all) hL.2 hRe.2
          (fun e he => hOk e (List.mem_cons_of_mem _ he))
          (fun e he => hpevs e (List.mem_cons_of_mem _ he))
          ?_ d hd_rest
        intro a b hab ev hev
        cases hab
        have hfol := hL.1.2.2
        rw [show d0.toConn.start = d0.start from rfl] at hfol
        cases hds : d0.start with
        | fresh =>
          rw [hds] at hfol; rw [hfol] at hev; cases hev
        | listen =>
          rw [hds] at hfol; rw [hfol] at hev
          rw [proj_listenCarried] at hev
          have hsub : ev ∈ c.proto := by
            rw [Conn.proto_eq]
            have split := List.take_append_drop (startPrefix c.agreed c.log).length c.log
            rw [← List.prefix_iff_eq_take.mp (startPrefix_prefix c.agreed c.log)] at split
            rw [← split, entries_append, proj_append]
            exact List.mem_append_left _ hev
          exact hc_all ev hsub
        | reopened =>
          rw [hds] at hfol
          obtain ⟨x0, y0, m0, -, -, hcar0⟩ := hfol
          obtain ⟨net_c, hnet_c, -, -⟩ := hOk c List.mem_cons_self
          have hrop := hRe.1 hds net_c hnet_c
          obtain ⟨x', y', tail', hx', -, hop, ht, -, -⟩ := hrop.2.2.1
          have hy_eq : y0 = y' := by
            have hp : d0.proto = .received y0 :: pevs d0 := by
              rw [proto_eq_carried_append_pevs d0, hcar0, reopenCarried_proj]; rfl
            rw [hp] at hop; cases hop; rfl
          subst hy_eq
          rw [hcar0, reopenCarried_proj, List.mem_singleton] at hev
          subst hev
          have hx_mem : Event.received x' ∈ c.proto := List.mem_of_getLast? hx'
          obtain ⟨x, hx, hxt⟩ := hc_all (.received x') hx_mem
          exact ⟨x, hx, by simpa [Event.time, ht] using hxt⟩
        | resumed =>
          simp only [hds] at hfol

theorem proto_event_time_le {Secret Message : Type}
    {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {cookies : Option Cookie.Tag}
    {L : List (HostEv Message)} {cs : Nat → List (Inc Message)}
    (hR : HostReads cfgOf secret tolPpm cfg L cs cookies)
    {t' : Nat} (ht' : ∀ e ∈ L, ∀ ta, e.time = some ta → ta ≤ t')
    {nm : Nat} (hnm : nm ∈ names L) {c : Inc Message} (hc : c ∈ cs nm)
    {ev : Event} (hev : ev ∈ c.proto) :
    ev.time ≤ t' := by
  obtain ⟨⟨c0, r0, hcs, -, hcar0⟩, hL, -, hRe, -, hfl, -, -, hOk⟩ := hR.1 nm hnm
  have hmem := mem_subLog_time_of_proto_aux none (cs nm)
    (fun _ h => by cases h) hL hRe hOk
    (fun d hd e he => mem_subLog_time_of_pevs hfl hd he)
    (fun d r hdr e he => by rw [hcs] at hdr; cases hdr; rw [hcar0] at he; cases he)
    c hc ev hev
  obtain ⟨x, hx_sub, hxt⟩ := hmem
  have hxL : HostEv.conn nm x ∈ L := by
    have hgo : ∀ (K : List (HostEv Message)), x ∈ subLog nm K → HostEv.conn nm x ∈ K := by
      intro K
      induction K with
      | nil => intro h; cases h
      | cons e rest ih =>
        intro h
        cases e with
        | conn m y =>
          by_cases hm : m = nm
          · subst hm
            simp only [subLog, ↓reduceIte, List.mem_cons] at h
            rcases h with rfl | hr
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (ih hr)
          · simp only [subLog, hm, ↓reduceIte] at h
            exact List.mem_cons_of_mem _ (ih h)
        | _ => exact List.mem_cons_of_mem _ (ih h)
    exact hgo L hx_sub
  exact ht' (HostEv.conn nm x) hxL ev.time hxt

/-- **Master Extraction Theorem 1 (`AckDeadlinesOkCalls`):**
If `l` is `HostReads`-read by `cs₁` (all events in `toHostLog l` at `≤ t'`) and
`HostCalls.form.Recoverable l t'`, then every incarnation `c₁ ∈ cs₁ nm` satisfying
`SynsWsConsistent c₁.proto` (with `AllReopenClean (cs₁ nm)`) satisfies
`AckDeadlinesOkCalls l nm c₁.agreed c₁.proto`. -/
theorem ackDeadlinesOkCalls_of_recoverable {Secret Message : Type}
    {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {cookies : Option Cookie.Tag}
    {l : List (CallsEv Message)} {cs₁ : Nat → List (Inc Message)} {t' : Nat}
    (hR1 : HostReads cfgOf secret tolPpm cfg (toHostLog l) cs₁ cookies)
    (ht' : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ t')
    (hrec : (HostCalls.form Message cfgOf secret tolPpm cfg cookies settled).Recoverable l t')
    {nm : Nat} (hnm : nm ∈ names (toHostLog l))
    (hCl1 : AllReopenClean (cs₁ nm))
    (hLs1 : AllListenStartClean (cs₁ nm))
    {c₁ : Inc Message} (hc₁ : c₁ ∈ cs₁ nm) (hws : SynsWsConsistent c₁.proto) :
    AckDeadlinesOkCalls l nm c₁.agreed c₁.proto := by
  obtain ⟨ext, hown, hfrom, ⟨cs₂, hR2, _, hack2, _⟩, _, _, _⟩ := hrec
  rw [toHostLog_append] at hR2 hack2
  have hnm2 : nm ∈ names (toHostLog l ++ toHostLog ext) := by
    rw [names_append]; exact List.mem_append_left _ hnm
  have hrec1 := hR1.1 nm hnm
  have hrec2 := hR2.1 nm hnm2
  rw [subLog_append] at hrec2
  rcases recReads_proto_align hrec1 hrec2 hCl1 hLs1 c₁ hc₁ with hemp | ⟨c₂, rest₂, hsuf, hEnd, hLive⟩
  · intro i j r hij hi; rw [hemp] at hi; simp at hi
  · have hc₂_mem : c₂ ∈ cs₂ nm := hsuf.subset List.mem_cons_self
    obtain ⟨net₁, -, -, htr1⟩ := hrec1.2.2.2.2.2.2.2.2 c₁ hc₁
    obtain ⟨net₂, -, -, htr2⟩ := hrec2.2.2.2.2.2.2.2.2 c₂ hc₂_mem
    have hv1 : ValidTraceUntimed (ownConfig cfgOf nm) secret net₁ tolPpm c₁.agreed c₁.proto := htr1.2.2.2.2.1
    have hv2 : ValidTraceUntimed (ownConfig cfgOf nm) secret net₂ tolPpm c₂.agreed c₂.proto := htr2.2.2.2.2.1
    have hsplit : ∃ p₂ ext_p, ProtoRel c₁.proto p₂ ∧ c₂.proto = p₂ ++ ext_p := by
      cases he : ended c₁.proto with
      | true => exact ⟨c₂.proto, [], hEnd he, (List.append_nil _).symm⟩
      | false =>
        obtain ⟨p₂, ext_p, hpr, hpeq, -⟩ := hLive he
        exact ⟨p₂, ext_p, hpr, hpeq⟩
    obtain ⟨p₂, ext_p, hrel, hc2_eq⟩ := hsplit
    rw [hc2_eq] at hv2
    have hack_c2 := hack2 nm hnm2 c₂ hc₂_mem
    rw [hc2_eq] at hack_c2
    intro i j r hij hi hneeds ⟨e, hj, hge⟩
    have hjlt : j < c₁.proto.length := (List.getElem?_eq_some_iff.mp hj).1
    have hilt : i < c₁.proto.length := by omega
    have hlen : c₁.proto.length = p₂.length := hrel.length
    have hne := needsAck_and_acksRx_eq hv1 hv2 hrel hws hi
    have hipos : 0 < i := by
      by_contra h0
      have hi0 : i = 0 := by omega
      have hfalse := (hne.1 hi0).1
      rw [hfalse] at hneeds; cases hneeds
    obtain ⟨hi2, hneeds_eq, hacks_eq⟩ := hne.2 hipos
    have hneeds2 : needsAck c₂.agreed ((p₂ ++ ext_p).take i) r = true := by
      rw [← hneeds_eq]; exact hneeds
    have hj2 : (p₂ ++ ext_p)[j]? = some e := by
      rw [List.getElem?_append_left (by omega), ← hrel.getElem?_pos (by omega), hj]
    rcases hack_c2 i j r hij hi2 hneeds2 ⟨e, hj2, hge⟩ with
      ⟨k, tx, hik, hkj, htk2, hkt, hacks2⟩ | hdef2
    · left
      have htk1 : c₁.proto[k]? = some (.sent tx) := by
        rw [List.getElem?_append_left (by omega), ← hrel.getElem?_pos (by omega)] at htk2
        exact htk2
      exact ⟨k, tx, hik, hkj, htk1, hkt, by rw [hacks_eq hneeds tx]; exact hacks2⟩
    · right
      have he_le : e.time ≤ t' := proto_event_time_le hR1 ht' hnm hc₁ (List.mem_of_getElem? hj)
      exact ackDeferredBelow_of_from hfrom hdef2 (Nat.le_trans hge he_le)

/-- **Master Extraction Theorem 2 (Live `needsAck` deadline):**
If `l` is `HostReads`-read by `cs₁` and `HostCalls.form.Recoverable l t'`, then for
every live last incarnation `c₁` of `cs₁ nm` (`ended c₁.proto = false`) satisfying
`SynsWsConsistent c₁.proto` (with `AllReopenClean (cs₁ nm)`), every `needsAck`
arrival `r` in `c₁.proto` is either already acknowledged in `c₁.proto` (within
`< r.t + ackDelayMs` or `AckDeferredBelow l nm r`), or `t' < r.t + ackDelayMs`,
or `AckDeferredBelow l nm r`. -/
theorem unacked_needsAck_deadline_of_recoverable {Secret Message : Type}
    {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {cookies : Option Cookie.Tag}
    {l : List (CallsEv Message)} {cs₁ : Nat → List (Inc Message)} {t' : Nat}
    (hR1 : HostReads cfgOf secret tolPpm cfg (toHostLog l) cs₁ cookies)
    (ht' : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ t')
    (hrec : (HostCalls.form Message cfgOf secret tolPpm cfg cookies settled).Recoverable l t')
    {nm : Nat} (hnm : nm ∈ names (toHostLog l))
    (hCl1 : AllReopenClean (cs₁ nm))
    (hLs1 : AllListenStartClean (cs₁ nm))
    {c₁ : Inc Message} (hlast : (cs₁ nm).getLast? = some c₁)
    (hne_end : ended c₁.proto = false) (hws : SynsWsConsistent c₁.proto) :
    ∀ i r, c₁.proto[i]? = some (.received r) → needsAck c₁.agreed (c₁.proto.take i) r = true →
      (∃ k tx, i < k ∧ c₁.proto[k]? = some (.sent tx) ∧
        (tx.t < r.t + ackDelayMs ∨ AckDeferredBelow l nm r) ∧
        acksRx c₁.agreed (c₁.proto.take i) r tx = true) ∨
      t' < r.t + ackDelayMs ∨ AckDeferredBelow l nm r := by
  obtain ⟨ext, hown, hfrom, ⟨cs₂, hR2, _, _, hlive2⟩, _, _, _⟩ := hrec
  rw [toHostLog_append] at hR2 hlive2
  have hnm2 : nm ∈ names (toHostLog l ++ toHostLog ext) := by
    rw [names_append]; exact List.mem_append_left _ hnm
  have hrec1 := hR1.1 nm hnm
  have hrec2 := hR2.1 nm hnm2
  rw [subLog_append] at hrec2
  have hc₁ : c₁ ∈ cs₁ nm := List.mem_of_getLast? hlast
  rcases recReads_proto_align hrec1 hrec2 hCl1 hLs1 c₁ hc₁ with hemp | ⟨c₂, rest₂, hsuf, _, hLive⟩
  · intro i r hi; rw [hemp] at hi; simp at hi
  · obtain ⟨p₂, ext_p, hrel, hc2_eq, hlast_info⟩ := hLive hne_end
    have hnorx := own_ext_no_received hR2 hown nm
    obtain ⟨hext_sub, hnsup_fn⟩ := hlast_info hlast
    have hnsup' : ¬ Superseded (rest₂.map Inc.toConn) := hnsup_fn hnorx
    -- Extract `IncFinishedCalls` on `c₂` from `hlive2 nm hnm2` and `c₂ :: rest₂ <:+ cs₂ nm`.
    have hfin_c2 : IncFinishedCalls (ownConfig cfgOf nm) secret tolPpm cfg (l ++ ext) nm c₂
        (hostStaleOffer (toHostLog (l ++ ext)) cs₂ nm c₂)
        (hostHandedOff (toHostLog (l ++ ext)) cs₂ nm c₂) := by
      have hgo : ∀ (xs : List (Inc Message)),
          IncLive (fun c => IncFinishedCalls (ownConfig cfgOf nm) secret tolPpm cfg (l ++ ext) nm c
            (hostStaleOffer (toHostLog (l ++ ext)) cs₂ nm c)
            (hostHandedOff (toHostLog (l ++ ext)) cs₂ nm c)) xs →
          c₂ :: rest₂ <:+ xs → IncFinishedCalls (ownConfig cfgOf nm) secret tolPpm cfg (l ++ ext) nm c₂
            (hostStaleOffer (toHostLog (l ++ ext)) cs₂ nm c₂)
            (hostHandedOff (toHostLog (l ++ ext)) cs₂ nm c₂) := by
        intro xs
        induction xs with
        | nil => intro _ hs; obtain ⟨pre, hp⟩ := hs; cases pre <;> simp at hp
        | cons a r ih =>
          intro hlv hs
          obtain ⟨pre, hp⟩ := hs
          cases pre with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at hp
            obtain ⟨rfl, rfl⟩ := hp
            exact hlv.1 hnsup'
          | cons b pre' =>
            simp only [List.cons_append, List.cons.injEq] at hp
            exact ih hlv.2 ⟨pre', hp.2⟩
      exact hgo (cs₂ nm) (by simpa only [← toHostLog_append] using hlive2 nm hnm2) hsuf
    obtain ⟨_, _, _, _, _, _, hfinAck2, _⟩ := hfin_c2
    have hc₂_mem : c₂ ∈ cs₂ nm := hsuf.subset List.mem_cons_self
    obtain ⟨net₁, -, -, htr1⟩ := hrec1.2.2.2.2.2.2.2.2 c₁ hc₁
    obtain ⟨net₂, -, -, htr2⟩ := hrec2.2.2.2.2.2.2.2.2 c₂ hc₂_mem
    have hv1 : ValidTraceUntimed (ownConfig cfgOf nm) secret net₁ tolPpm c₁.agreed c₁.proto := htr1.2.2.2.2.1
    have hv2 : ValidTraceUntimed (ownConfig cfgOf nm) secret net₂ tolPpm c₂.agreed c₂.proto := htr2.2.2.2.2.1
    rw [hc2_eq] at hv2 hfinAck2
    have hlen : c₁.proto.length = p₂.length := hrel.length
    -- Every event in `ext_p` came from `ext` (`Own` + `From t' ext`), hence has `t' ≤ ev.time`!
    have hext_p_ge : ∀ ev ∈ ext_p, t' ≤ ev.time := by
      intro ev hev
      have hev_ext := hext_sub ev hev
      obtain ⟨ent, hent, hev_eq⟩ := List.mem_filterMap.mp hev_ext
      have hex_x : ∃ x ∈ subLog nm (toHostLog ext), x.ev.time = some ev.time := by
        have hgo : ∀ (xs : List (Tagged Message)), ent ∈ entries (xs.map Tagged.ev) →
            ∃ x ∈ xs, x.ev.time = some ev.time := by
          intro xs
          induction xs with
          | nil => intro h; cases h
          | cons x rest ih =>
            intro h
            cases hx : x.ev with
            | entry e0 | rebuilt e0 =>
              simp only [List.map_cons, hx, entries, List.mem_cons] at h
              rcases h with rfl | hr
              · refine ⟨x, List.mem_cons_self, ?_⟩
                rw [hx]
                cases ent with
                | user _ uc =>
                  cases uc <;> simp [Entry.event?] at hev_eq
                  subst hev_eq; rfl
                | _ =>
                  simp [Entry.event?] at hev_eq
                  all_goals subst hev_eq; rfl
              · obtain ⟨y, hy, hyt⟩ := ih hr
                exact ⟨y, List.mem_cons_of_mem _ hy, hyt⟩
            | dropped t s err =>
              simp only [List.map_cons, hx, entries] at h
              obtain ⟨y, hy, hyt⟩ := ih h
              exact ⟨y, List.mem_cons_of_mem _ hy, hyt⟩
            | reset t s err =>
              simp only [List.map_cons, hx, entries, List.mem_cons] at h
              rcases h with rfl | hr
              · simp [Entry.event?] at hev_eq
              · obtain ⟨y, hy, hyt⟩ := ih hr
                exact ⟨y, List.mem_cons_of_mem _ hy, hyt⟩
        exact hgo _ hent
      obtain ⟨x, hx_sub, hxt⟩ := hex_x
      have hx_mem : HostEv.conn nm x ∈ toHostLog ext := by
        have hgo : ∀ (K : List (HostEv Message)), x ∈ subLog nm K → HostEv.conn nm x ∈ K := by
          intro K
          induction K with
          | nil => intro h; cases h
          | cons e rest ih =>
            intro h
            cases e with
            | conn m y =>
              by_cases hm : m = nm
              · subst hm
                simp only [subLog, ↓reduceIte, List.mem_cons] at h
                rcases h with rfl | hr
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (ih hr)
              · simp only [subLog, hm, ↓reduceIte] at h
                exact List.mem_cons_of_mem _ (ih h)
            | _ => exact List.mem_cons_of_mem _ (ih h)
        exact hgo _ hx_sub
      -- Every `Own` event in `ext` producing `HostEv.conn nm x` has `ce.time = x.ev.time`!
      have hfind : ∀ (es : List (CallsEv Message)), HostEv.conn nm x ∈ toHostLog es →
          (∀ e ∈ es, (HostCalls.form Message cfgOf secret tolPpm cfg cookies settled).Own e) →
          (∀ e ∈ es, ∀ ta, e.time = some ta → t' ≤ ta) →
          t' ≤ ev.time := by
        intro es
        induction es with
        | nil => intro h; cases h
        | cons ce rest ih =>
          intro h ho hfr
          have hsp : toHostLog (ce :: rest) = toHostLog [ce] ++ toHostLog rest := by
            rw [← List.singleton_append, toHostLog_append]
          rw [hsp, List.mem_append] at h
          rcases h with h1 | h2
          · have hce_own := ho ce List.mem_cons_self
            have hce_fr := hfr ce List.mem_cons_self
            cases ce with
            | host he =>
              simp only [toHostLog, List.mem_singleton] at h1
              subst h1
              exact hce_fr ev.time (by simpa [CallsEv.time, HostEv.time] using hxt)
            | connRstOwe _ _ _ _ _ _ _ =>
              have hb := hce_own.1; simp [HostCalls.form, CallsEv.below] at hb
            | abortOwe _ _ _ _ _ | release _ _ _ =>
              have ha := hce_own.2; simp [HostCalls.form, CallsEv.above] at ha
            | keepAliveAbortOwe t_q _ _ _ _ =>
              simp only [toHostLog, List.mem_cons, List.not_mem_nil, or_false] at h1
              rcases h1 with h1 | h1 | h1 <;> (cases h1; simp [Ev.time, Entry.time] at hxt; rw [← hxt]; exact hce_fr t_q rfl)
            | unsentSeg _ _ _ _ _ _ =>
              have hb := hce_own.1; simp [HostCalls.form, CallsEv.below] at hb
            | pathLimited _ _ _ _ _ _ _ =>
              have hb := hce_own.1; simp [HostCalls.form, CallsEv.below] at hb
            | queueReport nm' t_q r_q =>
              simp only [toHostLog, List.mem_singleton] at h1
              cases h1
              simp [Ev.time, Entry.time] at hxt
              rw [← hxt]
              exact hce_fr t_q rfl
            | negativeAdvice nm' pair' t_q =>
              simp only [toHostLog, List.mem_singleton] at h1
              cases h1
              simp [Ev.time, Entry.time] at hxt
              rw [← hxt]
              exact hce_fr t_q rfl
            | _ => simp [toHostLog] at h1
          · exact ih h2 (fun e he => ho e (List.mem_cons_of_mem _ he))
              (fun e he => hfr e (List.mem_cons_of_mem _ he))
      exact hfind ext hx_mem hown hfrom
    intro i r hi hneeds
    have hilt : i < c₁.proto.length := (List.getElem?_eq_some_iff.mp hi).1
    have hne := needsAck_and_acksRx_eq hv1 hv2 hrel hws hi
    have hipos : 0 < i := by
      by_contra h0
      have hi0 : i = 0 := by omega
      have hfalse := (hne.1 hi0).1
      rw [hfalse] at hneeds; cases hneeds
    obtain ⟨hi2, hneeds_eq, hacks_eq⟩ := hne.2 hipos
    have hneeds2 : needsAck c₂.agreed ((p₂ ++ ext_p).take i) r = true := by
      rw [← hneeds_eq]; exact hneeds
    rcases hfinAck2 i r hi2 hneeds2 with
      ⟨k, tx, hik, htk2, htime2, hacks2⟩ | ⟨k, e, hik, hek2, htime2, hend2⟩
    · by_cases hkl : k < c₁.proto.length
      · -- Already acked in `c₁.proto`!
        have htk1 : c₁.proto[k]? = some (.sent tx) := by
          rw [List.getElem?_append_left (by omega), ← hrel.getElem?_pos (by omega)] at htk2
          exact htk2
        have htime1 : tx.t < r.t + ackDelayMs ∨ AckDeferredBelow l nm r := by
          rcases htime2 with hlt | hdef2
          · exact Or.inl hlt
          · obtain ⟨t_def, hmem, h1, h2⟩ := hdef2
            rcases List.mem_append.mp hmem with hm1 | hm2
            · exact Or.inr ⟨t_def, hm1, h1, h2⟩
            · have hge := hfrom (.deferred t_def nm) hm2 t_def rfl
              -- If `t' ≤ t_def < r.t + ackDelayMs`, then `tx.t ≤ t' < r.t + ackDelayMs`!
              have htx_le : tx.t ≤ t' :=
                proto_event_time_le hR1 ht' hnm hc₁ (List.mem_of_getElem? htk1)
              exact Or.inl (by omega)
        exact Or.inl ⟨k, tx, hik, htk1, htime1, by rw [hacks_eq hneeds tx]; exact hacks2⟩
      · -- Acked in `ext_p`!
        have htk_ext : ext_p[k - p₂.length]? = some (.sent tx) := by
          rw [List.getElem?_append_right (by omega)] at htk2; exact htk2
        have htx_ge : t' ≤ tx.t := hext_p_ge (.sent tx) (List.mem_of_getElem? htk_ext)
        rcases htime2 with hlt | hdef2
        · exact Or.inr (Or.inl (by omega))
        · obtain ⟨t_def, hmem, h1, h2⟩ := hdef2
          rcases List.mem_append.mp hmem with hm1 | hm2
          · exact Or.inr (Or.inr ⟨t_def, hm1, h1, h2⟩)
          · have hge := hfrom (.deferred t_def nm) hm2 t_def rfl
            exact Or.inr (Or.inl (by omega))
    · -- Ended at index `k`: since `ended c₁.proto = false`, `k ≥ c₁.proto.length`!
      have hkl : ¬ k < c₁.proto.length := by
        intro hlt
        have htk_eq : (p₂ ++ ext_p).take (k + 1) = p₂.take (k + 1) :=
          List.take_append_of_le_length (by omega)
        rw [htk_eq] at hend2
        have hpr_k : ProtoRel (c₁.proto.take (k + 1)) (p₂.take (k + 1)) := hrel.take (k + 1)
        have hend1_k : ended (c₁.proto.take (k + 1)) = true := by
          rw [ended_protoRel hpr_k]; exact hend2
        by_cases hke : k + 1 = c₁.proto.length
        · rw [hke, List.take_length] at hend1_k
          rw [hne_end] at hend1_k; cases hend1_k
        · have hsp : c₁.proto = c₁.proto.take (k + 1) ++ c₁.proto.drop (k + 1) :=
            (List.take_append_drop _ _).symm
          have hdrop_ne : c₁.proto.drop (k + 1) ≠ [] := by
            intro h0; have := congrArg List.length h0; simp at this; omega
          rw [hsp] at hv1
          have hf := ended_prefix_false hv1 hdrop_ne
          rw [hend1_k] at hf; cases hf
      have hek_ext : ext_p[k - p₂.length]? = some e := by
        rw [List.getElem?_append_right (by omega)] at hek2; exact hek2
      have he_ge : t' ≤ e.time := hext_p_ge e (List.mem_of_getElem? hek_ext)
      rcases htime2 with hlt | hdef2
      · exact Or.inr (Or.inl (by omega))
      · obtain ⟨t_def, hmem, h1, h2⟩ := hdef2
        rcases List.mem_append.mp hmem with hm1 | hm2
        · exact Or.inr (Or.inr ⟨t_def, hm1, h1, h2⟩)
        · have hge := hfrom (.deferred t_def nm) hm2 t_def rfl
          exact Or.inr (Or.inl (by omega))

end Uniq
end HostCalls
end TcpProtoSpec
