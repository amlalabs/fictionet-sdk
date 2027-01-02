import RfcFormTcpUniq
import TcpProtoSpec.ResetProgress
import TcpProtoSpec.SendStream
import FictionetLayerTcp
import TcpProtoSpec.SackRecovery
import Pool
import Sockets.Spec.Core
import TcpLayer.Lemmas.Data.Align.AcksRxOfTx
import TcpLayer.Lemmas.Data.Align.RecReadsPrefixProtoAlign
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.Cookie.OwnRebuilt

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopDataAgreedIndep TcpLayerTopDataRfc

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataAlign

variable {Message : Type}

variable {settled : Nat → Nat → Prop}

/-- Master extraction from `(HostCalls.form ...).Recoverable l t`:
for any record `nm ∈ names (toHostLog l)` whose last incarnation `last_l` in `cs_l` is live
(`ended last_l.proto = false`) with all protocol event times `≤ t`, extracts BOTH:
1. `AckDeadlinesOkCalls l nm last_l.agreed last_l.proto`, AND
2. `hfresh` at time `t` (with `D := AckDeferredBelow l nm`). -/
theorem ackDeadlines_and_fresh_of_recoverable {cookies : Option TcpProtoSpec.Cookie.Tag} {Secret : Type}
    {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {l : List (CallsEv Message)} {cs_l : Nat → List (Inc Message)}
    {nm : Nat} {init : List (Inc Message)} {last_l : Inc Message} {t : Nat}
    (hrec : (HostCalls.form Message cfgOf secret tolPpm cfg cookies settled).Recoverable l t)
    (hreads : HostReads cfgOf secret tolPpm cfg (toHostLog l) cs_l cookies)
    (hnm : nm ∈ names (toHostLog l))
    (hcs : cs_l nm = init ++ [last_l])
    (hend : ended last_l.proto = false)
    (hreop_clean : Uniq.AllReopenClean (cs_l nm))
    (hlisten_clean : Uniq.AllListenStartClean (cs_l nm))
    (hproto_le : ∀ e ∈ last_l.proto, e.time ≤ t) :
    AckDeadlinesOkCalls l nm last_l.agreed last_l.proto ∧
    ∀ i r, last_l.proto[i]? = some (.received r) →
      needsAck last_l.agreed (last_l.proto.take i) r = true →
      r.t + ackDelayMs ≤ t →
      (∃ k tx, i < k ∧ k < last_l.proto.length ∧ last_l.proto[k]? = some (.sent tx) ∧
        tx.t < r.t + ackDelayMs ∧ acksRx last_l.agreed (last_l.proto.take i) r tx = true) ∨
      AckDeferredBelow l nm r := by
  obtain ⟨ext, hown, hfrom, ⟨⟨cs_fin, hreads_fin, -, hack_fin, hlive_fin⟩, -, -, -⟩⟩ := hrec
  have hnm_fin : nm ∈ names (toHostLog (l ++ ext)) := by
    rw [toHostLog_append, names_append]; exact List.mem_append_left _ hnm
  have hrec_l := hreads.1 nm hnm
  have hrec_fin := hreads_fin.1 nm hnm_fin
  rw [toHostLog_append, subLog_append] at hrec_fin
  have htag_ext : ∀ x ∈ subLog nm (toHostLog ext), x.ev.below = [] ∧ ∀ te, x.ev.time = some te → t ≤ te := by
    have htags : ∀ x ∈ subLog nm (toHostLog ext), ∃ p, TagOk p x := by
      intro x hx
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hx
      have hk := hrec_fin.2.2.2.2.2.2.2.1 ((subLog nm (toHostLog l)).length + j) x (by
        rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; exact hj)
      obtain ⟨c, _, htag⟩ := hk
      exact ⟨c.pair, htag⟩
    intro x hx
    obtain ⟨p, htag⟩ := htags x hx
    have hmem_ext : ∀ xs : List (CallsEv Message), x ∈ subLog nm (toHostLog xs) →
        (∀ e ∈ xs, (HostCalls.form Message cfgOf secret tolPpm cfg cookies settled).Own e) →
        (∀ e ∈ xs, ∀ te, e.time = some te → t ≤ te) →
        x.ev.below = [] ∧ ∀ te, x.ev.time = some te → t ≤ te := by
      intro xs
      induction xs with
      | nil => intro h _ _; cases h
      | cons e rest ih =>
        intro h hown_s hfrom_s
        have hown_r := fun a ha => hown_s a (List.mem_cons_of_mem _ ha)
        have hfrom_r := fun a ha => hfrom_s a (List.mem_cons_of_mem _ ha)
        have he_own := hown_s e List.mem_cons_self
        have he_from := hfrom_s e List.mem_cons_self
        cases e with
        | host hev =>
          cases hev with
          | conn n y =>
            simp only [toHostLog, subLog] at h
            by_cases hn : n = nm
            · subst hn; simp only [↓reduceIte, List.mem_cons] at h
              rcases h with rfl | hr
              · refine ⟨?_, fun te hte => he_from te hte⟩
                have h1 : CallsEv.below (CallsEv.host (HostEv.conn n x)) = [] := he_own.1
                simp only [CallsEv.below, HostEv.below, Tagged.below, List.map_eq_nil_iff] at h1
                cases hbl : x.ev.below with
                | nil => rfl
                | cons b bs =>
                  rw [hbl] at h1; simp only [List.flatMap_cons, List.append_eq_nil_iff] at h1
                  cases b with
                  | segment s =>
                    have haddr : x.ev.addressed = true := by
                      cases hxe : x.ev with
                      | entry en =>
                        cases en with
                        | received _ _ => rfl
                        | wire w => cases w <;> simp [hxe, Ev.below] at hbl
                        | _ => simp [hxe, Ev.below] at hbl
                      | dropped _ _ _ => rfl
                      | reset _ _ _ => rfl
                      | rebuilt _ => simp [hxe, Ev.below] at hbl
                    have hp_some : x.pair = some p := htag.2.1 haddr
                    rw [hp_some] at h1; simp at h1
                  | _ => simp at h1
              · exact ih hr hown_r hfrom_r
            · simp only [hn, ↓reduceIte] at h; exact ih h hown_r hfrom_r
          | closed _ _ _ => have h1 := he_own.1; simp [HostCalls.form, CallsEv.below, HostEv.below] at h1
          | listen _ _ _ _ => have h1 := he_own.1; simp [HostCalls.form, CallsEv.below, HostEv.below] at h1
          | ignored _ _ => have h1 := he_own.1; simp [HostCalls.form, CallsEv.below, HostEv.below] at h1
          | discarded _ _ _ _ _ => have h1 := he_own.1; simp [HostCalls.form, CallsEv.below, HostEv.below] at h1
          | refused _ _ _ _ => have h1 := he_own.2; simp [HostCalls.form, CallsEv.above, HostEv.above] at h1
          | cookie _ _ _ _ => have h1 := he_own.1; simp [HostCalls.form, CallsEv.below, HostEv.below] at h1
          | cookieHeld _ _ => have h1 := he_own.1; simp [HostCalls.form, CallsEv.below, HostEv.below] at h1
          | dropped _ _ _ => have h1 := he_own.1; simp [HostCalls.form, CallsEv.below, HostEv.below] at h1
        | queueReport n t0 rep =>
          simp only [toHostLog, subLog] at h
          by_cases hn : n = nm
          · subst hn; simp only [↓reduceIte, List.mem_cons] at h
            rcases h with rfl | hr
            · refine ⟨rfl, fun te hte => ?_⟩
              simp only [Ev.time, Entry.time, Option.some.injEq] at hte; subst hte
              exact he_from t0 rfl
            · exact ih hr hown_r hfrom_r
          · simp only [hn, ↓reduceIte] at h; exact ih h hown_r hfrom_r
        | negativeAdvice n _ t0 =>
          simp only [toHostLog, subLog] at h
          by_cases hn : n = nm
          · subst hn; simp only [↓reduceIte, List.mem_cons] at h
            rcases h with rfl | hr
            · refine ⟨rfl, fun te hte => ?_⟩
              simp only [Ev.time, Entry.time, Option.some.injEq] at hte; subst hte
              exact he_from t0 rfl
            · exact ih hr hown_r hfrom_r
          · simp only [hn, ↓reduceIte] at h; exact ih h hown_r hfrom_r
        | closedOwe _ _ _ _ => have h1 := he_own.1; simp [HostCalls.form, CallsEv.below] at h1
        | cookieOwe _ _ _ _ _ => have h1 := he_own.1; simp [HostCalls.form, CallsEv.below] at h1
        | listenOwe _ _ _ _ _ => have h1 := he_own.1; simp [HostCalls.form, CallsEv.below] at h1
        | connRstOwe _ _ _ _ _ _ _ => have h1 := he_own.1; simp [HostCalls.form, CallsEv.below] at h1
        | abortOwe _ _ _ _ _ | release _ _ _ =>
          have h1 := he_own.2; simp [HostCalls.form, CallsEv.above] at h1
        | keepAliveAbortOwe t0 n _ _ _ =>
          simp only [toHostLog, subLog] at h
          by_cases hn : n = nm
          · subst hn; simp only [↓reduceIte, List.mem_cons] at h
            rcases h with rfl | rfl | rfl | hr
            all_goals
              first
              | exact ih hr hown_r hfrom_r
              | refine ⟨rfl, fun te hte => ?_⟩
                simp only [Ev.time, Entry.time, Option.some.injEq] at hte
                subst hte
                exact he_from t0 rfl
          · simp only [hn, ↓reduceIte] at h; exact ih h hown_r hfrom_r
        | unsentReply _ _ _ _ _ _ => have h1 := he_own.1; simp [HostCalls.form, CallsEv.below] at h1
        | unsentConnReply _ _ _ _ _ _ => have h1 := he_own.1; simp [HostCalls.form, CallsEv.below] at h1
        | unsentSeg _ _ _ _ _ _ => have h1 := he_own.1; simp [HostCalls.form, CallsEv.below] at h1
        | pathLimited _ _ _ _ _ _ => have h1 := he_own.1; simp [HostCalls.form, CallsEv.below] at h1
        | unmatchedIcmp _ _ => have h1 := he_own.1; simp [HostCalls.form, CallsEv.below] at h1
        | unmatchedPath _ _ _ _ _ => have h1 := he_own.1; simp [HostCalls.form, CallsEv.below] at h1
        | hostRefused _ _ _ => have h1 := he_own.2; simp [HostCalls.form, CallsEv.above] at h1
        | localSetting _ _ => have h1 := he_own.2; simp [HostCalls.form, CallsEv.above] at h1
        | upperRefusal _ => have h1 := he_own.2; simp [HostCalls.form, CallsEv.above] at h1
        | flushAbort _ _ | sendReply _ _ _ _ _ | sendConnReply _ _ _ _ _
        | deferred _ _ | pullReport _ _ _ | clockTick _ | droppedReply _ | resolution _ =>
          simp only [toHostLog] at h; exact ih h hown_r hfrom_r
    exact hmem_ext ext hx hown hfrom
  rcases recReads_prefix_proto_align hrec_l hrec_fin hcs hend hreop_clean hlisten_clean
      (fun x hx => (htag_ext x hx).1) (fun x hx => (htag_ext x hx).2)
      (TcpLayerCookie.no_rebuilt_of_quiet_suffix
        (by have opens := hreads_fin.2.cookieOpensOk; rwa [toHostLog_append] at opens)
        (fun x hx _ _ is => nomatch (congrArg Ev.below is).symm.trans (htag_ext x hx).1)) with
    hnil | ⟨c₂, rest₂, suf, ⟨pfx₂, hpfx₂⟩, hns, hpeq, hc₂_sp, hsuf⟩
  · rw [hnil]
    exact ⟨fun i _ _ _ hi => by simp at hi, fun i _ hi => by simp at hi⟩
  · have hc₂_mem : c₂ ∈ cs_fin nm := by rw [hpfx₂]; exact List.mem_append_right _ List.mem_cons_self
    have hdead₂ : AckDeadlinesOkCalls (l ++ ext) nm c₂.agreed c₂.proto := hack_fin nm hnm_fin c₂ hc₂_mem
    have hfin₂ : IncFinishedCalls (ownConfig cfgOf nm) secret tolPpm cfg (l ++ ext) nm c₂
        (hostStaleOffer (toHostLog (l ++ ext)) cs_fin nm c₂)
        (hostHandedOff (toHostLog (l ++ ext)) cs_fin nm c₂) := by
      have hl := hlive_fin nm hnm_fin; rw [hpfx₂] at hl
      exact incLive_of_split hl hns
    obtain ⟨_, _, _, _, _, _, hfinAck₂, -⟩ := hfin₂
    obtain ⟨net₁, _, _, htr₁⟩ := hrec_l.2.2.2.2.2.2.2.2 last_l (by rw [hcs]; simp)
    obtain ⟨net₂, _, _, htr₂⟩ := hrec_fin.2.2.2.2.2.2.2.2 c₂ hc₂_mem
    have he₁ : ∀ pe ∈ withPrefix last_l.proto, EventOk net₁ ((cfgOf secret).of nm) last_l.agreed pe :=
      htr₁.events_ok
    have he₂ : ∀ pe ∈ withPrefix (c₂.proto.take last_l.proto.length), EventOk net₂ ((cfgOf secret).of nm) c₂.agreed pe :=
      fun pe hpe => htr₂.events_ok pe (withPrefix_take_subset c₂.proto last_l.proto.length pe hpe)
    have hlen_pre : (c₂.proto.take last_l.proto.length).length = last_l.proto.length := hpeq.length_eq.symm
    have hdef_down : ∀ r₁ r₂ : Rx, r₁.t = r₂.t → r₁.t + ackDelayMs ≤ t →
        AckDeferredBelow (l ++ ext) nm r₂ → AckDeferredBelow l nm r₁ := by
      intro r₁ r₂ ht_eq hle ⟨t_def, hmem, hrle, hlt⟩
      rw [← ht_eq] at hrle hlt
      rcases List.mem_append.mp hmem with hl | hext
      · exact ⟨t_def, hl, hrle, hlt⟩
      · have hge := hfrom (.deferred t_def nm) hext t_def rfl
        omega
    have hget_pre : ∀ k, k < last_l.proto.length →
        c₂.proto[k]? = (c₂.proto.take last_l.proto.length)[k]? := by
      intro k hk
      conv_lhs => rw [hc₂_sp]
      rw [List.getElem?_append_left (by omega)]
    have htake_pre : ∀ k, k ≤ last_l.proto.length →
        c₂.proto.take k = (c₂.proto.take last_l.proto.length).take k := by
      intro k hk
      rw [List.take_take, Nat.min_eq_left hk]
    refine ⟨?_, ?_⟩
    · -- 1. `AckDeadlinesOkCalls l nm last_l.agreed last_l.proto`
      intro i j r₁ hij hi₁ hneeds₁ ⟨e₁, hj₁, hge₁⟩
      have hj_lt : j < last_l.proto.length := (List.getElem?_eq_some_iff.mp hj₁).1
      have hi_lt : i < last_l.proto.length := by omega
      obtain ⟨r₂, hi₂_pre, hrt, _, _⟩ := hpeq.rx_fields_at hi₁
      have hi₂ : c₂.proto[i]? = some (.received r₂) := by rw [hget_pre i hi_lt]; exact hi₂_pre
      have hneeds₂ : needsAck c₂.agreed (c₂.proto.take i) r₂ = true := by
        rw [htake_pre i (Nat.le_of_lt hi_lt)]
        exact hpeq.needsAck_imp i r₁ r₂ hi₁ hi₂_pre he₁ he₂ hneeds₁
      have hj₂ : c₂.proto[j]? = some e₁ := by
        rw [hget_pre j hj_lt]
        rcases hpeq with h | ⟨y₁, y₂, tail, h1, h2, -⟩
        · rw [← h]; exact hj₁
        · rw [h1] at hj₁; rw [h2]
          cases j with
          | zero => omega
          | succ j' => simpa using hj₁
      have he₁_le_t : e₁.time ≤ t := hproto_le e₁ (List.mem_of_getElem? hj₁)
      have hge₂ : ∃ e, c₂.proto[j]? = some e ∧ r₂.t + ackDelayMs ≤ e.time :=
        ⟨e₁, hj₂, by omega⟩
      rcases hdead₂ i j r₂ hij hi₂ hneeds₂ hge₂ with ⟨k, tx, hik, hkj, hk₂, htk, hacks₂⟩ | hdef₂
      · have hk_lt : k < last_l.proto.length := by omega
        have hk₂_pre : (c₂.proto.take last_l.proto.length)[k]? = some (.sent tx) := by
          rw [← hget_pre k hk_lt]; exact hk₂
        have hk₁ : last_l.proto[k]? = some (.sent tx) := hpeq.tx_at hk₂_pre
        have hacks₁ : acksRx last_l.agreed (last_l.proto.take i) r₁ tx = true := by
          rw [htake_pre i (Nat.le_of_lt hi_lt)] at hacks₂
          exact hpeq.acksRx_of_tx hik hi₁ hi₂_pre hk₁ hk₂_pre he₁ he₂ hneeds₁ hacks₂
        exact Or.inl ⟨k, tx, hik, hkj, hk₁, by omega, hacks₁⟩
      · exact Or.inr (hdef_down r₁ r₂ hrt (by omega) hdef₂)
    · -- 2. `hfresh` at time `t`
      intro i r₁ hi₁ hneeds₁ hle₁
      have hi_lt : i < last_l.proto.length := (List.getElem?_eq_some_iff.mp hi₁).1
      obtain ⟨r₂, hi₂_pre, hrt, _, _⟩ := hpeq.rx_fields_at hi₁
      have hi₂ : c₂.proto[i]? = some (.received r₂) := by rw [hget_pre i hi_lt]; exact hi₂_pre
      have hneeds₂ : needsAck c₂.agreed (c₂.proto.take i) r₂ = true := by
        rw [htake_pre i (Nat.le_of_lt hi_lt)]
        exact hpeq.needsAck_imp i r₁ r₂ hi₁ hi₂_pre he₁ he₂ hneeds₁
      rcases hfinAck₂ i r₂ hi₂ hneeds₂ with ⟨k, tx, hik, hk₂, htime_or_def, hacks₂⟩ | ⟨k, e, hik, hk₂, htime_or_def, hend_tk⟩
      · rcases htime_or_def with htk | hdef₂
        · have hk_lt : k < last_l.proto.length := by
            by_contra hge
            have hk_ge : (c₂.proto.take last_l.proto.length).length ≤ k := by omega
            rw [hc₂_sp, List.getElem?_append_right hk_ge] at hk₂
            have hge_t := hsuf (.sent tx) (List.mem_of_getElem? hk₂)
            change t ≤ tx.t at hge_t
            omega
          have hk₂_pre : (c₂.proto.take last_l.proto.length)[k]? = some (.sent tx) := by
            rw [← hget_pre k hk_lt]; exact hk₂
          have hk₁ : last_l.proto[k]? = some (.sent tx) := hpeq.tx_at hk₂_pre
          have hacks₁ : acksRx last_l.agreed (last_l.proto.take i) r₁ tx = true := by
            rw [htake_pre i (Nat.le_of_lt hi_lt)] at hacks₂
            exact hpeq.acksRx_of_tx hik hi₁ hi₂_pre hk₁ hk₂_pre he₁ he₂ hneeds₁ hacks₂
          exact Or.inl ⟨k, tx, hik, hk_lt, hk₁, by omega, hacks₁⟩
        · exact Or.inr (hdef_down r₁ r₂ hrt hle₁ hdef₂)
      · rcases htime_or_def with het | hdef₂
        · have hk_lt : k < last_l.proto.length := by
            by_contra hge
            have hk_ge : (c₂.proto.take last_l.proto.length).length ≤ k := by omega
            rw [hc₂_sp, List.getElem?_append_right hk_ge] at hk₂
            have hge_t := hsuf e (List.mem_of_getElem? hk₂)
            omega
          have htk_eq : c₂.proto.take (k + 1) = (c₂.proto.take last_l.proto.length).take (k + 1) :=
            htake_pre (k + 1) (by omega)
          rw [htk_eq] at hend_tk
          have hend_pre : ended (last_l.proto.take (k + 1)) = true := by
            rw [(hpeq.take (k + 1)).ended_eq]; exact hend_tk
          have hend_all : ended last_l.proto = true := by
            conv_lhs => rw [← List.take_append_drop (k + 1) last_l.proto]
            exact ended_of_prefix_ended hend_pre
          rw [hend_all] at hend; cases hend
        · exact Or.inr (hdef_down r₁ r₂ hrt hle₁ hdef₂)

#print axioms ackDeadlines_and_fresh_of_recoverable

/-! ## Closed-incarnation alignment & timed `FinishedAckOkCalls` extraction -/

theorem finishedAckOkCalls_of_ended_ackDeadlines {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {l : List (CallsEv Message)} {nm : Nat} {a : Agreed} {p : List Event}
    (hv : ValidTraceUntimed cfgOf secret net tolPpm a p)
    (hend : ended p = true)
    (hdead : AckDeadlinesOkCalls l nm a p) :
    FinishedAckOkCalls l nm a p := by
  intro i r hi hneeds
  have hilt : i < p.length := (List.getElem?_eq_some_iff.mp hi).1
  have hne : p ≠ [] := fun h => by subst h; simp at hilt
  let j := p.length - 1
  have hjlt : j < p.length := by omega
  have hj : p[j]? = some (p[j]'hjlt) := List.getElem?_eq_getElem hjlt
  set e_last := p[j]'hjlt
  have hij : i < j := by
    by_contra hge
    have heq : i = j := by omega
    subst heq
    have hsp : p = p.take j ++ [.received r] := by
      have h1 := List.take_append_drop j p
      have h2 : p.drop j = [e_last] := by
        have hlen_d : (p.drop j).length = 1 := by simp [j]; omega
        cases hd : p.drop j with
        | nil => rw [hd] at hlen_d; simp at hlen_d
        | cons x xs =>
          rw [hd] at hlen_d
          simp only [List.length_cons] at hlen_d
          have hxs : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hxs
          have hx : (p.drop j)[0]? = some x := by rw [hd]; rfl
          rw [List.getElem?_drop, Nat.add_zero, hj] at hx
          cases hx; rfl
      have her : e_last = .received r := by rw [hj] at hi; exact Option.some.inj hi
      conv_lhs => rw [← h1]
      rw [h2, her]
    have hev_j : EventOk net (cfgOf secret) a (p.take j, .received r) :=
      hv.2.2.2.2.2.2.2.2.2.2 _ (withPrefix_getElem?_mem hi)
    have hend_pre : ended (p.take j) = false := hev_j.2.1
    have hend' : ended (p.take j ++ [.received r]) = true := hsp ▸ hend
    rw [ResetProgress.ended_append, hend_pre, Bool.false_or] at hend'
    have htk_f : r.taken = false := by
      unfold Rx.taken
      cases hact : r.d.action <;> simp [hact] at hend' ⊢
    unfold needsAck at hneeds
    rw [htk_f, Bool.false_and] at hneeds
    cases hneeds
  have hend_j : ended (p.take (j + 1)) = true := by
    have hjl : j + 1 = p.length := by omega
    rw [hjl, List.take_length]; exact hend
  by_cases hlt : e_last.time < r.t + ackDelayMs
  · exact Or.inr ⟨j, e_last, hij, hj, Or.inl hlt, hend_j⟩
  · rcases hdead i j r hij hi hneeds ⟨e_last, hj, by omega⟩ with
      ⟨k, tx, hik, _, hk, htk, hacks⟩ | hdef
    · exact Or.inl ⟨k, tx, hik, hk, Or.inl htk, hacks⟩
    · exact Or.inr ⟨j, e_last, hij, hj, Or.inr hdef, hend_j⟩

theorem closed_inc_ackDeadlines_and_finished_of_recoverable {cookies : Option TcpProtoSpec.Cookie.Tag} {Secret : Type}
    {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {l : List (CallsEv Message)} {cs_l : Nat → List (Inc Message)}
    {nm : Nat} {inc : Inc Message} {t : Nat}
    (hrec : (HostCalls.form Message cfgOf secret tolPpm cfg cookies settled).Recoverable l t)
    (hreads : HostReads cfgOf secret tolPpm cfg (toHostLog l) cs_l cookies)
    (hnm : nm ∈ names (toHostLog l))
    (hinc : inc ∈ cs_l nm)
    (hend : ended inc.proto = true)
    (hreop_clean : Uniq.AllReopenClean (cs_l nm))
    (hlisten_clean : Uniq.AllListenStartClean (cs_l nm))
    (hproto_le : ∀ e ∈ inc.proto, e.time ≤ t) :
    AckDeadlinesOkCalls l nm inc.agreed inc.proto ∧
    FinishedAckOkCalls l nm inc.agreed inc.proto := by
  obtain ⟨ext, hown, hfrom, ⟨⟨cs_fin, hreads_fin, -, hack_fin, -⟩, -, -, -⟩⟩ := hrec
  have hnm_fin : nm ∈ names (toHostLog (l ++ ext)) := by
    rw [toHostLog_append, names_append]; exact List.mem_append_left _ hnm
  have hrec_l := hreads.1 nm hnm
  have hrec_fin := hreads_fin.1 nm hnm_fin
  rw [toHostLog_append, subLog_append] at hrec_fin
  have halign := Uniq.recReads_proto_align hrec_l hrec_fin hreop_clean hlisten_clean inc hinc
  have hok₁ := hrec_l.2.2.2.2.2.2.2.2
  have hok₂ := hrec_fin.2.2.2.2.2.2.2.2
  rcases halign with hemp | ⟨c₂, rest₂, hsuffix, hended, _⟩
  · rw [hemp] at hend; cases hend
  have hc₂_mem : c₂ ∈ cs_fin nm := hsuffix.subset List.mem_cons_self
  have hpeq : ProtoEquiv inc.proto c₂.proto := protoEquiv_of_protoRel (hended hend)
  have hdead₂ : AckDeadlinesOkCalls (l ++ ext) nm c₂.agreed c₂.proto := hack_fin nm hnm_fin c₂ hc₂_mem
  obtain ⟨net₁, _, _, htr₁⟩ := hok₁ inc hinc
  obtain ⟨net₂, _, _, htr₂⟩ := hok₂ c₂ hc₂_mem
  have he₁ : ∀ pe ∈ withPrefix inc.proto, EventOk net₁ ((cfgOf secret).of nm) inc.agreed pe :=
    htr₁.events_ok
  have he₂ : ∀ pe ∈ withPrefix c₂.proto, EventOk net₂ ((cfgOf secret).of nm) c₂.agreed pe :=
    htr₂.events_ok
  have hdead₁ : AckDeadlinesOkCalls l nm inc.agreed inc.proto := by
    intro i j r₁ hij hi₁ hneeds₁ ⟨e₁, hj₁, hge₁⟩
    obtain ⟨r₂, hi₂, hrt, _, _⟩ := hpeq.rx_fields_at hi₁
    have hneeds₂ : needsAck c₂.agreed (c₂.proto.take i) r₂ = true :=
      hpeq.needsAck_imp i r₁ r₂ hi₁ hi₂ he₁ he₂ hneeds₁
    have hj₂ : c₂.proto[j]? = some e₁ := by
      rcases hpeq with h | ⟨y₁, y₂, tail, h1, h2, -⟩
      · rw [← h]; exact hj₁
      · rw [h1] at hj₁; rw [h2]
        cases j with
        | zero => omega
        | succ j' => simpa using hj₁
    have he₁_le_t : e₁.time ≤ t := hproto_le e₁ (List.mem_of_getElem? hj₁)
    rcases hdead₂ i j r₂ hij hi₂ hneeds₂ ⟨e₁, hj₂, by omega⟩ with ⟨k, tx, hik, hkj, hk₂, htk, hacks₂⟩ | hdef₂
    · have hk₁ : inc.proto[k]? = some (.sent tx) := hpeq.tx_at hk₂
      have hacks₁ : acksRx inc.agreed (inc.proto.take i) r₁ tx = true :=
        hpeq.acksRx_of_tx hik hi₁ hi₂ hk₁ hk₂ he₁ he₂ hneeds₁ hacks₂
      exact Or.inl ⟨k, tx, hik, hkj, hk₁, by omega, hacks₁⟩
    · obtain ⟨t_def, hmem, hrle, hlt⟩ := hdef₂
      rw [← hrt] at hrle hlt
      rcases List.mem_append.mp hmem with hl | hext
      · exact Or.inr ⟨t_def, hl, hrle, hlt⟩
      · have hge := hfrom (.deferred t_def nm) hext t_def rfl
        omega
  exact ⟨hdead₁, finishedAckOkCalls_of_ended_ackDeadlines htr₁.2.2.2.2.1 hend hdead₁⟩

#print axioms finishedAckOkCalls_of_ended_ackDeadlines
#print axioms closed_inc_ackDeadlines_and_finished_of_recoverable

end TcpLayerTopDataAlign
