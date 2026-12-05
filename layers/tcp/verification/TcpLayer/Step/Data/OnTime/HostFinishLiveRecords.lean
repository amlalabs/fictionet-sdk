import TcpLayer.Step.Data.OnTime.HostReadsAppendFinish

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv (Msg)
open TcpLayerTopRecoverable
open TcpLayerTopDataEndpointFinish TcpLayerTopDataKept

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataOnTime

variable {Message : Type}

/-! # Universal `OnTime` / `Recoverable` constructor (`TcpLayerTopDataOnTime`)

Combines:
* `TcpLayerTopDataEndpointFinish.endpoint_reclaim_finish_with` (pure endpoint finish suffix),
* `TcpLayerTopRecoverable` (`HostReads` helpers),
* `TcpLayerTopDataAlign.ackDeadlines_and_fresh_of_recoverable` (prefix alignment & ACK deadline extraction),
* `HostCalls.drainAll` (draining owed resets & pending reports)

to prove:
* `incReopens_append_finish`: a `ValidFinishEntry` suffix on a live record's last
  incarnation keeps `IncReopens` (with `hostReads_append_finish` in
  `HostReadsAppendFinish`, it keeps `HostReads`).
* `host_finish_live_records`: finishes any finite set of live records + drains `owedState`
  and `pendingReports` at time `t`, yielding `(HostCalls.form ...).Recoverable l' t`!
-/

/-! ## `IncReopens` preservation under a `ValidFinishEntry` suffix -/

private theorem sndState_append_finish {net : Network} {p : Pair Address} {t : Nat}
    {a : Agreed} {pre : List Event} {suf : List (Entry Message)}
    (hvf : ∀ e ∈ suf, ValidFinishEntry net p t e)
    (hrst_only : ∀ tx m, .sent tx m ∈ suf → tx.seg.header.flags.rst = true ∧ tx.seg.isSyn = false) :
    sndState a (pre ++ proj suf) = sndState a pre := by
  induction suf using List.reverseRecOn with
  | nil => simp [proj]
  | append_singleton init e ih =>
    rw [proj_append, ← List.append_assoc]
    have hpre := ih (fun x hx => hvf x (List.mem_append_left _ hx))
      (fun tx m hm => hrst_only tx m (List.mem_append_left _ hm))
    rcases (hvf e (List.mem_append_right _ List.mem_cons_self)).2.2.2.2.2 with
      ⟨t0, rfl⟩ | ⟨tx, m, rfl⟩ | ⟨t0, cl, rfl⟩ | ⟨t0, r, rfl⟩
    · have h0 : proj ([Entry.reclaimed t0] : List (Entry Message)) = [] := rfl
      rw [h0, List.append_nil]; exact hpre
    · obtain ⟨hrst, _⟩ := hrst_only tx m (List.mem_append_right _ List.mem_cons_self)
      have h1 : proj ([Entry.sent tx m] : List (Entry Message)) = [Event.sent tx] := rfl
      rw [h1, sndState_snoc_rst _ _ _ hrst]; exact hpre
    · have h1 : proj ([Entry.wire (Event.closed t0 cl)] : List (Entry Message)) = [Event.closed t0 cl] := rfl
      rw [h1]
      unfold sndState
      rw [withPrefix_append, List.foldl_append]
      simp only [withPrefixAux, List.foldl_cons, List.foldl_nil, sndStep]
      exact hpre
    · have h0 : proj ([Entry.report t0 r] : List (Entry Message)) = [] := rfl
      rw [h0, List.append_nil]; exact hpre

private theorem entries_map_entry (es : List (Entry Message)) :
    entries (es.map Ev.entry) = es := by
  induction es with
  | nil => rfl
  | cons a tl ih => simp [entries, ih]

theorem incReopens_append_finish {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
    {net : Network} {pre : List (Inc Message)} {c : Inc Message}
    {t : Nat} {cause : CloseCause} {suf : List (Entry Message)}
    (hlink : Linked none ((pre ++ [c]).map Inc.toConn))
    (hpairs : PairsLinked (pre ++ [c]))
    (hre : IncReopens cfgOf secret tolPpm (pre ++ [c]))
    (hnet : network c.pair = some net)
    (hvf : ∀ e ∈ suf, ValidFinishEntry net c.pair t e)
    (hrst_only : ∀ tx m, .sent tx m ∈ suf → tx.seg.header.flags.rst = true ∧ tx.seg.isSyn = false)
    (hvalid : ValidTraceUntimed cfgOf secret net tolPpm c.agreed (proj (entries c.log ++ suf)))
    (hlast : (proj (entries c.log ++ suf)).getLast? = some (.closed t cause))
    (hcause_ne : cause ≠ .toListenTimeout)
    (ht_ge : ∀ b ∈ pre, ∀ ev ∈ b.proto, ev.time ≤ t) :
    IncReopens cfgOf secret tolPpm (pre ++ [extendOwn c (suf.map Ev.entry)]) := by
  set c' := extendOwn c (suf.map Ev.entry) with hc'
  have hc'_proto : c'.proto = c.proto ++ proj suf := by
    unfold Conn.proto Conn.log
    simp only [c', extendOwn, ← List.append_assoc, entries_append, entries_map_entry, proj_append]
  have hlog_eq : entries c.log ++ suf = entries c'.log := by
    unfold Conn.log; simp only [c', extendOwn, ← List.append_assoc, entries_append, entries_map_entry]
  rw [hlog_eq] at hvalid hlast
  have hpair_reop : ∀ (xs : List (Inc Message)) (b : Option (Conn Message)),
      Linked b ((xs ++ [c]).map Inc.toConn) →
      PairsLinked (xs ++ [c]) →
      IncReopens cfgOf secret tolPpm (xs ++ [c]) →
      (∀ d ∈ xs, ∀ ev ∈ d.proto, ev.time ≤ t) →
      IncReopens cfgOf secret tolPpm (xs ++ [c']) := by
    intro xs
    induction xs with
    | nil => intro _ _ _ _ _; trivial
    | cons a rest ih =>
      intro b hlk hpr hro htg
      cases rest with
      | nil =>
        simp only [List.cons_append, List.nil_append, IncReopens, PairsLinked] at hpr hro ⊢
        refine ⟨fun hst net0 hnet0 => ?_, trivial⟩
        have hst_c : c.start = .reopened := hst
        have ha_pair : c.pair = a.pair := by
          rcases hpr.1 with h | ⟨h, _⟩
          · exact h
          · rcases h with h | h <;> rw [hst_c] at h <;> cases h
        have hnet_eq : net0 = net := by rw [← ha_pair, hnet] at hnet0; exact (Option.some.inj hnet0).symm
        subst hnet_eq
        have hro0 := hro.1 hst_c net0 hnet0
        obtain ⟨hv_a, _, ⟨x, y, tail, hgl_a, hreop_x, hc_eq, ht_xy, hb_xy, ha_xy⟩, hisn, _, hTie⟩ := hro0
        refine ⟨hv_a, hvalid, ⟨x, y, tail ++ proj suf, hgl_a, hreop_x, ?_, ht_xy, hb_xy, ha_xy⟩, ?_, ?_, hTie⟩
        · rw [hc'_proto, hc_eq, List.cons_append]
        · intro iss hiss
          rw [hc'_proto, sndState_append_finish hvf hrst_only] at hiss
          exact hisn iss hiss
        · rintro (⟨z, hgl_z, _⟩ | ⟨t0, hgl_c⟩)
          · change c'.proto.getLast? = some (.closed t cause) at hlast
            rw [hlast] at hgl_z; cases hgl_z
          · change c'.proto.getLast? = some (.closed t cause) at hlast
            rw [hlast] at hgl_c
            simp only [Option.some.injEq, Event.closed.injEq] at hgl_c
            exact False.elim (hcause_ne hgl_c.2)
      | cons d rest' =>
        cases rest' with
        | nil =>
          simp only [List.cons_append, List.nil_append, IncReopens, PairsLinked, List.map_cons, List.map_nil] at hpr hro ⊢
          rcases hlk with ⟨hfol_ad, hlk_tail⟩
          refine ⟨fun hst net0 hnet0 => ?_, ?_⟩
          · have hro0 := hro.1 hst net0 hnet0
            by_cases hres : c.start.isResumed = true
            · obtain ⟨r_flag, hr_eq⟩ : ∃ r, c.start = .resumed r := by
                cases hs0 : c.start <;> simp [Start.isResumed, hs0] at hres ⊢
              have hd_pair : d.pair = a.pair := by
                rcases hpr.1 with h | ⟨h, _⟩
                · exact h
                · rcases h with h | h <;> rw [hst] at h <;> cases h
              have hc_pair : c.pair = d.pair := by
                rcases hpr.2.1 with h | ⟨h, _⟩
                · exact h
                · rcases h with h | h <;> rw [hr_eq] at h <;> cases h
              have hnet_eq : net0 = net := by
                rw [← hd_pair, ← hc_pair, hnet] at hnet0; exact (Option.some.inj hnet0).symm
              subst hnet_eq
              obtain ⟨hv_a, hv_d, hxy, hisn, hres_old, hTie⟩ := hro0
              refine ⟨hv_a, hv_d, hxy, hisn, fun htl => ?_, hTie⟩
              have hfol_dc := hlk_tail.1.2.2
              rw [show c.toConn.start = .resumed r_flag from hr_eq] at hfol_dc
              obtain ⟨bc, hbc, hcar_c, hag_c, -⟩ := hfol_dc
              simp only [Option.some.injEq] at hbc; subst hbc
              have hfol_ad' := hfol_ad.2.2
              rw [hst] at hfol_ad'
              obtain ⟨x0, _, m0, hgl_a, _⟩ := hfol_ad'
              have hdrop_proj : proj (entries a.log.dropLast) = a.proto.dropLast := by
                have hne_a : a.log ≠ [] := fun h => by rw [h] at hgl_a; cases hgl_a
                have hsp : a.log = a.log.dropLast ++ [.entry (.received x0 m0)] := by
                  have h1 := List.dropLast_append_getLast hne_a
                  have h2 : a.log.getLast hne_a = .entry (.received x0 m0) := by
                    rw [List.getLast?_eq_some_getLast hne_a] at hgl_a; exact Option.some.inj hgl_a
                  rw [h2] at h1; exact h1.symm
                have hp : a.proto = proj (entries a.log.dropLast) ++ [.received x0] := by
                  unfold Conn.proto; conv_lhs => rw [hsp, entries_append, proj_append]
                  simp [entries, proj, Entry.event?]
                rw [hp]; simp
              have hproto_eq : a.proto.dropLast ++ proj (entries (resumedOwn [c'.toConn])) = c'.proto := by
                simp only [resumedOwn, c', extendOwn, hres, ↓reduceIte]
                have savedProjection : proj (entries c.carried) = a.proto.dropLast := by
                  rw [hcar_c, resumeCarried_proj, hdrop_proj]
                change a.proto.dropLast ++ proj (entries (c.own ++ List.map Ev.entry suf)) =
                  proj (entries (c.carried ++ (c.own ++ List.map Ev.entry suf)))
                rw [entries_append c.carried, proj_append (entries c.carried), savedProjection]
              refine ⟨?_, ?_⟩
              · rw [hproto_eq, ← hag_c]
                exact hvalid
              · intro last hlast_d e he
                simp only [resumedOwn, c', extendOwn, hres, ↓reduceIte,
                  entries_append, entries_map_entry, proj_append, List.mem_append] at he
                rcases he with he_old | he_suf
                · exact (hres_old htl).2 last hlast_d e (by simpa [resumedOwn, hres] using he_old)
                · obtain ⟨ent, hent, hev⟩ := List.mem_filterMap.mp he_suf
                  have ht_ent : ent.time = t := (hvf ent hent).2.2.1
                  have ht_ev : e.time = t := by
                    cases ent with
                    | user t0 uc =>
                      cases uc <;> simp [Entry.event?] at hev
                      subst hev; exact ht_ent
                    | wire _ | sent _ _ | received _ _ =>
                      simp [Entry.event?] at hev; subst hev; simpa [Entry.time, Event.time] using ht_ent
                    | _ => simp [Entry.event?] at hev
                  rw [ht_ev]
                  exact htg d (List.mem_cons_of_mem _ List.mem_cons_self) last (List.mem_of_getLast? hlast_d)
            · have hro_eq : resumedOwn [c'.toConn] = resumedOwn [c.toConn] := by
                simp [resumedOwn, c', extendOwn, hres]
              rw [hro_eq]; exact hro0
          · exact ih (some a.toConn) hlk_tail hpr.2 hro.2
              (fun x hx => htg x (List.mem_cons_of_mem _ hx))
        | cons e rest'' =>
          simp only [List.cons_append, IncReopens, PairsLinked, List.map_cons] at hpr hro ⊢
          rcases hlk with ⟨_, hlk_tail⟩
          refine ⟨?_, ?_⟩
          · have hro_eq : resumedOwn (e.toConn :: (rest'' ++ [c']).map Inc.toConn) =
                resumedOwn (e.toConn :: (rest'' ++ [c]).map Inc.toConn) := by
              simp [resumedOwn]
            rw [hro_eq]; exact hro.1
          · exact ih (some a.toConn) hlk_tail hpr.2 hro.2
              (fun x hx => htg x (List.mem_cons_of_mem _ hx))
  exact hpair_reop pre none hlink hpairs hre ht_ge

private theorem incFinishedCalls_of_finish {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {l : List (CallsEv Message)} {nm : Nat} {c : Inc Message}
    {net : Network} {suf : List (Entry Message)}
    (hnet : network c.pair = some net)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg c.agreed (entries c.log ++ suf) c.start.isReopened)
    (hdead : AckDeadlinesOkCalls l nm c.agreed (proj (entries c.log ++ suf)))
    (how : owedReplies c.agreed (proj (entries c.log ++ suf)) = [])
    (hpa : pendingAbort c.agreed (proj (entries c.log ++ suf)) = false)
    (hfinAck : FinishedAckOkCalls l nm c.agreed (proj (entries c.log ++ suf)))
    (hnp : NoPendingEndpointObligations cfg c.agreed (entries c.log ++ suf) c.start.isReopened)
    (hend : ended (proj (entries c.log ++ suf)) = true) :
    let c' := extendOwn c (suf.map Ev.entry)
    AckDeadlinesOkCalls l nm c'.agreed c'.proto ∧
    IncFinishedCalls cfgOf secret tolPpm cfg l nm c' := by
  intro c'
  have hlog_eq : entries c'.log = entries c.log ++ suf := by
    unfold Conn.log; simp [c', extendOwn, ← List.append_assoc, entries_append, entries_map_entry]
  have hpro_eq : c'.proto = proj (entries c.log ++ suf) := by
    unfold Conn.proto; rw [hlog_eq]
  unfold IncFinishedCalls
  rw [hpro_eq, hlog_eq]
  refine ⟨hdead, net, hnet, htr, hdead, how, hpa, hfinAck,
    fun _ => hend, hnp, fun _ => Or.inr hend, fun _ => hend,
    fun _ _ _ _ _ => Or.inr (Or.inr hend), fun _ _ _ _ _ _ _ => Or.inr hend⟩

/-- Finish a list of distinct live records `todo` at time `t`, then drain all owed resets
and pending reports at time `t`, proving `(HostCalls.form ...).Recoverable l t`. -/
theorem host_finish_live_records {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    {st : OwedState} {prs : List (Nat × Report)} {t : Nat}
    (todo : List Nat) (hnodup : todo.Nodup)
    (hR : HostReads cfgOf secret tolPpm cfg (toHostLog l) cs)
    (hst : owedState l = some st)
    (hprs : pendingReports l = some prs)
    (hnd : NonDecreasing l)
    (unmatched : UnmatchedIcmpOk cfgOf secret tolPpm cfg l)
    (hostLimit : (cfgOf secret).hostChallengeLimit = none)
    (hle : (HostCalls.form Msg cfgOf secret tolPpm cfg).latest l ≤ t)
    (hhost_le : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ t)
    (hdone : ∀ nm ∈ names (toHostLog l), nm ∉ todo →
      (∀ c ∈ cs nm, AckDeadlinesOkCalls l nm c.agreed c.proto) ∧
      IncLive (IncFinishedCalls cfgOf secret tolPpm cfg l nm) (cs nm))
    (htodo : ∀ nm ∈ todo, nm ∈ names (toHostLog l) ∧
      ∃ pre c, cs nm = pre ++ [c] ∧
        (∀ d ∈ pre, AckDeadlinesOkCalls l nm d.agreed d.proto ∧
          IncFinishedCalls cfgOf secret tolPpm cfg l nm d) ∧
        ReadyToFinish cfgOf secret tolPpm cfg l nm t pre c) :
    (HostCalls.form Msg cfgOf secret tolPpm cfg).Recoverable l t := by
  induction todo generalizing l cs st prs with
  | nil =>
    let dr := drainAll (Message := Msg) t st prs
    refine ⟨dr, drainAll_own t st prs, ?_, ?_⟩
    · intro e he ta hta
      have hte := drainAll_time t st prs e he
      change e.time = some ta at hta
      rw [hte] at hta; cases hta; exact Nat.le_refl _
    · have hsub : ∀ e ∈ l, e ∈ l ++ dr := fun e he => List.mem_append_left _ he
      have hto : toHostLog (l ++ dr) = toHostLog l := by
        rw [toHostLog_append, drainAll_toHostLog, List.append_nil]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hto]
        refine ⟨cs, hR,
          fun nm hnm c hc => ackDeadlinesOkCalls_mono hsub ((hdone nm hnm (by simp)).1 c hc),
          fun nm hnm => TcpLayerTopRecoverable.incLive_mono (fun _ => incFinishedCalls_mono hsub) (hdone nm hnm (by simp)).2⟩
      · unfold owedState at hst ⊢
        rw [owedFrom_append, hst, Option.bind_some]
        unfold dr drainAll
        rw [owedFrom_append, owedFrom_append, drainReplies_owedFrom, Option.bind_some,
          drainAborts_owedFrom, Option.bind_some, drainReports_owedFrom]
      · unfold pendingReports at hprs ⊢
        rw [pendingReportsFrom_append, hprs, Option.bind_some]
        unfold dr drainAll
        rw [pendingReportsFrom_append, pendingReportsFrom_append, drainReplies_pendingReports,
          Option.bind_some, drainAborts_pendingReports, Option.bind_some, drainReports_pendingReports]
      · refine ⟨nonDecreasing_append_const (cfgOf := cfgOf) (secret := secret) (tolPpm := tolPpm)
          (cfg := cfg) hnd hle (drainAll_time t st prs), ?_,
          hostChallengeThrottleOk_without_host_limit (tolPpm := tolPpm) (cfg := cfg) (l := l ++ dr) hostLimit⟩
        apply unmatchedIcmpOk_append unmatched
        intro e member ti imp equal
        have owned := drainAll_own (Message := Msg) (cfgOf := cfgOf) (secret := secret) (tolPpm := tolPpm)
          (cfg := cfg) t st prs e member
        rw [equal] at owned
        simpa [HostCalls.form, CallsEv.below] using owned.1
  | cons nm rest ih =>
    obtain ⟨hnm_not_in, hnd_rest⟩ := List.nodup_cons.mp hnodup
    obtain ⟨hnm_mem, pre, c, hcs_nm, hpre_fin,
      net, suf, cause, hnet, hne, hvf, noHardIcmp, hrst_only, htr', hdead', how', hpa', hfinAck', hnp', hend', hlast', hcause_ne, causeNotIcmp, ht_pre⟩ :=
      htodo nm List.mem_cons_self
    let step : List (CallsEv Msg) := suf.map (finishEntryToCalls nm c.pair)
    let c' : Inc Msg := extendOwn c (suf.map Ev.entry)
    let cs' : Nat → List (Inc Msg) := fun n => if n = nm then pre ++ [c'] else cs n
    have hstep_own : ∀ e ∈ step, (HostCalls.form Msg cfgOf secret tolPpm cfg).Own e := by
      intro e he; obtain ⟨ent, hent, rfl⟩ := List.mem_map.mp he
      exact finishEntryToCalls_own (hvf ent hent)
    have unmatched' : UnmatchedIcmpOk cfgOf secret tolPpm cfg (l ++ step) := by
      apply unmatchedIcmpOk_append unmatched
      intro e member ti imp equal
      have owned := hstep_own e member
      rw [equal] at owned
      simpa [HostCalls.form, CallsEv.below] using owned.1
    have hstep_time : ∀ e ∈ step, e.time = some t := by
      intro e he; obtain ⟨ent, hent, rfl⟩ := List.mem_map.mp he
      exact finishEntryToCalls_time (hvf ent hent)
    have hsub_l : ∀ e ∈ l, e ∈ l ++ step := fun e he => List.mem_append_left _ he
    have hto_step : toHostLog (l ++ step) = toHostLog l ++ (suf.map (finishEntryToTag c.pair)).map (HostEv.conn nm) := by
      rw [toHostLog_append, finishEntryToCalls_toHostLog, List.map_map]; rfl
    have hrec_nm := hR.1 nm hnm_mem
    rw [hcs_nm] at hrec_nm
    have hok_c' : c'.Ok cfgOf secret tolPpm cfg := by
      obtain ⟨net0, hnet0, hown_ok, _⟩ := hrec_nm.2.2.2.2.2.2.2.2 c (by simp)
      have hnet_eq : net0 = net := by rw [hnet] at hnet0; exact (Option.some.inj hnet0).symm
      subst hnet_eq
      refine ⟨net0, hnet, ?_, ?_⟩
      · intro e he
        rcases List.mem_append.mp he with ho | hs
        · exact hown_ok e ho
        · obtain ⟨ent, hent, rfl⟩ := List.mem_map.mp hs; exact (hvf ent hent).2.2.2.1
      · have hlog_eq : entries c'.log = entries c.log ++ suf := by
          unfold Conn.log; simp [c', extendOwn, ← List.append_assoc, entries_append, entries_map_entry]
        rw [hlog_eq]; exact htr'
    have hre_c' : IncReopens cfgOf secret tolPpm (pre ++ [c']) :=
      incReopens_append_finish hrec_nm.2.1 hrec_nm.2.2.1 hrec_nm.2.2.2.1 hnet hvf hrst_only
        htr'.2.2.2.2.1 hlast' hcause_ne ht_pre
    have hnext_c' : nextStart c'.toConn = .fresh := by
      unfold nextStart
      have hpro_eq : c'.toConn.proto = proj (entries c.log ++ suf) := by
        unfold Conn.proto Conn.log
        simp [c', extendOwn, ← List.append_assoc, entries_append, entries_map_entry]
      rw [hpro_eq, hlast']
      cases cause <;> first | rfl | exact absurd rfl hcause_ne | exact absurd rfl (causeNotIcmp _)
    have hR' : HostReads cfgOf secret tolPpm cfg (toHostLog (l ++ step)) cs' := by
      rw [hto_step]
      exact hostReads_append_finish hR hnm_mem hcs_nm hne hvf noHardIcmp hrst_only hhost_le hnext_c' hok_c' hre_c'
    have hst' : owedState (l ++ step) = some st := by
      unfold owedState at hst ⊢
      rw [owedFrom_append, hst, Option.bind_some]
      exact finishEntryToCalls_owedFrom hvf st
    obtain ⟨prs', hprs'_step⟩ := finishEntryToCalls_pendingReportsFrom hvf prs
    have hprs' : pendingReports (l ++ step) = some prs' := by
      unfold pendingReports at hprs ⊢
      rw [pendingReportsFrom_append, hprs, Option.bind_some, hprs'_step]
    have hnd' : NonDecreasing (l ++ step) :=
      nonDecreasing_append_const (cfgOf := cfgOf) (secret := secret) (tolPpm := tolPpm)
        (cfg := cfg) hnd hle hstep_time
    have hle' : (HostCalls.form Msg cfgOf secret tolPpm cfg).latest (l ++ step) ≤ t := by
      rw [latest_append_eq]
      have hls : (HostCalls.form Msg cfgOf secret tolPpm cfg).latest step ≤ t := by
        clear hR hR' hst hst' hprs hprs' hnd hnd' hdone htodo
        generalize step = ys at hstep_own hstep_time ⊢
        induction ys with
        | nil => exact Nat.zero_le _
        | cons a tl ihs =>
          have ha := hstep_time a List.mem_cons_self
          have htl := ihs (fun e he => hstep_own e (List.mem_cons_of_mem _ he))
            (fun e he => hstep_time e (List.mem_cons_of_mem _ he))
          have hcons : (HostCalls.form Msg cfgOf secret tolPpm cfg).latest (a :: tl) =
              max (a.time.getD 0) ((HostCalls.form Msg cfgOf secret tolPpm cfg).latest tl) := rfl
          rw [hcons, ha]; dsimp only [Option.getD]; omega
      omega
    have hhost_le' : ∀ e ∈ toHostLog (l ++ step), ∀ ta, e.time = some ta → ta ≤ t := by
      rw [hto_step]; intro e he ta hta
      rcases List.mem_append.mp he with hl0 | hs0
      · exact hhost_le e hl0 ta hta
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hs0
        obtain ⟨ent, hent, rfl⟩ := List.mem_map.mp hx
        change (finishEntryToTag c.pair ent).ev.time = some ta at hta
        rw [finishEntryToTag_ev] at hta
        simp only [Ev.time, (hvf ent hent).2.2.1, Option.some.injEq] at hta
        omega
    have hinc_all_live : ∀ xs : List (Inc Msg),
        (∀ d ∈ xs, IncFinishedCalls cfgOf secret tolPpm cfg (l ++ step) nm d) →
        IncLive (IncFinishedCalls cfgOf secret tolPpm cfg (l ++ step) nm) xs := by
      intro xs hall
      induction xs with
      | nil => trivial
      | cons a tl ihx => exact ⟨fun _ => hall a List.mem_cons_self, ihx (fun d hd => hall d (List.mem_cons_of_mem _ hd))⟩
    obtain ⟨hdead_c', hfin_c'⟩ := incFinishedCalls_of_finish hnet htr'
      (ackDeadlinesOkCalls_mono hsub_l hdead') how' hpa'
      (finishedAckOkCalls_mono hsub_l hfinAck') hnp' hend'
    have hdone' : ∀ n ∈ names (toHostLog (l ++ step)), n ∉ rest →
        (∀ d ∈ cs' n, AckDeadlinesOkCalls (l ++ step) n d.agreed d.proto) ∧
        IncLive (IncFinishedCalls cfgOf secret tolPpm cfg (l ++ step) n) (cs' n) := by
      intro n hn hnr
      by_cases hnn : n = nm
      · subst hnn
        simp only [cs', ↓reduceIte]
        refine ⟨?_, hinc_all_live _ ?_⟩
        · intro d hd
          rcases List.mem_append.mp hd with hp | hc0
          · exact ackDeadlinesOkCalls_mono hsub_l (hpre_fin d hp).1
          · simp only [List.mem_singleton] at hc0; subst hc0; exact hdead_c'
        · intro d hd
          rcases List.mem_append.mp hd with hp | hc0
          · exact incFinishedCalls_mono hsub_l (hpre_fin d hp).2
          · simp only [List.mem_singleton] at hc0; subst hc0; exact hfin_c'
      · have hn_l : n ∈ names (toHostLog l) := by
          rw [hto_step, names_append, names_map_conn, List.mem_append] at hn
          rcases hn with hl0 | hs0
          · exact hl0
          · obtain ⟨_, _, heq⟩ := List.mem_map.mp hs0; exact absurd heq.symm hnn
        have hn_not : n ∉ nm :: rest := by simp [hnn, hnr]
        simp only [cs', hnn, ↓reduceIte]
        exact ⟨fun d hd => ackDeadlinesOkCalls_mono hsub_l ((hdone n hn_l hn_not).1 d hd),
          TcpLayerTopRecoverable.incLive_mono (fun _ => incFinishedCalls_mono hsub_l) (hdone n hn_l hn_not).2⟩
    have htodo' : ∀ n ∈ rest, n ∈ names (toHostLog (l ++ step)) ∧
        ∃ pre0 c0, cs' n = pre0 ++ [c0] ∧
          (∀ d ∈ pre0, AckDeadlinesOkCalls (l ++ step) n d.agreed d.proto ∧
            IncFinishedCalls cfgOf secret tolPpm cfg (l ++ step) n d) ∧
          ReadyToFinish cfgOf secret tolPpm cfg (l ++ step) n t pre0 c0 := by
      intro n hn
      have hne_nm : n ≠ nm := fun h => by subst h; exact hnm_not_in hn
      obtain ⟨hn_l, pre0, c0, hcs0, hpre0,
        net0, suf0, cause0, hnet0, hne0, hvf0, noHard0, hrst0, htr0, hdead0, how0, hpa0, hfin0, hnp0, hend0, hlast0, hcause_ne0, causeNotIcmp0, htp0⟩ :=
        htodo n (List.mem_cons_of_mem _ hn)
      refine ⟨by rw [hto_step, names_append]; exact List.mem_append_left _ hn_l,
        pre0, c0, by simp only [cs', hne_nm, ↓reduceIte]; exact hcs0,
        fun d hd => ⟨ackDeadlinesOkCalls_mono hsub_l (hpre0 d hd).1,
          incFinishedCalls_mono hsub_l (hpre0 d hd).2⟩,
        net0, suf0, cause0, hnet0, hne0, hvf0, noHard0, hrst0, htr0,
        ackDeadlinesOkCalls_mono hsub_l hdead0, how0, hpa0,
        finishedAckOkCalls_mono hsub_l hfin0, hnp0, hend0, hlast0, hcause_ne0, causeNotIcmp0, htp0⟩
    obtain ⟨ext_rest, hown_r, hfrom_r, hfin_r⟩ :=
      ih hnd_rest hR' hst' hprs' hnd' unmatched' hle' hhost_le' hdone' htodo'
    refine ⟨step ++ ext_rest, ?_, ?_, by simpa [List.append_assoc] using hfin_r⟩
    · intro e he
      rcases List.mem_append.mp he with hs | hr
      · exact hstep_own e hs
      · exact hown_r e hr
    · intro e he ta hta
      rcases List.mem_append.mp he with hs | hr
      · change e.time = some ta at hta
        rw [hstep_time e hs] at hta; cases hta; exact Nat.le_refl _
      · exact hfrom_r e hr ta hta

#print axioms hostReads_append_finish
#print axioms incReopens_append_finish
#print axioms host_finish_live_records

end TcpLayerTopDataOnTime
