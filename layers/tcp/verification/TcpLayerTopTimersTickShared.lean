import TcpLayerTopTimersReset
import TcpLayerTopTimersCloseRfc
import TcpLayerTopTimersRtoRfc
import TcpLayerTopTimersTickRfc

/-!
# Phase 4 (`TcpLayerTopTimersTickShared`): Shared infrastructure for `tick_row_rel_step`

Reusable building blocks for `retransmit_timeout_rel_step` (`TickRtoRel`) and
`tick_row_rel_step` (`TickRel`):
1. List-level `NonDecreasing`, `latest`, `Kept`, `At`, `OnTime`, `owedFrom` helpers for silent `Own` bursts.
2. `upsertReport_close_eq` and `upsertReport_r1_spec` (for `.queueReport`).
3. `sndState_snoc_nonTxRx`, `phase_snoc_nonTxRx`, `listenCarried_snoc_nonUser_nonStart`.
4. `ev_time_le_of_recReads`, `incReopens_extendLast`, `hostReads_snoc_timer_entry`, and
   `hostReads_snoc_reincarnate` (`.listen` and `.resumed`).
5. The v2.2 listener rules: `hostPrefixAt_snoc_self`, `awaitsOverlap_comm`,
   `nextStart_toListenTimeout`, and `listening_resumed_nil` (a TIME-WAIT restore listens on nothing).
   The blocked case (no return to LISTEN) is `TcpLayerTopTimersTickListen`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickRfc
open TcpLayerTopTimersReset (latest_ge_of_mem calls_time_le_clock
  nonDecreasing_append_singleton)
open TcpLayerTopRecoverable (extendLast total total_cons total_append csSnoc
  names_append subLog_append subLog_take_length_le awaitsAt_snoc
  mem_subLog subLog_of_mem incAt_append incAt_pair_extend incAt_new
  key current_cons_ne current_key_extend current_last stateOf_congr
  linked_congr_last pairsLinked_congr_last evOk_congr hostReads_snoc)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option quotPrecheck false

namespace TcpLayerTopTimersTickShared

/-! ## 1. List-level silent `Own` burst helpers -/

theorem nonDecreasing_append_list {l es : List (CallsEv Msg)} {t : Nat}
    (hnd : NonDecreasing l)
    (hle : ∀ e ∈ l, ∀ ta, e.time = some ta → ta ≤ t)
    (hes : ∀ e ∈ es, e.time = some t) :
    NonDecreasing (l ++ es) := by
  induction es generalizing l with
  | nil => simpa using hnd
  | cons x rest ih =>
    have hxt : x.time = some t := hes x List.mem_cons_self
    have h1 : NonDecreasing (l ++ [x]) :=
      nonDecreasing_append_singleton hnd hle hxt
    have hle1 : ∀ e ∈ l ++ [x], ∀ ta, e.time = some ta → ta ≤ t := by
      intro e he ta hta
      rw [List.mem_append, List.mem_singleton] at he
      rcases he with h | h
      · exact hle e h ta hta
      · rw [h, hxt] at hta
        exact le_of_eq (Option.some.inj hta).symm
    have := ih h1 hle1 (fun e he => hes e (List.mem_cons_of_mem x he))
    simpa [List.append_assoc] using this

theorem latest_append_const {E B U W D : Type} (r : Rfc E B U W D)
    {l es : List E} {t : Nat}
    (hl : r.latest l = t)
    (hes : ∀ e ∈ es, r.time e = some t) :
    r.latest (l ++ es) = t := by
  induction es generalizing l with
  | nil => simpa using hl
  | cons x rest ih =>
    have h1 : r.latest (l ++ [x]) = t := by
      rw [TcpLayerTopTimersReset.latest_append, hl,
        TcpLayerTopTimersReset.latest_singleton r x t (hes x List.mem_cons_self), Nat.max_self]
    have := ih h1 (fun e he => hes e (List.mem_cons_of_mem x he))
    simpa [List.append_assoc] using this

theorem kept_append_silent_list {receiveBytes : Usize} {key : Std.Array U8 32#usize}
    {l es : List (CallsEv Msg)} {h : List LayerEv}
    (hKept : Kept (tcpHostForm receiveBytes key) tcpReading l h)
    (hsilent : ∀ e ∈ es, e.below = [] ∧ e.above = [] ∧ e.up = [] ∧ e.down = [])
    (hallowed : (tcpHostForm receiveBytes key).Allowed (l ++ es)) :
    Kept (tcpHostForm receiveBytes key) tcpReading (l ++ es) h := by
  have hfm : ∀ {α : Type} (f : CallsEv Msg → List α) (ys : List (CallsEv Msg)),
      (∀ e ∈ ys, f e = []) → ys.flatMap f = [] := by
    intro α f ys hf
    induction ys with
    | nil => rfl
    | cons x rest ih =>
      simp [List.flatMap_cons, hf x List.mem_cons_self, ih (fun e he => hf e (List.mem_cons_of_mem x he))]
  refine ⟨hallowed, ?_, ?_, ?_, ?_⟩
  · change (l ++ es).flatMap CallsEv.below = tookBelow tcpReading [] h
    rw [List.flatMap_append, hfm CallsEv.below es (fun e he => (hsilent e he).1), List.append_nil]
    exact hKept.below
  · change (l ++ es).flatMap CallsEv.above = tookAbove tcpReading [] h
    rw [List.flatMap_append, hfm CallsEv.above es (fun e he => (hsilent e he).2.1), List.append_nil]
    exact hKept.above
  · change List.Forall₂ tcpReading.up (ups h) ((l ++ es).flatMap CallsEv.up)
    rw [List.flatMap_append, hfm CallsEv.up es (fun e he => (hsilent e he).2.2.1), List.append_nil]
    exact hKept.up
  · change List.Forall₂ tcpReading.down (downs h) ((l ++ es).flatMap CallsEv.down)
    rw [List.flatMap_append, hfm CallsEv.down es (fun e he => (hsilent e he).2.2.2), List.append_nil]
    exact hKept.down

theorem at_of_time_list {E B U W D : Type} (r : Rfc E B U W D) {es : List E} {t : Nat}
    (hes : ∀ e ∈ es, r.time e = some t) : r.At t es := by
  intro e he t' ht'
  rw [hes e he] at ht'
  exact (Option.some.inj ht').symm

theorem onTime_of_recoverable_post {E B U W D : Type} (r : Rfc E B U W D)
    {l es : List E} {t1 t2 : Nat}
    (hrec : r.Recoverable (l ++ es) t1) :
    OnTime r l es t1 t2 :=
  fun _ => hrec

theorem owedFrom_append_unchanged {st : OwedState} {es : List (CallsEv Msg)}
    (hstep : ∀ e ∈ es, owedStep st e = some st) :
    owedFrom st es = some st := by
  induction es with
  | nil => rfl
  | cons x rest ih =>
    simp only [owedFrom, hstep x List.mem_cons_self]
    exact ih (fun e he => hstep e (List.mem_cons_of_mem x he))

theorem pendingReportsFrom_append_unchanged {prs : List (Nat × Report)} {es : List (CallsEv Msg)}
    (hstep : ∀ e ∈ es, reportsStep prs e = some prs) :
    pendingReportsFrom prs es = some prs := by
  induction es with
  | nil => rfl
  | cons x rest ih =>
    simp only [pendingReportsFrom, hstep x List.mem_cons_self]
    exact ih (fun e he => hstep e (List.mem_cons_of_mem x he))

/-! ## 2. `upsertReport` lemmas for close reports and `.excessiveRetransmission` -/

theorem upsertReport_close_eq (nm : Nat) (r : Report) (prs : List (Nat × Report))
    (hno_slot : ∀ r', sameReportSlot r' r = false) :
    upsertReport prs nm r = prs ++ [(nm, r)] := by
  have hgo : ∀ xs : List (Nat × Report), upsertReport.go nm r xs = (false, xs) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons hd rest ih =>
      rcases hd with ⟨n, r'⟩
      simp [upsertReport.go, hno_slot r', ih]
  simp [upsertReport, hgo]

theorem upsertReport_r1_spec (nm : Nat) (prs : List (Nat × Report)) (hnd : prs.Nodup) :
    (upsertReport prs nm .excessiveRetransmission).Nodup ∧
    ∀ p, p ∈ upsertReport prs nm .excessiveRetransmission ↔
      (p = (nm, .excessiveRetransmission) ∨ p ∈ prs) := by
  have hgo : ∀ xs : List (Nat × Report), xs.Nodup →
      let res := upsertReport.go nm .excessiveRetransmission xs
      (res.1 = true → res.2 = xs ∧ (nm, .excessiveRetransmission) ∈ xs) ∧
      (res.1 = false → res.2 = xs ∧ (nm, .excessiveRetransmission) ∉ xs) := by
    intro xs
    induction xs with
    | nil => intro _; simp [upsertReport.go]
    | cons hd rest ih =>
      rcases hd with ⟨n, r'⟩
      intro hnd_x
      rw [List.nodup_cons] at hnd_x
      dsimp only [upsertReport.go]
      by_cases hhit : (n == nm && sameReportSlot r' .excessiveRetransmission) = true
      · simp only [hhit, ↓reduceIte]
        have hne : n = nm := by simp only [Bool.and_eq_true, beq_iff_eq] at hhit; exact hhit.1
        have hre : r' = .excessiveRetransmission := by
          simp only [Bool.and_eq_true] at hhit
          cases r' <;> simp [sameReportSlot] at hhit; rfl
        subst hne; subst hre
        exact ⟨fun _ => ⟨rfl, List.mem_cons_self⟩, fun h => by cases h⟩
      · simp only [hhit, ↓reduceIte]
        have hne_pair : (n, r') ≠ (nm, .excessiveRetransmission) := by
          intro heq; cases heq; exact hhit (by simp [sameReportSlot])
        obtain ⟨iht, ihf⟩ := ih hnd_x.2
        rcases hres : upsertReport.go nm .excessiveRetransmission rest with ⟨found, out⟩
        rw [hres] at iht ihf
        cases found with
        | true =>
          obtain ⟨rfl, hmem⟩ := iht rfl
          exact ⟨fun _ => ⟨rfl, List.mem_cons_of_mem _ hmem⟩, fun h => by cases h⟩
        | false =>
          obtain ⟨rfl, hnmem⟩ := ihf rfl
          exact ⟨(fun h => by cases h), fun _ => ⟨rfl, fun hm => by
            rcases List.mem_cons.mp hm with h1 | h2
            · exact hne_pair h1.symm
            · exact hnmem h2⟩⟩
  obtain ⟨ht, hf⟩ := hgo prs hnd
  unfold upsertReport
  rcases hres : upsertReport.go nm .excessiveRetransmission prs with ⟨found, out⟩
  rw [hres] at ht hf
  simp only [hres]
  cases found with
  | true =>
    obtain ⟨rfl, hmem⟩ := ht rfl
    simp only [↓reduceIte]
    refine ⟨hnd, fun p => ⟨fun hp => Or.inr hp, fun hp => by rcases hp with rfl | hp; exact hmem; exact hp⟩⟩
  | false =>
    obtain ⟨rfl, hnmem⟩ := hf rfl
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, fun p => by simp [List.mem_append, List.mem_singleton, or_comm]⟩
    rw [List.nodup_append]
    exact ⟨hnd, List.nodup_singleton _, fun a ha b hb heq => by
      rw [List.mem_singleton] at hb; subst hb; subst heq; exact hnmem ha⟩

/-! ## 3. `sndState`, `phase`, and `listenCarried` invariance under non-user non-TxRx suffixes -/

theorem withPrefix_snoc_local (xs : List Event) (e : Event) :
    withPrefix (xs ++ [e]) = withPrefix xs ++ [(xs, e)] := by
  have aux : ∀ acc ys, withPrefixAux acc (ys ++ [e]) = withPrefixAux acc ys ++ [(acc ++ ys, e)] := by
    intro acc ys
    induction ys generalizing acc with
    | nil => simp [withPrefixAux]
    | cons y ys ih =>
      simp only [List.cons_append, withPrefixAux, List.cons_eq_cons, true_and]
      simpa [List.append_assoc] using ih (acc ++ [y])
  simpa [withPrefix] using aux [] xs

theorem sndState_snoc_nonTxRx (a : Agreed) (p : List Event) (e : Event)
    (hnt : (∀ x, e ≠ .sent x) ∧ (∀ r, e ≠ .received r)) :
    sndState a (p ++ [e]) = sndState a p := by
  unfold sndState
  rw [withPrefix_snoc_local, List.foldl_append, List.foldl_cons, List.foldl_nil]
  cases e with
  | sent x => exact absurd rfl (hnt.1 x)
  | received r => exact absurd rfl (hnt.2 r)
  | _ => rfl

theorem phase_snoc_nonTxRx (a : Agreed) (p : List Event) (e : Event)
    (hnt : (∀ x, e ≠ .sent x) ∧ (∀ r, e ≠ .received r)) :
    phase a (p ++ [e]) = phase a p := by
  have htxs : txs (p ++ [e]) = txs p := by
    unfold txs; rw [List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
    cases e with
    | sent x => exact absurd rfl (hnt.1 x)
    | received r => exact absurd rfl (hnt.2 r)
    | _ => simp [Event.tx?]
  have hrxs : rxs (p ++ [e]) = rxs p := by
    unfold rxs; rw [List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
    cases e with
    | sent x => exact absurd rfl (hnt.1 x)
    | received r => exact absurd rfl (hnt.2 r)
    | _ => simp [Event.rx?]
  have hps : peerSyn (p ++ [e]) = peerSyn p := by unfold peerSyn; rw [hrxs]
  have hsnd : sndState a (p ++ [e]) = sndState a p := sndState_snoc_nonTxRx a p e hnt
  have hest : established a (p ++ [e]) = established a p := by unfold established; rw [hps, hsnd]
  have hfin : ourFinSeq (p ++ [e]) = ourFinSeq p := by
    unfold ourFinSeq; rw [htxs]
  have hsyns : ourSyns (p ++ [e]) = ourSyns p := by unfold ourSyns; rw [htxs]
  unfold phase
  rw [hest, hps, hfin, hsyns]

theorem listenCarried_snoc_nonUser_nonStart {M : Type} (a : Agreed) (lg : List (Ev M)) (e : Entry M)
    (hns : phase a (proj (entries lg)) ≠ .start)
    (hnu : ∀ t c, e ≠ .user t c)
    (hnt : ∀ ev, e.event? = some ev → (∀ x, ev ≠ .sent x) ∧ (∀ r, ev ≠ .received r)) :
    listenCarried a (lg ++ [.entry e]) = listenCarried a lg := by
  have hph_last : phase a (proj (entries (lg ++ [.entry e]))) = phase a (proj (entries lg)) := by
    rw [entries_snoc_entry, TcpLayerTopDataRfc.proj_append]
    unfold proj
    simp only [List.filterMap_cons, List.filterMap_nil]
    cases he : e.event? with
    | none => simp
    | some ev => exact phase_snoc_nonTxRx a (proj (entries lg)) ev (hnt ev he)
  have hsp : startPrefix a (lg ++ [Ev.entry e]) = startPrefix a lg := by
    unfold startPrefix
    have hlen : (lg ++ [Ev.entry e]).length = lg.length + 1 := by simp
    rw [hlen, List.range_succ, List.filter_append]
    have hlast_f :
        ([lg.length + 1].filter fun n =>
          phase a (proj (entries ((lg ++ [Ev.entry e]).take n))) == .start) = [] := by
      have htk : (lg ++ [Ev.entry e]).take (lg.length + 1) = lg ++ [Ev.entry e] :=
        List.take_of_length_le (by simp)
      simp only [List.filter_cons, List.filter_nil, htk, hph_last]
      have : (phase a (proj (entries lg)) == .start) = false := by
        cases hp : phase a (proj (entries lg)) <;> simp [hp] at hns ⊢
      simp [this]
    have hpref :
        ((List.range (lg.length + 1)).filter fun n =>
          phase a (proj (entries ((lg ++ [Ev.entry e]).take n))) == .start) =
        ((List.range (lg.length + 1)).filter fun n =>
          phase a (proj (entries (lg.take n))) == .start) := by
      apply List.filter_congr
      intro n hn
      rw [List.mem_range] at hn
      rw [List.take_append_of_le_length (by omega)]
    rw [hlast_f, List.append_nil, hpref]
    set k := ((List.range (lg.length + 1)).filter fun n =>
      phase a (proj (entries (lg.take n))) == .start).getLast?.getD 0
    have hkle : k ≤ lg.length := by
      dsimp only [k]
      cases hgl : ((List.range (lg.length + 1)).filter fun n =>
          phase a (proj (entries (lg.take n))) == .start).getLast? with
      | none => simp
      | some m =>
        have hm := List.mem_of_getLast? hgl
        rw [List.mem_filter, List.mem_range] at hm
        simp; omega
    exact List.take_append_of_le_length hkle
  unfold listenCarried
  dsimp only
  rw [hsp]
  have hpre_le : (startPrefix a lg).length ≤ lg.length := by
    unfold startPrefix; simp
  rw [List.drop_append_of_le_length hpre_le, List.filter_append]
  cases e with
  | user t c => exact absurd rfl (hnu t c)
  | _ => simp

/-! ## 4. `IncReopens`, `hostReads_snoc_timer_entry`, and `hostReads_snoc_reincarnate` -/

theorem entry_event?_time {M : Type} {e : Entry M} {ev : Event} (h : e.event? = some ev) :
    ev.time = e.time := by
  cases e with
  | sent x m => cases h; rfl
  | received x m => cases h; rfl
  | wire w => cases w <;> cases h <;> rfl
  | user t c => cases c <;> (first | (cases h; rfl) | (change none = some ev at h; cases h))
  | _ => change none = some ev at h; cases h

theorem ev_time_le_of_recReads {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} {log : List (Tagged Msg)} {cs : List (Inc Msg)} {t : Nat}
    (hrec : RecReads cfgOf secret tolPpm cfg log cs)
    (ht : ∀ x ∈ log, ∀ ta, x.ev.time = some ta → ta ≤ t) :
    ∀ d ∈ cs, ∀ ev ∈ d.log, ∀ ta, ev.time = some ta → ta ≤ t := by
  obtain ⟨⟨c0, rest0, hcs0, _, hcar0⟩, hlk, _, hre, _, hflat, _, _, hok⟩ := hrec
  have hown_le : ∀ d ∈ cs, ∀ ev ∈ d.own, ∀ ta, ev.time = some ta → ta ≤ t := by
    intro d hd ev hev ta hta
    have hmem_flat : ev ∈ (cs.map fun c => c.own).flatten :=
      List.mem_flatten.mpr ⟨d.own, List.mem_map.mpr ⟨d, hd, rfl⟩, hev⟩
    rw [← hflat] at hmem_flat
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hmem_flat
    exact ht x hx ta hta
  have hstep : ∀ (prev : Option (Inc Msg)) (xs : List (Inc Msg)),
      Linked (prev.map Inc.toConn) (xs.map Inc.toConn) →
      IncReopens cfgOf secret tolPpm xs →
      (∀ d ∈ xs, d.Ok cfgOf secret tolPpm cfg) →
      (∀ p, prev = some p → ∀ ev ∈ p.log, ∀ ta, ev.time = some ta → ta ≤ t) →
      (∀ d ∈ xs, ∀ ev ∈ d.own, ∀ ta, ev.time = some ta → ta ≤ t) →
      (∀ c1 rest1, xs = c1 :: rest1 → ∀ ev ∈ c1.carried, ∀ ta, ev.time = some ta → ta ≤ t) →
      ∀ d ∈ xs, ∀ ev ∈ d.log, ∀ ta, ev.time = some ta → ta ≤ t := by
    intro prev xs
    induction xs generalizing prev with
    | nil => intro _ _ _ _ _ _ d hd; cases hd
    | cons a rest ih =>
      intro hlk_x hre_x hok_x hprev_le hown_x hcar_a
      have ha_log : ∀ ev ∈ a.log, ∀ ta, ev.time = some ta → ta ≤ t := by
        intro ev hev ta hta
        rw [Conn.log, List.mem_append] at hev
        rcases hev with hc | ho
        · exact hcar_a a rest rfl ev hc ta hta
        · exact hown_x a List.mem_cons_self ev ho ta hta
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hrest
      · exact ha_log
      · cases rest with
        | nil => cases hrest
        | cons b rest' =>
          simp only [List.map_cons, Linked] at hlk_x
          simp only [IncReopens] at hre_x
          have hcar_b : ∀ ev ∈ b.carried, ∀ ta, ev.time = some ta → ta ≤ t := by
            intro ev hev ta hta
            have hfol := hlk_x.1
            cases hst : b.start with
            | fresh =>
              have hc := hfol.2.2; rw [hst] at hc; rw [hc] at hev; cases hev
            | listen =>
              have hc := hfol.2.2; rw [hst] at hc; rw [hc] at hev
              unfold listenCarried at hev
              rw [List.mem_append] at hev
              rcases hev with h1 | h2
              · exact ha_log ev (List.mem_of_mem_take h1) ta hta
              · exact ha_log ev (List.mem_of_mem_drop (List.mem_of_mem_filter h2)) ta hta
            | reopened =>
              have hc := hfol.2.2; rw [hst] at hc
              obtain ⟨x, y, m, hlast, hcb⟩ := hc
              rw [hcb, reopenCarried, List.mem_append] at hev
              rcases hev with hsetting | hreceived
              · exact ha_log ev (List.mem_of_mem_filter hsetting) ta hta
              rw [List.mem_singleton] at hreceived
              subst ev
              obtain ⟨net, hnet, _, _⟩ := hok_x a List.mem_cons_self
              have hro := hre_x.1 hst net hnet
              obtain ⟨_, _, ⟨x', y', _, hx', _, hopen', hyt, _, _⟩, _, _⟩ := hro
              have ha_mem : Ev.entry (Entry.received x m) ∈ a.log := List.mem_of_getLast? hlast
              obtain ⟨init, hsplit⟩ := List.getLast?_eq_some_iff.mp hlast
              have hx_eq : x' = x := by
                have hp_last : a.proto.getLast? = some (.received x) := by
                  unfold Conn.proto
                  rw [hsplit, entries_snoc_entry, TcpLayerTopDataRfc.proj_append]
                  simp [proj, Entry.event?]
                rw [hp_last] at hx'
                exact Event.received.inj (Option.some.inj hx').symm
              have hy_eq : y' = y := by
                have hp_b : b.proto = .received y :: proj (entries b.own) := by
                  unfold Conn.proto Conn.log
                  rw [hcb, TcpLayerTopDataRfc.entries_append, TcpLayerTopDataRfc.proj_append,
                    reopenCarried_proj]
                  rfl
                rw [hp_b] at hopen'
                exact Event.received.inj (List.cons.inj hopen').1.symm
              have hta_eq : ta = y.t := by
                simp [Ev.time, Entry.time] at hta; exact hta.symm
              rw [hta_eq, ← hy_eq, hyt, hx_eq]
              exact ha_log (.entry (.received x m)) ha_mem x.t rfl
            | resumed r =>
              have hc := hfol.2.2; rw [hst] at hc
              obtain ⟨b0, hprev_eq, hcb, _, _⟩ := hc
              cases prev with
              | none => cases hprev_eq
              | some p0 =>
                simp only [Option.map_some, Option.some.injEq] at hprev_eq
                have hlog_eq : b0.log = p0.log := by rw [← hprev_eq]
                rw [hcb, hlog_eq, resumeCarried, List.mem_append] at hev
                rcases hev with hold | hsetting
                · exact hprev_le p0 rfl ev (List.mem_of_mem_dropLast hold) ta hta
                · exact ha_log ev (List.mem_append_right _ (List.mem_of_mem_filter hsetting)) ta hta
          exact ih (some a) (by simpa using hlk_x.2) hre_x.2
            (fun u hu => hok_x u (List.mem_cons_of_mem a hu))
            (fun p hp => by cases hp; exact ha_log)
            (fun u hu => hown_x u (List.mem_cons_of_mem a hu))
            (fun c1 rest1 h => by cases h; exact hcar_b)
            d hrest
  exact hstep none cs hlk hre hok (fun _ h => by cases h) hown_le
    (fun c1 rest1 h => by
      rw [hcs0] at h; cases h; intro ev hev; rw [hcar0] at hev; cases hev)

theorem proto_time_le_of_ev_time_le {d : Inc Msg} {t : Nat}
    (h : ∀ ev ∈ d.log, ∀ ta, ev.time = some ta → ta ≤ t) :
    ∀ e ∈ d.proto, e.time ≤ t := by
  intro e he
  unfold Conn.proto proj at he
  obtain ⟨ent, hent, hev⟩ := List.mem_filterMap.mp he
  have hent_mem : Ev.entry ent ∈ d.log := by
    have : ∀ lg : List (Ev Msg), ent ∈ entries lg → ent.event? = some e → Ev.entry ent ∈ lg := by
      intro lg; induction lg with
      | nil => intro h0 _; cases h0
      | cons x xs ih =>
        cases x with
        | entry e0 =>
          intro h0 he0; rcases List.mem_cons.mp h0 with rfl | h1
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih h1 he0)
        | dropped _ _ _ =>
          intro h0 he0; simp only [entries] at h0; exact List.mem_cons_of_mem _ (ih h0 he0)
        | reset _ _ _ =>
          intro h0 he0; simp only [entries] at h0
          rcases List.mem_cons.mp h0 with rfl | h1
          · simp [Entry.event?] at he0
          · exact List.mem_cons_of_mem _ (ih h1 he0)
    exact this d.log hent hev
  rw [entry_event?_time hev]
  exact h (.entry ent) hent_mem ent.time rfl

theorem proj_entries_dropLast_of_getLast_received {M : Type} {lg : List (Ev M)} {x : Rx} {m : RecvMore}
    (hlast : lg.getLast? = some (.entry (.received x m))) :
    proj (entries lg.dropLast) = (proj (entries lg)).dropLast := by
  obtain ⟨init, hsplit⟩ := List.getLast?_eq_some_iff.mp hlast
  rw [hsplit, List.dropLast_concat, entries_snoc_entry, TcpLayerTopDataRfc.proj_append]
  simp [proj, Entry.event?]

theorem incReopens_extendLast {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} {pre : List (Inc Msg)} {c : Inc Msg} {e : Entry Msg} {t : Nat}
    (hre : IncReopens cfgOf secret tolPpm (pre ++ [c]))
    (hlinked : Linked none ((pre ++ [c]).map Inc.toConn))
    (hpairs : PairsLinked (pre ++ [c]))
    (hpt : ∀ d ∈ pre, ∀ ev ∈ d.proto, ev.time ≤ t)
    (he_t : e.time = t)
    (he_nt : ∀ ev, e.event? = some ev → (∀ x, ev ≠ .sent x) ∧ (∀ r, ev ≠ .received r))
    (he_not_toListen : ∀ t0, e.event? ≠ some (.closed t0 .toListenTimeout))
    (hvalid' : ∀ net, network c.pair = some net →
      ValidTraceUntimed cfgOf secret net tolPpm c.agreed (extendLast c (.entry e)).proto) :
    IncReopens cfgOf secret tolPpm (pre ++ [extendLast c (.entry e)]) := by
  have hproto_eq :
      (extendLast c (.entry e)).proto =
        match e.event? with
        | some ev => c.proto ++ [ev]
        | none => c.proto := by
    unfold Conn.proto Conn.log extendLast; dsimp only
    rw [← List.append_assoc, entries_snoc_entry, TcpLayerTopDataRfc.proj_append]
    cases he : e.event? <;> simp [proj, he]
  have haux : ∀ (prev : Option (Conn Msg)) (xs : List (Inc Msg)),
      IncReopens cfgOf secret tolPpm (xs ++ [c]) →
      Linked prev ((xs ++ [c]).map Inc.toConn) →
      PairsLinked (xs ++ [c]) →
      (∀ d ∈ xs, ∀ ev ∈ d.proto, ev.time ≤ t) →
      IncReopens cfgOf secret tolPpm (xs ++ [extendLast c (.entry e)]) := by
    intro prev xs
    induction xs generalizing prev with
    | nil => intro _ _ _ _; trivial
    | cons a rest ih =>
      intro hre_x hlk_x hpl_x hpt_x
      cases rest with
      | nil =>
        simp only [List.cons_append, List.nil_append, IncReopens] at hre_x ⊢
        simp only [List.cons_append, List.nil_append, PairsLinked] at hpl_x
        refine ⟨fun hst net hnet => ?_, trivial⟩
        dsimp only [extendLast] at hst
        have hpair_eq : c.pair = a.pair := by
          rcases hpl_x.1 with h | ⟨h1 | h2, _⟩
          · exact h
          · rw [hst] at h1; cases h1
          · rw [hst] at h2; cases h2
        have hro := hre_x.1 hst net hnet
        obtain ⟨hva, hvc, ⟨x, y, tail, hx, hact, hopen, hyt, hyb, hya⟩, hisn, hret⟩ := hro
        have hvc' : ValidTraceUntimed cfgOf secret net tolPpm c.agreed (extendLast c (.entry e)).proto :=
          hvalid' net (by rw [hpair_eq]; exact hnet)
        refine ⟨hva, hvc', ?_, ?_, ?_⟩
        · cases he : e.event? with
          | none =>
            have hp : (extendLast c (.entry e)).proto = c.proto := by rw [hproto_eq, he]
            rw [hp]; exact ⟨x, y, tail, hx, hact, hopen, hyt, hyb, hya⟩
          | some ev =>
            have hp : (extendLast c (.entry e)).proto = c.proto ++ [ev] := by rw [hproto_eq, he]
            rw [hp, hopen]; exact ⟨x, y, tail ++ [ev], hx, hact, rfl, hyt, hyb, hya⟩
        · intro iss hiss
          apply hisn iss
          change (sndState c.agreed (extendLast c (.entry e)).proto).iss = some iss at hiss
          cases he : e.event? with
          | none =>
            have hp : (extendLast c (.entry e)).proto = c.proto := by rw [hproto_eq, he]
            rwa [hp] at hiss
          | some ev =>
            have hp : (extendLast c (.entry e)).proto = c.proto ++ [ev] := by rw [hproto_eq, he]
            rw [hp, sndState_snoc_nonTxRx c.agreed c.proto ev (he_nt ev he)] at hiss
            exact hiss
        · refine ⟨?_, hret.2⟩
          intro hlast
          cases he : e.event? with
          | none =>
            have hp : (extendLast c (.entry e)).proto = c.proto := by rw [hproto_eq, he]
            rw [hp] at hlast ⊢
            exact hret.1 hlast
          | some ev =>
            have hp : (extendLast c (.entry e)).proto = c.proto ++ [ev] := by rw [hproto_eq, he]
            rw [hp, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
              List.getLast?_singleton] at hlast
            rcases hlast with ⟨z, hev, _⟩ | ⟨t0, hev⟩
            · exact absurd (Option.some.inj hev) ((he_nt ev he).2 z)
            · exact absurd (by rw [he, Option.some.inj hev]) (he_not_toListen t0)
      | cons b rest' =>
        cases rest' with
        | nil =>
          simp only [List.cons_append, List.nil_append, IncReopens] at hre_x ⊢
          simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, Linked] at hlk_x
          simp only [List.cons_append, List.nil_append, PairsLinked] at hpl_x
          refine ⟨fun hst_b net hnet => ?_, ?_⟩
          · have hro := hre_x.1 hst_b net hnet
            cases hres : c.start.isResumed with
            | false =>
              simpa [resumedOwn, extendLast, hres] using hro
            | true =>
              cases hcs : c.start with
              | fresh | listen | reopened => rw [hcs] at hres; cases hres
              | resumed r =>
                have hpair_ba : b.pair = a.pair := by
                  rcases hpl_x.1 with h | ⟨h1 | h2, _⟩
                  · exact h
                  · rw [hst_b] at h1; cases h1
                  · rw [hst_b] at h2; cases h2
                have hpair_cb : c.pair = b.pair := by
                  rcases hpl_x.2.1 with h | ⟨h1 | h2, _⟩
                  · exact h
                  · rw [hcs] at h1; cases h1
                  · rw [hcs] at h2; cases h2
                have hfol_ab := hlk_x.1
                have hfol_bc := hlk_x.2.1
                have hbc_car := hfol_bc.2.2
                rw [hcs] at hbc_car
                obtain ⟨a', ha'_eq, hc_car, hc_ag, _⟩ := hbc_car
                obtain rfl : a' = a.toConn := Option.some.inj ha'_eq.symm
                have hab_car := hfol_ab.2.2
                rw [hst_b] at hab_car
                obtain ⟨x0, y0, m0, ha_last, _⟩ := hab_car
                have hvalid_c' : ValidTraceUntimed cfgOf secret net tolPpm a.agreed
                    (a.proto.dropLast ++ proj (entries (extendLast c (.entry e)).own)) := by
                  have h1 := hvalid' net (by rw [hpair_cb, hpair_ba]; exact hnet)
                  rw [hc_ag] at h1
                  have hpeq : (extendLast c (.entry e)).proto =
                      a.proto.dropLast ++ proj (entries (extendLast c (.entry e)).own) := by
                    unfold Conn.proto Conn.log extendLast; dsimp only
                    rw [hc_car, TcpLayerTopDataRfc.entries_append, TcpLayerTopDataRfc.proj_append,
                      resumeCarried_proj, proj_entries_dropLast_of_getLast_received ha_last]
                    rfl
                  rwa [hpeq] at h1
                obtain ⟨hva, hvb, hopen, hisn, hret⟩ := hro
                refine ⟨hva, hvb, hopen, hisn, ⟨fun hlast => ?_, hret.2⟩⟩
                refine ⟨by simpa [resumedOwn, extendLast, hcs, Start.isResumed] using hvalid_c', ?_⟩
                intro last hgl ev hev
                simp only [List.map_cons, List.map_nil, resumedOwn, extendLast, hcs, Start.isResumed,
                  ↓reduceIte] at hev
                rw [entries_snoc_entry, TcpLayerTopDataRfc.proj_append, List.mem_append] at hev
                rcases hev with h1 | h2
                · exact (hret.1 hlast).2 last hgl ev (by simpa [resumedOwn, hcs, Start.isResumed] using h1)
                · unfold proj at h2
                  simp only [List.filterMap_cons, List.filterMap_nil] at h2
                  cases he : e.event? with
                  | none => rw [he] at h2; cases h2
                  | some ev0 =>
                    rw [he, List.mem_singleton] at h2; subst h2
                    rw [entry_event?_time he, he_t]
                    exact hpt_x b (List.mem_cons_of_mem a List.mem_cons_self) last (List.mem_of_getLast? hgl)
          · exact ih (some a.toConn) hre_x.2 hlk_x.2 hpl_x.2
              (fun u hu => hpt_x u (List.mem_cons_of_mem a hu))
        | cons d rest'' =>
          simp only [List.cons_append, IncReopens] at hre_x ⊢
          simp only [List.cons_append, List.map_cons, Linked] at hlk_x
          simp only [List.cons_append, PairsLinked] at hpl_x
          exact ⟨hre_x.1, ih (some a.toConn) hre_x.2 hlk_x.2 hpl_x.2
            (fun u hu => hpt_x u (List.mem_cons_of_mem a hu))⟩
  exact haux none pre hre hlinked hpairs hpt

/-- Clean wrapper around `TcpLayerTopRecoverable.hostReads_snoc` for any non-OPEN, non-TxRx
timer/aux/close entry `e` (excluding `.toListenTimeout`, which uses `hostReads_snoc_reincarnate`). -/
theorem hostReads_snoc_timer_entry {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig}
    {L : List (HostEv Msg)} {cs : Nat → List (Inc Msg)}
    (hR : HostReads cfgOf secret tolPpm cfg L cs)
    {nm : Nat} (hnm : nm ∈ names L)
    {pre : List (Inc Msg)} {c : Inc Msg} (hcs : cs nm = pre ++ [c])
    {t : Nat} (optPair : Option (Lookup.Pair AddressesRoutes.Address)) (e : Entry Msg)
    (ht : ∀ ev ∈ L, ∀ ta, ev.time = some ta → ta ≤ t)
    (hpair_opt : ∀ q, optPair = some q → q = c.pair)
    (he_t : e.time = t)
    (he_nopen : (Ev.entry e).isOpen = false)
    (he_ncall : (Ev.entry e).openCall = none)
    (he_naddr : (Ev.entry e).addressed = false)
    (he_nends : (Ev.entry e).ends = none)
    (he_nt : ∀ ev, e.event? = some ev → (∀ x, ev ≠ .sent x) ∧ (∀ r, ev ≠ .received r))
    (he_not_toListen : ∀ t0, e.event? ≠ some (.closed t0 .toListenTimeout))
    (he_evok : (∀ x m, e ≠ .received x m) ∧ (∀ t0 ie, e ≠ .icmp t0 ie) ∧
      (∀ t0 passive, e ≠ .wire (.closed t0 (.hardIcmp passive))))
    (hnext : ended (extendLast c (.entry e)).toConn.proto = true →
      nextStart (extendLast c (.entry e)).toConn = .fresh)
    (hok : (extendLast c (.entry e)).Ok cfgOf secret tolPpm cfg) :
    HostReads cfgOf secret tolPpm cfg
      (L ++ [HostEv.conn nm ⟨optPair, none, .entry e⟩])
      (csSnoc cs nm pre c (.entry e)) := by
  have hrec_nm := hR.1 nm hnm
  have hpt : ∀ d ∈ pre, ∀ ev ∈ d.proto, ev.time ≤ t := by
    intro d hd
    have hmem : d ∈ cs nm := by rw [hcs]; exact List.mem_append_left _ hd
    have hev_le := ev_time_le_of_recReads hrec_nm (fun x hx ta hta => ht _ (mem_subLog hx) ta hta) d hmem
    exact proto_time_le_of_ev_time_le hev_le
  have hre_orig : IncReopens cfgOf secret tolPpm (pre ++ [c]) := by
    rw [← hcs]; exact hrec_nm.2.2.2.1
  have hlk_orig : Linked none ((pre ++ [c]).map Inc.toConn) := by
    rw [← hcs]; exact hrec_nm.2.1
  have hpl_orig : PairsLinked (pre ++ [c]) := by
    rw [← hcs]; exact hrec_nm.2.2.1
  have hre' : IncReopens cfgOf secret tolPpm (pre ++ [extendLast c (.entry e)]) :=
    incReopens_extendLast hre_orig hlk_orig hpl_orig hpt he_t he_nt he_not_toListen
      (fun net hnet => by
        obtain ⟨net', hnet', _, htr'⟩ := hok
        have : net' = net := Option.some.inj (hnet'.symm.trans hnet)
        subst this; exact htr'.2.2.2.2.1)
  have htag : TagOk c.pair ⟨optPair, none, .entry e⟩ :=
    ⟨hpair_opt, (fun h => by dsimp only at h; rw [he_naddr] at h; cases h),
     (fun _ _ _ h => by dsimp only at h; rw [he_nends] at h; cases h),
     (by dsimp only; rw [he_ncall]; trivial)⟩
  have hevok : ∀ cs0 P, EvOk cs0 P (.conn nm ⟨optPair, none, .entry e⟩) := by
    intro cs0 P
    unfold EvOk
    cases he : e with
    | received x m => exact absurd he (he_evok.1 x m)
    | icmp t0 ie => exact absurd he (he_evok.2.1 t0 ie)
    | wire ev =>
      cases ev <;> try trivial
      case closed t0 cause =>
        cases cause <;> try trivial
        case hardIcmp passive => exact absurd he (he_evok.2.2 t0 passive)
    | _ => simp
  have htcb : ∀ p, p ∈ (stateOf (pre ++ [extendLast c (.entry e)]) (total pre + c.own.length + 1)
      (awaitsAt nm L)).tcbs →
      p ∈ (stateOf (pre ++ [c]) (total pre + c.own.length) (awaitsAt nm L)).tcbs := by
    intro p hp
    unfold stateOf at hp ⊢
    have hcur1 : current (pre ++ [extendLast c (.entry e)]) (total pre + c.own.length + 1) =
        some (extendLast c (.entry e), (extendLast c (.entry e)).log) := by
      have hlen_ext : (extendLast c (.entry e)).own.length = c.own.length + 1 := by simp [extendLast]
      simpa [Conn.log, hlen_ext, Nat.add_assoc] using current_last (extendLast c (.entry e)) pre
    have hcur0 : current (pre ++ [c]) (total pre + c.own.length) = some (c, c.log) :=
      current_last c pre
    rw [hcur1] at hp; rw [hcur0]
    have hph_eq : phase c.agreed (proj (entries (extendLast c (.entry e)).log)) =
        phase c.agreed (proj (entries c.log)) := by
      unfold extendLast Conn.log; dsimp only
      rw [← List.append_assoc, entries_snoc_entry, TcpLayerTopDataRfc.proj_append]
      cases he : e.event? with
      | none => simp [proj, he]
      | some ev =>
        simp only [proj, List.filterMap_cons, List.filterMap_nil, he]
        exact phase_snoc_nonTxRx c.agreed (proj (entries (c.carried ++ c.own))) ev (he_nt ev he)
    have hno_end : ended (proj (entries (extendLast c (.entry e)).log)) = false := by
      cases he1 : ended (proj (entries (extendLast c (.entry e)).log)) with
      | false => rfl
      | true => simp [he1] at hp
    have hno_end0 : ended (proj (entries c.log)) = false := by
      cases he0 : ended (proj (entries c.log)) with
      | false => rfl
      | true =>
        have he1 : ended (proj (entries (extendLast c (.entry e)).log)) = true := by
          unfold extendLast Conn.log; dsimp only
          rw [← List.append_assoc, entries_snoc_entry, TcpLayerTopDataRfc.proj_append]
          unfold Conn.log at he0
          cases he : e.event? with
          | none => simpa [proj, he] using he0
          | some ev =>
            simp only [proj, List.filterMap_cons, List.filterMap_nil, he]
            unfold ended at he0 ⊢
            unfold proj at he0
            rw [withPrefix_snoc_local, List.any_append, he0]; rfl
        rw [he1] at hno_end; cases hno_end
    have hlist_eq : listens (extendLast c (.entry e)).log = listens c.log := by
      unfold listens lastCall extendLast Conn.log; dsimp only
      rw [← List.append_assoc, entries_snoc_entry, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.filterMap_cons]
      cases e with
      | user t0 uc =>
        cases uc with
        | openActive _ _ _ => simp [Ev.openCall] at he_ncall
        | openPassive _ => simp [Ev.openCall] at he_ncall
        | _ => rfl
      | _ => rfl
    have hact_eq : activeOpen (extendLast c (.entry e)).log = activeOpen c.log := by
      unfold activeOpen lastCall extendLast Conn.log; dsimp only
      rw [← List.append_assoc, entries_snoc_entry, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.filterMap_cons]
      cases e with
      | user t0 uc =>
        cases uc with
        | openActive _ _ _ => simp [Ev.openCall] at he_ncall
        | openPassive _ => simp [Ev.openCall] at he_ncall
        | _ => rfl
      | _ => rfl
    change p ∈ (if ended (proj (entries (extendLast c (.entry e)).log)) then ⟨[], []⟩
      else if phase c.agreed (proj (entries (extendLast c (.entry e)).log)) == .start then
        if listens (extendLast c (.entry e)).log then match awaitsAt nm L with | some w => ⟨[], [w]⟩ | none => ⟨[], []⟩
        else if activeOpen (extendLast c (.entry e)).log then ⟨[c.pair], []⟩ else ⟨[], []⟩
      else ⟨[c.pair], []⟩ : Lookup.Records AddressesRoutes.Address).tcbs at hp
    rw [hno_end, hph_eq, hlist_eq, hact_eq] at hp
    change p ∈ (if ended (proj (entries c.log)) then ⟨[], []⟩
      else if phase c.agreed (proj (entries c.log)) == .start then
        if listens c.log then match awaitsAt nm L with | some w => ⟨[], [w]⟩ | none => ⟨[], []⟩
        else if activeOpen c.log then ⟨[c.pair], []⟩ else ⟨[], []⟩
      else ⟨[c.pair], []⟩ : Lookup.Records AddressesRoutes.Address).tcbs
    rw [hno_end0]
    exact hp
  exact hostReads_snoc hR hnm hcs ⟨optPair, none, .entry e⟩ ht (by simp [Ev.time, he_t])
    htag he_nopen he_ncall hevok hnext htcb hok hre'

/-- Append a `.wire (.closed t .toListenTimeout)` event to record `nm`'s last incarnation `c`
AND push the reincarnated `c_new` (`c_new.own = []`, either `.listen` or `.resumed`) onto `cs nm`. -/
def csReincarnate (cs : Nat → List (Inc Msg)) (nm : Nat) (pre : List (Inc Msg))
    (c : Inc Msg) (e : Ev Msg) (c_new : Inc Msg) : Nat → List (Inc Msg) :=
  fun n => if n = nm then pre ++ [extendLast c e, c_new] else cs n

theorem current_key_reincarnate (c c_new : Inc Msg) (e : Ev Msg) :
    ∀ (pre : List (Inc Msg)) (k : Nat), k ≤ total pre + c.own.length →
      (current (pre ++ [extendLast c e, c_new]) k).map key = (current (pre ++ [c]) k).map key
  | [], k, hk => by
    have hk' : k ≤ c.own.length := by simpa [total] using hk
    have hlt : k < (extendLast c e).own.length := by simp [extendLast]; omega
    simp only [List.nil_append, current, hlt, ↓reduceIte, Option.map_some, key]
    simp [extendLast, List.take_append_of_le_length hk']
  | a :: pre, k, hk => by
    rw [List.cons_append, List.cons_append,
      current_cons_ne (l := pre ++ [extendLast c e, c_new]) (by simp),
      current_cons_ne (l := pre ++ [c]) (by simp)]
    split
    · rfl
    · rw [total_cons] at hk
      exact current_key_reincarnate c c_new e pre (k - a.own.length) (by omega)

theorem current_reincarnate_new (c c_new : Inc Msg) (e : Ev Msg) :
    ∀ (pre : List (Inc Msg)),
      current (pre ++ [extendLast c e, c_new]) (total pre + c.own.length + 1) =
        some (c_new, c_new.carried)
  | [] => by
    have hlen : (extendLast c e).own.length = c.own.length + 1 := by simp [extendLast]
    simp [total, current, hlen]
  | a :: pre => by
    rw [List.cons_append, current_cons_ne (l := pre ++ [extendLast c e, c_new]) (by simp), total_cons]
    have h1 : ¬ a.own.length + total pre + c.own.length + 1 < a.own.length := by omega
    have h2 : a.own.length + total pre + c.own.length + 1 - a.own.length =
        total pre + c.own.length + 1 := by omega
    simp only [h1, ↓reduceIte, h2]
    exact current_reincarnate_new c c_new e pre

theorem incAt_pair_reincarnate (pre : List (Inc Msg)) (c c_new : Inc Msg) (e : Ev Msg)
    (k : Nat) (hk : k < total pre + c.own.length) :
    (incAt (pre ++ [extendLast c e, c_new]) k).map Inc.pair = (incAt (pre ++ [c]) k).map Inc.pair := by
  rw [incAt_append, incAt_append]
  split
  · rfl
  · have h1 : k - total pre < c.own.length := by omega
    have h2 : k - total pre < (extendLast c e).own.length := by simp [extendLast]; omega
    simp only [incAt, h1, h2, ↓reduceIte, Option.map_some]
    rfl

theorem incAt_reincarnate_new (pre : List (Inc Msg)) (c c_new : Inc Msg) (e : Ev Msg) :
    incAt (pre ++ [extendLast c e, c_new]) (total pre + c.own.length) = some (extendLast c e) := by
  rw [incAt_append]
  have h : ¬ total pre + c.own.length < total pre := by omega
  have hsub : total pre + c.own.length - total pre = c.own.length := by omega
  have hlt : c.own.length < (extendLast c e).own.length := by simp [extendLast]
  simp [h, hsub, incAt, hlt]

theorem linked_append_reincarnate (c c' c_new : Conn Msg) (hs : c'.start = c.start)
    (hc : c'.carried = c.carried) (ha : c'.agreed = c.agreed) :
    ∀ (b : Option (Conn Msg)) (l : List (Conn Msg)),
      Linked b (l ++ [c]) →
      Follows (match l.getLast? with | some x => some x | none => b) c' c_new →
      Linked b (l ++ [c', c_new])
  | b, [], _, hfol => by
    simpa [Linked] using hfol
  | b, [a], h, hfol => by
    simp only [List.cons_append, List.nil_append, Linked, and_true] at h ⊢
    refine ⟨?_, by simpa using hfol⟩
    unfold Follows at h ⊢
    rw [hs, hc, ha]
    exact h
  | b, a :: a2 :: l, h, hfol => by
    simp only [List.cons_append, Linked] at h ⊢
    refine ⟨h.1, ?_⟩
    have hfol' : Follows (match (a2 :: l).getLast? with | some x => some x | none => some a) c' c_new := by
      have hne : (a2 :: l).getLast?.isSome := by simp
      cases hgl : (a2 :: l).getLast? with
      | none => rw [hgl] at hne; cases hne
      | some last =>
        have hgl2 : (a :: a2 :: l).getLast? = some last := by
          rw [List.getLast?_cons_cons]; exact hgl
        rw [hgl2] at hfol; exact hfol
    exact linked_append_reincarnate c c' c_new hs hc ha (some a) (a2 :: l) h.2 hfol'

theorem pairsLinked_append_reincarnate (c c' c_new : Inc Msg) (hp : c'.pair = c.pair)
    (hs : c'.start = c.start) (ho : c'.own ≠ []) (hp_new : c_new.pair = c'.pair) :
    ∀ (l : List (Inc Msg)), PairsLinked (l ++ [c]) → PairsLinked (l ++ [c', c_new])
  | [], _ => by simp [PairsLinked, hp_new]
  | [a], h => by
    simp only [List.cons_append, List.nil_append, PairsLinked, and_true] at h ⊢
    refine ⟨?_, Or.inl hp_new⟩
    rw [hp, hs]
    rcases h with h | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr ⟨h, ho⟩
  | a :: a2 :: l, h => by
    simp only [List.cons_append, PairsLinked] at h ⊢
    exact ⟨h.1, pairsLinked_append_reincarnate c c' c_new hp hs ho hp_new (a2 :: l) h.2⟩

/-! ## 5. The listener rules of the host (`HostRules` listener uniqueness and `ToListenOk`) -/

/-- The host prefix before the `(n+1)`-th event of record `nm`, when that event is the last of
the log, is the log before it. -/
theorem hostPrefixAt_snoc_self (nm : Nat) (x : Tagged Msg) :
    ∀ L : List (HostEv Msg),
      hostPrefixAt nm (L ++ [HostEv.conn nm x]) ((subLog nm L).length + 1) = L
  | [] => by simp [hostPrefixAt, subLog]
  | e :: rest => by
    have ih := hostPrefixAt_snoc_self nm x rest
    cases e with
    | conn n y =>
      by_cases hn : n = nm
      · subst hn
        have h1 : ¬ (subLog n rest).length + 1 + 1 ≤ 1 := by omega
        simp only [List.cons_append, hostPrefixAt, subLog, ↓reduceIte, List.length_cons, h1,
          Nat.add_sub_cancel, ih]
      · simp only [List.cons_append, hostPrefixAt, subLog, hn, ↓reduceIte, ih]
    | _ => simp only [List.cons_append, hostPrefixAt, subLog, ih]

theorem beq_comm_lawful {α : Type} [BEq α] [LawfulBEq α] (a b : α) : (a == b) = (b == a) := by
  cases h : a == b <;> cases h' : b == a <;> simp_all

theorem awaitsOverlap_comm (a b : Lookup.Awaits AddressesRoutes.Address) :
    awaitsOverlap a b = awaitsOverlap b a := by
  unfold awaitsOverlap
  rw [beq_comm_lawful a.port b.port]
  rcases a.address with _ | u <;> rcases b.address with _ | v
  all_goals first | rfl | (dsimp only; rw [beq_comm_lawful u v])

/-- A record listens only on what its latest passive OPEN awaits. -/
theorem stateOf_listening_eq {cs : List (Inc Msg)} {k : Nat}
    {aw : Option (Lookup.Awaits AddressesRoutes.Address)} {w : Lookup.Awaits AddressesRoutes.Address}
    (h : w ∈ (stateOf cs k aw).listening) : aw = some w := by
  unfold stateOf at h
  rcases hc : current cs k with _ | ⟨d, l⟩
  · rw [hc] at h; simp at h
  · rw [hc] at h
    dsimp only at h
    split_ifs at h <;> (cases aw <;> simp_all)

theorem mem_names_of_subLog_ne_nil {n : Nat} :
    ∀ (L : List (HostEv Msg)), subLog n L ≠ [] → n ∈ names L
  | [], h => by simp [subLog] at h
  | e :: rest, h => by
    cases e with
    | conn m z =>
      by_cases hm : m = n
      · subst hm; simp [names]
      · simp only [subLog, hm, ↓reduceIte] at h
        simp only [names]
        exact List.mem_cons_of_mem _ (mem_names_of_subLog_ne_nil rest h)
    | _ =>
      simp only [subLog] at h
      simp only [names]
      exact mem_names_of_subLog_ne_nil rest h

/-- A record that listens after `L` is named in `L`. -/
theorem mem_names_of_listening {cs : Nat → List (Inc Msg)} {L : List (HostEv Msg)} {n : Nat}
    {w : Lookup.Awaits AddressesRoutes.Address} (h : w ∈ (recordAt cs L n).listening) : n ∈ names L := by
  unfold recordAt at h
  have haw : awaitsAt n L = some w := stateOf_listening_eq h
  apply mem_names_of_subLog_ne_nil
  intro h0
  unfold awaitsAt at haw
  rw [h0] at haw
  simp at haw

/-- Where the log after a `toListenTimeout` ending starts (`nextStart`). -/
theorem nextStart_toListenTimeout (c : Inc Msg) (t : Nat) (before : Option (Conn Msg)) :
    nextStart (extendLast c (.entry (.wire (.closed t .toListenTimeout)))).toConn before =
      if c.start = .reopened then
        .resumed (match before with | some b => b.start.isReopened | none => false)
      else .listen := by
  have hp : (extendLast c (.entry (.wire (.closed t .toListenTimeout)))).toConn.proto =
      c.toConn.proto ++ [.closed t .toListenTimeout] :=
    TcpLayerTopRecoverable.proto_extendLast_eq c _
  unfold nextStart
  rw [hp, List.getLast?_concat]
  by_cases h0 : c.start = .reopened
  · simp [h0, extendLast]
    cases before <;> rfl
  · simp [h0, extendLast]

theorem nextStart_toListenTimeout_reopened {c : Inc Msg} {t : Nat} {before : Option (Conn Msg)}
    (h : c.start = .reopened) :
    nextStart (extendLast c (.entry (.wire (.closed t .toListenTimeout)))).toConn before =
      .resumed (match before with | some b => b.start.isReopened | none => false) := by
  rw [nextStart_toListenTimeout]; simp [h]

theorem nextStart_toListenTimeout_listen {c : Inc Msg} {t : Nat} {before : Option (Conn Msg)}
    (h : c.start ≠ .reopened) :
    nextStart (extendLast c (.entry (.wire (.closed t .toListenTimeout)))).toConn before = .listen := by
  rw [nextStart_toListenTimeout]; simp [h]

/-- RFC 9293 section 3.10.7.4: a segment that reopens the connection arrives past `Phase.start`. -/
theorem phase_ne_start_of_reopen {cfg : LocalConfig} {a : Agreed} {p : List Event} {x : Rx}
    (h : ActionOk cfg a p x) (hre : x.d.action = .reopen) : phase a p ≠ .start := by
  intro hph
  unfold ActionOk at h
  simp only [hph, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
  split_ifs at h <;> (rw [hre] at h; cases h)

theorem linked_last_pair (b c : Conn Msg) :
    ∀ (before : Option (Conn Msg)) (xs : List (Conn Msg)),
      Linked before (xs ++ [b, c]) → ∃ bf, Follows bf b c
  | before, [], h => by
    simp only [List.nil_append, Linked] at h
    exact ⟨before, h.1⟩
  | _, a :: xs, h => by
    cases xs with
    | nil =>
      simp only [List.cons_append, List.nil_append, Linked] at h
      exact ⟨some a, h.2.1⟩
    | cons a2 xs' =>
      simp only [List.cons_append, Linked] at h
      exact linked_last_pair b c (some a) (a2 :: xs') h.2

theorem incReopens_last_pair {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} (b c : Inc Msg) :
    ∀ (xs : List (Inc Msg)), IncReopens cfgOf secret tolPpm (xs ++ [b, c]) →
      c.start = .reopened → ∀ net, network b.pair = some net →
        ReopenOkUntimed cfgOf secret net tolPpm b.agreed b.proto c.agreed c.proto
          (proj (entries (resumedOwn (([] : List (Inc Msg)).map Inc.toConn))))
  | [], h => by
    simp only [List.nil_append, IncReopens] at h
    exact h.1
  | [a], h => by
    simp only [List.cons_append, List.nil_append, IncReopens] at h
    exact h.2.1
  | a :: a2 :: xs, h => by
    simp only [List.cons_append, IncReopens] at h
    exact incReopens_last_pair b c (a2 :: xs) h.2

/-- After a TIME-WAIT restore the record listens on nothing: the resumed log carries the
TIME-WAIT log before the reopening SYN, which is past `Phase.start`. -/
theorem listening_resumed_nil {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig}
    {pre : List (Inc Msg)} {c c_new : Inc Msg} {t : Nat} {r : Bool}
    (hlk : Linked none ((pre ++ [c]).map Inc.toConn))
    (hre : IncReopens cfgOf secret tolPpm (pre ++ [c]))
    (hok : ∀ d ∈ pre ++ [c], d.Ok cfgOf secret tolPpm cfg)
    (hfol : Follows (pre.getLast?.map Inc.toConn)
      (extendLast c (.entry (.wire (.closed t .toListenTimeout)))).toConn c_new.toConn)
    (hst : c_new.start = .resumed r) (aw : Option (Lookup.Awaits AddressesRoutes.Address)) :
    (stateOf (pre ++ [extendLast c (.entry (.wire (.closed t .toListenTimeout))), c_new])
      (total pre + c.own.length + 1) aw).listening = [] := by
  have hreop : c.start = .reopened := by
    by_contra h0
    have h21 := hfol.2.1
    rw [nextStart_toListenTimeout_listen h0] at h21
    rw [show c_new.toConn.start = c_new.start from rfl, hst] at h21
    rcases h21 with h | ⟨-, h⟩ <;> cases h
  have hcar := hfol.2.2
  rw [show c_new.toConn.start = c_new.start from rfl, hst] at hcar
  obtain ⟨b, hb, hcb, hab, -⟩ := hcar
  cases hgl : pre.getLast? with
  | none => rw [hgl] at hb; cases hb
  | some bI =>
    rw [hgl] at hb
    simp only [Option.map_some, Option.some.injEq] at hb
    subst hb
    obtain ⟨pre0, hpre⟩ := List.getLast?_eq_some_iff.mp hgl
    subst hpre
    have hlk' : Linked none (pre0.map Inc.toConn ++ [bI.toConn, c.toConn]) := by
      simpa [List.map_append] using hlk
    have hre' : IncReopens cfgOf secret tolPpm (pre0 ++ [bI, c]) := by
      simpa [List.append_assoc] using hre
    obtain ⟨bf, hfol_bc⟩ := linked_last_pair bI.toConn c.toConn none _ hlk'
    have hbc := hfol_bc.2.2
    rw [show c.toConn.start = c.start from rfl, hreop] at hbc
    obtain ⟨x0, -, m0, hb_last, -⟩ := hbc
    obtain ⟨net, hnet, -, -⟩ := hok bI (by simp)
    have hrop := incReopens_last_pair bI c pre0 hre' hreop net hnet
    obtain ⟨x', -, -, hx', hx'_reop, -⟩ := hrop.2.2.1
    obtain ⟨init, hsplit⟩ := List.getLast?_eq_some_iff.mp hx'
    have hev := hrop.1.2.2.2.2.2.2.2.2.2.2 (init, .received x')
      (by rw [hsplit, withPrefix_snoc_local]; simp)
    have hax := hev.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hno_d : (discardsSyn x'.arrival || (x'.seg.header.flags.syn && net.localGroup)) = false := by
      cases hd : (discardsSyn x'.arrival || (x'.seg.header.flags.syn && net.localGroup)) with
      | false => rfl
      | true => simp only [hd, ↓reduceIte] at hax; rw [hx'_reop] at hax; cases hax
    simp only [hno_d, Bool.false_eq_true, ↓reduceIte] at hax
    have hph := phase_ne_start_of_reopen hax hx'_reop
    have hpd : proj (entries bI.log.dropLast) = init := by
      rw [proj_entries_dropLast_of_getLast_received hb_last]
      show bI.proto.dropLast = init
      rw [hsplit]; simp
    have hph' : (phase bI.agreed init == .start) = false := by simp [hph]
    unfold stateOf
    rw [current_reincarnate_new]
    dsimp only
    rw [hcb, resumeCarried_proj, hab, hpd, hph']
    simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> rfl

/-- `HostReads` step for `.wire (.closed t .toListenTimeout)` followed by reincarnated `c_new`
(`c_new.own = []`, `c_new.pair = c.pair`, `ended c_new.proto = false`): `c_new` returns to
LISTEN (`hunblocked`: no other record listens on an overlapping bound of what the record
awaits) or restores TIME-WAIT (`.resumed`); it does not close (`hnew_fresh`). -/
theorem hostReads_snoc_reincarnate_close {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig}
    {L : List (HostEv Msg)} {cs : Nat → List (Inc Msg)}
    (hR : HostReads cfgOf secret tolPpm cfg L cs)
    {nm : Nat} (hnm : nm ∈ names L)
    {pre : List (Inc Msg)} {c c_new : Inc Msg} (hcs : cs nm = pre ++ [c])
    {t : Nat} (cause : CloseCause)
    (ht : ∀ ev ∈ L, ∀ ta, ev.time = some ta → ta ≤ t)
    (hpair_new : c_new.pair = c.pair)
    (hown_new : c_new.own = [])
    (hnot_end_new : ended c_new.proto = false)
    (hfol : Follows (pre.getLast?.map Inc.toConn)
      (extendLast c (.entry (.wire (.closed t cause)))).toConn c_new.toConn)
    (hchoice : nextStart (extendLast c (.entry (.wire (.closed t cause)))).toConn = .listen →
      let blocked := ∃ aw, awaitsAt nm L = some aw ∧ otherListenerAt cs L nm aw
      (c_new.start = .fresh ↔ blocked) ∧ (c_new.start = .listen ↔ ¬ blocked))
    (hnew_listen : ∀ w ∈ (stateOf
      (pre ++ [extendLast c (.entry (.wire (.closed t cause))), c_new])
      (total pre + c.own.length + 1) (awaitsAt nm L)).listening,
      awaitsAt nm L = some w ∧ ¬ otherListenerAt cs L nm w)
    (hcloseEvent : EvOk
      (csReincarnate cs nm pre c (.entry (.wire (.closed t cause))) c_new) L
      (.conn nm ⟨some c.pair, none, .entry (.wire (.closed t cause))⟩))
    (htcb : ∀ p, p ∈ (stateOf (pre ++ [extendLast c (.entry (.wire (.closed t cause))), c_new])
        (total pre + c.own.length + 1) (awaitsAt nm L)).tcbs →
      p ∈ (stateOf (pre ++ [c]) (total pre + c.own.length) (awaitsAt nm L)).tcbs)
    (hok' : (extendLast c (.entry (.wire (.closed t cause)))).Ok cfgOf secret tolPpm cfg)
    (hok_new : c_new.Ok cfgOf secret tolPpm cfg)
    (hre' : IncReopens cfgOf secret tolPpm
      (pre ++ [extendLast c (.entry (.wire (.closed t cause))), c_new])) :
    HostReads cfgOf secret tolPpm cfg
      (L ++ [HostEv.conn nm ⟨some c.pair, none, .entry (.wire (.closed t cause))⟩])
      (csReincarnate cs nm pre c (.entry (.wire (.closed t cause))) c_new) := by
  let x : Tagged Msg := ⟨some c.pair, none, .entry (.wire (.closed t cause))⟩
  set c' := extendLast c x.ev with hc'
  set cs' := csReincarnate cs nm pre c x.ev c_new with hcs'
  obtain ⟨hrec, hrules⟩ := hR
  have hcs'nm : cs' nm = pre ++ [c', c_new] := by rw [hcs']; unfold csReincarnate; simp [hc']
  have hcs'ne : ∀ n, n ≠ nm → cs' n = cs n := fun n h => by simp [cs', csReincarnate, h]
  have hnames : names (L ++ [HostEv.conn nm x]) = names L ++ [nm] := by rw [names_append]; rfl
  have hsub : ∀ n, subLog n (L ++ [HostEv.conn nm x]) =
      subLog n L ++ (if nm = n then [x] else []) := fun n => by
    rw [subLog_append, TcpLayerTopRecoverable.subLog_conn]
  obtain ⟨hR1, hR2, hR3, hR4, hR5, hR6, hR7, hR8, hR9⟩ := hrec nm hnm
  rw [hcs] at hR1 hR2 hR3 hR4 hR5 hR6 hR8 hR9
  have hlen : (subLog nm L).length = total pre + c.own.length := by
    have := congrArg List.length hR6
    simp only [List.length_map] at this
    rw [this]; simp [total]
  have hrecAt : ∀ i n, recordAt cs' (L.take i) n = recordAt cs (L.take i) n := by
    intro i n; unfold recordAt
    by_cases hn : n = nm
    · subst hn; rw [hcs'nm, hcs]
      apply stateOf_congr; apply current_key_reincarnate
      have := subLog_take_length_le n L i; omega
    · rw [hcs'ne n hn]
  have hcurr : ∀ i n, (current (cs' n) (subLog n (L.take i)).length).map key =
      (current (cs n) (subLog n (L.take i)).length).map key := by
    intro i n
    by_cases hn : n = nm
    · subst hn; rw [hcs'nm, hcs]
      apply current_key_reincarnate
      have := subLog_take_length_le n L i; omega
    · rw [hcs'ne n hn]
  have htsAt : ∀ i n, tsForNewAt cs' (L.take i) n = tsForNewAt cs (L.take i) n := by
    intro i n
    have read (cs₀ : Nat → List (Inc Msg)) :
        tsForNewAt cs₀ (L.take i) n =
          (((current (cs₀ n) (subLog n (L.take i)).length).map key).map
            (fun k => timestampOfferNow k.1 (entries k.2.2))).getD false := by
      unfold tsForNewAt
      generalize current (cs₀ n) (subLog n (L.take i)).length = cur
      cases cur <;> rfl
    rw [read cs', read cs, hcurr i n]
  have htakeL : ∀ i, i ≤ L.length → (L ++ [HostEv.conn nm x]).take i = L.take i :=
    fun i hi => List.take_append_of_le_length hi
  have hgetL : ∀ i, i < L.length → (L ++ [HostEv.conn nm x])[i]? = L[i]? :=
    fun i hi => List.getElem?_append_left hi
  have hgetNew : ∀ i e, (L ++ [HostEv.conn nm x])[i]? = some e → ¬ i < L.length →
      i = L.length ∧ e = HostEv.conn nm x := by
    intro i e he hi
    rw [List.getElem?_append_right (by omega)] at he
    have : i - L.length < 1 := by have := (List.getElem?_eq_some_iff.1 he).1; simpa using this
    have hi' : i = L.length := by omega
    subst hi'; simp at he; exact ⟨rfl, he.symm⟩
  refine ⟨?_, ?_⟩
  · intro n hn
    rw [hnames, List.mem_append] at hn
    by_cases hnn : n = nm
    · subst hnn
      rw [hsub, hcs'nm]; simp only [↓reduceIte]
      refine ⟨?_, ?_, ?_, hre', ?_, ?_, ?_, ?_, ?_⟩
      · obtain ⟨c0, rest, heq, hst, hca⟩ := hR1
        cases pre with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at heq
          obtain ⟨rfl, -⟩ := heq
          exact ⟨c', [c_new], rfl, hst, hca⟩
        | cons a pre' =>
          simp only [List.cons_append, List.cons.injEq] at heq
          obtain ⟨rfl, -⟩ := heq
          exact ⟨a, pre' ++ [c', c_new], rfl, hst, hca⟩
      · rw [List.map_append] at hR2 ⊢
        simp only [List.map_cons, List.map_nil] at hR2 ⊢
        have hfol' : Follows (match (pre.map Inc.toConn).getLast? with | some z => some z | none => none)
            c'.toConn c_new.toConn := by
          rw [List.getLast?_map]
          cases hgl : pre.getLast?.map Inc.toConn <;> simpa [hgl] using hfol
        exact linked_append_reincarnate c.toConn c'.toConn c_new.toConn rfl rfl rfl none
          (pre.map Inc.toConn) hR2 hfol'
      · exact pairsLinked_append_reincarnate c c' c_new rfl rfl (by simp [c', extendLast])
          hpair_new pre hR3
      · intro d hd hdend
        rw [List.getLast?_append] at hd
        simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some_or] at hd
        cases hd
        exact absurd hdend (by rw [hnot_end_new]; decide)
      · rw [List.map_append, hR6, List.map_append, List.map_append, List.flatten_append,
          List.flatten_append]
        simp [c', extendLast, hown_new]
      · rw [List.map_append, List.pairwise_append]
        refine ⟨hR7, by simp, ?_⟩
        intro a ha b hb ta tb hta htb
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hb
        subst hb
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
        have hyL := mem_subLog hy
        have htb' : tb = t := by simp [x, Ev.time, Entry.time] at htb; exact htb.symm
        subst htb'
        exact ht _ hyL ta hta
      · intro k y hk
        by_cases hkl : k < (subLog n L).length
        · rw [List.getElem?_append_left hkl] at hk
          obtain ⟨d, hd, htag⟩ := hR8 k y hk
          have hmap := incAt_pair_reincarnate pre c c_new x.ev k (by omega)
          rw [hd] at hmap
          rcases hd' : incAt (pre ++ [c', c_new]) k with _ | d'
          · rw [hd'] at hmap; cases hmap
          · rw [hd'] at hmap
            simp only [Option.map_some, Option.some.injEq] at hmap
            exact ⟨d', rfl, by rw [hmap]; exact htag⟩
        · rw [List.getElem?_append_right (by omega)] at hk
          have hk1 : k - (subLog n L).length < 1 := by
            have := (List.getElem?_eq_some_iff.1 hk).1; simpa using this
          have hkk : k = (subLog n L).length := by omega
          subst hkk; simp at hk; subst hk
          refine ⟨c', by rw [hlen]; exact incAt_reincarnate_new pre c c_new x.ev, ?_⟩
          exact ⟨(fun q hq => Option.some.inj hq.symm), (fun h => by simp [x, Ev.addressed] at h),
            (fun _ _ _ h => by simp [x, Ev.ends] at h), (by simp [x, Ev.openCall, OpensOk])⟩
      · intro d hd
        rw [List.mem_append] at hd
        rcases hd with hd | hd
        · exact hR9 d (List.mem_append_left _ hd)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl
          · exact hok'
          · exact hok_new
    · have hnL : n ∈ names L := by
        rcases hn with hn | hn
        · exact hn
        · simp at hn; exact absurd hn hnn
      rw [hsub, hcs'ne n hnn]
      have hne : ¬ nm = n := fun h => hnn h.symm
      simp only [hne, ↓reduceIte, List.append_nil]
      exact hrec n hnL
  · obtain ⟨hev, hopen, huniq, hact, hlistUniq, htoListen, htime⟩ := hrules
    refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro i e he
      by_cases hi : i < L.length
      · rw [hgetL i hi] at he
        rw [htakeL i (by omega), evOk_congr (hrecAt i) (htsAt i) (hcurr i) e]
        exact hev i e he
      · obtain ⟨rfl, rfl⟩ := hgetNew i e he hi
        rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
        exact hcloseEvent
    · intro i n y he hop j hj y'
      by_cases hi : i < L.length
      · rw [hgetL i hi] at he; rw [hgetL j (by omega)]; exact hopen.1 i n y he hop j hj y'
      · obtain ⟨-, he'⟩ := hgetNew i _ he hi
        simp only [HostEv.conn.injEq] at he'
        obtain ⟨-, rfl⟩ := he'
        obtain ⟨t0, la, hla⟩ := hop
        cases hla
    · intro i t0 l la he
      by_cases hi : i < L.length
      · rw [hgetL i hi] at he; rw [htakeL i (by omega)]
        obtain ⟨n, hn, d, evs, hcur, hrest⟩ := hopen.2 i t0 l la he
        have hk := hcurr i n; rw [hcur] at hk
        rcases hd' : current (cs' n) (subLog n (L.take i)).length with _ | ⟨d', evs'⟩
        · rw [hd'] at hk; cases hk
        · rw [hd'] at hk
          simp only [Option.map_some, key, Option.some.injEq, Prod.mk.injEq] at hk
          obtain ⟨ha, hp, hl⟩ := hk; subst hl
          refine ⟨n, hn, d', evs', hd', ?_⟩; rw [ha, hp]; exact hrest
      · obtain ⟨-, he'⟩ := hgetNew i _ he hi; cases he'
    · intro i n₁ n₂ p hne hp₁
      by_cases hi : i ≤ L.length
      · rw [htakeL i hi] at hp₁ ⊢; rw [hrecAt] at hp₁ ⊢; exact huniq i n₁ n₂ p hne hp₁
      · have htk : (L ++ [HostEv.conn nm x]).take i = L ++ [HostEv.conn nm x] :=
          List.take_of_length_le (by simp; omega)
        rw [htk] at hp₁ ⊢
        have hsub_nm : (recordAt cs' (L ++ [HostEv.conn nm x]) nm).tcbs ⊆ (recordAt cs L nm).tcbs := by
          intro q hq; unfold recordAt at hq ⊢
          rw [hcs'nm, hsub, awaitsAt_snoc nm nm x L rfl] at hq
          rw [hcs]; simp only [↓reduceIte, List.length_append, List.length_singleton] at hq
          rw [hlen] at hq ⊢; exact htcb q hq
        have hsame : ∀ n, n ≠ nm → recordAt cs' (L ++ [HostEv.conn nm x]) n = recordAt cs L n := by
          intro n hn; unfold recordAt
          rw [hcs'ne n hn, hsub, awaitsAt_snoc n nm x L rfl]
          have hne' : ¬ nm = n := fun h => hn h.symm; simp [hne']
        have hold : ∀ n q, q ∈ (recordAt cs' (L ++ [HostEv.conn nm x]) n).tcbs →
            q ∈ (recordAt cs L n).tcbs := by
          intro n q hq
          by_cases hn : n = nm
          · rw [hn] at hq ⊢; exact hsub_nm hq
          · rw [hsame n hn] at hq; exact hq
        have hu := huniq L.length n₁ n₂ p hne
        rw [List.take_length] at hu
        intro hp₂; exact hu (hold n₁ p hp₁) (hold n₂ p hp₂)
    · intro i n y t0 l b r p he hcall hp n' hn'
      by_cases hi : i < L.length
      · rw [hgetL i hi] at he; rw [htakeL i (by omega)] at hp ⊢; rw [hrecAt]
        refine hact i n y t0 l b r p he hcall ?_ n' hn'
        rcases hp with hp | ⟨d, hd, hdp⟩
        · exact Or.inl hp
        · refine Or.inr ?_
          by_cases hn : n = nm
          · subst hn; rw [hcs'nm] at hd; rw [hcs]
            have hk : (subLog n (L.take i)).length < total pre + c.own.length := by
              have hsplit : subLog n L = subLog n (L.take i) ++ subLog n (L.drop i) := by
                rw [← subLog_append, List.take_append_drop]
              have hdrop : (L.drop i)[0]? = L[i]? := by simp
              rw [he] at hdrop
              have hne_d : subLog n (L.drop i) ≠ [] := by
                intro h0; have := subLog_of_mem (List.mem_of_getElem? hdrop); rw [h0] at this; cases this
              have := List.length_pos_of_ne_nil hne_d
              rw [hsplit, List.length_append] at hlen; omega
            have hmap := incAt_pair_reincarnate pre c c_new x.ev _ hk
            rw [hd] at hmap
            rcases hd0 : incAt (pre ++ [c]) (subLog n (L.take i)).length with _ | d0
            · rw [hd0] at hmap; cases hmap
            · rw [hd0] at hmap
              simp only [Option.map_some, Option.some.injEq] at hmap
              exact ⟨d0, rfl, by rw [← hmap]; exact hdp⟩
          · rw [hcs'ne n hn] at hd; exact ⟨d, hd, hdp⟩
      · obtain ⟨-, he'⟩ := hgetNew i _ he hi
        simp only [HostEv.conn.injEq] at he'
        obtain ⟨-, rfl⟩ := he'
        cases hcall
    · -- listener uniqueness
      intro i n₁ n₂ aw₁ aw₂ hne haw₁ haw₂
      by_cases hi : i ≤ L.length
      · rw [htakeL i hi] at haw₁ haw₂
        rw [hrecAt] at haw₁ haw₂
        exact hlistUniq i n₁ n₂ aw₁ aw₂ hne haw₁ haw₂
      · have htk : (L ++ [HostEv.conn nm x]).take i = L ++ [HostEv.conn nm x] :=
          List.take_of_length_le (by simp; omega)
        rw [htk] at haw₁ haw₂
        have hsame : ∀ n, n ≠ nm → recordAt cs' (L ++ [HostEv.conn nm x]) n = recordAt cs L n := by
          intro n hn; unfold recordAt
          rw [hcs'ne n hn, hsub, awaitsAt_snoc n nm x L rfl]
          have hne' : ¬ nm = n := fun h => hn h.symm; simp [hne']
        have hnm_l : ∀ w ∈ (recordAt cs' (L ++ [HostEv.conn nm x]) nm).listening,
            awaitsAt nm L = some w ∧ ¬ otherListenerAt cs L nm w := by
          intro w hw; unfold recordAt at hw
          rw [hcs'nm, hsub, awaitsAt_snoc nm nm x L rfl] at hw
          simp only [↓reduceIte, List.length_append, List.length_singleton] at hw
          rw [hlen] at hw; exact hnew_listen w hw
        have hfree : ∀ n aw, n ≠ nm → aw ∈ (recordAt cs' (L ++ [HostEv.conn nm x]) n).listening →
            ∀ w, ¬ otherListenerAt cs L nm w → awaitsOverlap aw w = false := by
          intro n aw hn haw w hnb
          rw [hsame n hn] at haw
          cases hov : awaitsOverlap aw w
          · rfl
          · exact absurd ⟨n, mem_names_of_listening haw, hn, aw, haw, hov⟩ hnb
        by_cases h₁ : n₁ = nm
        · rw [h₁] at haw₁
          rw [awaitsOverlap_comm]
          exact hfree n₂ aw₂ (fun h => hne (h₁.trans h.symm)) haw₂ aw₁ (hnm_l aw₁ haw₁).2
        · by_cases h₂ : n₂ = nm
          · rw [h₂] at haw₂
            exact hfree n₁ aw₁ h₁ haw₁ aw₂ (hnm_l aw₂ haw₂).2
          · rw [hsame n₁ h₁] at haw₁
            rw [hsame n₂ h₂] at haw₂
            have hu := hlistUniq L.length n₁ n₂ aw₁ aw₂ hne
            rw [List.take_length] at hu
            exact hu haw₁ haw₂
    · -- `ToListenOk`
      intro n hn idx d hget hend hns
      have hnL : n ∈ names L := by
        rw [hnames, List.mem_append, List.mem_singleton] at hn
        rcases hn with h | rfl
        · exact h
        · exact hnm
      have hrec_n := hrec n hnL
      have hrecL : ∀ n', recordAt cs' L n' = recordAt cs L n' := by
        intro n'; have := hrecAt L.length n'; rwa [List.take_length] at this
      have hblocked_eq : ∀ (k : Nat), 1 ≤ k → k ≤ (subLog n L).length →
          ((∃ aw, awaitsAt n (hostPrefixAt n (L ++ [HostEv.conn nm x]) k) = some aw ∧
            otherListenerAt cs' (hostPrefixAt n (L ++ [HostEv.conn nm x]) k) n aw) ↔
          (∃ aw, awaitsAt n (hostPrefixAt n L k) = some aw ∧
            otherListenerAt cs (hostPrefixAt n L k) n aw)) := by
        intro k hk1 hkle
        rw [hostPrefixAt_append_left n L [HostEv.conn nm x] k hk1 hkle]
        obtain ⟨m, hm, htk⟩ := hostPrefixAt_eq_take n L k
        rw [htk]
        constructor
        · rintro ⟨aw, haw, nm', hnm', hne', aw', hmem', hov⟩
          exact ⟨aw, haw, nm', hnm', hne', aw', by rwa [← hrecAt m nm'], hov⟩
        · rintro ⟨aw, haw, nm', hnm', hne', aw', hmem', hov⟩
          exact ⟨aw, haw, nm', hnm', hne', aw', by rwa [hrecAt m nm'], hov⟩
      by_cases heqn : n = nm
      · subst heqn
        rw [hcs'nm] at hget ⊢
        by_cases hidx : idx < pre.length
        · have hget_old : (cs n)[idx]? = some d := by
            rw [hcs, List.getElem?_append_left hidx]
            rwa [List.getElem?_append_left hidx] at hget
          have htake_eq : (pre ++ [c', c_new]).take (idx + 1) = (cs n).take (idx + 1) := by
            rw [hcs, List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
          have hk1 : 1 ≤ ((cs n).take (idx + 1)).foldl (fun acc y => acc + y.own.length) 0 :=
            foldl_own_length_pos_of_ended hrec_n.1 hrec_n.2.1 hget_old hend
          have hkle : ((cs n).take (idx + 1)).foldl (fun acc y => acc + y.own.length) 0 ≤
              (subLog n L).length := by
            rw [foldl_own_length_eq, Nat.zero_add, hlen, hcs, List.take_append_of_le_length (by omega)]
            have : ((pre.take (idx + 1)).map fun y => y.own).flatten.length ≤
                (pre.map fun y => y.own).flatten.length := by
              conv_rhs => rw [← List.take_append_drop (idx + 1) pre]
              simp only [List.map_append, List.flatten_append, List.length_append]
              omega
            have htot : (pre.map fun y => y.own).flatten.length = total pre := by simp [total]
            omega
          have h0 := htoListen n hnL idx d hget_old hend hns
          have hbe := hblocked_eq _ hk1 hkle
          rw [htake_eq]
          by_cases hnext_lt : idx + 1 < pre.length
          · have h1 : (pre ++ [c', c_new])[idx + 1]? = (cs n)[idx + 1]? := by
              rw [hcs, List.getElem?_append_left hnext_lt, List.getElem?_append_left hnext_lt]
            rw [h1]
            cases h2 : (cs n)[idx + 1]? with
            | none => rw [h2] at h0; exact hbe.mpr h0
            | some e0 => rw [h2] at h0; exact ⟨h0.1.trans hbe.symm, h0.2.trans (not_congr hbe.symm)⟩
          · have hidx_eq : idx + 1 = pre.length := by omega
            have h1 : (pre ++ [c', c_new])[idx + 1]? = some c' := by
              rw [hidx_eq, List.getElem?_append_right (le_refl _)]; simp
            have h2 : (cs n)[idx + 1]? = some c := by
              rw [hcs, hidx_eq, List.getElem?_append_right (le_refl _)]; simp
            rw [h1]; rw [h2] at h0
            exact ⟨h0.1.trans hbe.symm, h0.2.trans (not_congr hbe.symm)⟩
        · have hlt := (List.getElem?_eq_some_iff.mp hget).1
          simp only [List.length_append, List.length_cons, List.length_nil] at hlt
          by_cases hidx_eq : idx = pre.length
          · subst hidx_eq
            rw [List.getElem?_append_right (le_refl _), Nat.sub_self] at hget
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
            subst hget
            have blocked :
                (∃ aw, awaitsAt n L = some aw ∧ otherListenerAt cs' L n aw) ↔
                (∃ aw, awaitsAt n L = some aw ∧ otherListenerAt cs L n aw) := by
              constructor <;> rintro ⟨aw, haw, n', hn', hne', aw', hmem', hov⟩
              · exact ⟨aw, haw, n', hn', hne', aw', by rwa [← hrecL n'], hov⟩
              · exact ⟨aw, haw, n', hn', hne', aw', by rwa [hrecL n'], hov⟩
            have choice := hchoice hns
            have htk2 : (pre ++ [c', c_new]).take (pre.length + 1) = pre ++ [c'] := by
              rw [show pre ++ [c', c_new] = (pre ++ [c']) ++ [c_new] by simp,
                List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
            have hk : (pre ++ [c']).foldl (fun acc y => acc + y.own.length) 0 =
                (subLog n L).length + 1 := by
              rw [foldl_own_length_eq, hlen]
              simp [total, c', extendLast]
              try omega
            have hget2 : (pre ++ [c', c_new])[pre.length + 1]? = some c_new := by simp
            dsimp only
            rw [htk2, hk, hget2, hostPrefixAt_snoc_self]
            exact ⟨choice.1.trans blocked.symm, choice.2.trans (not_congr blocked.symm)⟩
          · have hidx1 : idx = pre.length + 1 := by omega
            subst hidx1
            rw [List.getElem?_append_right (by omega)] at hget
            simp at hget
            subst hget
            rw [hnot_end_new] at hend; cases hend
      · rw [hcs'ne n heqn] at hget ⊢
        have hk1 : 1 ≤ ((cs n).take (idx + 1)).foldl (fun acc y => acc + y.own.length) 0 :=
          foldl_own_length_pos_of_ended hrec_n.1 hrec_n.2.1 hget hend
        have hkle : ((cs n).take (idx + 1)).foldl (fun acc y => acc + y.own.length) 0 ≤
            (subLog n L).length := by
          rw [foldl_own_length_eq, Nat.zero_add]
          have hm := congrArg List.length hrec_n.2.2.2.2.2.1
          simp only [List.length_map] at hm
          rw [hm]
          conv_rhs => rw [← List.take_append_drop (idx + 1) (cs n)]
          simp only [List.map_append, List.flatten_append, List.length_append]
          omega
        have h0 := htoListen n hnL idx d hget hend hns
        have hbe := hblocked_eq _ hk1 hkle
        cases h2 : (cs n)[idx + 1]? with
        | none => rw [h2] at h0; exact hbe.mpr h0
        | some e0 => rw [h2] at h0; exact ⟨h0.1.trans hbe.symm, h0.2.trans (not_congr hbe.symm)⟩
    · rw [List.pairwise_append]
      refine ⟨htime, by simp, ?_⟩
      intro a ha b hb ta tb hta htb
      simp only [List.mem_singleton] at hb; subst hb
      have htb' : tb = t := by simp [HostEv.time, x, Ev.time, Entry.time] at htb; exact htb.symm
      subst htb'; exact ht a ha ta hta

theorem hostReads_snoc_reincarnate {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig}
    {L : List (HostEv Msg)} {cs : Nat → List (Inc Msg)}
    (hR : HostReads cfgOf secret tolPpm cfg L cs)
    {nm : Nat} (hnm : nm ∈ names L)
    {pre : List (Inc Msg)} {c c_new : Inc Msg} (hcs : cs nm = pre ++ [c])
    {t : Nat}
    (ht : ∀ ev ∈ L, ∀ ta, ev.time = some ta → ta ≤ t)
    (hpair_new : c_new.pair = c.pair)
    (hown_new : c_new.own = [])
    (hnot_end_new : ended c_new.proto = false)
    (hfol : Follows (pre.getLast?.map Inc.toConn)
      (extendLast c (.entry (.wire (.closed t .toListenTimeout)))).toConn c_new.toConn)
    (hnew_fresh : c_new.start ≠ .fresh)
    (hunblocked : c_new.start = .listen →
      ∀ aw, awaitsAt nm L = some aw → ¬ otherListenerAt cs L nm aw)
    (htcb : ∀ p, p ∈ (stateOf (pre ++ [extendLast c (.entry (.wire (.closed t .toListenTimeout))), c_new])
        (total pre + c.own.length + 1) (awaitsAt nm L)).tcbs →
      p ∈ (stateOf (pre ++ [c]) (total pre + c.own.length) (awaitsAt nm L)).tcbs)
    (hok' : (extendLast c (.entry (.wire (.closed t .toListenTimeout)))).Ok cfgOf secret tolPpm cfg)
    (hok_new : c_new.Ok cfgOf secret tolPpm cfg)
    (hre' : IncReopens cfgOf secret tolPpm
      (pre ++ [extendLast c (.entry (.wire (.closed t .toListenTimeout))), c_new])) :
    HostReads cfgOf secret tolPpm cfg
      (L ++ [HostEv.conn nm ⟨some c.pair, none, .entry (.wire (.closed t .toListenTimeout))⟩])
      (csReincarnate cs nm pre c (.entry (.wire (.closed t .toListenTimeout))) c_new) := by
  -- `c_new` returns to LISTEN, or restores TIME-WAIT after a reopened log
  have hstart_new : c_new.start = .listen ∨ (c.start = .reopened ∧ ∃ r, c_new.start = .resumed r) := by
    have h21 := hfol.2.1
    by_cases h0 : c.start = .reopened
    · rw [nextStart_toListenTimeout_reopened h0] at h21
      rcases h21 with h | ⟨h, -⟩
      · exact Or.inr ⟨h0, _, h⟩
      · cases h
    · rw [nextStart_toListenTimeout_listen h0] at h21
      rcases h21 with h | ⟨-, h⟩
      · exact Or.inl h
      · exact absurd h hnew_fresh
  -- what the record listens on after the step: nothing another record listens on
  have hnew_listen : ∀ w ∈ (stateOf
      (pre ++ [extendLast c (.entry (.wire (.closed t .toListenTimeout))), c_new])
      (total pre + c.own.length + 1) (awaitsAt nm L)).listening,
      awaitsAt nm L = some w ∧ ¬ otherListenerAt cs L nm w := by
    intro w hw
    have haw := stateOf_listening_eq hw
    refine ⟨haw, ?_⟩
    rcases hstart_new with hl | ⟨-, r, hr⟩
    · exact hunblocked hl w haw
    · have hR' := hR.1 nm hnm
      rw [hcs] at hR'
      rw [listening_resumed_nil hR'.2.1 hR'.2.2.2.1 hR'.2.2.2.2.2.2.2.2 hfol hr] at hw
      cases hw
  refine hostReads_snoc_reincarnate_close hR hnm hcs .toListenTimeout ht hpair_new hown_new
    hnot_end_new hfol ?_ hnew_listen trivial htcb hok' hok_new hre'
  intro hns
  have hnreop : c.start ≠ .reopened := by
    intro h0
    rw [nextStart_toListenTimeout_reopened h0] at hns
    cases hns
  have hlisten : c_new.start = .listen := by
    rcases hstart_new with h | ⟨h, -⟩
    · exact h
    · exact absurd h hnreop
  have hnb : ¬ ∃ aw, awaitsAt nm L = some aw ∧ otherListenerAt cs L nm aw := by
    rintro ⟨aw, haw, hother⟩
    exact hunblocked hlisten aw haw hother
  exact ⟨⟨fun h => (by rw [hlisten] at h; cases h), fun h => absurd h hnb⟩,
    ⟨fun _ => hnb, fun _ => hlisten⟩⟩

#print axioms onTime_of_recoverable_post
#print axioms upsertReport_close_eq
#print axioms upsertReport_r1_spec
#print axioms listenCarried_snoc_nonUser_nonStart
#print axioms hostReads_snoc_timer_entry
#print axioms hostReads_snoc_reincarnate

end TcpLayerTopTimersTickShared
