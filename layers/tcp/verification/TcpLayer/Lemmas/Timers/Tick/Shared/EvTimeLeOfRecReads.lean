import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Timers.Tick.Rfc.RmiEcnHoldClear

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickRfc
open TcpLayerTopRecoverable (extendLast total total_cons total_append incAt_append incAt_pair_extend
  incAt_new key current_cons_ne current_key_extend current_last stateOf_congr linked_congr_last
  pairsLinked_congr_last evOk_congr)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option quotPrecheck false

namespace TcpLayerTopTimersTickShared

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

/-! ## 1. List-level silent `Own` burst helpers -/

theorem nonDecreasing_append_list {l es : List (CallsEv Msg)} {t : Nat}
    (hnd : NonDecreasing l)
    (hle : ∀ e ∈ l, ∀ ta, e.time = some ta → ta ≤ t)
    (hes : ∀ e ∈ es, e.time = some t) :
    NonDecreasing (l ++ es) := by
  unfold NonDecreasing at hnd ⊢
  rw [List.pairwise_append]
  refine ⟨hnd, ?_, ?_⟩
  · refine List.pairwise_of_forall_mem_list ?_
    intro a ha b hb ta tb hta htb
    rw [hes a ha] at hta
    rw [hes b hb] at htb
    rw [← Option.some.inj hta, ← Option.some.inj htb]
  · intro a ha b hb ta tb hta htb
    rw [hes b hb] at htb
    exact (Option.some.inj htb) ▸ hle a ha ta hta

theorem latest_append_const {E B U W D : Type} (r : Rfc E B U W D)
    {l es : List E} {t : Nat}
    (hl : r.latest l = t)
    (hes : ∀ e ∈ es, r.time e = some t) :
    r.latest (l ++ es) = t := by
  induction es generalizing l with
  | nil => simpa using hl
  | cons x rest ih =>
    have h1 : r.latest (l ++ [x]) = t := by
      rw [Machines.Calls.latest_append, hl]
      simp [Rfc.latest, hes x List.mem_cons_self]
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
              obtain ⟨x, y, m, hlast, ⟨_, hcb⟩⟩ := hc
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

/-- RFC 9293 section 3.10.7.4: a segment that reopens the connection arrives past `Phase.start`. -/
theorem phase_ne_start_of_reopen {cfg : LocalConfig} {a : Agreed} {p : List Event} {x : Rx}
    (h : ActionOk cfg a p x) (hre : x.d.action = .reopen) : phase a p ≠ .start := by
  intro hph
  unfold ActionOk at h
  simp only [hph, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
  split_ifs at h <;> simp [hre] at h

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

#print axioms upsertReport_close_eq
#print axioms upsertReport_r1_spec
#print axioms listenCarried_snoc_nonUser_nonStart
end TcpLayerTopTimersTickShared
