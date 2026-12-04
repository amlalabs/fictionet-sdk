import RfcFormTcpReading
import FictionetLayerTcp
import TcpProtoSpec.SackRecovery
import Pool
import Sockets.Spec.Core
import TcpLayer.Lemmas.Data.Rfc.Loss.ValidTraceUntimedSnocCwndReduced
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopDataRfc TcpLayerTopDataRfcRx
open TcpLayerTopDataRfcLoss

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataRfcLossHost

variable {Message : Type}

/-! # Frozen `RecReads`, `HostReads`, and `EndpointTraceUntimed` snoc lemmas for `.lossDetected` and `.wire (.cwndReduced)`

Completes the frozen RFC snoc library for all Phase 2 arrival reaction-burst entries:
* `recReads_snoc_last_lossDetected`, `hostReads_snoc_conn_lossDetected`
* `endpointTraceUntimed_snoc_cwndReduced`
* `recReads_snoc_last_cwndReduced`, `hostReads_snoc_conn_cwndReduced`
-/

/-! ## Shared local helpers -/

theorem linked_snoc_last_lh {before : Option (Conn Message)} {init : List (Conn Message)}
    {last last' : Conn Message}
    (hlk : Linked before (init ++ [last]))
    (hst : last'.start = last.start)
    (hcar : last'.carried = last.carried)
    (hag : last'.agreed = last.agreed) :
    Linked before (init ++ [last']) := by
  induction init generalizing before with
  | nil => trivial
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.cons_append, List.nil_append] at hlk ⊢
      rcases hlk with ⟨⟨hend, hns, hmat⟩, -⟩
      refine ⟨⟨hend, ?_, ?_⟩, trivial⟩
      · rcases hns with hns | ⟨hl, hf⟩
        · exact Or.inl (hst.trans hns)
        · exact Or.inr ⟨hl, hst.trans hf⟩
      · rw [hst]
        cases h : last.start
        · rw [h] at hmat; rw [hcar]; exact hmat
        · rw [h] at hmat; rw [hcar]; exact hmat
        · rw [h] at hmat; rw [hcar]; exact hmat
        · rw [h] at hmat; rw [hcar, hag]; exact hmat
    | cons b t' =>
      simp only [List.cons_append] at hlk ⊢
      exact ⟨hlk.1, ih hlk.2⟩

theorem pairsLinked_snoc_last_lh {init : List (Inc Message)} {last : Inc Message}
    {ev : Ev Message} (hpl : PairsLinked (init ++ [last])) :
    PairsLinked (init ++ [{ last with own := last.own ++ [ev] }]) := by
  induction init with
  | nil => trivial
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.cons_append, List.nil_append] at hpl ⊢
      refine ⟨?_, trivial⟩
      rcases hpl.1 with hp | ⟨hs, -⟩
      · exact Or.inl hp
      · exact Or.inr ⟨hs, by simp⟩
    | cons b t' =>
      simp only [List.cons_append] at hpl ⊢
      exact ⟨hpl.1, ih hpl.2⟩

theorem incAt_append_last_tail_lh (init : List (Inc Message)) (last : Inc Message)
    (k : Nat) (hge : ¬ k < (init.map fun c => c.own).flatten.length)
    (hlt : k < (init.map fun c => c.own).flatten.length + last.own.length) :
    incAt (init ++ [last]) k = some last := by
  induction init generalizing k with
  | nil =>
    simp only [List.nil_append, List.map_nil, List.flatten_nil, List.length_nil, Nat.zero_add] at hlt ⊢
    unfold incAt; simp only [hlt, ↓reduceIte]
  | cons a t ih =>
    simp only [List.cons_append, List.map_cons, List.flatten_cons, List.length_append] at hge hlt ⊢
    unfold incAt
    have hna : ¬ (k < a.own.length) := by omega
    simp only [hna, ↓reduceIte]
    exact ih (k - a.own.length) (by omega) (by omega)

theorem current_append_last_at_end_lh (init : List (Inc Message)) (last : Inc Message) :
    current (init ++ [last]) ((init.map fun c => c.own).flatten.length + last.own.length) =
      some (last, last.carried ++ last.own) := by
  induction init with
  | nil => simp [current]
  | cons a t ih =>
    simp only [List.cons_append, List.map_cons, List.flatten_cons, List.length_append]
    cases t with
    | nil =>
      simp only [List.nil_append, List.map_nil, List.flatten_nil, List.length_nil, Nat.add_zero]
      unfold current
      have hge : ¬ (a.own.length + last.own.length < a.own.length) := by omega
      simp only [hge, ↓reduceIte, current]
      have hsub : a.own.length + last.own.length - a.own.length = last.own.length := by omega
      rw [hsub, List.take_length]
    | cons b t' =>
      simp only [List.cons_append, List.map_cons, List.flatten_cons, List.length_append] at ih ⊢
      unfold current
      have hge : ¬ (a.own.length + (b.own.length + (List.map (fun c => c.own) t').flatten.length) + last.own.length < a.own.length) := by omega
      simp only [hge, ↓reduceIte]
      have hsub : a.own.length + (b.own.length + (List.map (fun c => c.own) t').flatten.length) + last.own.length - a.own.length =
          (b.own.length + (List.map (fun c => c.own) t').flatten.length) + last.own.length := by omega
      rw [hsub]
      exact ih

theorem mem_of_mem_subLog_lh {nm : Nat} {log : List (HostEv Message)} {x : Tagged Message}
    (hx : x ∈ subLog nm log) : HostEv.conn nm x ∈ log := by
  induction log with
  | nil => simp [subLog] at hx
  | cons e rest ih =>
    cases e with
    | conn n y =>
      simp only [subLog] at hx
      by_cases hn : n = nm
      · subst hn
        simp only [↓reduceIte, List.mem_cons] at hx
        rcases hx with rfl | hrest
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih hrest)
      · simp only [hn, ↓reduceIte] at hx
        exact List.mem_cons_of_mem _ (ih hx)
    | _ =>
      simp only [subLog] at hx
      exact List.mem_cons_of_mem _ (ih hx)

/-! ## `EndpointTraceUntimed`, `RecReads`, and `HostReads` snoc preservation for `.wire (.cwndReduced t)` -/

theorem peerSyn_snoc_cwndReduced (p : List Event) (t : Nat) :
    peerSyn (p ++ [.cwndReduced t]) = peerSyn p := by
  unfold peerSyn; rw [rxs_snoc_cwndReduced]

theorem ourFinSeq_snoc_cwndReduced (p : List Event) (t : Nat) :
    ourFinSeq (p ++ [.cwndReduced t]) = ourFinSeq p := by
  unfold ourFinSeq; rw [txs_snoc_cwndReduced]

theorem phase_snoc_cwndReduced (a : Agreed) (p : List Event) (t : Nat) :
    phase a (p ++ [.cwndReduced t]) = phase a p := by
  unfold phase established
  rw [peerSyn_snoc_cwndReduced, sndState_snoc_cwndReduced,
    ourFinSeq_snoc_cwndReduced, ourSyns_snoc_cwndReduced]

theorem cwr_ne_sent (t : Nat) (s : Tx) (n : SendMore) :
    (Entry.wire (.cwndReduced t) : Entry Message) ≠ .sent s n := by intro h; cases h
theorem cwr_ne_received (t : Nat) (x : Rx) (m : RecvMore) :
    (Entry.wire (.cwndReduced t) : Entry Message) ≠ .received x m := by intro h; cases h
theorem cwr_ne_timer (t t0 : Nat) :
    (Entry.wire (.cwndReduced t) : Entry Message) ≠ .timerExpired t0 := by intro h; cases h
theorem cwr_ne_rtt (t t0 : Nat) (r : Nat) :
    (Entry.wire (.cwndReduced t) : Entry Message) ≠ .rtt t0 r := by intro h; cases h
theorem cwr_ne_cong (t t0 : Nat) (c : CongestionVars) :
    (Entry.wire (.cwndReduced t) : Entry Message) ≠ .congestion t0 c := by intro h; cases h
theorem cwr_ne_loss (t t0 : Nat) (y : UInt32) :
    (Entry.wire (.cwndReduced t) : Entry Message) ≠ .lossDetected t0 y := by intro h; cases h
theorem cwr_ne_icmp (t t0 : Nat) (ic : IcmpError Message) :
    (Entry.wire (.cwndReduced t) : Entry Message) ≠ .icmp t0 ic := by intro h; cases h
theorem cwr_ne_report (t t0 : Nat) (rep : Report) :
    (Entry.wire (.cwndReduced t) : Entry Message) ≠ .report t0 rep := by intro h; cases h
theorem cwr_ne_user (t t0 : Nat) (c : UserCall) :
    (Entry.wire (.cwndReduced t) : Entry Message) ≠ .user t0 c := by intro h; cases h
theorem cwr_ne_closed (t t0 : Nat) (cc : CloseCause) :
    (Entry.wire (.cwndReduced t) : Entry Message) ≠ .wire (.closed t0 cc) := by intro h; cases h

private theorem listens_snoc_cwndReduced (l : List (Ev Message)) (t : Nat) :
    listens (l ++ [.entry (.wire (.cwndReduced t))]) = listens l := by
  unfold listens
  rw [entries_snoc_entry]
  unfold lastCall
  simp

theorem stateOf_append_last_snoc_cwndReduced_end (init : List (Inc Message))
    (last : Inc Message) (t : Nat) (aw : Option (Lookup.Awaits Address)) :
    let n := (init.map fun c => c.own).flatten.length + last.own.length
    stateOf (init ++ [{ last with own := last.own ++ [.entry (.wire (.cwndReduced t))] }]) (n + 1) aw =
    stateOf (init ++ [last]) n aw := by
  intro n
  have h1 := current_append_last_snoc_end init last (.entry (.wire (.cwndReduced t)))
  have h2 := current_append_last_at_end_lh init last
  unfold stateOf
  rw [h1, h2]
  have hproj : proj (entries (last.carried ++ (last.own ++ [.entry (.wire (.cwndReduced t))]))) =
      proj (entries (last.carried ++ last.own)) ++ [.cwndReduced t] := by
    rw [← List.append_assoc, entries_snoc_entry, proj_snoc_cwndReduced]
  have hlis : listens (last.carried ++ (last.own ++ [.entry (.wire (.cwndReduced t))])) =
      listens (last.carried ++ last.own) := by
    rw [← List.append_assoc]; exact listens_snoc_cwndReduced _ t
  have hact : activeOpen (last.carried ++ (last.own ++ [.entry (.wire (.cwndReduced t))])) =
      activeOpen (last.carried ++ last.own) := by
    rw [← List.append_assoc]; unfold activeOpen; rw [entries_snoc_entry]; unfold lastCall; simp
  simp only [hproj, hlis, hact, ended_snoc_cwndReduced, phase_snoc_cwndReduced]

private theorem incReopens_snoc_last_cwndReduced {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
    {init : List (Inc Message)} {last : Inc Message} {t : Nat}
    (hre : IncReopens cfgOf secret tolPpm (init ++ [last]))
    (hreopen : ∀ prev, init.getLast? = some prev → last.start = .reopened →
      ∀ net, network prev.pair = some net →
        ReopenOkUntimed cfgOf secret net tolPpm prev.agreed prev.proto last.agreed
          (last.proto ++ [.cwndReduced t]) [])
    (hresumed : ∀ pre prev, init.drop (init.length - 2) = [pre, prev] →
      prev.start = .reopened → last.start.isResumed = true →
      ∀ net, network pre.pair = some net →
        ReopenOkUntimed cfgOf secret net tolPpm pre.agreed pre.proto prev.agreed prev.proto
          (proj (entries last.own) ++ [.cwndReduced t])) :
    IncReopens cfgOf secret tolPpm
      (init ++ [{ last with own := last.own ++ [.entry (.wire (.cwndReduced t))] }]) := by
  have hproto : ({ last with own := last.own ++ [.entry (.wire (.cwndReduced t))] } : Inc Message).proto =
      last.proto ++ [.cwndReduced t] := by
    show proj (entries (last.carried ++ (last.own ++ [.entry (.wire (.cwndReduced t))]))) =
      proj (entries (last.carried ++ last.own)) ++ [.cwndReduced t]
    rw [← List.append_assoc, entries_snoc_entry, proj_snoc_cwndReduced]
  induction init with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append] at hre ⊢
      refine ⟨fun hs net hnet => ?_, trivial⟩
      simpa only [hproto, resumedOwn, entries, proj, List.map_nil, List.filterMap_nil] using hreopen a rfl hs net hnet
    | cons b t' =>
      cases t' with
      | nil =>
        simp only [List.cons_append, List.nil_append] at hre ⊢
        refine ⟨fun hs net hnet => ?_, ?_⟩
        · unfold resumedOwn
          simp only [List.map_cons, List.map_nil]
          by_cases hres : last.start.isResumed = true
          · simp only [hres, ↓reduceIte]
            rw [entries_snoc_entry, proj_snoc_cwndReduced]
            exact hresumed a b (by simp) hs hres net hnet
          · have hrf : last.start.isResumed = false := Bool.eq_false_iff.mpr hres
            simp only [hrf, Bool.false_eq_true, ↓reduceIte]
            have := hre.1 hs net hnet
            unfold resumedOwn at this
            simpa only [List.map_cons, List.map_nil, hrf, Bool.false_eq_true, ↓reduceIte] using this
        · exact ih hre.2 (fun prev hp => hreopen prev (by simpa using hp))
            (fun pre prev hdp => by simp at hdp)
      | cons c t'' =>
        simp only [List.cons_append] at hre ⊢
        refine ⟨hre.1, ih hre.2 (fun prev hp => hreopen prev (by simpa using hp))
          (fun pre prev hdp => hresumed pre prev ?_)⟩
        have hlen : (a :: b :: c :: t'').length - 2 = (b :: c :: t'').length - 2 + 1 := by simp
        rw [hlen, List.drop_succ_cons]
        exact hdp

theorem recReads_snoc_last_cwndReduced {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl : List (Tagged Message)} {init : List (Inc Message)} {last : Inc Message}
    {t : Nat}
    (hrec : RecReads cfgOf secret tolPpm cfg tl (init ++ [last]))
    (hend : ended last.proto = false)
    (htime : ∀ x ∈ tl, ∀ tx, x.ev.time = some tx → tx ≤ t)
    (hreopen : ∀ prev, init.getLast? = some prev → last.start = .reopened →
      ∀ net, network prev.pair = some net →
        ReopenOkUntimed cfgOf secret net tolPpm prev.agreed prev.proto last.agreed
          (last.proto ++ [.cwndReduced t]) [])
    (hresumed : ∀ pre prev, init.drop (init.length - 2) = [pre, prev] →
      prev.start = .reopened → last.start.isResumed = true →
      ∀ net, network pre.pair = some net →
        ReopenOkUntimed cfgOf secret net tolPpm pre.agreed pre.proto prev.agreed prev.proto
          (proj (entries last.own) ++ [.cwndReduced t]))
    (hlast_ok : ∀ net, network last.pair = some net →
      EndpointTraceUntimed cfgOf secret net tolPpm cfg last.agreed
        (entries (last.carried ++ last.own) ++ [.wire (.cwndReduced t)]) last.start.isReopened) :
    RecReads cfgOf secret tolPpm cfg (tl ++ [⟨none, none, .entry (.wire (.cwndReduced t))⟩])
      (init ++ [{ last with own := last.own ++ [.entry (.wire (.cwndReduced t))] }]) := by
  let last' : Inc Message := { last with own := last.own ++ [.entry (.wire (.cwndReduced t))] }
  have hproj_eq : last'.proto = last.proto ++ [.cwndReduced t] := by
    show proj (entries (last.carried ++ (last.own ++ [.entry (.wire (.cwndReduced t))]))) =
      proj (entries (last.carried ++ last.own)) ++ [.cwndReduced t]
    rw [← List.append_assoc, entries_snoc_entry, proj_snoc_cwndReduced]
  obtain ⟨hfirst, hlink, hpl, hreo, -, hmap, hpw, htags, hoks⟩ := hrec
  have hlen_tl : tl.length = (init.map fun c => c.own).flatten.length + last.own.length := by
    have hm := congrArg List.length hmap
    simp only [List.length_map, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton, List.length_append] at hm
    exact hm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨c0, rest, heq, hst, hcar⟩ := hfirst
    cases init with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact ⟨last', [], rfl, hst, hcar⟩
    | cons a tail =>
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact ⟨a, tail ++ [last'], rfl, hst, hcar⟩
  · rw [List.map_append, List.map_singleton] at hlink ⊢
    exact linked_snoc_last_lh hlink rfl rfl rfl
  · exact pairsLinked_snoc_last_lh hpl
  · exact incReopens_snoc_last_cwndReduced hreo hreopen hresumed
  · intro c hc hend'
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hc
    simp only [List.getLast?_singleton, Option.some.injEq] at hc
    subst hc
    rw [hproj_eq, ended_snoc_cwndReduced, hend] at hend'
    cases hend'
  · simp only [List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton] at hmap ⊢
    rw [hmap, List.append_assoc]
  · rw [List.map_append, List.map_singleton, List.pairwise_append]
    refine ⟨hpw, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb ta tb hta htb
    simp only [List.mem_singleton] at hb; subst hb
    simp only [Ev.time, Entry.time, Event.time, Option.some.injEq] at htb; subst htb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    exact htime x hx ta hta
  · intro k x hx
    by_cases hlt : k < tl.length
    · rw [getElem?_snoc_lt hlt] at hx
      obtain ⟨c, hinc, htok⟩ := htags k x hx
      have hinc_eq := incAt_append_last_snoc init last (.entry (.wire (.cwndReduced t))) k (by omega)
      rw [hinc] at hinc_eq
      by_cases hlt_i : k < (init.map fun d => d.own).flatten.length
      · simp only [hlt_i, ↓reduceIte, Option.map_some] at hinc_eq
        exact ⟨c, hinc_eq, htok⟩
      · simp only [hlt_i, ↓reduceIte, Option.map_some] at hinc_eq
        have hc_eq : c = last := by
          have := incAt_append_last_tail_lh init last k hlt_i (by omega)
          rw [this] at hinc; exact (Option.some.inj hinc).symm
        subst hc_eq
        exact ⟨last', hinc_eq, htok⟩
    · by_cases heq : k = tl.length
      · subst heq
        simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.some.injEq] at hx
        subst hx
        refine ⟨last', ?_, ?_⟩
        · rw [hlen_tl]; exact incAt_append_last_at_end init last (.entry (.wire (.cwndReduced t)))
        · refine ⟨fun _ h => (by cases h), fun h => (by simp [Ev.addressed] at h), ?_⟩
          exact ⟨fun _ _ _ h => (by simp [Ev.ends] at h), trivial⟩
      · have hge : (tl ++ [(⟨none, none, .entry (.wire (.cwndReduced t))⟩ : Tagged Message)]).length ≤ k := by simp; omega
        rw [List.getElem?_eq_none hge] at hx; cases hx
  · intro c hc
    rw [List.mem_append, List.mem_singleton] at hc
    rcases hc with hc | rfl
    · exact hoks c (List.mem_append_left _ hc)
    · obtain ⟨net, hnet, hok, -⟩ := hoks last (List.mem_append_right _ List.mem_cons_self)
      refine ⟨net, hnet, ?_, ?_⟩
      · intro ev hev
        simp only [last', List.mem_append, List.mem_singleton] at hev
        rcases hev with hev | rfl
        · exact hok ev hev
        · trivial
      · simp only [last', Inc.toConn, Conn.log, ← List.append_assoc, entries_snoc_entry]
        exact hlast_ok net hnet

#print axioms recReads_snoc_last_cwndReduced
end TcpLayerTopDataRfcLossHost
