import RfcFormTcpReading
import FictionetLayerTcp
import TcpProtoSpec.SackRecovery
import Pool
import Sockets.Spec.Core
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopDataRfc

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataRfcRx

variable {Message : Type}

/-! # Frozen RFC trace snoc preservation lemmas for incoming `.received x m`

Invariant-independent lemmas on `TcpProtoSpec` (`rfc/tcp`) and `RfcFormTcp`:
* `validTraceUntimed_snoc_received`: appending `.received x` to a protocol log
  preserves `ValidTraceUntimed`.
* `endpointTraceUntimed_snoc_received`: appending `.received x m` to a live
  endpoint log (`ended (proj tr) = false`) with `NoPendingEndpointObligations`
  preserves all 44 conjuncts of `EndpointTraceUntimed`.
-/

/-! ## Protocol-level `withPrefix`, `rxs`, `txs`, `TimesOk`, `AckCountOk` snoc lemmas -/

theorem withPrefixAux_append (acc l1 l2 : List Event) :
    withPrefixAux acc (l1 ++ l2) = withPrefixAux acc l1 ++ withPrefixAux (acc ++ l1) l2 := by
  induction l1 generalizing acc with
  | nil => simp [withPrefixAux]
  | cons a t ih =>
    simp only [List.cons_append, withPrefixAux, List.append_assoc, List.singleton_append]
    rw [ih (acc ++ [a])]
    simp only [List.append_assoc, List.singleton_append]

theorem withPrefix_snoc (p : List Event) (e : Event) :
    withPrefix (p ++ [e]) = withPrefix p ++ [(p, e)] := by
  unfold withPrefix
  rw [withPrefixAux_append]
  simp [withPrefixAux]

theorem mem_withPrefix_of_mem {p : List Event} {e : Event} (h : e ∈ p) :
    ∃ pre, (pre, e) ∈ withPrefix p := by
  induction p using List.reverseRecOn with
  | nil => cases h
  | append_singleton l a ih =>
    rw [withPrefix_snoc]
    rcases List.mem_append.mp h with h | h
    · obtain ⟨pre, hpre⟩ := ih h
      exact ⟨pre, List.mem_append_left _ hpre⟩
    · simp only [List.mem_singleton] at h; subst h
      exact ⟨l, List.mem_append_right _ List.mem_cons_self⟩

theorem not_mem_closed_of_ended_false {p : List Event} (hend : ended p = false)
    (t : Nat) (c : CloseCause) : Event.closed t c ∉ p := by
  intro hmem
  obtain ⟨pre, hpre⟩ := mem_withPrefix_of_mem hmem
  have htrue : ended p = true := by
    unfold ended
    rw [List.any_eq_true]
    exact ⟨(pre, .closed t c), hpre, rfl⟩
  rw [hend] at htrue
  cases htrue

theorem proj_snoc_received (tr : List (Entry Message)) (x : Rx) (m : RecvMore) :
    proj (tr ++ [.received x m]) = proj tr ++ [.received x] := by
  rw [proj_append]; rfl

theorem rxs_append (xs ys : List Event) : rxs (xs ++ ys) = rxs xs ++ rxs ys := by
  unfold rxs; exact List.filterMap_append

theorem rxs_snoc_received (p : List Event) (x : Rx) :
    rxs (p ++ [.received x]) = rxs p ++ [x] := by
  rw [rxs_append]; rfl

theorem txs_append (xs ys : List Event) : txs (xs ++ ys) = txs xs ++ txs ys := by
  unfold txs; exact List.filterMap_append

theorem txs_snoc_received (p : List Event) (x : Rx) :
    txs (p ++ [.received x]) = txs p := by
  rw [txs_append]; simp [txs, Event.tx?]

theorem ourSyns_snoc_received (p : List Event) (x : Rx) :
    ourSyns (p ++ [.received x]) = ourSyns p := by
  unfold ourSyns; rw [txs_snoc_received]

theorem bytesSent_snoc_received (p : List Event) (x : Rx) (t : Nat) :
    bytesSent (p ++ [.received x]) t = bytesSent p t := by
  unfold bytesSent; rw [txs_snoc_received]

theorem timesOk_snoc (p : List Event) (e : Event) (h : TimesOk p)
    (ht : ∀ last, p.getLast? = some last → last.time ≤ e.time) :
    TimesOk (p ++ [e]) := by
  induction p with
  | nil => trivial
  | cons a t ih =>
    cases t with
    | nil =>
      exact ⟨ht a rfl, trivial⟩
    | cons b t' =>
      simp only [List.cons_append, TimesOk] at h ⊢
      exact ⟨h.1, ih h.2 (fun last hl => ht last (by simpa [List.getLast?_cons_cons] using hl))⟩

theorem acksSpent_snoc_received (a : Agreed) (p : List Event) (x : Rx) :
    acksSpent a (p ++ [.received x]) = acksSpent a p := by
  unfold acksSpent
  rw [withPrefix_snoc, List.filter_append]
  simp

theorem ackCountOk_snoc_received (a : Agreed) (p : List Event) (x : Rx)
    (h : AckCountOk a p) :
    AckCountOk a (p ++ [.received x]) := by
  rcases h with ⟨h1, h2⟩
  refine ⟨?_, ?_⟩
  · intro n
    by_cases hn : n ≤ p.length
    · rw [List.take_append_of_le_length hn]; exact h1 n
    · have hge : (p ++ [Event.received x]).length ≤ n := by simp; omega
      rw [List.take_of_length_le hge, acksSpent_snoc_received, rxs_snoc_received,
        List.length_append, List.length_singleton]
      have hlen := h1 p.length
      rw [List.take_length] at hlen
      omega
  · intro pe hpe
    rw [withPrefix_snoc, List.mem_append, List.mem_singleton] at hpe
    rcases hpe with hpe | rfl
    · exact h2 pe hpe
    · trivial

theorem validTraceUntimed_snoc_received {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {a : Agreed} {p : List Event} {x : Rx}
    (h : ValidTraceUntimed cfgOf secret net tolPpm a p)
    (hports : ConnectionPortsOk (p ++ [.received x]))
    (hcap : ∀ cap, (cfgOf secret).maxSndWndCap = some cap →
      (sndState a (p ++ [.received x])).maxWnd ≤ cap ∧ cap ≤ 65535 * 2 ^ maxShift)
    (htime : ∀ last, p.getLast? = some last → last.time ≤ x.t)
    (hev : EventOk net (cfgOf secret) a (p, .received x)) :
    ValidTraceUntimed cfgOf secret net tolPpm a (p ++ [.received x]) := by
  rcases h with ⟨_, hm1, hm2, _, hp1, hp2, hTimes, hTsClk, hIsnClk, hAckCnt, hEvs⟩
  refine ⟨hports, hm1, hm2, hcap, hp1, hp2, timesOk_snoc p (.received x) hTimes htime, ?_, ?_,
    ackCountOk_snoc_received a p x hAckCnt, ?_⟩
  · rw [txs_snoc_received]
    intro hag hts
    have := hTsClk hag hts
    have hfn : bytesSent (p ++ [.received x]) = bytesSent p :=
      funext (bytesSent_snoc_received p x)
    rw [hfn]; exact this
  · rw [ourSyns_snoc_received]; exact hIsnClk
  · intro pe hpe
    rw [withPrefix_snoc, List.mem_append, List.mem_singleton] at hpe
    rcases hpe with hpe | rfl
    · exact hEvs pe hpe
    · exact hev

/-! ## `EndpointTraceUntimed` snoc preservation for `.received x m` -/

theorem rx_ne_sent (x : Rx) (m : RecvMore) (s : Tx) (n : SendMore) :
    (Entry.received x m : Entry Message) ≠ .sent s n := by intro h; cases h

theorem rx_ne_rtt (x : Rx) (m : RecvMore) (t r : Nat) :
    (Entry.received x m : Entry Message) ≠ .rtt t r := by intro h; cases h

theorem rx_ne_timer (x : Rx) (m : RecvMore) (t : Nat) :
    (Entry.received x m : Entry Message) ≠ .timerExpired t := by intro h; cases h

theorem rx_ne_wire (x : Rx) (m : RecvMore) (ev : Event) :
    (Entry.received x m : Entry Message) ≠ .wire ev := by intro h; cases h

theorem rx_ne_cong (x : Rx) (m : RecvMore) (t : Nat) (c : CongestionVars) :
    (Entry.received x m : Entry Message) ≠ .congestion t c := by intro h; cases h

theorem rx_ne_report (x : Rx) (m : RecvMore) (t : Nat) (r : Report) :
    (Entry.received x m : Entry Message) ≠ .report t r := by intro h; cases h

theorem rx_ne_icmp (x : Rx) (m : RecvMore) (t : Nat) (ic : IcmpError Message) :
    (Entry.received x m : Entry Message) ≠ .icmp t ic := by intro h; cases h

theorem rx_ne_loss (x : Rx) (m : RecvMore) (t : Nat) (y : UInt32) :
    (Entry.received x m : Entry Message) ≠ .lossDetected t y := by intro h; cases h

theorem rx_ne_user (x : Rx) (m : RecvMore) (t : Nat) (c : UserCall) :
    (Entry.received x m : Entry Message) ≠ .user t c := by intro h; cases h

theorem reactionEnd_snoc_at_end (tr : List (Entry Message)) (e : Entry Message) :
    reactionEnd (tr ++ [e]) tr.length = tr.length + 1 := by
  unfold reactionEnd
  have hdrop : (tr ++ [e]).drop (tr.length + 1) = [] := by
    rw [List.drop_eq_nil_iff]; simp
  simp [hdrop]

/-- A selected challenge consumes one count and a discarded arrival can
leave the count unchanged. -/
theorem challengeCountSince_received_bound {M : Type} {lcfg : LocalConfig} {a : Agreed}
    {tr : List (Entry M)} {start used : Nat} (x : Rx) (m : RecvMore) (sent : Bool)
    (before : used ≤ challengeCountSince lcfg a tr start)
    (answered : sent = true →
      challengeAnswered lcfg a (proj tr) x = true ∧ start ≤ x.t) :
    used + (if sent then 1 else 0) ≤ challengeCountSince lcfg a (tr ++ [.received x m]) start := by
  rw [challengeCountSince_snoc]
  dsimp only
  cases sent
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    exact before.trans (Nat.le_add_right _ _)
  · obtain ⟨yes, timed⟩ := answered rfl
    simp only [yes, timed, decide_true, Bool.and_self, ↓reduceIte]
    exact Nat.add_le_add_right before 1

#print axioms validTraceUntimed_snoc_received
end TcpLayerTopDataRfcRx
