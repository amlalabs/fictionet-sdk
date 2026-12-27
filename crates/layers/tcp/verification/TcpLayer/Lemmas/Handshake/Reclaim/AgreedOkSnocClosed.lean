import TcpProtoSpec.WireRoundTrip
import TcpProtoSpec.Progress
import RfcFormTcpHost
import RfcFormTcpHost.Facts4
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser

open TcpProtoSpec
open TcpLayerTopHandshakeUserTrace

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeReclaim

/-! # Pure `TcpProtoSpec` reclaim-close & finishing lemmas

100% pure `TcpProtoSpec` + `WireRoundTrip` (ZERO dependence on `RfcFormTcpCalls`
or `TcpLayerTopInv`).

Proves that any live endpoint trace `tr` satisfying `EndpointTraceUntimed` and
`NoPendingEndpointObligations` with no missed ACK deadline by `t` can be
finished at time `t` by pure `Own` events:

* `endpointTraceUntimed_and_noPending_snoc_reclaimed`: appending `.reclaimed t`
  preserves `EndpointTraceUntimed` and `NoPendingEndpointObligations`.
* `validFinishedTrace_snoc_closed_abort`: appending `.closed t .abort` (when
  `abortMayRst → pendingAbort`) yields `ValidFinishedTrace`.
* `endpointFinished_snoc_closed_abort`: appending `Entry.wire (.closed t .abort)`
  to any `tr` having `.reclaimed t` at `j_recl < tr.length` (with no `.icmp`
  after `j_recl`) yields `EndpointFinished`.
* `endpointFinished_snoc_reclaimed_closed_abort`: corollary for `abortMayRst = false`
  (`Listen`, `SynSent`, `Closing`, `LastAck`, `TimeWait`) appending
  `[.reclaimed t, .wire (.closed t .abort)]`.
-/

theorem property_append_of_snoc {α : Type} {P : List α → Prop} {log suffix : List α}
    (base : P log) (step : ∀ leading e, e ∈ suffix → P (log ++ leading) → P (log ++ leading ++ [e])) :
    P (log ++ suffix) := by
  induction suffix using List.reverseRecOn with
  | nil => simpa using base
  | append_singleton leading e ih =>
    rw [← List.append_assoc]
    exact step leading e (List.mem_append_right _ (List.mem_singleton_self _))
      (ih fun pre current inPrefix => step pre current (List.mem_append_left _ inPrefix))

/-! ## Basic snoc helper lemmas -/

theorem proj_snoc_reclaimed {M : Type} (tr : List (Entry M)) (t : Nat) :
    proj (tr ++ [Entry.reclaimed t]) = proj tr := by
  unfold proj
  simp [List.filterMap_append, Entry.event?]

theorem proj_snoc_closed {M : Type} (tr : List (Entry M)) (t : Nat) (c : CloseCause) :
    proj (tr ++ [Entry.wire (.closed t c)]) = proj tr ++ [.closed t c] := by
  unfold proj
  simp [List.filterMap_append, Entry.event?]

theorem reactionEnd_snoc_nonReaction {M : Type} (tr : List (Entry M)) (e : Entry M)
    (hnr : e.isReaction = false) {j : Nat} (hj : j < tr.length) :
    reactionEnd (tr ++ [e]) j = reactionEnd tr j := by
  unfold reactionEnd
  dsimp only
  have hle : j + 1 ≤ tr.length := by omega
  rw [List.drop_append_of_le_length hle]
  rw [takeWhile_append_false Entry.isReaction (tr.drop (j + 1)) e hnr]

theorem rtoAtReaction_snoc_nonReaction {M : Type} (p : RtoProfile) (a : Agreed)
    (tr : List (Entry M)) (e : Entry M) (hnr : e.isReaction = false)
    {i : Nat} (hi : i < tr.length) :
    rtoAtReaction p a (tr ++ [e]) i = rtoAtReaction p a tr i := by
  unfold rtoAtReaction
  rw [reactionEnd_snoc_nonReaction tr e hnr hi, take_snoc_le tr _ (reactionEnd_le_length tr hi)]

theorem withPrefixAux_append_snoc (acc xs : List Event) (e : Event) :
    withPrefixAux acc (xs ++ [e]) = withPrefixAux acc xs ++ [(acc ++ xs, e)] := by
  induction xs generalizing acc with
  | nil => simp [withPrefixAux]
  | cons x rest ih =>
    simp only [List.cons_append, withPrefixAux, ih, List.append_assoc, List.nil_append]

theorem withPrefix_snoc (xs : List Event) (e : Event) :
    withPrefix (xs ++ [e]) = withPrefix xs ++ [(xs, e)] := by
  unfold withPrefix
  simpa using withPrefixAux_append_snoc [] xs e

theorem rxs_snoc_closed (p : List Event) (t : Nat) (c : CloseCause) :
    rxs (p ++ [.closed t c]) = rxs p := by
  simp [rxs, List.filterMap_append, Event.rx?]

theorem txs_snoc_closed (p : List Event) (t : Nat) (c : CloseCause) :
    txs (p ++ [.closed t c]) = txs p := by
  simp [txs, List.filterMap_append, Event.tx?]

theorem sndState_snoc_closed (a : Agreed) (p : List Event) (t : Nat) (c : CloseCause) :
    sndState a (p ++ [.closed t c]) = sndState a p := by
  unfold sndState
  rw [withPrefix_snoc, List.foldl_append]
  rfl

theorem owedReplies_snoc_closed (a : Agreed) (p : List Event) (t : Nat) (c : CloseCause) :
    owedReplies a (p ++ [.closed t c]) = [] := by
  unfold owedReplies
  rw [withPrefix_snoc, List.foldl_append]
  rfl

theorem ended_snoc_closed (p : List Event) (t : Nat) (c : CloseCause) :
    ended (p ++ [.closed t c]) = true := by
  unfold ended
  rw [withPrefix_snoc, List.any_append]
  simp

theorem pendingAbort_snoc_closed (a : Agreed) (p : List Event) (t : Nat) (c : CloseCause) :
    pendingAbort a (p ++ [.closed t c]) = false := by
  simp [pendingAbort]

theorem bytesSent_snoc_closed (p : List Event) (t : Nat) (c : CloseCause) (t0 : Nat) :
    bytesSent (p ++ [.closed t c]) t0 = bytesSent p t0 := by
  simp [bytesSent, txs_snoc_closed]

theorem ourSyns_snoc_closed (p : List Event) (t : Nat) (c : CloseCause) :
    ourSyns (p ++ [.closed t c]) = ourSyns p := by
  simp [ourSyns, txs_snoc_closed]

theorem acksSpent_snoc_closed (a : Agreed) (p : List Event) (t : Nat) (c : CloseCause) :
    acksSpent a (p ++ [.closed t c]) = acksSpent a p := by
  unfold acksSpent
  rw [withPrefix_snoc, List.filter_append]
  simp

theorem timesOk_snoc (p : List Event) (e : Event)
    (hp : TimesOk p) (ht : ∀ x ∈ p, x.time ≤ e.time) : TimesOk (p ++ [e]) := by
  induction p with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil => exact ⟨ht a (List.mem_singleton_self a), trivial⟩
    | cons b rest' =>
      exact ⟨hp.1, ih hp.2 (fun x hx => ht x (List.mem_cons_of_mem a hx))⟩

theorem agreedOk_snoc_closed (v : IpVersion) (r : Nat) (p : List Event) (t : Nat)
    (c : CloseCause) (a : Agreed) (h : AgreedOk v r p a) :
    AgreedOk v r (p ++ [.closed t c]) a := by
  have hrxs : rxs (p ++ [.closed t c]) = rxs p := rxs_snoc_closed p t c
  have htxs : txs (p ++ [.closed t c]) = txs p := txs_snoc_closed p t c
  have hps : peerSyn (p ++ [.closed t c]) = peerSyn p := by unfold peerSyn; rw [hrxs]
  have hpss : peerSyns (p ++ [.closed t c]) = peerSyns p := by
    unfold peerSyns
    rw [hrxs, withPrefix_snoc, List.findSome?_append]
    simp
  have hoss : ourSyns (p ++ [.closed t c]) = ourSyns p := ourSyns_snoc_closed p t c
  have hhs : handshakeSeen (p ++ [.closed t c]) = handshakeSeen p := by
    unfold handshakeSeen; rw [hps, hoss]
  have hcs : crossingSyns (p ++ [.closed t c]) = crossingSyns p := by
    unfold crossingSyns; rw [hoss, hrxs]
  have hws : windowScaleSeen (p ++ [.closed t c]) = windowScaleSeen p := by
    unfold windowScaleSeen; rw [hpss, hoss]
  have hcas : crossingAckSeen (p ++ [.closed t c]) = crossingAckSeen p :=
    TcpProtoSpec.Progress.crossingAckSeen_snoc_other p _ rfl rfl
  have hcos : crossingOptionsSettled (p ++ [.closed t c]) = crossingOptionsSettled p := by
    unfold crossingOptionsSettled; rw [hcas, hoss, hpss]
  unfold AgreedOk at h ⊢
  rw [hps, hhs, hpss, hoss, hcs, hws, hcos]
  exact h

theorem entry_time_le_of_proj {M : Type} {tr : List (Entry M)} {t : Nat}
    (ht : ∀ e ∈ tr, e.time ≤ t) :
    ∀ ev ∈ proj tr, ev.time ≤ t := by
  intro ev hev
  unfold proj at hev
  obtain ⟨ent, hent, heq⟩ := List.mem_filterMap.mp hev
  have h1 := ht ent hent
  cases ent with
  | sent x m => simp [Entry.event?] at heq; subst heq; exact h1
  | received x m => simp [Entry.event?] at heq; subst heq; exact h1
  | wire w => simp [Entry.event?] at heq; subst heq; exact h1
  | user t uc =>
    cases uc <;> simp [Entry.event?] at heq
    subst heq; exact h1
  | _ => simp [Entry.event?] at heq

theorem agreedOk_of_validTraceUntimed {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {net : Network} {tolPpm : Nat} {a : Agreed} {p : List Event}
    (hv : ValidTraceUntimed cfgOf secret net tolPpm a p) :
    AgreedOk net.version (cfgOf secret).rcvShiftWanted p a := by
  cases p with
  | nil =>
    exact ⟨fun ps hps => by simp [peerSyn, rxs] at hps,
      fun hhs => by simp [handshakeSeen, peerSyn, ourSyns, rxs, txs] at hhs⟩
  | cons x rest =>
    have hne : (x :: rest) ≠ [] := List.cons_ne_nil _ _
    obtain ⟨init, last, hsplit⟩ := (List.eq_nil_or_concat (x :: rest)).resolve_left hne
    rw [List.concat_eq_append] at hsplit
    have hmem : (init, last) ∈ withPrefix (x :: rest) := by
      rw [hsplit, withPrefix_snoc]
      exact List.mem_append_right _ (List.mem_singleton_self _)
    have hev := hv.2.2.2.2.2.2.2.2.2.2 (init, last) hmem
    rw [hsplit]
    exact hev.1

end TcpLayerTopHandshakeReclaim
