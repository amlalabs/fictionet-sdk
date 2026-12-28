import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Rfc.Loss.Host.EndpointTraceUntimedSnocCwndReduced
import TcpLayer.Lemmas.Data.Rfc.React.Trace.EndpointTraceUntimedSnocNonWireReact
import TcpLayer.Lemmas.Data.Rfc.React.Trace.ReactionEndSnocReactionEqOrEnd
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Data.Tick.Burst.ProjTimeLeOfAll
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.Log.ProbeTimedOut

/-! # A congestion record after the same-ACK receive (`TcpLayerTopDataGeneralGoReactCong`)

`TcpLayerTopDataGeneralGoReact.goStep_slice_react` takes the reaction after
the receive as a `ReactionStep`: from the endpoint rules and no pending
obligations of the log ending in the receive (and any urgent report), the
same for the log with the reaction appended. This module gives that step for
a reaction of one `.congestion` record and an optional `cwndReduced`, from
the record's own justification against the log it follows.

* `noPending_snoc_reaction`, `noPending_append_reactions`: reaction entries
  open no endpoint obligation and close none, so a log without pending
  obligations keeps none.
* `tail_obligations_of_noPending`: the tail premises of
  `endpointTraceUntimed_snoc_nonWireReact` and `_snoc_cwndReduced` on a log
  without pending obligations whose last entry is not a CLOSE by the user
  timeout.
* `congestion_reaction_step`: the `ReactionStep` for
  `[.congestion t c] ++ optCwnd reduced t`.
-/

/-! The parts, each its own module:

- `TcpLayerTopDataGeneralGoReactCongNoPending`: no pending endpoint obligations after reactions, and the congestion burst
- `TcpLayerTopDataGeneralGoReactCongDupQuiet`: a duplicate ACK that starts no fast retransmit, from the code
- `TcpLayerTopDataGeneralGoReactCongFrames`: RowFrame, RoundKeep, SackRoundRead, RoundRepair and ColdFrame
- `TcpLayerTopDataGeneralGoReactCongDupWindow`: the duplicate ACK's frame with the window changed or the same, and the fast round
- `TcpLayerTopDataGeneralGoReactCongSackEntry`: the SACK entry into fast recovery (RFC 6675 section 5)
- `TcpLayerTopDataGeneralGoReactCongAckCong`: the congestion state through the steps of the ACK check
- `TcpLayerTopDataGeneralGoReactCongSameAckCongestion`: same_ack_congestion: the congestion state after the ACK check on the same-ACK slice
- `TcpLayerTopDataGeneralGoReactCongSameAckStep`: the congestion record after the same-ACK receive against the RFC rule
- `TcpLayerTopDataGeneralGoReactCongRecordBounds`: the record's bounds from the actual ACK check
- `TcpLayerTopDataGeneralGoReactCongDupIff`: the duplicate ACK test against the log
- `TcpLayerTopDataGeneralGoReactCongSackEntryStep`: the SACK entry step on the same-ACK slice
-/

/-! # TcpLayerTopDataGeneralGoReactCong: no pending endpoint obligations after reactions, and the congestion burst -/

open Aeneas Aeneas.Std Result

open fictionet_layer_tcp

open TcpProtoSpec TcpProtoSpec.HostForm

open TcpLayerTopDataRfc TcpLayerTopDataRfcReact TcpLayerTopDataRfcReactTrace
  TcpLayerTopDataRfcLossHost

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoReactCong

section NoPending

variable {Message : Type}

/-- An entry of `tr ++ [e]` that is not a reaction is an entry of `tr`. -/
private theorem index_of_nonReaction {tr : List (Entry Message)} {e e0 : Entry Message}
    {i : Nat} (hr : e.isReaction = true) (h : (tr ++ [e])[i]? = some e0)
    (hn : e0.isReaction = false) : i < tr.length ∧ tr[i]? = some e0 :=
  lt_length_of_getElem?_snoc_ne h (fun heq => by rw [heq] at hr; rw [hr] at hn; cases hn)

/-- Appending a reaction entry never ends a reaction burst earlier. -/
private theorem reactionEnd_snoc_reaction_ge {tr : List (Entry Message)} {e : Entry Message}
    {i : Nat} (hi : i < tr.length) (hr : e.isReaction = true) :
    reactionEnd tr i ≤ reactionEnd (tr ++ [e]) i := by
  rcases reactionEnd_snoc_reaction_eq_or_end hi hr with ⟨_, h⟩ | ⟨h1, h2⟩
  · rw [h]
  · omega

/-- A reaction entry opens no endpoint obligation and closes none. -/
theorem noPending_snoc_reaction {cookie : Bool} {cfg : EndpointConfig} {a : Agreed}
    {tr : List (Entry Message)} {reopened : Bool} {e : Entry Message}
    (hnp : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie)) (hr : e.isReaction = true) :
    NoPendingEndpointObligations cfg a (tr ++ [e]) reopened (cookie := cookie) := by
  rcases hnp with ⟨h1, h2, h3, h4, h5, h6, hpr, h7, h8, h9, h10, h11, h12⟩
  have hlen : (tr ++ [e]).length = tr.length + 1 := by simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x m hi hact
    obtain ⟨hlt, hi⟩ := index_of_nonReaction hr hi rfl
    have := h1 i x m hi hact; omega
  · intro i t c hi hc
    obtain ⟨hlt, hi⟩ := index_of_nonReaction hr hi rfl
    have := h2 i t c hi hc; omega
  · intro i x m hi hact
    obtain ⟨hlt, hi⟩ := index_of_nonReaction hr hi rfl
    dsimp only
    rw [take_snoc_of_le (Nat.le_of_lt hlt)]
    intro hest hfin uOff hu hlt_u hup
    obtain ⟨k, t, n, hik, hk, hkv, hn⟩ := h3 i x m hi hact hest hfin uOff hu hlt_u hup
    have hkl : k < tr.length := Nat.lt_of_lt_of_le hk (reactionEnd_le_length tr i hlt)
    exact ⟨k, t, n, hik, Nat.lt_of_lt_of_le hk (reactionEnd_snoc_reaction_ge hlt hr),
      by rw [getElem?_snoc_lt hkl]; exact hkv, hn⟩
  · intro i t ic hi hs hf hrep
    obtain ⟨hlt, hi⟩ := index_of_nonReaction hr hi rfl
    rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hf hrep
    have := h4 i t ic hi hs hf hrep; omega
  · intro i t hi hlive hph
    obtain ⟨hlt, hi⟩ := index_of_nonReaction hr hi rfl
    rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hlive hph ⊢
    obtain ⟨ha, hb⟩ := h5 i t hi hlive hph
    exact ⟨by omega, fun hq => by have := hb hq; omega⟩
  · intro i t hi y hy r2 hr2 hreach hpa
    obtain ⟨hlt, hi⟩ := index_of_nonReaction hr hi rfl
    rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hy hr2 hreach hpa
    have := h6 i t hi y hy r2 hr2 hreach hpa; omega
  · intro i t hi r2 hr2 hreach hpa
    have hlt := hi.expired.elim (fun hi => (index_of_nonReaction hr hi rfl).1)
      fun hi => (index_of_nonReaction hr hi rfl).1
    rw [probeTimedOut_append hlt] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hr2 hpa
    rw [take_snoc_of_le (Nat.succ_le_of_lt hlt)] at hreach
    have := hpr i t hi r2 hr2 hreach hpa; omega
  · intro i t y hi hep
    obtain ⟨hlt, hi⟩ := index_of_nonReaction hr hi rfl
    rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hep ⊢
    obtain ⟨k, t', c, hik, hk, hkv, hc⟩ := h7 i t y hi hep
    have hkl : k < tr.length := Nat.lt_of_lt_of_le hk (reactionEnd_le_length tr i hlt)
    exact ⟨k, t', c, hik, Nat.lt_of_lt_of_le hk (reactionEnd_snoc_reaction_ge hlt hr),
      by rw [getElem?_snoc_lt hkl]; exact hkv, hc⟩
  · intro i x m hi hrep
    obtain ⟨hlt, hi⟩ := index_of_nonReaction hr hi rfl
    rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hrep
    obtain ⟨k, t', c, hik, hk, hkv, hc⟩ := h8 i x m hi hrep
    have hkl : k < tr.length := Nat.lt_of_lt_of_le hk (reactionEnd_le_length tr i hlt)
    exact ⟨k, t', c, hik, Nat.lt_of_lt_of_le hk (reactionEnd_snoc_reaction_ge hlt hr),
      by rw [getElem?_snoc_lt hkl]; exact hkv, hc⟩
  · intro i t y hi
    obtain ⟨hlt, hi⟩ := index_of_nonReaction hr hi rfl
    dsimp only
    rw [take_snoc_of_le (Nat.le_of_lt hlt)]
    intro hcond
    obtain ⟨k, t', c, pc, hik, hk, hkv, hpc, hrest⟩ := h9 i t y hi hcond
    have hkl : k < tr.length := Nat.lt_of_lt_of_le hk (reactionEnd_le_length tr i hlt)
    exact ⟨k, t', c, pc, hik, Nat.lt_of_lt_of_le hk (reactionEnd_snoc_reaction_ge hlt hr),
      by rw [getElem?_snoc_lt hkl]; exact hkv, hpc, hrest⟩
  · intro i j s n x m hij hi hj hck hss honce hy possible
    obtain ⟨hltj, hj⟩ := index_of_nonReaction hr hj rfl
    have hlti : i < tr.length := by omega
    rw [getElem?_snoc_lt hlti] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hss
    rw [take_snoc_of_le (Nat.le_of_lt hltj)] at honce
    rw [take_snoc_of_le (Nat.le_of_lt hltj), take_snoc_of_le (by omega : j + 1 ≤ tr.length)] at hy
    have oldPossible := (rttSamplingPossible_append a tr [e] i j hltj).mp possible
    obtain ⟨k, hik, hk, t, r, hkv⟩ := h10 i j s n x m hij hi hj hck hss honce hy oldPossible
    have hkl : k < tr.length := Nat.lt_of_lt_of_le hk (reactionEnd_le_length tr j hltj)
    exact ⟨k, hik, Nat.lt_of_lt_of_le hk (reactionEnd_snoc_reaction_ge hltj hr), t, r,
      by rw [getElem?_snoc_lt hkl]; exact hkv⟩
  · intro i t hi hexp
    have hlt : i < tr.length := by
      rcases hi with hi | hi
      · exact (index_of_nonReaction hr hi rfl).1
      · exact (index_of_nonReaction hr hi rfl).1
    rw [getElem?_snoc_lt hlt] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hexp
    have := h11 i t hi hexp; omega
  · intro i t hi hexp
    obtain ⟨hlt, hi⟩ := index_of_nonReaction hr hi rfl
    rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hexp
    obtain ⟨k, t', hk, hresp⟩ := h12 i t hi hexp
    have hkl : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
    refine ⟨k, t', by rw [getElem?_snoc_lt hkl]; exact hk, ?_⟩
    rcases hresp with hresp | ⟨j, te, hji, hj, hji', hjk⟩
    · exact Or.inl (by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hkl)]; exact hresp)
    · refine Or.inr ⟨j, te, hji, by rw [getElem?_snoc_lt (by omega)]; exact hj, ?_, ?_⟩
      · rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlt)]; exact hji'
      · rw [inResponse_snoc_of_le tr e j k (Nat.le_of_lt hkl)]; exact hjk

theorem noPending_append_reactions {cookie : Bool} {cfg : EndpointConfig} {a : Agreed}
    {tr : List (Entry Message)} {reopened : Bool} {rs : List (Entry Message)}
    (hnp : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
    (hrs : ∀ e ∈ rs, e.isReaction = true) :
    NoPendingEndpointObligations cfg a (tr ++ rs) reopened (cookie := cookie) := by
  induction rs using List.reverseRecOn with
  | nil => simpa using hnp
  | append_singleton rs e ih =>
    rw [← List.append_assoc]
    exact noPending_snoc_reaction
      (ih (fun e' he' => hrs e' (List.mem_append_left _ he')))
      (hrs e (List.mem_append_right _ (List.mem_singleton_self _)))

/-- The tail premises of `endpointTraceUntimed_snoc_nonWireReact` (with an
entry that is not a report) and `endpointTraceUntimed_snoc_cwndReduced`,
from no pending obligations and a last entry that is not a CLOSE by the user
timeout. -/
theorem tail_obligations_of_noPending {cookie : Bool} {cfg : EndpointConfig} {a : Agreed}
    {tr : List (Entry Message)} {reopened : Bool}
    (hnp : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
    (hlast : ∀ i t, i + 1 = tr.length → tr[i]? ≠ some (.wire (.closed t .timeout))) :
    (∀ i, i + 1 = tr.length →
      (∀ x m, tr[i]? = some (.received x m) → x.d.action = .reset → False) ∧
      (∀ t0 c, tr[i]? = some (.wire (.closed t0 c)) → (c = .finished ∨ c = .timeWaitDone ∨ c = .handOff) → False)) ∧
    (∀ i t0 ic, i + 1 = tr.length → tr[i]? = some (.icmp t0 ic) →
      ic.soft = true → ic.seqInFlight a (proj (tr.take i)) = true →
      reportsOn cfg (tr.take i) = true → False) ∧
    (∀ i t0, i + 1 = tr.length → tr[i]? = some (.timerExpired t0) →
      ∀ y, earliestRtoPosition a (tr.take i) = some y →
      ∀ r2, (thresholds cfg a (tr.take i) y).2 = some r2 →
      r2ReachedAtTimeout a (tr.take i) y t0 r2 = true → probesAnswered a (proj (tr.take i)) = false → False) ∧
    (∀ i t0, i + 1 = tr.length → probeTimedOut a tr i t0 →
      ∀ r2, (windowThresholds cfg (tr.take i)).2 = some r2 →
      windowProbesReached a (tr.take (i + 1)) t0 r2 = true → windowProbesAnswered a (tr.take i) = false → False) ∧
    (∀ i t0, tr[i]? = some (.user t0 .close) →
      connectionLive a (tr.take i) reopened = true →
      (phase a (proj (tr.take i)) = .start ∨ phase a (proj (tr.take i)) = .synSent) →
      i + 1 < tr.length ∧ (0 < queued a (tr.take i) → i + 2 < tr.length)) ∧
    (∀ i t0, (tr[i]? = some (.timerExpired t0) ∨ tr[i]? = some (.probeExpired t0)) →
      userTimeoutExpiredAt a (tr.take i) t0 = true → i + 2 < tr.length) ∧
    (∀ i t0, i + 1 = tr.length → tr[i]? = some (.wire (.closed t0 .timeout)) →
      userTimeoutExpiredAt a (tr.take i) t0 = true → False) := by
  rcases hnp with ⟨h1, h2, _, h4, h5, h6, h7, _, _, _, _, h11, _⟩
  refine ⟨fun i hi => ⟨fun x m hx hact => ?_, fun t c hc hcc => ?_⟩, ?_, ?_, ?_, h5, h11, ?_⟩
  · have := h1 i x m hx hact; omega
  · have := h2 i t c hc hcc; omega
  · intro i t ic hi hx hs hf hrep
    have := h4 i t ic hx hs hf hrep; omega
  · intro i t hi hx y hy r2 hr2 hreach hpa
    have := h6 i t hx y hy r2 hr2 hreach hpa; omega
  · intro i t hi hx r2 hr2 hreach hpa
    have := h7 i t hx r2 hr2 hreach hpa; omega
  · intro i t hi hx _
    exact hlast i t hi hx

end NoPending

section CongestionStep

variable {Message : Type}

/-- Appending `.congestion t c` and then an optional `cwndReduced t` to a log
that meets the endpoint rules and owes nothing pending, given the record's
justification against the log (`CongestionStepOk` and the three
congestion-avoidance and loss-recovery sums of
`endpointTraceUntimed_snoc_nonWireReact`) and, for `cwndReduced`, an open
connection and its cause in the log with the record appended. -/
theorem congestion_burst_ok {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {cfg : EndpointConfig} {a : Agreed}
    {tr : List (Entry Message)} {reopened : Bool} {t : Nat} {c : CongestionVars} {reduced : Bool}
    {offer : Nat → List (Option Bool)} {handed cookie : Bool}
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened offer handed cookie)
    (hnp : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
    (htime : ∀ y ∈ tr, y.time ≤ t)
    (hlast : ∀ i t0, i + 1 = tr.length → tr[i]? ≠ some (.wire (.closed t0 .timeout)))
    (hstep : CongestionStepOk a tr (congestionNow tr) c)
    (hsmss : c.smss ≤ smssCap (cfgOf secret) net a tr ∧
      ∀ pc, congestionNow tr = some pc → c.smss ≤ pc.smss ∨ pathConfirmedSinceRecord tr = true)
    (hca : ∀ i j s n x m, i < j → j < tr.length → tr[i]? = some (.sent s n) →
      tr[j]? = some (.received x m) →
      reactionEnd tr j = tr.length →
      streamSend a (proj (tr.take i)) s.seg = true →
      (∃ y, occupies s.seg y = true ∧ (∀ k, i < k → k ≤ j → outstanding (sndState a (proj (tr.take k))) y = true) ∧
        lt32 y (sndState a (proj (tr.take (j + 1)))).una = true) →
      (((List.range (tr.length + 1)).filter (fun k => decide (i < k ∧ k ≤ tr.length))).map fun k =>
        match (tr ++ [Entry.congestion t c])[k]?,
            congestionNow ((tr ++ [Entry.congestion t c]).take k) with
        | some (Entry.congestion _ c0), some pc =>
          if cubicOn ((tr ++ [Entry.congestion t c]).take k) = false ∧ pc.ssthresh < pc.cwnd ∧
              caGrowth a ((tr ++ [Entry.congestion t c]).take k) = true then c0.cwnd - pc.cwnd
          else 0
        | _, _ => 0).sum ≤ maxSmssInRange (tr ++ [Entry.congestion t c]) i tr.length)
    (hlrec4 : ∀ i x m, i < tr.length → tr[i]? = some (.received x m) →
      repairs a (tr.take i) x = true →
      reactionEnd tr i < tr.length →
      cubicOn tr = false →
      (∀ j, i < j → j < tr.length → ∀ e', tr[j]? = some e' →
        (match e' with | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False | _ => True)) →
      ∀ pc, congestionNow tr = some pc → c.cwnd ≤ pc.cwnd + c.smss)
    (hlrec5 : ∀ i j s n x m, i < tr.length → tr[i]? = some (.received x m) →
      repairs a (tr.take i) x = true →
      ∀ i', i < i' → i' < j → j < tr.length → tr[i']? = some (.sent s n) →
      streamSend a (proj (tr.take i')) s.seg = true →
      ∀ x' m', tr[j]? = some (.received x' m') →
      reactionEnd tr j = tr.length →
      (∃ y, occupies s.seg y = true ∧ (∀ k, i' < k → k ≤ j → outstanding (sndState a (proj (tr.take k))) y = true) ∧
        lt32 y (sndState a (proj (tr.take (j + 1)))).una = true) →
      (∀ k, i < k → k < tr.length → ∀ e', tr[k]? = some e' →
        (match e' with
         | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
         | .congestion _ c' =>
             reactionEnd tr i ≤ k →
             ∀ pc', congestionNow (tr.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
         | _ => True)) →
      (((List.range (tr.length + 1)).filter (fun k => decide (i' < k ∧ k ≤ tr.length))).map fun k =>
        match (tr ++ [Entry.congestion t c])[k]?,
            congestionNow ((tr ++ [Entry.congestion t c]).take k) with
        | some (Entry.congestion _ c0), some pc =>
          if cubicOn ((tr ++ [Entry.congestion t c]).take k) = false then c0.cwnd - pc.cwnd else 0
        | _, _ => 0).sum ≤ maxSmssInRange (tr ++ [Entry.congestion t c]) i' tr.length)
    (hcwr : reduced = true →
      ended (proj tr) = false ∧ awaitingRstClose (proj tr) = false ∧
      pendingAbort a (proj tr) = false ∧
      (lastAck a (proj tr) = true → ourFinAcked a (proj tr) = false) ∧
      (timeWait a (proj tr) = false ∨ ∃ p x, proj tr = p ++ [.received x] ∧ t = x.t) ∧
      let tr1 := tr ++ [Entry.congestion t c]
      ∃ j < tr1.length,
        (∀ k, j < k → k < tr1.length → ∀ t', tr1[k]? ≠ some (.wire (.cwndReduced t'))) ∧
        ((∃ t' c pc, tr1[j]? = some (.congestion t' c) ∧ congestionNow (tr1.take j) = some pc ∧
            c.cwnd < pc.cwnd ∧ isRecoveryDeflation a (tr1.take j) = false) ∨
         (∃ t', tr1[j]? = some (.timerExpired t')) ∨
         (∃ t' y, tr1[j]? = some (.lossDetected t' y)) ∨
         (∃ x m, tr1[j]? = some (.received x m) ∧
            x.d.action = .process ∧ x.seg.header.flags.ece = true ∧
            ecnMayMark (proj (tr1.take j)) = true ∧
            reducedThisWindow a (tr1.take j) = false))) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a
        (tr ++ (Entry.congestion t c :: TcpLayerTopDataProcBurst.optCwnd reduced t)) reopened offer handed cookie ∧
      NoPendingEndpointObligations cfg a
        (tr ++ (Entry.congestion t c :: TcpLayerTopDataProcBurst.optCwnd reduced t)) reopened (cookie := cookie) := by
  have htail := tail_obligations_of_noPending hnp hlast
  have htr1 : EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [Entry.congestion t c])
      reopened offer handed cookie :=
    endpointTraceUntimed_snoc_nonWireReact (e := Entry.congestion t c)
      (Or.inr (Or.inl ⟨t, c, rfl⟩)) htr (by simpa [Entry.time] using htime)
      (fun i hi => ⟨fun x0 m0 h hr => False.elim ((htail.1 i hi).1 x0 m0 h hr),
                    fun t0 c0 h hc => False.elim ((htail.1 i hi).2 t0 c0 h hc)⟩)
      (fun i t0 ic hi h h1 h2 h3 => False.elim (htail.2.1 i t0 ic hi h h1 h2 h3))
      htail.2.2.1 htail.2.2.2.1 htail.2.2.2.2.1 htail.2.2.2.2.2.1
      (fun i t0 hi h hexp => False.elim (htail.2.2.2.2.2.2 i t0 hi h hexp))
      (fun _ _ h => by cases h)
      (fun t0 c0 hc0 => by obtain ⟨rfl, rfl⟩ := Entry.congestion.inj hc0; exact ⟨hstep, hsmss⟩)
      (fun t0 c0 hc0 => by obtain ⟨rfl, rfl⟩ := Entry.congestion.inj hc0; exact hca)
      (fun t0 c0 hc0 => by obtain ⟨rfl, rfl⟩ := Entry.congestion.inj hc0; exact hlrec4)
      (fun t0 c0 hc0 => by obtain ⟨rfl, rfl⟩ := Entry.congestion.inj hc0; exact hlrec5)
      (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h)
  have hnp1 : NoPendingEndpointObligations cfg a (tr ++ [Entry.congestion t c]) reopened cookie :=
    noPending_snoc_reaction hnp rfl
  have hproj1 : proj (tr ++ [Entry.congestion t c]) = proj tr := proj_snoc_none tr _ rfl
  have htime1 : ∀ y ∈ tr ++ [Entry.congestion t c], y.time ≤ t := by
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact htime y hy
    · rw [List.mem_singleton] at hy; rw [hy]; exact Nat.le_refl _
  cases reduced with
  | false =>
    simpa [TcpLayerTopDataProcBurst.optCwnd] using And.intro htr1 hnp1
  | true =>
    obtain ⟨hend, hrst, hab, hla, htw, hcause⟩ := hcwr rfl
    have hlast1 : ∀ i t0, i + 1 = (tr ++ [Entry.congestion t c]).length →
        (tr ++ [Entry.congestion t c])[i]? ≠ some (.wire (.closed t0 .timeout)) := by
      intro i t0 hi h
      have hi' : i = tr.length := by simp at hi; omega
      subst hi'
      simp at h
    have htail1 := tail_obligations_of_noPending hnp1 hlast1
    have hev : EventOk net (cfgOf secret) a (proj (tr ++ [Entry.congestion t c]), .cwndReduced t) := by
      rw [hproj1]
      rcases htw with htw | ⟨p, x, hp, rfl⟩
      · exact TcpLayerTopDataTickBurst.eventOk_cwndReduced_of_open htr.2.2.2.2.1 hend hrst hab
          hla htw
      · have hvu := htr.2.2.2.2.1
        rw [hp] at hvu hend hrst hab hla ⊢
        exact TcpLayerTopDataTickBurst.eventOk_cwndReduced_of_rx hvu hend hrst hab hla
    have htr2 := endpointTraceUntimed_snoc_cwndReduced (t := t) htr1 htime1
      (TcpLayerTopDataTickBurst.proj_time_le_of_all htime1) hev
      htail1.1 htail1.2.1 htail1.2.2.1 htail1.2.2.2.1 htail1.2.2.2.2.1 htail1.2.2.2.2.2.1
      htail1.2.2.2.2.2.2 hcause
    have hnp2 := noPending_snoc_reaction (e := Entry.wire (.cwndReduced t)) hnp1 rfl
    simp only [TcpLayerTopDataProcBurst.optCwnd_true]
    rw [show tr ++ [Entry.congestion t c, Entry.wire (.cwndReduced t)] =
      (tr ++ [Entry.congestion t c]) ++ [Entry.wire (.cwndReduced t)] by simp]
    exact ⟨htr2, (by exact_flag hnp2)⟩

end CongestionStep

#print axioms noPending_append_reactions

#print axioms tail_obligations_of_noPending

#print axioms congestion_burst_ok

end TcpLayerTopDataGeneralGoReactCong
