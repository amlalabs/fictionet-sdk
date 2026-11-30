import TcpLayerTopDataGeneralGoReact
import TcpLayerTopRowSackNative
import TcpLayerTopRowRecovery
import TcpLayerCubic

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
theorem noPending_snoc_reaction {cfg : EndpointConfig} {a : Agreed}
    {tr : List (Entry Message)} {reopened : Bool} {e : Entry Message}
    (hnp : NoPendingEndpointObligations cfg a tr reopened) (hr : e.isReaction = true) :
    NoPendingEndpointObligations cfg a (tr ++ [e]) reopened := by
  rcases hnp with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  have hlen : (tr ++ [e]).length = tr.length + 1 := by simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · intro i j s n x m hij hi hj hss honce hy possible
    obtain ⟨hltj, hj⟩ := index_of_nonReaction hr hj rfl
    have hlti : i < tr.length := by omega
    rw [getElem?_snoc_lt hlti] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hss
    rw [take_snoc_of_le (Nat.le_of_lt hltj)] at honce
    rw [take_snoc_of_le (Nat.le_of_lt hltj), take_snoc_of_le (by omega : j + 1 ≤ tr.length)] at hy
    have oldPossible := (rttSamplingPossible_append a tr [e] i j hltj).mp possible
    obtain ⟨k, hik, hk, t, r, hkv⟩ := h10 i j s n x m hij hi hj hss honce hy oldPossible
    have hkl : k < tr.length := Nat.lt_of_lt_of_le hk (reactionEnd_le_length tr j hltj)
    exact ⟨k, hik, Nat.lt_of_lt_of_le hk (reactionEnd_snoc_reaction_ge hltj hr), t, r,
      by rw [getElem?_snoc_lt hkl]; exact hkv⟩
  · intro i t hi hexp
    obtain ⟨hlt, hi⟩ := index_of_nonReaction hr hi rfl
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

theorem noPending_append_reactions {cfg : EndpointConfig} {a : Agreed}
    {tr : List (Entry Message)} {reopened : Bool} {rs : List (Entry Message)}
    (hnp : NoPendingEndpointObligations cfg a tr reopened)
    (hrs : ∀ e ∈ rs, e.isReaction = true) :
    NoPendingEndpointObligations cfg a (tr ++ rs) reopened := by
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
theorem tail_obligations_of_noPending {cfg : EndpointConfig} {a : Agreed}
    {tr : List (Entry Message)} {reopened : Bool}
    (hnp : NoPendingEndpointObligations cfg a tr reopened)
    (hlast : ∀ i t, i + 1 = tr.length → tr[i]? ≠ some (.wire (.closed t .timeout))) :
    (∀ i, i + 1 = tr.length →
      (∀ x m, tr[i]? = some (.received x m) → x.d.action = .reset → False) ∧
      (∀ t0 c, tr[i]? = some (.wire (.closed t0 c)) → (c = .finished ∨ c = .timeWaitDone) → False)) ∧
    (∀ i t0 ic, i + 1 = tr.length → tr[i]? = some (.icmp t0 ic) →
      ic.soft = true → ic.seqInFlight a (proj (tr.take i)) = true →
      reportsOn cfg (tr.take i) = true → False) ∧
    (∀ i t0, i + 1 = tr.length → tr[i]? = some (.timerExpired t0) →
      ∀ y, earliestRtoPosition a (tr.take i) = some y →
      ∀ r2, (thresholds cfg a (tr.take i) y).2 = some r2 →
      r2ReachedAtTimeout a (tr.take i) y t0 r2 = true → probesAnswered a (proj (tr.take i)) = false → False) ∧
    (∀ i t0, tr[i]? = some (.user t0 .close) →
      connectionLive a (tr.take i) reopened = true →
      (phase a (proj (tr.take i)) = .start ∨ phase a (proj (tr.take i)) = .synSent) →
      i + 1 < tr.length ∧ (0 < queued a (tr.take i) → i + 2 < tr.length)) ∧
    (∀ i t0, tr[i]? = some (.timerExpired t0) →
      userTimeoutExpiredAt a (tr.take i) t0 = true → i + 2 < tr.length) ∧
    (∀ i t0, i + 1 = tr.length → tr[i]? = some (.wire (.closed t0 .timeout)) →
      userTimeoutExpiredAt a (tr.take i) t0 = true → False) := by
  rcases hnp with ⟨h1, h2, _, h4, h5, h6, _, _, _, _, h11, _⟩
  refine ⟨fun i hi => ⟨fun x m hx hact => ?_, fun t c hc hcc => ?_⟩, ?_, ?_, h5, h11, ?_⟩
  · have := h1 i x m hx hact; omega
  · have := h2 i t c hc hcc; omega
  · intro i t ic hi hx hs hf hrep
    have := h4 i t ic hx hs hf hrep; omega
  · intro i t hi hx y hy r2 hr2 hreach hpa
    have := h6 i t hx y hy r2 hr2 hreach hpa; omega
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
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hnp : NoPendingEndpointObligations cfg a tr reopened)
    (htime : ∀ y ∈ tr, y.time ≤ t)
    (hlast : ∀ i t0, i + 1 = tr.length → tr[i]? ≠ some (.wire (.closed t0 .timeout)))
    (hstep : CongestionStepOk a tr (congestionNow tr) c)
    (hsmss : c.smss ≤ smssCap (cfgOf secret) net a tr ∧
      ∀ pc, congestionNow tr = some pc → c.smss ≤ pc.smss ∨ pathConfirmedSinceRecord tr = true)
    (hca : ∀ i j s n x m, i < j → j < tr.length → tr[i]? = some (.sent s n) →
      tr[j]? = some (.received x m) →
      reactionEnd tr j = tr.length →
      streamSend a (proj (tr.take i)) s.seg = true →
      (∃ y, occupies s.seg y = true ∧ outstanding (sndState a (proj (tr.take j))) y = true ∧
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
      (∃ y, occupies s.seg y = true ∧ outstanding (sndState a (proj (tr.take j))) y = true ∧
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
      pendingAbort a (proj tr) = false ∧ lastAck a (proj tr) = false ∧
      timeWait a (proj tr) = false ∧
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
        (tr ++ (Entry.congestion t c :: TcpLayerTopDataProcBurst.optCwnd reduced t)) reopened ∧
      NoPendingEndpointObligations cfg a
        (tr ++ (Entry.congestion t c :: TcpLayerTopDataProcBurst.optCwnd reduced t)) reopened := by
  have htail := tail_obligations_of_noPending hnp hlast
  have htr1 : EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [Entry.congestion t c])
      reopened :=
    endpointTraceUntimed_snoc_nonWireReact (e := Entry.congestion t c)
      (Or.inr (Or.inl ⟨t, c, rfl⟩)) htr (by simpa [Entry.time] using htime)
      (fun i hi => ⟨fun x0 m0 h hr => False.elim ((htail.1 i hi).1 x0 m0 h hr),
                    fun t0 c0 h hc => False.elim ((htail.1 i hi).2 t0 c0 h hc)⟩)
      (fun i t0 ic hi h h1 h2 h3 => False.elim (htail.2.1 i t0 ic hi h h1 h2 h3))
      htail.2.2.1 htail.2.2.2.1 htail.2.2.2.2.1
      (fun i t0 hi h hexp => False.elim (htail.2.2.2.2.2 i t0 hi h hexp))
      (fun _ _ h => by cases h)
      (fun t0 c0 hc0 => by obtain ⟨rfl, rfl⟩ := Entry.congestion.inj hc0; exact ⟨hstep, hsmss⟩)
      (fun t0 c0 hc0 => by obtain ⟨rfl, rfl⟩ := Entry.congestion.inj hc0; exact hca)
      (fun t0 c0 hc0 => by obtain ⟨rfl, rfl⟩ := Entry.congestion.inj hc0; exact hlrec4)
      (fun t0 c0 hc0 => by obtain ⟨rfl, rfl⟩ := Entry.congestion.inj hc0; exact hlrec5)
      (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h)
  have hnp1 : NoPendingEndpointObligations cfg a (tr ++ [Entry.congestion t c]) reopened :=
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
      exact TcpLayerTopDataTickBurst.eventOk_cwndReduced_of_open htr.2.2.2.2.1 hend hrst hab
        (fun h => by rw [hla] at h; cases h) htw
    have htr2 := endpointTraceUntimed_snoc_cwndReduced (t := t) htr1 htime1
      (TcpLayerTopDataTickBurst.proj_time_le_of_all htime1) hev
      htail1.1 htail1.2.1 htail1.2.2.1 htail1.2.2.2.1 htail1.2.2.2.2.1 htail1.2.2.2.2.2 hcause
    have hnp2 := noPending_snoc_reaction (e := Entry.wire (.cwndReduced t)) hnp1 rfl
    simp only [TcpLayerTopDataProcBurst.optCwnd_true]
    rw [show tr ++ [Entry.congestion t c, Entry.wire (.cwndReduced t)] =
      (tr ++ [Entry.congestion t c]) ++ [Entry.wire (.cwndReduced t)] by simp]
    exact ⟨htr2, hnp2⟩

end CongestionStep

/-! ## A duplicate ACK that starts no fast retransmit, from the code -/

section DuplicateQuiet

open TcpLayerArrive (bind_ok_inv ok_inj)

/-- A duplicate ACK that starts no fast retransmit: the duplicate count goes
up by one (saturating), cwnd grows by at most one SMSS in fast recovery and
not at all outside it, and nothing else in the congestion state changes. -/
def DupQuiet (od nw : congestion.Congestion) : Prop :=
  nw = { od with cwnd := nw.cwnd, duplicate_acks := nw.duplicate_acks } ∧
  nw.duplicate_acks.val = min (2 ^ 64 - 1) (od.duplicate_acks.val + 1) ∧
  nw.cwnd.val ≤ od.cwnd.val + od.mss.val ∧
  (od.recovery ≠ .Fast → nw.cwnd = od.cwnd) ∧
  nw.cwnd.val ≤ max od.cwnd.val 1073725440

private theorem sat_add_val' {a b c : U64}
    (h : lift (core.num.U64.saturating_add a b) = ok c) :
    c.val = min (UScalar.max .U64) (a.val + b.val) := by
  have heq := ok_inj h
  rw [← heq, core.num.U64.saturating_add_val_eq]

private theorem sat_one_val (a : U64) :
    (core.num.U64.saturating_add a 1#u64).val = min (2 ^ 64 - 1) (a.val + 1) := by
  have hm : UScalar.max UScalarTy.U64 = 2 ^ 64 - 1 := by
    rw [UScalar.max_def]; simp [UScalarTy.numBits]
  rw [core.num.U64.saturating_add_val_eq, hm]
  rfl

private theorem largest_window_val {lw : U64} (h : congestion.LARGEST_WINDOW = ok lw) :
    lw.val = 1073725440 := by
  obtain ⟨w, hw, hwv⟩ := TcpLayerTopDataCong.largest_window_spec
  rw [hw] at h
  rw [← ok_inj h]; exact hwv

/-- The fast-recovery raise `min (cwnd + SMSS) LARGEST_WINDOW` (`congestion.rs`) never ends
below the old cwnd capped at LARGEST_WINDOW. -/
private theorem dup_raise_floor {cw ms i1 lw i3 : U64}
    (hi1 : lift (core.num.U64.saturating_add cw ms) = ok i1)
    (hlw : congestion.LARGEST_WINDOW = ok lw) (hi3 : seq.min64 i1 lw = ok i3) :
    min cw.val 1073725440 ≤ i3.val := by
  have hlw0 : congestion.LARGEST_WINDOW = ok 1073725440#u64 := by
    unfold congestion.LARGEST_WINDOW; rfl
  rw [hlw0] at hlw
  have hlwv : lw.val = 1073725440 := by rw [← ok_inj hlw]; rfl
  have h1 := sat_add_val' hi1
  have h3 := TcpLayerCongestion.min64_val hi3
  have hcw : cw.val ≤ UScalar.max .U64 := by scalar_tac
  rw [h3, h1, hlwv]
  omega

/-- Reno's `duplicate_ack` when it answers no fast retransmit; cwnd does not fall below the old
cwnd capped at LARGEST_WINDOW. -/
theorem duplicate_ack_quiet {c c' : congestion.Congestion} {flight una next : U64}
    {res : conn.Resend}
    (h : congestion.duplicate_ack c flight una next = ok (c', res))
    (hres : res ≠ .First) : DupQuiet c c' ∧ min c.cwnd.val 1073725440 ≤ c'.cwnd.val := by
  rcases c with ⟨cw, ss, ms, dup, rec, re, rcv, rep⟩
  unfold congestion.duplicate_ack at h
  obtain ⟨i, hi, h⟩ := bind_ok_inv h
  have hiv : i = core.num.U64.saturating_add dup 1#u64 := (ok_inj hi).symm
  subst hiv
  cases rec with
  | Fast =>
    simp only [bind_ok, ↓reduceIte] at h
    obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
    obtain ⟨lw, hlw, h⟩ := bind_ok_inv h
    obtain ⟨i3, hi3, h⟩ := bind_ok_inv h
    obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj h)
    have := sat_add_val' hi1
    have := TcpLayerCongestion.min64_val hi3
    have := largest_window_val hlw
    exact ⟨⟨rfl, sat_one_val dup, by show i3.val ≤ cw.val + ms.val; omega, fun hn => absurd rfl hn,
      by show i3.val ≤ max cw.val 1073725440; omega⟩, dup_raise_floor hi1 hlw hi3⟩
  | None | Timeout =>
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · obtain ⟨b1, hb1, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj h)
        exact absurd rfl hres
      · obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj h)
        exact ⟨⟨rfl, sat_one_val dup, Nat.le_add_right _ _, fun _ => rfl, Nat.le_max_left _ _⟩,
          Nat.min_le_left _ _⟩
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj h)
      exact ⟨⟨rfl, sat_one_val dup, Nat.le_add_right _ _, fun _ => rfl, Nat.le_max_left _ _⟩,
        Nat.min_le_left _ _⟩

/-- CUBIC's `cubic_duplicate_ack` when it answers no fast retransmit; the
CUBIC state is kept. -/
theorem cubic_duplicate_ack_quiet {c c' : congestion.Congestion} {cb cb' : congestion.Cubic}
    {flight una next : U64} {res : conn.Resend}
    (h : congestion.cubic_duplicate_ack c cb flight una next = ok (c', cb', res))
    (hres : res ≠ .First) : DupQuiet c c' ∧ cb' = cb ∧ min c.cwnd.val 1073725440 ≤ c'.cwnd.val := by
  rcases c with ⟨cw, ss, ms, dup, rec, re, rcv, rep⟩
  unfold congestion.cubic_duplicate_ack at h
  obtain ⟨i, hi, h⟩ := bind_ok_inv h
  have hiv : i = core.num.U64.saturating_add dup 1#u64 := (ok_inj hi).symm
  subst hiv
  cases rec with
  | Fast =>
    simp only [bind_ok, ↓reduceIte] at h
    obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
    obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
    obtain ⟨i3, hi3, h⟩ := bind_ok_inv h
    obtain ⟨rfl, h2⟩ := Prod.mk.inj (ok_inj h)
    obtain ⟨rfl, -⟩ := Prod.mk.inj h2
    have h1v := sat_add_val' hi1
    have h3v := TcpLayerCongestion.min64_val hi3
    have h2v := largest_window_val hi2
    exact ⟨⟨rfl, sat_one_val dup, by show i3.val ≤ cw.val + ms.val; omega, fun hn => absurd rfl hn,
      by show i3.val ≤ max cw.val 1073725440; omega⟩, rfl, dup_raise_floor hi1 hi2 hi3⟩
  | None | Timeout =>
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · obtain ⟨b1, hb1, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨-, h2⟩ := Prod.mk.inj (ok_inj h)
        obtain ⟨-, rfl⟩ := Prod.mk.inj h2
        exact absurd rfl hres
      · obtain ⟨rfl, h2⟩ := Prod.mk.inj (ok_inj h)
        obtain ⟨rfl, -⟩ := Prod.mk.inj h2
        exact ⟨⟨rfl, sat_one_val dup, Nat.le_add_right _ _, fun _ => rfl, Nat.le_max_left _ _⟩, rfl,
          Nat.min_le_left _ _⟩
    · obtain ⟨rfl, h2⟩ := Prod.mk.inj (ok_inj h)
      obtain ⟨rfl, -⟩ := Prod.mk.inj h2
      exact ⟨⟨rfl, sat_one_val dup, Nat.le_add_right _ _, fun _ => rfl, Nat.le_max_left _ _⟩, rfl,
        Nat.min_le_left _ _⟩

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- The send sequence variables, the settings, the SACK scoreboard, the
previous loss window, the episode's flight, budget and round segments, and
Limited Transmit's octets (`limited_sent`: only `clear_limited_transmit` on a
fast retransmit or a SACK loss entry, and a send, write it), which the
duplicate ACK steps that start no fast retransmit keep. -/
def RowFrame (c d : conn.Conn B E) : Prop :=
  d.send = c.send ∧ d.settings = c.settings ∧ d.sacked = c.sacked ∧
  d.send_cold.prev_loss_start = c.send_cold.prev_loss_start ∧
  d.send_cold.prev_loss_end = c.send_cold.prev_loss_end ∧
  d.send_cold.loss_flight = c.send_cold.loss_flight ∧
  d.send_cold.ep_seg_budget = c.send_cold.ep_seg_budget ∧
  d.send_cold.ep_last_seq = c.send_cold.ep_last_seq ∧
  d.send_cold.ep_last_at = c.send_cold.ep_last_at ∧
  d.send_cold.largest_flight_segment = c.send_cold.largest_flight_segment ∧
  d.send_cold.limited_sent = c.send_cold.limited_sent

theorem RowFrame.refl (c : conn.Conn B E) : RowFrame c c :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem RowFrame.trans {c d e : conn.Conn B E} (h1 : RowFrame c d) (h2 : RowFrame d e) :
    RowFrame c e := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := h2
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6,
    b7.trans a7, b8.trans a8, b9.trans a9, b10.trans a10, b11.trans a11⟩

/-- The recovery round's send count across an ACK step: kept, or the round
ended there (`ep_round_check` sets it to zero; RFC 5681 section 4.3). -/
def RoundKeep (c d : conn.Conn B E) : Prop :=
  d.send_cold.ep_seg_sent = c.send_cold.ep_seg_sent ∨ d.send_cold.ep_seg_sent = 0#u64

theorem RoundKeep.of_eq {c d : conn.Conn B E}
    (h : d.send_cold.ep_seg_sent = c.send_cold.ep_seg_sent) : RoundKeep c d := Or.inl h

theorem RoundKeep.trans {c d e : conn.Conn B E} (h1 : RoundKeep c d) (h2 : RoundKeep d e) :
    RoundKeep c e := by
  rcases h2 with h2 | h2
  · show _ ∨ _
    rw [h2]; exact h1
  · exact Or.inr h2

/-- `ep_round_check` keeps the round's send count or ends the round. -/
theorem ep_round_check_round {x d : conn.Conn B E} {covered : Bool}
    (h : arrive.Conn.ep_round_check iR iM eR eM x covered = ok d) : RoundKeep x d := by
  unfold arrive.Conn.ep_round_check at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  cases hrepair : x.incarnation.congestion.repair <;> rw [hrepair, bind_ok] at h <;>
    simp only [lift, bind_ok, uncurry_apply_pair] at h <;>
    (obtain ⟨_, _, h⟩ := bind_ok_inv h) <;> split at h <;> rw [← ok_inj h]
  · exact Or.inr rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- `ep_round_ack` keeps the round's send count or ends the round. -/
theorem ep_round_ack_round {x d : conn.Conn B E} {ack : U64}
    (h : arrive.Conn.ep_round_ack iR iM eR eM x ack = ok d) : RoundKeep x d := by
  unfold arrive.Conn.ep_round_ack at h
  exact ep_round_check_round h

/-- The SACK blocks keep the round's send count or end the round. -/
theorem ingest_sack_blocks_round {x d : conn.Conn B E}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {insp l : Bool}
    (h : arrive.Conn.ingest_sack_blocks iR iM eR eM x sack sack_len insp = ok (l, d)) :
    RoundKeep x d := by
  unfold arrive.Conn.ingest_sack_blocks at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨s1, r1, cv, lr⟩, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨rc, b⟩, _, h⟩ := bind_ok_inv h
  obtain ⟨self1, hs1, h⟩ := bind_ok_inv h
  obtain ⟨self2, hs2, h⟩ := bind_ok_inv h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj h)
  obtain ⟨mask, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM self1 _ hs2
  split at hs1
  · have h1 := ep_round_check_round hs1
    exact h1
  · rw [← ok_inj hs1]; exact Or.inl rfl

/-- A non-advancing ACK can reset the send count by ingesting a SACK. -/
def SackRoundRead (c d : conn.Conn B E) : Prop :=
  d.send_cold.ep_seg_sent = c.send_cold.ep_seg_sent ∨
    (d.send_cold.ep_seg_sent = 0#u64 ∧ c.agreed.sack = .On)

theorem SackRoundRead.keep {c d e : conn.Conn B E} (h : SackRoundRead c d)
    (same : e.send_cold.ep_seg_sent = d.send_cold.ep_seg_sent) :
    SackRoundRead c e := by
  unfold SackRoundRead at h ⊢
  rwa [same]

/-- The round's send count across a step that ends the round only on time: kept, or zero on a
row whose loss repair is SACK (`ep_round_check` with nothing covered: its timed reset reads
`Repair::Sack`). -/
def RoundRepair (c d : conn.Conn B E) : Prop :=
  d.send_cold.ep_seg_sent = c.send_cold.ep_seg_sent ∨
    (d.send_cold.ep_seg_sent = 0#u64 ∧ c.congestion.repair = .Sack)

/-- `ep_round_check` with no covered run ends the round only by time, which needs SACK repair. -/
theorem ep_round_check_false_repair {x d : conn.Conn B E}
    (h : arrive.Conn.ep_round_check iR iM eR eM x false = ok d) : RoundRepair x d := by
  unfold arrive.Conn.ep_round_check at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  cases hrepair : x.incarnation.congestion.repair <;> rw [hrepair, bind_ok] at h <;>
    simp only [lift, bind_ok, uncurry_apply_pair] at h <;>
    (obtain ⟨_, _, h⟩ := bind_ok_inv h) <;> split at h <;> rw [← ok_inj h]
  all_goals first
    | exact Or.inl rfl
    | exact Or.inr ⟨rfl, hrepair⟩
    | (exfalso; rename_i hc; simp at hc)

/-- The cold send fields `cong_sync` reads apart from the round's segment
count: the previous loss window, the episode's flight and budget, and the
round's last segment; and Limited Transmit's octets (`limited_sent`). -/
def ColdFrame (c d : conn.Conn B E) : Prop :=
  d.send_cold.prev_loss_start = c.send_cold.prev_loss_start ∧
  d.send_cold.prev_loss_end = c.send_cold.prev_loss_end ∧
  d.send_cold.loss_flight = c.send_cold.loss_flight ∧
  d.send_cold.ep_seg_budget = c.send_cold.ep_seg_budget ∧
  d.send_cold.ep_last_seq = c.send_cold.ep_last_seq ∧
  d.send_cold.ep_last_at = c.send_cold.ep_last_at ∧
  d.send_cold.limited_sent = c.send_cold.limited_sent

theorem ColdFrame.trans {c d e : conn.Conn B E} (h1 : ColdFrame c d) (h2 : ColdFrame d e) :
    ColdFrame c e := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h2
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6,
    b7.trans a7⟩

theorem ColdFrame.of_eq {c d : conn.Conn B E} (h : d.send_cold = c.send_cold) : ColdFrame c d := by
  unfold ColdFrame; rw [h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem RowFrame.cold {c d : conn.Conn B E} (h : RowFrame c d) : ColdFrame c d := by
  obtain ⟨-, -, -, h4, h5, h6, h7, h8, h9, -, h11⟩ := h
  exact ⟨h4, h5, h6, h7, h8, h9, h11⟩

/-- `sack_recovery` changes only cwnd in the congestion state, and only lowers it. -/
theorem sack_recovery_congestion {x d : conn.Conn B E}
    (h : arrive.Conn.sack_recovery iR iM eR eM x = ok d) :
    d.congestion = { x.congestion with cwnd := d.congestion.cwnd } ∧
      d.congestion.cwnd.val ≤ x.congestion.cwnd.val ∧ d.cc = x.cc ∧ RowFrame x d ∧
      d.send_cold.ep_seg_sent = x.send_cold.ep_seg_sent := by
  unfold arrive.Conn.sack_recovery at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨cg, hcg, h⟩ := bind_ok_inv h
  obtain ⟨hw, heq⟩ := TcpLayerNewReno.sack_window_rfc _ _ _ _ hcg
  have hd : d.congestion = cg ∧ d.cc = x.cc ∧ RowFrame x d ∧
      d.send_cold.ep_seg_sent = x.send_cold.ep_seg_sent := by
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    split at h
    · rw [← ok_inj h]; exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
    · split at h
      · rw [← ok_inj h]; exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        split at h
        · rw [← ok_inj h]; exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
        · obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
          simp only [uncurry_apply_pair] at h
          split at h
          · rw [← ok_inj h]; exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
          · obtain ⟨_, _, h⟩ := bind_ok_inv h
            rw [← ok_inj h]; exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  rw [hd.1]
  exact ⟨heq, by rw [hw]; exact Nat.min_le_left _ _, hd.2.1, hd.2.2⟩

/-- A changed ACK window bypasses duplicate counting. During fast recovery it
still refreshes the recovery round and can reduce the SACK send window; cwnd falls only there,
in SACK loss recovery (`arrive.rs`: only `Fast` with `Repair::Sack` calls `sack_recovery`). -/
theorem duplicate_window_changed_frame {c d : conn.Conn B E} {window : U16}
    {ece newSack : Bool}
    (moved : c.incarnation.has_rx_ack_window = false ∨
      c.incarnation.last_rx_ack_window ≠ window)
    (run : arrive.Conn.duplicate iR iM eR eM c window ece newSack = ok d) :
    (c.incarnation.congestion.recovery ≠ .Fast → d = c) ∧
    d.congestion = { c.congestion with cwnd := d.congestion.cwnd } ∧
    (d.congestion.cwnd.val ≤ c.congestion.cwnd.val ∧
      (d.congestion.cwnd.val < c.congestion.cwnd.val → c.congestion.repair = .Sack)) ∧
    d.cc = c.cc ∧ RowFrame c d ∧
    RoundRepair c d := by
  let fast := match c.incarnation.congestion.recovery with | .Fast => true | _ => false
  have recoveryCase :
      (match c.incarnation.congestion.recovery with
       | .None => ok (congestion.Recovery.None, false)
       | .Fast => ok (congestion.Recovery.Fast, true)
       | .Timeout => ok (congestion.Recovery.Timeout, false)) =
        ok (c.incarnation.congestion.recovery, fast) := by
    unfold fast
    cases c.incarnation.congestion.recovery <;> rfl
  unfold arrive.Conn.duplicate at run
  have run := (congrArg (fun x => Std.bind x _) recoveryCase).symm.trans run
  simp only [bind_ok, uncurry_apply_pair] at run
  have same : { c with incarnation.congestion.recovery := c.incarnation.congestion.recovery } = c := rfl
  rw [same] at run
  obtain ⟨rounded, roundRun, run⟩ := bind_ok_inv run
  have roundFrame : ∃ count, rounded = { c with incarnation.send_cold.ep_seg_sent := count } ∧
      RoundRepair c rounded := by
    cases hf : fast
    · simp only [hf, Bool.false_eq_true, ↓reduceIte] at roundRun
      exact ⟨c.incarnation.send_cold.ep_seg_sent, (ok_inj roundRun).symm,
        by rw [← ok_inj roundRun]; exact Or.inl rfl⟩
    · simp only [hf, ↓reduceIte] at roundRun
      obtain ⟨count, eq⟩ := TcpLayerArrive.ep_round_check_result iR iM eR eM c rounded false roundRun
      exact ⟨count, eq, ep_round_check_false_repair roundRun⟩
  obtain ⟨count, rfl, roundRep⟩ := roundFrame
  have skips : ((¬ c.incarnation.has_rx_ack_window) ||
      (c.incarnation.last_rx_ack_window != window)) = true := by
    rcases moved with hu | hw
    · simp [hu]
    · simp [hw]
  change (if ((¬ c.incarnation.has_rx_ack_window) ||
      (c.incarnation.last_rx_ack_window != window)) = true then _ else _) = _ at run
  simp only [skips, ↓reduceIte] at run
  have notFast (h : c.incarnation.congestion.recovery ≠ .Fast) : fast = false := by
    unfold fast
    cases hc : c.incarnation.congestion.recovery
    · rfl
    · exact (h hc).elim
    · rfl
  let rounded : conn.Conn B E := { c with incarnation.send_cold.ep_seg_sent := count }
  change (do
    let (repair, sack) ← match rounded.incarnation.congestion.repair with
      | .Partial => ok (congestion.Repair.Partial, false)
      | .Sack => ok (congestion.Repair.Sack, true)
    let ready := { rounded with incarnation.congestion.repair := repair }
    if fast && sack then arrive.Conn.sack_recovery iR iM eR eM ready else ok ready) = ok d at run
  have finish (eq : d = rounded) :
      (c.incarnation.congestion.recovery ≠ .Fast → d = c) ∧
      d.congestion = { c.congestion with cwnd := d.congestion.cwnd } ∧
      (d.congestion.cwnd.val ≤ c.congestion.cwnd.val ∧
        ¬ d.congestion.cwnd.val < c.congestion.cwnd.val) ∧
      d.cc = c.cc ∧ RowFrame c d ∧
      RoundRepair c d := by
    subst d
    refine ⟨fun h => ?_, rfl, ⟨le_rfl, Nat.lt_irrefl _⟩, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      roundRep⟩
    exact (ok_inj (by simpa only [notFast h, Bool.false_eq_true, ↓reduceIte] using roundRun)).symm
  cases hr : rounded.incarnation.congestion.repair
  · rw [hr, bind_ok] at run
    simp only [uncurry_apply_pair, Bool.and_false, Bool.false_eq_true, ↓reduceIte, ← hr] at run
    have f := finish (ok_inj run).symm
    exact ⟨f.1, f.2.1, ⟨f.2.2.1.1, fun h => (f.2.2.1.2 h).elim⟩, f.2.2.2⟩
  · rw [hr, bind_ok] at run
    simp only [uncurry_apply_pair, Bool.and_true, ← hr] at run
    cases hf : fast
    · simp only [hf, Bool.false_eq_true, ↓reduceIte] at run
      have f := finish (ok_inj run).symm
      exact ⟨f.1, f.2.1, ⟨f.2.2.1.1, fun h => (f.2.2.1.2 h).elim⟩, f.2.2.2⟩
    · simp only [hf, ↓reduceIte] at run
      obtain ⟨hc, hl, hcc, hfr, hep⟩ := sack_recovery_congestion run
      have isFast : c.incarnation.congestion.recovery = .Fast := by
        by_contra h
        rw [notFast h] at hf
        cases hf
      refine ⟨fun h => (h isFast).elim, hc, ⟨hl, fun _ => rfl⟩, hcc,
        RowFrame.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hfr, ?_⟩
      show d.send_cold.ep_seg_sent = _ ∨ (d.send_cold.ep_seg_sent = 0#u64 ∧ _)
      rw [hep]
      exact roundRep

private theorem dupQuiet_ece {c0 c' : congestion.Congestion} {i i1 : U64}
    (hq : DupQuiet c0 c') (hi : seq.min64 c'.cwnd c0.cwnd = ok i)
    (hi1 : seq.min64 c'.ssthresh c0.ssthresh = ok i1) :
    DupQuiet c0 { c' with cwnd := i, ssthresh := i1 } := by
  obtain ⟨heq, hdup, hle, hnf, hcap⟩ := hq
  have hiv := TcpLayerCongestion.min64_val hi
  have hi1v := TcpLayerCongestion.min64_val hi1
  have hss : c'.ssthresh = c0.ssthresh := by rw [heq]
  have hi1e : i1 = c0.ssthresh := UScalar.eq_of_val_eq (by rw [hi1v, hss]; exact Nat.min_self _)
  subst hi1e
  refine ⟨?_, hdup, ?_, fun hn => ?_, ?_⟩
  · rw [heq]
  · show i.val ≤ _; omega
  · apply UScalar.eq_of_val_eq
    show i.val = _
    rw [hiv, hnf hn]; exact Nat.min_self _
  · show i.val ≤ _; omega

private theorem dupQuiet_sack {c0 c' c'' : congestion.Congestion}
    (hq : DupQuiet c0 c') (heq : c'' = { c' with cwnd := c''.cwnd })
    (hle : c''.cwnd.val ≤ c'.cwnd.val) (hfast : c0.recovery = .Fast) :
    DupQuiet c0 c'' := by
  obtain ⟨heq', hdup, hle', -, hcap⟩ := hq
  refine ⟨?_, by rw [heq]; exact hdup, by omega, fun hn => absurd hfast hn, by omega⟩
  rw [heq]; conv_lhs => rw [heq']

/-- A duplicate ACK with an unchanged window keeps the quiet congestion
bounds when it does not request the first fast retransmission; cwnd falls below the old cwnd
capped at LARGEST_WINDOW only in SACK fast recovery (`sack_recovery`). -/
theorem duplicate_quiet_same_window {c d : conn.Conn B E} {window : U16}
    {ece newSack : Bool} (hmss : c.congestion.mss.val ≤ 65535)
    (heard : c.has_rx_ack_window = true) (lastWindow : c.last_rx_ack_window = window)
    (hguard : ¬ TcpLayerTopCloseArriveCcSpec.DupFirstGuard c.congestion c.send.una)
    (h : arrive.Conn.duplicate iR iM eR eM c window ece newSack = ok d) :
    DupQuiet c.congestion d.congestion ∧ d.cc = c.cc ∧ RowFrame c d ∧
    (c.congestion.recovery ≠ .Fast → d.send_cold.ep_seg_sent = c.send_cold.ep_seg_sent) ∧
    (d.congestion.cwnd.val < min c.congestion.cwnd.val 1073725440 →
      c.congestion.recovery = .Fast ∧ c.congestion.repair = .Sack) ∧
    RoundRepair c d := by
  let fast := match c.incarnation.congestion.recovery with | .Fast => true | _ => false
  have recoveryCase :
      (match c.incarnation.congestion.recovery with
       | .None => ok (congestion.Recovery.None, false)
       | .Fast => ok (congestion.Recovery.Fast, true)
       | .Timeout => ok (congestion.Recovery.Timeout, false)) =
        ok (c.incarnation.congestion.recovery, fast) := by
    unfold fast
    cases c.incarnation.congestion.recovery <;> rfl
  unfold arrive.Conn.duplicate at h
  have h := (congrArg (fun x => Std.bind x _) recoveryCase).symm.trans h
  simp only [bind_ok, uncurry_apply_pair] at h
  have unchanged :
      { c with incarnation.congestion.recovery := c.incarnation.congestion.recovery } = c := rfl
  rw [unchanged] at h
  obtain ⟨rounded, roundRun, h⟩ := bind_ok_inv h
  obtain ⟨count, rfl, countKept, roundRep⟩ : ∃ count,
      rounded = { c with incarnation.send_cold.ep_seg_sent := count } ∧
      (c.congestion.recovery ≠ .Fast → count = c.send_cold.ep_seg_sent) ∧
      RoundRepair c rounded := by
    cases hf : fast
    · simp only [hf, Bool.false_eq_true, ↓reduceIte] at roundRun
      exact ⟨c.send_cold.ep_seg_sent, (ok_inj roundRun).symm, fun _ => rfl,
        by rw [← ok_inj roundRun]; exact Or.inl rfl⟩
    · simp only [hf, ↓reduceIte] at roundRun
      obtain ⟨count, roundedEq⟩ := TcpLayerArrive.ep_round_check_result
        iR iM eR eM c rounded false roundRun
      refine ⟨count, roundedEq, fun notFast => ?_, ep_round_check_false_repair roundRun⟩
      dsimp only [fast] at hf
      cases h : c.incarnation.congestion.recovery <;> rw [h] at hf
      · cases hf
      · exact (notFast h).elim
      · cases hf
  have skips : ((¬ c.incarnation.has_rx_ack_window) ||
      (c.incarnation.last_rx_ack_window != window)) = false := by
    change c.incarnation.has_rx_ack_window = true at heard
    change c.incarnation.last_rx_ack_window = window at lastWindow
    simp [heard, lastWindow]
  change (if ((¬ c.incarnation.has_rx_ack_window) ||
      (c.incarnation.last_rx_ack_window != window)) = true then _ else _) = _ at h
  simp only [skips, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨flight, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨r, wasFast⟩, hr, h⟩ := bind_ok_inv h
  have hrec : r = c.congestion.recovery := (Prod.mk.inj (ok_inj (recoveryCase.symm.trans hr))).1.symm
  obtain ⟨⟨sc, lossFlight⟩, hsc, h⟩ := bind_ok_inv h
  have hscv : sc = { c.incarnation.send_cold with ep_seg_sent := count } := by
    split at hsc
    · obtain ⟨_, _, hsc⟩ := bind_ok_inv hsc
      exact (Prod.mk.inj (ok_inj hsc)).1.symm
    · exact (Prod.mk.inj (ok_inj hsc)).1.symm
  subst hscv
  -- the algorithm's step: quiet, from the guard
  obtain ⟨⟨cA, ccA, res⟩, hA, h⟩ := bind_ok_inv h
  have hstep : DupQuiet c.congestion cA ∧ ccA = c.cc ∧ res ≠ conn.Resend.First ∧
      min c.congestion.cwnd.val 1073725440 ≤ cA.cwnd.val := by
    cases halg : c.settings.algorithm <;> rw [halg] at hA
    · obtain ⟨⟨c2, r1⟩, h2, hA⟩ := bind_ok_inv hA
      have e := ok_inj hA
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2, e4⟩ := e
      have h2' : congestion.duplicate_ack c.congestion lossFlight c.send.una c.send.max =
          ok (c2, r1) := by rw [hrec] at h2; exact h2
      obtain ⟨c2', r1', hrun, -, -, -, -, -, hfirst, -⟩ :=
        TcpLayerTopCloseArriveCcSpec.duplicate_ack_total_spec c.congestion lossFlight
          c.send.una c.send.max hmss
      rw [hrun] at h2'
      obtain ⟨h2a, h2b⟩ := Prod.mk.inj (ok_inj h2')
      have hnf : r1' ≠ conn.Resend.First := fun hf => hguard (hfirst.mp hf)
      refine ⟨?_, e2.symm, ?_, ?_⟩
      · rw [← e1, ← h2a]; exact (duplicate_ack_quiet hrun hnf).1
      · rw [← e4, ← h2b]; exact hnf
      · rw [← e1, ← h2a]; exact (duplicate_ack_quiet hrun hnf).2
    · obtain ⟨⟨c2, cb, r1⟩, h2, hA⟩ := bind_ok_inv hA
      have e := ok_inj hA
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2, e4⟩ := e
      have h2' : congestion.cubic_duplicate_ack c.congestion c.cc.cubic lossFlight c.send.una
          c.send.max = ok (c2, cb, r1) := by rw [hrec] at h2; exact h2
      obtain ⟨c2', cb', r1', hrun, -, -, -, -, -, hfirst, -⟩ :=
        TcpLayerTopCloseArriveCcSpec.cubic_duplicate_ack_total_spec c.congestion c.cc.cubic
          lossFlight c.send.una c.send.max hmss
      rw [hrun] at h2'
      have e' := ok_inj h2'
      simp only [Prod.mk.injEq] at e'
      obtain ⟨h2a, h2b, h2c⟩ := e'
      have hnf : r1' ≠ conn.Resend.First := fun hf => hguard (hfirst.mp hf)
      obtain ⟨hq, hcb, hfl⟩ := cubic_duplicate_ack_quiet hrun hnf
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [← e1, ← h2a]; exact hq
      · rw [← e2, ← h2b, hcb]
      · rw [← e4, ← h2c]; exact hnf
      · rw [← e1, ← h2a]; exact hfl
  obtain ⟨hq, hcb, hnf, hfl⟩ := hstep
  subst ccA
  -- the ECN-Echo minimum
  obtain ⟨cE, hE, h⟩ := bind_ok_inv h
  have hqE' : DupQuiet c.congestion cE ∧ min c.congestion.cwnd.val 1073725440 ≤ cE.cwnd.val := by
    cases ece
    · simp only [Bool.false_eq_true, ↓reduceIte] at hE
      rw [← ok_inj hE]; exact ⟨hq, hfl⟩
    · simp only [↓reduceIte] at hE
      obtain ⟨i, hi, hE⟩ := bind_ok_inv hE
      obtain ⟨i1, hi1, hE⟩ := bind_ok_inv hE
      rw [← ok_inj hE]
      refine ⟨dupQuiet_ece hq hi hi1, ?_⟩
      show _ ≤ i.val
      rw [TcpLayerCongestion.min64_val hi]
      exact Nat.le_min.mpr ⟨hfl, Nat.min_le_left _ _⟩
  obtain ⟨hqE, hflE⟩ := hqE'

  obtain ⟨self2, grantRun, h⟩ := bind_ok_inv h
  have creditFrame : self2.congestion = cE ∧ self2.cc = c.cc ∧ RowFrame c self2 ∧
      self2.send_cold.ep_seg_sent = count := by
    split at grantRun
    · unfold conn.Conn.end_limited_credit at grantRun
      rw [← ok_inj grantRun]
      exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
    · obtain ⟨⟨_, _⟩, _, grantRun⟩ := bind_ok_inv grantRun
      obtain ⟨_, _, grantRun⟩ := bind_ok_inv grantRun
      obtain ⟨⟨_, _⟩, _, grantRun⟩ := bind_ok_inv grantRun
      simp only [uncurry_apply_pair] at grantRun
      rw [← ok_inj grantRun]
      exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  obtain ⟨resendFirst, hb, h⟩ := bind_ok_inv h
  have hbf : resendFirst = false := by
    cases res with
    | No => exact (ok_inj hb).symm
    | First => exact absurd rfl hnf
    | Lost => exact (ok_inj hb).symm
  subst resendFirst
  simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at h
  obtain ⟨⟨r1, b1⟩, hb1, h⟩ := bind_ok_inv h
  obtain ⟨⟨r2, b2⟩, hb2, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have hrec1 : r1 = self2.congestion.recovery ∧ (b1 = true ↔ self2.congestion.recovery = .Fast) := by
    cases hc : self2.congestion.recovery <;> simp only [hc] at hb1 <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hb1) <;> simp
  have hrep1 : r2 = self2.congestion.repair := by
    cases hc : self2.congestion.repair <;> simp only [hc] at hb2 <;>
      exact (Prod.mk.inj (ok_inj hb2)).1.symm
  have same : ({ self2 with incarnation.congestion :=
      { self2.congestion with recovery := r1, repair := r2 } } : conn.Conn B E) = self2 := by
    rw [hrec1.1, hrep1]
  rw [same] at h
  split at h
  · rename_i isSackFast
    have hfastE : cE.recovery = .Fast := by
      rw [← creditFrame.1]
      simp only [Bool.and_eq_true] at isSackFast
      exact hrec1.2.mp isSackFast.1
    have hfast : c.congestion.recovery = .Fast := by
      rw [hqE.1] at hfastE
      exact hfastE
    have hrepS : c.congestion.repair = .Sack := by
      have hb2' : b2 = true := by
        simp only [Bool.and_eq_true] at isSackFast
        exact isSackFast.2
      subst hb2'
      have hr2 : self2.congestion.repair = .Sack := by
        cases hc : self2.congestion.repair <;> simp only [hc] at hb2
        · cases (Prod.mk.inj (ok_inj hb2)).2
        · rfl
      rw [creditFrame.1, hqE.1] at hr2
      exact hr2
    obtain ⟨hcg, hle, hcc, hfr, hep⟩ := sack_recovery_congestion h
    rw [creditFrame.1] at hcg hle
    refine ⟨dupQuiet_sack hqE hcg hle hfast, hcc.trans creditFrame.2.1,
      creditFrame.2.2.1.trans hfr, fun notFast => (notFast hfast).elim, fun _ => ⟨hfast, hrepS⟩, ?_⟩
    show d.send_cold.ep_seg_sent = _ ∨ (d.send_cold.ep_seg_sent = 0#u64 ∧ _)
    rw [hep, creditFrame.2.2.2]
    exact roundRep
  · rw [← ok_inj h, creditFrame.1]
    refine ⟨hqE, creditFrame.2.1, creditFrame.2.2.1,
      fun notFast => creditFrame.2.2.2.trans (countKept notFast),
      fun hlt => (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hlt hflE)).elim, ?_⟩
    show self2.send_cold.ep_seg_sent = _ ∨ (self2.send_cold.ep_seg_sent = 0#u64 ∧ _)
    rw [creditFrame.2.2.2]
    exact roundRep

/-- `duplicate` on a row whose congestion state does not pass `DupFirstGuard`
at SND.UNA: an ACK with a window other than the last one heard changes only
cwnd, never raising it, and changes nothing outside fast recovery; otherwise
the congestion state takes a quiet duplicate step and the CUBIC state is
kept. -/
theorem duplicate_quiet {c d : conn.Conn B E} {window : U16} {ece newSack : Bool}
    (hmss : c.congestion.mss.val ≤ 65535)
    (h : arrive.Conn.duplicate iR iM eR eM c window ece newSack = ok d) :
    ((c.has_rx_ack_window = false ∨ c.last_rx_ack_window ≠ window) →
      (c.congestion.recovery ≠ .Fast → d = c) ∧
      d.congestion = { c.congestion with cwnd := d.congestion.cwnd } ∧
      (d.congestion.cwnd.val ≤ c.congestion.cwnd.val ∧
        (d.congestion.cwnd.val < c.congestion.cwnd.val → c.congestion.repair = .Sack)) ∧
      d.cc = c.cc ∧ RowFrame c d) ∧
    (c.has_rx_ack_window = true → c.last_rx_ack_window = window →
      ¬ TcpLayerTopCloseArriveCcSpec.DupFirstGuard c.congestion c.send.una →
      DupQuiet c.congestion d.congestion ∧ d.cc = c.cc ∧ RowFrame c d) :=
  ⟨fun moved =>
    let f := duplicate_window_changed_frame moved h
    ⟨f.1, f.2.1, f.2.2.1, f.2.2.2.1, f.2.2.2.2.1⟩,
    fun heard lastWindow guard => by
      obtain ⟨quiet, cc, frame, _⟩ := duplicate_quiet_same_window hmss heard lastWindow guard h
      exact ⟨quiet, cc, frame⟩⟩

/-- `duplicate` in fast recovery keeps fast recovery, and ends the round only on time
(`RoundRepair`). -/
theorem duplicate_fast_round {c d : conn.Conn B E} {window : U16} {ece newSack : Bool}
    (hmss : c.congestion.mss.val ≤ 65535) (hf : c.congestion.recovery = .Fast)
    (h : arrive.Conn.duplicate iR iM eR eM c window ece newSack = ok d) :
    d.congestion.recovery = .Fast ∧ RoundRepair c d := by
  by_cases hw : c.has_rx_ack_window = true ∧ c.last_rx_ack_window = window
  · have hg : ¬ TcpLayerTopCloseArriveCcSpec.DupFirstGuard c.congestion c.send.una :=
      fun g => g.1 hf
    obtain ⟨hq, -, -, -, -, rep⟩ := duplicate_quiet_same_window hmss hw.1 hw.2 hg h
    exact ⟨(congrArg congestion.Congestion.recovery hq.1).trans hf, rep⟩
  · have moved : c.incarnation.has_rx_ack_window = false ∨
        c.incarnation.last_rx_ack_window ≠ window := by
      cases hh : c.incarnation.has_rx_ack_window
      · exact Or.inl rfl
      · exact Or.inr (fun hl => hw ⟨hh, hl⟩)
    have fr := duplicate_window_changed_frame moved h
    exact ⟨(congrArg congestion.Congestion.recovery fr.2.1).trans hf, fr.2.2.2.2.2⟩

/-- The duplicate stage of the ACK check (`duplicate` or nothing) in fast recovery. -/
theorem dup_stage_fast {x d : conn.Conn B E} {cond : Bool} {window : U16} {ece newSack : Bool}
    (hmss : x.congestion.mss.val ≤ 65535) (hf : x.congestion.recovery = .Fast)
    (h : (if cond = true then arrive.Conn.duplicate iR iM eR eM x window ece newSack
      else ok x) = ok d) :
    d.congestion.recovery = .Fast ∧ RoundRepair x d := by
  split at h
  · exact duplicate_fast_round hmss hf h
  · obtain rfl := ok_inj h
    exact ⟨hf, Or.inl rfl⟩

end DuplicateQuiet

/-! ## The SACK entry into fast recovery (RFC 6675 section 5) -/

section SackEntry

open TcpLayerArrive (bind_ok_inv ok_inj)
open TcpLayerTopCloseArriveUnaSpec (PrevLossCap isCubic)
open TcpLayerAcceptable (ok_of_spec)

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- The congestion values a native SACK entry leaves, against the row `row`
it ran on: the row was outside recovery with `recover` covered and data in
flight, the scoreboard's lost edge lies above SND.UNA (RFC 6675 section 4
`IsLost(SND.UNA + 1)` on the bounded scoreboard), and the new values enter
fast recovery at SND.MAX with ssthresh at most the loss threshold of the
flight less the Limited Transmit octets (RFC 5681 equation (4), RFC 3042).
cwnd is at most ssthresh, or at most the old cwnd when ECN-Echo clamps it,
and the successive-loss cap of RFC 5681 section 4.3 holds when SND.UNA lies
in the previous loss window. -/
def SackEntryCong (row : conn.Conn B E) (sacked : assemble.Runs E) (next : congestion.Congestion) :
    Prop :=
  row.congestion.recovery = .None ∧ row.congestion.recover.val ≤ row.send.una.val - 1 ∧
  row.send.una.val < row.send.max.val ∧
  (∃ edge, assemble.Runs.lost_edge eR eM sacked row.congestion.mss = ok edge ∧
    row.send.una.val < edge.val) ∧
  next.recovery = .Fast ∧ next.mss = row.congestion.mss ∧
  next.recover.val = row.send.max.val - 1 ∧
  next.ssthresh.val ≤ lossThresholdFor (isCubic row.settings.algorithm)
    (row.send.max.val - row.send.una.val - row.send_cold.limited_sent.val)
    row.congestion.mss.val ∧
  next.cwnd.val ≤ next.ssthresh.val ∧
  (PrevLossCap row = true →
    next.ssthresh.val ≤ max (row.congestion.ssthresh.val - 1) (2 * row.congestion.mss.val) ∧
    next.cwnd.val ≤ (match row.settings.algorithm with
      | .Reno => max (row.congestion.cwnd.val / 2) row.congestion.mss.val
      | .Cubic => if row.congestion.cwnd.val > row.congestion.mss.val
        then row.congestion.cwnd.val - 1 else row.congestion.cwnd.val))

/-- `enter_sack_recovery` keeps the row, or enters fast recovery with the
values `SackEntryCong` names. It keeps the scoreboard, the send sequence
variables and the settings either way. Read from the translated code. -/
theorem enter_sack_recovery_cong_with_epoch {row next : conn.Conn B E} {ece : Bool}
    (hmss : row.congestion.mss.val ≤ 65535)
    {ended : Bool} (run : arrive.Conn.enter_sack_recovery iR iM eR eM row ece ended = ok next) :
    next.sacked = row.sacked ∧ next.send = row.send ∧ next.settings = row.settings ∧
    next.state = row.state ∧
    (next = row ∨ (SackEntryCong (eR := eR) (eM := eM) row row.sacked next.congestion ∧
      (next.cc.cubic.epoch_active = false ∨
        (row.settings.algorithm = .Reno ∧ next.cc.cubic = row.cc.cubic)))) := by
  unfold arrive.Conn.enter_sack_recovery at run
  have kept (h : next = row) :
      next.sacked = row.sacked ∧ next.send = row.send ∧ next.settings = row.settings ∧
      next.state = row.state ∧
      (next = row ∨ (SackEntryCong (eR := eR) (eM := eM) row row.sacked next.congestion ∧
      (next.cc.cubic.epoch_active = false ∨
        (row.settings.algorithm = .Reno ∧ next.cc.cubic = row.cc.cubic)))) := by
    subst h; exact ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩
  cases hr : row.incarnation.congestion.recovery with
  | Fast =>
    simp only [hr, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at run
    exact kept (ok_inj run).symm
  | Timeout =>
    simp only [hr, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at run
    exact kept (ok_inj run).symm
  | None =>
  simp only [hr, bind_ok, uncurry_apply_pair, ↓reduceIte] at run
  obtain ⟨prev, prevRun, prevVal⟩ :=
    TcpLayerTopCloseArriveSyncSpec.seq_sub0_spec row.incarnation.send.una 1#u64
  rw [prevRun, bind_ok] at run
  by_cases reached : prev < row.incarnation.congestion.recover
  · simp only [reached, ↓reduceIte] at run
    exact kept (ok_inj run).symm
  simp only [reached, ↓reduceIte] at run
  by_cases empty : row.incarnation.send.una >= row.incarnation.send.max
  · simp only [empty, ↓reduceIte] at run
    exact kept (ok_inj run).symm
  simp only [empty, ↓reduceIte] at run
  obtain ⟨edge, edgeRun, run⟩ := bind_ok_inv run
  by_cases atEdge : edge ≤ row.incarnation.send.una
  · simp only [atEdge, ↓reduceIte] at run
    exact kept (ok_inj run).symm
  simp only [atEdge, ↓reduceIte] at run
  obtain ⟨exitRec, -, run⟩ := bind_ok_inv run
  obtain ⟨flight, flightRun, run⟩ := bind_ok_inv run
  obtain ⟨dataFlight, dataRun, run⟩ := bind_ok_inv run
  obtain ⟨⟨cg, cc⟩, startRun, run⟩ := bind_ok_inv run
  obtain ⟨capped, thresholdRun, run⟩ := bind_ok_inv run
  obtain ⟨self1, capRun, run⟩ := bind_ok_inv run
  obtain ⟨self2, eceRun, run⟩ := bind_ok_inv run
  obtain ⟨self3, clearRun, run⟩ := bind_ok_inv run
  obtain ⟨rec, recRun, run⟩ := bind_ok_inv run
  obtain ⟨self4, budgetRun, run⟩ := bind_ok_inv run
  -- the values the steps compute
  have flightVal : flight.val = row.send.max.val - row.send.una.val := by
    obtain ⟨f, fRun, fVal⟩ :=
      TcpLayerTopCloseArriveSyncSpec.seq_sub0_spec row.incarnation.send.max row.incarnation.send.una
    have same : congestion.flight row.incarnation.send.una row.incarnation.send.max = ok f := fRun
    rw [same] at flightRun
    rw [← ok_inj flightRun]; exact fVal
  have dataVal : dataFlight.val = flight.val - row.send_cold.limited_sent.val := by
    obtain ⟨f, fRun, fVal⟩ :=
      TcpLayerTopCloseArriveSyncSpec.seq_sub0_spec flight row.incarnation.send_cold.limited_sent
    rw [fRun] at dataRun
    rw [← ok_inj dataRun]; exact fVal
  have recVal : rec.val = row.send.max.val - 1 := by
    obtain ⟨f, fRun, fVal⟩ :=
      TcpLayerTopCloseArriveSyncSpec.seq_sub0_spec row.incarnation.send.max 1#u64
    rw [fRun] at recRun
    rw [← ok_inj recRun]; exact fVal
  have start : cg.mss = row.congestion.mss ∧ cg.ssthresh.val =
      lossThresholdFor (isCubic row.settings.algorithm) dataFlight.val row.congestion.mss.val := by
    cases algorithm : row.settings.algorithm <;> rw [algorithm] at startRun
    · obtain ⟨threshold, thRun, thVal⟩ :=
        TcpLayerTopCloseArriveAckSpec.loss_threshold_total_spec dataFlight
          row.incarnation.congestion.mss hmss
      rw [thRun, bind_ok] at startRun
      obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj startRun)
      refine ⟨rfl, ?_⟩
      show threshold.val = _
      rw [thVal]; simp [isCubic, lossThresholdFor, lossThreshold]
    · obtain ⟨cg', cb', lossRun, lossMss, -, -, -, -, -, lossTh, -⟩ :=
        TcpLayerTopCloseArriveCcSpec.cubic_on_loss_total_spec
          { row.incarnation.congestion with recovery := congestion.Recovery.None }
          row.incarnation.cc.cubic dataFlight hmss
      rw [lossRun, bind_ok] at startRun
      obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj startRun)
      refine ⟨lossMss, ?_⟩
      rw [lossTh]; simp [isCubic, lossThresholdFor, Nat.mul_comm 7]
  have epochStep : cc.cubic.epoch_active = false ∨
      (row.settings.algorithm = .Reno ∧ cc.cubic = row.cc.cubic) := by
    cases algorithm : row.settings.algorithm <;> rw [algorithm] at startRun
    · obtain ⟨_, _, startRun⟩ := bind_ok_inv startRun
      have eq := (Prod.mk.inj (ok_inj startRun)).2
      exact Or.inr ⟨rfl, congrArg conn.Cc.cubic eq.symm⟩
    · obtain ⟨⟨cgLoss, cb⟩, loss, startRun⟩ := bind_ok_inv startRun
      have ccEq := (Prod.mk.inj (ok_inj startRun)).2
      rw [← ccEq]
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, stopped⟩ :=
        TcpLayerCubic.cubic_on_loss_rfc _ cgLoss row.cc.cubic cb dataFlight loss
      exact Or.inl stopped
  have thresholdFacts : capped.mss = row.congestion.mss ∧ capped.ssthresh.val ≤ cg.ssthresh.val := by
    cases ece
    · simp only [Bool.false_eq_true, ↓reduceIte] at thresholdRun
      obtain rfl := (ok_inj thresholdRun).symm
      exact ⟨start.1, le_rfl⟩
    · simp only [↓reduceIte] at thresholdRun
      obtain ⟨threshold, minRun, thresholdRun⟩ := bind_ok_inv thresholdRun
      obtain rfl := (ok_inj thresholdRun).symm
      refine ⟨start.1, ?_⟩
      change threshold.val ≤ cg.ssthresh.val
      rw [TcpLayerCongestion.min64_val minRun]
      exact Nat.min_le_left _ _
  -- the successive-loss cap
  let entered : conn.Conn B E := { row with
    incarnation.congestion := { capped with cwnd := capped.ssthresh }, incarnation.cc := cc,
    recovery_exit := exitRec }
  have capFacts : self1.sacked = row.sacked ∧ self1.send = row.send ∧
      self1.settings = row.settings ∧ self1.state = row.state ∧
      self1.congestion =
        { capped with cwnd := self1.congestion.cwnd, ssthresh := self1.congestion.ssthresh } ∧
      self1.congestion.ssthresh.val ≤ capped.ssthresh.val ∧
      self1.congestion.cwnd.val ≤ self1.congestion.ssthresh.val ∧
      (PrevLossCap row = true →
        self1.congestion.ssthresh.val ≤
          max (row.congestion.ssthresh.val - 1) (2 * row.congestion.mss.val) ∧
        self1.congestion.cwnd.val ≤ (match row.settings.algorithm with
          | .Reno => max (row.congestion.cwnd.val / 2) row.congestion.mss.val
          | .Cubic => if row.congestion.cwnd.val > row.congestion.mss.val
            then row.congestion.cwnd.val - 1 else row.congestion.cwnd.val)) ∧
      self1.cc = cc := by
    change arrive.Conn.cap_successive_loss iR iM eR eM entered row.incarnation.send.una
      row.incarnation.congestion.cwnd row.incarnation.congestion.ssthresh = ok self1 at capRun
    unfold arrive.Conn.cap_successive_loss at capRun
    by_cases outside : (((entered.incarnation.send_cold.prev_loss_end = 0#u64) ||
        (row.incarnation.send.una < entered.incarnation.send_cold.prev_loss_start)) ||
        (row.incarnation.send.una >= entered.incarnation.send_cold.prev_loss_end)) = true
    · simp only [outside, ↓reduceIte] at capRun
      obtain rfl := (ok_inj capRun).symm
      have off : PrevLossCap row = false := by
        simp only [entered, Bool.or_eq_true, decide_eq_true_eq] at outside
        unfold PrevLossCap
        rcases outside with (z | lo) | hi
        · simp [z]
        · simp [not_le.mpr lo]
        · simp [not_lt.mpr hi]
      refine ⟨rfl, rfl, rfl, rfl, rfl, le_rfl, le_rfl, (fun h => by rw [off] at h; cases h), rfl⟩
    · simp only [outside, Bool.false_eq_true, ↓reduceIte] at capRun
      have on : PrevLossCap row = true := by
        simp only [entered, Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt, not_le] at outside
        unfold PrevLossCap
        simp [outside.1.1, outside.1.2, outside.2]
      obtain ⟨i, iRun, iVal⟩ :=
        TcpLayerTopCloseArriveSyncSpec.seq_sub0_spec row.incarnation.congestion.ssthresh 1#u64
      rw [iRun, bind_ok] at capRun
      obtain ⟨i1, i1Run, capRun⟩ := bind_ok_inv capRun
      have i1Val : i1.val = 2 * row.congestion.mss.val := by
        have mssEq : entered.incarnation.congestion.mss = row.congestion.mss := thresholdFacts.1
        rw [mssEq] at i1Run
        obtain ⟨v, vRun, vVal⟩ := ok_of_spec (UScalar.mul_spec (x := 2#u64)
          (y := row.incarnation.congestion.mss) (by
            have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
              rw [UScalar.max_def]; simp [UScalarTy.numBits]
            have hm' : row.incarnation.congestion.mss.val ≤ 65535 := hmss
            rw [hmax]; change 2 * row.incarnation.congestion.mss.val ≤ _; omega))
        rw [vRun] at i1Run
        rw [← ok_inj i1Run, vVal]; rfl
      obtain ⟨th, thRun, capRun⟩ := bind_ok_inv capRun
      have thVal := TcpLayerCongestion.max64_val thRun
      obtain ⟨⟨alg, w⟩, wRun, capRun⟩ := bind_ok_inv capRun
      have wFacts : alg = row.settings.algorithm ∧ w.val = (match row.settings.algorithm with
          | .Reno => max (row.congestion.cwnd.val / 2) row.congestion.mss.val
          | .Cubic => if row.congestion.cwnd.val > row.congestion.mss.val
            then row.congestion.cwnd.val - 1 else row.congestion.cwnd.val) := by
        change (match row.settings.algorithm with
          | .Reno => _
          | .Cubic => _) = ok (alg, w) at wRun
        have mssEq : entered.incarnation.congestion.mss = row.congestion.mss := thresholdFacts.1
        cases algorithm : row.settings.algorithm <;> rw [algorithm] at wRun
        · obtain ⟨q, qRun, wRun⟩ := bind_ok_inv wRun
          obtain ⟨m, mRun, wRun⟩ := bind_ok_inv wRun
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj wRun)
          refine ⟨rfl, ?_⟩
          have mVal := TcpLayerCongestion.max64_val mRun
          obtain ⟨q', qRun', qVal'⟩ := UScalar.div_spec (x := row.incarnation.congestion.cwnd)
            (y := 2#u64) (by decide)
          rw [qRun'] at qRun
          obtain rfl := ok_inj qRun
          rw [mVal, qVal', mssEq]; rfl
        · obtain ⟨d, dRun, wRun⟩ := bind_ok_inv wRun
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj wRun)
          refine ⟨rfl, ?_⟩
          rw [mssEq] at dRun
          by_cases big : row.incarnation.congestion.cwnd > row.incarnation.congestion.mss
          · simp only [big, ↓reduceIte] at dRun
            have bigv : row.congestion.cwnd.val > row.congestion.mss.val := big
            have bigi : row.incarnation.congestion.cwnd.val > row.incarnation.congestion.mss.val := big
            obtain ⟨d', dRun', dVal'⟩ := ok_of_spec (UScalar.sub_spec
              (x := row.incarnation.congestion.cwnd) (y := 1#u64) (by
                change 1 ≤ row.incarnation.congestion.cwnd.val; omega))
            rw [dRun'] at dRun
            rw [← ok_inj dRun, dVal'.1]
            simp only [bigv, ↓reduceIte]; rfl
          · simp only [big, ↓reduceIte] at dRun
            have smallv : ¬ row.congestion.cwnd.val > row.congestion.mss.val := big
            rw [← ok_inj dRun]
            simp only [smallv, ↓reduceIte]
      obtain ⟨s2, s2Run, capRun⟩ := bind_ok_inv capRun
      obtain ⟨s3, s3Run, capRun⟩ := bind_ok_inv capRun
      have s2Val := TcpLayerCongestion.min64_val s2Run
      have s3Val := TcpLayerCongestion.min64_val s3Run
      obtain rfl := (ok_inj capRun).symm
      have algEq : ({ row.settings with algorithm := alg } : conn.Settings) = row.settings := by
        rw [wFacts.1]
      refine ⟨rfl, rfl, algEq, rfl, rfl, ?_, ?_, (fun _ => ⟨?_, ?_⟩), rfl⟩
      · change s2.val ≤ capped.ssthresh.val
        rw [s2Val]; exact Nat.min_le_left _ _
      · change s3.val ≤ s2.val
        rw [s3Val]; exact Nat.min_le_left _ _
      · change s2.val ≤ _
        rw [s2Val, thVal, iVal, i1Val]
        exact (Nat.min_le_right _ _).trans (le_of_eq rfl)
      · change s3.val ≤ _
        rw [s3Val, ← wFacts.2]; exact Nat.min_le_right _ _
  obtain ⟨c1sacked, c1send, c1settings, c1state, c1shape, c1ss, c1cw, c1cap, c1cc⟩ := capFacts
  -- the ECN-Echo clamp
  have eceFacts : self2.sacked = row.sacked ∧ self2.send = row.send ∧
      self2.settings = row.settings ∧ self2.state = row.state ∧
      self2.congestion =
        { capped with cwnd := self2.congestion.cwnd, ssthresh := self2.congestion.ssthresh } ∧
      self2.congestion.ssthresh.val ≤ self1.congestion.ssthresh.val ∧
      self2.congestion.cwnd.val ≤ self1.congestion.cwnd.val ∧
      self2.congestion.cwnd.val ≤ self2.congestion.ssthresh.val ∧ self2.cc = cc := by
    cases ece
    · simp only [Bool.false_eq_true, ↓reduceIte] at eceRun
      obtain rfl := (ok_inj eceRun).symm
      exact ⟨c1sacked, c1send, c1settings, c1state, c1shape, le_rfl, le_rfl, c1cw, c1cc⟩
    · simp only [↓reduceIte] at eceRun
      obtain ⟨cwnd, minRun, eceRun⟩ := bind_ok_inv eceRun
      obtain rfl := (ok_inj eceRun).symm
      have cwndVal := TcpLayerCongestion.min64_val minRun
      -- the clamp lowers cwnd only: cwnd <= self1's cwnd <= self1's ssthresh, kept
      refine ⟨c1sacked, c1send, c1settings, c1state, ?_, le_rfl, ?_, ?_, c1cc⟩
      · have c1shape' : self1.incarnation.congestion = _ := c1shape
        change { self1.incarnation.congestion with cwnd := cwnd } = _
        rw [c1shape']
      · change cwnd.val ≤ _
        rw [cwndVal]
        exact Nat.min_le_left _ _
      · change cwnd.val ≤ self1.incarnation.congestion.ssthresh.val
        rw [cwndVal]
        exact (Nat.min_le_left _ _).trans c1cw
  obtain ⟨c2sacked, c2send, c2settings, c2state, c2shape, c2ss, c2cw, c2win, c2cc⟩ := eceFacts
  -- clearing Limited Transmit keeps the congestion state
  have clearFacts : self3.sacked = self2.sacked ∧ self3.send = self2.send ∧
      self3.settings = self2.settings ∧ self3.state = self2.state ∧
      self3.congestion = self2.congestion ∧ self3.cc = cc := by
    unfold conn.Conn.clear_limited_transmit at clearRun
    simp only [lift, bind_ok] at clearRun
    split at clearRun <;> rw [← ok_inj clearRun] <;> exact ⟨rfl, rfl, rfl, rfl, rfl, c2cc⟩
  obtain ⟨budget, budgetShape⟩ := TcpLayerTopCloseArriveCcSpec.init_recovery_budget_total_spec
    iR iM eR eM
    { self3 with
      incarnation.congestion := { self3.incarnation.congestion with
        recovery := congestion.Recovery.Fast, recover := rec },
      incarnation.send_cold := { self3.incarnation.send_cold with
        loss_flight := flight, sack_resent := 0#u64 } }
    flight row.incarnation.send.una row.incarnation.send.max
  rw [budgetShape] at budgetRun
  have e4 := ok_inj budgetRun
  replace run := (TcpLayerArrive.sack_entry_refresh iR iM eR eM self4 row.incarnation.send.max).symm.trans run
  obtain ⟨mask, maskRun, -⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec iR iM eR eM
    { self4 with
      incarnation.resend := conn.Resend.First,
      incarnation.ecn := TcpLayerArrive.sackEntryEcn self4.incarnation.agreed.ecn
        self4.incarnation.ecn row.incarnation.send.max }
  rw [maskRun] at run
  obtain rfl := (ok_inj run).symm
  subst e4
  refine ⟨clearFacts.1.trans c2sacked, clearFacts.2.1.trans c2send,
    clearFacts.2.2.1.trans c2settings, clearFacts.2.2.2.1.trans c2state, Or.inr ⟨?_, ?_⟩⟩
  swap
  · change self3.cc.cubic.epoch_active = false ∨
      (row.settings.algorithm = .Reno ∧ self3.cc.cubic = row.cc.cubic)
    rw [clearFacts.2.2.2.2.2]
    exact epochStep
  have notReached : row.congestion.recover.val ≤ row.send.una.val - 1 := by
    have : ¬ prev.val < row.congestion.recover.val := reached
    rw [prevVal] at this; exact Nat.le_of_not_lt this
  have flying : row.send.una.val < row.send.max.val := by
    have : ¬ row.send.max.val ≤ row.send.una.val := empty
    omega
  have lost : row.send.una.val < edge.val := by
    have : ¬ edge.val ≤ row.send.una.val := atEdge
    omega
  have cong3 := clearFacts.2.2.2.2.1
  refine ⟨hr, notReached, flying, ⟨edge, edgeRun, lost⟩, rfl, ?_, ?_, ?_, ?_, fun cap => ?_⟩
  · change self3.congestion.mss = _
    rw [cong3, c2shape]; exact thresholdFacts.1
  · change rec.val = _; exact recVal
  · change self3.congestion.ssthresh.val ≤ _
    rw [cong3]
    refine c2ss.trans (c1ss.trans (thresholdFacts.2.trans ?_))
    rw [start.2, dataVal, flightVal]
  · change self3.congestion.cwnd.val ≤ self3.congestion.ssthresh.val
    rw [cong3]; exact c2win
  · obtain ⟨capSs, capCw⟩ := c1cap cap
    change self3.congestion.ssthresh.val ≤ _ ∧ self3.congestion.cwnd.val ≤ _
    rw [cong3]
    exact ⟨c2ss.trans capSs, c2cw.trans capCw⟩

theorem enter_sack_recovery_cong {row next : conn.Conn B E} {ece : Bool}
    (hmss : row.congestion.mss.val ≤ 65535)
    {ended : Bool} (run : arrive.Conn.enter_sack_recovery iR iM eR eM row ece ended = ok next) :
    next.sacked = row.sacked ∧ next.send = row.send ∧ next.settings = row.settings ∧
    next.state = row.state ∧ (next = row ∨ SackEntryCong (eR := eR) (eM := eM) row row.sacked next.congestion) := by
  obtain ⟨sacked, send, settings, state, step⟩ := enter_sack_recovery_cong_with_epoch hmss run
  exact ⟨sacked, send, settings, state, step.imp_right And.left⟩

#print axioms enter_sack_recovery_cong

end SackEntry

/-! ## The congestion state after the ACK check on the same-ACK slice -/

section AckCongestion

open TcpLayerArrive (bind_ok_inv ok_inj)

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

theorem refresh_cold_mask_cong {x d : conn.Conn B E}
    (h : conn.Conn.refresh_cold_mask iR iM eR eM x = ok d) : d.congestion = x.congestion := by
  obtain ⟨mask, hm, -⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec iR iM eR eM x
  rw [hm] at h
  rw [← ok_inj h]

/-- `handle_ece` (RFC 3168 section 6.1.2) keeps the cold send state and SND.MAX,
and leaves `round_end` as it was or at SND.MAX. -/
theorem handle_ece_round_cold {c d : conn.Conn B E} (hmss : c.congestion.mss.val ≤ 65535)
    (h : arrive.Conn.handle_ece iR iM eR eM c = ok d) :
    (d.congestion.round_end = c.congestion.round_end ∨ d.congestion.round_end = c.send.max) ∧
    d.send_cold = c.send_cold ∧ d.send.max = c.send.max := by
  obtain ⟨d', hd', hshape, -⟩ := TcpLayerTopDataCong.arrive_handle_ece_spec iR iM eR eM c hmss
  rw [hd'] at h
  obtain rfl := ok_inj h
  have hcold : d'.send_cold = c.send_cold ∧ d'.send.max = c.send.max := by
    rw [hshape]; exact ⟨rfl, rfl⟩
  refine ⟨?_, hcold⟩
  unfold arrive.Conn.handle_ece at hd'
  rw [TcpLayerTier1.eceDataEnd_read, bind_ok] at hd'
  split at hd'
  · rw [← ok_inj hd']; exact Or.inl rfl
  · obtain ⟨fl, -, hd'⟩ := bind_ok_inv hd'
    split at hd'
    · obtain ⟨i, -, hd'⟩ := bind_ok_inv hd'
      obtain ⟨at_, -, hd'⟩ := bind_ok_inv hd'
      obtain ⟨self1, h1, hd'⟩ := bind_ok_inv hd'
      have hmax1 : self1.send.max = c.send.max := by
        split at h1
        · have e := (TcpLayerArrive.set_retransmit_frame iR iM eR eM _ _ _ h1).2.2
          exact congrArg conn.Sending.max e
        · rw [← ok_inj h1]
      obtain ⟨⟨i1, cc⟩, -, hd'⟩ := bind_ok_inv hd'
      dsimp only at hd'
      rw [refresh_cold_mask_cong (iR := iR) (iM := iM) (eR := eR) (eM := eM) hd']
      exact Or.inr hmax1
    · obtain ⟨⟨i, i1, i2, i3, r, i4, i5, r1, cb⟩, hm, hd'⟩ := bind_ok_inv hd'
      have hr4 : i4 = c.congestion.round_end ∨ i4 = c.send.max := by
        split at hm
        · iterate 5 (obtain ⟨_, _, hm⟩ := bind_ok_inv hm)
          have e := ok_inj hm
          simp only [Prod.mk.injEq] at e
          exact Or.inr e.2.2.2.2.2.1.symm
        · obtain ⟨⟨c1, cb1⟩, hc1, hm⟩ := bind_ok_inv hm
          iterate 2 (obtain ⟨_, _, hm⟩ := bind_ok_inv hm)
          have e := ok_inj hm
          simp only [Prod.mk.injEq] at e
          obtain ⟨c1', cb1', hrun, -, -, -, -, hround, -⟩ :=
            TcpLayerTopCloseArriveAckSpec.cubic_on_ece_total_spec c.congestion c.cc.cubic fl hmss
          rw [hrun] at hc1
          obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hc1)
          rw [← e.2.2.2.2.2.1, hround]
          exact Or.inl rfl
      dsimp only at hd'
      rw [refresh_cold_mask_cong (iR := iR) (iM := iM) (eR := eR) (eM := eM) hd']
      exact hr4

/-- For CUBIC, an ECE cut ends the epoch. Pacing at one segment keeps its
state and congestion window. -/
theorem handle_ece_epoch {c d : conn.Conn B E}
    (run : arrive.Conn.handle_ece iR iM eR eM c = ok d) :
    d.cc.cubic.epoch_active = false ∨
      (d.cc.cubic = c.cc.cubic ∧ (c.settings.algorithm = .Cubic → d.congestion.cwnd = c.congestion.cwnd)) := by
  unfold arrive.Conn.handle_ece at run
  rw [TcpLayerTier1.eceDataEnd_read, bind_ok] at run
  split at run
  · rw [← ok_inj run]
    exact Or.inr ⟨rfl, fun _ => rfl⟩
  · obtain ⟨flight, _, run⟩ := bind_ok_inv run
    split at run
    · obtain ⟨_, _, run⟩ := bind_ok_inv run
      obtain ⟨_, _, run⟩ := bind_ok_inv run
      obtain ⟨paced, pacedRun, run⟩ := bind_ok_inv run
      have kept : paced.cc = c.cc ∧ paced.congestion = c.congestion := by
        split at pacedRun
        · unfold conn.Conn.set_retransmit at pacedRun
          obtain ⟨_, _, pacedRun⟩ := bind_ok_inv pacedRun
          rw [← ok_inj pacedRun]
          exact ⟨rfl, rfl⟩
        · rw [← ok_inj pacedRun]
          exact ⟨rfl, rfl⟩
      obtain ⟨⟨threshold, cc⟩, selected, run⟩ := bind_ok_inv run
      have heldCc : cc = paced.cc := by
        cases algorithm : c.settings.algorithm <;> rw [algorithm] at selected
        · iterate 3 (obtain ⟨_, _, selected⟩ := bind_ok_inv selected)
          exact (Prod.mk.inj (ok_inj selected)).2.symm
        · obtain ⟨⟨_, _⟩, _, selected⟩ := bind_ok_inv selected
          obtain ⟨_, _, selected⟩ := bind_ok_inv selected
          exact (Prod.mk.inj (ok_inj selected)).2.symm
      dsimp only at run
      obtain ⟨_, shape⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ _ run
      refine Or.inr ⟨?_, ?_⟩
      · rw [shape]
        exact congrArg conn.Cc.cubic (heldCc.trans kept.1)
      · intro _
        rw [shape]
        change paced.congestion.cwnd = c.congestion.cwnd
        exact congrArg congestion.Congestion.cwnd kept.2
    · obtain ⟨⟨_, _, _, _, _, _, _, _, cc⟩, selected, run⟩ := bind_ok_inv run
      dsimp only at run
      obtain ⟨_, shape⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ _ run
      cases algorithm : c.settings.algorithm <;> rw [algorithm] at selected
      · iterate 5 (obtain ⟨_, _, selected⟩ := bind_ok_inv selected)
        have fields := ok_inj selected
        simp only [Prod.mk.injEq] at fields
        refine Or.inr ⟨?_, fun impossible => by cases impossible⟩
        rw [shape]
        show cc.cubic = c.cc.cubic
        rw [← fields.2.2.2.2.2.2.2.2]
      · obtain ⟨⟨reduced, cb⟩, cut, selected⟩ := bind_ok_inv selected
        obtain ⟨_, _, selected⟩ := bind_ok_inv selected
        obtain ⟨_, _, selected⟩ := bind_ok_inv selected
        have fields := ok_inj selected
        simp only [Prod.mk.injEq] at fields
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, stopped⟩ :=
          TcpLayerCubic.cubic_on_ece_rfc c.congestion reduced c.cc.cubic cb flight cut
        apply Or.inl
        rw [shape]
        show cc.cubic.epoch_active = false
        rw [← fields.2.2.2.2.2.2.2.2]
        exact stopped

/-- A duplicate ACK outside fast recovery either ends the epoch on loss or
keeps both the CUBIC state and congestion window. -/
theorem cubic_duplicate_ack_epoch {c d : congestion.Congestion} {cb db : congestion.Cubic}
    {flight una next : U64} {resend : conn.Resend}
    (run : congestion.cubic_duplicate_ack c cb flight una next = ok (d, db, resend))
    (notFast : c.recovery ≠ .Fast) :
    db.epoch_active = false ∨
      (db = cb ∧ d.cwnd = c.cwnd ∧ d.recovery = c.recovery) := by
  obtain ⟨entry, _, count, covered⟩ :=
    TcpLayerCubic.cubic_duplicate_ack_rfc c d cb db flight una next resend run
  by_cases third : c.duplicate_acks.val + 1 = 3
  · by_cases starts : c.recover.val < una.val - 1
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, stopped⟩ := entry notFast third starts
      exact Or.inl stopped
    · obtain ⟨_, cwnd, _, recovery, _, epoch⟩ := covered notFast third starts
      exact Or.inr ⟨epoch, cwnd, recovery⟩
  · obtain ⟨_, cwnd, _, recovery, epoch⟩ := count notFast third
    exact Or.inr ⟨epoch, cwnd, recovery⟩

theorem update_window_scaled_cong_with_epoch {x d : conn.Conn B E} {p a w : U64}
    (h : arrive.Conn.update_window_scaled iR iM eR eM x p a w = ok d) :
    d.congestion = x.congestion ∧ d.sacked = x.sacked ∧ d.send_cold = x.send_cold ∧ d.cc = x.cc := by
  unfold arrive.Conn.update_window_scaled at h
  iterate 4 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
  split at h <;> (rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl⟩)

theorem update_window_scaled_cong {x d : conn.Conn B E} {p a w : U64}
    (h : arrive.Conn.update_window_scaled iR iM eR eM x p a w = ok d) :
    d.congestion = x.congestion ∧ d.sacked = x.sacked ∧ d.send_cold = x.send_cold := by
  obtain ⟨congestion, sacked, cold, _⟩ := update_window_scaled_cong_with_epoch h
  exact ⟨congestion, sacked, cold⟩

theorem zwp_acked_cong_with_epoch {x d : conn.Conn B E}
    (h : alive.Conn.zwp_acked iR iM eR eM x = ok d) :
    d.congestion = x.congestion ∧ d.sacked = x.sacked ∧ d.send_cold = x.send_cold ∧ d.cc = x.cc := by
  obtain ⟨_, hrun, fields, -⟩ := TcpLayerTopCloseArriveSyncSpec.zwp_acked_frame_spec iR iM eR eM x
  rw [hrun] at h
  rw [← ok_inj h, fields]; exact ⟨rfl, rfl, rfl, rfl⟩

theorem zwp_acked_cong {x d : conn.Conn B E}
    (h : alive.Conn.zwp_acked iR iM eR eM x = ok d) :
    d.congestion = x.congestion ∧ d.sacked = x.sacked ∧ d.send_cold = x.send_cold := by
  obtain ⟨congestion, sacked, cold, _⟩ := zwp_acked_cong_with_epoch h
  exact ⟨congestion, sacked, cold⟩

theorem take_window_cong_with_epoch {x d : conn.Conn B E} {p u a w : U64}
    (h : arrive.Conn.take_window iR iM eR eM x p u a w = ok d) :
    d.congestion = x.congestion ∧ d.sacked = x.sacked ∧ d.send_cold = x.send_cold ∧ d.cc = x.cc := by
  unfold arrive.Conn.take_window at h
  obtain ⟨y, hy, h⟩ := bind_ok_inv h
  have a1 := update_window_scaled_cong_with_epoch hy
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · have a2 := zwp_acked_cong_with_epoch h
      exact ⟨a2.1.trans a1.1, a2.2.1.trans a1.2.1, a2.2.2.1.trans a1.2.2.1, a2.2.2.2.trans a1.2.2.2⟩
    · rw [← ok_inj h]; exact a1
  · rw [← ok_inj h]; exact a1

theorem take_window_cong {x d : conn.Conn B E} {p u a w : U64}
    (h : arrive.Conn.take_window iR iM eR eM x p u a w = ok d) :
    d.congestion = x.congestion ∧ d.sacked = x.sacked ∧ d.send_cold = x.send_cold := by
  obtain ⟨congestion, sacked, cold, _⟩ := take_window_cong_with_epoch h
  exact ⟨congestion, sacked, cold⟩

/-- `after_ack` returning `.Go` keeps the congestion state, the scoreboard and
the cold send fields in every state: it keeps the row, or moves FIN-WAIT-1 to
FIN-WAIT-2 (state, idle timers) or CLOSING to TIME-WAIT (state, timers); only
the LAST-ACK close (`.Drop`) rewrites more. -/
theorem after_ack_cong_with_epoch {x d : conn.Conn B E}
    (h : arrive.Conn.after_ack iR iM eR eM x = ok (.Go, d)) :
    d.congestion = x.congestion ∧ d.sacked = x.sacked ∧ d.send_cold = x.send_cold ∧ d.cc = x.cc := by
  obtain ⟨nextStep, out, eqRun, noFin, fin⟩ := TcpLayerTopCloseArriveSpec.after_ack_spec iR iM eR eM x
  rw [h] at eqRun
  obtain ⟨hstep, rfl⟩ := Prod.mk.inj (ok_inj eqRun)
  by_cases acked : (match x.send.fin with | .Sent at' => x.send.una.val > at'.val | _ => false)
  · obtain ⟨finWait, closing, lastAck, other⟩ := fin acked
    by_cases isFinWait : x.state = .FinWait1
    · obtain ⟨_, off, on⟩ := finWait isFinWait
      cases idle : x.incarnation.idle with
      | Off => rw [off idle]; exact ⟨rfl, rfl, rfl, rfl⟩
      | On =>
        obtain ⟨_, _, rfl, _, _⟩ := on idle
        exact ⟨rfl, rfl, rfl, rfl⟩
    · by_cases isClosing : x.state = .Closing
      · obtain ⟨_, _, rfl, _⟩ := closing isClosing
        exact ⟨rfl, rfl, rfl, rfl⟩
      · by_cases isLastAck : x.state = .LastAck
        · have hdrop := (lastAck isLastAck).1
          rw [← hstep] at hdrop
          cases hdrop
        · rw [(other isFinWait isClosing isLastAck).2]
          exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [(noFin acked).2]
    exact ⟨rfl, rfl, rfl, rfl⟩

theorem after_ack_cong {x d : conn.Conn B E}
    (h : arrive.Conn.after_ack iR iM eR eM x = ok (.Go, d)) :
    d.congestion = x.congestion ∧ d.sacked = x.sacked ∧ d.send_cold = x.send_cold := by
  obtain ⟨congestion, sacked, cold, _⟩ := after_ack_cong_with_epoch h
  exact ⟨congestion, sacked, cold⟩

/-- The row the duplicate stage leaves, before the SACK entry check, against
the row the ACK check started from: SND.UNA, SND.MAX, the settings and the
previous loss window kept, with congestion state `c3` and scoreboard
`sacked`. -/
def PreEntry (c r3 : conn.Conn B E) (c3 : congestion.Congestion) (sacked : assemble.Runs E) :
    Prop :=
  r3.send.una = c.send.una ∧ r3.send.max = c.send.max ∧ r3.settings = c.settings ∧
  r3.congestion = c3 ∧
  r3.send_cold.prev_loss_start = c.send_cold.prev_loss_start ∧
  r3.send_cold.prev_loss_end = c.send_cold.prev_loss_end ∧ r3.sacked = sacked ∧
  r3.send.iss = c.send.iss ∧ r3.send.fin = c.send.fin ∧
  r3.send_cold.largest_flight_segment = c.send_cold.largest_flight_segment

open TcpLayerTopCloseArriveUnaSpec (DuplicateFirstGuard) in
/-- The congestion state the ACK check leaves on an ESTABLISHED, FIN-WAIT-1,
FIN-WAIT-2, CLOSE-WAIT, CLOSING or LAST-ACK row whose SEG.ACK (lifted to `a`) does not pass SND.UNA: the same
ACK or an old one. Only `a = SND.UNA` reaches the duplicate stage and the SACK
entry. The ECN-Echo step's state `cg` only lowers
(`EceAckFrame`). The duplicate stage leaves `c3`: for a segment that
`duplicate` handles (no text, no FIN, data in flight, the last window heard)
and that starts no fast retransmit (`DupFirstGuard` fails on `cg`), a quiet
duplicate step; for such a segment that does start it (`DupFirstGuard` holds), a
row in fast recovery (the last conjunct); for every other segment `cg` with cwnd
at most lowered. Then
the SACK check (RFC 6675 section 5) either keeps `c3`, or enters fast
recovery from the duplicate stage's row (`PreEntry`, `SackEntryCong`): a
loss reaction. Read from the translated `arrive_ack_with`. -/
theorem same_ack_congestion (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.send.una.val c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val)
    (hwf : TcpLayerTopInv.CongestionWf c.congestion c.cc.cubic)
    (hcms : TcpLayerTopInv.ColdMaskSound c)
    (hfloor : seq.CYCLE.val ≤ c.send.una.val) (hceil : c.send.max.val ≤ seq.LIMIT.val)
    (hopen : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, c2))
    {a : U64} (hlift : seq.lift_seq c.send.una seg.ack = ok a)
    (hle : a.val ≤ c.send.una.val) :
    ∃ cg c3 : congestion.Congestion,
      TcpLayerTopCloseArriveAckSpec.EceAckFrame c.congestion cg ∧
      (cg.round_end = c.congestion.round_end ∨ cg.round_end = c.send.max) ∧
      (a = c.send.una → c.send.iss.val < c.send.una.val → (seg.text = 0#usize ∧ ((seg.flags &&& arrive.FIN) != 0#u8) = false ∧
          c.send.una.val < c.send.max.val ∧ c.has_rx_ack_window = true ∧
          c.last_rx_ack_window = seg.window) →
        ¬ TcpLayerTopCloseArriveCcSpec.DupFirstGuard cg c.send.una → DupQuiet cg c3) ∧
      ((a = c.send.una → c.send.iss.val < c.send.una.val → ¬ (seg.text = 0#usize ∧ ((seg.flags &&& arrive.FIN) != 0#u8) = false ∧
          c.send.una.val < c.send.max.val ∧ c.has_rx_ack_window = true ∧
          c.last_rx_ack_window = seg.window)) →
        c3 = { cg with cwnd := c3.cwnd } ∧ c3.cwnd.val ≤ cg.cwnd.val) ∧
      ((c2.congestion = c3 ∧
          (¬ (a = c.send.una ∧ seg.text = 0#usize ∧
            ((seg.flags &&& arrive.FIN) != 0#u8) = false ∧
            c.send.una.val < c.send.max.val ∧ c.has_rx_ack_window = true ∧
            c.last_rx_ack_window = seg.window ∧
            TcpLayerTopCloseArriveCcSpec.DupFirstGuard cg c.send.una) → ColdFrame c c2)) ∨
        ∃ r3 : conn.Conn B E, a = c.send.una ∧ PreEntry c r3 c3 c2.sacked ∧
          SackEntryCong (eR := eR) (eM := eM) r3 c2.sacked c2.congestion ∧
          ∃ (d : conn.Conn B E) (ece adv : Bool),
            arrive.Conn.enter_sack_recovery iR iM eR eM r3 ece adv = ok d ∧
            c2.congestion = d.congestion ∧ c2.send_cold = d.send_cold) ∧
      (∃ mw : U64, (((¬ (sack_len > 0#u8) ∨ c.agreed.sack = conn.Sack.Off) ∧ c2.sacked = c.sacked) ∨
          (c.agreed.sack = conn.Sack.On ∧ ∃ (inspect learned : Bool) (c1 : conn.Conn B E),
            arrive.Conn.ingest_sack_blocks iR iM eR eM
              ({ c with incarnation.send := { c.send with max_window := mw }, recovery_exit := none } : conn.Conn B E)
              sack sack_len inspect = ok (learned, c1) ∧ c2.sacked = c1.sacked))) ∧
      (((seg.flags &&& arrive.FIN) != 0#u8) = true →
        c2.congestion.recovery = c.congestion.recovery → SackRoundRead c c2) ∧
      (c.congestion.recovery ≠ .Fast → c2.congestion.recovery = c.congestion.recovery →
        SackRoundRead c c2) ∧
      (a.val < c.send.una.val →
        (c.cc.cubic.epoch_active = true → c.settings.algorithm = .Cubic) →
        c2.cc.cubic.epoch_active = true →
        c2.cc.cubic = c.cc.cubic ∧ c2.congestion.cwnd = c.congestion.cwnd ∧
        c2.congestion.recovery = c.congestion.recovery) ∧
      (a = c.send.una → c.send.iss.val < c.send.una.val → (seg.text = 0#usize ∧
          ((seg.flags &&& arrive.FIN) != 0#u8) = false ∧
          c.send.una.val < c.send.max.val ∧ c.has_rx_ack_window = true ∧
          c.last_rx_ack_window = seg.window) →
        TcpLayerTopCloseArriveCcSpec.DupFirstGuard cg c.send.una → c3.recovery = .Fast) ∧
      (a.val < c.send.una.val → SackRoundRead c c2) ∧
      (a = c.send.una → c2.congestion.recovery = c.congestion.recovery →
        (c.congestion.repair = .Sack → c.agreed.sack = .On) → SackRoundRead c c2) := by
  have openState : c.incarnation.state = .Established ∨ c.incarnation.state = .FinWait1 ∨
      c.incarnation.state = .FinWait2 ∨ c.incarnation.state = .CloseWait ∨
      c.incarnation.state = .Closing ∨ c.incarnation.state = .LastAck := hopen
  -- SEG.ACK does not pass SND.UNA
  have hna : ¬ (c.incarnation.send.una < a) := fun h =>
    absurd (show c.send.una.val < a.val from h) (Nat.not_lt.mpr hle)
  unfold arrive.Conn.arrive_ack_with at hgo
  rw [hlift, bind_ok] at hgo
  obtain ⟨low, -, hgo⟩ := bind_ok_inv hgo
  split at hgo
  · cases (Prod.mk.inj (ok_inj hgo)).1
  -- the state match: not SYN-RECEIVED, so the row keeps its own state
  obtain ⟨⟨state, synReceived⟩, stateRead, hgo⟩ := bind_ok_inv hgo
  have sameState : (state, synReceived) = (c.incarnation.state, false) := by
    rcases openState with read | read | read | read | read | read <;>
      rw [read] at stateRead ⊢ <;> exact (ok_inj stateRead).symm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj sameState
  simp only [bind_ok, uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    Bool.false_or, hna, decide_false, Bool.and_false] at hgo
  -- `accept_ack` on the row with its own state
  have hc : ({ c with incarnation.state := c.incarnation.state } : conn.Conn B E) = c := rfl
  rw [hc] at hgo
  unfold arrive.Conn.accept_ack at hgo
  obtain ⟨i, -, hgo⟩ := bind_ok_inv hgo
  obtain ⟨offered, -, hgo⟩ := bind_ok_inv hgo
  obtain ⟨mw, -, hgo⟩ := bind_ok_inv hgo
  -- the TIME-WAIT match: not TIME-WAIT
  obtain ⟨⟨state, timeWait⟩, stateRead, hgo⟩ := bind_ok_inv hgo
  have sameState : (state, timeWait) = (c.incarnation.state, false) := by
    rcases openState with read | read | read | read | read | read <;>
      rw [read] at stateRead ⊢ <;> exact (ok_inj stateRead).symm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj sameState
  simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hgo
  obtain ⟨⟨s1, b1⟩, hs1, hgo⟩ := bind_ok_inv hgo
  have hs1e : s1 = c.agreed.sack := by
    cases hk : c.agreed.sack <;> rw [hk] at hs1 <;> exact (Prod.mk.inj (ok_inj hs1)).1.symm
  subst hs1e
  have sackFlag : b1 = true → c.agreed.sack = .On := by
    intro flag
    cases read : c.agreed.sack with
    | Off =>
      rw [read] at hs1
      have bit := (Prod.mk.inj (ok_inj hs1)).2
      rw [flag] at bit
      cases bit
    | On => rfl
  obtain ⟨⟨self1, newSack⟩, h1, hgo⟩ := bind_ok_inv hgo
  simp only [uncurry_apply_pair] at hgo
  -- the SACK step keeps the congestion state, the window heard, SND.UNA and SND.MAX
  have hself1 : self1.congestion = c.congestion ∧ self1.has_rx_ack_window = c.has_rx_ack_window ∧
      self1.last_rx_ack_window = c.last_rx_ack_window ∧ self1.send.una = c.send.una ∧
      self1.send.max = c.send.max ∧ self1.cc = c.cc ∧ self1.agreed.ecn = c.agreed.ecn ∧
      self1.state = c.state ∧ self1.settings = c.settings ∧
      self1.send_cold.prev_loss_start = c.send_cold.prev_loss_start ∧
      self1.send_cold.prev_loss_end = c.send_cold.prev_loss_end ∧
      TcpLayerTopInv.ColdMaskSound self1 ∧
      TcpLayerSackInv.RunsInv lwE self1.sacked self1.send.una.val self1.send.max.val ∧
      ColdFrame c self1 ∧ SackRoundRead c self1 ∧ self1.send.iss = c.send.iss ∧
      (((¬ (sack_len > 0#u8) ∨ c.agreed.sack = conn.Sack.Off) ∧ self1.sacked = c.sacked) ∨
        (c.agreed.sack = conn.Sack.On ∧ ∃ (inspect learned : Bool) (c1 : conn.Conn B E),
          arrive.Conn.ingest_sack_blocks iR iM eR eM
            ({ c with incarnation.send := { c.send with max_window := mw }, recovery_exit := none } : conn.Conn B E)
            sack sack_len inspect = ok (learned, c1) ∧ self1.sacked = c1.sacked)) := by
    split at h1
    · rename_i taking
      obtain ⟨⟨learned, row1⟩, hing, h1⟩ := bind_ok_inv h1
      have hingKeep := hing
      obtain ⟨l1, sk, segs, mask, hrun, hboard, -, -, hsound⟩ :=
        TcpLayerTopCloseArriveAckSpec.ingest_sack_blocks_total_spec iR iM eR eM lwE
          ({ c with
              incarnation.state := c.incarnation.state,
              incarnation.agreed := { c.agreed with sack := c.agreed.sack },
              incarnation.send := { c.send with max_window := mw }, recovery_exit := none } : conn.Conn B E)
          sack sack_len _ hsacked hlim
      have round := ingest_sack_blocks_round hing
      rw [hrun] at hing
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hing)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h1)
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsound, hboard,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, rfl, ?_⟩
      · rcases round with kept | reset
        · exact Or.inl kept
        · simp only [Bool.and_eq_true] at taking
          exact Or.inr ⟨reset, sackFlag taking.2⟩
      · have flag : c.agreed.sack = conn.Sack.On := by
          simp only [Bool.and_eq_true] at taking
          exact sackFlag taking.2
        exact Or.inr ⟨flag, _, _, _, hingKeep, rfl⟩
    · rename_i notTaking
      have why : ¬ (sack_len > 0#u8) ∨ c.agreed.sack = conn.Sack.Off := by
        cases read : c.agreed.sack with
        | Off => exact Or.inr rfl
        | On =>
          left
          intro pos
          apply notTaking
          rw [read] at hs1
          have bit := (Prod.mk.inj (ok_inj hs1)).2
          rw [← bit]
          simp [pos]
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h1)
      have hrow0 : ({ c with
          incarnation.state := c.incarnation.state,
          incarnation.agreed := { c.agreed with sack := c.agreed.sack },
          incarnation.send := { c.send with max_window := mw }, recovery_exit := none } : conn.Conn B E) =
          { c with incarnation.send := { c.send with max_window := mw }, recovery_exit := none } := rfl
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, hsacked,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, Or.inl rfl, rfl, Or.inl ⟨why, rfl⟩⟩
      rw [hrow0]; exact hcms
  obtain ⟨⟨e, b2⟩, he, hgo⟩ := bind_ok_inv hgo
  have hee : e = self1.agreed.ecn := by
    cases hk : self1.agreed.ecn <;> rw [hk] at he <;> exact (Prod.mk.inj (ok_inj he)).1.symm
  subst hee
  have hs1eta : ({ self1 with incarnation.agreed := { self1.agreed with ecn := self1.agreed.ecn } } :
      conn.Conn B E) = self1 := rfl
  obtain ⟨b3, -, hgo⟩ := bind_ok_inv hgo
  obtain ⟨self2, h2, hgo⟩ := bind_ok_inv hgo
  rw [hs1eta] at h2
  have hwf1 : TcpLayerTopInv.CongestionWf self1.congestion self1.cc.cubic := by
    rw [hself1.1, hself1.2.2.2.2.2.1]; exact hwf
  obtain ⟨-, -, -, -, -, -, -, -, s1set, s1pls, s1ple, s1cms, s1runs, s1cold, s1round, s1iss,
    s1sack⟩ := id hself1
  have eceEpoch : self2.cc.cubic.epoch_active = false ∨
      (self2.cc.cubic = c.cc.cubic ∧
        (c.settings.algorithm = .Cubic → self2.congestion.cwnd = c.congestion.cwnd)) := by
    have cc : self1.cc = c.cc := hself1.2.2.2.2.2.1
    have cwnd : self1.congestion.cwnd = c.congestion.cwnd :=
      congrArg congestion.Congestion.cwnd hself1.1
    split at h2
    · have native := handle_ece_epoch h2
      rwa [cc, cwnd, s1set] at native
    · obtain rfl := ok_inj h2
      exact Or.inr ⟨congrArg conn.Cc.cubic cc, fun _ => cwnd⟩
  -- the ECN-Echo step: only lowers the congestion state
  have hself2 : TcpLayerTopCloseArriveAckSpec.EceAckFrame c.congestion self2.congestion ∧
      self2.has_rx_ack_window = c.has_rx_ack_window ∧
      self2.last_rx_ack_window = c.last_rx_ack_window ∧ self2.send.una = c.send.una ∧
      self2.send.max = c.send.max ∧
      self2.state = c.state ∧ self2.settings = c.settings ∧
      self2.send_cold.prev_loss_start = c.send_cold.prev_loss_start ∧
      self2.send_cold.prev_loss_end = c.send_cold.prev_loss_end ∧
      TcpLayerTopInv.ColdMaskSound self2 ∧
      TcpLayerSackInv.RunsInv lwE self2.sacked self2.send.una.val self2.send.max.val ∧
      TcpLayerTopInv.CongestionWf self2.congestion self2.cc.cubic ∧
      (self2.congestion.round_end = c.congestion.round_end ∨
        self2.congestion.round_end = c.send.max) ∧ ColdFrame c self2 ∧ SackRoundRead c self2 ∧
      self2.send.iss = c.send.iss ∧ self2.sacked = self1.sacked := by
    split at h2
    · have hround := handle_ece_round_cold hwf1.1 h2
      obtain ⟨cm, tm, cg, ecn', cb, hrun, hwf2, -, hsound, -, -, -, -, -, -, -, -, -, hframe⟩ :=
        TcpLayerTopCloseArriveAckSpec.handle_ece_total_frame_spec iR iM eR eM self1 hwf1
      rw [hrun] at h2
      obtain rfl := ok_inj h2
      have h1c : self1.incarnation.congestion = c.congestion := hself1.1
      rw [h1c] at hframe
      have h1c' : self1.congestion = c.congestion := hself1.1
      rw [h1c', hself1.2.2.2.2.1] at hround
      exact ⟨hframe, hself1.2.1, hself1.2.2.1, hself1.2.2.2.1, hself1.2.2.2.2.1,
        hself1.2.2.2.2.2.2.2.1, s1set, s1pls, s1ple, hsound s1cms, s1runs, hwf2, hround.1,
        s1cold.trans (ColdFrame.of_eq hround.2.1),
        s1round.keep (congrArg (·.ep_seg_sent) hround.2.1), s1iss, rfl⟩
    · obtain rfl := ok_inj h2
      exact ⟨by rw [hself1.1]; exact ⟨rfl, rfl, rfl, rfl, le_rfl, le_rfl, rfl⟩, hself1.2.1,
        hself1.2.2.1, hself1.2.2.2.1, hself1.2.2.2.2.1,
        hself1.2.2.2.2.2.2.2.1, s1set, s1pls, s1ple, s1cms, s1runs, hwf1,
        Or.inl (congrArg congestion.Congestion.round_end hself1.1), s1cold, s1round, s1iss, rfl⟩
  obtain ⟨hframe, hhas, hlast, huna, hmax, -, s2set, s2pls, s2ple, s2cms, s2runs,
    s2wf, s2round, s2cold, s2count, hiss, s2sacked⟩ := hself2
  have hkeep1 : self1.send.iss = c.send.iss ∧ self1.send.fin = c.send.fin ∧
      self1.send_cold.largest_flight_segment = c.send_cold.largest_flight_segment := by
    split at h1
    · obtain ⟨⟨learned, row1⟩, hing, h1⟩ := bind_ok_inv h1
      obtain ⟨l1, sk, segs, mask, hrun, -⟩ :=
        TcpLayerTopCloseArriveAckSpec.ingest_sack_blocks_total_spec iR iM eR eM lwE
          ({ c with
              incarnation.state := c.incarnation.state,
              incarnation.agreed := { c.agreed with sack := c.agreed.sack },
              incarnation.send := { c.send with max_window := mw }, recovery_exit := none } : conn.Conn B E)
          sack sack_len _ hsacked hlim
      rw [hrun] at hing
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hing)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h1)
      exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h1)
      exact ⟨rfl, rfl, rfl⟩
  have hkeep2 : self2.send.iss = c.send.iss ∧ self2.send.fin = c.send.fin ∧
      self2.send_cold.largest_flight_segment = c.send_cold.largest_flight_segment := by
    split at h2
    · have hf := TcpLayerArrive.handle_ece_frame iR iM eR eM _ _ h2
      have hc := (handle_ece_round_cold hwf1.1 h2).2.1
      have hs : self2.send = self1.send := hf.2.2
      exact ⟨by rw [hs]; exact hkeep1.1, by rw [hs]; exact hkeep1.2.1,
        by rw [hc]; exact hkeep1.2.2⟩
    · obtain rfl := ok_inj h2
      exact hkeep1
  -- the duplicate stage: SEG.ACK does not pass SND.UNA, so no advance
  obtain ⟨self3, h3, hgo⟩ := bind_ok_inv hgo
  have hnoadv : ((self2.send.una < a) && (a <= self2.send.max)) = false := by
    have hna' : ¬ (c.send.una < a) := hna
    rw [huna]; simp [hna']
  rw [hnoadv] at h3
  simp only [Bool.false_eq_true, ↓reduceIte, TcpLayerTopCloseArriveSpec.arrive_has_spec,
    bind_ok] at h3
  have hmss2 : self2.congestion.mss.val ≤ 65535 := by rw [hframe.1]; exact hwf.1
  -- the duplicate stage's row against the row the ACK check started from
  have hstage : self3.sacked = self2.sacked ∧ self3.congestion.mss.val ≤ 65535 ∧
      (self3.congestion.recovery = .None → PreEntry c self3 self3.congestion self3.sacked) ∧
      (¬ (a = c.send.una ∧ seg.text = 0#usize ∧
          ((seg.flags &&& arrive.FIN) != 0#u8) = false ∧
          c.send.una.val < c.send.max.val ∧ c.has_rx_ack_window = true ∧
          c.last_rx_ack_window = seg.window ∧
          TcpLayerTopCloseArriveCcSpec.DupFirstGuard self2.congestion c.send.una) →
        ColdFrame c self3) ∧
      (c.congestion.recovery ≠ .Fast → self3.congestion.recovery ≠ .Fast →
        self3.send_cold.ep_seg_sent = self2.send_cold.ep_seg_sent) := by
    have pre2 : PreEntry c self2 self2.congestion self2.sacked :=
      ⟨huna, hmax, s2set, rfl, s2pls, s2ple, rfl, hkeep2.1, hkeep2.2.1, hkeep2.2.2⟩
    split at h3
    · rename_i hd
      have hlt : self2.send.una.val < self2.send.max.val := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hd; exact hd.1.2
      obtain ⟨cm, rs, cg', ka, ecn', sc, cb, hrun, hwf3, -, -, -, -, -, -, -, -, -, -, -,
          hfirst, -, -, -⟩ :=
        TcpLayerTopCloseArriveUnaSpec.duplicate_total_cap_spec iR iM eR eM lwE self2 seg.window
          _ newSack s2cms s2runs (by rw [huna]; exact hfloor) hlt (by rw [hmax]; exact hceil) s2wf
      rw [hrun] at h3
      obtain rfl := ok_inj h3
      have hdv := hd
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hdv
      have htext : seg.text = 0#usize := hdv.1.1.1.2
      have hfinb : ((seg.flags &&& arrive.FIN) != 0#u8) = false := by
        cases hx : ((seg.flags &&& arrive.FIN) != 0#u8)
        · rfl
        · simp [hx] at hd
      have hlt' : c.send.una.val < c.send.max.val := by rw [← huna, ← hmax]; exact hlt
      refine ⟨rfl, hwf3.1, ?_⟩
      by_cases hw : self2.has_rx_ack_window = true ∧ self2.last_rx_ack_window = seg.window
      · by_cases hg : TcpLayerTopCloseArriveCcSpec.DupFirstGuard self2.congestion self2.send.una
        · refine ⟨fun hnone => ?_, (fun hng => ?_), fun _ after => ?_⟩
          · have := (hfirst ⟨hw.1, hw.2, hg⟩).2.2.2.2.1
            change cg'.recovery = _ at hnone
            rw [hnone] at this; cases this
          · exfalso; apply hng
            exact ⟨hdv.1.1.1.1.trans huna, htext, hfinb, hlt',
              by rw [← hhas]; exact hw.1, by rw [← hlast]; exact hw.2,
              by rw [← huna]; exact hg⟩
          · exact (after (hfirst ⟨hw.1, hw.2, hg⟩).2.2.2.2.1).elim
        · obtain ⟨-, -, hfr, count, -, -⟩ := duplicate_quiet_same_window hmss2 hw.1 hw.2 hg hrun
          refine ⟨fun _ => ?_, fun _ => s2cold.trans hfr.cold, ?_⟩
          · obtain ⟨-, -, -, f4, f5, -, -, -, -, f10, -⟩ := hfr
            exact ⟨huna, hmax, s2set, rfl, f4.trans s2pls, f5.trans s2ple, rfl, hkeep2.1,
              hkeep2.2.1, f10.trans hkeep2.2.2⟩
          · intro before _
            exact count (fun fast => before (hframe.2.2.1.symm.trans fast))
      · have moved : self2.has_rx_ack_window = false ∨ self2.last_rx_ack_window ≠ seg.window := by
          cases hh : self2.has_rx_ack_window
          · exact Or.inl rfl
          · exact Or.inr (fun hl => hw ⟨hh, hl⟩)
        have fr := duplicate_window_changed_frame moved hrun
        refine ⟨fun hnone => ?_, fun _ => s2cold.trans fr.2.2.2.2.1.cold, ?_⟩
        · have same := fr.1 (by
            intro hfast
            have h := congrArg congestion.Congestion.recovery fr.2.1
            change cg'.recovery = self2.incarnation.congestion.recovery at h
            change cg'.recovery = _ at hnone
            rw [hnone] at h
            change congestion.Recovery.None = self2.incarnation.congestion.recovery at h
            rw [hfast] at h; cases h)
          rw [same]; exact pre2
        · intro before _
          have kept := fr.1 (fun fast => before (hframe.2.2.1.symm.trans fast))
          exact congrArg (fun row : conn.Conn B E => row.send_cold.ep_seg_sent) kept
    · obtain rfl := ok_inj h3
      exact ⟨rfl, hmss2, fun _ => pre2, fun _ => s2cold, fun _ _ => rfl⟩
  -- in fast recovery the duplicate stage keeps fast recovery and ends the round only on time
  have hstageFast (hf : c.congestion.recovery = .Fast) :
      self3.congestion.recovery = .Fast ∧ RoundRepair self2 self3 :=
    dup_stage_fast hmss2 (hframe.2.2.1.trans hf) h3
  -- the SACK entry check, then the rest of the ACK check, which keeps the congestion state
  -- and the scoreboard
  obtain ⟨self4, h4, hgo⟩ := bind_ok_inv hgo
  have hentry : self4.state = self3.state ∧ self4.sacked = self3.sacked ∧
      (self4 = self3 ∨ (a = c.send.una ∧
        SackEntryCong (eR := eR) (eM := eM) self3 self3.sacked self4.congestion ∧
        ∃ ece adv : Bool, arrive.Conn.enter_sack_recovery iR iM eR eM self3 ece adv = ok self4)) := by
    have keep (h : self4 = self3) : self4.state = self3.state ∧ self4.sacked = self3.sacked ∧
        (self4 = self3 ∨ (a = c.send.una ∧
          SackEntryCong (eR := eR) (eM := eM) self3 self3.sacked self4.congestion ∧
          ∃ ece adv : Bool, arrive.Conn.enter_sack_recovery iR iM eR eM self3 ece adv = ok self4)) := by
      subst h; exact ⟨rfl, rfl, Or.inl rfl⟩
    split at h4
    · split at h4
      · rename_i hge
        have haeq : a = c.send.una := by
          have h1 : self2.send.una.val ≤ a.val := hge
          have h2 : self2.send.una.val = c.send.una.val := congrArg UScalar.val huna
          exact UScalar.eq_of_val_eq (by omega)
        split at h4
        · obtain ⟨ksacked, -, -, kstate, kout⟩ := enter_sack_recovery_cong hstage.2.1 h4
          rcases kout with kout | kout
          · exact ⟨kstate, ksacked, Or.inl kout⟩
          · exact ⟨kstate, ksacked, Or.inr ⟨haeq, kout, _, _, h4⟩⟩
        · exact keep (ok_inj h4).symm
      · exact keep (ok_inj h4).symm
    · exact keep (ok_inj h4).symm
  have hrest : c2.congestion = self4.congestion ∧ c2.sacked = self4.sacked ∧
      c2.send_cold = self4.send_cold ∧ c2.cc = self4.cc := by
    obtain ⟨self5, h5, hgo⟩ := bind_ok_inv hgo
    have e5 : self5.congestion = self4.congestion ∧ self5.sacked = self4.sacked ∧
        self5.send_cold = self4.send_cold ∧ self5.cc = self4.cc := by
      split at h5
      · obtain ⟨_, _, h5⟩ := bind_ok_inv h5
        have := take_window_cong_with_epoch h5
        exact this
      · rw [← ok_inj h5]; exact ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨self6, h6, hgo⟩ := bind_ok_inv hgo
    have e6 : self6.congestion = self5.congestion ∧ self6.sacked = self5.sacked ∧
        self6.send_cold = self5.send_cold ∧ self6.cc = self5.cc := by
      split at h6
      · exact zwp_acked_cong_with_epoch h6
      · rw [← ok_inj h6]; exact ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨b4, -, hgo⟩ := bind_ok_inv hgo
    obtain ⟨self7, h7, hgo⟩ := bind_ok_inv hgo
    have e7 : self7.congestion = self6.congestion ∧ self7.sacked = self6.sacked ∧
        self7.send_cold = self6.send_cold ∧ self7.cc = self6.cc := by
      split at h7
      · obtain ⟨idl, w, hrun, -⟩ := TcpLayerTopCloseArriveSpec.arm_idle_general_spec iR iM eR eM self6
        rw [hrun] at h7
        rw [← ok_inj h7]; exact ⟨rfl, rfl, rfl, rfl⟩
      · rw [← ok_inj h7]; exact ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨a1, a2, a3, a4⟩ := after_ack_cong_with_epoch hgo
    exact ⟨a1.trans (e7.1.trans (e6.1.trans e5.1)), a2.trans (e7.2.1.trans (e6.2.1.trans e5.2.1)),
      a3.trans (e7.2.2.1.trans (e6.2.2.1.trans e5.2.2.1)),
      a4.trans (e7.2.2.2.trans (e6.2.2.2.trans e5.2.2.2))⟩
  have oldEpoch (old : a.val < c.send.una.val)
      (before : c.cc.cubic.epoch_active = true → c.settings.algorithm = .Cubic)
      (active : c2.cc.cubic.epoch_active = true) :
      c2.cc.cubic = c.cc.cubic ∧ c2.congestion.cwnd = c.congestion.cwnd ∧
      c2.congestion.recovery = c.congestion.recovery := by
    have neq : a ≠ self2.send.una := by
      rw [huna]
      intro equal
      rw [equal] at old
      exact Nat.lt_irrefl _ old
    have noDup : (((((a = self2.send.una) && (seg.text = 0#usize)) &&
        (¬ ((seg.flags &&& arrive.FIN) != 0#u8))) && (self2.send.max > self2.send.una)) &&
        (self2.send.una > self2.send.iss)) = false := by simp [neq]
    have h3' := h3
    simp only [noDup, Bool.false_eq_true, ↓reduceIte] at h3'
    have same3 : self3 = self2 := (ok_inj h3').symm
    have same4 : self4 = self3 := by
      rcases hentry.2.2 with same | ⟨equal, _⟩
      · exact same
      · rw [equal] at old
        exact (Nat.lt_irrefl _ old).elim
    have epoch : c2.cc = self2.cc := by rw [hrest.2.2.2, same4, same3]
    have cong : c2.congestion = self2.congestion := by rw [hrest.1, same4, same3]
    rw [epoch] at active
    rcases eceEpoch with stopped | ⟨cc, cwnd⟩
    · rw [stopped] at active
      cases active
    · have cubic := before (cc ▸ active)
      exact ⟨(congrArg conn.Cc.cubic epoch).trans cc,
        (congrArg congestion.Congestion.cwnd cong).trans (cwnd cubic),
        (congrArg congestion.Congestion.recovery cong).trans hframe.2.2.1⟩
  have hC : (c2.congestion = self3.congestion ∧
        (¬ (a = c.send.una ∧ seg.text = 0#usize ∧
          ((seg.flags &&& arrive.FIN) != 0#u8) = false ∧
          c.send.una.val < c.send.max.val ∧ c.has_rx_ack_window = true ∧
          c.last_rx_ack_window = seg.window ∧
          TcpLayerTopCloseArriveCcSpec.DupFirstGuard self2.congestion c.send.una) →
          ColdFrame c c2)) ∨
      ∃ r3 : conn.Conn B E, a = c.send.una ∧ PreEntry c r3 self3.congestion c2.sacked ∧
        SackEntryCong (eR := eR) (eM := eM) r3 c2.sacked c2.congestion ∧
        ∃ (d : conn.Conn B E) (ece adv : Bool),
          arrive.Conn.enter_sack_recovery iR iM eR eM r3 ece adv = ok d ∧
          c2.congestion = d.congestion ∧ c2.send_cold = d.send_cold := by
    rcases hentry.2.2 with same | ⟨haeq, entered, ece, adv, hrun⟩
    · left
      refine ⟨by rw [hrest.1, same], fun hng => ?_⟩
      have k := hstage.2.2.2.1 hng
      rw [← same] at k
      exact k.trans (ColdFrame.of_eq hrest.2.2.1)
    · right
      have pre := hstage.2.2.1 entered.1
      refine ⟨self3, haeq, ?_, ?_, self4, ece, adv, hrun, hrest.1, hrest.2.2.1⟩
      · rw [hrest.2.1, hentry.2.1]; exact pre
      · rw [hrest.2.1, hentry.2.1, hrest.1]; exact entered
  have quietRound (before : c.congestion.recovery ≠ .Fast)
      (recovery : c2.congestion.recovery = c.congestion.recovery) : SackRoundRead c c2 := by
    rcases hentry.2.2 with same | ⟨_, entered, -⟩
    · have after : self3.congestion.recovery ≠ .Fast := by
        rw [← same, ← hrest.1, recovery]
        exact before
      exact s2count.keep ((congrArg (·.ep_seg_sent) (hrest.2.2.1.trans
        (congrArg conn.Conn.send_cold same))).trans (hstage.2.2.2.2 before after))
    · have finish := entered.2.2.2.2.1
      rw [← hrest.1, recovery] at finish
      exact (before finish).elim
  have finRound (fin : ((seg.flags &&& arrive.FIN) != 0#u8) = true)
      (recovery : c2.congestion.recovery = c.congestion.recovery) : SackRoundRead c c2 := by
    have noDup : (((((a = self2.send.una) && (seg.text = 0#usize)) &&
        (¬ ((seg.flags &&& arrive.FIN) != 0#u8))) && (self2.send.max > self2.send.una)) &&
        (self2.send.una > self2.send.iss)) = false := by
      simp [fin]
    simp only [noDup, Bool.false_eq_true, ↓reduceIte] at h3
    have beforeEntry : self3 = self2 := (ok_inj h3).symm
    rcases hentry.2.2 with same | ⟨-, entered, -⟩
    · exact s2count.keep (congrArg (·.ep_seg_sent)
        (hrest.2.2.1.trans ((congrArg conn.Conn.send_cold same).trans
          (congrArg conn.Conn.send_cold beforeEntry))))
    · have start := entered.1
      rw [beforeEntry, hframe.2.2.1] at start
      have finish := entered.2.2.2.2.1
      rw [← hrest.1, recovery, start] at finish
      cases finish
  -- an ACK below SND.UNA: no duplicate stage and no SACK entry, so the round's send count is
  -- what the SACK blocks left (`ep_round_check` in fast recovery)
  have oldRound (old : a.val < c.send.una.val) : SackRoundRead c c2 := by
    have neq : a ≠ self2.send.una := by
      rw [huna]
      intro equal
      rw [equal] at old
      exact Nat.lt_irrefl _ old
    have noDup : (((((a = self2.send.una) && (seg.text = 0#usize)) &&
        (¬ ((seg.flags &&& arrive.FIN) != 0#u8))) && (self2.send.max > self2.send.una)) &&
        (self2.send.una > self2.send.iss)) = false := by simp [neq]
    have h3' := h3
    simp only [noDup, Bool.false_eq_true, ↓reduceIte] at h3'
    have same3 : self3 = self2 := (ok_inj h3').symm
    rcases hentry.2.2 with same | ⟨equal, _⟩
    · exact s2count.keep (congrArg (·.ep_seg_sent)
        (hrest.2.2.1.trans ((congrArg conn.Conn.send_cold same).trans
          (congrArg conn.Conn.send_cold same3))))
    · rw [equal] at old
      exact (Nat.lt_irrefl _ old).elim
  -- SEG.ACK = SND.UNA with the recovery state kept: outside fast recovery the round count is
  -- `quietRound`'s; in fast recovery the duplicate stage ends the round only on time, which
  -- reads SACK repair (`ep_round_check` with nothing covered)
  have sameRound (recovery : c2.congestion.recovery = c.congestion.recovery)
      (repairSack : c.congestion.repair = .Sack → c.agreed.sack = .On) : SackRoundRead c c2 := by
    by_cases before : c.congestion.recovery = .Fast
    · obtain ⟨fast3, rep⟩ := hstageFast before
      rcases hentry.2.2 with same4 | ⟨_, entered, -⟩
      · have ep : c2.send_cold.ep_seg_sent = self3.send_cold.ep_seg_sent :=
          congrArg (·.ep_seg_sent) (hrest.2.2.1.trans (congrArg conn.Conn.send_cold same4))
        rcases rep with kept | ⟨zero, sackRep⟩
        · exact s2count.keep (ep.trans kept)
        · unfold SackRoundRead
          exact Or.inr ⟨ep.trans zero,
            repairSack (by rw [← hframe.2.2.2.2.2.2]; exact sackRep)⟩
      · have bad := entered.1.symm.trans fast3
        cases bad
    · exact quietRound before recovery
  have hSack : ∃ mw' : U64, (((¬ (sack_len > 0#u8) ∨ c.agreed.sack = conn.Sack.Off) ∧ c2.sacked = c.sacked) ∨
      (c.agreed.sack = conn.Sack.On ∧ ∃ (inspect learned : Bool) (c1 : conn.Conn B E),
        arrive.Conn.ingest_sack_blocks iR iM eR eM
          ({ c with incarnation.send := { c.send with max_window := mw' }, recovery_exit := none } : conn.Conn B E)
          sack sack_len inspect = ok (learned, c1) ∧ c2.sacked = c1.sacked)) := by
    refine ⟨mw, ?_⟩
    rw [hrest.2.1, hentry.2.1, hstage.1, s2sacked]
    exact s1sack
  -- a duplicate-shaped segment that passes `DupFirstGuard` starts fast recovery
  have hfirst3 : a = c.send.una → c.send.iss.val < c.send.una.val → (seg.text = 0#usize ∧
        ((seg.flags &&& arrive.FIN) != 0#u8) = false ∧
        c.send.una.val < c.send.max.val ∧ c.has_rx_ack_window = true ∧
        c.last_rx_ack_window = seg.window) →
      TcpLayerTopCloseArriveCcSpec.DupFirstGuard self2.congestion c.send.una →
      self3.congestion.recovery = .Fast := by
    intro ha issued hA hg
    obtain ⟨ht, hf, hfl, hh, hl⟩ := hA
    have hd : (((((a = self2.send.una) && (seg.text = 0#usize)) &&
        (¬ ((seg.flags &&& arrive.FIN) != 0#u8))) && (self2.send.max > self2.send.una)) &&
        (self2.send.una > self2.send.iss)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, huna, hmax, hiss, ht, hf, ha]
      exact ⟨⟨⟨⟨trivial, trivial⟩, by simp⟩, hfl⟩, issued⟩
    have h3' := h3
    simp only [hd, ↓reduceIte] at h3'
    have hlt : self2.send.una.val < self2.send.max.val := by rw [huna, hmax]; exact hfl
    obtain ⟨cm, rs, cg', ka, ecn', sc, cb, hrun, -, -, -, -, -, -, -, -, -, -, -, -,
        hfirst, -, -, -⟩ :=
      TcpLayerTopCloseArriveUnaSpec.duplicate_total_cap_spec iR iM eR eM lwE self2 seg.window
        _ newSack s2cms s2runs (by rw [huna]; exact hfloor) hlt (by rw [hmax]; exact hceil) s2wf
    rw [hrun] at h3'
    obtain rfl := ok_inj h3'
    exact (hfirst ⟨hhas.trans hh, hlast.trans hl,
      by rw [huna]; exact hg⟩).2.2.2.2.1
  refine ⟨self2.congestion, self3.congestion, hframe, s2round, ?_⟩
  by_cases hd : (((((a = self2.send.una) && (seg.text = 0#usize)) &&
      (¬ ((seg.flags &&& arrive.FIN) != 0#u8))) && (self2.send.max > self2.send.una)) &&
      (self2.send.una > self2.send.iss)) = true
  · simp only [hd, ↓reduceIte] at h3
    obtain ⟨hmis, hq⟩ := duplicate_quiet hmss2 h3
    refine ⟨fun _ _ hA hg => ?_, fun hA => ?_, hC, hSack, finRound, quietRound, oldEpoch,
      hfirst3, oldRound, fun _ => sameRound⟩
    · rw [← huna] at hg
      exact (hq (by rw [hhas]; exact hA.2.2.2.1) (by rw [hlast]; exact hA.2.2.2.2) hg).1
    · have hdv := hd
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hdv
      refine (fun hmv => ⟨(hmis hmv).2.1, (hmis hmv).2.2.1.1⟩) ?_
      by_contra hboth
      have issued : c.send.iss.val < c.send.una.val := by
        have issued := hdv.2
        rw [hiss, huna] at issued
        exact issued
      apply hA (hdv.1.1.1.1.trans huna) issued
      simp only [not_or, Bool.not_eq_false, ne_eq, Decidable.not_not] at hboth
      refine ⟨hdv.1.1.1.2, ?_, ?_, ?_, ?_⟩
      · cases hx : ((seg.flags &&& arrive.FIN) != 0#u8)
        · rfl
        · simp [hx] at hd
      · have := hdv.1.2; rw [hmax, huna] at this; exact this
      · rw [← hhas]; exact hboth.1
      · rw [← hlast]; exact hboth.2
  · simp only [Bool.eq_false_iff.mpr hd, Bool.false_eq_true, ↓reduceIte] at h3
    have e3 := ok_inj h3
    subst e3
    refine ⟨fun ha issued hA => ?_, fun _ => ⟨rfl, le_rfl⟩, hC, hSack, finRound, quietRound, oldEpoch,
      hfirst3, oldRound, fun _ => sameRound⟩
    exfalso; apply hd
    obtain ⟨ht, hf, hfl, -, -⟩ := hA
    simp only [Bool.and_eq_true, decide_eq_true_eq, huna, hmax, hiss, ht, hf, ha]
    exact ⟨⟨⟨⟨trivial, trivial⟩, by simp⟩, hfl⟩, issued⟩

end AckCongestion

/-! ## The congestion record after the same-ACK receive against the RFC rule -/

section SameAckStep

/-- `CongestionStepOk` for a congestion record right after a processed
arrival that acknowledges nothing new (and its optional urgent report): the
record lowers ssthresh at most to the previous one, and cwnd stays at most
the previous one, or grows by at most one SMSS on a duplicate ACK in fast
recovery or a loss episode. On the third duplicate ACK outside both, the
record must meet RFC 5681 section 3.2 step 2 (`hthird`). -/
theorem congestionStepOk_same_ack {a : Agreed} {trB : List (Entry TcpLayerTopInv.Msg)} {x : Rx} {m : RecvMore}
    {optUrg : Option Nat} {pc c : CongestionVars}
    (hpc : congestionNow trB = some pc) (hnew : acksNew a (proj trB) x = false)
    (hss : c.ssthresh ≤ pc.ssthresh)
    (hcw : c.cwnd ≤ pc.cwnd ∨
      (isDuplicateAck a (proj trB) x = true ∧
        (inRecovery a trB = true ∨ (lossEpisode a trB).1.isSome = true) ∧
        c.cwnd ≤ pc.cwnd + c.smss))
    (hthird : isDuplicateAck a (proj trB) x = true →
      dupAcks a (trB ++ [Entry.received x m]) = 3 → inRecovery a trB = false →
      (lossEpisode a trB).1 = none →
      c.ssthresh ≤ lossThresholdFor (cubicOn trB) (flightSize a (proj trB) - limitedSent a trB)
          c.smss ∧
        c.cwnd ≤ c.ssthresh + 3 * c.smss) :
    let tr := trB ++ Entry.received x m ::
      TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))
    CongestionStepOk a tr (congestionNow tr) c := by
  dsimp only
  have hreact : ∀ e ∈ TcpLayerTopDataProcBurst.optEntry optUrg
      (fun n => Entry.report (Message := TcpLayerTopInv.Msg) x.t (.urgent n)), e.isReaction = true := by
    intro e he
    cases optUrg with
    | none => cases he
    | some n =>
      rw [TcpLayerTopDataProcBurst.optEntry_some, List.mem_singleton] at he
      rw [he]; rfl
  have hcn : congestionNow (trB ++ Entry.received x m ::
      TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))) =
      some pc := by
    have hsplit : trB ++ Entry.received x m ::
        TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)) =
        (trB ++ [Entry.received x m]) ++
          TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)) := by
      simp
    rw [hsplit, (TcpLayerTopDataGeneralGo.urgent_report_loss_prefix a _ x.t optUrg).2.2.2.2.1,
      TcpLayerTopDataProcSnd.congestionNow_snoc_rx, hpc]
  have hlt := TcpLayerTopDataProcTail.lastTrigger_append_head_react trB (Entry.received x m)
    (TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))) rfl hreact
  have hdrop := TcpLayerTopDataProcTail.drop_append_head_react trB (Entry.received x m)
    (TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report (Message := TcpLayerTopInv.Msg) x.t (.urgent n)))
  have htake := TcpLayerTopDataProcTail.take_append_head_react trB (Entry.received x m)
    (TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report (Message := TcpLayerTopInv.Msg) x.t (.urgent n)))
  have htake1 : (trB ++ Entry.received x m ::
      TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))).take
        (trB.length + 1) = trB ++ [Entry.received x m] := by
    rw [show trB ++ Entry.received x m ::
        TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)) =
        (trB ++ [Entry.received x m]) ++
          TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)) by simp]
    rw [List.take_append_of_le_length (by simp), show trB.length + 1 = (trB ++ [Entry.received x m]).length by simp,
      List.take_length]
  have hnocong : (TcpLayerTopDataProcBurst.optEntry optUrg
      (fun n => Entry.report (Message := TcpLayerTopInv.Msg) x.t (.urgent n))).any Entry.isCongestion = false := by
    cases optUrg <;> rfl
  unfold CongestionStepOk
  rw [hcn, hlt]
  simp only [hdrop, htake, htake1, hnocong, Bool.not_false, Bool.false_eq_true, ↓reduceIte, hnew]
  refine ⟨Or.inl hss, ?_⟩
  by_cases hdup : isDuplicateAck a (proj trB) x = true
  · simp only [hdup, ↓reduceIte]
    by_cases h1 : dupAcks a (trB ++ [Entry.received x m]) ≤ 2 ∧ inRecovery a trB = false ∧
        (lossEpisode a trB).1 = none
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
      rcases hcw with hcw | ⟨-, hrec, -⟩
      · exact hcw
      · exfalso
        rcases hrec with hrec | hrec
        · rw [h1.2.1] at hrec; cases hrec
        · rw [h1.2.2] at hrec; cases hrec
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
      by_cases active : inRecovery a trB = true ∨ (lossEpisode a trB).1.isSome = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true active)]
        rcases hcw with hcw | ⟨-, -, hcw⟩
        · exact ⟨by omega, hss⟩
        · exact ⟨hcw, hss⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false active)]
        by_cases enters : entersFastRecovery a trB x = true
        · simp only [enters, ↓reduceIte]
          have priorCount : dupAcks a trB = 2 := by
            unfold entersFastRecovery at enters
            simp only [Bool.and_eq_true, decide_eq_true_eq] at enters
            exact enters.1.1.2
          have count : dupAcks a (trB ++ [Entry.received x m]) = 3 := by
            simp only [dupAcks_snoc_received, hnew, hdup, Bool.false_eq_true, ↓reduceIte, priorCount]
          have noRecovery : inRecovery a trB = false :=
            Bool.eq_false_iff.mpr (fun yes => active (Or.inl yes))
          have noLoss : (lossEpisode a trB).1 = none := by
            cases loss : (lossEpisode a trB).1 with
            | none => rfl
            | some episode => exact False.elim (active (Or.inr (by rw [loss]; rfl)))
          exact hthird hdup count noRecovery noLoss
        · simp only [Bool.eq_false_iff.mpr enters, Bool.false_eq_true, ↓reduceIte]
          rcases hcw with hcw | ⟨-, episode, -⟩
          · exact ⟨hcw, hss⟩
          · exact absurd episode active
  · simp only [Bool.eq_false_iff.mpr hdup, Bool.false_eq_true, ↓reduceIte]
    rcases hcw with hcw | ⟨hd, -, -⟩
    · exact ⟨hcw, hss⟩
    · exact absurd hd hdup

/-- A reaction burst before a later non-reaction entry ends where it ended. -/
private theorem reactionEnd_append_head {tr : List (Entry TcpLayerTopInv.Msg)}
    {head : Entry TcpLayerTopInv.Msg} {rs : List (Entry TcpLayerTopInv.Msg)} {i : Nat}
    (hi : i < tr.length) (hnr : head.isReaction = false) :
    reactionEnd (tr ++ head :: rs) i = reactionEnd tr i := by
  unfold reactionEnd
  have hdrop : (tr ++ head :: rs).drop (i + 1) = tr.drop (i + 1) ++ (head :: rs) :=
    List.drop_append_of_le_length (by omega)
  rw [hdrop]
  suffices ∀ (xs : List (Entry TcpLayerTopInv.Msg)),
      (xs ++ head :: rs).takeWhile Entry.isReaction = xs.takeWhile Entry.isReaction by
    dsimp only
    rw [this]
  intro xs
  induction xs with
  | nil => simp [List.takeWhile, hnr]
  | cons a t ih =>
    simp only [List.cons_append, List.takeWhile]
    cases ha : a.isReaction <;> simp [ha, ih]

private theorem outstanding_lt32_una_false (st : SndState) (y : UInt32)
    (hflt : st.iss.isSome = true → (st.nxt - st.una).toNat ≤ 2147483648)
    (hout : outstanding st y = true) (hlt : lt32 y st.una = true) : False := by
  unfold outstanding inRange32 at hout
  simp only [Bool.and_eq_true, Option.any_eq_true] at hout
  have hf := hflt hout.1
  obtain ⟨d, hd, hdlt⟩ := hout.2
  have hy : y.toNat < 4294967296 := y.toBitVec.isLt
  have hu : st.una.toNat < 4294967296 := st.una.toBitVec.isLt
  simp only [SerialArithmetic.distance, SerialArithmetic.Valid, SerialArithmetic.modulus,
    SerialArithmetic.tcpBits, Nat.reducePow, hu, hy, show (0 : Nat) < 32 from by decide,
    and_self, ↓reduceIte, Option.some.injEq] at hd
  rw [TcpLayerArrive.lt32_nat] at hlt
  simp only [decide_eq_true_eq] at hdlt hlt
  omega

/-- After the receive of an arrival that leaves SND.UNA, no burst open at the
end of the log acknowledged an outstanding octet: the only entry whose burst
runs to the end is the arrival itself, and it moved nothing. -/
private theorem same_ack_no_acked {a : Agreed} {trB : List (Entry TcpLayerTopInv.Msg)} {x : Rx}
    {m : RecvMore} {optUrg : Option Nat}
    (hak : (sndState a (proj trB ++ [.received x])).una = (sndState a (proj trB)).una)
    (hflt : (sndState a (proj trB)).iss.isSome = true →
      ((sndState a (proj trB)).nxt - (sndState a (proj trB)).una).toNat ≤ 2147483648) :
    let tr := trB ++ Entry.received x m ::
      TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))
    ∀ j x0 m0, j < tr.length → tr[j]? = some (.received x0 m0) → reactionEnd tr j = tr.length →
      ∀ y, outstanding (sndState a (proj (tr.take j))) y = true →
        lt32 y (sndState a (proj (tr.take (j + 1)))).una = true → False := by
  dsimp only
  intro j x0 m0 hj hx hre y hout hlt
  have hlen : (trB ++ Entry.received x m ::
      TcpLayerTopDataProcBurst.optEntry optUrg
        (fun n => Entry.report (Message := TcpLayerTopInv.Msg) x.t (.urgent n))).length =
      trB.length + 1 + (TcpLayerTopDataProcBurst.optEntry optUrg
        (fun n => Entry.report (Message := TcpLayerTopInv.Msg) x.t (.urgent n))).length := by
    simp; omega
  rcases Nat.lt_trichotomy j trB.length with hlt' | heq | hgt
  · rw [reactionEnd_append_head hlt' rfl] at hre
    have := reactionEnd_le_length trB j hlt'
    omega
  · subst heq
    rw [TcpLayerTopDataProcTail.take_append_head_react] at hout
    have h1 : (trB ++ Entry.received x m ::
        TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))).take
          (trB.length + 1) = trB ++ [Entry.received x m] := by
      rw [show trB ++ Entry.received x m ::
          TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)) =
          (trB ++ [Entry.received x m]) ++
            TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)) by simp]
      rw [List.take_append_of_le_length (by simp),
        show trB.length + 1 = (trB ++ [Entry.received x m]).length by simp, List.take_length]
    rw [h1, TcpLayerTopDataRfcRx.proj_snoc_received, hak] at hlt
    exact outstanding_lt32_una_false _ y hflt hout hlt
  · exfalso
    rw [List.getElem?_append_right (by omega)] at hx
    cases hd : j - trB.length with
    | zero => omega
    | succ k =>
      rw [hd, List.getElem?_cons_succ] at hx
      cases optUrg with
      | none => simp at hx
      | some n =>
        simp only [TcpLayerTopDataProcBurst.optEntry_some] at hx
        cases k with
        | zero => simp at hx
        | succ k => simp at hx

open TcpLayerTopDataGeneralGoReact (ReactionStep) in
/-- The `ReactionStep` of a `.congestion` record (and an optional
`cwndReduced`) after the receive of an arrival that leaves SND.UNA and its
optional urgent report: `congestion_burst_ok` with the bursts that end the
log shown to acknowledge nothing (`same_ack_no_acked`), so only the record's
own rule (`hstep`), its SMSS (`hsmss`), the loss-recovery growth bound
(`hgrow`) and the cause of `cwndReduced` (`hcwr`) remain. -/
theorem same_ack_congestion_step (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    {a : Agreed} {reopened : Bool} {trB : List (Entry TcpLayerTopInv.Msg)} {x : Rx} {m : RecvMore}
    {optUrg : Option Nat} {c : CongestionVars} {reduced : Bool}
    (htime : ∀ y ∈ trB, y.time ≤ x.t)
    (hak : (sndState a (proj trB ++ [.received x])).una = (sndState a (proj trB)).una)
    (hflt : (sndState a (proj trB)).iss.isSome = true →
      ((sndState a (proj trB)).nxt - (sndState a (proj trB)).una).toNat ≤ 2147483648)
    (hstep : CongestionStepOk a (trB ++ Entry.received x m ::
        TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)))
      (congestionNow (trB ++ Entry.received x m ::
        TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)))) c)
    (hsmss :
      let tr := trB ++ Entry.received x m ::
        TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))
      c.smss ≤ smssCap (TcpProtoSpec.HostCalls.tcpLocalConfigOf rb key) net a tr)
    (hsmss_prev : ∀ pc, congestionNow trB = some pc → c.smss ≤ pc.smss)
    (hgrow : ∀ pc, congestionNow trB = some pc → c.cwnd ≤ pc.cwnd + c.smss)
    (hcwr : reduced = true →
      let tr := trB ++ Entry.received x m ::
        TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))
      ended (proj tr) = false ∧ awaitingRstClose (proj tr) = false ∧
      pendingAbort a (proj tr) = false ∧ lastAck a (proj tr) = false ∧
      timeWait a (proj tr) = false ∧
      let tr1 := tr ++ [Entry.congestion x.t c]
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
    ReactionStep rb key net a reopened
      (trB ++ Entry.received x m ::
        TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)))
      (Entry.congestion x.t c :: TcpLayerTopDataProcBurst.optCwnd reduced x.t) := by
  intro htr hnp
  have hno := same_ack_no_acked (m := m) (optUrg := optUrg) hak hflt
  have hsplit : trB ++ Entry.received x m ::
      TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)) =
      (trB ++ [Entry.received x m]) ++
        TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)) := by
    simp
  have hcn : congestionNow (trB ++ Entry.received x m ::
      TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))) =
      congestionNow trB := by
    rw [hsplit, (TcpLayerTopDataGeneralGo.urgent_report_loss_prefix a _ x.t optUrg).2.2.2.2.1,
      TcpLayerTopDataProcSnd.congestionNow_snoc_rx]
  refine congestion_burst_ok htr hnp ?_ ?_ hstep ⟨hsmss, fun pc hpc => ?_⟩ ?_ ?_ ?_ hcwr
  rotate_left 2
  · rw [hcn] at hpc
    exact Or.inl (hsmss_prev pc hpc)
  rotate_right 2
  · intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact htime y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact Nat.le_refl _
    cases optUrg with
    | none => cases hy
    | some n =>
      rw [TcpLayerTopDataProcBurst.optEntry_some, List.mem_singleton] at hy
      rw [hy]; exact Nat.le_refl _
  · intro i t0 hi hx
    cases optUrg with
    | none =>
      have hi' : i = trB.length := by simp at hi; omega
      subst hi'
      simp at hx
    | some n =>
      have hi' : i = trB.length + 1 := by simp at hi; omega
      subst hi'
      rw [List.getElem?_append_right (by omega)] at hx
      simp at hx
  · intro i j s n x0 m0 _ hj _ hx hre _ ⟨y, _, hout, hlt⟩
    exact (hno j x0 m0 hj hx hre y hout hlt).elim
  · intro i x0 m0 _ _ _ _ _ _ pc hpc
    rw [hcn] at hpc
    exact hgrow pc hpc
  · intro i j s n x0 m0 _ _ _ i' _ _ hj _ _ x' m' hx hre ⟨y, _, hout, hlt⟩
    exact (hno j x' m' hj hx hre y hout hlt).elim

open TcpLayerTopDataGeneralGoReact (ReactionStep) in
/-- The `ReactionStep` of a congestion window cut after the receive of an
arrival that leaves SND.UNA, on any open row: the record `.congestion x.t c`
lowers cwnd strictly below the last record's (`hcut`) and ssthresh at most
to it (`hss`). This is `handle_ece`'s cut above one segment (RFC 3168
section 6.1.2: cwnd to max(cwnd/2, SMSS) with cwnd above SMSS, ssthresh
at most the old one). The record's step is `congestionStepOk_same_ack`'s
(`hthird` on a third duplicate ACK outside recovery), and a `cwndReduced`
after it is the strict reduction's (`CwndReducedOk`): the record is the last
entry of the log, past the receive, which acknowledges nothing new, outside
SACK loss recovery (`hnoSackRec`), so it is no recovery deflation. The row enters only through the open-row wire flags
after the receive (`hopen`). The cut at one segment (cwnd kept, ssthresh
lowered) is not this case. -/
theorem same_ack_cut_step (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    {a : Agreed} {reopened : Bool} {trB : List (Entry TcpLayerTopInv.Msg)} {x : Rx} {m : RecvMore}
    {optUrg : Option Nat} {pc c : CongestionVars} {reduced : Bool}
    (htime : ∀ y ∈ trB, y.time ≤ x.t)
    (hak : (sndState a (proj trB ++ [.received x])).una = (sndState a (proj trB)).una)
    (hflt : (sndState a (proj trB)).iss.isSome = true →
      ((sndState a (proj trB)).nxt - (sndState a (proj trB)).una).toNat ≤ 2147483648)
    (hpc : congestionNow trB = some pc)
    (hcut : c.cwnd < pc.cwnd) (hss : c.ssthresh ≤ pc.ssthresh) (hsmss_prev : c.smss ≤ pc.smss)
    (hnoSackRec : sackAgreed (proj trB) = false ∨
      (inRecovery a trB || (lossEpisode a trB).1.isSome) = false)
    (hthird : isDuplicateAck a (proj trB) x = true →
      dupAcks a (trB ++ [Entry.received x m]) = 3 → inRecovery a trB = false →
      (lossEpisode a trB).1 = none →
      c.ssthresh ≤ lossThresholdFor (cubicOn trB) (flightSize a (proj trB) - limitedSent a trB)
          c.smss ∧
        c.cwnd ≤ c.ssthresh + 3 * c.smss)
    (hsmss :
      let tr := trB ++ Entry.received x m ::
        TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))
      c.smss ≤ smssCap (TcpProtoSpec.HostCalls.tcpLocalConfigOf rb key) net a tr)
    (hopen : reduced = true →
      let tr := trB ++ Entry.received x m ::
        TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))
      ended (proj tr) = false ∧ awaitingRstClose (proj tr) = false ∧
      pendingAbort a (proj tr) = false ∧ lastAck a (proj tr) = false ∧
      timeWait a (proj tr) = false) :
    ReactionStep rb key net a reopened
      (trB ++ Entry.received x m ::
        TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)))
      (Entry.congestion x.t c :: TcpLayerTopDataProcBurst.optCwnd reduced x.t) := by
  have hnew : acksNew a (proj trB) x = false := by
    unfold acksNew; rw [hak, TcpProtoSpec.SendStream.lt32_self]
  have hstep := congestionStepOk_same_ack (a := a) (trB := trB) (x := x) (m := m)
    (optUrg := optUrg) (c := c) hpc hnew hss (Or.inl (Nat.le_of_lt hcut)) hthird
  -- the log after the receive and its optional report
  have hreact : ∀ e ∈ TcpLayerTopDataProcBurst.optEntry optUrg
      (fun n => Entry.report (Message := TcpLayerTopInv.Msg) x.t (.urgent n)), e.isReaction = true := by
    intro e he
    cases optUrg with
    | none => cases he
    | some n =>
      rw [TcpLayerTopDataProcBurst.optEntry_some, List.mem_singleton] at he
      rw [he]; rfl
  have hcn : congestionNow (trB ++ Entry.received x m ::
      TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))) =
      some pc := by
    have hsplit : trB ++ Entry.received x m ::
        TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)) =
        (trB ++ [Entry.received x m]) ++
          TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)) := by
      simp
    rw [hsplit, (TcpLayerTopDataGeneralGo.urgent_report_loss_prefix a _ x.t optUrg).2.2.2.2.1,
      TcpLayerTopDataProcSnd.congestionNow_snoc_rx, hpc]
  have hlt := TcpLayerTopDataProcTail.lastTrigger_append_head_react trB (Entry.received x m)
    (TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))) rfl hreact
  have htake := TcpLayerTopDataProcTail.take_append_head_react trB (Entry.received x m)
    (TcpLayerTopDataProcBurst.optEntry optUrg
      (fun n => Entry.report (Message := TcpLayerTopInv.Msg) x.t (.urgent n)))
  -- the receive acknowledges nothing new and the row is not in SACK loss recovery
  -- (`hnoSackRec`): the record is no recovery deflation
  have hdefl : isRecoveryDeflation a (trB ++ Entry.received x m ::
      TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))) = false := by
    unfold isRecoveryDeflation
    rcases hnoSackRec with h | h <;> simp [hlt, htake, hnew, h]
  refine same_ack_congestion_step rb key net htime hak hflt hstep hsmss
    (fun pc' hpc' => ?_) (fun pc' hpc' => ?_) ?_
  · rw [hpc] at hpc'
    obtain rfl := Option.some.inj hpc'
    exact hsmss_prev
  · rw [hpc] at hpc'
    obtain rfl := Option.some.inj hpc'
    omega
  · intro hred
    have hflags := hopen hred
    dsimp only at hflags ⊢
    obtain ⟨h1, h2, h3, h4, h5⟩ := hflags
    have hlen : ∀ (T : List (Entry TcpLayerTopInv.Msg)) (e : Entry TcpLayerTopInv.Msg),
        (T ++ [e]).length = T.length + 1 := fun T e => by simp
    refine ⟨h1, h2, h3, h4, h5, (trB ++ Entry.received x m ::
      TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))).length,
      by rw [hlen]; exact Nat.lt_succ_self _, ?_, Or.inl ?_⟩
    · intro k hk hk2 t'
      rw [hlen] at hk2
      exfalso
      omega
    · refine ⟨x.t, c, pc, ?_, ?_, hcut, ?_⟩
      · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
      · rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
        exact hcn
      · rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
        exact hdefl

end SameAckStep

/-! ## The record's bounds from the actual ACK check -/

section SameAckBounds

open TcpProtoSpec.HostForm
open TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralClassify (OpenEnv)
open TcpLayerTopDataGeneralRxBridge (SegRel)

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- A processed arrival without text, SYN or FIN that acknowledges SND.UNA with
data in flight and carries the last window heard is a duplicate ACK of RFC 5681
section 2. -/
theorem same_ack_isDuplicateAck (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hiu : c.send.iss.val < c.send.una.val)
    (hflight : c.send.una.val < c.send.max.val)
    (hact : x.d.action = .process) (hack : x.seg.header.flags.ack = true)
    (hsyn : x.seg.header.flags.syn = false) (hfin : x.seg.header.flags.fin = false)
    (hempty : x.seg.data.isEmpty = true)
    (huna : x.seg.header.ack = UInt32.ofNat c.send.una.val)
    (hseen : c.has_rx_ack_window = true)
    (hwindow : x.seg.header.window = UInt16.ofNat c.last_rx_ack_window.val) :
    isDuplicateAck inc.agreed inc.proto x = true := by
  have hiss : (sndState inc.agreed inc.proto).iss.isSome = true := by
    have hlt : c.send.iss.val < c.send.max.val :=
      Nat.lt_of_le_of_lt env.iss_le_una hflight
    rw [(hm.snd_sync hft hlt).1]; rfl
  have hwindow' := (hm.rx_ack_window_sync hft).symm
  simp only [hseen, ite_true, ← hwindow] at hwindow'
  have hdiff : (UInt32.ofNat c.send.max.val - UInt32.ofNat c.send.una.val).toNat =
      c.send.max.val - c.send.una.val :=
    TcpLayerTopDataProcPos.ofNat32_sub_toNat env.una_le_max
      (by have := env.flight_le; omega)
  have hne : (sndState inc.agreed inc.proto).una ≠ (sndState inc.agreed inc.proto).nxt := by
    intro he
    rw [env.snd_una, env.snd_nxt] at he
    rw [he, UInt32.sub_self] at hdiff
    simp at hdiff
    omega
  have hsa : (sndState inc.agreed inc.proto).synAcked = true := by
    rw [(hm.snd_sync hft (Nat.lt_trans hiu hflight)).2.2.2.1]
    exact decide_eq_true hiu
  have hack_una := huna.trans env.snd_una.symm
  rw [TcpLayerTopDataProcSnd.isDuplicateAck_open _ _ _ hact hack hiss hsa hsyn hfin]
  simp only [hempty, hack_una, hwindow', beq_self_eq_true, Bool.and_true, bne_iff_ne]
  exact hne

/-- The SACK entry's congestion values against the row the ACK check started
from and the last congestion record `pc` of the log (`pc` holds the row's
values): the row was outside recovery with `recover` covered and data in
flight, the scoreboard after the ACK has its lost edge above SND.UNA, and the
new values are those of a loss detection (RFC 6675 section 5; RFC 5681
equation (4)): fast recovery up to SND.MAX, ssthresh at most the loss
threshold of the flight, cwnd at most ssthresh or at most the old cwnd, and
the successive-loss cap (RFC 5681 section 4.3) when SND.UNA lies in the
previous loss window. -/
def SameAckSackEntry (c : conn.Conn B E) (sacked : assemble.Runs E) (next : congestion.Congestion)
    (pc : CongestionVars) : Prop :=
  c.congestion.recovery = .None ∧ c.congestion.recover.val ≤ c.send.una.val - 1 ∧
  c.send.una.val < c.send.max.val ∧
  (∃ edge, assemble.Runs.lost_edge eR eM sacked c.congestion.mss = ok edge ∧
    c.send.una.val < edge.val) ∧
  next.recovery = .Fast ∧ next.recover.val = c.send.max.val - 1 ∧
  next.ssthresh.val ≤ lossThresholdFor (TcpLayerTopCloseArriveUnaSpec.isCubic c.settings.algorithm)
    (c.send.max.val - c.send.una.val) c.congestion.mss.val ∧
  next.cwnd.val ≤ next.ssthresh.val ∧
  (TcpLayerTopCloseArriveUnaSpec.PrevLossCap c = true →
    next.ssthresh.val ≤ max (pc.ssthresh - 1) (2 * c.congestion.mss.val) ∧
    next.cwnd.val ≤ (match c.settings.algorithm with
      | .Reno => max (pc.cwnd / 2) c.congestion.mss.val
      | .Cubic => if pc.cwnd > c.congestion.mss.val then pc.cwnd - 1 else pc.cwnd))

open TcpLayerTopCloseArriveAckSpec TcpLayerTopCloseArriveUnaSpec in
/-- The congestion values a same-ACK arrival leaves in the row that `arrive_ack_with`
returns, against the last congestion record of the log, when the arrival starts no
fast retransmit on its third duplicate ACK (`hquiet`). The SMSS is kept. Either the
arrival is quiet: the recovery state is kept, ssthresh does not grow, and cwnd does
not grow, or grows by at most one SMSS on a duplicate ACK in fast recovery or a loss
episode; or the SACK check enters fast recovery (RFC 6675 section 5), a loss
reaction with the values `SameAckSackEntry` names. Read from `same_ack_congestion`
and the row's `cong_sync`. -/
theorem same_ack_record_bounds (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hiu : c.send.iss.val < c.send.una.val)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, c2))
    (hseg : SegRel seg x.seg)
    (hact : x.d.action = .process) (hack : x.seg.header.flags.ack = true)
    (hsyn : x.seg.header.flags.syn = false)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) x.seg.header.ack = false)
    (hquiet : x.seg.header.ack = UInt32.ofNat c.send.una.val → x.seg.header.flags.fin = false →
      ¬ (seg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
        DuplicateFirstGuard c seg.window)) :
    ∃ pc, congestionNow (entries inc.log) = some pc ∧
      pc.cwnd = c.congestion.cwnd.val ∧ pc.ssthresh = c.congestion.ssthresh.val ∧
      pc.smss = c.congestion.mss.val ∧
      c2.congestion.mss = c.congestion.mss ∧
      ((c2.congestion.recovery = c.congestion.recovery ∧
        c2.congestion.ssthresh.val ≤ pc.ssthresh ∧
        c2.congestion.cwnd.val ≤ pc.cwnd + c2.congestion.mss.val ∧
        (c2.congestion.cwnd.val ≤ pc.cwnd ∨
          (isDuplicateAck inc.agreed inc.proto x = true ∧
            (inRecovery inc.agreed (entries inc.log) = true ∨
              (lossEpisode inc.agreed (entries inc.log)).1.isSome = true) ∧
            c2.congestion.cwnd.val ≤ pc.cwnd + c2.congestion.mss.val))) ∨
       SameAckSackEntry (eR := eR) (eM := eM) c c2.sacked c2.congestion pc) := by
  have hft : HasFourTuple c.state := by rcases env.state with h | h | h | h | h | h <;> rw [h] <;> trivial
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  have hestL : established inc.agreed inc.proto = true := by
    have hsynA : (sndState inc.agreed inc.proto).synAcked = true := by
      have hss := hm.snd_sync hft (by have := env.una_le_max; omega)
      rw [hss.2.2.2.1]; exact decide_eq_true hiu
    unfold established; rw [env.peer_syn, hsynA]; rfl
  obtain ⟨⟨pc, hpc, hpcw, hpss, hpsm⟩, -, -, -, -, hfast, -⟩ := hm.cong_sync hft hestL
  obtain ⟨position, lifted, unadvanced, same⟩ :=
    TcpLayerTopDataGeneralGoReact.same_ack_lift lwB lwE env hseg hnoadv
  obtain ⟨cg, c3, hframe, -, hdupq, hnodup, hentry, _⟩ := same_ack_congestion lwE env.sacked hlim env.cong
    env.cold (Nat.le_trans env.iss_lo env.iss_le_una) (Nat.le_of_lt env.max_lim) env.state hgo
    lifted unadvanced
  obtain ⟨fmss, frec, frecov, fdup, fcw, fss, -⟩ := hframe
  -- the duplicate stage's values against the row's
  have hstage : c3.mss = c.congestion.mss ∧ c3.recovery = c.congestion.recovery ∧
      c3.recover = c.congestion.recover ∧ c3.ssthresh.val ≤ c.congestion.ssthresh.val ∧
      c3.cwnd.val ≤ c.congestion.cwnd.val + c3.mss.val ∧
      (c3.cwnd.val ≤ c.congestion.cwnd.val ∨
        (isDuplicateAck inc.agreed inc.proto x = true ∧ cg.recovery = .Fast)) ∧
      (c3.recovery ≠ .Fast → c3.cwnd.val ≤ c.congestion.cwnd.val) := by
    by_cases hA : position = c.send.una ∧ seg.text = 0#usize ∧ ((seg.flags &&& arrive.FIN) != 0#u8) = false ∧
        c.send.una.val < c.send.max.val ∧ c.has_rx_ack_window = true ∧
        c.last_rx_ack_window = seg.window
    · obtain ⟨positionEq, hA⟩ := hA
      -- `duplicate` handles no `<FIN>`
      have hfin : x.seg.header.flags.fin = false := by
        have readFin := TcpLayerArrive.has_fin seg.flags
        rw [TcpLayerTopCloseArriveSpec.arrive_has_spec, ← hseg.flags] at readFin
        exact (TcpLayerArrive.ok_inj readFin).symm.trans hA.2.1
      have hng : ¬ TcpLayerTopCloseArriveCcSpec.DupFirstGuard cg c.send.una := by
        rintro ⟨g1, g2, g3⟩
        apply hquiet (same.mpr positionEq) hfin
        refine ⟨hA.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2, ?_, ?_, ?_⟩
        · rw [← frecov]; exact g1
        · rw [← fdup]; exact g2
        · rw [← frec]; exact g3
      obtain ⟨heq, -, hle, hnf, -⟩ := hdupq positionEq hiu hA hng
      have hm3 : c3.mss = c.congestion.mss := by rw [heq, fmss]
      have hr3 : c3.recovery = c.congestion.recovery := by rw [heq, frecov]
      have hv3 : c3.recover = c.congestion.recover := by rw [heq, frec]
      have hs3 : c3.ssthresh = cg.ssthresh := by rw [heq]
      refine ⟨hm3, hr3, hv3, by rw [hs3]; exact fss, by rw [hm3]; rw [fmss] at hle; omega, ?_,
        fun hn => by rw [hnf (by rw [frecov, ← hr3]; exact hn)]; exact fcw⟩
      by_cases hcf : cg.recovery = .Fast
      · right
        have hempty : x.seg.data.isEmpty = true := by
          have h := hseg.text
          rw [hA.1] at h
          simp only [List.isEmpty_iff]
          exact List.eq_nil_of_length_eq_zero h.symm
        have hwin : x.seg.header.window = UInt16.ofNat c.last_rx_ack_window.val := by
          rw [hseg.window, hA.2.2.2.2]
        exact ⟨same_ack_isDuplicateAck lwB lwE env hm hft hiu hA.2.2.1 hact hack hsyn hfin hempty (same.mpr positionEq)
          hA.2.2.2.1 hwin, hcf⟩
      · left
        rw [hnf hcf]; exact fcw
    · obtain ⟨heq, hle⟩ := hnodup (fun ack _ tests => hA ⟨ack, tests⟩)
      have hm3 : c3.mss = c.congestion.mss := (congrArg (·.mss) heq).trans fmss
      have hr3 : c3.recovery = c.congestion.recovery := (congrArg (·.recovery) heq).trans frecov
      have hv3 : c3.recover = c.congestion.recover := (congrArg (·.recover) heq).trans frec
      have hs3 : c3.ssthresh = cg.ssthresh := congrArg (·.ssthresh) heq
      exact ⟨hm3, hr3, hv3, by rw [hs3]; exact fss, by omega, Or.inl (hle.trans fcw),
        fun _ => hle.trans fcw⟩
  obtain ⟨hm3, hr3, hv3, hs3, hg3, hcw3, hnf3⟩ := hstage
  rcases hentry with ⟨same, -⟩ | ⟨r3, -, ⟨pu, pm, pset, pcong, ppls, pple, -⟩, entered, -⟩
  · -- quiet: the duplicate stage's values are the row's
    have hmss2 : c2.congestion.mss = c.congestion.mss := by rw [same, hm3]
    refine ⟨pc, hpc, hpcw, hpss, hpsm, hmss2, Or.inl ⟨by rw [same, hr3], ?_, ?_, ?_⟩⟩
    · rw [same, hpss]; exact hs3
    · rw [same, hpcw]; exact hg3
    · rcases hcw3 with hle | ⟨hdup, hcf⟩
      · left; rw [same, hpcw]; exact hle
      · right
        refine ⟨hdup, hfast.mp (by rw [← frecov]; exact hcf), ?_⟩
        rw [same, hpcw]; exact hg3
  · -- the SACK entry: a loss reaction
    obtain ⟨enone, ecover, eflight, eedge, efast, emss, erecover, ess, ecw, ecap⟩ := entered
    rw [pcong] at enone ecover eedge emss ess ecap
    rw [pu] at ecover eflight eedge ess
    rw [pm] at eflight erecover ess
    rw [pset] at ess ecap
    have hnone : c.congestion.recovery = .None := hr3 ▸ enone
    have hmss2 : c2.congestion.mss = c.congestion.mss := emss.trans hm3
    have hcap : TcpLayerTopCloseArriveUnaSpec.PrevLossCap r3 =
        TcpLayerTopCloseArriveUnaSpec.PrevLossCap c := by
      unfold TcpLayerTopCloseArriveUnaSpec.PrevLossCap
      rw [ppls, pple, pu]
    refine ⟨pc, hpc, hpcw, hpss, hpsm, hmss2, Or.inr ⟨hnone, by rw [← hv3]; exact ecover, eflight,
      by rw [← hm3]; exact eedge, efast, erecover, ?_, ?_, fun capOn => ?_⟩⟩
    · rw [← hm3]
      exact ess.trans (TcpLayerTopDataProcBurst.loss_threshold_flight_mono _ _ (Nat.sub_le _ _))
    · exact ecw
    · obtain ⟨cs, cw⟩ := ecap (hcap.trans capOn)
      have hcw3' : c3.cwnd.val ≤ c.congestion.cwnd.val := hnf3 (by rw [enone]; intro h; cases h)
      refine ⟨?_, ?_⟩
      · rw [hpss, ← hm3]
        exact cs.trans (max_le_max_right _ (Nat.sub_le_sub_right hs3 _))
      · rw [hpcw, ← hm3]
        refine cw.trans ?_
        cases c.settings.algorithm
        · exact max_le_max_right _ (Nat.div_le_div_right hcw3')
        · show (if c3.cwnd.val > c3.mss.val then c3.cwnd.val - 1 else c3.cwnd.val) ≤
            (if c.congestion.cwnd.val > c3.mss.val then c.congestion.cwnd.val - 1
              else c.congestion.cwnd.val)
          split <;> split <;> omega

open TcpLayerTopCloseArriveAckSpec TcpLayerTopCloseArriveUnaSpec in
open TcpLayerTopDataGeneralGoReact (ReactionStep) in
/-- The reaction of a same-ACK arrival that starts no fast retransmit, keeps
the recovery state (the quiet branch of `same_ack_record_bounds`; the SACK
entry is the loss reaction `same_ack_sack_entry_step`) and changes the
congestion values: the record `.congestion x.t cv` of the values
the ACK check left (and `cwndReduced` when `reduced`) keeps the endpoint
rules after the receive and its optional urgent report. Composed from
`same_ack_record_bounds`, `congestionStepOk_same_ack` and
`same_ack_congestion_step`. Two premises remain: `hthird`, the RFC 5681
section 3.2 step 2 bound on a third duplicate ACK outside fast recovery and
a loss episode, and `hcwr`, the cause of `cwndReduced`. -/
theorem same_ack_record_step (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {optUrg : Option Nat} {reduced : Bool}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hiu : c.send.iss.val < c.send.una.val)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, c2))
    (hseg : SegRel seg x.seg)
    (hact : x.d.action = .process) (hack : x.seg.header.flags.ack = true)
    (hsyn : x.seg.header.flags.syn = false)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) x.seg.header.ack = false)
    (hquiet : x.seg.header.ack = UInt32.ofNat c.send.una.val →
      ¬ (seg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
        DuplicateFirstGuard c seg.window))
    (hkept : c2.congestion.recovery = c.congestion.recovery)
    (htime : ∀ y ∈ entries inc.log, y.time ≤ x.t)
    (hthird : isDuplicateAck inc.agreed inc.proto x = true →
      dupAcks inc.agreed (entries inc.log ++ [Entry.received x m]) = 3 →
      inRecovery inc.agreed (entries inc.log) = false →
      (lossEpisode inc.agreed (entries inc.log)).1 = none →
      c2.congestion.ssthresh.val ≤ lossThresholdFor (cubicOn (entries inc.log))
          (flightSize inc.agreed inc.proto - limitedSent inc.agreed (entries inc.log))
          c2.congestion.mss.val ∧
        c2.congestion.cwnd.val ≤ c2.congestion.ssthresh.val + 3 * c2.congestion.mss.val)
    (hcwr : reduced = true →
      let tr := entries inc.log ++ Entry.received x m ::
        TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))
      let cv : CongestionVars :=
        ⟨c2.congestion.cwnd.val, c2.congestion.ssthresh.val, c2.congestion.mss.val⟩
      ended (proj tr) = false ∧ awaitingRstClose (proj tr) = false ∧
      pendingAbort inc.agreed (proj tr) = false ∧ lastAck inc.agreed (proj tr) = false ∧
      timeWait inc.agreed (proj tr) = false ∧
      let tr1 := tr ++ [Entry.congestion x.t cv]
      ∃ j < tr1.length,
        (∀ k, j < k → k < tr1.length → ∀ t', tr1[k]? ≠ some (.wire (.cwndReduced t'))) ∧
        ((∃ t' c pc, tr1[j]? = some (.congestion t' c) ∧ congestionNow (tr1.take j) = some pc ∧
            c.cwnd < pc.cwnd ∧ isRecoveryDeflation inc.agreed (tr1.take j) = false) ∨
         (∃ t', tr1[j]? = some (.timerExpired t')) ∨
         (∃ t' y, tr1[j]? = some (.lossDetected t' y)) ∨
         (∃ x m, tr1[j]? = some (.received x m) ∧
            x.d.action = .process ∧ x.seg.header.flags.ece = true ∧
            ecnMayMark (proj (tr1.take j)) = true ∧
            reducedThisWindow inc.agreed (tr1.take j) = false)))
    (hsmssCap : c.congestion.mss.val ≤
      smssCap (tcpLocalConfigOf rb key) net inc.agreed (entries inc.log ++ [Entry.received x m])) :
    ReactionStep rb key net inc.agreed inc.start.isReopened
      (entries inc.log ++ Entry.received x m ::
        TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)))
      (Entry.congestion x.t
          ⟨c2.congestion.cwnd.val, c2.congestion.ssthresh.val, c2.congestion.mss.val⟩ ::
        TcpLayerTopDataProcBurst.optCwnd reduced x.t) := by
  obtain ⟨pc, hpc, hpcw, hpss, hpsm, hmss2, hcase⟩ :=
    same_ack_record_bounds lwB lwE env hm hiu hgo hseg hact hack hsyn hnoadv
      (fun h _ => hquiet h)
  obtain ⟨-, hss, hgrow, hcw⟩ := hcase.resolve_right (fun entry => by
    obtain ⟨hnone, -, -, -, hfast, -⟩ := entry
    rw [hkept, hnone] at hfast; cases hfast)
  have hproj : proj (entries inc.log) = inc.proto := rfl
  have hun := TcpLayerTopDataGeneralGo.sndState_una_snoc_rx_at_una inc.agreed inc.proto x
    (by rw [env.snd_una]; exact hnoadv)
  have hnew : acksNew inc.agreed inc.proto x = false := by
    unfold acksNew; rw [hun, TcpProtoSpec.SendStream.lt32_self]
  have hflt : (sndState inc.agreed inc.proto).iss.isSome = true →
      ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat ≤
        2147483648 := by
    intro _
    rw [env.snd_una, env.snd_nxt, TcpLayerTopDataProcPos.ofNat32_sub_toNat env.una_le_max
      (by have := env.flight_le; omega)]
    have := env.flight_le; omega
  have hmss : c2.congestion.mss.val ≤ smssCap (tcpLocalConfigOf rb key) net inc.agreed
      (entries inc.log ++ Entry.received x m ::
        TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))) := by
    rw [hmss2]
    cases optUrg with
    | none => exact hsmssCap
    | some n =>
      rw [show entries inc.log ++ Entry.received x m ::
          TcpLayerTopDataProcBurst.optEntry (some n) (fun n => Entry.report x.t (.urgent n)) =
          (entries inc.log ++ [Entry.received x m]) ++ [Entry.report x.t (.urgent n)] by simp,
        TcpLayerTopDataGeneralGo.smssCap_snoc_report]
      exact hsmssCap
  have hstep := congestionStepOk_same_ack (a := inc.agreed) (trB := entries inc.log) (x := x) (m := m)
    (optUrg := optUrg)
    (c := ⟨c2.congestion.cwnd.val, c2.congestion.ssthresh.val, c2.congestion.mss.val⟩)
    hpc (by rw [hproj]; exact hnew) hss (by rw [hproj]; exact hcw) (by rw [hproj]; exact hthird)
  refine same_ack_congestion_step rb key net htime (by rw [hproj]; exact hun) (by rw [hproj]; exact hflt)
    hstep hmss (fun pc' hpc' => ?_) (fun pc' hpc' => ?_) hcwr
  · rw [hpc] at hpc'
    obtain rfl := Option.some.inj hpc'
    show c2.congestion.mss.val ≤ pc.smss
    exact Nat.le_of_eq (by rw [hpsm, hmss2])
  rw [hpc] at hpc'
  obtain rfl := Option.some.inj hpc'
  exact hgrow

/-- On the same-ACK slice the arrival is a duplicate ACK of RFC 5681 section 2
exactly when `arrive_ack_with` takes it to `duplicate` with the last window
heard: no text, no FIN, data in flight, and a window equal to the last one. -/
theorem same_ack_dup_iff (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {sg : arrive.Seg}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hseg : SegRel sg x.seg) (hiu : c.send.iss.val < c.send.una.val)
    (hact : x.d.action = .process) (hack : x.seg.header.flags.ack = true)
    (hsyn : x.seg.header.flags.syn = false) (hfin : x.seg.header.flags.fin = false)
    (hak : x.seg.header.ack = UInt32.ofNat c.send.una.val) :
    isDuplicateAck inc.agreed inc.proto x = true ↔
      (sg.text = 0#usize ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
        c.send.una.val < c.send.max.val ∧ c.has_rx_ack_window = true ∧
        c.last_rx_ack_window = sg.window) := by
  constructor
  · intro hd
    have hiss : (sndState inc.agreed inc.proto).iss.isSome = true := by
      rw [(hm.snd_sync hft (by have := env.una_le_max; omega)).1]; rfl
    have hsa : (sndState inc.agreed inc.proto).synAcked = true := by
      rw [(hm.snd_sync hft (by have := env.una_le_max; omega)).2.2.2.1]
      exact decide_eq_true hiu
    rw [TcpLayerTopDataProcSnd.isDuplicateAck_open _ _ _ hact hack hiss hsa hsyn hfin] at hd
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hd
    obtain ⟨⟨⟨hne, hempty⟩, -⟩, hwin⟩ := hd
    have hfl : x.seg.header.flags = Flags.ofNat sg.flags.val := hseg.flags
    have hfin0 : (sg.flags &&& arrive.FIN) = 0#u8 :=
      TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_fin sg.flags)
        (by rw [← hfl]; exact hfin)
    have hwin' := (hm.rx_ack_window_sync hft).trans hwin
    refine ⟨?_, by simp [hfin0], ?_, ?_, ?_⟩
    · apply UScalar.eq_of_val_eq
      rw [hseg.text]
      simp only [List.isEmpty_iff] at hempty
      rw [hempty]; rfl
    · by_contra hlt
      apply hne
      have hu : c.send.una.val = c.send.max.val := by have := env.una_le_max; omega
      rw [env.snd_una, env.snd_nxt, hu]
    · cases hh : c.has_rx_ack_window
      · rw [hh] at hwin'; simp at hwin'
      · rfl
    · cases hh : c.has_rx_ack_window
      · rw [hh] at hwin'; simp at hwin'
      · rw [hh] at hwin'
        simp only [ite_true, Option.some.injEq] at hwin'
        rw [hseg.window] at hwin'
        have h2 := congrArg UInt16.toNat hwin'
        rw [UInt16.toNat_ofNat', UInt16.toNat_ofNat'] at h2
        have hb1 : c.last_rx_ack_window.val < 65536 := c.last_rx_ack_window.hBounds
        have hb2 : sg.window.val < 65536 := sg.window.hBounds
        apply UScalar.eq_of_val_eq
        omega
  · rintro ⟨ht, -, hfl, hhas, hlast⟩
    have hempty : x.seg.data.isEmpty = true := by
      have h := hseg.text
      rw [ht] at h
      simp only [List.isEmpty_iff]
      exact List.eq_nil_of_length_eq_zero h.symm
    exact same_ack_isDuplicateAck lwB lwE env hm hft hiu hfl hact
      hack hsyn hfin hempty hak hhas (by rw [hseg.window, hlast])

open TcpLayerTopCloseArriveAckSyncSpec TcpLayerTopCloseArriveUnaSpec
  TcpLayerTopCloseArriveCcSpec TcpLayerTopRowRecovery in
/-- The native duplicate entry and the RFC log's fast retransmit guard agree
on the processed receive, including the NewReno recovery point check. -/
theorem duplicate_entry_iff_log (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {sg : arrive.Seg} {ack : U64}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc) (four : HasFourTuple c.state)
    (recovery : RowRecovery c inc) (synSent : c.send.iss.val < c.send.max.val)
    (segment : SegRel sg x.seg) (processed : x.d.action = .process)
    (ackFlag : x.seg.header.flags.ack = true) (notSyn : x.seg.header.flags.syn = false)
    (sameAck : x.seg.header.ack = UInt32.ofNat c.send.una.val ↔ ack = c.send.una) :
    DuplicateAckEntry c sg ack ↔ entersFastRecovery inc.agreed (entries inc.log) x = true := by
  have establishedRow (acked : c.send.iss.val < c.send.una.val) :
      established inc.agreed inc.proto = true := by
    unfold established
    rw [env.peer_syn, (hm.snd_sync four synSent).2.2.2.1, decide_eq_true acked]
    rfl
  have finFlag : ((sg.flags &&& arrive.FIN) != 0#u8) = x.seg.header.flags.fin := by
    have readFin := TcpLayerArrive.has_fin sg.flags
    rw [TcpLayerTopCloseArriveSpec.arrive_has_spec, ← segment.flags] at readFin
    exact TcpLayerArrive.ok_inj readFin
  constructor
  · rintro ⟨source, heard, window, notFast, count, point⟩
    simp only [duplicateAckTest, Bool.and_eq_true, decide_eq_true_eq, finFlag,
      Bool.not_eq_true'] at source
    obtain ⟨⟨⟨⟨equal, empty⟩, noFin⟩, flight⟩, acked⟩ := source
    have text : x.seg.data.isEmpty = true := by
      have len := segment.text
      rw [empty] at len
      exact List.isEmpty_iff.mpr (List.eq_nil_of_length_eq_zero len.symm)
    have nativeWindow : c.last_rx_ack_window = sg.window := window
    exact TcpLayerTopDataGeneralGo.third_duplicate_enters_fast lwB lwE env hm four
      (establishedRow acked) flight count processed ackFlag notSyn (Bool.eq_false_iff.mpr noFin)
      text (sameAck.mpr equal) heard (by rw [segment.window, nativeWindow]) notFast point
      (recovery.newreno four synSent)
  · intro enters
    unfold entersFastRecovery at enters
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at enters
    obtain ⟨⟨⟨duplicate, count⟩, episode⟩, noEnd⟩ := enters
    have source := duplicate
    unfold isDuplicateAck at source
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at source
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, logAcked⟩, _⟩, _⟩, _⟩, noFin⟩, equal⟩, _⟩ := source
    have acked : c.send.iss.val < c.send.una.val := by
      change (sndState inc.agreed inc.proto).synAcked = true at logAcked
      rw [(hm.snd_sync four synSent).2.2.2.1, decide_eq_true_eq] at logAcked
      exact logAcked
    change x.seg.header.ack = (sndState inc.agreed inc.proto).una at equal
    rw [env.snd_una] at equal
    obtain ⟨empty, _, flight, heard, window⟩ :=
      (same_ack_dup_iff lwB lwE env hm four segment acked processed ackFlag notSyn noFin equal).mp duplicate
    obtain ⟨_, _, _, countLarge, countSync, fast, inRecoveryEpisode, _⟩ :=
      hm.cong_sync four (establishedRow acked)
    have nativeCount : c.congestion.duplicate_acks.val = 2 := by
      by_cases below : c.congestion.duplicate_acks.val < 3
      · exact (countSync below).trans count
      · have many := countLarge.mp (by omega)
        omega
    have notFast : c.congestion.recovery ≠ .Fast := by
      intro entered
      have openEpisode := (fast.mp entered).elim inRecoveryEpisode id
      rw [episode] at openEpisode
      cases openEpisode
    have point := recovery.newrenoNone four synSent noEnd
    refine ⟨?_, heard, window, notFast, nativeCount, ?_⟩
    · simp only [duplicateAckTest, Bool.and_eq_true, decide_eq_true_eq, finFlag,
        Bool.not_eq_true']
      exact ⟨⟨⟨⟨sameAck.mp equal, empty⟩, Bool.eq_false_iff.mp noFin⟩, flight⟩, acked⟩
    · change c.congestion.recover.val < c.send.una.val - 1
      omega

/-- The SACK blocks the ACK check reads (the arguments the dispatch passes, `hsackArg`: the
decoded blocks, or none when SACK is off or the segment carries none) against the spec's
history step (`sackHistStep`): at most four; with SACK on, their spec-valid ones are the
arrival's spec-valid SACK values (SACK agreed on both SYNs, `agreed_sack_sync`); with no block
read, the spec adds none. -/
theorem sack_read_added (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg} {x : Rx}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {ds : fictionet_proto_tcp.segment.Summary}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hnss : c.state ≠ .SynSent) (hntw : c.state ≠ .TimeWait)
    (hiss : (sndState inc.agreed inc.proto).iss.isSome = true)
    (hrep : TcpSegmentRfc.Rep ds x.seg.options)
    (hsackArg : (sack = ds.sack ∧ sack_len = ds.sack_len) ∨
      (sack_len = 0#u8 ∧ (c.agreed.sack = conn.Sack.Off ∨ ds.sack_len = 0#u8))) :
    sack_len.val ≤ 4 ∧
    (c.agreed.sack = conn.Sack.On →
      ((sack.val.take sack_len.val).map TcpSegmentRfc.blk).filter
        (TcpLayerTopRowSackNative.specValid c.send.una.val c.send.max.val) =
      (if sackAgreed inc.proto then x.seg.sackValues.flatten.filter
        (TcpLayerTopRowSackNative.specValid c.send.una.val c.send.max.val) else [])) ∧
    ((¬ (sack_len > 0#u8) ∨ c.agreed.sack = conn.Sack.Off) →
      (if sackAgreed inc.proto then x.seg.sackValues.flatten.filter
        (TcpLayerTopRowSackNative.specValid c.send.una.val c.send.max.val) else []) = []) := by
  obtain ⟨hpeerOn, hourOn⟩ := hm.agreed_sack_sync hft hnss hntw
  have hsynsNe : ourSyns inc.proto ≠ [] := by
    intro hnil
    have hnone := TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil inc.agreed inc.proto hnil
    rw [hnone] at hiss; cases hiss
  have hagreedOn : c.agreed.sack = conn.Sack.On → sackAgreed inc.proto = true := by
    intro on
    unfold sackAgreed
    simp only [Bool.and_eq_true]
    exact ⟨hourOn on hsynsNe, hpeerOn.mp on⟩
  have hagreedOff : c.agreed.sack ≠ conn.Sack.On → sackAgreed inc.proto = false := by
    intro off
    cases h : sackAgreed inc.proto
    · rfl
    · unfold sackAgreed at h
      simp only [Bool.and_eq_true] at h
      exact absurd (hpeerOn.mpr h.2) off
  have hvalues : x.seg.sackValues = x.seg.options.filterMap TcpSegmentRfc.sackOf := by
    unfold TcpProtoSpec.Segment.sackValues
    refine congrArg (List.filterMap · x.seg.options) (funext fun o => ?_)
    cases o <;> rfl
  have hz8 : (0#u8).val = 0 := rfl
  -- the blocks the ACK check reads are the segment's when SACK is on
  have hread : c.agreed.sack = conn.Sack.On →
      (sack.val.take sack_len.val).map TcpSegmentRfc.blk = x.seg.sackValues.flatten := by
    intro on
    rw [hvalues, ← hrep.sack]
    rcases hsackArg with ⟨rfl, rfl⟩ | ⟨h0, hoff | hd0⟩
    · rfl
    · rw [hoff] at on; cases on
    · rw [h0, hd0, hz8]; rfl
  have hlen : sack_len.val ≤ 4 := by
    rcases hsackArg with ⟨-, rfl⟩ | ⟨rfl, -⟩
    · exact hrep.len
    · rw [hz8]; omega
  refine ⟨hlen, fun on => ?_, fun why => ?_⟩
  · simp only [hagreedOn on, ↓reduceIte]
    rw [hread on]
  · by_cases on : c.agreed.sack = conn.Sack.On
    · have hz : sack_len.val = 0 := by
        rcases why with hle | hoff
        · have hle' : ¬ (0 < sack_len.val) := hle
          omega
        · rw [hoff] at on; cases on
      have hflat : x.seg.sackValues.flatten = [] := by
        rw [← hread on, hz]; rfl
      rw [hflat]
      split <;> rfl
    · rw [hagreedOff on]
      rfl

#print axioms sack_read_added

open TcpLayerTopCloseArriveUnaSpec in
open TcpLayerTopDataGeneralGoReact (ReactionStep lossSuffix) in
/-- The loss reaction of a same-ACK arrival whose SACK check enters fast
recovery (RFC 6675 section 5: `IsLost(SND.UNA + 1)` on the scoreboard; the
recovery state changes, `hentered`), with or without a `<FIN>` (the SACK check reads no
FIN; a `<FIN>` is no duplicate ACK, so `hquiet` is read only without one): the loss of the octet at SND.UNA, the
congestion record of the values the ACK check left, and `cwndReduced` when
`reduced`, keep the endpoint rules after the receive and its optional urgent
report. The congestion step is the loss detection's (RFC 5681 equation (4)),
read from `same_ack_record_bounds`. Any of the six open states (`OpenEnv.state`):
with data in flight our FIN, if sent, is not acknowledged (`state_sync`; in
FIN-WAIT-2 SND.UNA = SND.MAX, `hfw2`, which `TcpLayerTopDataGeneralGoTakesText.finWait2_una_eq_max`
gives, so the SACK check cannot enter recovery there), so `cwndReduced` keeps
the rules in LAST-ACK too (RFC 9293 section 3.10.7.4 closes only once our FIN
is acknowledged). The SACK agreement and RFC 6675
`IsLost (SND.UNA)` after the receive come from the scoreboard the ACK check
leaves (`same_ack_congestion`) against the history of the log
(`sack_step_hist`, `sackedBlocks_snoc_same_ack`, `sack_lost_of_edge`), read
with the row's scoreboard clause `hsc`, its `agreed_sack_sync`, the decoded
options `hrep` and the SACK arguments the dispatch passes (`hsackArg`: the
decoded blocks, or none when SACK is off or the segment carries no block,
`arrive_open_with`). Named: `hsmssCap`; and, pending the board question of this lane, `hrtoStrict` (a
post-RTO recovery point lies above SND.UNA), `hnewrenoNone` (no NewReno
recovery end only once SND.UNA is past `recover + 1`). CUBIC's cwnd is at most ssthresh
after the entry (`SameAckSackEntry`: `enter_sack_recovery` sets cwnd to ssthresh, and the
successive-loss cap and the ECN-Echo clamp only lower it). -/
theorem same_ack_sack_entry_step (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 : conn.Conn B E} {inc : Inc Msg}
    {rs0 : ReceiveState} {x : Rx} {m : RecvMore} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs0)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hiu : c.send.iss.val < c.send.una.val)
    (hfw2 : c.state = .FinWait2 → c.send.una = c.send.max)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, c2))
    (hseg : SegRel seg x.seg)
    (hact : x.d.action = .process)
    (hack : x.seg.header.flags.ack = true) (hsyn : x.seg.header.flags.syn = false)
    (hak : x.seg.header.ack = UInt32.ofNat c.send.una.val)
    (hquiet : x.seg.header.flags.fin = false →
      ¬ (seg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
        DuplicateFirstGuard c seg.window))
    (hentered : c2.congestion.recovery ≠ c.congestion.recovery)
    (htime : ∀ y ∈ entries inc.log, y.time ≤ x.t)
    (reduced : Bool) (optUrg : Option Nat)
    (hsc : TcpLayerTopRowSack.RowSackCong lwE c inc)
    {ds : fictionet_proto_tcp.segment.Summary} (hrep : TcpSegmentRfc.Rep ds x.seg.options)
    (hsackArg : (sack = ds.sack ∧ sack_len = ds.sack_len) ∨
      (sack_len = 0#u8 ∧ (c.agreed.sack = conn.Sack.Off ∨ ds.sack_len = 0#u8)))
    (hsmssCap : c.congestion.mss.val ≤
      smssCap (tcpLocalConfigOf rb key) net inc.agreed (entries inc.log ++ [Entry.received x m]))
    (hrtoStrict : rtoRecoveryPoint inc.agreed (entries inc.log) ≠ none →
      c.send.una.val ≤ c.congestion.recover.val)
    (hnewrenoNone : newRenoRecoveryEnd inc.agreed (entries inc.log) = none →
      c.congestion.recover.val + 1 < c.send.una.val) :
    ReactionStep rb key net inc.agreed inc.start.isReopened
      (entries inc.log ++ Entry.received x m ::
        TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)))
      (lossSuffix c c2 x.t reduced) := by
  intro htr hnp
  have hft : HasFourTuple c.state := by rcases env.state with h | h | h | h | h | h <;> rw [h] <;> trivial
  have hestL : established inc.agreed inc.proto = true := by
    have hsynA : (sndState inc.agreed inc.proto).synAcked = true := by
      have hss := hm.snd_sync hft (by have := env.una_le_max; omega)
      rw [hss.2.2.2.1]; exact decide_eq_true hiu
    unfold established; rw [env.peer_syn, hsynA]; rfl
  -- the loss reaction's congestion values
  obtain ⟨pc, hpc, hpcw, hpss, hpsm, hmss2, hcase⟩ :=
    same_ack_record_bounds lwB lwE env hm hiu hgo hseg hact hack hsyn
      (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak) (fun _ hf => hquiet hf)
  obtain ⟨enone, ecover, eflight, ⟨edge, hedge, hlost⟩, -, -, ess, ecw, ecap⟩ :=
    hcase.resolve_left (fun q => hentered q.1)
  -- the log after the receive and the optional report
  let rxLog := entries inc.log ++ [Entry.received x m]
  have hsplit : entries inc.log ++ Entry.received x m :: (TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report (Message := Msg) x.t (.urgent n))) = rxLog ++ (TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report (Message := Msg) x.t (.urgent n))) := by
    simp [rxLog]
  obtain ⟨hpProj, -, hpEp, hpRto, hpCong, hpAlg⟩ :=
    TcpLayerTopDataGeneralGo.urgent_report_loss_prefix inc.agreed rxLog x.t optUrg
  have hrxProj : proj rxLog = inc.proto ++ [.received x] :=
    TcpLayerTopDataRfcRx.proj_snoc_received _ _ _
  have hproj : proj (entries inc.log ++ Entry.received x m :: (TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report (Message := Msg) x.t (.urgent n)))) = inc.proto ++ [.received x] := by
    rw [hsplit, hpProj, hrxProj]
  have hended : ended (inc.proto ++ [.received x]) = false := by
    rw [TcpLayerTopHandshakePreEstRxTrace.ended_snoc_rx, hm.not_ended]; simp [hact]
  have hawait : awaitingRstClose (inc.proto ++ [.received x]) = false := by
    rw [TcpLayerTopHandshakePreEstRxTrace.awaitingRstClose_snoc_rx, hact]; rfl
  have habort : pendingAbort inc.agreed (inc.proto ++ [.received x]) = false :=
    TcpLayerTopHandshakePreEstRxTrace.pendingAbort_snoc_rx _ _ _
  have htime' : ∀ y ∈ entries inc.log ++ Entry.received x m :: (TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report (Message := Msg) x.t (.urgent n))), y.time ≤ x.t := by
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact htime y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact Nat.le_refl _
    cases optUrg with
    | none => cases hy
    | some n =>
      rw [TcpLayerTopDataProcBurst.optEntry_some, List.mem_singleton] at hy
      rw [hy]; exact Nat.le_refl _
  -- the send state after the receive
  have hack_una : x.seg.header.ack = (sndState inc.agreed inc.proto).una := hak.trans env.snd_una.symm
  have hun := TcpLayerTopDataGeneralGo.sndState_una_snoc_rx_at_una inc.agreed inc.proto x (TcpLayerTopDataGeneralGo.not_lt32_of_eq hack_una)
  have hnew : acksNew inc.agreed inc.proto x = false := by
    unfold acksNew; rw [hun, TcpProtoSpec.SendStream.lt32_self]
  have hiss : (sndState inc.agreed inc.proto).iss.isSome = true := by
    have hlt : c.send.iss.val < c.send.max.val := Nat.lt_of_le_of_lt env.iss_le_una eflight
    rw [(hm.snd_sync hft hlt).1]; rfl
  have hs : (sndState inc.agreed (inc.proto ++ [.received x])).iss.isSome = true ∧
      (sndState inc.agreed (inc.proto ++ [.received x])).nxt = UInt32.ofNat c.send.max.val := by
    rw [TcpLayerTopDataUserHelpers.sndState_snoc]
    unfold sndStep
    simp only
    split
    · exact ⟨hiss, env.snd_nxt⟩
    · split <;> exact ⟨hiss, env.snd_nxt⟩
  have hdiff : (UInt32.ofNat c.send.max.val - UInt32.ofNat c.send.una.val).toNat =
      c.send.max.val - c.send.una.val :=
    TcpLayerTopDataProcPos.ofNat32_sub_toNat env.una_le_max (by have := env.flight_le; omega)
  have hunaAfter : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      UInt32.ofNat c.send.una.val := hun.trans env.snd_una
  have hol : outstanding (sndState inc.agreed (inc.proto ++ [.received x]))
      (UInt32.ofNat c.send.una.val) = true := by
    exact TcpLayerTopDataUserHelpers.outstanding_una_true _ _ _ hs.1 hunaAfter hs.2 eflight
      env.flight_le
  -- our FIN, if sent, is not acknowledged after the receive: no TIME-WAIT, and
  -- LAST-ACK still waits for it
  have hnotFw2 : c.state ≠ .FinWait2 := by
    intro h
    have hum := hfw2 h
    rw [hum] at eflight
    exact Nat.lt_irrefl _ eflight
  have hofaEq : ourFinAcked inc.agreed (inc.proto ++ [.received x]) =
      ourFinAcked inc.agreed inc.proto := by
    unfold ourFinAcked
    rw [TcpLayerTopCloseArriveOpenFinRfc.ourFinSeq_snoc_received_open, hunaAfter, env.snd_una]
  have hofa : ourFinAcked inc.agreed (inc.proto ++ [.received x]) = false := by
    rw [hofaEq, (hm.state_sync hft).2.2.2]
    rcases env.state with h | h | h | h | h | h <;> rw [h] at hnotFw2 ⊢
    exact absurd rfl hnotFw2
  have hla : lastAck inc.agreed (inc.proto ++ [.received x]) = true →
      ourFinAcked inc.agreed (inc.proto ++ [.received x]) = false := fun _ => hofa
  have htw : timeWait inc.agreed (inc.proto ++ [.received x]) = false := by
    simp only [timeWait, hofa, Bool.and_false, Bool.false_and]
  -- the SACK history after the receive and `IsLost (SND.UNA)` on it
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  have hspan : c.send.max.val - c.send.una.val < 2147483648 := by
    have := env.flight_le; omega
  have hcyc : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
  have hU : 4294967296 ≤ c.send.una.val := by
    have := env.iss_lo; have := env.iss_le_una; omega
  obtain ⟨_, lifted, _, same⟩ := TcpLayerTopDataGeneralGoReact.same_ack_lift lwB lwE env hseg
    (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak)
  rw [same.mp hak] at lifted
  obtain ⟨_, _, -, -, -, -, -, ⟨mw, hr⟩, -⟩ := same_ack_congestion lwE env.sacked hlim env.cong
    env.cold (Nat.le_trans env.iss_lo env.iss_le_una) (Nat.le_of_lt env.max_lim) env.state hgo
    lifted le_rfl
  have hnss : c.state ≠ .SynSent := by
    rcases env.state with h | h | h | h | h | h <;> rw [h] <;> intro h' <;> cases h'
  have hntw : c.state ≠ .TimeWait := by
    rcases env.state with h | h | h | h | h | h <;> rw [h] <;> intro h' <;> cases h'
  obtain ⟨hlen, hadd0, hnone0⟩ := sack_read_added lwB lwE hm hft hnss hntw hiss hrep hsackArg
  obtain ⟨added, hadded⟩ : ∃ l : List SackBlock, l = (if sackAgreed inc.proto then
      x.seg.sackValues.flatten.filter
        (TcpLayerTopRowSackNative.specValid c.send.una.val c.send.max.val) else []) := ⟨_, rfl⟩
  have hadd : c.agreed.sack = conn.Sack.On →
      ((sack.val.take sack_len.val).map TcpSegmentRfc.blk).filter
        (TcpLayerTopRowSackNative.specValid c.send.una.val c.send.max.val) = added :=
    fun on => (hadd0 on).trans hadded.symm
  have hnone : (¬ (sack_len > 0#u8) ∨ c.agreed.sack = conn.Sack.Off) → added = [] :=
    fun why => hadded.trans (hnone0 why)
  have hok : TcpLayerTopRowSackNative.HistOk c.send.una.val c.send.max.val c.sacked.dropped.val
      (TcpLayerSackInv.boardOf (lwE.view c.sacked.rows) c.sacked.len)
      (sackedBlocksSinceRto inc.agreed (entries inc.log)) :=
    ⟨hsc.sack_right hft, hsc.sack_above hft, hsc.sack_hist hft⟩
  obtain ⟨hinv2, hok2⟩ := TcpLayerTopRowSackNative.sack_step_hist iR iM lwE c c2.sacked sack
    sack_len mw hr hlen env.sacked hU hlim env.una_le_max hspan hok hadd hnone
  have hhist' : sackedBlocksSinceRto inc.agreed rxLog =
      sackedBlocksSinceRto inc.agreed (entries inc.log) ++ added := by
    rw [hadded]
    exact TcpLayerTopRowSackNative.sackedBlocks_snoc_same_ack inc.agreed (entries inc.log) x m
      hact hack env.snd_una env.snd_nxt hunaAfter hspan (hsc.sack_right hft)
  have hcongRx : congestionNow rxLog = some pc := by
    show congestionNow (entries inc.log ++ [Entry.received x m]) = some pc
    rw [TcpLayerTopDataProcSnd.congestionNow_snoc_rx, hpc]
  obtain ⟨hsa, hsl⟩ := TcpLayerTopRowSackMerge.sack_lost_of_edge lwE c2.sacked hedge inc.agreed
    rxLog hlost hinv2 (by rw [hrxProj]; exact hol) (by rw [hrxProj]; exact hs.2) hcongRx hpsm
    env.una_le_max hspan (by rw [hhist']; exact hok2.right) (by rw [hhist']; exact hok2.above)
    (by rw [hhist']; exact hok2.hist)
  have hflightLog : flightSize inc.agreed (inc.proto ++ [.received x]) =
      c.send.max.val - c.send.una.val := by
    unfold flightSize
    simp only [hs.1, ite_true, hs.2, hunaAfter]
    exact hdiff
  -- outside a loss episode and a post-RTO recovery point
  obtain ⟨_, _, _, _, _, hrec, _, _, ⟨hrto, _⟩, _, _, hhistory⟩ := hm.cong_sync hft hestL
  have hno_episode : (lossEpisode inc.agreed (entries inc.log)).1 = none := by
    cases h : (lossEpisode inc.agreed (entries inc.log)).1 with
    | none => rfl
    | some ep =>
      have := hrec.mpr (Or.inr (by rw [h]; rfl))
      rw [enone] at this; cases this
  have hsteady : lossEpisode inc.agreed rxLog = lossEpisode inc.agreed (entries inc.log) := by
    rw [TcpLayerTopDataProcSnd.lossEpisode_snoc_rx]
    change (match (lossEpisode inc.agreed (entries inc.log)).1 with
      | some _ => _
      | none => _) = _
    rw [hno_episode]
    cases hprev : (lossEpisode inc.agreed (entries inc.log)).2 with
    | none => rfl
    | some _ => simp only [show proj (entries inc.log) = inc.proto from rfl,
        hnew, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hno_rto : rtoRecoveryPoint inc.agreed (entries inc.log) = none := by
    by_contra h
    have := hrtoStrict h
    omega
  have hrtoLog : rtoRecoveryPoint inc.agreed (entries inc.log ++ Entry.received x m :: (TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report (Message := Msg) x.t (.urgent n)))) =
      none := by
    rw [hsplit, hpRto, (TcpLayerTopDataProcRetransObs.retrans_obs_snoc_received _ _ _ _).2.2.2.2,
      hno_rto]
  have hepLog : lossEpisode inc.agreed (entries inc.log ++ Entry.received x m :: (TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report (Message := Msg) x.t (.urgent n)))) =
      lossEpisode inc.agreed (entries inc.log) := by
    rw [hsplit, hpEp, hsteady]
  have hcongLog : congestionNow (entries inc.log ++ Entry.received x m :: (TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report (Message := Msg) x.t (.urgent n)))) = some pc := by
    rw [hsplit, hpCong, TcpLayerTopDataProcSnd.congestionNow_snoc_rx, hpc]
  have hctxAlg : cubicOn (entries inc.log ++ Entry.received x m :: (TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report (Message := Msg) x.t (.urgent n)))) =
      isCubic c.settings.algorithm := by
    rw [hsplit, hpAlg, (TcpLayerTopDataProcSnd.settings_observers_snoc_process_open inc.agreed
      tcpEndpointConfig (entries inc.log) x m hact hsyn hm.not_ended).2.1, hm.settings_sync.2.1]
    cases c.settings.algorithm <;> rfl
  -- the SACK history after the report
  have hsackLog : sackIsLost inc.agreed (entries inc.log ++ Entry.received x m :: (TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report (Message := Msg) x.t (.urgent n))))
      (UInt32.ofNat c.send.una.val) = true := by
    have hblocks : sackedBlocksSinceRto inc.agreed (rxLog ++ (TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report (Message := Msg) x.t (.urgent n)))) = sackedBlocksSinceRto inc.agreed rxLog := by
      cases optUrg with
      | none => simp [TcpLayerTopDataProcBurst.optEntry]
      | some n =>
        simp only [TcpLayerTopDataProcBurst.optEntry_some]
        rw [sackedBlocksSinceRto_snoc]; rfl
    rw [hsplit]
    unfold sackIsLost
    rw [hpProj, hpCong, hblocks]
    exact hsl
  have hsaLog : sackAgreed (inc.proto ++ [.received x]) = true := by
    rw [← hrxProj]; exact hsa
  -- no fast retransmit eligibility: the duplicate test would have fired natively
  have hnotFast : entersFastRecovery inc.agreed (entries inc.log) x = false := by
    cases henter : entersFastRecovery inc.agreed (entries inc.log) x
    · rfl
    exfalso
    unfold entersFastRecovery at henter
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at henter
    obtain ⟨⟨⟨hdup, hcount⟩, -⟩, hnr⟩ := henter
    have hcovered := hnewrenoNone hnr
    -- a duplicate ACK carries no `<FIN>`
    have hnoFin : x.seg.header.flags.fin = false := by
      have source := hdup
      unfold isDuplicateAck at source
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at source
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, noFin⟩, _⟩, _⟩ := source
      exact noFin
    obtain ⟨ht, -, hfl, hhas, hlast⟩ :=
      (same_ack_dup_iff lwB lwE env hm hft hseg hiu hact hack hsyn hnoFin hak).mp hdup
    obtain ⟨_, _, _, _, hcnt, _⟩ := hm.cong_sync hft hestL
    have hnative : c.congestion.duplicate_acks.val = 2 := by
      by_cases hlt : c.congestion.duplicate_acks.val < 3
      · rw [hcnt hlt]; exact hcount
      · have h3 := (hm.cong_sync hft hestL).2.2.2.1.mp (by omega)
        omega
    apply hquiet hnoFin
    refine ⟨ht, hfl, hhas, hlast, ?_, hnative, ?_⟩
    · rw [enone]; intro h; cases h
    · show c.congestion.recover.val < c.send.una.val - 1
      omega
  have hfr := (TcpLayerTopDataProcBurst.duplicate_loss_observations inc.agreed (entries inc.log)
    x m optUrg (by show acksNew inc.agreed inc.proto x = false; exact hnew)).1
  have hfr' : fastRetransmitLoss inc.agreed (entries inc.log ++ Entry.received x m :: (TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report (Message := Msg) x.t (.urgent n))))
      x.t (UInt32.ofNat c.send.una.val) = false := by
    rw [← env.snd_una]
    exact hfr.trans hnotFast
  have hthreshold : c2.congestion.ssthresh.val ≤
      lossThresholdFor (cubicOn (entries inc.log ++ Entry.received x m :: (TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report (Message := Msg) x.t (.urgent n)))))
        (flightSize inc.agreed (proj (entries inc.log ++ Entry.received x m :: (TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report (Message := Msg) x.t (.urgent n))))))
        c2.congestion.mss.val := by
    rw [hctxAlg, hproj, hflightLog, hmss2]; exact ess
  -- the reaction
  have hsplitRs : lossSuffix c c2 x.t reduced =
      Entry.lossDetected x.t (UInt32.ofNat c.send.una.val) ::
        (TcpLayerTopDataProcBurst.optEntry (some (⟨c2.congestion.cwnd.val,
          c2.congestion.ssthresh.val, c2.congestion.mss.val⟩ : CongestionVars))
          (Entry.congestion x.t) ++ TcpLayerTopDataProcBurst.optCwnd reduced x.t) := rfl
  rw [hsplitRs]
  refine TcpLayerTopDataProcBurst.loss_detected_burst_ok (optCong := some _)
    (emitCwndRed := reduced) htr hnp htime'
    (by rw [hproj]; exact hended) (by rw [hproj]; exact hawait) (by rw [hproj]; exact habort)
    (by rw [hproj]; exact hla) (by rw [hproj]; exact htw)
    ⟨by rw [hproj]; exact hol, Or.inl ⟨by rw [hproj]; exact hsaLog, Or.inr hsackLog⟩,
      fun _ => hrtoLog⟩ ?_ (fun _ => ⟨_, rfl, hthreshold⟩) ?_
  · intro v hv
    cases hv
    refine ⟨⟨pc, hcongLog, ?_⟩, ?_⟩
    · simp only [hfr', Bool.false_eq_true, ↓reduceIte]
      refine ⟨hthreshold, ?_⟩
      have h := ecw
      exact Or.inr (by show c2.congestion.cwnd.val ≤ _; omega)
    · have hcapEq : smssCap (tcpLocalConfigOf rb key) net inc.agreed
          ((entries inc.log ++ Entry.received x m :: (TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report (Message := Msg) x.t (.urgent n)))) ++
            [Entry.lossDetected x.t (UInt32.ofNat c.send.una.val)]) =
          smssCap (tcpLocalConfigOf rb key) net inc.agreed rxLog := by
        rw [TcpLayerTopDataGeneralGo.smssCap_snoc_lossDetected, hsplit]
        cases optUrg with
        | none => simp [TcpLayerTopDataProcBurst.optEntry]
        | some n =>
          simp only [TcpLayerTopDataProcBurst.optEntry_some]
          exact TcpLayerTopDataGeneralGo.smssCap_snoc_report _ _ _ _ _ _
      have hcnLoss : congestionNow ((entries inc.log ++ Entry.received x m :: (TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report (Message := Msg) x.t (.urgent n)))) ++
            [Entry.lossDetected x.t (UInt32.ofNat c.send.una.val)]) =
          congestionNow (entries inc.log ++ Entry.received x m :: (TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report (Message := Msg) x.t (.urgent n)))) := by
        unfold congestionNow; simp
      refine ⟨?_, fun pc' hpc' => Or.inl ?_⟩
      · show c2.congestion.mss.val ≤ _
        rw [hcapEq, hmss2]; exact hsmssCap
      · rw [hcnLoss, hcongLog] at hpc'
        obtain rfl := Option.some.inj hpc'
        show c2.congestion.mss.val ≤ pc.smss
        rw [hpsm, hmss2]
  · dsimp only
    intro hp
    rcases hp with ⟨hactive, -⟩ | ⟨_, prev, hprev_eq, hstart, _⟩
    · rw [hepLog, hno_episode] at hactive; cases hactive
    have hcap : PrevLossCap c = true := by
      rw [hepLog] at hprev_eq
      have hp := hhistory.1
      unfold rowPreviousLoss at hp
      rw [hprev_eq] at hp
      obtain ⟨hnonzero, hstartEq, _, _, hlt0, _, hspan, -⟩ := hp
      have hlt := hlt0 hno_episode
      have hle : c.send_cold.prev_loss_start.val ≤ c.send.una.val := by
        by_contra h
        have hfalse := TcpLayerTopDataProcPos.le32_ofNat_false (Nat.lt_of_not_ge h)
          (Nat.le_of_lt hspan)
        rw [hstartEq, hstart] at hfalse
        cases hfalse
      simp [PrevLossCap, hnonzero, hle, hlt]
    obtain ⟨cs, cw⟩ := ecap hcap
    refine ⟨_, pc, rfl, hcongLog, ?_, ?_, ?_, hthreshold⟩
    · show c2.congestion.cwnd.val < pc.cwnd ∨ pc.cwnd ≤ c2.congestion.mss.val
      rw [hmss2]
      cases halg : c.settings.algorithm <;> rw [halg] at cw <;> dsimp only at cw
      · by_cases hsmall : pc.cwnd ≤ c.congestion.mss.val
        · exact Or.inr hsmall
        · left; omega
      · by_cases hsmall : pc.cwnd ≤ c.congestion.mss.val
        · exact Or.inr hsmall
        · left
          simp only [show pc.cwnd > c.congestion.mss.val by omega, ↓reduceIte] at cw
          omega
    · show c2.congestion.ssthresh.val < pc.ssthresh ∨ pc.ssthresh ≤ 2 * c2.congestion.mss.val
      rw [hmss2]; omega
    · show c2.congestion.cwnd.val ≤ (if cubicOn _ then c2.congestion.ssthresh.val
        else max (pc.cwnd / 2) c2.congestion.mss.val)
      rw [hctxAlg, hmss2]
      cases halg : c.settings.algorithm
      · rw [halg] at cw; simpa [isCubic] using cw
      · simpa [isCubic] using ecw

#print axioms same_ack_sack_entry_step
#print axioms same_ack_cut_step

end SameAckBounds

#print axioms noPending_append_reactions
#print axioms tail_obligations_of_noPending
#print axioms congestion_burst_ok
#print axioms duplicate_ack_quiet
#print axioms cubic_duplicate_ack_quiet
#print axioms duplicate_quiet
#print axioms same_ack_congestion
#print axioms congestionStepOk_same_ack
#print axioms same_ack_congestion_step
#print axioms same_ack_isDuplicateAck
#print axioms same_ack_record_bounds
#print axioms same_ack_record_step

end TcpLayerTopDataGeneralGoReactCong
