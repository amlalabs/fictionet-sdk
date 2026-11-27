import TcpLayerTopDataGeneralGoReact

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
        (match e' with | .lossDetected _ _ | .timerExpired _ => False | _ => True)) →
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
        (match e' with | .lossDetected _ _ | .timerExpired _ => False | _ => True)) →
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
      exact TcpLayerTopDataTickBurst.eventOk_cwndReduced_of_open htr.2.2.2.2.1 hend hrst hab hla htw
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
  (od.recovery ≠ .Fast → nw.cwnd = od.cwnd)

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

/-- Reno's `duplicate_ack` when it answers no fast retransmit. -/
theorem duplicate_ack_quiet {c c' : congestion.Congestion} {flight una next : U64}
    {res : conn.Resend}
    (h : congestion.duplicate_ack c flight una next = ok (c', res))
    (hres : res ≠ .First) : DupQuiet c c' := by
  rcases c with ⟨cw, ss, ms, dup, rec, re, rcv, rep⟩
  unfold congestion.duplicate_ack at h
  obtain ⟨i, hi, h⟩ := bind_ok_inv h
  have hiv : i = core.num.U64.saturating_add dup 1#u64 := (ok_inj hi).symm
  subst hiv
  cases rec with
  | Fast =>
    simp only [bind_ok, ↓reduceIte] at h
    obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
    obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj h)
    have := sat_add_val' hi1
    exact ⟨rfl, sat_one_val dup, by show i1.val ≤ cw.val + ms.val; omega, fun hn => absurd rfl hn⟩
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
        exact ⟨rfl, sat_one_val dup, Nat.le_add_right _ _, fun _ => rfl⟩
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj h)
      exact ⟨rfl, sat_one_val dup, Nat.le_add_right _ _, fun _ => rfl⟩

/-- CUBIC's `cubic_duplicate_ack` when it answers no fast retransmit; the
CUBIC state is kept. -/
theorem cubic_duplicate_ack_quiet {c c' : congestion.Congestion} {cb cb' : congestion.Cubic}
    {flight una next : U64} {res : conn.Resend}
    (h : congestion.cubic_duplicate_ack c cb flight una next = ok (c', cb', res))
    (hres : res ≠ .First) : DupQuiet c c' ∧ cb' = cb := by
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
    exact ⟨⟨rfl, sat_one_val dup, by show i3.val ≤ cw.val + ms.val; omega, fun hn => absurd rfl hn⟩, rfl⟩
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
        exact ⟨⟨rfl, sat_one_val dup, Nat.le_add_right _ _, fun _ => rfl⟩, rfl⟩
    · obtain ⟨rfl, h2⟩ := Prod.mk.inj (ok_inj h)
      obtain ⟨rfl, -⟩ := Prod.mk.inj h2
      exact ⟨⟨rfl, sat_one_val dup, Nat.le_add_right _ _, fun _ => rfl⟩, rfl⟩

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- `sack_recovery` changes only cwnd in the congestion state, and only lowers it. -/
theorem sack_recovery_congestion {x d : conn.Conn B E}
    (h : arrive.Conn.sack_recovery iR iM eR eM x = ok d) :
    d.congestion = { x.congestion with cwnd := d.congestion.cwnd } ∧
      d.congestion.cwnd.val ≤ x.congestion.cwnd.val ∧ d.cc = x.cc := by
  unfold arrive.Conn.sack_recovery at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨cg, hcg, h⟩ := bind_ok_inv h
  obtain ⟨hw, heq⟩ := TcpLayerNewReno.sack_window_rfc _ _ _ _ hcg
  have hd : d.congestion = cg ∧ d.cc = x.cc := by
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    split at h
    · rw [← ok_inj h]; exact ⟨rfl, rfl⟩
    · split at h
      · rw [← ok_inj h]; exact ⟨rfl, rfl⟩
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        split at h
        · rw [← ok_inj h]; exact ⟨rfl, rfl⟩
        · obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
          simp only [uncurry_apply_pair] at h
          split at h
          · rw [← ok_inj h]; exact ⟨rfl, rfl⟩
          · obtain ⟨_, _, h⟩ := bind_ok_inv h
            rw [← ok_inj h]; exact ⟨rfl, rfl⟩
  rw [hd.1]
  exact ⟨heq, by rw [hw]; exact Nat.min_le_left _ _, hd.2⟩

/-- A changed ACK window bypasses duplicate counting. During fast recovery it
still refreshes the recovery round and can reduce the SACK send window. -/
theorem duplicate_window_changed_frame {c d : conn.Conn B E} {window : U16}
    {ece newSack : Bool}
    (moved : c.incarnation.has_rx_ack_window = false ∨
      c.incarnation.last_rx_ack_window ≠ window)
    (run : arrive.Conn.duplicate iR iM eR eM c window ece newSack = ok d) :
    (c.incarnation.congestion.recovery ≠ .Fast → d = c) ∧
    d.congestion = { c.congestion with cwnd := d.congestion.cwnd } ∧
    d.congestion.cwnd.val ≤ c.congestion.cwnd.val ∧ d.cc = c.cc := by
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
  have roundFrame : ∃ count, rounded = { c with incarnation.send_cold.ep_seg_sent := count } := by
    cases hf : fast
    · simp only [hf, Bool.false_eq_true, ↓reduceIte] at roundRun
      exact ⟨c.incarnation.send_cold.ep_seg_sent, (ok_inj roundRun).symm⟩
    · simp only [hf, ↓reduceIte] at roundRun
      exact TcpLayerArrive.ep_round_check_result iR iM eR eM c rounded false roundRun
  obtain ⟨count, rfl⟩ := roundFrame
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
      d.congestion.cwnd.val ≤ c.congestion.cwnd.val ∧ d.cc = c.cc := by
    subst d
    refine ⟨fun h => ?_, rfl, le_rfl, rfl⟩
    exact (ok_inj (by simpa only [notFast h, Bool.false_eq_true, ↓reduceIte] using roundRun)).symm
  cases hr : rounded.incarnation.congestion.repair
  · rw [hr, bind_ok] at run
    simp only [uncurry_apply_pair, Bool.and_false, Bool.false_eq_true, ↓reduceIte, ← hr] at run
    exact finish (ok_inj run).symm
  · rw [hr, bind_ok] at run
    simp only [uncurry_apply_pair, Bool.and_true, ← hr] at run
    cases hf : fast
    · simp only [hf, Bool.false_eq_true, ↓reduceIte] at run
      exact finish (ok_inj run).symm
    · simp only [hf, ↓reduceIte] at run
      obtain ⟨hc, hl, hcc⟩ := sack_recovery_congestion run
      have isFast : c.incarnation.congestion.recovery = .Fast := by
        by_contra h
        rw [notFast h] at hf
        cases hf
      exact ⟨fun h => (h isFast).elim, hc, hl, hcc⟩

private theorem dupQuiet_ece {c0 c' : congestion.Congestion} {i i1 : U64}
    (hq : DupQuiet c0 c') (hi : seq.min64 c'.cwnd c0.cwnd = ok i)
    (hi1 : seq.min64 c'.ssthresh c0.ssthresh = ok i1) :
    DupQuiet c0 { c' with cwnd := i, ssthresh := i1 } := by
  obtain ⟨heq, hdup, hle, hnf⟩ := hq
  have hiv := TcpLayerCongestion.min64_val hi
  have hi1v := TcpLayerCongestion.min64_val hi1
  have hss : c'.ssthresh = c0.ssthresh := by rw [heq]
  have hi1e : i1 = c0.ssthresh := UScalar.eq_of_val_eq (by rw [hi1v, hss]; exact Nat.min_self _)
  subst hi1e
  refine ⟨?_, hdup, ?_, fun hn => ?_⟩
  · rw [heq]
  · show i.val ≤ _; omega
  · apply UScalar.eq_of_val_eq
    show i.val = _
    rw [hiv, hnf hn]; exact Nat.min_self _

private theorem dupQuiet_sack {c0 c' c'' : congestion.Congestion}
    (hq : DupQuiet c0 c') (heq : c'' = { c' with cwnd := c''.cwnd })
    (hle : c''.cwnd.val ≤ c'.cwnd.val) (hfast : c0.recovery = .Fast) :
    DupQuiet c0 c'' := by
  obtain ⟨heq', hdup, hle', -⟩ := hq
  refine ⟨?_, by rw [heq]; exact hdup, by omega, fun hn => absurd hfast hn⟩
  rw [heq]; conv_lhs => rw [heq']

private theorem dupQuiet_raise {c0 c' : congestion.Congestion}
    (hq : DupQuiet c0 c') (hfast : c0.recovery = .Fast) :
    DupQuiet c0 { c' with cwnd := c0.cwnd } := by
  obtain ⟨heq, hdup, -, -⟩ := hq
  refine ⟨?_, hdup, Nat.le_add_right _ _, fun hn => absurd hfast hn⟩
  rw [heq]

/-- `duplicate` on a row whose congestion state does not pass `DupFirstGuard`
at SND.UNA: an ACK with a window other than the last one heard changes
nothing; otherwise the congestion state takes a quiet duplicate step and the
CUBIC state is kept. -/
theorem duplicate_quiet {c d : conn.Conn B E} {window : U16} {ece : Bool}
    (hmss : c.congestion.mss.val ≤ 65535)
    (h : arrive.Conn.duplicate iR iM eR eM c window ece = ok d) :
    ((c.has_rx_ack_window = false ∨ c.last_rx_ack_window ≠ window) → d = c) ∧
    (c.has_rx_ack_window = true → c.last_rx_ack_window = window →
      ¬ TcpLayerTopCloseArriveCcSpec.DupFirstGuard c.congestion c.send.una →
      DupQuiet c.congestion d.congestion ∧ d.cc = c.cc) := by
  unfold arrive.Conn.duplicate at h
  by_cases hw : ((¬ c.has_rx_ack_window) || (c.last_rx_ack_window != window)) = true
  · simp only [hw, ↓reduceIte] at h
    have hd := ok_inj h
    refine ⟨fun _ => hd.symm, fun hs hl => ?_⟩
    simp [hs, hl] at hw
  · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h
    refine ⟨fun hn => ?_, fun _ _ hguard => ?_⟩
    · exfalso; apply hw
      rcases hn with hn | hn
      · simp [hn]
      · simp [hn]
    obtain ⟨flight, hfl, h⟩ := bind_ok_inv h
    obtain ⟨⟨r, wasFast⟩, hr, h⟩ := bind_ok_inv h
    have hrec : r = c.congestion.recovery := by
      cases hc : c.congestion.recovery <;> rw [hc] at hr <;>
        exact (Prod.mk.inj (ok_inj hr)).1.symm
    -- the algorithm's step: quiet, from the guard
    obtain ⟨⟨cA, cbA, algo, res⟩, hA, h⟩ := bind_ok_inv h
    have hstep : DupQuiet c.congestion cA ∧ cbA = c.cc.cubic ∧ res ≠ conn.Resend.First := by
      cases halg : c.cc.algorithm <;> rw [halg] at hA
      · obtain ⟨⟨c2, r1⟩, h2, hA⟩ := bind_ok_inv hA
        have e := ok_inj hA
        simp only [Prod.mk.injEq] at e
        obtain ⟨e1, e2, -, e4⟩ := e
        have h2' : congestion.duplicate_ack c.congestion flight c.send.una c.send.max =
            ok (c2, r1) := by rw [hrec] at h2; exact h2
        obtain ⟨c2', r1', hrun, -, -, -, -, -, hfirst, -⟩ :=
          TcpLayerTopCloseArriveCcSpec.duplicate_ack_total_spec c.congestion flight
            c.send.una c.send.max hmss
        rw [hrun] at h2'
        obtain ⟨h2a, h2b⟩ := Prod.mk.inj (ok_inj h2')
        have hnf : r1' ≠ conn.Resend.First := fun hf => hguard (hfirst.mp hf)
        refine ⟨?_, e2.symm, ?_⟩
        · rw [← e1, ← h2a]; exact duplicate_ack_quiet hrun hnf
        · rw [← e4, ← h2b]; exact hnf
      · obtain ⟨⟨c2, cb, r1⟩, h2, hA⟩ := bind_ok_inv hA
        have e := ok_inj hA
        simp only [Prod.mk.injEq] at e
        obtain ⟨e1, e2, -, e4⟩ := e
        have h2' : congestion.cubic_duplicate_ack c.congestion c.cc.cubic flight c.send.una
            c.send.max = ok (c2, cb, r1) := by rw [hrec] at h2; exact h2
        obtain ⟨c2', cb', r1', hrun, -, -, -, -, -, hfirst, -⟩ :=
          TcpLayerTopCloseArriveCcSpec.cubic_duplicate_ack_total_spec c.congestion c.cc.cubic
            flight c.send.una c.send.max hmss
        rw [hrun] at h2'
        have e' := ok_inj h2'
        simp only [Prod.mk.injEq] at e'
        obtain ⟨h2a, h2b, h2c⟩ := e'
        have hnf : r1' ≠ conn.Resend.First := fun hf => hguard (hfirst.mp hf)
        obtain ⟨hq, hcb⟩ := cubic_duplicate_ack_quiet hrun hnf
        refine ⟨?_, ?_, ?_⟩
        · rw [← e1, ← h2a]; exact hq
        · rw [← e2, ← h2b, hcb]
        · rw [← e4, ← h2c]; exact hnf
    obtain ⟨hq, hcb, hnf⟩ := hstep
    subst hcb
    -- the ECN-Echo minimum
    obtain ⟨cE, hE, h⟩ := bind_ok_inv h
    have hqE : DupQuiet c.congestion cE := by
      cases ece
      · simp only [Bool.false_eq_true, ↓reduceIte] at hE
        rw [← ok_inj hE]; exact hq
      · simp only [↓reduceIte] at hE
        obtain ⟨i, hi, hE⟩ := bind_ok_inv hE
        obtain ⟨i1, hi1, hE⟩ := bind_ok_inv hE
        rw [← ok_inj hE]
        exact dupQuiet_ece hq hi hi1
    -- no fast retransmit
    obtain ⟨b, hb, h⟩ := bind_ok_inv h
    have hbf : b = false := by
      cases res with
      | No => exact (ok_inj hb).symm
      | First => exact absurd rfl hnf
      | Lost => exact (ok_inj hb).symm
    subst hbf
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨self1, hs1, h⟩ := bind_ok_inv h
    have hs1e := (ok_inj hs1).symm
    subst hs1e
    obtain ⟨⟨r1, b1⟩, hb1, h⟩ := bind_ok_inv h
    obtain ⟨⟨r2, b2⟩, hb2, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    have hrec1 : r1 = cE.recovery ∧ (b1 = true ↔ cE.recovery = .Fast) := by
      cases hc : cE.recovery <;> simp only [hc] at hb1 <;>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hb1) <;> simp
    have hrep1 : r2 = cE.repair ∧ (b2 = true ↔ cE.repair = .Sack) := by
      cases hc : cE.repair <;> simp only [hc] at hb2 <;>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hb2) <;> simp
    have hsame : ({ cE with recovery := r1, repair := r2 } : congestion.Congestion) = cE := by
      rw [hrec1.1, hrep1.1]
    rw [hsame] at h
    split at h
    · rename_i hbb
      have hfastE : cE.recovery = .Fast := hrec1.2.mp (by simp at hbb; exact hbb.1)
      have hfast : c.congestion.recovery = .Fast := by
        have := hqE.1; rw [this] at hfastE; exact hfastE
      obtain ⟨s2, hs2, h⟩ := bind_ok_inv h
      obtain ⟨hcg2, hle2, hcc2⟩ := sack_recovery_congestion hs2
      have hq2 : DupQuiet c.congestion s2.congestion := dupQuiet_sack hqE hcg2 hle2 hfast
      split at h
      · rw [← ok_inj h]
        exact ⟨dupQuiet_raise hq2 hfast, hcc2⟩
      · rw [← ok_inj h]
        exact ⟨hq2, hcc2⟩
    · rw [← ok_inj h]
      exact ⟨hqE, rfl⟩


/-- A duplicate ACK with an unchanged window keeps the quiet congestion
bounds when it does not request the first fast retransmission. -/
theorem duplicate_quiet_same_window {c d : conn.Conn B E} {window : U16}
    {ece newSack : Bool} (hmss : c.congestion.mss.val ≤ 65535)
    (heard : c.has_rx_ack_window = true) (lastWindow : c.last_rx_ack_window = window)
    (hguard : ¬ TcpLayerTopCloseArriveCcSpec.DupFirstGuard c.congestion c.send.una)
    (h : arrive.Conn.duplicate iR iM eR eM c window ece newSack = ok d) :
    DupQuiet c.congestion d.congestion ∧ d.cc = c.cc := by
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
  obtain ⟨count, rfl⟩ : ∃ count, rounded = { c with incarnation.send_cold.ep_seg_sent := count } := by
    cases hf : fast
    · simp only [hf, Bool.false_eq_true, ↓reduceIte] at roundRun
      exact ⟨c.incarnation.send_cold.ep_seg_sent, (ok_inj roundRun).symm⟩
    · simp only [hf, ↓reduceIte] at roundRun
      exact TcpLayerArrive.ep_round_check_result iR iM eR eM c rounded false roundRun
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
  obtain ⟨⟨sc, lossFlight⟩, _, h⟩ := bind_ok_inv h
  -- the algorithm's step: quiet, from the guard
  obtain ⟨⟨cA, ccA, res⟩, hA, h⟩ := bind_ok_inv h
  have hstep : DupQuiet c.congestion cA ∧ ccA = c.cc ∧ res ≠ conn.Resend.First := by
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
      refine ⟨?_, e2.symm, ?_⟩
      · rw [← e1, ← h2a]; exact duplicate_ack_quiet hrun hnf
      · rw [← e4, ← h2b]; exact hnf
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
      obtain ⟨hq, hcb⟩ := cubic_duplicate_ack_quiet hrun hnf
      refine ⟨?_, ?_, ?_⟩
      · rw [← e1, ← h2a]; exact hq
      · rw [← e2, ← h2b, hcb]
      · rw [← e4, ← h2c]; exact hnf
  obtain ⟨hq, hcb, hnf⟩ := hstep
  subst ccA
  -- the ECN-Echo minimum
  obtain ⟨cE, hE, h⟩ := bind_ok_inv h
  have hqE : DupQuiet c.congestion cE := by
    cases ece
    · simp only [Bool.false_eq_true, ↓reduceIte] at hE
      rw [← ok_inj hE]; exact hq
    · simp only [↓reduceIte] at hE
      obtain ⟨i, hi, hE⟩ := bind_ok_inv hE
      obtain ⟨i1, hi1, hE⟩ := bind_ok_inv hE
      rw [← ok_inj hE]
      exact dupQuiet_ece hq hi hi1

  obtain ⟨self2, grantRun, h⟩ := bind_ok_inv h
  have creditFrame : self2.congestion = cE ∧ self2.cc = c.cc := by
    split at grantRun
    · unfold conn.Conn.clear_limited_transmit at grantRun
      simp only [lift, bind_ok] at grantRun
      split at grantRun <;> rw [← ok_inj grantRun] <;> exact ⟨rfl, rfl⟩
    · obtain ⟨⟨_, _⟩, _, grantRun⟩ := bind_ok_inv grantRun
      obtain ⟨_, _, grantRun⟩ := bind_ok_inv grantRun
      obtain ⟨⟨_, _⟩, _, grantRun⟩ := bind_ok_inv grantRun
      simp only [uncurry_apply_pair] at grantRun
      rw [← ok_inj grantRun]
      exact ⟨rfl, rfl⟩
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
    obtain ⟨hcg, hle, hcc⟩ := sack_recovery_congestion h
    rw [creditFrame.1] at hcg hle
    exact ⟨dupQuiet_sack hqE hcg hle hfast, hcc.trans creditFrame.2⟩
  · rw [← ok_inj h, creditFrame.1]
    exact ⟨hqE, creditFrame.2⟩

end DuplicateQuiet

/-! ## The congestion state after the ACK check on the same-ACK slice -/

section AckCongestion

open TcpLayerArrive (bind_ok_inv ok_inj)

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

private theorem update_window_scaled_cong {x d : conn.Conn B E} {p a w : U64}
    (h : arrive.Conn.update_window_scaled iR iM eR eM x p a w = ok d) :
    d.congestion = x.congestion := by
  unfold arrive.Conn.update_window_scaled at h
  iterate 4 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
  split at h <;> (rw [← ok_inj h])

private theorem zwp_acked_cong {x d : conn.Conn B E}
    (h : alive.Conn.zwp_acked iR iM eR eM x = ok d) : d.congestion = x.congestion := by
  obtain ⟨cm, hrun, -⟩ := TcpLayerTopCloseArriveSyncSpec.zwp_acked_spec iR iM eR eM x
  rw [hrun] at h
  rw [← ok_inj h]

private theorem take_window_cong {x d : conn.Conn B E} {p u a w : U64}
    (h : arrive.Conn.take_window iR iM eR eM x p u a w = ok d) : d.congestion = x.congestion := by
  unfold arrive.Conn.take_window at h
  obtain ⟨y, hy, h⟩ := bind_ok_inv h
  have a1 := update_window_scaled_cong hy
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · rw [zwp_acked_cong h]; exact a1
    · rw [← ok_inj h]; exact a1
  · rw [← ok_inj h]; exact a1

private theorem after_ack_cong {x d : conn.Conn B E} {st : arrive.Step}
    (h : arrive.Conn.after_ack iR iM eR eM x = ok (st, d)) (hst : x.state = .Established) :
    d.congestion = x.congestion := by
  obtain ⟨st', d', hrun, hnot, hfa⟩ := TcpLayerTopCloseArriveSpec.after_ack_spec iR iM eR eM x
  rw [hrun] at h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj h)
  by_cases hf : (match x.send.fin with | .Sent at' => x.send.una.val > at'.val | _ => false)
  · obtain ⟨-, -, -, other⟩ := hfa hf
    rw [(other (by rw [hst]; intro h; cases h) (by rw [hst]; intro h; cases h)
      (by rw [hst]; intro h; cases h)).2]
  · rw [(hnot hf).2]

/-- The congestion state the ACK check leaves on an ESTABLISHED row whose
segment acknowledges SND.UNA: the ECN-Echo step's state `cg` (only lowered,
`EceAckFrame`), then, for a segment that `duplicate` handles (no text, no FIN,
data in flight, the last window heard) and that starts no fast retransmit
(`DupFirstGuard` fails on `cg`), a quiet duplicate step, and for every other
segment `cg` itself. Read from the translated `arrive_ack_with`. -/
theorem same_ack_congestion (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.send.una.val c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val)
    (hwf : TcpLayerTopInv.CongestionWf c.congestion c.cc.cubic)
    (hest : c.state = .Established)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una seg.ack = ok c.send.una) :
    ∃ cg : congestion.Congestion,
      TcpLayerTopCloseArriveAckSpec.EceAckFrame c.congestion cg ∧
      ((seg.text = 0#usize ∧ ((seg.flags &&& arrive.FIN) != 0#u8) = false ∧
          c.send.una.val < c.send.max.val ∧ c.has_rx_ack_window = true ∧
          c.last_rx_ack_window = seg.window) →
        ¬ TcpLayerTopCloseArriveCcSpec.DupFirstGuard cg c.send.una → DupQuiet cg c2.congestion) ∧
      (¬ (seg.text = 0#usize ∧ ((seg.flags &&& arrive.FIN) != 0#u8) = false ∧
          c.send.una.val < c.send.max.val ∧ c.has_rx_ack_window = true ∧
          c.last_rx_ack_window = seg.window) →
        c2.congestion = cg) := by
  unfold arrive.Conn.arrive_ack_with at hgo
  rw [hlift, bind_ok] at hgo
  obtain ⟨low, -, hgo⟩ := bind_ok_inv hgo
  split at hgo
  · cases (Prod.mk.inj (ok_inj hgo)).1
  rw [hest] at hgo
  simp only [bind_ok, uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    Bool.false_or, lt_self_iff_false, decide_false, Bool.and_false] at hgo
  -- `accept_ack` on the row with its own state
  have hc : ({ c with state := conn.State.Established } : conn.Conn B E) = c := by rw [← hest]
  rw [hc] at hgo
  unfold arrive.Conn.accept_ack at hgo
  obtain ⟨i, -, hgo⟩ := bind_ok_inv hgo
  obtain ⟨offered, -, hgo⟩ := bind_ok_inv hgo
  obtain ⟨mw, -, hgo⟩ := bind_ok_inv hgo
  rw [hest] at hgo
  simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hgo
  obtain ⟨⟨s1, b1⟩, hs1, hgo⟩ := bind_ok_inv hgo
  have hs1e : s1 = c.agreed.sack := by
    cases hk : c.agreed.sack <;> rw [hk] at hs1 <;> exact (Prod.mk.inj (ok_inj hs1)).1.symm
  subst hs1e
  obtain ⟨self1, h1, hgo⟩ := bind_ok_inv hgo
  -- the SACK step keeps the congestion state, the window heard, SND.UNA and SND.MAX
  have hself1 : self1.congestion = c.congestion ∧ self1.has_rx_ack_window = c.has_rx_ack_window ∧
      self1.last_rx_ack_window = c.last_rx_ack_window ∧ self1.send.una = c.send.una ∧
      self1.send.max = c.send.max ∧ self1.cc = c.cc ∧ self1.agreed.ecn = c.agreed.ecn ∧
      self1.state = .Established := by
    split at h1
    · obtain ⟨sk, cm, hrun, -⟩ := TcpLayerTopCloseArriveAckSpec.ingest_sack_blocks_total_spec
        iR iM eR eM lwE
        ({ c with
            state := conn.State.Established, agreed := { c.agreed with sack := c.agreed.sack },
            send := { c.send with max_window := mw } } : conn.Conn B E) sack sack_len hsacked hlim
      rw [hrun] at h1
      rw [← ok_inj h1]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [← ok_inj h1]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨⟨e, b2⟩, he, hgo⟩ := bind_ok_inv hgo
  have hee : e = self1.agreed.ecn := by
    cases hk : self1.agreed.ecn <;> rw [hk] at he <;> exact (Prod.mk.inj (ok_inj he)).1.symm
  subst hee
  have hs1eta : ({ self1 with agreed := { self1.agreed with ecn := self1.agreed.ecn } } :
      conn.Conn B E) = self1 := rfl
  obtain ⟨b3, -, hgo⟩ := bind_ok_inv hgo
  obtain ⟨self2, h2, hgo⟩ := bind_ok_inv hgo
  rw [hs1eta] at h2
  have hwf1 : TcpLayerTopInv.CongestionWf self1.congestion self1.cc.cubic := by
    rw [hself1.1, hself1.2.2.2.2.2.1]; exact hwf
  -- the ECN-Echo step: only lowers the congestion state
  have hself2 : TcpLayerTopCloseArriveAckSpec.EceAckFrame c.congestion self2.congestion ∧
      self2.has_rx_ack_window = c.has_rx_ack_window ∧
      self2.last_rx_ack_window = c.last_rx_ack_window ∧ self2.send.una = c.send.una ∧
      self2.send.max = c.send.max ∧ self2.cc.algorithm = c.cc.algorithm ∧
      self2.state = .Established := by
    split at h2
    · obtain ⟨cm, tm, cg, ecn', cb, hrun, -, -, -, -, -, -, -, -, -, -, -, -, hframe⟩ :=
        TcpLayerTopCloseArriveAckSpec.handle_ece_total_frame_spec iR iM eR eM self1 hwf1
      rw [hrun] at h2
      rw [← ok_inj h2]
      rw [hself1.1] at hframe
      exact ⟨hframe, hself1.2.1, hself1.2.2.1, hself1.2.2.2.1, hself1.2.2.2.2.1,
        by rw [hself1.2.2.2.2.2.1], hself1.2.2.2.2.2.2.2⟩
    · rw [← ok_inj h2]
      exact ⟨by rw [hself1.1]; exact ⟨rfl, rfl, rfl, rfl, le_rfl, le_rfl⟩, hself1.2.1,
        hself1.2.2.1, hself1.2.2.2.1, hself1.2.2.2.2.1, by rw [hself1.2.2.2.2.2.1],
        hself1.2.2.2.2.2.2.2⟩
  obtain ⟨hframe, hhas, hlast, huna, hmax, halg, hst2⟩ := hself2
  refine ⟨self2.congestion, hframe, ?_⟩
  -- the duplicate stage: SEG.ACK is SND.UNA, so no advance
  obtain ⟨self3, h3, hgo⟩ := bind_ok_inv hgo
  have hnoadv : ((self2.send.una < c.send.una) && (c.send.una <= self2.send.max)) = false := by
    rw [huna]; simp
  rw [hnoadv] at h3
  simp only [Bool.false_eq_true, ↓reduceIte, TcpLayerTopCloseArriveSpec.arrive_has_spec,
    bind_ok] at h3
  -- the rest of the ACK check keeps the congestion state
  have hst3 : self3.state = .Established := by
    split at h3
    · rw [(TcpLayerArrive.duplicate_frame iR iM eR eM _ _ _ _ h3).2.1]; exact hst2
    · rw [← ok_inj h3]; exact hst2
  have hrest : c2.congestion = self3.congestion := by
    obtain ⟨self4, h4, hgo⟩ := bind_ok_inv hgo
    have s4 : self4.state = .Established := by
      split at h4
      · obtain ⟨_, _, h4⟩ := bind_ok_inv h4
        rw [(TcpLayerArrive.take_window_frame iR iM eR eM _ _ _ _ _ _ h4).2.1]; exact hst3
      · rw [← ok_inj h4]; exact hst3
    have e4 : self4.congestion = self3.congestion := by
      split at h4
      · obtain ⟨_, _, h4⟩ := bind_ok_inv h4
        have e := take_window_cong h4
        exact e
      · rw [← ok_inj h4]
    obtain ⟨self5, h5, hgo⟩ := bind_ok_inv hgo
    have e5 : self5.congestion = self4.congestion := by
      split at h5
      · exact zwp_acked_cong h5
      · rw [← ok_inj h5]
    obtain ⟨b4, -, hgo⟩ := bind_ok_inv hgo
    obtain ⟨self6, h6, hgo⟩ := bind_ok_inv hgo
    have e6 : self6.congestion = self5.congestion ∧ self6.state = self5.state := by
      split at h6
      · obtain ⟨idl, w, hrun, -⟩ := TcpLayerTopCloseArriveSpec.arm_idle_general_spec iR iM eR eM self5
        rw [hrun] at h6
        rw [← ok_inj h6]; exact ⟨rfl, rfl⟩
      · rw [← ok_inj h6]; exact ⟨rfl, rfl⟩
    have s5 : self5.state = .Established := by
      split at h5
      · rw [(TcpLayerArrive.zwp_acked_frame iR iM eR eM _ _ h5).2.1]; exact s4
      · rw [← ok_inj h5]; exact s4
    rw [after_ack_cong hgo (by rw [e6.2]; exact s5), e6.1, e5, e4]
  rw [hrest]
  have hmss2 : self2.congestion.mss.val ≤ 65535 := by rw [hframe.1]; exact hwf.1
  by_cases hd : ((((c.send.una = self2.send.una) && (seg.text = 0#usize)) &&
      (¬ ((seg.flags &&& arrive.FIN) != 0#u8))) && (self2.send.max > self2.send.una)) = true
  · simp only [hd, ↓reduceIte] at h3
    obtain ⟨hmis, hq⟩ := duplicate_quiet hmss2 h3
    refine ⟨fun hA hg => ?_, fun hA => ?_⟩
    · rw [← huna] at hg
      exact (hq (by rw [hhas]; exact hA.2.2.2.1) (by rw [hlast]; exact hA.2.2.2.2) hg).1
    · have hdv := hd
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hdv
      rw [hmis ?_]
      by_contra hboth
      apply hA
      simp only [not_or, Bool.not_eq_false, ne_eq, Decidable.not_not] at hboth
      refine ⟨hdv.1.1.2, ?_, ?_, ?_, ?_⟩
      · cases hx : ((seg.flags &&& arrive.FIN) != 0#u8)
        · rfl
        · simp [hx] at hd
      · have := hdv.2; rw [hmax, huna] at this; exact this
      · rw [← hhas]; exact hboth.1
      · rw [← hlast]; exact hboth.2
  · simp only [Bool.eq_false_iff.mpr hd, Bool.false_eq_true, ↓reduceIte] at h3
    rw [← ok_inj h3]
    refine ⟨fun hA => ?_, fun _ => rfl⟩
    exfalso; apply hd
    obtain ⟨ht, hf, hfl, -, -⟩ := hA
    simp only [Bool.and_eq_true, decide_eq_true_eq, huna, hmax, ht, hf]
    exact ⟨⟨⟨trivial, trivial⟩, by simp⟩, hfl⟩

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
  have hack_una := huna.trans env.snd_una.symm
  rw [TcpLayerTopDataProcSnd.isDuplicateAck_open _ _ _ hact hack hiss hsyn hfin]
  simp only [hempty, hack_una, hwindow', beq_self_eq_true, Bool.and_true, bne_iff_ne]
  exact hne

open TcpLayerTopCloseArriveAckSpec TcpLayerTopCloseArriveUnaSpec in
/-- The congestion values a same-ACK arrival leaves in the row that `arrive_ack_with`
returns, against the last congestion record of the log, when the arrival starts no
fast retransmit (`hquiet`): ssthresh does not grow, the SMSS is kept, and cwnd does
not grow, or grows by at most one SMSS on a duplicate ACK in fast recovery or a loss
episode. Read from `same_ack_congestion` and the row's `cong_sync`. -/
theorem same_ack_record_bounds (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hest : c.state = .Established) (hiu : c.send.iss.val < c.send.una.val)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, c2))
    (hseg : SegRel seg x.seg)
    (hact : x.d.action = .process) (hack : x.seg.header.flags.ack = true)
    (hsyn : x.seg.header.flags.syn = false) (hfin : x.seg.header.flags.fin = false)
    (hak : x.seg.header.ack = UInt32.ofNat c.send.una.val)
    (hquiet : ¬ (seg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
      DuplicateFirstGuard c seg.window)) :
    ∃ pc, congestionNow (entries inc.log) = some pc ∧
      pc.cwnd = c.congestion.cwnd.val ∧ pc.ssthresh = c.congestion.ssthresh.val ∧
      pc.smss = c.congestion.mss.val ∧
      c2.congestion.mss = c.congestion.mss ∧
      c2.congestion.ssthresh.val ≤ pc.ssthresh ∧
      c2.congestion.cwnd.val ≤ pc.cwnd + c2.congestion.mss.val ∧
      (c2.congestion.cwnd.val ≤ pc.cwnd ∨
        (isDuplicateAck inc.agreed inc.proto x = true ∧
          (inRecovery inc.agreed (entries inc.log) = true ∨
            (lossEpisode inc.agreed (entries inc.log)).1.isSome = true) ∧
          c2.congestion.cwnd.val ≤ pc.cwnd + c2.congestion.mss.val)) := by
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  have hestL : established inc.agreed inc.proto = true := by
    have hsynA : (sndState inc.agreed inc.proto).synAcked = true := by
      have hss := hm.snd_sync hft (by have := env.una_le_max; omega)
      rw [hss.2.2.2.1]; exact decide_eq_true hiu
    unfold established; rw [env.peer_syn, hsynA]; rfl
  obtain ⟨⟨pc, hpc, hpcw, hpss, hpsm⟩, -, -, -, -, hfast, -⟩ := hm.cong_sync hft hestL
  obtain ⟨cg, hframe, hdupq, hnodup⟩ := same_ack_congestion lwE env.sacked hlim env.cong hest hgo
    (TcpLayerTopDataGeneralGoReact.same_ack_lift lwB lwE env hseg hak)
  obtain ⟨fmss, frec, frecov, fdup, fcw, fss⟩ := hframe
  refine ⟨pc, hpc, hpcw, hpss, hpsm, ?_⟩
  by_cases hA : seg.text = 0#usize ∧ ((seg.flags &&& arrive.FIN) != 0#u8) = false ∧
      c.send.una.val < c.send.max.val ∧ c.has_rx_ack_window = true ∧
      c.last_rx_ack_window = seg.window
  · have hng : ¬ TcpLayerTopCloseArriveCcSpec.DupFirstGuard cg c.send.una := by
      rintro ⟨g1, g2, g3⟩
      apply hquiet
      refine ⟨hA.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2, ?_, ?_, ?_⟩
      · rw [← frecov]; exact g1
      · rw [← fdup]; exact g2
      · rw [← frec]; exact g3
    obtain ⟨heq, -, hle, hnf⟩ := hdupq hA hng
    have hmss2 : c2.congestion.mss = c.congestion.mss := by rw [heq, fmss]
    have hss2 : c2.congestion.ssthresh = cg.ssthresh := by rw [heq]
    refine ⟨hmss2, by rw [hss2, hpss]; exact fss, ?_, ?_⟩
    · rw [hmss2, hpcw]; rw [fmss] at hle; omega
    · by_cases hcf : cg.recovery = .Fast
      · right
        have hempty : x.seg.data.isEmpty = true := by
          have h := hseg.text
          rw [hA.1] at h
          simp only [List.isEmpty_iff]
          exact List.eq_nil_of_length_eq_zero h.symm
        have hwin : x.seg.header.window = UInt16.ofNat c.last_rx_ack_window.val := by
          rw [hseg.window, hA.2.2.2.2]
        refine ⟨same_ack_isDuplicateAck lwB lwE env hm hft hA.2.2.1 hact hack hsyn hfin hempty hak
          hA.2.2.2.1 hwin, hfast.mp (by rw [← frecov]; exact hcf), ?_⟩
        rw [hmss2, hpcw]; rw [fmss] at hle; omega
      · left
        rw [hnf hcf, hpcw]; exact fcw
  · rw [hnodup hA]
    refine ⟨fmss, by rw [hpss]; exact fss, ?_, Or.inl (by rw [hpcw]; exact fcw)⟩
    rw [hpcw]; omega

open TcpLayerTopCloseArriveAckSpec TcpLayerTopCloseArriveUnaSpec in
open TcpLayerTopDataGeneralGoReact (ReactionStep) in
/-- The reaction of a same-ACK arrival that starts no fast retransmit and
changes the congestion values: the record `.congestion x.t cv` of the values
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
    (hest : c.state = .Established) (hiu : c.send.iss.val < c.send.una.val)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, c2))
    (hseg : SegRel seg x.seg)
    (hact : x.d.action = .process) (hack : x.seg.header.flags.ack = true)
    (hsyn : x.seg.header.flags.syn = false) (hfin : x.seg.header.flags.fin = false)
    (hak : x.seg.header.ack = UInt32.ofNat c.send.una.val)
    (hquiet : ¬ (seg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
      DuplicateFirstGuard c seg.window))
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
            reducedThisWindow inc.agreed (tr1.take j) = false))) :
    ReactionStep rb key net inc.agreed inc.start.isReopened
      (entries inc.log ++ Entry.received x m ::
        TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)))
      (Entry.congestion x.t
          ⟨c2.congestion.cwnd.val, c2.congestion.ssthresh.val, c2.congestion.mss.val⟩ ::
        TcpLayerTopDataProcBurst.optCwnd reduced x.t) := by
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hestL : established inc.agreed inc.proto = true := by
    have hsynA : (sndState inc.agreed inc.proto).synAcked = true := by
      have hss := hm.snd_sync hft (by have := env.una_le_max; omega)
      rw [hss.2.2.2.1]; exact decide_eq_true hiu
    unfold established; rw [env.peer_syn, hsynA]; rfl
  obtain ⟨pc, hpc, hpcw, hpss, hpsm, hmss2, hss, hgrow, hcw⟩ :=
    same_ack_record_bounds lwB lwE env hm hest hiu hgo hseg hact hack hsyn hfin hak hquiet
  have hproj : proj (entries inc.log) = inc.proto := rfl
  have hack_una : x.seg.header.ack = (sndState inc.agreed inc.proto).una := hak.trans env.snd_una.symm
  have hun := TcpLayerTopDataGeneralGo.sndState_una_snoc_rx_at_una inc.agreed inc.proto x hack_una
  have hnew : acksNew inc.agreed inc.proto x = false := by
    unfold acksNew; rw [hun, TcpProtoSpec.SendStream.lt32_self]
  have hflt : (sndState inc.agreed inc.proto).iss.isSome = true →
      ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat ≤
        2147483648 := by
    intro _
    rw [env.snd_una, env.snd_nxt, TcpLayerTopDataProcPos.ofNat32_sub_toNat env.una_le_max
      (by have := env.flight_le; omega)]
    have := env.flight_le; omega
  have hmss : c2.congestion.mss.val ≤ sendMssNow net.version inc.agreed (inc.proto ++ [.received x]) := by
    have hps : (peerSyn (inc.proto ++ [.received x])).isSome = true := by
      rw [(TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx inc.agreed inc.proto x hsyn).1]
      exact env.peer_syn
    have hle := (hm.cong_sync hft hestL).2.2.1
    rw [hmss2]
    unfold sendMssNow
    rw [hps]
    simp only [↓reduceIte]
    omega
  have hstep := congestionStepOk_same_ack (a := inc.agreed) (trB := entries inc.log) (x := x) (m := m)
    (optUrg := optUrg)
    (c := ⟨c2.congestion.cwnd.val, c2.congestion.ssthresh.val, c2.congestion.mss.val⟩)
    hpc (by rw [hproj]; exact hnew) hss (by rw [hproj]; exact hcw) (by rw [hproj]; exact hthird)
  refine same_ack_congestion_step rb key net htime (by rw [hproj]; exact hun) (by rw [hproj]; exact hflt)
    hstep (by rw [hproj]; exact hmss) (fun pc' hpc' => ?_) hcwr
  rw [hpc] at hpc'
  obtain rfl := Option.some.inj hpc'
  exact hgrow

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
