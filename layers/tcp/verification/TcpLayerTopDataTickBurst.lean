import TcpLayerTopDataRfcTickClose
import TcpLayerTopDataProcNoPend
import TcpLayerTopDataProcTail
import TcpLayerTopDataProcRetransObs
import TcpLayerTopHandshakeReclaim

/-! # Pure `TcpProtoSpec` / `HostForm` multi-event tick-burst theorems (`TcpLayerTopDataTickBurst`)

Composes `RfcTick`, `RfcTickClose`, `ProcNoPend`, `ProcBurstObs`, `ProcTail`, and
`ProcRetransObs` into the three exact multi-event trace-preservation theorems
needed by `output.Conn.tick` on open data rows:
* `tick_rto_nonClose_burst_ok`: non-closing `retransmit_timeout` burst
  `tr ++ [.timerExpired t, .congestion t c'] ++ cwndRed ++ r1Rep ++ r1Adv`
* `tick_r2_close_burst_ok`: R2-closing `retransmit_timeout` burst
  `tr ++ [.timerExpired t, .wire (.closed t .timeout), .report t .aborted]`
* `tick_idle_close_burst_ok`: user-timeout / keep-alive-closing `idle_due` burst
  `tr ++ [.wire (.closed t .timeout), .report t rep]`

100% independent of Aeneas layer structs and `RowMatchesInc`.
-/

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopDataRfc TcpLayerTopDataRfcRx TcpLayerTopDataRfcReact TcpLayerTopDataRfcReactTrace
open TcpLayerTopDataRfcLoss TcpLayerTopDataRfcLossHost
open TcpLayerTopDataRfcTick TcpLayerTopDataRfcTickClose
open TcpLayerTopDataProcNoPend
open TcpLayerTopDataProcTail TcpLayerTopDataProcRetransObs

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataTickBurst

variable {Message : Type}

/-! ## Local helpers (`AgreedOk`/`EventOk` for `.cwndReduced`, `reached`/`thresholds`, timestamps) -/

private theorem peerSyns_snoc_cwndReduced (p : List Event) (t : Nat) :
    peerSyns (p ++ [.cwndReduced t]) = peerSyns p := by
  unfold peerSyns
  rw [rxs_snoc_cwndReduced, withPrefix_snoc, List.findSome?_append]
  cases List.findSome?
      (fun pe => match pe.2 with
        | .received r =>
          if r.seg.isSynAck && (r.d.action == .process || crossingSynAck pe.1 r) then some r.seg
          else none
        | _ => none) (withPrefix p) <;> simp

private theorem crossingAckSeen_snoc_cwndReduced (p : List Event) (t : Nat) :
    crossingAckSeen (p ++ [.cwndReduced t]) = crossingAckSeen p := by
  unfold crossingAckSeen
  rw [txs_snoc_cwndReduced, rxs_snoc_cwndReduced]

theorem agreedOk_snoc_cwndReduced (v : IpVersion) (r : Nat) (p : List Event) (t : Nat) (a : Agreed)
    (h : AgreedOk v r p a) :
    AgreedOk v r (p ++ [.cwndReduced t]) a := by
  have hps : peerSyn (p ++ [.cwndReduced t]) = peerSyn p := by
    unfold peerSyn; rw [rxs_snoc_cwndReduced]
  have hos : ourSyns (p ++ [.cwndReduced t]) = ourSyns p := ourSyns_snoc_cwndReduced p t
  have hpss : peerSyns (p ++ [.cwndReduced t]) = peerSyns p := peerSyns_snoc_cwndReduced p t
  have hhs : handshakeSeen (p ++ [.cwndReduced t]) = handshakeSeen p := by
    unfold handshakeSeen; rw [hps, hos]
  have hcs : crossingSyns (p ++ [.cwndReduced t]) = crossingSyns p := by
    unfold crossingSyns; rw [hos, rxs_snoc_cwndReduced]
  have hws : windowScaleSeen (p ++ [.cwndReduced t]) = windowScaleSeen p := by
    unfold windowScaleSeen; rw [hos, hpss]
  have hcos : crossingOptionsSettled (p ++ [.cwndReduced t]) = crossingOptionsSettled p := by
    unfold crossingOptionsSettled; rw [crossingAckSeen_snoc_cwndReduced, hos, hpss]
  unfold AgreedOk at h ⊢
  rw [hps, hhs, hpss, hos, hcs, hws, hcos]
  exact h

theorem eventOk_cwndReduced_of_open {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {a : Agreed} {p : List Event} {t : Nat}
    (hvu : ValidTraceUntimed cfgOf secret net tolPpm a p)
    (hend : ended p = false)
    (hrst : awaitingRstClose p = false)
    (hab : pendingAbort a p = false)
    (hla : lastAck a p = false)
    (htw : timeWait a p = false) :
    EventOk net (cfgOf secret) a (p, .cwndReduced t) := by
  have hag := TcpLayerTopHandshakeReclaim.agreedOk_of_validTraceUntimed hvu
  exact ⟨agreedOk_snoc_cwndReduced net.version (cfgOf secret).rcvShiftWanted p t a hag,
    hend,
    (fun h => by rw [hrst] at h; cases h),
    (fun h => by rw [hab] at h; cases h),
    (fun h _ => by rw [hla] at h; cases h),
    (fun h _ => by rw [htw] at h; cases h),
    trivial⟩

private theorem entry_event?_time {e : Entry Message} {ev : Event} (h : e.event? = some ev) :
    ev.time = e.time := by
  cases e with
  | wire _ | sent _ _ | received _ _ => simp [Entry.event?] at h; subst h; rfl
  | user _ uc =>
    cases uc with
    | close => simp [Entry.event?] at h; subst h; rfl
    | _ => simp [Entry.event?] at h
  | _ => simp [Entry.event?] at h

theorem proj_time_le_of_all {tr : List (Entry Message)} {t : Nat}
    (htime : ∀ x ∈ tr, x.time ≤ t) :
    ∀ last, (proj tr).getLast? = some last → last.time ≤ t := by
  intro last hlast
  have hmem : last ∈ proj tr := List.mem_of_getLast? hlast
  unfold proj at hmem
  rw [List.mem_filterMap] at hmem
  obtain ⟨e, he, hev⟩ := hmem
  rw [entry_event?_time hev]
  exact htime e he

theorem thresholds_snoc_eq (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry Message))
    (e : Entry Message) (y : UInt32)
    (hsnd : sndState a (proj (tr ++ [e])) = sndState a (proj tr))
    (hr2 : r2Now cfg (tr ++ [e]) = r2Now cfg tr) :
    thresholds cfg a (tr ++ [e]) y = thresholds cfg a tr y := by
  unfold thresholds
  dsimp only
  rw [hsnd, hr2]

theorem reached_snoc_of_obs_eq (a : Agreed) (tr tr' : List (Entry Message))
    (y : UInt32) (now : Nat) (th : Threshold)
    (hsnd : sndState a (proj tr') = sndState a (proj tr))
    (htr : transmissions a tr' y = transmissions a tr y)
    (hst : stalledSince a tr' y = stalledSince a tr y)
    (hpr : probeTransmissions a tr' y = probeTransmissions a tr y)
    (htimeouts : retransmissionTimeouts a tr' y = retransmissionTimeouts a tr y) :
    reached a tr' y now th = reached a tr y now th := by
  have hregime : zeroWindowRegime a (proj tr') = zeroWindowRegime a (proj tr) := by
    unfold zeroWindowRegime adoptedZero effectiveWindow
    rw [hsnd]
  induction th with
  | count n =>
    simp only [reached, effectiveTransmissions, hregime, htr, hpr]
    rfl
  | elapsed ms =>
    simp only [reached, hregime, hst, hpr]
  | timeouts n => simp only [reached, htimeouts]
  | timeoutsAndElapsed n ms => simp only [reached, hregime, hst, hpr, htimeouts]
  | both x y ihx ihy => simp only [reached_both, ihx, ihy]

theorem userTimeoutExpiredAt_snoc_timerExpired (a : Agreed) (tr : List (Entry Message)) (t : Nat) :
    userTimeoutExpiredAt a (tr ++ [.timerExpired t]) t = userTimeoutExpiredAt a tr t := by
  unfold userTimeoutExpiredAt
  have hproj : proj (tr ++ [.timerExpired t]) = proj tr := proj_snoc_none tr _ rfl
  have hut : userTimeoutNow (tr ++ [.timerExpired t]) = userTimeoutNow tr := by
    unfold userTimeoutNow
    rw [Settings.read_append]
    rfl
  have hobs := retrans_obs_snoc_timerExpired a tr t
  rw [hproj, hut]
  cases userTimeoutNow tr with
  | none => rfl
  | some ms =>
    cases he : earliestOutstanding a (proj tr) with
    | none => rfl
    | some y =>
      dsimp only
      have hout := earliestOutstanding_outstanding a (proj tr) y he
      rw [hobs.2.1 y, hout]
      simp

private theorem time_le_append_const {tr rs : List (Entry Message)} {t : Nat}
    (htr : ∀ x ∈ tr, x.time ≤ t) (hrs : ∀ x ∈ rs, x.time ≤ t) :
    ∀ x ∈ tr ++ rs, x.time ≤ t := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact htr x hx
  · exact hrs x hx

private theorem reactionEnd_timerExpired_lt (tr : List (Entry Message)) (t : Nat)
    {j : Nat} (hj : j < tr.length) :
    reactionEnd (tr ++ [Entry.timerExpired t]) j < (tr ++ [Entry.timerExpired t]).length := by
  rw [reactionEnd_snoc_nonReaction tr (Entry.timerExpired t) j hj rfl]
  have hle := reactionEnd_le_length tr j hj
  simp; omega

/-! ## Theorem 1: Non-closing `retransmit_timeout` burst -/

/-- Full RFC preservation for a non-closing `retransmit_timeout` burst on an open row:
```
  tr ++ [.timerExpired t, .congestion t c']
     ++ (if emitCwndRed then [.wire (.cwndReduced t)] else [])
     ++ (if emitR1Rep   then [.report t .excessiveRetransmission] else [])
     ++ (if emitR1Adv   then [.negativeAdvice t] else [])
```
Preserves BOTH `EndpointTraceUntimed` and `NoPendingEndpointObligations` in one call. -/
theorem tick_rto_nonClose_burst_ok {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {cfg : EndpointConfig} {a : Agreed}
    {tr : List (Entry Message)} {reopened : Bool} {t : Nat}
    {pc c' : CongestionVars}
    {emitCwndRed emitR1Rep emitR1Adv : Bool}
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hnp : NoPendingEndpointObligations cfg a tr reopened)
    (htime : ∀ x ∈ tr, x.time ≤ t)
    -- Open-row wire flags (needed for optional `.wire (.cwndReduced t)`):
    (hend : ended (proj tr) = false)
    (hrst : awaitingRstClose (proj tr) = false)
    (hab : pendingAbort a (proj tr) = false)
    (hla : lastAck a (proj tr) = false)
    (htw : timeWait a (proj tr) = false)
    -- `.timerExpired t` obligations:
    (hEce_new :
      ∀ i x m, i < tr.length → tr[i]? = some (.received x m) → x.d.action = .process →
        x.seg.header.flags.ece = true → ecnMayMark (proj (tr.take i)) = true →
        ∀ c, congestionNow (tr.take i) = some c → c.cwnd ≤ c.smss →
        (∀ j, i < j → j < tr.length → ∀ e', tr[j]? = some e' →
          (match e' with | .timerExpired _ => False | _ => True)) →
        (x.t : Rat) + rtoAtReaction cfg.rto a tr i ≤ (t : Rat))
    (hno_r2 : ∀ y, earliestOutstanding a (proj tr) = some y →
      ∀ r2, (thresholds cfg a tr y).2 = some r2 → r2ReachedAtTimeout a tr y t r2 = true →
      probesAnswered a (proj tr) = false → False)
    (hno_ut : userTimeoutExpiredAt a tr t = false)
    -- `.congestion t c'` obligations:
    (hout : earliestOutstanding a (proj tr) ≠ none)
    (hpc : congestionNow tr = some pc)
    (hcw : c'.cwnd ≤ c'.smss)
    (hss : if resentByTimer a tr then c'.ssthresh = pc.ssthresh
           else c'.ssthresh ≤ lossThresholdFor (cubicOn tr) (flightSize a (proj tr)) c'.smss)
    (hsmss : c'.smss ≤ smssCap (cfgOf secret) net a (tr ++ [.timerExpired t]))
    (hsmss_le : c'.smss ≤ pc.smss)
    -- Optional `.report t .excessiveRetransmission` obligation:
    (hr1 : emitR1Rep = true →
      ∃ y, outstanding (sndState a (proj tr)) y = true ∧
        reached a (tr ++ [.timerExpired t]) y t (thresholds cfg a tr y).1 = true ∧
        probesAnswered a (proj tr) = false) :
    let cwndRed : List (Entry Message) := if emitCwndRed then [.wire (.cwndReduced t)] else []
    let r1Rep   : List (Entry Message) := if emitR1Rep then [.report t .excessiveRetransmission] else []
    let r1Adv   : List (Entry Message) := if emitR1Adv then [.negativeAdvice t] else []
    let rs      : List (Entry Message) := .congestion t c' :: (cwndRed ++ r1Rep ++ r1Adv)
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ .timerExpired t :: rs) reopened ∧
    NoPendingEndpointObligations cfg a (tr ++ .timerExpired t :: rs) reopened := by
  dsimp only
  set cwndRed : List (Entry Message) := if emitCwndRed then [.wire (.cwndReduced t)] else []
  set r1Rep   : List (Entry Message) := if emitR1Rep then [.report t .excessiveRetransmission] else []
  set r1Adv   : List (Entry Message) := if emitR1Adv then [.negativeAdvice t] else []
  -- Step 1: `.timerExpired t`
  set tr1 := tr ++ [.timerExpired t]
  have htr1 : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr1 reopened :=
    endpointTraceUntimed_snoc_timerOrAdvice (Or.inl ⟨t, rfl⟩) htr hnp
      (by simpa [Entry.time] using htime)
      (fun t0 ht0 => by
        obtain rfl := Entry.timerExpired.inj ht0
        exact hEce_new)
  have hproj1 : proj tr1 = proj tr := proj_snoc_none tr _ rfl
  have htime1 : ∀ x ∈ tr1, x.time ≤ t :=
    time_le_append_const htime (by simp [Entry.time])
  -- Step 2: `.congestion t c'`
  set tr2 := tr1 ++ [.congestion t c']
  have htail1 := burst_tail_obligations (head := .timerExpired t) (rs := [])
    hnp (fun _ h => by cases h)
    (fun _ _ h => by cases h) (fun _ _ h => by cases h)
    (fun _ _ h => by cases h) (fun _ _ h => by cases h)
    (fun t0 ht0 => by obtain rfl := Entry.timerExpired.inj ht0; exact hno_r2)
    (fun t0 ht0 => by obtain rfl := Entry.timerExpired.inj ht0; exact hno_ut)
  have htr2 : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr2 reopened := by
    refine endpointTraceUntimed_snoc_nonWireReact (e := .congestion t c')
      (Or.inr (Or.inl ⟨t, c', rfl⟩)) htr1 (by simpa [Entry.time] using htime1)
      (fun i hi => ⟨fun x m h hi' => False.elim ((htail1.1 i hi).1 x m h hi'),
                    fun t0 c h hc => False.elim ((htail1.1 i hi).2 t0 c h hc)⟩)
      (fun i t0 ic hi h h1 h2 h3 => False.elim (htail1.2.1 i t0 ic hi h h1 h2 h3))
      htail1.2.2.1 htail1.2.2.2.1 htail1.2.2.2.2.1
      (fun i t0 hi h hexp => False.elim (htail1.2.2.2.2.2 i t0 hi h hexp))
      (fun _ _ h => by cases h)
      (fun t0 c0 hc0 => by
        obtain ⟨rfl, rfl⟩ := Entry.congestion.inj hc0
        refine ⟨?_, hsmss, ?_⟩
        swap
        · rw [congestionNow_snoc_timerOrAdvice tr _ (Or.inl ⟨t, rfl⟩), hpc]
          intro previous eq
          obtain rfl := Option.some.inj eq
          exact Or.inl hsmss_le
        rw [congestionNow_snoc_timerOrAdvice tr _ (Or.inl ⟨t, rfl⟩), hpc]
        exact congestionStepOk_of_timerExpired (rs := []) (fun _ h => by cases h) rfl hout hcw hss)
      (fun t0 c0 hc0 i j s n x m hij hj hi hrx hre _ _ => by
        have hltj : j < tr.length := by
          have hj_le : j < tr.length + 1 := by simpa [tr1] using hj
          by_contra hge
          have heq : j = tr.length := by omega
          subst heq
          have : tr1[tr.length]? = some (.timerExpired t) := by simp [tr1]
          rw [this] at hrx; cases hrx
        have hlt_re := reactionEnd_timerExpired_lt tr t hltj
        exact False.elim (Nat.ne_of_lt hlt_re hre))
      (fun t0 c0 hc0 i x m hi hrx _ _ _ hno => by
        have hlti : i < tr.length := by
          have hi_le : i < tr.length + 1 := by simpa [tr1] using hi
          by_contra hge
          have heq : i = tr.length := by omega
          subst heq
          have : tr1[tr.length]? = some (.timerExpired t) := by simp [tr1]
          rw [this] at hrx; cases hrx
        have hlast : tr1[tr.length]? = some (.timerExpired t) := by simp [tr1]
        exact False.elim (hno tr.length hlti (by simp [tr1]) (.timerExpired t) hlast))
      (fun t0 c0 hc0 i j s n x m hi hrx _ i' _ _ _ _ _ _ _ _ _ _ hno => by
        have hlti : i < tr.length := by
          have hi_le : i < tr.length + 1 := by simpa [tr1] using hi
          by_contra hge
          have heq : i = tr.length := by omega
          subst heq
          have : tr1[tr.length]? = some (.timerExpired t) := by simp [tr1]
          rw [this] at hrx; cases hrx
        have hlast : tr1[tr.length]? = some (.timerExpired t) := by simp [tr1]
        exact False.elim (hno tr.length hlti (by simp [tr1]) (.timerExpired t) hlast))
      (fun _ _ _ _ h => by cases h)
      (fun _ _ h => by cases h)
  have hproj2 : proj tr2 = proj tr := by
    rw [proj_snoc_none tr1 _ rfl, hproj1]
  have htime2 : ∀ x ∈ tr2, x.time ≤ t :=
    time_le_append_const htime1 (by simp [Entry.time])
  -- Step 3: optional `.wire (.cwndReduced t)`
  set tr3 := tr2 ++ cwndRed
  have htr3 : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr3 reopened := by
    cases hcw_b : emitCwndRed with
    | false =>
      have : tr3 = tr2 := by simp [tr3, cwndRed, hcw_b]
      rw [this]; exact htr2
    | true =>
      have htr3_eq : tr3 = tr2 ++ [.wire (.cwndReduced t)] := by simp [tr3, cwndRed, hcw_b]
      rw [htr3_eq]
      have htr2_eq : tr2 = tr ++ Entry.timerExpired t :: [.congestion t c'] := by simp [tr2, tr1]
      have htail2 := burst_tail_obligations (head := .timerExpired t) (rs := [.congestion t c'])
        hnp (fun e he => by simp at he; subst he; rfl)
        (fun _ _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ _ h => by cases h)
        (fun t0 ht0 => by obtain rfl := Entry.timerExpired.inj ht0; exact hno_r2)
        (fun t0 ht0 => by obtain rfl := Entry.timerExpired.inj ht0; exact hno_ut)
      rw [← htr2_eq] at htail2
      refine endpointTraceUntimed_snoc_cwndReduced htr2 htime2 (proj_time_le_of_all htime2)
        (by rw [hproj2]; exact eventOk_cwndReduced_of_open htr.2.2.2.2.1 hend hrst hab hla htw)
        htail2.1 htail2.2.1 htail2.2.2.1 htail2.2.2.2.1 htail2.2.2.2.2.1 htail2.2.2.2.2.2 ?_
      refine ⟨tr.length, by simp [tr2, tr1], ?_, Or.inr (Or.inl ⟨t, by simp [tr2, tr1]⟩)⟩
      intro k hk1 hk2 t' hk
      have hk_eq : k = tr.length + 1 := by simp [tr2, tr1] at hk2; omega
      subst hk_eq
      have : tr2[tr.length + 1]? = some (.congestion t c') := by
        rw [htr2_eq, List.getElem?_append_right (by omega)]
        have : tr.length + 1 - tr.length = 1 := by omega
        rw [this]; rfl
      rw [this] at hk; cases hk
  have hsnd3 : sndState a (proj tr3) = sndState a (proj tr) := by
    cases hcw_b : emitCwndRed with
    | false =>
      have : tr3 = tr2 := by simp [tr3, cwndRed, hcw_b]
      rw [this, hproj2]
    | true =>
      have : tr3 = tr2 ++ [.wire (.cwndReduced t)] := by simp [tr3, cwndRed, hcw_b]
      rw [this, proj_snoc_cwndReduced, hproj2, sndState_snoc_cwndReduced]
  have hpaw3 : probesAnswered a (proj tr3) = probesAnswered a (proj tr) := by
    cases hcw_b : emitCwndRed with
    | false =>
      have : tr3 = tr2 := by simp [tr3, cwndRed, hcw_b]
      rw [this, hproj2]
    | true =>
      have : tr3 = tr2 ++ [.wire (.cwndReduced t)] := by simp [tr3, cwndRed, hcw_b]
      rw [this, proj_snoc_cwndReduced, hproj2, probesAnswered_snoc_cwndReduced]
  have htime3 : ∀ x ∈ tr3, x.time ≤ t := by
    refine time_le_append_const htime2 ?_
    intro x hx
    cases hcw_b : emitCwndRed <;> simp [cwndRed, hcw_b] at hx
    subst hx; rfl
  -- Step 4: optional `.report t .excessiveRetransmission`
  set tr4 := tr3 ++ r1Rep
  have htr4 : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr4 reopened := by
    cases hr1_b : emitR1Rep with
    | false =>
      have : tr4 = tr3 := by simp [tr4, r1Rep, hr1_b]
      rw [this]; exact htr3
    | true =>
      have htr4_eq : tr4 = tr3 ++ [.report t .excessiveRetransmission] := by simp [tr4, r1Rep, hr1_b]
      rw [htr4_eq]
      have htr3_eq : tr3 = tr ++ Entry.timerExpired t :: (.congestion t c' :: cwndRed) := by
        simp [tr3, tr2, tr1]
      have hreact3 : ∀ e ∈ (Entry.congestion t c' :: cwndRed), e.isReaction = true := by
        intro e he
        simp only [List.mem_cons] at he
        rcases he with rfl | he
        · rfl
        · cases hcw_b : emitCwndRed <;> simp [cwndRed, hcw_b] at he
          subst he; rfl
      have htail3 := burst_tail_obligations (head := .timerExpired t)
        (rs := Entry.congestion t c' :: cwndRed)
        hnp hreact3
        (fun _ _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ _ h => by cases h)
        (fun t0 ht0 => by obtain rfl := Entry.timerExpired.inj ht0; exact hno_r2)
        (fun t0 ht0 => by obtain rfl := Entry.timerExpired.inj ht0; exact hno_ut)
      rw [← htr3_eq] at htail3
      refine endpointTraceUntimed_snoc_nonWireReact (e := .report t .excessiveRetransmission)
        (Or.inr (Or.inr ⟨t, .excessiveRetransmission, rfl⟩)) htr3 (by simpa [Entry.time] using htime3)
        (fun i hi => ⟨fun x m h hi' => False.elim ((htail3.1 i hi).1 x m h hi'),
                      fun t0 c h hc => False.elim ((htail3.1 i hi).2 t0 c h hc)⟩)
        (fun i t0 ic hi h h1 h2 h3 => False.elim (htail3.2.1 i t0 ic hi h h1 h2 h3))
        htail3.2.2.1 htail3.2.2.2.1 htail3.2.2.2.2.1
        (fun i t0 hi h hexp => False.elim (htail3.2.2.2.2.2 i t0 hi h hexp))
        (fun _ _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ _ _ _ h => by cases h)
        (fun t0 r0 hr0 => by
          obtain ⟨rfl, rfl⟩ := Entry.report.inj hr0
          change ∃ y, outstanding (sndState a (proj tr3)) y = true ∧
            reached a tr3 y t (thresholds cfg a tr3 y).1 = true ∧
            probesAnswered a (proj tr3) = false
          obtain ⟨y, hout_y, hreach_y, hpa_y⟩ := hr1 hr1_b
          refine ⟨y, by rw [hsnd3]; exact hout_y, ?_, by rw [hpaw3]; exact hpa_y⟩
          -- Show `thresholds` and `reached` are invariant from `tr` to `tr3`!
          have hr2_1 : r2Now cfg tr1 = r2Now cfg tr :=
            (settings_snoc_timerOrAdvice cfg tr _ (Or.inl ⟨t, rfl⟩)).2.2.1
          have hr2_2 : r2Now cfg tr2 = r2Now cfg tr := by
            have : r2Now cfg tr2 = r2Now cfg tr1 := by
              unfold r2Now settingsNow
              change (Settings.read _ (tr1 ++ [.congestion t c'])).r2 = _
              rw [Settings.read_append]
              rfl
            rw [this, hr2_1]
          have hr2_3 : r2Now cfg tr3 = r2Now cfg tr := by
            cases hcw_b : emitCwndRed with
            | false =>
              have : tr3 = tr2 := by simp [tr3, cwndRed, hcw_b]
              rw [this, hr2_2]
            | true =>
              have : tr3 = tr2 ++ [.wire (.cwndReduced t)] := by simp [tr3, cwndRed, hcw_b]
              rw [this]
              have : r2Now cfg (tr2 ++ [Entry.wire (.cwndReduced t)]) = r2Now cfg tr2 := by
                unfold r2Now settingsNow
                rw [Settings.read_append]
                rfl
              rw [this, hr2_2]
          have hth3 : thresholds cfg a tr3 y = thresholds cfg a tr y := by
            unfold thresholds; dsimp only; rw [hsnd3, hr2_3]
          have hobs2 := retrans_obs_snoc_quiet a tr1 (.congestion t c')
            (by rw [proj_snoc_none tr1 _ rfl]) trivial
          have htr₂ : transmissions a tr2 y = transmissions a tr1 y := by
            rw [hobs2.1 y, hproj1, hout_y]; simp
          have hst₂ : stalledSince a tr2 y = stalledSince a tr1 y := by
            rw [hobs2.2.1 y, hproj1, hout_y]; simp
          have hpr₂ : probeTransmissions a tr2 y = probeTransmissions a tr1 y := by
            rw [hobs2.2.2.1 y, hproj1, hout_y]; simp
          have countAtMiss : (earliestOutstanding a (proj tr) != some y) = true →
              retransmissionTimeouts a tr1 y = 0 := by
            intro misses
            rw [show tr1 = tr ++ [.timerExpired t] from rfl, retransmissionTimeouts_snoc_timeout, misses]
            rfl
          have count₂ : retransmissionTimeouts a tr2 y = retransmissionTimeouts a tr1 y := by
            rw [show tr2 = tr1 ++ [.congestion t c'] from rfl,
              retransmissionTimeouts_snoc_other _ _ _ _ (fun _ h => by cases h)
                (fun _ _ h => by cases h)]
            change (if earliestOutstanding a (proj tr2) != some y then 0
              else retransmissionTimeouts a tr1 y) = retransmissionTimeouts a tr1 y
            rw [hproj2]
            split
            · exact (countAtMiss ‹_›).symm
            · rfl
          have hsnd1 : sndState a (proj tr3) = sndState a (proj tr1) := by
            rwa [hproj1]
          have hobs3_eq : transmissions a tr3 y = transmissions a tr1 y ∧
              stalledSince a tr3 y = stalledSince a tr1 y ∧
              probeTransmissions a tr3 y = probeTransmissions a tr1 y ∧
              retransmissionTimeouts a tr3 y = retransmissionTimeouts a tr1 y := by
            cases hcw_b : emitCwndRed with
            | false =>
              have : tr3 = tr2 := by simp [tr3, cwndRed, hcw_b]
              rw [this]; exact ⟨htr₂, hst₂, hpr₂, count₂⟩
            | true =>
              have : tr3 = tr2 ++ [.wire (.cwndReduced t)] := by simp [tr3, cwndRed, hcw_b]
              rw [this]
              have hobs3 := retrans_obs_snoc_quiet a tr2 (.wire (.cwndReduced t))
                (by rw [proj_snoc_cwndReduced, sndState_snoc_cwndReduced]) trivial
              refine ⟨?_, ?_, ?_, ?_⟩
              · rw [hobs3.1 y, hproj2, hout_y]; simp [htr₂]
              · rw [hobs3.2.1 y, hproj2, hout_y]; simp [hst₂]
              · rw [hobs3.2.2.1 y, hproj2, hout_y]; simp [hpr₂]
              · rw [retransmissionTimeouts_snoc_other _ _ _ _ (fun _ h => by cases h)
                    (fun _ _ h => by cases h), proj_snoc_cwndReduced, hproj2]
                rw [show earliestOutstanding a (proj tr ++ [.cwndReduced t]) =
                    earliestOutstanding a (proj tr) by
                  unfold earliestOutstanding
                  rw [sndState_snoc_cwndReduced]]
                split
                · exact (countAtMiss ‹_›).symm
                · exact count₂
          rw [hth3, reached_snoc_of_obs_eq a tr1 tr3 y t (thresholds cfg a tr y).1 hsnd1
            hobs3_eq.1 hobs3_eq.2.1 hobs3_eq.2.2.1 hobs3_eq.2.2.2]
          exact hreach_y)
  have htime4 : ∀ x ∈ tr4, x.time ≤ t := by
    refine time_le_append_const htime3 ?_
    intro x hx
    cases hr1_b : emitR1Rep <;> simp [r1Rep, hr1_b] at hx
    subst hx; rfl
  -- Step 5: optional `.negativeAdvice t` + final `NoPendingEndpointObligations`
  have hhrs_all : ∀ (xs : List (Entry Message)),
      (∀ e ∈ xs, e.isReaction = true ∨ ∃ t', e = .negativeAdvice t') →
      NoPendingEndpointObligations cfg a (tr ++ .timerExpired t :: xs) reopened :=
    fun xs hxs => noPendingEndpointObligations_snoc_timerExpired_nonClose hxs hnp hno_r2 hno_ut
  have htr4_eq : tr4 = tr ++ .timerExpired t :: (.congestion t c' :: (cwndRed ++ r1Rep)) := by
    simp [tr4, tr3, tr2, tr1]
  have hnp4 : NoPendingEndpointObligations cfg a tr4 reopened := by
    rw [htr4_eq]
    apply hhrs_all
    intro e he
    simp only [List.mem_cons, List.mem_append] at he
    rcases he with rfl | he | he
    · exact Or.inl rfl
    · cases hcw_b : emitCwndRed <;> simp [cwndRed, hcw_b] at he
      subst he; exact Or.inl rfl
    · cases hr1_b : emitR1Rep <;> simp [r1Rep, hr1_b] at he
      subst he; exact Or.inl rfl
  have htr5_eq : tr ++ .timerExpired t :: (.congestion t c' :: (cwndRed ++ r1Rep ++ r1Adv)) = tr4 ++ r1Adv := by
    simp [tr4, tr3, tr2, tr1, List.append_assoc]
  refine ⟨?_, ?_⟩
  · rw [htr5_eq]
    cases ha_b : emitR1Adv with
    | false =>
      have : r1Adv = [] := by simp [r1Adv, ha_b]
      rw [this, List.append_nil]; exact htr4
    | true =>
      have : r1Adv = [.negativeAdvice t] := by simp [r1Adv, ha_b]
      rw [this]
      exact endpointTraceUntimed_snoc_timerOrAdvice (Or.inr ⟨t, rfl⟩) htr4 hnp4
        (by simpa [Entry.time] using htime4) (fun _ h => by cases h)
  · apply hhrs_all
    intro e he
    simp only [List.mem_cons, List.mem_append] at he
    rcases he with rfl | ((he | he) | he)
    · exact Or.inl rfl
    · cases hcw_b : emitCwndRed <;> simp [cwndRed, hcw_b] at he
      subst he; exact Or.inl rfl
    · cases hr1_b : emitR1Rep <;> simp [r1Rep, hr1_b] at he
      subst he; exact Or.inl rfl
    · cases ha_b : emitR1Adv <;> simp [r1Adv, ha_b] at he
      subst he; exact Or.inr ⟨t, rfl⟩

/-! ## Theorem 2: R2-closing `retransmit_timeout` burst -/

/-- Full RFC preservation for an R2-closing `retransmit_timeout` burst on an open row:
```
  tr ++ [.timerExpired t, .wire (.closed t .timeout), .report t .aborted]
```
Preserves BOTH `EndpointTraceUntimed` and `NoPendingEndpointObligations` in one call. -/
theorem tick_r2_close_burst_ok {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {cfg : EndpointConfig} {a : Agreed}
    {tr : List (Entry Message)} {reopened : Bool} {t : Nat}
    {y : UInt32} {r2 : Threshold}
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hnp : NoPendingEndpointObligations cfg a tr reopened)
    (hno_abort : tr.any Entry.abortCall = false)
    (htime : ∀ x ∈ tr, x.time ≤ t)
    -- Open-row wire flags:
    (hend : ended (proj tr) = false)
    (hrst : awaitingRstClose (proj tr) = false)
    (hab : pendingAbort a (proj tr) = false)
    (hla : lastAck a (proj tr) = false)
    (htw : timeWait a (proj tr) = false)
    (hnot_syn : awaitingSynAck a (proj tr) = false)
    -- `.timerExpired t` obligations:
    (hEce_new :
      ∀ i x m, i < tr.length → tr[i]? = some (.received x m) → x.d.action = .process →
        x.seg.header.flags.ece = true → ecnMayMark (proj (tr.take i)) = true →
        ∀ c, congestionNow (tr.take i) = some c → c.cwnd ≤ c.smss →
        (∀ j, i < j → j < tr.length → ∀ e', tr[j]? = some e' →
          (match e' with | .timerExpired _ => False | _ => True)) →
        (x.t : Rat) + rtoAtReaction cfg.rto a tr i ≤ (t : Rat))
    (hno_ut : userTimeoutExpiredAt a tr t = false)
    -- R2 justification on `tr`:
    (hpa : probesAnswered a (proj tr) = false)
    (heo : earliestOutstanding a (proj tr) = some y)
    (hr2_eq : (thresholds cfg a tr y).2 = some r2)
    (hreach : r2ReachedAtTimeout a tr y t r2 = true) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a
      (tr ++ [.timerExpired t, .wire (.closed t .timeout), .report t .aborted]) reopened ∧
    NoPendingEndpointObligations cfg a
      (tr ++ [.timerExpired t, .wire (.closed t .timeout), .report t .aborted]) reopened := by
  set tr1 := tr ++ [.timerExpired t]
  have htr1 : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr1 reopened :=
    endpointTraceUntimed_snoc_timerOrAdvice (Or.inl ⟨t, rfl⟩) htr hnp
      (by simpa [Entry.time] using htime)
      (fun t0 ht0 => by obtain rfl := Entry.timerExpired.inj ht0; exact hEce_new)
  have hproj1 : proj tr1 = proj tr := proj_snoc_none tr _ rfl
  have htime1 : ∀ x ∈ tr1, x.time ≤ t := time_le_append_const htime (by simp [Entry.time])
  have hno_abort1 : tr1.any Entry.abortCall = false := by
    simp [tr1, hno_abort, Entry.abortCall]
  have hvalid2 : ValidTraceUntimed cfgOf secret net tolPpm a
      (proj (tr1 ++ [.wire (.closed t .timeout)])) := by
    rw [proj_append, hproj1]
    change ValidTraceUntimed cfgOf secret net tolPpm a (proj tr ++ [.closed t .timeout])
    exact TcpLayerTopRecoverable.validTraceUntimed_snoc_closed net a (proj tr) t .timeout
      htr.2.2.2.2.1
      (fun ev hev => by
        unfold proj at hev
        rw [List.mem_filterMap] at hev
        obtain ⟨e, he, hev'⟩ := hev
        rw [entry_event?_time hev']; exact htime e he)
      hend hrst (fun h => by rw [hab] at h; cases h)
      (fun h _ => by rw [hla] at h; cases h)
      (fun h _ => by rw [htw] at h; cases h)
      htw
  -- Extract the 10 non-timerExpired / `< tr1.length` `hnp` obligations on `tr1` from `hnp`:
  rcases hnp with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  have hlt1_of_ne : ∀ {k} {e0 : Entry Message}, tr1[k]? = some e0 → e0 ≠ .timerExpired t → k < tr.length := by
    intro k e0 hk hne
    have hlen := (List.getElem?_eq_some_iff.mp hk).1; simp [tr1] at hlen
    by_contra hge
    have heq : k = tr.length := by omega
    subst heq; simp [tr1] at hk; exact hne hk.symm
  have hnp1_1 : ∀ i x m, tr1[i]? = some (.received x m) → x.d.action = .reset → i + 1 < tr1.length := by
    intro i x m hi hact
    have hlt := hlt1_of_ne hi (by intro h; cases h)
    rw [getElem?_snoc_lt hlt] at hi; have := h1 i x m hi hact; simp [tr1]; omega
  have hnp1_2 : ∀ i t0 c, tr1[i]? = some (.wire (.closed t0 c)) → (c = .finished ∨ c = .timeWaitDone) → i + 1 < tr1.length := by
    intro i t0 c hi hc
    have hlt := hlt1_of_ne hi (by intro h; cases h)
    rw [getElem?_snoc_lt hlt] at hi; have := h2 i t0 c hi hc; simp [tr1]; omega
  have hnp1_3 : ∀ i x m, tr1[i]? = some (.received x m) → x.d.action = .process →
      let p := proj (tr1.take i)
      established a (p ++ [.received x]) = true → (peerFinSeq a p).isNone = true →
      ∀ uOff, rxUrgentOffset a p x = some uOff → (receivedStream (tr1.take i)).length < uOff →
      (match rcvUpOffset a p with
       | none => true
       | some v => decide (v ≤ (receivedStream (tr1.take i)).length) || decide (v < uOff)) = true →
      ∃ k t' n, i < k ∧ k < reactionEnd tr1 i ∧ tr1[k]? = some (.report t' (.urgent n)) ∧
        n = uOff - (receivedStream (tr1.take i)).length := by
    intro i x m hi hact; dsimp only; intro hest hfin uOff hu hlt_u hup
    have hlt := hlt1_of_ne hi (by intro h; cases h)
    rw [getElem?_snoc_lt hlt] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hest hfin hu hlt_u hup ⊢
    obtain ⟨k, t', n, hik, hkre, hk, hn⟩ := h3 i x m hi hact hest hfin uOff hu hlt_u hup
    have hre_le := reactionEnd_le_length tr i hlt
    exact ⟨k, t', n, hik, by rw [reactionEnd_snoc_nonReaction tr _ i hlt rfl]; exact hkre,
      by rw [getElem?_snoc_lt (by omega)]; exact hk, hn⟩
  have hnp1_4 : ∀ i t0 ic, tr1[i]? = some (.icmp t0 ic) → ic.soft = true →
      ic.seqInFlight a (proj (tr1.take i)) = true → reportsOn cfg (tr1.take i) = true → i + 1 < tr1.length := by
    intro i t0 ic hi hsoft hfl hrep
    have hlt := hlt1_of_ne hi (by intro h; cases h)
    rw [getElem?_snoc_lt hlt] at hi; rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hfl hrep
    have := h4 i t0 ic hi hsoft hfl hrep; simp [tr1]; omega
  have hnp1_5 : ∀ i t0, tr1[i]? = some (.user t0 .close) →
      connectionLive a (tr1.take i) reopened = true →
      (phase a (proj (tr1.take i)) = .start ∨ phase a (proj (tr1.take i)) = .synSent) →
      i + 1 < tr1.length ∧ (0 < queued a (tr1.take i) → i + 2 < tr1.length) := by
    intro i t0 hi hlive hph
    have hlt := hlt1_of_ne hi (by intro h; cases h)
    rw [getElem?_snoc_lt hlt] at hi; rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hlive hph ⊢
    obtain ⟨ha, hb⟩ := h5 i t0 hi hlive hph
    exact ⟨by simp [tr1]; omega, fun hq => by have := hb hq; simp [tr1]; omega⟩
  have hnp1_7 : ∀ i t0 y0, tr1[i]? = some (.lossDetected t0 y0) →
      (lossEpisode a (tr1.take i)).1 = none →
      ∃ k t' c, i < k ∧ k < reactionEnd tr1 i ∧ tr1[k]? = some (.congestion t' c) ∧
        c.ssthresh ≤ lossThresholdFor (cubicOn (tr1.take i)) (flightSize a (proj (tr1.take i))) c.smss := by
    intro i t0 y0 hi hep
    have hlt := hlt1_of_ne hi (by intro h; cases h)
    rw [getElem?_snoc_lt hlt] at hi; rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hep ⊢
    obtain ⟨k, t', c, hik, hkre, hk, hc⟩ := h7 i t0 y0 hi hep
    have hre_le := reactionEnd_le_length tr i hlt
    exact ⟨k, t', c, hik, by rw [reactionEnd_snoc_nonReaction tr _ i hlt rfl]; exact hkre,
      by rw [getElem?_snoc_lt (by omega)]; exact hk, hc⟩
  have hnp1_8 : ∀ i x m, tr1[i]? = some (.received x m) → repairs a (tr1.take i) x = true →
      ∃ k t' c, i < k ∧ k < reactionEnd tr1 i ∧ tr1[k]? = some (.congestion t' c) ∧ c.cwnd ≤ c.ssthresh := by
    intro i x m hi hrep
    have hlt := hlt1_of_ne hi (by intro h; cases h)
    rw [getElem?_snoc_lt hlt] at hi; rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hrep
    obtain ⟨k, t', c, hik, hkre, hk, hc⟩ := h8 i x m hi hrep
    have hre_le := reactionEnd_le_length tr i hlt
    exact ⟨k, t', c, hik, by rw [reactionEnd_snoc_nonReaction tr _ i hlt rfl]; exact hkre,
      by rw [getElem?_snoc_lt (by omega)]; exact hk, hc⟩
  have hnp1_9 : ∀ i t0 y0, tr1[i]? = some (.lossDetected t0 y0) →
      let p := proj (tr1.take i)
      let ep := lossEpisode a (tr1.take i)
      ((ep.1.isSome ∧ 1 < sendCount a p y0) ∨
        (ep.1.isNone ∧ ∃ w, ep.2 = some w ∧ le32 w.start y0 = true ∧ lt32 y0 w.windowEnd = true)) →
      ∃ k t' c pc, i < k ∧ k < reactionEnd tr1 i ∧ tr1[k]? = some (.congestion t' c) ∧
        congestionNow (tr1.take i) = some pc ∧
        (c.cwnd < pc.cwnd ∨ pc.cwnd ≤ c.smss) ∧ (c.ssthresh < pc.ssthresh ∨ pc.ssthresh ≤ 2 * c.smss) ∧
        c.cwnd ≤ (if cubicOn (tr1.take i) then c.ssthresh else max (pc.cwnd / 2) c.smss) ∧
        c.ssthresh ≤ lossThresholdFor (cubicOn (tr1.take i)) (flightSize a p) c.smss := by
    intro i t0 y0 hi; dsimp only; intro hcond
    have hlt := hlt1_of_ne hi (by intro h; cases h)
    rw [getElem?_snoc_lt hlt] at hi; rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hcond ⊢
    obtain ⟨k, t', c, pc, hik, hkre, hk, hpc, ha, hb, hc, hd⟩ := h9 i t0 y0 hi hcond
    have hre_le := reactionEnd_le_length tr i hlt
    exact ⟨k, t', c, pc, hik, by rw [reactionEnd_snoc_nonReaction tr _ i hlt rfl]; exact hkre,
      by rw [getElem?_snoc_lt (by omega)]; exact hk, hpc, ha, hb, hc, hd⟩
  have hnp1_10 : ∀ i j s n x m, i < j → tr1[i]? = some (.sent s n) → tr1[j]? = some (.received x m) →
      streamSend a (proj (tr1.take i)) s.seg = true → sentOnce a (tr1.take j) i s →
      (∃ y0, occupies s.seg y0 = true ∧ outstanding (sndState a (proj (tr1.take j))) y0 = true ∧
        lt32 y0 (sndState a (proj (tr1.take (j + 1)))).una = true) →
      RttSamplingPossible a tr1 i j →
      ∃ k, i < k ∧ k < reactionEnd tr1 j ∧ ∃ t' r, tr1[k]? = some (.rtt t' r) := by
    intro i j s n x m hij hi hj hss hso hocc sampling
    have hltj := hlt1_of_ne hj (by intro h; cases h)
    have hlti : i < tr.length := by omega
    rw [getElem?_snoc_lt hlti] at hi; rw [getElem?_snoc_lt hltj] at hj
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hss
    rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hso
    rw [take_snoc_of_le (Nat.le_of_lt hltj), take_snoc_of_le (by omega)] at hocc
    have beforeSampling :=
      (rttSamplingPossible_append a tr [.timerExpired t] i j hltj).mp sampling
    obtain ⟨k, hik, hkre, t', r, hk⟩ := h10 i j s n x m hij hi hj hss hso hocc beforeSampling
    have hre_le := reactionEnd_le_length tr j hltj
    exact ⟨k, hik, by rw [reactionEnd_snoc_nonReaction tr _ j hltj rfl]; exact hkre,
      t', r, by rw [getElem?_snoc_lt (by omega)]; exact hk⟩
  have hnp1_11 : ∀ i t0, i + 1 < tr1.length → tr1[i]? = some (.timerExpired t0) →
      userTimeoutExpiredAt a (tr1.take i) t0 = true → i + 2 < tr1.length := by
    intro i t0 hi1 hi hexp
    have hlt : i < tr.length := by simp [tr1] at hi1; omega
    rw [getElem?_snoc_lt hlt] at hi; rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hexp
    have := h11 i t0 hi hexp; simp [tr1]; omega
  have hnp1_12 : ∀ i t0, tr1[i]? = some (.wire (.closed t0 .timeout)) →
      userTimeoutExpiredAt a (tr1.take i) t0 = true →
      ∃ k t', tr1[k]? = some (.report t' .userTimeout) ∧
        (inResponse tr1 i k = true ∨
          ∃ j te, j < i ∧ tr1[j]? = some (.timerExpired te) ∧
            inResponse tr1 j i = true ∧ inResponse tr1 j k = true) := by
    intro i t0 hi hexp
    have hlt := hlt1_of_ne hi (by intro h; cases h)
    rw [getElem?_snoc_lt hlt] at hi; rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hexp
    obtain ⟨k, t', hk, hresp⟩ := h12 i t0 hi hexp
    have hltk : k < tr.length := by
      by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk; cases hk
    refine ⟨k, t', by rw [getElem?_snoc_lt hltk]; exact hk, ?_⟩
    rcases hresp with hri | ⟨j, te, hji, hj, hr1, hr2⟩
    · exact Or.inl (by rw [inResponse_snoc_of_le tr _ i k (Nat.le_of_lt hltk)]; exact hri)
    · exact Or.inr ⟨j, te, hji, by rw [getElem?_snoc_lt (by omega)]; exact hj,
        by rw [inResponse_snoc_of_le tr _ j i (Nat.le_of_lt hlt)]; exact hr1,
        by rw [inResponse_snoc_of_le tr _ j k (Nat.le_of_lt hltk)]; exact hr2⟩
  -- Step 2: `.wire (.closed t .timeout)`
  set tr2 := tr1 ++ [.wire (.closed t .timeout)]
  have htr2 : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr2 reopened := by
    refine endpointTraceUntimed_snoc_closed_timeout htr1 hno_abort1 htime1 hvalid2
      hnp1_1 hnp1_2 hnp1_3 hnp1_4 hnp1_5 (fun _ _ h _ _ _ _ _ _ _ => h)
      hnp1_7 hnp1_8 hnp1_9 hnp1_10 hnp1_11 hnp1_12 ?_
    left
    refine ⟨tr.length, t, y, r2, ?_, by simp [tr1], ?_⟩
    · have hlen1 : tr1.length = tr.length + 1 := by simp [tr1]
      rw [hlen1]
      exact inResponse_next (tr1 ++ [.wire (.closed t .timeout)]) tr.length
    · have hq : tr1.take (tr.length + 1) = tr1 := by
        have hlen1 : tr1.length = tr.length + 1 := by simp [tr1]
        rw [← hlen1, List.take_length]
      dsimp only
      rw [hq, hproj1]
      have hout_y := earliestOutstanding_outstanding a (proj tr) y heo
      have hobs1 := retrans_obs_snoc_timerExpired a tr t
      have hth1 : thresholds cfg a tr1 y = thresholds cfg a tr y :=
        thresholds_snoc_eq cfg a tr (.timerExpired t) y (by rw [hproj1])
          (settings_snoc_timerOrAdvice cfg tr _ (Or.inl ⟨t, rfl⟩)).2.2.1
      have hreach1 (threshold : Threshold) :
          reached a tr1 y t threshold = r2ReachedAtTimeout a tr y t threshold := by
        induction threshold with
        | count n =>
          rw [r2ReachedAtTimeout.eq_def]
          simp only [reached, effectiveTransmissions, hproj1]
          rw [hobs1.1 y, hobs1.2.2.1 y, hout_y]
          rfl
        | elapsed ms =>
          rw [r2ReachedAtTimeout.eq_def]
          exact reached_elapsed_snoc_timeout a tr y t ms hout_y
        | timeouts n => rfl
        | timeoutsAndElapsed n ms => rfl
        | both first second ihFirst ihSecond =>
          rw [reached_both, r2ReachedAtTimeout.eq_def, ihFirst, ihSecond]
      refine ⟨hpa, heo, by rw [hth1]; exact hr2_eq, by rw [hreach1 r2]; exact hreach,
        fun hs => by rw [hnot_syn] at hs; cases hs⟩
  -- Step 3: `.report t .aborted`
  have htime2 : ∀ x ∈ tr2, x.time ≤ t := time_le_append_const htime1 (by simp [Entry.time, Event.time])
  have hut1 : userTimeoutExpiredAt a tr1 t = false := by
    rw [userTimeoutExpiredAt_snoc_timerExpired]; exact hno_ut
  have htr3 : EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr2 ++ [.report t .aborted]) reopened := by
    refine endpointTraceUntimed_snoc_nonWireReact (e := .report t .aborted)
      (Or.inr (Or.inr ⟨t, .aborted, rfl⟩)) htr2 (by simpa [Entry.time] using htime2)
      (fun i hi => ⟨fun x m h _ => by
          have : i = tr1.length := by simp [tr2] at hi; omega
          subst this; simp [tr2] at h,
        fun t0 c h hc => by
          have : i = tr1.length := by simp [tr2] at hi; omega
          subst this; simp [tr2] at h; rcases hc with rfl | rfl <;> cases h.2⟩)
      (fun i t0 ic hi h _ _ _ => by
        have : i = tr1.length := by simp [tr2] at hi; omega
        subst this; simp [tr2] at h)
      (fun i t0 hi h _ _ _ _ _ => by
        have : i = tr1.length := by simp [tr2] at hi; omega
        subst this; simp [tr2] at h)
      (fun i t0 hi hlive hph => by
        obtain ⟨hlt, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (by intro h; cases h)
        rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hlive hph ⊢
        obtain ⟨ha, hb⟩ := hnp1_5 i t0 hi' hlive hph
        exact ⟨by simp [tr2]; omega, fun hq => by have := hb hq; simp [tr2]; omega⟩)
      (fun i t0 hi hexp => by
        obtain ⟨hlt, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (by intro h; cases h)
        rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hexp
        by_cases hlt0 : i < tr.length
        · rw [getElem?_snoc_lt hlt0] at hi'; rw [take_snoc_of_le (Nat.le_of_lt hlt0)] at hexp
          have := h11 i t0 hi' hexp; simp [tr2, tr1]; omega
        · have heq : i = tr.length := by simp [tr1] at hlt; omega
          subst heq; simp [tr1] at hi'; subst hi'
          rw [take_snoc_of_le (Nat.le_refl _), List.take_length, hno_ut] at hexp; cases hexp)
      (fun i t0 hi h hexp => by
        have heq : i = tr1.length := by simp [tr2] at hi; omega
        subst heq; simp [tr2] at h; subst h
        rw [take_snoc_of_le (Nat.le_refl _), List.take_length, hut1] at hexp; cases hexp)
      (fun _ _ h => by cases h) (fun _ _ h => by cases h)
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
      (fun _ _ _ _ h => by cases h)
      (fun t0 r0 hr0 => by
        obtain ⟨rfl, rfl⟩ := Entry.report.inj hr0
        dsimp only
        refine Or.inr (Or.inr (Or.inl ⟨tr1.length, t, ?_, by simp [tr2]⟩))
        have hlen2 : tr2.length = tr1.length + 1 := by simp [tr2]
        rw [hlen2]
        exact inResponse_next (tr2 ++ [.report t .aborted]) tr1.length)
  have hnp3 : NoPendingEndpointObligations cfg a (tr1 ++ [.wire (.closed t .timeout), .report t .aborted]) reopened := by
    refine noPendingEndpointObligations_snoc_closed_timeout_report
      ⟨(fun hexp => by rw [hut1] at hexp; cases hexp),
       (fun t0 hlast hexp => by
         have hsub : tr1.length - 1 = tr.length := by simp [tr1]
         rw [hsub] at hlast hexp
         simp [tr1] at hlast; subst hlast
         rw [take_snoc_of_le (Nat.le_refl _), List.take_length, hno_ut] at hexp; cases hexp)⟩
      hnp1_1 hnp1_2 hnp1_3 hnp1_4 hnp1_5 hnp1_7 hnp1_8 hnp1_9 hnp1_10 hnp1_12
  have hrew : tr ++ [Entry.timerExpired t, .wire (.closed t .timeout), .report t .aborted] =
      tr2 ++ [.report t .aborted] := by simp [tr2, tr1]
  have hrew2 : tr ++ [Entry.timerExpired t, .wire (.closed t .timeout), .report t .aborted] =
      tr1 ++ [.wire (.closed t .timeout), .report t .aborted] := by simp [tr1]
  exact ⟨by rw [hrew]; exact htr3, by rw [hrew2]; exact hnp3⟩

/-! ## Theorem 3: User-timeout / keep-alive closing `idle_due` burst -/

/-- Full RFC preservation for a closing `idle_due` burst on an open row:
```
  tr ++ [.wire (.closed t .timeout), .report t rep]
```
where `rep = .userTimeout` whenever `userTimeoutExpiredAt a tr t = true` (and
`rep = .aborted` on keep-alive-only timeout with nothing outstanding).
Preserves BOTH `EndpointTraceUntimed` and `NoPendingEndpointObligations` in one call. -/
theorem tick_idle_close_burst_ok {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {cfg : EndpointConfig} {a : Agreed}
    {tr : List (Entry Message)} {reopened : Bool} {t : Nat} {rep : Report}
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hnp : NoPendingEndpointObligations cfg a tr reopened)
    (hno_abort : tr.any Entry.abortCall = false)
    (htime : ∀ x ∈ tr, x.time ≤ t)
    -- Open-row wire flags:
    (hend : ended (proj tr) = false)
    (hrst : awaitingRstClose (proj tr) = false)
    (hab : pendingAbort a (proj tr) = false)
    (hla : lastAck a (proj tr) = false)
    (htw : timeWait a (proj tr) = false)
    -- Report choice & `TimeoutCloseOk` justification:
    (hrep_kind : rep = .userTimeout ∨ rep = .aborted)
    (hrep_ut : userTimeoutExpiredAt a tr t = true → rep = .userTimeout)
    (hrep_ut_rev : rep = .userTimeout → userTimeoutExpiredAt a tr t = true)
    (hTimeoutClose_new :
      let p := proj tr
      (probesAnswered a p = false ∧
        ∃ ms y f, userTimeoutNow tr = some ms ∧ earliestOutstanding a p = some y ∧
          stalledSince a tr y = some f ∧ f + ms ≤ t) ∨
      (earliestOutstanding a p = none ∧ (keepAliveNow cfg tr).1 = true ∧
        2 ≤ keepAlivesUnanswered a p ∧
        ∀ tk, lastKeepAliveTime a p = some tk →
          (tk : Rat) + (rtoAfter cfg.rto a tr).rto ≤ (t : Rat))) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a
      (tr ++ [.wire (.closed t .timeout), .report t rep]) reopened ∧
    NoPendingEndpointObligations cfg a
      (tr ++ [.wire (.closed t .timeout), .report t rep]) reopened := by
  have hvalid1 : ValidTraceUntimed cfgOf secret net tolPpm a
      (proj (tr ++ [.wire (.closed t .timeout)])) := by
    rw [proj_append]
    change ValidTraceUntimed cfgOf secret net tolPpm a (proj tr ++ [.closed t .timeout])
    exact TcpLayerTopRecoverable.validTraceUntimed_snoc_closed net a (proj tr) t .timeout
      htr.2.2.2.2.1
      (fun ev hev => by
        unfold proj at hev
        rw [List.mem_filterMap] at hev
        obtain ⟨e, he, hev'⟩ := hev
        rw [entry_event?_time hev']; exact htime e he)
      hend hrst (fun h => by rw [hab] at h; cases h)
      (fun h _ => by rw [hla] at h; cases h)
      (fun h _ => by rw [htw] at h; cases h)
      htw
  rcases hnp with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  set tr1 := tr ++ [.wire (.closed t .timeout)]
  have htr1 : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr1 reopened := by
    refine endpointTraceUntimed_snoc_closed_timeout htr hno_abort htime hvalid1
      h1 h2 h3 h4 h5 (fun _ _ h _ _ _ _ _ _ _ => h)
      h7 h8 h9 h10 (fun i t0 _ hi hexp => h11 i t0 hi hexp) h12 ?_
    rcases hTimeoutClose_new with h_ut | h_ka
    · exact Or.inr (Or.inl h_ut)
    · exact Or.inr (Or.inr h_ka)
  have htime1 : ∀ x ∈ tr1, x.time ≤ t := time_le_append_const htime (by simp [Entry.time, Event.time])
  have htr2 : EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr1 ++ [.report t rep]) reopened := by
    refine endpointTraceUntimed_snoc_nonWireReact (e := .report t rep)
      (Or.inr (Or.inr ⟨t, rep, rfl⟩)) htr1 (by simpa [Entry.time] using htime1)
      (fun i hi => ⟨fun x m h _ => by
          have : i = tr.length := by simp [tr1] at hi; omega
          subst this; simp [tr1] at h,
        fun t0 c h hc => by
          have : i = tr.length := by simp [tr1] at hi; omega
          subst this; simp [tr1] at h; rcases hc with rfl | rfl <;> cases h.2⟩)
      (fun i t0 ic hi h _ _ _ => by
        have : i = tr.length := by simp [tr1] at hi; omega
        subst this; simp [tr1] at h)
      (fun i t0 hi h _ _ _ _ _ => by
        have : i = tr.length := by simp [tr1] at hi; omega
        subst this; simp [tr1] at h)
      (fun i t0 hi hlive hph => by
        obtain ⟨hlt, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (by intro h; cases h)
        rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hlive hph ⊢
        obtain ⟨ha, hb⟩ := h5 i t0 hi' hlive hph
        exact ⟨by simp [tr1]; omega, fun hq => by have := hb hq; simp [tr1]; omega⟩)
      (fun i t0 hi hexp => by
        obtain ⟨hlt, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (by intro h; cases h)
        rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hexp
        have := h11 i t0 hi' hexp; simp [tr1]; omega)
      (fun i t0 hi h hexp => by
        have heq : i = tr.length := by simp [tr1] at hi; omega
        subst heq; simp [tr1] at h; subst h
        rw [take_snoc_of_le (Nat.le_refl _), List.take_length] at hexp
        exact ⟨t, by rw [hrep_ut hexp]⟩)
      (fun _ _ h => by cases h) (fun _ _ h => by cases h)
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
      (fun _ _ _ _ h => by
        have hr := (Entry.report.inj h).2
        rcases hrep_kind with rfl | rfl <;> cases hr)
      (fun t0 r0 hr0 => by
        obtain ⟨rfl, rfl⟩ := Entry.report.inj hr0
        have hlen1 : tr1.length = tr.length + 1 := by simp [tr1]
        rcases hrep_kind with rfl | rfl
        · dsimp only
          refine Or.inr ⟨tr.length, t, ?_, by simp [tr1], ?_⟩
          · rw [hlen1]; exact inResponse_next (tr1 ++ [.report t .userTimeout]) tr.length
          · rw [take_snoc_of_le (Nat.le_refl _), List.take_length]
            exact hrep_ut_rev rfl
        · dsimp only
          refine Or.inr (Or.inr (Or.inl ⟨tr.length, t, ?_, by simp [tr1]⟩))
          rw [hlen1]; exact inResponse_next (tr1 ++ [.report t .aborted]) tr.length)
  have hnp2 : NoPendingEndpointObligations cfg a (tr ++ [.wire (.closed t .timeout), .report t rep]) reopened := by
    refine noPendingEndpointObligations_snoc_closed_timeout_report
      ⟨hrep_ut, (fun t0 hlast hexp => by
        have hlt := h11 (tr.length - 1) t0 hlast hexp
        omega)⟩
      h1 h2 h3 h4 h5 h7 h8 h9 h10 h12
  have hrew : tr ++ [Entry.wire (.closed t .timeout), .report t rep] = tr1 ++ [.report t rep] := by
    simp [tr1]
  exact ⟨by rw [hrew]; exact htr2, hnp2⟩

#print axioms agreedOk_snoc_cwndReduced
#print axioms eventOk_cwndReduced_of_open
#print axioms userTimeoutExpiredAt_snoc_timerExpired
#print axioms tick_rto_nonClose_burst_ok
#print axioms tick_r2_close_burst_ok
#print axioms tick_idle_close_burst_ok

end TcpLayerTopDataTickBurst
