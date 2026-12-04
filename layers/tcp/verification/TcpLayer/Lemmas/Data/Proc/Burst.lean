import TcpLayer.Lemmas.Data.Tick.Burst
import TcpLayer.Lemmas.Data.Proc.RecvOk
import TcpLayer.Lemmas.Data.Proc.Burst.Obs.CwndReduced
import TcpLayer.Lemmas.Data.Proc.Burst.Obs.NonWire
import TcpLayer.Step.Data.ProcBurstObsLoss
import TcpLayer.Lemmas.Data.Proc.Burst.Obs.Rto
/-! # Pure `TcpProtoSpec` / `HostForm` multi-event `.process` and `.lossDetected` burst theorems (`TcpLayerTopDataProcBurst`)

Composes `RfcRx`, `RfcReactTrace`, `RfcLoss`, `RfcLossHost`, `ProcNoPend`,
`ProcRecvOk`, `ProcBurstObs`, `ProcTail`, `ProcRetransObs`, and `TickBurst`
into two one-call multi-event trace-preservation theorems for open-row Phase 2
arrivals:
* `loss_detected_burst_ok`:
  `tr ++ .lossDetected t y :: (optEntry optCong (Entry.congestion t) ++ cwndRed)`
* `proc_rx_react_burst_ok`:
  `tr ++ .received x m :: (optEntry optRtt (Entry.rtt x.t) ++ optEntry optUrg (fun n => .report x.t (.urgent n)) ++ optEntry optCong (Entry.congestion x.t) ++ cwndRed)`

Both preserve `EndpointTraceUntimed` AND restore full
`NoPendingEndpointObligations` in a single call. 100% independent of Aeneas
layer structs and `RowMatchesInc`.
-/

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopDataRfc TcpLayerTopDataRfcRx TcpLayerTopDataRfcReact TcpLayerTopDataRfcReactTrace
open TcpLayerTopDataRfcLoss TcpLayerTopDataRfcLossHost
open TcpLayerTopDataProcNoPend TcpLayerTopDataProcRecvOk TcpLayerTopDataProcBurstObs
open TcpLayerTopDataProcTail TcpLayerTopDataProcRetransObs TcpLayerTopDataTickBurst

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataProcBurst

variable {Message : Type}

/-! ## Local helpers -/

/-- Turn an optional payload into a 0- or 1-element entry list. -/
def optEntry {α : Type} (o : Option α) (f : α → Entry Message) : List (Entry Message) :=
  match o with
  | none => []
  | some v => [f v]

@[simp] theorem optEntry_none {α : Type} (f : α → Entry Message) :
    optEntry (Message := Message) (none : Option α) f = [] := rfl

@[simp] theorem optEntry_some {α : Type} (v : α) (f : α → Entry Message) :
    optEntry (Message := Message) (some v) f = [f v] := rfl

/-- A non-advancing receive and its optional urgent report keep the Limited
Transmit count. The report does not replace the receive as the loss trigger. -/
theorem duplicate_loss_observations (a : Agreed) (tr : List (Entry Message))
    (x : Rx) (m : RecvMore) (urgent : Option Nat)
    (old : acksNew a (proj tr) x = false) :
    let reacted := tr ++ Entry.received x m :: optEntry urgent (fun n => .report x.t (.urgent n))
    fastRetransmitLoss a reacted x.t (sndState a (proj tr)).una = entersFastRecovery a tr x ∧
      limitedSent a reacted = limitedSent a tr := by
  let received := tr ++ [Entry.received x m]
  have fast := fastRetransmitLoss_snoc_received a tr x m
  have limited := limitedSent_snoc_received_old a tr x m old
  dsimp only
  cases urgent with
  | none => exact ⟨fast, limited⟩
  | some n =>
    let report : Entry Message := .report x.t (.urgent n)
    have shape : tr ++ Entry.received x m :: optEntry (some n) (fun n => .report x.t (.urgent n)) =
        received ++ [report] := by
      simp [received, report, List.append_assoc]
    rw [shape, fastRetransmitLoss_snoc_reaction a received report _ _ rfl,
      show report = .report x.t (.urgent n) from rfl, limitedSent_snoc_report]
    exact ⟨fast, limited⟩

/-- Giving the loss calculation more outstanding bytes cannot lower its
slow-start threshold. -/
theorem loss_threshold_flight_mono (cubic : Bool) (mss : Nat) {flight cap : Nat}
    (bound : flight ≤ cap) :
    lossThresholdFor cubic flight mss ≤ lossThresholdFor cubic cap mss := by
  cases cubic
  · exact max_le_max_right _ (Nat.div_le_div_right bound)
  · exact max_le_max_right _ (Nat.div_le_div_right (Nat.mul_le_mul_left _ bound))

/-- Turn a boolean flag into a 0- or 1-element `.wire (.cwndReduced t)` list. -/
def optCwnd (b : Bool) (t : Nat) : List (Entry Message) :=
  if b then [.wire (.cwndReduced t)] else []

@[simp] theorem optCwnd_false (t : Nat) :
    optCwnd (Message := Message) false t = [] := rfl

@[simp] theorem optCwnd_true (t : Nat) :
    optCwnd (Message := Message) true t = [.wire (.cwndReduced t)] := rfl

private theorem time_le_append_const {tr rs : List (Entry Message)} {t : Nat}
    (htr : ∀ x ∈ tr, x.time ≤ t) (hrs : ∀ x ∈ rs, x.time ≤ t) :
    ∀ x ∈ tr ++ rs, x.time ≤ t := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact htr x hx
  · exact hrs x hx

private theorem reactionEnd_lossDetected_lt (tr : List (Entry Message)) (t : Nat) (y : UInt32)
    {j : Nat} (hj : j < tr.length) :
    reactionEnd (tr ++ [Entry.lossDetected t y]) j < (tr ++ [Entry.lossDetected t y]).length := by
  rw [reactionEnd_snoc_nonReaction tr (Entry.lossDetected t y) j hj rfl]
  have hle := reactionEnd_le_length tr j hj
  simp; omega

private theorem reactionEnd_append_head_all_react {tr : List (Entry Message)}
    {head : Entry Message} {rs : List (Entry Message)}
    (hreact : ∀ e ∈ rs, e.isReaction = true) :
    reactionEnd (tr ++ head :: rs) tr.length = tr.length + 1 + rs.length := by
  unfold reactionEnd
  rw [drop_append_head_react]
  have htw : rs.takeWhile Entry.isReaction = rs := by
    induction rs with
    | nil => rfl
    | cons r rest ih =>
      simp [List.takeWhile, hreact r List.mem_cons_self,
        ih (fun e he => hreact e (List.mem_cons_of_mem _ he))]
  dsimp only
  rw [htw]

/-! ## Theorem 1: `.lossDetected t y` burst -/

/-- Full RFC preservation for a `.lossDetected t y` burst on an open row:
```
  tr ++ .lossDetected t y :: (optEntry optCong (Entry.congestion t) ++ optCwnd emitCwndRed t)
```
Preserves BOTH `EndpointTraceUntimed` and `NoPendingEndpointObligations` in one call. -/
theorem loss_detected_burst_ok {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {cfg : EndpointConfig} {a : Agreed}
    {tr : List (Entry Message)} {reopened : Bool} {t : Nat} {y : UInt32}
    {optCong : Option CongestionVars} {emitCwndRed : Bool}
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hnp : NoPendingEndpointObligations cfg a tr reopened)
    (htime : ∀ x ∈ tr, x.time ≤ t)
    -- Open-row wire flags (needed for optional `.wire (.cwndReduced t)`):
    (hend : ended (proj tr) = false)
    (hrst : awaitingRstClose (proj tr) = false)
    (hab : pendingAbort a (proj tr) = false)
    (hla : lastAck a (proj tr) = true → ourFinAcked a (proj tr) = false)
    (htw : timeWait a (proj tr) = false)
    -- `.lossDetected t y` evidence:
    (hloss_ok :
      let st := sndState a (proj tr)
      outstanding st y = true ∧
      ((sackAgreed (proj tr) = true ∧
          ((3 ≤ dupAcks a tr ∧ y = st.una) ∨ sackIsLost a tr y = true)) ∨
       (sackAgreed (proj tr) = false ∧ fastRetransmitLoss a tr t y = true) ∨
       ((lossEpisode a tr).1.isSome = true ∧ y = st.una ∧
         match lastTrigger tr with
         | some (j, .received x _) => acksNew a (proj (tr.take j)) x = true
         | _ => false)) ∧
      ((lossEpisode a tr).1 = none → rtoRecoveryPoint a tr = none))
    -- Optional `.congestion t c` step obligations:
    (hcong_ok : ∀ c, optCong = some c →
      (∃ pc, congestionNow tr = some pc ∧
        if fastRetransmitLoss a tr t y then
          c.ssthresh ≤ lossThresholdFor (cubicOn tr)
            (flightSize a (proj tr) - limitedSent a tr) c.smss ∧ c.cwnd ≤ c.ssthresh + 3 * c.smss
        else c.ssthresh ≤ lossThresholdFor (cubicOn tr) (flightSize a (proj tr)) c.smss ∧
          (c.cwnd ≤ pc.cwnd ∨ c.cwnd ≤ c.ssthresh + 3 * c.smss)) ∧
      c.smss ≤ smssCap (cfgOf secret) net a (tr ++ [.lossDetected t y]) ∧
      (∀ pc, congestionNow (tr ++ [.lossDetected t y]) = some pc →
        c.smss ≤ pc.smss ∨ pathConfirmedSinceRecord (tr ++ [.lossDetected t y]) = true))
    -- `NoPendingEndpointObligations` Clauses 7 & 9 at `i = tr.length`:
    (hloss1_new : (lossEpisode a tr).1 = none →
      ∃ c, optCong = some c ∧
        c.ssthresh ≤ lossThresholdFor (cubicOn tr) (flightSize a (proj tr)) c.smss)
    (hloss2_new :
      let p := proj tr
      let ep := lossEpisode a tr
      ((ep.1.isSome ∧ 1 < sendCount a p y) ∨
        (ep.1.isNone ∧ ∃ w, ep.2 = some w ∧ le32 w.start y = true ∧ lt32 y w.windowEnd = true)) →
      ∃ c pc, optCong = some c ∧
        congestionNow tr = some pc ∧
        (c.cwnd < pc.cwnd ∨ pc.cwnd ≤ c.smss) ∧ (c.ssthresh < pc.ssthresh ∨ pc.ssthresh ≤ 2 * c.smss) ∧
        c.cwnd ≤ (if cubicOn tr then c.ssthresh else max (pc.cwnd / 2) c.smss) ∧
        c.ssthresh ≤ lossThresholdFor (cubicOn tr) (flightSize a p) c.smss) :
    let rs : List (Entry Message) := optEntry optCong (Entry.congestion t) ++ optCwnd emitCwndRed t
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ Entry.lossDetected t y :: rs) reopened ∧
    NoPendingEndpointObligations cfg a (tr ++ Entry.lossDetected t y :: rs) reopened := by
  dsimp only
  -- Step 1: `.lossDetected t y`
  set tr1 := tr ++ [Entry.lossDetected t y]
  have htr1 : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr1 reopened :=
    endpointTraceUntimed_snoc_lossDetected htr hnp htime hloss_ok
  have hproj1 : proj tr1 = proj tr := proj_snoc_none tr _ rfl
  have htime1 : ∀ x ∈ tr1, x.time ≤ t := time_le_append_const htime (by simp [Entry.time])
  -- Step 2: optional `.congestion t c`
  set tr2 := tr1 ++ optEntry optCong (Entry.congestion t)
  have htr2 : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr2 reopened := by
    cases hc_opt : optCong with
    | none =>
      have : tr2 = tr1 := by simp [tr2, hc_opt]
      rw [this]; exact htr1
    | some c =>
      have htr2_eq : tr2 = tr1 ++ [Entry.congestion t c] := by simp [tr2, hc_opt]
      rw [htr2_eq]
      obtain ⟨⟨pc, hpc, hbound⟩, hsmss_c, hchange_c⟩ := hcong_ok c hc_opt
      have htail1 := burst_tail_obligations (head := Entry.lossDetected t y) (rs := [])
        hnp (fun _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ h => by cases h) (fun _ h => by cases h)
      refine endpointTraceUntimed_snoc_nonWireReact (e := Entry.congestion t c)
        (Or.inr (Or.inl ⟨t, c, rfl⟩)) htr1 (by simpa [Entry.time] using htime1)
        (fun i hi => ⟨fun x m h hi' => False.elim ((htail1.1 i hi).1 x m h hi'),
                      fun t0 c0 h hc => False.elim ((htail1.1 i hi).2 t0 c0 h hc)⟩)
        (fun i t0 ic hi h h1 h2 h3 => False.elim (htail1.2.1 i t0 ic hi h h1 h2 h3))
        htail1.2.2.1 htail1.2.2.2.1 htail1.2.2.2.2.1
        (fun i t0 hi h hexp => False.elim (htail1.2.2.2.2.2 i t0 hi h hexp))
        (fun _ _ h => by cases h)
        (fun t0 c0 hc0 => by
          obtain ⟨rfl, rfl⟩ := Entry.congestion.inj hc0
          refine ⟨?_, hsmss_c, hchange_c⟩
          have hcn1 : congestionNow tr1 = some pc := by
            have : congestionNow tr1 = congestionNow tr := by unfold congestionNow; simp [tr1]
            rw [this, hpc]
          rw [hcn1]
          exact congestionStepOk_of_lossDetected (rs := []) (fun _ h => by cases h) rfl hbound)
        (fun _ _ _ i j s n x m hij hj _ hrx hre _ _ => by
          have hltj : j < tr.length := by
            have hj_le : j < tr.length + 1 := by simpa [tr1] using hj
            by_contra hge
            have heq : j = tr.length := by omega
            subst heq; simp [tr1] at hrx
          exact False.elim (Nat.ne_of_lt (reactionEnd_lossDetected_lt tr t y hltj) hre))
        (fun _ _ _ i x m hi hrx _ _ _ hno => by
          have hlti : i < tr.length := by
            have hi_le : i < tr.length + 1 := by simpa [tr1] using hi
            by_contra hge
            have heq : i = tr.length := by omega
            subst heq; simp [tr1] at hrx
          exact False.elim (hno tr.length hlti (by simp [tr1]) (.lossDetected t y) (by simp [tr1])))
        (fun _ _ _ i j s n x m hi hrx _ i' _ _ _ _ _ _ _ _ _ _ hno => by
          have hlti : i < tr.length := by
            have hi_le : i < tr.length + 1 := by simpa [tr1] using hi
            by_contra hge
            have heq : i = tr.length := by omega
            subst heq; simp [tr1] at hrx
          exact False.elim (hno tr.length hlti (by simp [tr1]) (.lossDetected t y) (by simp [tr1])))
        (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h)
  have hproj2 : proj tr2 = proj tr := by
    cases hc_opt : optCong with
    | none => simp [tr2, hc_opt, hproj1]
    | some c =>
      have : tr2 = tr1 ++ [Entry.congestion t c] := by simp [tr2, hc_opt]
      rw [this, proj_snoc_none tr1 _ rfl, hproj1]
  have htime2 : ∀ x ∈ tr2, x.time ≤ t := by
    refine time_le_append_const htime1 ?_
    intro x hx
    cases hc_opt : optCong with
    | none => simp [hc_opt] at hx
    | some c => simp [hc_opt] at hx; subst hx; rfl
  -- Step 3: optional `.wire (.cwndReduced t)`
  set tr3 := tr2 ++ optCwnd emitCwndRed t
  have htr3 : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr3 reopened := by
    cases hcw_b : emitCwndRed with
    | false =>
      have : tr3 = tr2 := by simp [tr3, hcw_b]
      rw [this]; exact htr2
    | true =>
      have htr3_eq : tr3 = tr2 ++ [Entry.wire (.cwndReduced t)] := by simp [tr3, hcw_b]
      rw [htr3_eq]
      have htr2_eq : tr2 = tr ++ Entry.lossDetected t y :: optEntry optCong (Entry.congestion t) := by
        simp [tr2, tr1]
      have hreact2 : ∀ e : Entry Message, e ∈ optEntry optCong (Entry.congestion t) → e.isReaction = true := by
        intro e he
        cases hc_opt : optCong with
        | none => simp [hc_opt] at he
        | some c => simp [hc_opt] at he; subst he; rfl
      have htail2 := burst_tail_obligations (head := Entry.lossDetected t y)
        (rs := optEntry optCong (Entry.congestion t))
        hnp hreact2
        (fun _ _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ h => by cases h) (fun _ h => by cases h)
      rw [← htr2_eq] at htail2
      refine endpointTraceUntimed_snoc_cwndReduced htr2 htime2 (proj_time_le_of_all htime2)
        (by rw [hproj2]; exact eventOk_cwndReduced_of_open htr.2.2.2.2.1 hend hrst hab hla htw)
        htail2.1 htail2.2.1 htail2.2.2.1 htail2.2.2.2.1 htail2.2.2.2.2.1 htail2.2.2.2.2.2 ?_
      refine ⟨tr.length, by rw [htr2_eq]; simp, ?_, Or.inr (Or.inr (Or.inl ⟨t, y, by rw [htr2_eq]; simp⟩))⟩
      intro k hk1 hk2 t' hk
      rw [htr2_eq] at hk2 hk
      cases hc_opt : optCong with
      | none => simp [hc_opt] at hk2; omega
      | some c =>
        simp [hc_opt] at hk2
        have hk_eq : k = tr.length + 1 := by omega
        subst hk_eq
        rw [List.getElem?_append_right (by omega)] at hk
        have h1 : tr.length + 1 - tr.length = 1 := by omega
        rw [h1] at hk; simp [hc_opt] at hk
  -- Final `NoPendingEndpointObligations`
  have htr3_eq : tr ++ Entry.lossDetected t y ::
      (optEntry optCong (Entry.congestion t) ++ optCwnd emitCwndRed t) = tr3 := by
    simp [tr3, tr2, tr1, List.append_assoc]
  refine ⟨by rw [htr3_eq]; exact htr3, ?_⟩
  refine noPendingEndpointObligations_snoc_lossDetected_react ?_ hnp ?_ ?_
  · intro e he
    rcases List.mem_append.mp he with he | he
    · cases hc_opt : optCong with
      | none => simp [hc_opt] at he
      | some c => simp [hc_opt] at he; subst he; rfl
    · cases hcw_b : emitCwndRed with
      | false => simp [hcw_b] at he
      | true => simp [hcw_b] at he; subst he; rfl
  · intro hep
    obtain ⟨c, hc_opt, hss_c⟩ := hloss1_new hep
    exact ⟨0, t, c, by simp [hc_opt], by simp [hc_opt], hss_c⟩
  · dsimp only
    intro hcond
    obtain ⟨c, pc, hc_opt, hpc, ha, hb, hc, hd⟩ := hloss2_new hcond
    exact ⟨0, t, c, pc, by simp [hc_opt], by simp [hc_opt], hpc, ha, hb, hc, hd⟩

/-! ## Theorem 2: `.received x m` open-row `.process` reaction burst -/

/-- History evidence for the sample taken by a receive reaction. -/
def ReceiveRttWitness (a : Agreed) (tr : List (Entry Message)) (x : Rx) (r : Nat) : Prop :=
  let p := proj tr
  acksNew a p x = true ∧
  ((∃ i s n, i < tr.length ∧ tr[i]? = some (.sent s n) ∧
    streamSend a (proj (tr.take i)) s.seg = true ∧
    (∃ y, occupies s.seg y = true ∧ outstanding (sndState a p) y = true ∧
      lt32 y (sndState a (p ++ [Event.received x])).una = true) ∧
    r = x.t - s.t ∧ sentOnce a tr i s) ∨
   (tsOkNow a p = true ∧
     ∃ ticks, x.d.rttSampleTicks = some ticks ∧ ticks.toNat < 2147483648 ∧ r = ticks.toNat))

/-- Append the sampled duration immediately after the certified receive. -/
theorem proc_rx_rtt_trace_ok {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {cfg : EndpointConfig} {a : Agreed}
    {tr : List (Entry Message)} {reopened : Bool} {x : Rx} {m : RecvMore} {r : Nat}
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [.received x m]) reopened)
    (hnp : NoPendingEndpointObligations cfg a tr reopened)
    (hact : x.d.action = .process) (htime : ∀ y ∈ tr, y.time ≤ x.t)
    (sample : ReceiveRttWitness a tr x r) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a
      ((tr ++ [.received x m]) ++ [.rtt x.t r]) reopened := by
  have htail := burst_tail_obligations (head := Entry.received x m) (rs := []) hnp
    (fun _ h => by cases h)
    (fun x0 m0 h => by obtain ⟨rfl, rfl⟩ := Entry.received.inj h; rw [hact]; decide)
    (fun _ _ h => by cases h) (fun _ _ h => by cases h)
    (fun _ _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
  have htime' : ∀ y ∈ tr ++ [Entry.received x m], y.time ≤ x.t :=
    time_le_append_const htime (by simp [Entry.time])
  refine endpointTraceUntimed_snoc_nonWireReact (e := Entry.rtt x.t r)
    (Or.inl ⟨x.t, r, rfl⟩) htr (by simpa [Entry.time] using htime')
    (fun i hi => ⟨fun x0 m0 h hr => False.elim ((htail.1 i hi).1 x0 m0 h hr),
                  fun t0 c0 h hc => False.elim ((htail.1 i hi).2 t0 c0 h hc)⟩)
    (fun i t0 ic hi h h1 h2 h3 => False.elim (htail.2.1 i t0 ic hi h h1 h2 h3))
    htail.2.2.1 htail.2.2.2.1 htail.2.2.2.2.1
    (fun i t0 hi h hexp => False.elim (htail.2.2.2.2.2 i t0 hi h hexp))
    (fun t0 r0 hr0 => by
      obtain ⟨rfl, rfl⟩ := Entry.rtt.inj hr0
      obtain ⟨hacks, evidence⟩ := sample
      refine ⟨tr.length, x, m, by simp,
        lastTrigger_append_head_react tr (.received x m) [] rfl (fun _ h => by cases h),
        by rw [drop_append_head_react]; rfl, ?_, ?_⟩
      · rw [take_append_head_react]; exact hacks
      · rcases evidence with ⟨i, sent, n, index, entry, stream, covered, elapsed, once⟩ |
            ⟨stamps, ticks⟩
        · left
          refine ⟨i, sent, n, index, ?_, ?_, ?_, elapsed, ?_⟩
          · rw [getElem?_snoc_lt index]; exact entry
          · rw [take_snoc_of_le (Nat.le_of_lt index)]; exact stream
          · rw [take_append_head_react]; exact covered
          · rw [take_append_head_react]; exact once
        · right
          refine ⟨?_, ticks⟩
          rw [take_append_head_react]; exact stamps)
    (fun _ _ h => by cases h) (fun _ _ h => by cases h)
    (fun _ _ h => by cases h) (fun _ _ h => by cases h)
    (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h)

/-- Full RFC preservation for an open-row `.process` arrival burst:
```
  tr ++ .received x m
     :: (optEntry optRtt (Entry.rtt x.t) ++
         optEntry optUrg (fun n => Entry.report x.t (.urgent n)) ++
         optEntry optCong (Entry.congestion x.t) ++
         optCwnd emitCwndRed x.t)
```
Composes `endpointTraceUntimed_snoc_received`, `endpointTraceUntimed_snoc_nonWireReact`,
`endpointTraceUntimed_snoc_cwndReduced`, `burst_tail_obligations`, and
`noPendingEndpointObligations_snoc_process_react` in one call. -/
theorem proc_rx_react_burst_ok {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {cfg : EndpointConfig} {a : Agreed}
    {tr : List (Entry Message)} {reopened : Bool} {x : Rx} {m : RecvMore}
    {optRtt optUrg : Option Nat} {optCong : Option CongestionVars} {emitCwndRed : Bool}
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hnp : NoPendingEndpointObligations cfg a tr reopened)
    (hact : x.d.action = .process) (hsyn : x.seg.header.flags.syn = false)
    (htsTw : timeWait a (proj tr) = true → x.d.timestampOffer = tsOfferSetting a tr reopened)
    (hchallenge : ChallengeArrivalOk (cfgOf secret) cfg a tr x)
    (hend : ended (proj tr) = false)
    (htime : ∀ y ∈ tr, y.time ≤ x.t)
    -- `.received x m` wire/host/endpoint obligations:
    (hValid' : ValidTraceUntimed cfgOf secret net tolPpm a (proj tr ++ [Event.received x]))
    (hlocal : m.localAddress = net.localAddress)
    (hretRoute : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hno_abort : tr.any Entry.abortCall = false)
    (hsyn_req : phase a (proj tr) = .start → listening tr = true ∨ reopened = true ∧ tr = [])
    (hca_rx : ∀ i s n, i < tr.length → tr[i]? = some (.sent s n) →
      streamSend a (proj (tr.take i)) s.seg = true →
      (∃ y, occupies s.seg y = true ∧ (∀ k, i < k → k ≤ tr.length → outstanding (sndState a (proj (tr.take k))) y = true) ∧
        lt32 y (sndState a (proj tr ++ [Event.received x])).una = true) →
      (((List.range tr.length).filter (fun k => decide (i < k))).map fun k =>
        match tr[k]?, congestionNow (tr.take k) with
        | some (.congestion _ c), some pc =>
          if cubicOn (tr.take k) = false ∧ pc.ssthresh < pc.cwnd ∧ caGrowth a (tr.take k) = true then c.cwnd - pc.cwnd else 0
        | _, _ => 0).sum ≤ maxSmssInRange tr i (tr.length - 1))
    (hloss_rec5_rx : ∀ i s n rx0 m0, i < tr.length → tr[i]? = some (.received rx0 m0) →
      repairs a (tr.take i) rx0 = true →
      ∀ i', i < i' → i' < tr.length → tr[i']? = some (.sent s n) →
      streamSend a (proj (tr.take i')) s.seg = true →
      (∃ y, occupies s.seg y = true ∧ (∀ k, i' < k → k ≤ tr.length → outstanding (sndState a (proj (tr.take k))) y = true) ∧
        lt32 y (sndState a (proj tr ++ [Event.received x])).una = true) →
      (∀ k, i < k → k < tr.length → ∀ e', tr[k]? = some e' →
        (match e' with
         | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
         | .congestion _ c' =>
             reactionEnd tr i ≤ k →
             ∀ pc', congestionNow (tr.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
         | _ => True)) →
      (((List.range tr.length).filter (fun k => decide (i' < k))).map fun k =>
        match tr[k]?, congestionNow (tr.take k) with
        | some (.congestion _ c), some pc => if cubicOn (tr.take k) = false then c.cwnd - pc.cwnd else 0
        | _, _ => 0).sum ≤ maxSmssInRange tr i' (tr.length - 1))
    (hrtt_ok : ∀ r, optRtt = some r → ReceiveRttWitness a tr x r)
    -- Optional `.report x.t (.urgent n)` justification:
    (hurg_ok : ∀ n, optUrg = some n →
      let p := proj tr
      phase a (p ++ [Event.received x]) = .synchronized ∧ (peerFinSeq a p).isNone = true ∧
      let consumed := (receivedStream tr).length
      ∃ uOff, rxUrgentOffset a p x = some uOff ∧ consumed < uOff ∧
        (match rcvUpOffset a p with
         | none => true
         | some v => decide (v ≤ consumed) || decide (v < uOff)) = true ∧
        n = uOff - consumed)
    -- Optional `.congestion x.t c` justification:
    (hcong_ok : ∀ c, optCong = some c →
      let tr3 : List (Entry Message) := tr ++ Entry.received x m ::
        (optEntry optRtt (Entry.rtt x.t) ++ optEntry optUrg (fun n => Entry.report x.t (.urgent n)))
      CongestionRecordOk (cfgOf secret) net a tr3 c ∧
      (∀ i j s n x0 m0, i < j → j < tr3.length → tr3[i]? = some (.sent s n) → tr3[j]? = some (.received x0 m0) →
        reactionEnd tr3 j = tr3.length →
        streamSend a (proj (tr3.take i)) s.seg = true →
        (∃ y, occupies s.seg y = true ∧ (∀ k, i < k → k ≤ j → outstanding (sndState a (proj (tr3.take k))) y = true) ∧
          lt32 y (sndState a (proj (tr3.take (j + 1)))).una = true) →
        (((List.range (tr3.length + 1)).filter (fun k => decide (i < k ∧ k ≤ tr3.length))).map fun k =>
          match (tr3 ++ [Entry.congestion x.t c])[k]?, congestionNow ((tr3 ++ [Entry.congestion x.t c]).take k) with
          | some (Entry.congestion _ c0), some pc =>
            if cubicOn ((tr3 ++ [Entry.congestion x.t c]).take k) = false ∧ pc.ssthresh < pc.cwnd ∧
               caGrowth a ((tr3 ++ [Entry.congestion x.t c]).take k) = true then c0.cwnd - pc.cwnd else 0
          | _, _ => 0).sum ≤ maxSmssInRange (tr3 ++ [Entry.congestion x.t c]) i tr3.length) ∧
      (∀ i x0 m0, i < tr3.length → tr3[i]? = some (.received x0 m0) → repairs a (tr3.take i) x0 = true →
        reactionEnd tr3 i < tr3.length →
        cubicOn tr3 = false →
        (∀ j, i < j → j < tr3.length → ∀ e', tr3[j]? = some e' →
          (match e' with | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False | _ => True)) →
        ∀ pc, congestionNow tr3 = some pc → c.cwnd ≤ pc.cwnd + c.smss) ∧
      (∀ i j s n x0 m0, i < tr3.length → tr3[i]? = some (.received x0 m0) → repairs a (tr3.take i) x0 = true →
        ∀ i', i < i' → i' < j → j < tr3.length → tr3[i']? = some (.sent s n) →
        streamSend a (proj (tr3.take i')) s.seg = true →
        ∀ x' m', tr3[j]? = some (.received x' m') →
        reactionEnd tr3 j = tr3.length →
        (∃ y, occupies s.seg y = true ∧ (∀ k, i' < k → k ≤ j → outstanding (sndState a (proj (tr3.take k))) y = true) ∧
          lt32 y (sndState a (proj (tr3.take (j + 1)))).una = true) →
        (∀ k, i < k → k < tr3.length → ∀ e', tr3[k]? = some e' →
          (match e' with
           | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
           | .congestion _ c' =>
               reactionEnd tr3 i ≤ k →
               ∀ pc', congestionNow (tr3.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
           | _ => True)) →
        (((List.range (tr3.length + 1)).filter (fun k => decide (i' < k ∧ k ≤ tr3.length))).map fun k =>
          match (tr3 ++ [Entry.congestion x.t c])[k]?, congestionNow ((tr3 ++ [Entry.congestion x.t c]).take k) with
          | some (Entry.congestion _ c0), some pc => if cubicOn ((tr3 ++ [Entry.congestion x.t c]).take k) = false then c0.cwnd - pc.cwnd else 0
          | _, _ => 0).sum ≤ maxSmssInRange (tr3 ++ [Entry.congestion x.t c]) i' tr3.length))
    -- Optional `.wire (.cwndReduced x.t)` justification:
    (hcwnd_ok : emitCwndRed = true →
      let p1 := proj tr ++ [Event.received x]
      ended p1 = false ∧ awaitingRstClose p1 = false ∧ pendingAbort a p1 = false ∧
      (lastAck a p1 = true → ourFinAcked a p1 = false) ∧
      ((∃ c pc, optCong = some c ∧ congestionNow tr = some pc ∧ c.cwnd < pc.cwnd ∧
          isRecoveryDeflation a (tr ++ Entry.received x m ::
            (optEntry optRtt (Entry.rtt x.t) ++ optEntry optUrg (fun n => Entry.report x.t (.urgent n)))) = false) ∨
       (x.seg.header.flags.ece = true ∧ ecnMayMark (proj tr) = true ∧ reducedThisWindow a tr = false)))
    -- `NoPendingEndpointObligations` obligations for `x` itself:
    (hurg_new :
      let p := proj tr
      phase a (p ++ [Event.received x]) = .synchronized → (peerFinSeq a p).isNone = true →
      ∀ uOff, rxUrgentOffset a p x = some uOff → (receivedStream tr).length < uOff →
      (match rcvUpOffset a p with
       | none => true
       | some v => decide (v ≤ (receivedStream tr).length) || decide (v < uOff)) = true →
      ∃ n, optUrg = some n ∧ n = uOff - (receivedStream tr).length)
    (hrep_new : repairs a tr x = true → ∃ c, optCong = some c ∧ c.cwnd ≤ c.ssthresh)
    (hrtt_new : ∀ i s n, i < tr.length → tr[i]? = some (.sent s n) →
      streamSend a (proj (tr.take i)) s.seg = true → sentOnce a tr i s →
      (∃ y, occupies s.seg y = true ∧ outstanding (sndState a (proj tr)) y = true ∧
        lt32 y (sndState a (proj tr ++ [Event.received x])).una = true) →
      RttSamplingPossible a (tr ++ [.received x m]) i tr.length →
      (∃ k t r, i < k ∧ k < tr.length ∧ tr[k]? = some (.rtt t r)) ∨ ∃ r, optRtt = some r) :
    let rs : List (Entry Message) :=
      optEntry optRtt (Entry.rtt x.t) ++
      optEntry optUrg (fun n => Entry.report x.t (.urgent n)) ++
      optEntry optCong (Entry.congestion x.t) ++
      optCwnd emitCwndRed x.t
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ Entry.received x m :: rs) reopened ∧
    NoPendingEndpointObligations cfg a (tr ++ Entry.received x m :: rs) reopened := by
  dsimp only
  have hne_rst : x.d.action ≠ .reset := by rw [hact]; decide
  -- Step 1: `.received x m`
  set tr1 := tr ++ [Entry.received x m]
  have htr1 : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr1 reopened :=
    endpointTraceUntimed_snoc_received htr hnp
      (fun
        | .inl waiting => htsTw waiting
        | .inr ⟨_, _, reset⟩ => by rw [hact] at reset; cases reset)
      hchallenge hend htime hValid' hlocal hretRoute hno_abort
      (fun hp _ => (hsyn_req hp).imp id (fun ⟨hr, ht⟩ => .inl ⟨hr, by simp [ht]⟩))
      (fun _ syn _ => by simp [Segment.isSyn, hsyn] at syn) hca_rx hloss_rec5_rx
  have hproj1 : proj tr1 = proj tr ++ [Event.received x] := proj_snoc_received tr x m
  have htime1 : ∀ y ∈ tr1, y.time ≤ x.t := time_le_append_const htime (by simp [Entry.time])
  -- Helper: tail obligations on `tr ++ .received x m :: rs0`
  have htail_of : ∀ (rs0 : List (Entry Message)), (∀ e ∈ rs0, e.isReaction = true) →
      let tr0 := tr ++ Entry.received x m :: rs0
      (∀ i, i + 1 = tr0.length →
        (∀ x0 m0, tr0[i]? = some (.received x0 m0) → x0.d.action = .reset → False) ∧
        (∀ t0 c0, tr0[i]? = some (.wire (.closed t0 c0)) → (c0 = .finished ∨ c0 = .timeWaitDone) → False)) ∧
      (∀ i t0 ic, i + 1 = tr0.length → tr0[i]? = some (.icmp t0 ic) →
        ic.soft = true → ic.seqInFlight a (proj (tr0.take i)) = true →
        reportsOn cfg (tr0.take i) = true → False) ∧
      (∀ i t0, i + 1 = tr0.length → tr0[i]? = some (.timerExpired t0) →
        ∀ y, earliestRtoPosition a (tr0.take i) = some y →
        ∀ r2, (thresholds cfg a (tr0.take i) y).2 = some r2 →
        r2ReachedAtTimeout a (tr0.take i) y t0 r2 = true → probesAnswered a (proj (tr0.take i)) = false → False) ∧
      (∀ i t0, tr0[i]? = some (.user t0 .close) →
        connectionLive a (tr0.take i) reopened = true →
        (phase a (proj (tr0.take i)) = .start ∨ phase a (proj (tr0.take i)) = .synSent) →
        i + 1 < tr0.length ∧ (0 < queued a (tr0.take i) → i + 2 < tr0.length)) ∧
      (∀ i t0, tr0[i]? = some (.timerExpired t0) →
        userTimeoutExpiredAt a (tr0.take i) t0 = true → i + 2 < tr0.length) ∧
      (∀ i t0, i + 1 = tr0.length → tr0[i]? = some (.wire (.closed t0 .timeout)) →
        userTimeoutExpiredAt a (tr0.take i) t0 = true → False) := fun rs0 hrs0 =>
    burst_tail_obligations (head := Entry.received x m) (rs := rs0) hnp hrs0
      (fun x0 m0 h => by obtain ⟨rfl, rfl⟩ := Entry.received.inj h; exact hne_rst)
      (fun _ _ h => by cases h) (fun _ _ h => by cases h)
      (fun _ _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
  -- Step 2: optional `.rtt x.t r`
  set tr2 := tr1 ++ optEntry optRtt (Entry.rtt x.t)
  have htr2 : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr2 reopened := by
    cases hr_opt : optRtt with
    | none =>
      have : tr2 = tr1 := by simp [tr2, hr_opt]
      rw [this]; exact htr1
    | some r =>
      have htr2_eq : tr2 = tr1 ++ [Entry.rtt x.t r] := by simp [tr2, hr_opt]
      rw [htr2_eq]
      exact proc_rx_rtt_trace_ok htr1 hnp hact htime (hrtt_ok r hr_opt)
  have hproj2 : proj tr2 = proj tr ++ [Event.received x] := by
    cases hr_opt : optRtt with
    | none => simp [tr2, hr_opt, hproj1]
    | some r =>
      have : tr2 = tr1 ++ [Entry.rtt x.t r] := by simp [tr2, hr_opt]
      rw [this, proj_snoc_none tr1 _ rfl, hproj1]
  have htime2 : ∀ y ∈ tr2, y.time ≤ x.t := by
    refine time_le_append_const htime1 ?_
    intro y hy
    cases hr_opt : optRtt with
    | none => simp [hr_opt] at hy
    | some r => simp [hr_opt] at hy; subst hy; rfl
  -- Step 3: optional `.report x.t (.urgent n)`
  set tr3 := tr2 ++ optEntry optUrg (fun n => Entry.report x.t (.urgent n))
  have htr3 : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr3 reopened := by
    cases hu_opt : optUrg with
    | none =>
      have : tr3 = tr2 := by simp [tr3, hu_opt]
      rw [this]; exact htr2
    | some n =>
      have htr3_eq : tr3 = tr2 ++ [Entry.report x.t (.urgent n)] := by simp [tr3, hu_opt]
      rw [htr3_eq]
      have htr2_eq : tr2 = tr ++ Entry.received x m :: optEntry optRtt (Entry.rtt x.t) := by
        simp [tr2, tr1]
      have hreact2 : ∀ e : Entry Message, e ∈ optEntry optRtt (Entry.rtt x.t) → e.isReaction = true := by
        intro e he
        cases hr_opt : optRtt with
        | none => simp [hr_opt] at he
        | some r => simp [hr_opt] at he; subst he; rfl
      have htail2 := htail_of (optEntry optRtt (Entry.rtt x.t)) hreact2
      rw [← htr2_eq] at htail2
      refine endpointTraceUntimed_snoc_nonWireReact (e := Entry.report x.t (.urgent n))
        (Or.inr (Or.inr ⟨x.t, .urgent n, rfl⟩)) htr2 (by simpa [Entry.time] using htime2)
        (fun i hi => ⟨fun x0 m0 h hr => False.elim ((htail2.1 i hi).1 x0 m0 h hr),
                      fun t0 c0 h hc => False.elim ((htail2.1 i hi).2 t0 c0 h hc)⟩)
        (fun i t0 ic hi h h1 h2 h3 => False.elim (htail2.2.1 i t0 ic hi h h1 h2 h3))
        htail2.2.2.1 htail2.2.2.2.1 htail2.2.2.2.2.1
        (fun i t0 hi h hexp => False.elim (htail2.2.2.2.2.2 i t0 hi h hexp))
        (fun _ _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ _ _ _ h => by cases h)
        (fun t0 r0 hr0 => by
          obtain ⟨rfl, rfl⟩ := Entry.report.inj hr0
          obtain ⟨hest, hfin, uOff, hu, hlt_u, hup, hn⟩ := hurg_ok n hu_opt
          refine ⟨tr.length, x, m, by rw [htr2_eq]; simp, ?_, by rw [htr2_eq]; simp, hact, ?_⟩
          · have hcat : tr2 ++ [Entry.report x.t (.urgent n)] =
                tr ++ Entry.received x m :: (optEntry optRtt (Entry.rtt x.t) ++ [.report x.t (.urgent n)]) := by
              rw [htr2_eq]; simp [List.append_assoc]
            rw [hcat, reactionEnd_append_head_all_react]
            · rw [htr2_eq]; simp
            · intro e he
              rcases List.mem_append.mp he with he | he
              · exact hreact2 e he
              · simp at he; subst he; rfl
          · rw [htr2_eq, take_append_head_react]
            exact ⟨hest, hfin, uOff, hu, hlt_u, hup, hn⟩)
  have hproj3 : proj tr3 = proj tr ++ [Event.received x] := by
    cases hu_opt : optUrg with
    | none => simp [tr3, hu_opt, hproj2]
    | some n =>
      have : tr3 = tr2 ++ [Entry.report x.t (.urgent n)] := by simp [tr3, hu_opt]
      rw [this, proj_snoc_none tr2 _ rfl, hproj2]
  have htime3 : ∀ y ∈ tr3, y.time ≤ x.t := by
    refine time_le_append_const htime2 ?_
    intro y hy
    cases hu_opt : optUrg with
    | none => simp [hu_opt] at hy
    | some n => simp [hu_opt] at hy; subst hy; rfl
  have htr3_eq : tr3 = tr ++ Entry.received x m ::
      (optEntry optRtt (Entry.rtt x.t) ++ optEntry optUrg (fun n => Entry.report x.t (.urgent n))) := by
    simp [tr3, tr2, tr1, List.append_assoc]
  have hreact3 : ∀ e : Entry Message, e ∈ (optEntry optRtt (Entry.rtt x.t) ++
      optEntry optUrg (fun n => Entry.report x.t (.urgent n))) → e.isReaction = true := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · cases hr_opt : optRtt with
      | none => simp [hr_opt] at he
      | some r => simp [hr_opt] at he; subst he; rfl
    · cases hu_opt : optUrg with
      | none => simp [hu_opt] at he
      | some n => simp [hu_opt] at he; subst he; rfl
  -- Step 4: optional `.congestion x.t c`
  set tr4 := tr3 ++ optEntry optCong (Entry.congestion x.t)
  have htr4 : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr4 reopened := by
    cases hc_opt : optCong with
    | none =>
      have : tr4 = tr3 := by simp [tr4, hc_opt]
      rw [this]; exact htr3
    | some c =>
      have htr4_eq : tr4 = tr3 ++ [Entry.congestion x.t c] := by simp [tr4, hc_opt]
      rw [htr4_eq]
      have htail3 := htail_of _ hreact3
      rw [← htr3_eq] at htail3
      obtain ⟨hrecord, hca, hlrec4, hlrec5⟩ := hcong_ok c hc_opt
      rw [← htr3_eq] at hrecord hca hlrec4 hlrec5
      refine endpointTraceUntimed_snoc_nonWireReact (e := Entry.congestion x.t c)
        (Or.inr (Or.inl ⟨x.t, c, rfl⟩)) htr3 (by simpa [Entry.time] using htime3)
        (fun i hi => ⟨fun x0 m0 h hr => False.elim ((htail3.1 i hi).1 x0 m0 h hr),
                      fun t0 c0 h hc => False.elim ((htail3.1 i hi).2 t0 c0 h hc)⟩)
        (fun i t0 ic hi h h1 h2 h3 => False.elim (htail3.2.1 i t0 ic hi h h1 h2 h3))
        htail3.2.2.1 htail3.2.2.2.1 htail3.2.2.2.2.1
        (fun i t0 hi h hexp => False.elim (htail3.2.2.2.2.2 i t0 hi h hexp))
        (fun _ _ h => by cases h)
        (fun t0 c0 hc0 => by
          obtain ⟨rfl, rfl⟩ := Entry.congestion.inj hc0
          exact hrecord)
        (fun t0 c0 hc0 => by obtain ⟨rfl, rfl⟩ := Entry.congestion.inj hc0; exact hca)
        (fun t0 c0 hc0 => by obtain ⟨rfl, rfl⟩ := Entry.congestion.inj hc0; exact hlrec4)
        (fun t0 c0 hc0 => by obtain ⟨rfl, rfl⟩ := Entry.congestion.inj hc0; exact hlrec5)
        (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h)
  have hproj4 : proj tr4 = proj tr ++ [Event.received x] := by
    cases hc_opt : optCong with
    | none => simp [tr4, hc_opt, hproj3]
    | some c =>
      have : tr4 = tr3 ++ [Entry.congestion x.t c] := by simp [tr4, hc_opt]
      rw [this, proj_snoc_none tr3 _ rfl, hproj3]
  have htime4 : ∀ y ∈ tr4, y.time ≤ x.t := by
    refine time_le_append_const htime3 ?_
    intro y hy
    cases hc_opt : optCong with
    | none => simp [hc_opt] at hy
    | some c => simp [hc_opt] at hy; subst hy; rfl
  have htr4_eq : tr4 = tr ++ Entry.received x m ::
      (optEntry optRtt (Entry.rtt x.t) ++
       optEntry optUrg (fun n => Entry.report x.t (.urgent n)) ++
       optEntry optCong (Entry.congestion x.t)) := by
    simp [tr4, htr3_eq, List.append_assoc]
  have hreact4 : ∀ e : Entry Message, e ∈ (optEntry optRtt (Entry.rtt x.t) ++
      optEntry optUrg (fun n => Entry.report x.t (.urgent n)) ++
      optEntry optCong (Entry.congestion x.t)) → e.isReaction = true := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact hreact3 e he
    · cases hc_opt : optCong with
      | none => simp [hc_opt] at he
      | some c => simp [hc_opt] at he; subst he; rfl
  -- Step 5: optional `.wire (.cwndReduced x.t)`
  set tr5 := tr4 ++ optCwnd emitCwndRed x.t
  have htr5 : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr5 reopened := by
    cases hcw_b : emitCwndRed with
    | false =>
      have : tr5 = tr4 := by simp [tr5, hcw_b]
      rw [this]; exact htr4
    | true =>
      have htr5_eq : tr5 = tr4 ++ [Entry.wire (.cwndReduced x.t)] := by simp [tr5, hcw_b]
      rw [htr5_eq]
      have htail4 := htail_of _ hreact4
      rw [← htr4_eq] at htail4
      obtain ⟨hend1, hrst1, hab1, hla1, hwhy⟩ := hcwnd_ok hcw_b
      refine endpointTraceUntimed_snoc_cwndReduced htr4 htime4 (proj_time_le_of_all htime4)
        (by
          rw [hproj4]
          exact eventOk_cwndReduced_of_rx hValid' hend1 hrst1 hab1
            hla1)
        htail4.1 htail4.2.1 htail4.2.2.1 htail4.2.2.2.1 htail4.2.2.2.2.1 htail4.2.2.2.2.2 ?_
      rcases hwhy with ⟨c, pc, hc_opt, hpc, hcw_lt, hndef⟩ | ⟨hece, hecn, hred⟩
      · have htr4_c : tr4 = tr3 ++ [Entry.congestion x.t c] := by simp [tr4, hc_opt]
        refine ⟨tr3.length, by rw [htr4_c]; simp, fun k hk1 hk2 => by rw [htr4_c] at hk2; simp at hk2; omega,
          Or.inl ⟨x.t, c, pc, by rw [htr4_c]; simp, ?_, hcw_lt, ?_⟩⟩
        · rw [htr4_c, take_snoc_of_le (Nat.le_refl _), List.take_length]
          have hcn1 : congestionNow tr1 = congestionNow tr := by
            unfold congestionNow; simp [tr1]
          have hcn2 : congestionNow tr2 = congestionNow tr := by
            cases hr_opt : optRtt with
            | none => simp [tr2, hr_opt, hcn1]
            | some r =>
              have : tr2 = tr1 ++ [Entry.rtt x.t r] := by simp [tr2, hr_opt]
              rw [this]
              have hstep : congestionNow (tr1 ++ [Entry.rtt x.t r]) = congestionNow tr1 := by
                unfold congestionNow; simp
              rw [hstep, hcn1]
          have hcn3 : congestionNow tr3 = congestionNow tr := by
            cases hu_opt : optUrg with
            | none => simp [tr3, hu_opt, hcn2]
            | some n =>
              have : tr3 = tr2 ++ [Entry.report x.t (.urgent n)] := by simp [tr3, hu_opt]
              rw [this]
              have hstep : congestionNow (tr2 ++ [Entry.report x.t (.urgent n)]) = congestionNow tr2 := by
                unfold congestionNow; simp
              rw [hstep, hcn2]
          rw [hcn3, hpc]
        · rw [htr4_c, take_snoc_of_le (Nat.le_refl _), List.take_length, htr3_eq]
          exact hndef
      · refine ⟨tr.length, by rw [htr4_eq]; simp, ?_, Or.inr (Or.inr (Or.inr ⟨x, m, by rw [htr4_eq]; simp,
          hact, hece, by rw [htr4_eq, take_append_head_react]; exact hecn,
          by rw [htr4_eq, take_append_head_react]; exact hred⟩))⟩
        intro k hk1 hk2 t' hk
        rw [htr4_eq] at hk2 hk
        have hlt_rs : k - (tr.length + 1) <
            ((optEntry optRtt (Entry.rtt x.t) ++
              optEntry optUrg (fun n => Entry.report x.t (.urgent n)) ++
              optEntry optCong (Entry.congestion x.t)) : List (Entry Message)).length := by
          simp at hk2 ⊢; omega
        rw [List.getElem?_append_right (by omega)] at hk
        have hsub : k - tr.length = (k - (tr.length + 1)) + 1 := by omega
        rw [hsub, List.getElem?_cons_succ] at hk
        have hmem := List.mem_of_getElem? hk
        rcases List.mem_append.mp hmem with hmem | hmem
        · rcases List.mem_append.mp hmem with hmem | hmem
          · cases hr_opt : optRtt with
            | none => simp [hr_opt] at hmem
            | some r => simp [hr_opt] at hmem
          · cases hu_opt : optUrg with
            | none => simp [hu_opt] at hmem
            | some n => simp [hu_opt] at hmem
        · cases hc_opt : optCong with
          | none => simp [hc_opt] at hmem
          | some c => simp [hc_opt] at hmem
  -- Final `NoPendingEndpointObligations`
  have htr5_eq : tr ++ Entry.received x m ::
      (optEntry optRtt (Entry.rtt x.t) ++
       optEntry optUrg (fun n => Entry.report x.t (.urgent n)) ++
       optEntry optCong (Entry.congestion x.t) ++
       optCwnd emitCwndRed x.t) = tr5 := by
    simp [tr5, htr4_eq, List.append_assoc]
  refine ⟨by rw [htr5_eq]; exact htr5, ?_⟩
  refine noPendingEndpointObligations_snoc_process_react hact ?_ hnp ?_ ?_ ?_
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hreact4 e he
    · cases hcw_b : emitCwndRed with
      | false => simp [hcw_b] at he
      | true => simp [hcw_b] at he; subst he; rfl
  · dsimp only
    intro hest hfin uOff hu hlt_u hup
    obtain ⟨n, hu_opt, hn⟩ := hurg_new hest hfin uOff hu hlt_u hup
    refine ⟨(optEntry optRtt (Entry.rtt x.t)).length, x.t, n, by simp [hu_opt]; omega, ?_, hn⟩
    rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    simp [hu_opt]
  · intro hrep
    obtain ⟨c, hc_opt, hcw_le⟩ := hrep_new hrep
    refine ⟨(optEntry optRtt (Entry.rtt x.t) ++
        optEntry optUrg (fun n => Entry.report x.t (.urgent n))).length,
      x.t, c, by simp [hc_opt]; omega, ?_, hcw_le⟩
    rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    simp [hc_opt]
  · intro i s n hilt hi hss hso hocc sampling
    rcases hrtt_new i s n hilt hi hss hso hocc sampling with hold | ⟨r, hr_opt⟩
    · exact Or.inl hold
    · refine Or.inr ⟨0, x.t, r, by simp [hr_opt], ?_⟩
      simp [hr_opt]

#print axioms loss_detected_burst_ok
#print axioms proc_rx_rtt_trace_ok
#print axioms proc_rx_react_burst_ok

end TcpLayerTopDataProcBurst
