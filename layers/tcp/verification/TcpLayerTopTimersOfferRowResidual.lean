import TcpLayerTopTimersPrepareCompose
import TcpLayerTopTimersRetransmit
import TcpLayerTopTimersRowEmitInputs

/-! # Offer-Row Residual Analysis and Minimal Gap

Analyses the four clauses of `TcpLayerTopTimersOfferRowInputs.OfferRowResidual`
against `RowsInv` / `RowMatchesInc` / `NotBeforeInv` / `DueInv` / `RecordsInv`
and native Rust behaviour:

1. **Provable sub-clauses (`Discharges`):**
   * `seat_reduced_le_max` and `seat_reduced_lt_iss_of_not_reduced`:
     `RowMatchesInc.ecn_sync` gives `row.ecn.reduced_until.val ≤ row.send.max.val`
     and `row.ecn.reduced_until.val < row.send.iss.val` whenever
     `reducedThisWindow inc.agreed (entries inc.log) = false` and
     `row.send.max = row.send.iss`.
   * `seat_urgent_acked_of_rowsInv`, `seat_urgent_off_le_send_buffer`, and
     `seat_urgent_limit_of_buf_bound`: for any slot's matched incarnation `inc`
     with `row.send.max = row.send.iss`, `ourSyns inc.proto = []` (vacuously
     discharging `ourSyns inc.proto ≠ [] → ackedStreamOffset < off`),
     `off ≤ written (entries inc.log) = row.send_buffer.len.val`, and hence
     `seq.LIMIT.val + off ≤ U64.max` whenever
     `row.send_buffer.len.val ≤ U64.max - seq.LIMIT.val`.
   * `denied_syn_next_of_iss_lt_una` and `denied_syn_next_of_post_syn_state`:
     whenever `HasFourTuple row.state` and `row.send.iss.val < row.send.una.val`
     (including every state outside `{Closed, Listen, SynSent, SynReceived,
     FinWait1, Closing}` by `RowsInv.syn_una_iss_sync`), `RowsInv.slot_wf` gives
     `row.send.next ≠ row.send.iss`.

2. **Minimal gap & composition (`OfferRowGap`, `prepareStep_of_offerGap_plus`,
   `tcp_meets_rfc_plus_of_offerGap`):**
   Shrinks `OfferRowResidual` by factoring out every discharged sub-clause and
   isolating the quantifier over unmatched incarnations in `seat_urgent`.

3. **Formal obstructions and native counterexamples (`Obstructions`,
   `NativeCounterexamples`):**
   * `rto_gap_obstructed_of_owes` and `rto_gap_obstructed_of_not_four`:
     invariant-preserving single-slot perturbations of `RowsInvPlus` +
     `NotBeforeInv` + `DueInv` that falsify `OfferRowResidual.rto_gap`.
   * `seat_reduced_obstructed_of_inv`: invariant-preserving single-slot
     perturbation setting `ecn.reduced_until := seq.CYCLE` when
     `seq.CYCLE.val < row.send.iss.val`, falsifying `OfferRowResidual.seat_reduced`.
   * `seat_urgent_zero_native_counterexample`: native `SEND` of `0` bytes with
     `urgent = true` on `SynSent` (`urgentEndOffset = some 0`,
     `urgent_active = false`), falsifying `0 < off` in `seat_urgent`.
   * `denied_syn_next_synRecv_native_counterexample`: native
     `output.Conn.retransmit_timeout` on a `SynReceived` row with `una = iss`
     and `R1 < retransmissions` before `r2_syn_ms`, leaving `send.next = send.iss`
     and falsifying `OfferRowResidual.denied_syn_next`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads SynSentFresh PeerSynIrs OurSynIss)
open TcpLayerTopRowsInvPlus
open TcpLayerTopTimersChosen (effNow)
open TcpLayerTopTimersOfferRowInputs (OfferRowResidual)
open TcpLayerTopTimersPrepareCompose (prepareStep_of_plus_inputs send_written_urgent_zero_inactive)
open TcpLayerTopTimersTickRto (retransmit_timeout_spec rtoExpiryCount rtoExpiryCount_of_eligible
  clearLimitedTransmit)

set_option autoImplicit false

namespace TcpLayerTopTimersOfferRowResidual

private theorem u64_max_eq : U64.max = 2 ^ 64 - 1 := by
  rw [U64.max_def]
  simp [U64.numBits, UScalarTy.numBits]

private theorem u8_max_val_eq : UScalar.max UScalarTy.U8 = 255 := by
  rw [UScalar.max_def]
  simp [UScalarTy.numBits]

section Discharges

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

private theorem synOrRecv_hasFourTuple {st : conn.State}
    (h : st = .SynSent ∨ st = .SynReceived) : HasFourTuple st := by
  rcases h with rfl | rfl <;> trivial

private theorem matched_of_rowsInv
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (hrows : RowsInv mem laws config key s cs l) {i : Usize} {row : conn.Conn Bf Rn}
    (hslot : SlotSome mem s i row) (hfour : HasFourTuple row.state) :
    ∃ inc, (cs (slotRecordId i row)).getLast? = some inc ∧
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    inc, hlast, hmatch, _⟩ := (hrows.slot_wf i row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hfour
  exact ⟨inc, hlast, hmatch⟩

/-- Unconditional ECN bound from `RowMatchesInc.ecn_sync`:
`row.ecn.reduced_until.val ≤ row.send.max.val`. -/
theorem seat_reduced_le_max
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (hrows : RowsInv mem laws config key s cs l) {i : Usize} {row : conn.Conn Bf Rn}
    (hslot : SlotSome mem s i row) (hfour : HasFourTuple row.state) :
    row.ecn.reduced_until.val ≤ row.send.max.val := by
  obtain ⟨_, _, hmatch⟩ := matched_of_rowsInv mem hrows hslot hfour
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hle⟩ := hmatch.ecn_sync hfour
  exact hle

/-- When `row.send.max = row.send.iss` and no congestion reduction has been
recorded in the current window (`reducedThisWindow inc.agreed (entries inc.log) = false`),
`row.ecn.reduced_until.val < row.send.iss.val`. -/
theorem seat_reduced_lt_iss_of_not_reduced
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (hrows : RowsInv mem laws config key s cs l) {i : Usize} {row : conn.Conn Bf Rn}
    (hslot : SlotSome mem s i row) (hfour : HasFourTuple row.state)
    (hmax : row.send.max = row.send.iss) {inc : Inc Msg}
    (hlast : (cs (slotRecordId i row)).getLast? = some inc)
    (hnotRed : reducedThisWindow inc.agreed (entries inc.log) = false) :
    row.ecn.reduced_until.val < row.send.iss.val := by
  obtain ⟨inc', hlast', hmatch⟩ := matched_of_rowsInv mem hrows hslot hfour
  rw [hlast] at hlast'
  cases hlast'
  obtain ⟨_, _, _, _, _, _, hredWin, _, _, _, _⟩ := hmatch.ecn_sync hfour
  have hnotLe : ¬ (row.send.max.val ≤ row.ecn.reduced_until.val) := by
    intro hle
    have ht := hredWin (Or.inr hle)
    rw [hnotRed] at ht
    cases ht
  have hmiss := congrArg UScalar.val hmax
  omega

/-- For any active four-tuple slot whose initial SYN is still unsent
(`row.send.max = row.send.iss`), the matched incarnation has sent no SYN
(`ourSyns inc.proto = []`), discharging the `ackedStreamOffset` branch of
`OfferRowResidual.seat_urgent` on the matched incarnation. -/
theorem seat_urgent_acked_of_rowsInv
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (hrows : RowsInv mem laws config key s cs l) {i : Usize} {row : conn.Conn Bf Rn}
    (hslot : SlotSome mem s i row) (hfour : HasFourTuple row.state)
    (hmax : row.send.max = row.send.iss) {inc : Inc Msg}
    (hlast : (cs (slotRecordId i row)).getLast? = some inc) (off : Nat) :
    ourSyns inc.proto = [] ∧
    (ourSyns inc.proto ≠ [] → ackedStreamOffset inc.agreed inc.proto < off) := by
  obtain ⟨inc', hlast', hmatch⟩ := matched_of_rowsInv mem hrows hslot hfour
  rw [hlast] at hlast'
  cases hlast'
  have hnil := hmatch.unsent_syn_no_syns hfour (congrArg UScalar.val hmax)
  exact ⟨hnil, fun hne => (hne hnil).elim⟩

private def sendUrgLen (e : Entry Msg) : Nat :=
  match e with
  | .user _ (.send d true _) => d.length
  | _ => 0

private theorem prefixesAux_split {α : Type} (acc xs : List α)
    (pe : List α × α) (hmem : pe ∈ prefixesAux acc xs) :
    ∃ suf, acc ++ xs = pe.1 ++ pe.2 :: suf := by
  induction xs generalizing acc with
  | nil => simp [prefixesAux] at hmem
  | cons x rest ih =>
    simp only [prefixesAux, List.mem_cons] at hmem
    rcases hmem with rfl | hrest
    · exact ⟨rest, by simp⟩
    · obtain ⟨suf, hsuf⟩ := ih (acc ++ [x]) hrest
      exact ⟨suf, by simpa [List.append_assoc] using hsuf⟩

private theorem sendStream_prefix_le (tr pre : List (Entry Msg)) (e : Entry Msg)
    (suf : List (Entry Msg)) (hsplit : tr = pre ++ e :: suf) :
    written pre + sendUrgLen e ≤ written tr := by
  have heq : tr = (pre ++ [e]) ++ suf := by rw [hsplit]; simp
  unfold written sendStream
  conv_rhs => rw [heq]
  simp only [List.filterMap_append, List.flatten_append, List.length_append]
  cases e with
  | user u c =>
    cases c with
    | send d urg r =>
      cases urg
      · simp [sendUrgLen]
        omega
      · simp [sendUrgLen]
    | _ => simp [sendUrgLen]
  | _ => simp [sendUrgLen]

private theorem foldl_opt_le {α : Type} (step : Option Nat → α → Option Nat)
    (bound : Nat) (xs : List α) (acc : Option Nat)
    (hstep : ∀ x ∈ xs, ∀ acc, (∀ a, acc = some a → a ≤ bound) →
      ∀ b, step acc x = some b → b ≤ bound)
    (hacc : ∀ a, acc = some a → a ≤ bound)
    (b : Nat) (hb : xs.foldl step acc = some b) : b ≤ bound := by
  induction xs generalizing acc with
  | nil => exact hacc b hb
  | cons x rest ih =>
    simp only [List.foldl_cons] at hb
    exact ih (step acc x) (fun q hq => hstep q (List.mem_cons_of_mem _ hq))
      (hstep x List.mem_cons_self acc hacc) hb

/-- Any `urgentEndOffset tr = some off` satisfies `off ≤ written tr`. -/
theorem urgentEndOffset_le_written (tr : List (Entry Msg)) (off : Nat)
    (hurg : urgentEndOffset tr = some off) : off ≤ written tr := by
  unfold urgentEndOffset prefixes at hurg
  refine foldl_opt_le _ (written tr) (prefixesAux [] tr) none
    (fun pe hpe acc hacc b hb => ?_) (fun _ ha => by cases ha) off hurg
  obtain ⟨suf, hsuf⟩ := prefixesAux_split [] tr pe hpe
  have hle := sendStream_prefix_le tr pe.1 pe.2 suf hsuf
  cases he : pe.2 with
  | user u c =>
    cases c with
    | send d urg r =>
      cases urg with
      | true =>
        simp only [he] at hb
        cases hb
        simpa [sendUrgLen, he] using hle
      | false =>
        simp only [he] at hb
        exact hacc b hb
    | _ =>
      simp only [he] at hb
      exact hacc b hb
  | _ =>
    simp only [he] at hb
    exact hacc b hb

/-- Before the initial SYN is sent (`row.send.max = row.send.iss`), every
`urgentEndOffset` of the matched incarnation satisfies
`off ≤ row.send_buffer.len.val`. -/
theorem seat_urgent_off_le_send_buffer
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (hrows : RowsInv mem laws config key s cs l) {i : Usize} {row : conn.Conn Bf Rn}
    (hslot : SlotSome mem s i row) (hfour : HasFourTuple row.state)
    (hmax : row.send.max = row.send.iss) {inc : Inc Msg}
    (hlast : (cs (slotRecordId i row)).getLast? = some inc)
    {off : Nat} (hurg : urgentEndOffset (entries inc.log) = some off) :
    off ≤ row.send_buffer.len.val := by
  obtain ⟨inc', hlast', hmatch⟩ := matched_of_rowsInv mem hrows hslot hfour
  rw [hlast] at hlast'
  cases hlast'
  obtain ⟨_, hiss_una, huna_next, hnext_max, -⟩ :=
    (hrows.slot_wf i row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hfour
  have hmax_val : row.send.max.val = row.send.iss.val := congrArg UScalar.val hmax
  have huna_val : row.send.una.val = row.send.iss.val := by omega
  have htext : textStart row = row.send.iss.val + 1 := by
    unfold textStart
    rw [huna_val]
    omega
  obtain ⟨hlen, _⟩ := hmatch.send_buf_bytes hfour
  have hwritten : written (entries inc.log) = row.send_buffer.len.val := by
    unfold written
    rw [hlen, htext, Nat.sub_self, Nat.zero_sub, Nat.zero_add]
  exact (urgentEndOffset_le_written (entries inc.log) off hurg).trans_eq hwritten

/-- Whenever `row.send_buffer.len.val ≤ U64.max - seq.LIMIT.val`, `seq.LIMIT.val + off ≤ U64.max`
for the matched incarnation's `urgentEndOffset`. -/
theorem seat_urgent_limit_of_buf_bound
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (hrows : RowsInv mem laws config key s cs l) {i : Usize} {row : conn.Conn Bf Rn}
    (hslot : SlotSome mem s i row) (hfour : HasFourTuple row.state)
    (hmax : row.send.max = row.send.iss) {inc : Inc Msg}
    (hlast : (cs (slotRecordId i row)).getLast? = some inc)
    {off : Nat} (hurg : urgentEndOffset (entries inc.log) = some off)
    (hbuf : row.send_buffer.len.val ≤ U64.max - seq.LIMIT.val) :
    seq.LIMIT.val + off ≤ U64.max := by
  have hoff := seat_urgent_off_le_send_buffer mem hrows hslot hfour hmax hlast hurg
  have hb : seq.LIMIT.val < 2 ^ 64 := by simpa using seq.LIMIT.hBounds
  have hu : U64.max = 2 ^ 64 - 1 := u64_max_eq
  omega

/-- Whenever `HasFourTuple row.state` and `row.send.iss.val < row.send.una.val`,
`RowsInv.slot_wf` forces `row.send.next ≠ row.send.iss`. -/
theorem denied_syn_next_of_iss_lt_una
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (hrows : RowsInv mem laws config key s cs l) {i : Usize} {row : conn.Conn Bf Rn}
    (hslot : SlotSome mem s i row) (hfour : HasFourTuple row.state)
    (hlt : row.send.iss.val < row.send.una.val) :
    row.send.next ≠ row.send.iss := by
  obtain ⟨_, _, huna_next, -⟩ :=
    (hrows.slot_wf i row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hfour
  intro heq
  have hnv := congrArg UScalar.val heq
  omega

/-- For every post-SYN synchronized/closing-passive state
(`HasFourTuple row.state` and `row.state ∉ {.SynSent, .SynReceived, .FinWait1, .Closing}`),
`RowsInv.syn_una_iss_sync` and `RowsInv.slot_wf` force `row.send.next ≠ row.send.iss`. -/
theorem denied_syn_next_of_post_syn_state
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (hrows : RowsInv mem laws config key s cs l) {i : Usize} {row : conn.Conn Bf Rn}
    (hslot : SlotSome mem s i row) (hfour : HasFourTuple row.state)
    (hnotSyn : row.state ≠ .SynSent) (hnotRecv : row.state ≠ .SynReceived)
    (hnotFw1 : row.state ≠ .FinWait1) (hnotCls : row.state ≠ .Closing) :
    row.send.next ≠ row.send.iss := by
  obtain ⟨_, hiss_una, _⟩ :=
    (hrows.slot_wf i row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hfour
  have hne : row.send.una ≠ row.send.iss := by
    intro heq
    rcases (hrows.syn_una_iss_sync i row hslot hfour).2 heq with h | h | h | h
    · exact hnotSyn h
    · exact hnotRecv h
    · exact hnotFw1 h
    · exact hnotCls h
  have hlt : row.send.iss.val < row.send.una.val := by
    have hneq : row.send.una.val ≠ row.send.iss.val := fun hv => hne (UScalar.eq_of_val_eq hv)
    omega
  exact denied_syn_next_of_iss_lt_una mem hrows hslot hfour hlt

end Discharges

section MinimalGap

/-- Strictly reduced residual isolating only what `RowsInv` + `NotBeforeInv` +
`DueInv` + `RowMatchesInc` leave open in `OfferRowResidual`:
1. `rto_gap`: flight-timer arming on four-tuple rows when `row.owes = true`.
2. `seat_reduced`: `row.ecn.reduced_until.val < seq.CYCLE.val` only when
   `seq.CYCLE.val < row.send.iss.val` or `reducedThisWindow = true`.
3. `denied_syn_next`: restricted to `¬ HasFourTuple row.state` or
   `row.send.una = row.send.iss` in `{.SynReceived, .FinWait1, .Closing}`
   (all post-SYN states and `iss < una` rows are discharged).
Both `seat_urgent_matched` and `seat_urgent_unmatched` are completely discharged
by the active-guarded `RowMatchesInc.urgent_sync` and `RingWf` in `RowsInv.slot_wf`. -/
structure OfferRowGap {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc? : Option (Inc Msg))
    (clk : U64) : Prop where
  rto_gap : HasFourTuple row.state → row.owes = true →
    row.ecn.timer_hold = false → row.send.una.val < row.send.max.val →
    (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∨
    row.timers.retransmit ≠ seq.FAR ∨ seq.FAR.val ≤ clk.val + max 1000 row.rtt.rto.val
  seat_reduced : row.isn = .Due → (row.state = .SynSent ∨ row.state = .SynReceived) →
    row.send.max = row.send.iss →
    ∀ matched, inc? = some matched →
      (seq.CYCLE.val < row.send.iss.val ∨ reducedThisWindow matched.agreed (entries matched.log) = true) →
      row.ecn.reduced_until.val < seq.CYCLE.val
  denied_syn_next : (row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 →
    row.send.una.val < row.send.max.val →
    (¬ HasFourTuple row.state ∨
      (row.send.una = row.send.iss ∧
        (row.state = .SynReceived ∨ row.state = .FinWait1 ∨ row.state = .Closing))) →
    ¬ (row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64 ∧ row.probe_answered = .Yes) →
    conn.R1_RETRANSMISSIONS.val < row.retrans.retransmissions.val →
    row.state ≠ .SynSent →
    row.send.next ≠ row.send.iss

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Derive `OfferRowResidual row clk` from `RowsInv`, `SlotSome`, and the
strictly smaller `OfferRowGap`. -/
theorem offerRowResidual_of_gap
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (hrows : RowsInv mem laws config key s cs l)
    {i : Usize} {row : conn.Conn Bf Rn} (hslot : SlotSome mem s i row) {clk : U64}
    (hgap : OfferRowGap row ((cs (slotRecordId i row)).getLast?) clk) :
    OfferRowResidual row clk where
  rto_gap := hgap.rto_gap
  seat_reduced := fun hisn hst hmax => by
    have hfour : HasFourTuple row.state := synOrRecv_hasFourTuple hst
    obtain ⟨matched, hlast, _⟩ := matched_of_rowsInv mem hrows hslot hfour
    obtain ⟨hcyc_le, -⟩ := (hrows.slot_wf i row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hfour
    by_cases hcond : seq.CYCLE.val < row.send.iss.val ∨
        reducedThisWindow matched.agreed (entries matched.log) = true
    · exact hgap.seat_reduced hisn hst hmax matched hlast hcond
    · have hnotCyc : ¬ seq.CYCLE.val < row.send.iss.val := fun hc => hcond (Or.inl hc)
      have hnotRed : reducedThisWindow matched.agreed (entries matched.log) = false :=
        Bool.eq_false_iff.mpr fun hr => hcond (Or.inr hr)
      have hlt := seat_reduced_lt_iss_of_not_reduced mem hrows hslot hfour hmax hlast hnotRed
      omega
  denied_syn_next := fun hdef huna hnotZwp hr1 hnotSyn => by
    by_cases hfour : HasFourTuple row.state
    · by_cases hiss_eq : row.send.una = row.send.iss
      · rcases (hrows.syn_una_iss_sync i row hslot hfour).2 hiss_eq with
            hsyn | hrecv | hfw1 | hcls
        · exact absurd hsyn hnotSyn
        · exact hgap.denied_syn_next hdef huna
            (Or.inr ⟨hiss_eq, Or.inl hrecv⟩) hnotZwp hr1 hnotSyn
        · exact hgap.denied_syn_next hdef huna
            (Or.inr ⟨hiss_eq, Or.inr (Or.inl hfw1)⟩) hnotZwp hr1 hnotSyn
        · exact hgap.denied_syn_next hdef huna
            (Or.inr ⟨hiss_eq, Or.inr (Or.inr hcls)⟩) hnotZwp hr1 hnotSyn
      · obtain ⟨_, hiss_le_una, -⟩ :=
          (hrows.slot_wf i row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hfour
        have hlt : row.send.iss.val < row.send.una.val := by
          have hne : row.send.una.val ≠ row.send.iss.val := fun hv => hiss_eq (UScalar.eq_of_val_eq hv)
          omega
        exact denied_syn_next_of_iss_lt_una mem hrows hslot hfour hlt
    · exact hgap.denied_syn_next hdef huna (Or.inl hfour) hnotZwp hr1 hnotSyn

/-- Drop-in `PrepareStep` composer substituting `OfferRowGap` for
`OfferRowResidual` in `TcpLayerTopTimersPrepareCompose.prepareStep_of_plus_inputs`. -/
theorem prepareStep_of_offerGap_plus
    (plusRecords : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l →
      RecordsInv laws s cs)
    (tickResidual : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      SlotSome mem s i row →
      TcpLayerTopTimersTickRecordInputs.TickRecordResidual laws cs i row (effNow s now))
    (tickDeferred : TcpLayerTopTimersTickRtoOk.TickDeferredReceipt laws config key)
    (idleRestart : TcpLayerTopTimersOfferRow.IdleRestartReceipt mem laws config key)
    (offerGap : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l →
      SlotSome mem s i row →
      OfferRowGap row ((cs (slotRecordId i row)).getLast?) (effNow s now))
    (rowEmitInputs : TcpLayerTopTimersRowEmit.RowEmitInputs mem laws config key)
    (timerRowUnsent : ∀ {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
      (at_ : Usize),
      let m := tcpTakes mem
      let r := tcpHostForm config.receive_bytes key
      TcpTopRel mem laws config key s l h →
      m.LayerInst.prepare s now = ok (some hd, s') →
      s'.prepared = .Row at_ →
      TcpTopRel mem laws config key s' (l ++ es) h →
      ∀ f : Nr, ∃ s'' es', m.LayerInst.unsent s' now f = ok s'' ∧
        TcpTopRel mem laws config key s'' (l ++ es ++ es')
          (h ++ [.down (.request hd.requested), .unsent f]) ∧
        r.At (r.clock (l ++ es) now) es' ∧
        OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) :
    TcpLayerTopPhases.PrepareStep mem laws config key :=
  prepareStep_of_plus_inputs mem plusRecords tickResidual tickDeferred idleRestart
    (by
      intro _ _ _ now _ _ rel slot
      obtain ⟨cs, hreads, hrows, _, _⟩ := rel.witness
      exact offerRowResidual_of_gap mem hrows slot (offerGap now rel hreads hrows slot))
    rowEmitInputs timerRowUnsent

end MinimalGap

section Obstructions

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

private theorem rowRecovery_of_unchanged {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : RowRecovery row inc)
    (hst : row'.state = row.state)
    (hag : row'.agreed = row.agreed)
    (hsend : row'.send = row.send)
    (hscold : row'.send_cold = row.send_cold)
    (hretrans : row'.retrans = row.retrans)
    (hcong : row'.congestion = row.congestion)
    (hkarn : row'.karn = row.karn)
    (hrtt : row'.rtt = row.rtt)
    (hlastSend : row'.incarnation.last_send = row.incarnation.last_send) :
    RowRecovery row' inc where
  newreno_sync := by rw [hst, hsend, hcong]; exact h.newreno_sync
  limited_sync := by rw [hst, hscold]; exact h.limited_sync
  retrans_origin_sync := by rw [hst, hsend, hretrans]; exact h.retrans_origin_sync
  rto_sync := by rw [hst, hsend, hcong]; exact h.rto_sync
  handoff_sync := by rw [hst, hsend, hretrans]; exact h.handoff_sync
  syn_resent_timeout := by rw [hst, hcong]; exact h.syn_resent_timeout
  karn_before := fun four hstamps hk => by
    rw [hst] at four
    rw [hag] at hstamps
    rw [hkarn] at hk ⊢
    rw [hsend]
    exact h.karn_before four hstamps hk
  rto_est_sync := fun four => by
    rw [hst] at four
    rw [hrtt]
    exact h.rto_est_sync four
  last_send_sync := fun four => by
    rw [hst] at four
    rw [hlastSend]
    exact h.last_send_sync four
  karn_after := fun four hstamps hk => by
    rw [hst] at four
    rw [hag] at hstamps
    rw [hkarn] at hk ⊢
    rw [hsend]
    exact h.karn_after four hstamps hk

private theorem synSentFresh_of_unchanged {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : SynSentFresh row inc)
    (hnow : row'.now = row.now)
    (hag : row'.agreed = row.agreed)
    (hece : row'.ecn.ece_owed = row.ecn.ece_owed)
    (hhold : row'.ecn.timer_hold = row.ecn.timer_hold)
    (hsend : row'.send = row.send)
    (hscold : row'.send_cold = row.send_cold)
    (hrecv : row'.recv = row.recv)
    (hrcold : row'.recv_cold = row.recv_cold)
    (hretrans : row'.retrans = row.retrans)
    (hackT : row'.timers.ack = row.timers.ack)
    (hopen : row'.opened = row.opened)
    (hcong : row'.congestion = row.congestion) :
    SynSentFresh row' inc where
  ack_far := by rw [hackT]; exact h.ack_far
  unacked_zero := by rw [hrecv]; exact h.unacked_zero
  urgent_clear := by rw [hrcold]; exact h.urgent_clear
  no_kept_fin := by rw [hrecv, hrcold]; exact h.no_kept_fin
  no_owed := h.no_owed
  ts_bytes_small := by rw [hscold]; exact h.ts_bytes_small
  ts_bytes_at_le := by rw [hscold, hnow]; exact h.ts_bytes_at_le
  prev_loss_zero := by rw [hscold]; exact h.prev_loss_zero
  ece_clear := by rw [hece]; exact h.ece_clear
  hold_clear := by rw [hhold]; exact h.hold_clear
  early_far := by rw [hrcold]; exact h.early_far
  bytes_zero := h.bytes_zero
  stamps_off := by rw [hag]; exact h.stamps_off
  probe_far := by rw [hretrans]; exact h.probe_far
  our_syn := by unfold OurSynIss; rw [hsend]; exact h.our_syn
  ecn_off := by rw [hag]; exact h.ecn_off
  active := by rw [hopen]; exact h.active
<<<<<<< HEAD
  recover_iss := by rw [hcong, hsend]; exact h.recover_iss
  handoff_sent := by rw [hsend, hretrans]; exact h.handoff_sent
=======
  not_fast := by rw [hcong]; exact h.not_fast
>>>>>>> rebuild/claude-tcp-16-handshake-leaves

private theorem rowReads_of_unchanged {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : RowReads row inc)
    (hst : row'.state = row.state)
    (hka : row'.keep_alive_ms = row.keep_alive_ms)
    (hprobes : row'.probes_unanswered = row.probes_unanswered)
    (hag : row'.agreed = row.agreed)
    (hece : row'.ecn.ece_owed = row.ecn.ece_owed)
    (hhold : row'.ecn.timer_hold = row.ecn.timer_hold)
    (hretrans : row'.retrans = row.retrans)
    (hnow : row'.now = row.now)
    (hchal : row'.challenge = row.challenge)
    (hackT : row'.timers.ack = row.timers.ack)
    (hsend : row'.send = row.send)
    (hscold : row'.send_cold = row.send_cold)
    (hrecv : row'.recv = row.recv)
    (hrcold : row'.recv_cold = row.recv_cold)
    (hpa : row'.probe_answered = row.probe_answered)
    (hopen : row'.opened = row.opened)
    (hpent : row'.reopen = row.reopen)
    (hack : row'.ack_owed = row.ack_owed)
    (hlastAck : row'.last_ack_sent = row.last_ack_sent)
    (hoffer : TcpLayerUser.connSynTimestampOffer row' = TcpLayerUser.connSynTimestampOffer row)
<<<<<<< HEAD
    (hcong : row'.congestion = row.congestion) :
=======
    (hbuf : row'.send_buffer = row.send_buffer) :
>>>>>>> rebuild/claude-tcp-16-idle-restart
    RowReads row' inc where
  ka_off_probes := fun four hfar => by
    rw [hst] at four; rw [hka] at hfar; rw [hprobes]; exact h.ka_off_probes four hfar
  tw_probes_zero := fun htw => by
    rw [hst] at htw; rw [hprobes]; exact h.tw_probes_zero htw
  ecn_off_quiet := fun four hoff => by
    rw [hst] at four; rw [hag] at hoff; rw [hece]; exact h.ecn_off_quiet four hoff
  ecn_may_mark := fun four hns hon => by
    rw [hst] at four hns; rw [hag] at hon; exact h.ecn_may_mark four hns hon
  tw_no_handoff := fun htw => by
    rw [hst] at htw; rw [hretrans]; exact h.tw_no_handoff htw
  challenge_sync := fun four => by
    rw [hst] at four; rw [hnow, hchal]; exact h.challenge_sync four
  syn_sent := fun hs => by
    rw [hst] at hs
    exact synSentFresh_of_unchanged (h.syn_sent hs) hnow hag hece hhold hsend hscold hrecv hrcold
      hretrans hackT hopen hcong
  probe_sync := fun four => by
    rw [hst] at four; rw [hretrans, hpa]; exact h.probe_sync four
  crossing_taken := fun hsr hp hcr => by
    have hscold' : row'.incarnation.send_cold = row.incarnation.send_cold := hscold
    rw [hst] at hsr; rw [hscold'] at hcr; exact h.crossing_taken hsr hp hcr
  crossing_awaited := fun hsr hp hcr => by
    have hscold' : row'.incarnation.send_cold = row.incarnation.send_cold := hscold
    rw [hst] at hsr; rw [hscold'] at hcr; exact h.crossing_awaited hsr hp hcr
  unsent_wnd := fun hsr hm => by
    rw [hst] at hsr; rw [hsend] at hm; rw [hrecv]; exact h.unsent_wnd hsr hm
  unsent_crossing := fun hsr hm => by
    have hscold' : row'.incarnation.send_cold = row.incarnation.send_cold := hscold
    rw [hst] at hsr; rw [hsend] at hm; rw [hscold']; exact h.unsent_crossing hsr hm
  awaited_syns := fun hsr hp hcr => by
    have hscold' : row'.incarnation.send_cold = row.incarnation.send_cold := hscold
    rw [hst] at hsr; rw [hscold'] at hcr
    obtain ⟨h1, h2⟩ := h.awaited_syns hsr hp hcr
    refine ⟨fun th hth => ?_, ?_⟩
    · dsimp only [PeerSynIrs] at h1 ⊢; rw [hrecv]; exact h1 th hth
    · dsimp only [OurSynIss] at h2 ⊢; rw [hsend]; exact h2
  reopened_settled := fun hsr htw => by
    have hscold' : row'.incarnation.send_cold = row.incarnation.send_cold := hscold
    rw [hst] at hsr; rw [hpent] at htw; rw [hscold']; exact h.reopened_settled hsr htw
  fin_ack_owed :=
    TcpLayerTopRowReads.finAckOwed_of_same h.fin_ack_owed hst (congrArg conn.Receiving.fin hrecv)
      hackT (fun owed => hack.trans owed)
  awaited_fresh :=
    TcpLayerTopRowReads.awaitedFresh_of_same h.awaited_fresh hst
      (congrArg conn.SendCold.crossing hscold) (congrArg conn.Agreed.stamps hag)
      hoffer hlastAck (congrArg conn.Receiving.next hrecv) (congrArg conn.Receiving.irs hrecv)
      (congrArg conn.SendCold.ts_bytes hscold) (congrArg conn.SendCold.ts_bytes_at hscold)
      (by rw [hnow]) rfl (fun _ => rfl) rfl rfl
  synrecv_max := TcpLayerTopRowReads.synRecvMaxLe_of_same h.synrecv_max hst
    (by rw [hsend]) (by rw [hsend])
<<<<<<< HEAD
<<<<<<< HEAD
<<<<<<< HEAD
  awaited_open := TcpLayerTopRowReads.awaitedOpen_of_same h.awaited_open hst
    (congrArg conn.SendCold.crossing hscold) (congrArg conn.Agreed.scaling hag)
    (congrArg conn.Agreed.send_shift hag) id
  awaited_quiet := TcpLayerTopRowReads.awaitedQuiet_of_same h.awaited_quiet hst
    (congrArg conn.SendCold.crossing hscold) rfl hece rfl
=======
  syn_unseen := TcpLayerTopRowReads.synUnseen_of_same h.syn_unseen hst (by rw [hsend])
    (by rw [hsend]) (by rw [hretrans])
  synack_head := TcpLayerTopRowReads.synackHead_of_log h.synack_head hst rfl rfl
>>>>>>> rebuild/claude-tcp-16-close-go
=======
  shift_off := TcpLayerTopRowReads.shiftOff_of_agreed h.shift_off hst hag
>>>>>>> rebuild/claude-tcp-16-peerfin-leaf
=======
  closing_no_text := TcpLayerTopRowReads.closingNoText_of_same h.closing_no_text hst
    (by rw [hsend]) (by rw [hsend]) (by rw [hbuf])
>>>>>>> rebuild/claude-tcp-16-idle-restart

private theorem rowRecords_of_unchanged {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : RowRecords (runsLaw laws) row inc)
    (hst : row'.state = row.state)
    (hends : row'.ends = row.ends)
    (hnow : row'.now = row.now)
    (hag : row'.agreed = row.agreed)
    (hece : row'.ecn.ece_owed = row.ecn.ece_owed)
    (hhold : row'.ecn.timer_hold = row.ecn.timer_hold)
    (hsend : row'.send = row.send)
    (hrecv : row'.recv = row.recv)
    (hrcold : row'.recv_cold = row.recv_cold)
    (hscold : row'.send_cold = row.send_cold)
    (hretrans : row'.retrans = row.retrans)
    (hcong : row'.congestion = row.congestion)
    (hkarn : row'.karn = row.karn)
    (hrtt : row'.rtt = row.rtt)
    (hlastSend : row'.incarnation.last_send = row.incarnation.last_send)
    (hka : row'.keep_alive_ms = row.keep_alive_ms)
    (hprobes : row'.probes_unanswered = row.probes_unanswered)
    (hchal : row'.challenge = row.challenge)
    (hackT : row'.timers.ack = row.timers.ack)
    (hpa : row'.probe_answered = row.probe_answered)
    (hopen : row'.opened = row.opened)
    (hpent : row'.reopen = row.reopen)
    (hsack : row'.sacked = row.sacked)
    (hack : row'.ack_owed = row.ack_owed)
    (hlastAck : row'.last_ack_sent = row.last_ack_sent)
    (hoffer : TcpLayerUser.connSynTimestampOffer row' = TcpLayerUser.connSynTimestampOffer row)
    (hbuf : row'.send_buffer = row.send_buffer) :
    RowRecords (runsLaw laws) row' inc :=
  ⟨rowRecovery_of_unchanged h.1 hst hag hsend hscold hretrans hcong hkarn hrtt hlastSend,
    rowReads_of_unchanged h.2.1 hst hka hprobes hag hece hhold hretrans hnow hchal hackT hsend
<<<<<<< HEAD
      hscold hrecv hrcold hpa hopen hpent hack hlastAck hoffer hcong,
=======
      hscold hrecv hrcold hpa hopen hpent hack hlastAck hoffer hbuf,
>>>>>>> rebuild/claude-tcp-16-idle-restart
    h.2.2.1.of_same (fun f l => ⟨hst ▸ f, hst ▸ l⟩) (congrArg conn.Ends.network hends)
      (congrArg conn.SendCold.path_mss hscold) (congrArg congestion.Congestion.mss hcong)
      (congrArg conn.Agreed.stamps hag) (fun _ => rfl),
    TcpLayerTopRowSack.RowSackCong.of_append (es := []) h.2.2.2 (fun f => hst ▸ f) (by rw [hsack])
      (by simp) (fun _ hm => by cases hm)⟩

private theorem slot_replace_setup
    (laws : TcpStorageLaws mem)
    {s : Tcp M Bf Rn Rw Ow} {i : Usize} {row row' : conn.Conn Bf Rn}
    (hslot : SlotSome mem s i row) :
    ∃ back, mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows i = ok (some row, back) ∧
      let s' := { s with rows := back (some row') }
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
      (∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
        if j = i then ok (some row')
        else mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) ∧
      SlotSome mem s' i row' := by
  obtain ⟨o, back, hread0, hmut⟩ := laws.rows.1 s.rows i
  obtain ⟨n, hn, hlt, hread1⟩ := hslot
  rw [hread0] at hread1
  have ho : o = some row := TcpLayerArrive.ok_inj hread1
  subst ho
  obtain ⟨hcnt, hrows_eq⟩ := laws.rows.2.1 s.rows i row back hmut row'
  refine ⟨back, hmut, hcnt, hrows_eq, n, by rw [hcnt]; exact hn, hlt, ?_⟩
  change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row')) i = ok (some row')
  rw [hrows_eq i, ite_eq_left rfl]

private theorem recordsInv_replace
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    (hrec : RecordsInv laws s cs)
    {i : Usize} {row row' : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (hslot : SlotSome mem s i row)
    (hwrite : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows i = ok (some row, back))
    (hgen : row'.generation = row.generation)
    (hnew : LastRecords (runsLaw laws) row (cs (slotRecordId i row)) →
      LastRecords (runsLaw laws) row' (cs (slotRecordId i row'))) :
    RecordsInv laws { s with rows := back (some row') } cs := by
  have _ := hgen
  obtain ⟨hcount, hread⟩ := laws.rows.2.1 s.rows i row back hwrite row'
  intro j r0 hslot'
  obtain ⟨n, hn, hlt, hr⟩ := hslot'
  change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row')) j = ok (some r0) at hr
  rw [hread j] at hr
  by_cases hj : j = i
  · subst hj
    rw [ite_eq_left rfl] at hr
    have hreq : r0 = row' := (Option.some.inj (TcpLayerArrive.ok_inj hr)).symm
    subst hreq
    exact hnew (hrec j row hslot)
  · rw [ite_eq_right hj] at hr
    exact hrec j r0 ⟨n, by rw [← hcount]; exact hn, hlt, hr⟩

private def minWake4 (a b c d : U64) : U64 :=
  let w1 := if c.val ≤ d.val then c else d
  let w2 := if b.val ≤ w1.val then b else w1
  if a.val ≤ w2.val then a else w2

private theorem minWake4_val (a b c d : U64) :
    (minWake4 a b c d).val = min seq.FAR.val (min a.val (min b.val (min c.val d.val))) := by
  have hfar : seq.FAR.val = 2 ^ 64 - 1 := TcpLayerTopRowPath.far_val
  have ha : a.val ≤ seq.FAR.val := by
    have hb := a.hBounds
    rw [hfar]
    exact Nat.le_pred_of_lt (by simpa using hb)
  have hmin : min seq.FAR.val (min a.val (min b.val (min c.val d.val))) =
      min a.val (min b.val (min c.val d.val)) :=
    Nat.min_eq_right (Nat.le_trans (Nat.min_le_left _ _) ha)
  rw [hmin]
  unfold minWake4
  by_cases hcd : c.val ≤ d.val <;> simp only [hcd, ↓reduceIte]
  · rw [Nat.min_eq_left hcd]
    by_cases hbc : b.val ≤ c.val <;> simp only [hbc, ↓reduceIte]
    · rw [Nat.min_eq_left hbc]
      by_cases hab : a.val ≤ b.val <;> simp only [hab, ↓reduceIte]
      · exact (Nat.min_eq_left hab).symm
      · exact (Nat.min_eq_right (Nat.le_of_not_ge hab)).symm
    · rw [Nat.min_eq_right (Nat.le_of_not_ge hbc)]
      by_cases hac : a.val ≤ c.val <;> simp only [hac, ↓reduceIte]
      · exact (Nat.min_eq_left hac).symm
      · exact (Nat.min_eq_right (Nat.le_of_not_ge hac)).symm
  · rw [Nat.min_eq_right (Nat.le_of_not_ge hcd)]
    by_cases hbd : b.val ≤ d.val <;> simp only [hbd, ↓reduceIte]
    · rw [Nat.min_eq_left hbd]
      by_cases hab : a.val ≤ b.val <;> simp only [hab, ↓reduceIte]
      · exact (Nat.min_eq_left hab).symm
      · exact (Nat.min_eq_right (Nat.le_of_not_ge hab)).symm
    · rw [Nat.min_eq_right (Nat.le_of_not_ge hbd)]
      by_cases had : a.val ≤ d.val <;> simp only [had, ↓reduceIte]
      · exact (Nat.min_eq_left had).symm
      · exact (Nat.min_eq_right (Nat.le_of_not_ge had)).symm

/-- Formal obstruction for `OfferRowResidual.rto_gap` when `row.owes = true`:
given any state satisfying `RowsInvPlus` + `NotBeforeInv` + `DueInv` with an
active four-tuple slot having `ecn.timer_hold = false`, `una < max`,
`(cold_mask &&& COLD_DEFERRED) = 0`, and `(effNow s now).val + max 1000 rto < seq.FAR.val`,
perturbing ONLY that slot's `owes := true`, `timers.retransmit := seq.FAR`, and
`timers.wake` preserves `RowsInvPlus`, `NotBeforeInv`, and `DueInv` while
falsifying `OfferRowResidual.rto_gap`. -/
theorem rto_gap_obstructed_of_owes
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (now : U64) {i : Usize} {row : conn.Conn Bf Rn}
    (hrows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l)
    (hdue : DueInv mem laws s cs l)
    (hrec : RecordsInv laws s cs)
    (hslot : SlotSome mem s i row)
    (hfour : HasFourTuple row.state)
    (hhold : row.ecn.timer_hold = false)
    (huna : row.send.una.val < row.send.max.val)
    (hdef : (row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (hfar : (effNow s now).val + max 1000 row.rtt.rto.val < seq.FAR.val) :
    ∃ s' row',
      SlotSome mem s' i row' ∧
      RowsInvPlus mem laws config key s' cs l ∧
      NotBeforeInv mem laws s' cs l ∧
      DueInv mem laws s' cs l ∧
      row'.owes = true ∧
      ¬ ((row'.owes = true ∨ ¬ HasFourTuple row'.state) →
          row'.ecn.timer_hold = false → row'.send.una.val < row'.send.max.val →
          (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∨
          row'.timers.retransmit ≠ seq.FAR ∨
          seq.FAR.val ≤ (effNow s' now).val + max 1000 row'.rtt.rto.val) := by
  let wake' : U64 := minWake4 row.timers.ack row.timers.time_wait row.timers.persist row.timers.idle
  let row' : conn.Conn Bf Rn :=
    { row with
      owes := true,
      incarnation :=
        { row.incarnation with
          timers :=
            { row.incarnation.timers with
              retransmit := seq.FAR,
              wake := wake' } } }
  obtain ⟨back, hwrite, hcnt, hread_eq, hslot'⟩ := slot_replace_setup mem laws (row' := row') hslot
  let s' : Tcp M Bf Rn Rw Ow := { s with rows := back (some row') }
  have hneC : row.state ≠ .Closed := by intro h; rw [h] at hfour; exact hfour
  have hmatch_fwd : ∀ nm inc,
      RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row' inc := by
    intro nm inc hm
    refine TcpLayerTopFrame.rowMatchesInc_row_step hm [.timersRetransmit] ?_ ?_
    · intro p hp
      cases p <;>
        first
          | (exfalso; exact hp (by decide))
          | exact Nat.le_refl _
          | exact ⟨rfl, rfl⟩
          | exact ⟨rfl, rfl, rfl⟩
          | exact ⟨rfl, rfl, rfl, rfl⟩
          | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          | rfl
    · intro f hf
      cases f with
      | ecn_sync =>
        intro hfour'
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, _, h9, h10, h11⟩ := hm.ecn_sync hfour'
        refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_, ?_, h10, h11⟩
        · intro _ hth
          change row.ecn.timer_hold = true at hth
          rw [hhold] at hth
          cases hth
        · intro hntw tr j x m hx hact hece hmay hnotRed c hc hcw hnoT
          exfalso
          have hbad := (h9 hntw j x m hx hact hece hmay hnotRed c hc hcw hnoT).1
          rw [hhold] at hbad
          cases hbad
      | tw_retransmit_clear => exact fun _ => rfl
      | retrans_timer_ge_lastSend => exact fun _ hne => absurd rfl hne
      | _ => exact absurd hf (by decide)
  have hact_repl :
      (∀ j r0 inc, ActiveRowInc mem laws s' cs l j r0 inc →
        (j ≠ i ∧ ActiveRowInc mem laws s cs l j r0 inc) ∨
        (j = i ∧ r0 = row' ∧ ActiveRowInc mem laws s cs l i row inc)) ∧
      (∀ nm inc, ActiveRowOwns mem laws s l nm inc → ActiveRowOwns mem laws s' l nm inc) := by
    obtain ⟨hcnt', hread'⟩ := laws.rows.2.1 s.rows i row back hwrite row'
    constructor
    · intro j r0 inc ⟨⟨n, hn, hlt, hr⟩, hneC', hlast, hm⟩
      change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row')) j = ok (some r0) at hr
      rw [hread' j] at hr
      by_cases hj : j = i
      · subst hj
        rw [ite_eq_left rfl] at hr
        have hreq : r0 = row' := (Option.some.inj (TcpLayerArrive.ok_inj hr)).symm
        subst hreq
        obtain ⟨inc0, hlast0, hm0⟩ := matched_of_rowsInv mem hrows hslot hfour
        have hid : slotRecordId j row' = slotRecordId j row := rfl
        rw [hid, hlast0] at hlast
        obtain rfl := Option.some.inj hlast
        exact Or.inr ⟨rfl, rfl, hslot, hneC, hlast0, hm0⟩
      · rw [ite_eq_right hj] at hr
        exact Or.inl ⟨hj, ⟨n, by rw [← hcnt']; exact hn, hlt, hr⟩, hneC', hlast, hm⟩
    · intro nm inc ⟨j, r0, ⟨n, hn, hlt, hr⟩, hneC', hid, hm⟩
      by_cases hj : j = i
      · subst hj
        obtain ⟨_, _, _, hread_i⟩ := hslot
        rw [hread_i] at hr
        have hreq : row = r0 := Option.some.inj (TcpLayerArrive.ok_inj hr)
        subst hreq
        refine ⟨j, row', ⟨n, by rw [hcnt']; exact hn, hlt, ?_⟩, hneC, hid, hmatch_fwd nm inc hm⟩
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row')) j = ok (some row')
        rw [hread' j, ite_eq_left rfl]
      · refine ⟨j, r0, ⟨n, by rw [hcnt']; exact hn, hlt, ?_⟩, hneC', hid, hm⟩
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row')) j = ok (some r0)
        rw [hread' j, ite_eq_right hj, hr]
  have hslot_cases : ∀ j r0, SlotSome mem s' j r0 →
      (j ≠ i ∧ SlotSome mem s j r0) ∨ (j = i ∧ r0 = row') := by
    intro j r0 ⟨n, hn, hlt, hr⟩
    change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row')) j = ok (some r0) at hr
    rw [hread_eq j] at hr
    by_cases hj : j = i
    · subst hj; rw [ite_eq_left rfl] at hr
      exact Or.inr ⟨rfl, (Option.some.inj (TcpLayerArrive.ok_inj hr)).symm⟩
    · rw [ite_eq_right hj] at hr
      exact Or.inl ⟨hj, n, by rw [← hcnt]; exact hn, hlt, hr⟩
  have hrows' : RowsInv mem laws config key s' cs l :=
    { count_ok := by
        obtain ⟨n, hn, hle⟩ := hrows.count_ok
        exact ⟨n, by change mem.fictionet_corelayerRowsSelf_RowsConnInst.count (back (some row')) = _; rw [hcnt]; exact hn, hle⟩
      gen_mono := fun j r0 g hs hnm => by
        rcases hslot_cases j r0 hs with ⟨_, hs0⟩ | ⟨rfl, rfl⟩
        · exact hrows.gen_mono j r0 g hs0 hnm
        · exact hrows.gen_mono j row g hslot hnm
      cold_mask_sound := fun j r0 hs => by
        rcases hslot_cases j r0 hs with ⟨_, hs0⟩ | ⟨rfl, rfl⟩
        · exact hrows.cold_mask_sound j r0 hs0
        · exact hrows.cold_mask_sound j row hslot
      live_no_reset := fun j r0 hs => by
        rcases hslot_cases j r0 hs with ⟨_, hs0⟩ | ⟨rfl, rfl⟩
        · exact hrows.live_no_reset j r0 hs0
        · exact hrows.live_no_reset j row hslot
      live_no_close_report := fun j r0 hs => by
        rcases hslot_cases j r0 hs with ⟨_, hs0⟩ | ⟨rfl, rfl⟩
        · exact hrows.live_no_close_report j r0 hs0
        · exact hrows.live_no_close_report j row hslot
      est_fin_none := fun j r0 hs => by
        rcases hslot_cases j r0 hs with ⟨_, hs0⟩ | ⟨rfl, rfl⟩
        · exact hrows.est_fin_none j r0 hs0
        · exact hrows.est_fin_none j row hslot
      rx_shift_eq := fun j r0 hs => by
        rcases hslot_cases j r0 hs with ⟨_, hs0⟩ | ⟨rfl, rfl⟩
        · exact hrows.rx_shift_eq j r0 hs0
        · exact hrows.rx_shift_eq j row hslot
      retrans_limits_wf := fun j r0 hs => by
        rcases hslot_cases j r0 hs with ⟨_, hs0⟩ | ⟨rfl, rfl⟩
        · exact hrows.retrans_limits_wf j r0 hs0
        · exact hrows.retrans_limits_wf j row hslot
      syn_una_iss_sync := fun j r0 hs => by
        rcases hslot_cases j r0 hs with ⟨_, hs0⟩ | ⟨rfl, rfl⟩
        · exact hrows.syn_una_iss_sync j r0 hs0
        · exact hrows.syn_una_iss_sync j row hslot
      ts_offset_sync := fun j r0 hs => by
        rcases hslot_cases j r0 hs with ⟨_, hs0⟩ | ⟨rfl, rfl⟩
        · exact hrows.ts_offset_sync j r0 hs0
        · exact hrows.ts_offset_sync j row hslot
      receive_shift_sync := fun j r0 hs => by
        rcases hslot_cases j r0 hs with ⟨_, hs0⟩ | ⟨rfl, rfl⟩
        · exact hrows.receive_shift_sync j r0 hs0
        · exact hrows.receive_shift_sync j row hslot
      pre_sync_clean := fun j r0 hs => by
        rcases hslot_cases j r0 hs with ⟨_, hs0⟩ | ⟨rfl, rfl⟩
        · exact hrows.pre_sync_clean j r0 hs0
        · exact hrows.pre_sync_clean j row hslot
      send_max_le_buf := fun j r0 hs => by
        rcases hslot_cases j r0 hs with ⟨_, hs0⟩ | ⟨rfl, rfl⟩
        · exact hrows.send_max_le_buf j r0 hs0
        · exact hrows.send_max_le_buf j row hslot
      reopen_no_syn_data := hrows.reopen_no_syn_data
      listen_start_clean := hrows.listen_start_clean
      all_syns_ws := hrows.all_syns_ws
      slot_wf := fun j r0 hs => by
        rcases hslot_cases j r0 hs with ⟨_, hs0⟩ | ⟨rfl, rfl⟩
        · exact hrows.slot_wf j r0 hs0
        · obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, _, w15, w16⟩ :=
            hrows.slot_wf j row hslot
          refine ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13,
            fun hc => absurd hc hneC,
            fun hl => by obtain ⟨hw, inc, hlast, hm, hg⟩ := w15 hl
                         have hw_eq : wake' = seq.FAR := by
                           have hweq := hnb.timers_wake_eq j row hslot
                           rw [hw] at hweq
                           have hmv := minWake4_val row.timers.ack row.timers.time_wait
                             row.timers.persist row.timers.idle
                           have hfar_val : seq.FAR.val = 2 ^ 64 - 1 := TcpLayerTopRowPath.far_val
                           have hb1 : row.timers.retransmit.val < 2 ^ 64 := by simpa using row.timers.retransmit.hBounds
                           have hb2 : row.timers.ack.val < 2 ^ 64 := by simpa using row.timers.ack.hBounds
                           have hb3 : row.timers.time_wait.val < 2 ^ 64 := by simpa using row.timers.time_wait.hBounds
                           have hb4 : row.timers.persist.val < 2 ^ 64 := by simpa using row.timers.persist.hBounds
                           have hb5 : row.timers.idle.val < 2 ^ 64 := by simpa using row.timers.idle.hBounds
                           apply UScalar.eq_of_val_eq
                           rw [hmv]
                           omega
                         exact ⟨hw_eq, inc, hlast, hmatch_fwd _ inc hm, hg⟩,
            fun hf => by
              obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17,
                b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, inc, hlast, hm, hg⟩ := w16 hf
              exact ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17,
                b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29,
                inc, hlast, hmatch_fwd _ inc hm, hg⟩⟩
      closed_inc_ended := fun nm hnm inc hcs hnot =>
        hrows.closed_inc_ended nm hnm inc hcs (fun hown => hnot (hact_repl.2 nm inc hown))
      unique_tcb := fun j1 j2 r1 r2 hne hs1 hs2 => by
        rcases hslot_cases j1 r1 hs1 with ⟨_, h1⟩ | ⟨rfl, rfl⟩ <;>
        rcases hslot_cases j2 r2 hs2 with ⟨_, h2⟩ | ⟨rfl, rfl⟩
        · exact hrows.unique_tcb j1 j2 r1 r2 hne h1 h2
        · exact hrows.unique_tcb j1 j2 r1 row hne h1 hslot
        · exact hrows.unique_tcb j1 j2 row r2 hne hslot h2
        · exact absurd rfl hne
      unique_listen := fun j1 j2 r1 r2 hne hs1 hs2 => by
        rcases hslot_cases j1 r1 hs1 with ⟨_, h1⟩ | ⟨rfl, rfl⟩ <;>
        rcases hslot_cases j2 r2 hs2 with ⟨_, h2⟩ | ⟨rfl, rfl⟩
        · exact hrows.unique_listen j1 j2 r1 r2 hne h1 h2
        · exact hrows.unique_listen j1 j2 r1 row hne h1 hslot
        · exact hrows.unique_listen j1 j2 row r2 hne hslot h2
        · exact absurd rfl hne
      reopen_saved_sync := fun j r0 inc hact => by
        rcases hact_repl.1 j r0 inc hact with ⟨_, h0⟩ | ⟨rfl, rfl, h0⟩
        · exact hrows.reopen_saved_sync j r0 inc h0
        · exact hrows.reopen_saved_sync j row inc h0 }
  have hrec' : RecordsInv laws s' cs :=
    recordsInv_replace mem hrec hslot hwrite rfl fun hlast =>
      { last := fun inc hi =>
          rowRecords_of_unchanged mem (hlast.last inc hi)
            rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        saved := hlast.saved }
  have hnb' : NotBeforeInv mem laws s' cs l :=
    { rto_floor := fun j r0 inc hact hret => by
        rcases hact_repl.1 j r0 inc hact with ⟨_, h0⟩ | ⟨rfl, rfl, _⟩
        · exact hnb.rto_floor j r0 inc h0 hret
        · exact absurd rfl hret
      persist_floor := fun j r0 inc hact => by
        rcases hact_repl.1 j r0 inc hact with ⟨_, h0⟩ | ⟨rfl, rfl, h0⟩
        · exact hnb.persist_floor j r0 inc h0
        · exact hnb.persist_floor j row inc h0
      persist_at_una := fun j r0 inc hact => by
        rcases hact_repl.1 j r0 inc hact with ⟨_, h0⟩ | ⟨rfl, rfl, h0⟩
        · exact hnb.persist_at_una j r0 inc h0
        · exact hnb.persist_at_una j row inc h0
      time_wait_exact := fun j r0 inc hact => by
        rcases hact_repl.1 j r0 inc hact with ⟨_, h0⟩ | ⟨rfl, rfl, h0⟩
        · exact hnb.time_wait_exact j r0 inc h0
        · exact hnb.time_wait_exact j row inc h0
      time_wait_only := fun j r0 hs => by
        rcases hslot_cases j r0 hs with ⟨_, hs0⟩ | ⟨rfl, rfl⟩
        · exact hnb.time_wait_only j r0 hs0
        · exact hnb.time_wait_only j row hslot
      user_timeout_valid := fun j r0 hs => by
        rcases hslot_cases j r0 hs with ⟨_, hs0⟩ | ⟨rfl, rfl⟩
        · exact hnb.user_timeout_valid j r0 hs0
        · exact hnb.user_timeout_valid j row hslot
      idle_positive_and_eligible := fun j r0 hs => by
        rcases hslot_cases j r0 hs with ⟨_, hs0⟩ | ⟨rfl, rfl⟩
        · exact hnb.idle_positive_and_eligible j r0 hs0
        · exact hnb.idle_positive_and_eligible j row hslot
      idle_deadlines_exact := fun j r0 hs => by
        rcases hslot_cases j r0 hs with ⟨_, hs0⟩ | ⟨rfl, rfl⟩
        · exact hnb.idle_deadlines_exact j r0 hs0
        · exact hnb.idle_deadlines_exact j row hslot
      rtt_min_floor := fun j r0 hs => by
        rcases hslot_cases j r0 hs with ⟨_, hs0⟩ | ⟨rfl, rfl⟩
        · exact hnb.rtt_min_floor j r0 hs0
        · exact hnb.rtt_min_floor j row hslot
      timers_wake_eq := fun j r0 hs => by
        rcases hslot_cases j r0 hs with ⟨_, hs0⟩ | ⟨rfl, rfl⟩
        · exact hnb.timers_wake_eq j r0 hs0
        · exact minWake4_val row.timers.ack row.timers.time_wait row.timers.persist row.timers.idle }
  have hdue' : DueInv mem laws s' cs l :=
    { owed_conn_replies := fun j r0 inc hact hrep => by
        rcases hact_repl.1 j r0 inc hact with ⟨_, h0⟩ | ⟨rfl, rfl, _⟩
        · exact hdue.owed_conn_replies j r0 inc h0 hrep
        · exact Or.inl rfl
      active_open_syn_due := fun j r0 inc hact hs hnxt => by
        rcases hact_repl.1 j r0 inc hact with ⟨_, h0⟩ | ⟨rfl, rfl, _⟩
        · exact hdue.active_open_syn_due j r0 inc h0 hs hnxt
        · exact Or.inl (Or.inl rfl)
      ack_deadline_armed := fun j r0 inc idx rx hact hrx hneed hna => by
        rcases hact_repl.1 j r0 inc hact with ⟨_, h0⟩ | ⟨rfl, rfl, h0⟩
        · exact hdue.ack_deadline_armed j r0 inc idx rx h0 hrx hneed hna
        · obtain ⟨h1, h2, h3, hbr⟩ := hdue.ack_deadline_armed j row inc idx rx h0 hrx hneed hna
          refine ⟨h1, h2, h3, ?_⟩
          rcases hbr with ⟨ha, _⟩ | ⟨ha, hd, hdel⟩ | ⟨ha, hlt⟩
          · exact Or.inl ⟨ha, rfl⟩
          · exact Or.inr (Or.inl ⟨ha, hd, hdel⟩)
          · exact Or.inr (Or.inr ⟨ha, hlt⟩)
      unacked_rto_armed := fun j r0 inc t0 hact heo => by
        rcases hact_repl.1 j r0 inc hact with ⟨_, h0⟩ | ⟨rfl, rfl, h0⟩
        · exact hdue.unacked_rto_armed j r0 inc t0 h0 heo
        · exact ⟨(hdue.unacked_rto_armed j row inc t0 h0 heo).1, Or.inl (Or.inl rfl)⟩
      zwp_armed := fun j r0 inc b hact hw hbuf => by
        rcases hact_repl.1 j r0 inc hact with ⟨_, h0⟩ | ⟨rfl, rfl, h0⟩
        · exact hdue.zwp_armed j r0 inc b h0 hw hbuf
        · exact ⟨fun _ => Or.inl (Or.inl rfl), fun _ => Or.inl (Or.inl rfl)⟩
      fin_queued_progress := fun j r0 inc hact hfin => by
        rcases hact_repl.1 j r0 inc hact with ⟨_, h0⟩ | ⟨rfl, rfl, _⟩
        · exact hdue.fin_queued_progress j r0 inc h0 hfin
        · exact Or.inl (Or.inl rfl)
      fin_queued_ready := fun j r0 inc hact hfin hu hb => by
        rcases hact_repl.1 j r0 inc hact with ⟨_, h0⟩ | ⟨rfl, rfl, _⟩
        · exact hdue.fin_queued_ready j r0 inc h0 hfin hu hb
        · exact Or.inl rfl
      unsent_progress := fun j r0 inc hact hf hs hb hu => by
        rcases hact_repl.1 j r0 inc hact with ⟨_, h0⟩ | ⟨rfl, rfl, _⟩
        · exact hdue.unsent_progress j r0 inc h0 hf hs hb hu
        · exact Or.inl (Or.inl rfl)
      pending_reset_tracked := fun j r0 hs hrst => by
        rcases hslot_cases j r0 hs with ⟨_, hs0⟩ | ⟨rfl, rfl⟩
        · exact hdue.pending_reset_tracked j r0 hs0 hrst
        · rfl
      pending_report_pullable := fun j r0 inc hact hno => by
        rcases hact_repl.1 j r0 inc hact with ⟨_, h0⟩ | ⟨rfl, rfl, h0⟩
        · exact hdue.pending_report_pullable j r0 inc h0 hno
        · exact hdue.pending_report_pullable j row inc h0 hno }
  refine ⟨s', row', hslot', ⟨hrows', hrec'⟩, hnb', hdue', rfl, ?_⟩
  intro himp
  rcases himp (Or.inl rfl) hhold huna with h1 | h2 | h3
  · exact h1 hdef
  · exact h2 rfl
  · exact absurd h3 (Nat.not_le_of_lt hfar)

/-- Formal obstruction for `OfferRowResidual.rto_gap` when `¬ HasFourTuple row.state`:
given any state satisfying `RowsInvPlus` + `NotBeforeInv` + `DueInv` with a
`Closed` slot having `owes = false` and
`(effNow s now).val + max 1000 row.rtt.rto.val < seq.FAR.val`, perturbing ONLY
that slot's `send.una := 0`, `send.max := 1`, `ecn.timer_hold := false`, and
`sacked.len := 0` preserves `RowsInvPlus`, `NotBeforeInv`, and `DueInv` while
falsifying `OfferRowResidual.rto_gap`. -/
theorem rto_gap_obstructed_of_not_four
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (now : U64) {i : Usize} {row : conn.Conn Bf Rn}
    (hrows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l)
    (hdue : DueInv mem laws s cs l)
    (hrec : RecordsInv laws s cs)
    (hslot : SlotSome mem s i row)
    (hclosed : row.state = .Closed)
    (hfar : (effNow s now).val + max 1000 row.rtt.rto.val < seq.FAR.val) :
    ∃ s' row',
      SlotSome mem s' i row' ∧
      RowsInvPlus mem laws config key s' cs l ∧
      NotBeforeInv mem laws s' cs l ∧
      DueInv mem laws s' cs l ∧
      ¬ HasFourTuple row'.state ∧
      ¬ ((row'.owes = true ∨ ¬ HasFourTuple row'.state) →
          row'.ecn.timer_hold = false → row'.send.una.val < row'.send.max.val →
          (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∨
          row'.timers.retransmit ≠ seq.FAR ∨
          seq.FAR.val ≤ (effNow s' now).val + max 1000 row'.rtt.rto.val) := by
  let row' : conn.Conn Bf Rn :=
    { row with
      sacked := { row.sacked with len := 0#usize },
      incarnation :=
        { row.incarnation with
          send := { row.incarnation.send with una := 0#u64, max := 1#u64 },
          ecn := { row.incarnation.ecn with timer_hold := false } } }
  obtain ⟨back, hwrite, hcnt, hread_eq, hslot'⟩ := slot_replace_setup mem laws (row' := row') hslot
  let s' : Tcp M Bf Rn Rw Ow := { s with rows := back (some row') }
  obtain ⟨_, hw_wake, hw_def⟩ :=
    (hrows.slot_wf i row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.1 hclosed
  have hret_far : row.timers.retransmit = seq.FAR := by
    have hweq := hnb.timers_wake_eq i row hslot
    rw [hw_wake] at hweq
    have hfar_val : seq.FAR.val = 2 ^ 64 - 1 := TcpLayerTopRowPath.far_val
    have hb : row.timers.retransmit.val < 2 ^ 64 := by simpa using row.timers.retransmit.hBounds
    apply UScalar.eq_of_val_eq
    omega
  have hslot_cases : ∀ j r0, SlotSome mem s' j r0 →
      (j ≠ i ∧ SlotSome mem s j r0) ∨ (j = i ∧ r0 = row') := by
    intro j r0 ⟨n, hn, hlt, hr⟩
    change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row')) j = ok (some r0) at hr
    rw [hread_eq j] at hr
    by_cases hj : j = i
    · subst hj; rw [ite_eq_left rfl] at hr
      exact Or.inr ⟨rfl, (Option.some.inj (TcpLayerArrive.ok_inj hr)).symm⟩
    · rw [ite_eq_right hj] at hr
      exact Or.inl ⟨hj, n, by rw [← hcnt]; exact hn, hlt, hr⟩
  have hact_cases : ∀ j r0 inc, ActiveRowInc mem laws s' cs l j r0 inc →
      j ≠ i ∧ ActiveRowInc mem laws s cs l j r0 inc := by
    intro j r0 inc ⟨hs, hneC, hlast, hm⟩
    rcases hslot_cases j r0 hs with ⟨hj, hs0⟩ | ⟨rfl, rfl⟩
    · exact ⟨hj, hs0, hneC, hlast, hm⟩
    · exact absurd hclosed hneC
  have howns : ∀ nm inc, ActiveRowOwns mem laws s l nm inc → ActiveRowOwns mem laws s' l nm inc := by
    intro nm inc ⟨j, r0, ⟨n, hn, hlt, hr⟩, hneC, hid, hm⟩
    by_cases hj : j = i
    · subst hj
      obtain ⟨_, _, _, hread_i⟩ := hslot
      rw [hread_i] at hr
      have hreq : row = r0 := Option.some.inj (TcpLayerArrive.ok_inj hr)
      subst hreq
      exact absurd hclosed hneC
    · refine ⟨j, r0, ⟨n, by rw [hcnt]; exact hn, hlt, ?_⟩, hneC, hid, hm⟩
      change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row')) j = ok (some r0)
      rw [hread_eq j, ite_eq_right hj, hr]
  have hnf' : ¬ HasFourTuple row'.state := by
    change ¬ HasFourTuple row.state
    rw [hclosed]
    exact fun h => h
  have hcold_tx : coldTx row' = true → coldTx row = true := by
    unfold coldTx
    dsimp only [row']
    cases hth : row.ecn.timer_hold
    · intro h; exact h
    · intro _; simp
  have hcold_rx : coldRx row' = true → coldRx row = true := by
    by_cases hsk : 0 < row.sacked.len.val
    · intro _; unfold coldRx; simp [hsk]
    · by_cases hth : row.ecn.timer_hold = true
      · intro _; unfold coldRx; simp [hth]
      · have hthf : row.ecn.timer_hold = false := Bool.eq_false_iff.mpr hth
        have h0 : decide (0 < (0#usize).val) = false := by decide
        have h0' : decide (0 < row.sacked.len.val) = false := decide_eq_false hsk
        have hsc : row'.send_cold = row.send_cold := rfl
        have hcg : row'.congestion = row.congestion := rfl
        have hrp : row'.reopen = row.reopen := rfl
        have hrt : row'.retrans = row.retrans := rfl
        have hag : row'.agreed = row.agreed := rfl
        have hst : row'.settings = row.settings := rfl
        have hrc : row'.recv_cold = row.recv_cold := rfl
        have hsk' : row'.sacked.len = 0#usize := rfl
        have hth' : row'.ecn.timer_hold = false := rfl
        intro h
        unfold coldRx at h ⊢
        rw [hsc, hcg, hsk', hrp, hrt, hth', hag, hst, hrc, h0] at h
        rw [h0', hthf]
        exact h
  have hrows' : RowsInv mem laws config key s' cs l :=
    { count_ok := by
        obtain ⟨n, hn, hle⟩ := hrows.count_ok
        exact ⟨n, by change mem.fictionet_corelayerRowsSelf_RowsConnInst.count (back (some row')) = _; rw [hcnt]; exact hn, hle⟩
      gen_mono := fun j r0 g hs hnm => by
        rcases hslot_cases j r0 hs with ⟨_, hs0⟩ | ⟨rfl, rfl⟩
        · exact hrows.gen_mono j r0 g hs0 hnm
        · exact hrows.gen_mono j row g hslot hnm
      cold_mask_sound := fun j r0 hs => by
        rcases hslot_cases j r0 hs with ⟨_, hs0⟩ | ⟨rfl, rfl⟩
        · exact hrows.cold_mask_sound j r0 hs0
        · obtain ⟨htx, hrx⟩ := hrows.cold_mask_sound j row hslot
          exact ⟨fun h => htx (hcold_tx h), fun h => hrx (hcold_rx h)⟩
      live_no_reset := fun j r0 hs hnc => by
        rcases hslot_cases j r0 hs with ⟨_, hs0⟩ | ⟨rfl, rfl⟩
        · exact hrows.live_no_reset j r0 hs0 hnc
        · exact absurd hclosed hnc
      live_no_close_report := fun j r0 hs hnc => by
        rcases hslot_cases j r0 hs with ⟨_, hs0⟩ | ⟨rfl, rfl⟩
        · exact hrows.live_no_close_report j r0 hs0 hnc
        · exact absurd hclosed hnc
      est_fin_none := fun j r0 hs hest => by
        rcases hslot_cases j r0 hs with ⟨_, hs0⟩ | ⟨rfl, rfl⟩
        · exact hrows.est_fin_none j r0 hs0 hest
        · change row.state = .Established at hest; rw [hclosed] at hest; cases hest
      rx_shift_eq := fun j r0 hs => by
        rcases hslot_cases j r0 hs with ⟨_, hs0⟩ | ⟨rfl, rfl⟩
        · exact hrows.rx_shift_eq j r0 hs0
        · exact hrows.rx_shift_eq j row hslot
      retrans_limits_wf := fun j r0 hs => by
        rcases hslot_cases j r0 hs with ⟨_, hs0⟩ | ⟨rfl, rfl⟩
        · exact hrows.retrans_limits_wf j r0 hs0
        · exact hrows.retrans_limits_wf j row hslot
      syn_una_iss_sync := fun j r0 hs hf => by
        rcases hslot_cases j r0 hs with ⟨_, hs0⟩ | ⟨rfl, rfl⟩
        · exact hrows.syn_una_iss_sync j r0 hs0 hf
        · exact absurd hf hnf'
      ts_offset_sync := fun j r0 hs hf => by
        rcases hslot_cases j r0 hs with ⟨_, hs0⟩ | ⟨rfl, rfl⟩
        · exact hrows.ts_offset_sync j r0 hs0 hf
        · exact absurd hf hnf'
      receive_shift_sync := fun j r0 hs hf => by
        rcases hslot_cases j r0 hs with ⟨_, hs0⟩ | ⟨rfl, rfl⟩
        · exact hrows.receive_shift_sync j r0 hs0 hf
        · exact absurd hf hnf'
      pre_sync_clean := fun j r0 hs => by
        rcases hslot_cases j r0 hs with ⟨_, hs0⟩ | ⟨rfl, rfl⟩
        · exact hrows.pre_sync_clean j r0 hs0
        · obtain ⟨hc, _, _⟩ := hrows.pre_sync_clean j row hslot
          refine ⟨fun h => hc h, fun hl => ?_, fun hs0 => ?_⟩
          · change row.state = .Listen at hl; rw [hclosed] at hl; cases hl
          · change row.state = .SynSent at hs0; rw [hclosed] at hs0; cases hs0
      send_max_le_buf := fun j r0 hs hf => by
        rcases hslot_cases j r0 hs with ⟨_, hs0⟩ | ⟨rfl, rfl⟩
        · exact hrows.send_max_le_buf j r0 hs0 hf
        · exact absurd hf hnf'
      reopen_no_syn_data := hrows.reopen_no_syn_data
      listen_start_clean := hrows.listen_start_clean
      all_syns_ws := hrows.all_syns_ws
      slot_wf := fun j r0 hs => by
        rcases hslot_cases j r0 hs with ⟨_, hs0⟩ | ⟨rfl, rfl⟩
        · exact hrows.slot_wf j r0 hs0
        · obtain ⟨w1, w2, w3, w4, w5, w6, _, w8, w9, w10, w11, w12, w13, w14, _, _⟩ :=
            hrows.slot_wf j row hslot
          refine ⟨w1, w2, w3, w4, w5, w6, ?_, w8, w9, w10, w11, w12, w13, w14,
            (fun hl => by exfalso; change row.state = .Listen at hl; rw [hclosed] at hl; injection hl),
            (fun hf => absurd hf hnf')⟩
          refine ⟨Nat.zero_le _, ?_, ?_⟩
          · change TcpProtoSpec.SackRecovery.Apart []
            trivial
          · intro x hx
            change x ∈ TcpLayerSackInv.boardOf _ 0#usize at hx
            simp [TcpLayerSackInv.boardOf] at hx
      closed_inc_ended := fun nm hnm inc hcs hnot =>
        hrows.closed_inc_ended nm hnm inc hcs (fun hown => hnot (howns nm inc hown))
      unique_tcb := fun j1 j2 r1 r2 hne hs1 hs2 hf1 hf2 => by
        rcases hslot_cases j1 r1 hs1 with ⟨_, h1⟩ | ⟨rfl, rfl⟩ <;>
        rcases hslot_cases j2 r2 hs2 with ⟨_, h2⟩ | ⟨rfl, rfl⟩
        · exact hrows.unique_tcb j1 j2 r1 r2 hne h1 h2 hf1 hf2
        · exact absurd hf2 hnf'
        · exact absurd hf1 hnf'
        · exact absurd hf1 hnf'
      unique_listen := fun j1 j2 r1 r2 hne hs1 hs2 hl1 hl2 => by
        rcases hslot_cases j1 r1 hs1 with ⟨_, h1⟩ | ⟨rfl, rfl⟩ <;>
        rcases hslot_cases j2 r2 hs2 with ⟨_, h2⟩ | ⟨rfl, rfl⟩
        · exact hrows.unique_listen j1 j2 r1 r2 hne h1 h2 hl1 hl2
        · change row.state = .Listen at hl2; rw [hclosed] at hl2; cases hl2
        · change row.state = .Listen at hl1; rw [hclosed] at hl1; cases hl1
        · exact absurd rfl hne
      reopen_saved_sync := fun j r0 inc hact =>
        hrows.reopen_saved_sync j r0 inc (hact_cases j r0 inc hact).2 }
  have hrec' : RecordsInv laws s' cs :=
    recordsInv_replace mem hrec hslot hwrite rfl fun _ =>
      { last := fun _ _ => rowRecords_of_not_four hnf'
        saved := SavedEst.of_not_four hnf' }
  have hnb' : NotBeforeInv mem laws s' cs l :=
    { rto_floor := fun j r0 inc hact => hnb.rto_floor j r0 inc (hact_cases j r0 inc hact).2
      persist_floor := fun j r0 inc hact => hnb.persist_floor j r0 inc (hact_cases j r0 inc hact).2
      persist_at_una := fun j r0 inc hact => hnb.persist_at_una j r0 inc (hact_cases j r0 inc hact).2
      time_wait_exact := fun j r0 inc hact => hnb.time_wait_exact j r0 inc (hact_cases j r0 inc hact).2
      time_wait_only := fun j r0 hs => by
        rcases hslot_cases j r0 hs with ⟨_, hs0⟩ | ⟨rfl, rfl⟩
        · exact hnb.time_wait_only j r0 hs0
        · exact hnb.time_wait_only j row hslot
      user_timeout_valid := fun j r0 hs hut => by
        rcases hslot_cases j r0 hs with ⟨_, hs0⟩ | ⟨rfl, rfl⟩
        · exact hnb.user_timeout_valid j r0 hs0 hut
        · obtain ⟨_, hf, _⟩ := hnb.user_timeout_valid j row hslot hut
          exact absurd hf hnf'
      idle_positive_and_eligible := fun j r0 hs hi => by
        rcases hslot_cases j r0 hs with ⟨_, hs0⟩ | ⟨rfl, rfl⟩
        · exact hnb.idle_positive_and_eligible j r0 hs0 hi
        · obtain ⟨helig, hrest⟩ := hnb.idle_positive_and_eligible j row hslot hi
          refine ⟨?_, hrest⟩
          rcases helig with ⟨hidle, hor⟩
          refine ⟨hidle, ?_⟩
          rcases hor with ⟨a, b, c, hst, _⟩ | ⟨a, b, hf, _⟩
          · rcases hst with h1 | h1 | h1
            · rw [hclosed] at h1; cases h1
            · rw [hclosed] at h1; cases h1
            · rw [hclosed] at h1; cases h1
          · exact absurd hf hnf'
      idle_deadlines_exact := fun j r0 hs => by
        rcases hslot_cases j r0 hs with ⟨_, hs0⟩ | ⟨rfl, rfl⟩
        · exact hnb.idle_deadlines_exact j r0 hs0
        · have hide := hnb.idle_deadlines_exact j row hslot
          refine ⟨hide.1, hide.2.1, hide.2.2.1, fun hon => ?_⟩
          obtain ⟨hka, hut⟩ := hide.2.2.2 hon
          refine ⟨?_, ?_⟩
          · rw [hka]
            unfold keepAliveDeadline
            simp [row', hclosed]
          · rw [hut]
            unfold userTimeoutDeadline
            simp [row', hclosed]
      rtt_min_floor := fun j r0 hs => by
        rcases hslot_cases j r0 hs with ⟨_, hs0⟩ | ⟨rfl, rfl⟩
        · exact hnb.rtt_min_floor j r0 hs0
        · exact hnb.rtt_min_floor j row hslot
      timers_wake_eq := fun j r0 hs => by
        rcases hslot_cases j r0 hs with ⟨_, hs0⟩ | ⟨rfl, rfl⟩
        · exact hnb.timers_wake_eq j r0 hs0
        · exact hnb.timers_wake_eq j row hslot }
  have hdue' : DueInv mem laws s' cs l :=
    { owed_conn_replies := fun j r0 inc hact => hdue.owed_conn_replies j r0 inc (hact_cases j r0 inc hact).2
      active_open_syn_due := fun j r0 inc hact => hdue.active_open_syn_due j r0 inc (hact_cases j r0 inc hact).2
      ack_deadline_armed := fun j r0 inc idx rx hact => hdue.ack_deadline_armed j r0 inc idx rx (hact_cases j r0 inc hact).2
      unacked_rto_armed := fun j r0 inc t0 hact => hdue.unacked_rto_armed j r0 inc t0 (hact_cases j r0 inc hact).2
      zwp_armed := fun j r0 inc b hact => hdue.zwp_armed j r0 inc b (hact_cases j r0 inc hact).2
      fin_queued_progress := fun j r0 inc hact => hdue.fin_queued_progress j r0 inc (hact_cases j r0 inc hact).2
      fin_queued_ready := fun j r0 inc hact => hdue.fin_queued_ready j r0 inc (hact_cases j r0 inc hact).2
      unsent_progress := fun j r0 inc hact => hdue.unsent_progress j r0 inc (hact_cases j r0 inc hact).2
      pending_reset_tracked := fun j r0 hs hrst => by
        rcases hslot_cases j r0 hs with ⟨_, hs0⟩ | ⟨rfl, rfl⟩
        · exact hdue.pending_reset_tracked j r0 hs0 hrst
        · exact hdue.pending_reset_tracked j row hslot hrst
      pending_report_pullable := fun j r0 inc hact => hdue.pending_report_pullable j r0 inc (hact_cases j r0 inc hact).2 }
  refine ⟨s', row', hslot', ⟨hrows', hrec'⟩, hnb', hdue', hnf', ?_⟩
  intro himp
  have hlt : row'.send.una.val < row'.send.max.val := by
    change (0#u64).val < (1#u64).val
    decide
  rcases himp (Or.inr hnf') rfl hlt with h1 | h2 | h3
  · exact h1 hw_def
  · exact h2 hret_far
  · exact absurd h3 (Nat.not_le_of_lt hfar)

/-- Formal obstruction for `OfferRowResidual.seat_reduced`:
given any state satisfying `RowsInvPlus` + `NotBeforeInv` + `DueInv` with a
`SynSent`/`SynReceived` slot having `isn = .Due`, `send.max = send.iss`, and
`seq.CYCLE.val < row.send.iss.val`, perturbing ONLY `ecn.reduced_until := seq.CYCLE`
preserves `RowsInvPlus`, `NotBeforeInv`, and `DueInv` while making
`row'.ecn.reduced_until.val < seq.CYCLE.val` false. -/
theorem seat_reduced_obstructed_of_inv
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {i : Usize} {row : conn.Conn Bf Rn}
    (hrows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l)
    (hdue : DueInv mem laws s cs l)
    (hrec : RecordsInv laws s cs)
    (hslot : SlotSome mem s i row)
    (hisn : row.isn = .Due)
    (hst : row.state = .SynSent ∨ row.state = .SynReceived)
    (hmax : row.send.max = row.send.iss)
    (hcyc : seq.CYCLE.val < row.send.iss.val) :
    ∃ s' row',
      SlotSome mem s' i row' ∧
      RowsInvPlus mem laws config key s' cs l ∧
      NotBeforeInv mem laws s' cs l ∧
      DueInv mem laws s' cs l ∧
      row'.isn = .Due ∧
      (row'.state = .SynSent ∨ row'.state = .SynReceived) ∧
      row'.send.max = row'.send.iss ∧
      ¬ (row'.ecn.reduced_until.val < seq.CYCLE.val) := by
  let row' : conn.Conn Bf Rn :=
    { row with
      incarnation :=
        { row.incarnation with
          ecn := { row.incarnation.ecn with reduced_until := seq.CYCLE } } }
  obtain ⟨back, hwrite, hcnt, hread_eq, hslot'⟩ := slot_replace_setup mem laws (row' := row') hslot
  let s' : Tcp M Bf Rn Rw Ow := { s with rows := back (some row') }
  have hfour : HasFourTuple row.state := synOrRecv_hasFourTuple hst
  have hneC : row.state ≠ .Closed := by intro h; rw [h] at hfour; exact hfour
  obtain ⟨_, hiss_una, _⟩ := (hrows.slot_wf i row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hfour
  have hmax_val : row.send.max.val = row.send.iss.val := congrArg UScalar.val hmax
  have hmatch_fwd : ∀ nm inc,
      RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row' inc := by
    intro nm inc hm
    refine TcpLayerTopFrame.rowMatchesInc_row_step hm [.ecnState] ?_ ?_
    · intro p hp
      cases p <;>
        first
          | (exfalso; exact hp (by decide))
          | exact Nat.le_refl _
          | exact ⟨rfl, rfl⟩
          | exact ⟨rfl, rfl, rfl⟩
          | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          | rfl
    · intro f hf
      cases f with
      | ecn_sync =>
        intro hfour'
        obtain ⟨h1, h2, h3, h4, h5, h6, _, h8, h9, _, _⟩ := hm.ecn_sync hfour'
        refine ⟨h1, h2, h3, h4, h5, h6, ?_, h8, h9, ?_, ?_⟩
        · intro hor
          exfalso
          rcases hor with hlt | hle
          · change row.send.una.val < seq.CYCLE.val at hlt; omega
          · change row.send.max.val ≤ seq.CYCLE.val at hle; omega
        · intro hor
          exfalso
          rcases hor with hlt | hle
          · change row.send.una.val < seq.CYCLE.val at hlt; omega
          · change row.send.max.val ≤ seq.CYCLE.val at hle; omega
        · change seq.CYCLE.val ≤ row.send.max.val
          omega
      | _ => exact absurd hf (by decide)
  have hact_repl :
      (∀ j r0 inc, ActiveRowInc mem laws s' cs l j r0 inc →
        (j ≠ i ∧ ActiveRowInc mem laws s cs l j r0 inc) ∨
        (j = i ∧ r0 = row' ∧ ActiveRowInc mem laws s cs l i row inc)) ∧
      (∀ nm inc, ActiveRowOwns mem laws s l nm inc → ActiveRowOwns mem laws s' l nm inc) := by
    constructor
    · intro j r0 inc ⟨⟨n, hn, hlt, hr⟩, hneC', hlast, hm⟩
      change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row')) j = ok (some r0) at hr
      rw [hread_eq j] at hr
      by_cases hj : j = i
      · subst hj
        rw [ite_eq_left rfl] at hr
        have hreq : r0 = row' := (Option.some.inj (TcpLayerArrive.ok_inj hr)).symm
        subst hreq
        obtain ⟨inc0, hlast0, hm0⟩ := matched_of_rowsInv mem hrows hslot hfour
        have hid : slotRecordId j row' = slotRecordId j row := rfl
        rw [hid, hlast0] at hlast
        obtain rfl := Option.some.inj hlast
        exact Or.inr ⟨rfl, rfl, hslot, hneC, hlast0, hm0⟩
      · rw [ite_eq_right hj] at hr
        exact Or.inl ⟨hj, ⟨n, by rw [← hcnt]; exact hn, hlt, hr⟩, hneC', hlast, hm⟩
    · intro nm inc ⟨j, r0, ⟨n, hn, hlt, hr⟩, hneC', hid, hm⟩
      by_cases hj : j = i
      · subst hj
        obtain ⟨_, _, _, hread_i⟩ := hslot
        rw [hread_i] at hr
        have hreq : row = r0 := Option.some.inj (TcpLayerArrive.ok_inj hr)
        subst hreq
        refine ⟨j, row', ⟨n, by rw [hcnt]; exact hn, hlt, ?_⟩, hneC, hid, hmatch_fwd nm inc hm⟩
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row')) j = ok (some row')
        rw [hread_eq j, ite_eq_left rfl]
      · refine ⟨j, r0, ⟨n, by rw [hcnt]; exact hn, hlt, ?_⟩, hneC', hid, hm⟩
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row')) j = ok (some r0)
        rw [hread_eq j, ite_eq_right hj, hr]
  have hslot_cases : ∀ j r0, SlotSome mem s' j r0 →
      (j ≠ i ∧ SlotSome mem s j r0) ∨ (j = i ∧ r0 = row') := by
    intro j r0 ⟨n, hn, hlt, hr⟩
    change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row')) j = ok (some r0) at hr
    rw [hread_eq j] at hr
    by_cases hj : j = i
    · subst hj; rw [ite_eq_left rfl] at hr
      exact Or.inr ⟨rfl, (Option.some.inj (TcpLayerArrive.ok_inj hr)).symm⟩
    · rw [ite_eq_right hj] at hr
      exact Or.inl ⟨hj, n, by rw [← hcnt]; exact hn, hlt, hr⟩
  have hrows' : RowsInv mem laws config key s' cs l :=
    { count_ok := by
        obtain ⟨n, hn, hle⟩ := hrows.count_ok
        exact ⟨n, by change mem.fictionet_corelayerRowsSelf_RowsConnInst.count (back (some row')) = _; rw [hcnt]; exact hn, hle⟩
      gen_mono := fun j r0 g hs hnm => by
        rcases hslot_cases j r0 hs with ⟨_, hs0⟩ | ⟨rfl, rfl⟩
        · exact hrows.gen_mono j r0 g hs0 hnm
        · exact hrows.gen_mono j row g hslot hnm
      cold_mask_sound := fun j r0 hs => by
        rcases hslot_cases j r0 hs with ⟨_, hs0⟩ | ⟨rfl, rfl⟩
        · exact hrows.cold_mask_sound j r0 hs0
        · exact hrows.cold_mask_sound j row hslot
      live_no_reset := fun j r0 hs => by
        rcases hslot_cases j r0 hs with ⟨_, hs0⟩ | ⟨rfl, rfl⟩
        · exact hrows.live_no_reset j r0 hs0
        · exact hrows.live_no_reset j row hslot
      live_no_close_report := fun j r0 hs => by
        rcases hslot_cases j r0 hs with ⟨_, hs0⟩ | ⟨rfl, rfl⟩
        · exact hrows.live_no_close_report j r0 hs0
        · exact hrows.live_no_close_report j row hslot
      est_fin_none := fun j r0 hs => by
        rcases hslot_cases j r0 hs with ⟨_, hs0⟩ | ⟨rfl, rfl⟩
        · exact hrows.est_fin_none j r0 hs0
        · exact hrows.est_fin_none j row hslot
      rx_shift_eq := fun j r0 hs => by
        rcases hslot_cases j r0 hs with ⟨_, hs0⟩ | ⟨rfl, rfl⟩
        · exact hrows.rx_shift_eq j r0 hs0
        · exact hrows.rx_shift_eq j row hslot
      retrans_limits_wf := fun j r0 hs => by
        rcases hslot_cases j r0 hs with ⟨_, hs0⟩ | ⟨rfl, rfl⟩
        · exact hrows.retrans_limits_wf j r0 hs0
        · exact hrows.retrans_limits_wf j row hslot
      syn_una_iss_sync := fun j r0 hs => by
        rcases hslot_cases j r0 hs with ⟨_, hs0⟩ | ⟨rfl, rfl⟩
        · exact hrows.syn_una_iss_sync j r0 hs0
        · exact hrows.syn_una_iss_sync j row hslot
      ts_offset_sync := fun j r0 hs => by
        rcases hslot_cases j r0 hs with ⟨_, hs0⟩ | ⟨rfl, rfl⟩
        · exact hrows.ts_offset_sync j r0 hs0
        · exact hrows.ts_offset_sync j row hslot
      receive_shift_sync := fun j r0 hs => by
        rcases hslot_cases j r0 hs with ⟨_, hs0⟩ | ⟨rfl, rfl⟩
        · exact hrows.receive_shift_sync j r0 hs0
        · exact hrows.receive_shift_sync j row hslot
      pre_sync_clean := fun j r0 hs => by
        rcases hslot_cases j r0 hs with ⟨_, hs0⟩ | ⟨rfl, rfl⟩
        · exact hrows.pre_sync_clean j r0 hs0
        · exact hrows.pre_sync_clean j row hslot
      send_max_le_buf := fun j r0 hs => by
        rcases hslot_cases j r0 hs with ⟨_, hs0⟩ | ⟨rfl, rfl⟩
        · exact hrows.send_max_le_buf j r0 hs0
        · exact hrows.send_max_le_buf j row hslot
      reopen_no_syn_data := hrows.reopen_no_syn_data
      listen_start_clean := hrows.listen_start_clean
      all_syns_ws := hrows.all_syns_ws
      slot_wf := fun j r0 hs => by
        rcases hslot_cases j r0 hs with ⟨_, hs0⟩ | ⟨rfl, rfl⟩
        · exact hrows.slot_wf j r0 hs0
        · obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, _, w15, w16⟩ :=
            hrows.slot_wf j row hslot
          refine ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13,
            fun hc => absurd hc hneC,
            fun hl => by obtain ⟨hw, inc, hlast, hm, hg⟩ := w15 hl
                         exact ⟨hw, inc, hlast, hmatch_fwd _ inc hm, hg⟩,
            fun hf => by
              obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17,
                b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, inc, hlast, hm, hg⟩ := w16 hf
              exact ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17,
                b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29,
                inc, hlast, hmatch_fwd _ inc hm, hg⟩⟩
      closed_inc_ended := fun nm hnm inc hcs hnot =>
        hrows.closed_inc_ended nm hnm inc hcs (fun hown => hnot (hact_repl.2 nm inc hown))
      unique_tcb := fun j1 j2 r1 r2 hne hs1 hs2 => by
        rcases hslot_cases j1 r1 hs1 with ⟨_, h1⟩ | ⟨rfl, rfl⟩ <;>
        rcases hslot_cases j2 r2 hs2 with ⟨_, h2⟩ | ⟨rfl, rfl⟩
        · exact hrows.unique_tcb j1 j2 r1 r2 hne h1 h2
        · exact hrows.unique_tcb j1 j2 r1 row hne h1 hslot
        · exact hrows.unique_tcb j1 j2 row r2 hne hslot h2
        · exact absurd rfl hne
      unique_listen := fun j1 j2 r1 r2 hne hs1 hs2 => by
        rcases hslot_cases j1 r1 hs1 with ⟨_, h1⟩ | ⟨rfl, rfl⟩ <;>
        rcases hslot_cases j2 r2 hs2 with ⟨_, h2⟩ | ⟨rfl, rfl⟩
        · exact hrows.unique_listen j1 j2 r1 r2 hne h1 h2
        · exact hrows.unique_listen j1 j2 r1 row hne h1 hslot
        · exact hrows.unique_listen j1 j2 row r2 hne hslot h2
        · exact absurd rfl hne
      reopen_saved_sync := fun j r0 inc hact => by
        rcases hact_repl.1 j r0 inc hact with ⟨_, h0⟩ | ⟨rfl, rfl, h0⟩
        · exact hrows.reopen_saved_sync j r0 inc h0
        · exact hrows.reopen_saved_sync j row inc h0 }
  have hrec' : RecordsInv laws s' cs :=
    recordsInv_replace mem hrec hslot hwrite rfl fun hlast =>
      { last := fun inc hi =>
          rowRecords_of_unchanged mem (hlast.last inc hi)
            rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        saved := hlast.saved }
  have hnb' : NotBeforeInv mem laws s' cs l :=
    { rto_floor := fun j r0 inc hact => by
        rcases hact_repl.1 j r0 inc hact with ⟨_, h0⟩ | ⟨rfl, rfl, h0⟩
        · exact hnb.rto_floor j r0 inc h0
        · exact hnb.rto_floor j row inc h0
      persist_floor := fun j r0 inc hact => by
        rcases hact_repl.1 j r0 inc hact with ⟨_, h0⟩ | ⟨rfl, rfl, h0⟩
        · exact hnb.persist_floor j r0 inc h0
        · exact hnb.persist_floor j row inc h0
      persist_at_una := fun j r0 inc hact => by
        rcases hact_repl.1 j r0 inc hact with ⟨_, h0⟩ | ⟨rfl, rfl, h0⟩
        · exact hnb.persist_at_una j r0 inc h0
        · exact hnb.persist_at_una j row inc h0
      time_wait_exact := fun j r0 inc hact => by
        rcases hact_repl.1 j r0 inc hact with ⟨_, h0⟩ | ⟨rfl, rfl, h0⟩
        · exact hnb.time_wait_exact j r0 inc h0
        · exact hnb.time_wait_exact j row inc h0
      time_wait_only := fun j r0 hs => by
        rcases hslot_cases j r0 hs with ⟨_, hs0⟩ | ⟨rfl, rfl⟩
        · exact hnb.time_wait_only j r0 hs0
        · exact hnb.time_wait_only j row hslot
      user_timeout_valid := fun j r0 hs => by
        rcases hslot_cases j r0 hs with ⟨_, hs0⟩ | ⟨rfl, rfl⟩
        · exact hnb.user_timeout_valid j r0 hs0
        · exact hnb.user_timeout_valid j row hslot
      idle_positive_and_eligible := fun j r0 hs => by
        rcases hslot_cases j r0 hs with ⟨_, hs0⟩ | ⟨rfl, rfl⟩
        · exact hnb.idle_positive_and_eligible j r0 hs0
        · exact hnb.idle_positive_and_eligible j row hslot
      idle_deadlines_exact := fun j r0 hs => by
        rcases hslot_cases j r0 hs with ⟨_, hs0⟩ | ⟨rfl, rfl⟩
        · exact hnb.idle_deadlines_exact j r0 hs0
        · exact hnb.idle_deadlines_exact j row hslot
      rtt_min_floor := fun j r0 hs => by
        rcases hslot_cases j r0 hs with ⟨_, hs0⟩ | ⟨rfl, rfl⟩
        · exact hnb.rtt_min_floor j r0 hs0
        · exact hnb.rtt_min_floor j row hslot
      timers_wake_eq := fun j r0 hs => by
        rcases hslot_cases j r0 hs with ⟨_, hs0⟩ | ⟨rfl, rfl⟩
        · exact hnb.timers_wake_eq j r0 hs0
        · exact hnb.timers_wake_eq j row hslot }
  have hdue' : DueInv mem laws s' cs l :=
    { owed_conn_replies := fun j r0 inc hact => by
        rcases hact_repl.1 j r0 inc hact with ⟨_, h0⟩ | ⟨rfl, rfl, h0⟩
        · exact hdue.owed_conn_replies j r0 inc h0
        · exact hdue.owed_conn_replies j row inc h0
      active_open_syn_due := fun j r0 inc hact => by
        rcases hact_repl.1 j r0 inc hact with ⟨_, h0⟩ | ⟨rfl, rfl, h0⟩
        · exact hdue.active_open_syn_due j r0 inc h0
        · exact hdue.active_open_syn_due j row inc h0
      ack_deadline_armed := fun j r0 inc idx rx hact => by
        rcases hact_repl.1 j r0 inc hact with ⟨_, h0⟩ | ⟨rfl, rfl, h0⟩
        · exact hdue.ack_deadline_armed j r0 inc idx rx h0
        · exact hdue.ack_deadline_armed j row inc idx rx h0
      unacked_rto_armed := fun j r0 inc t0 hact => by
        rcases hact_repl.1 j r0 inc hact with ⟨_, h0⟩ | ⟨rfl, rfl, h0⟩
        · exact hdue.unacked_rto_armed j r0 inc t0 h0
        · exact hdue.unacked_rto_armed j row inc t0 h0
      zwp_armed := fun j r0 inc b hact => by
        rcases hact_repl.1 j r0 inc hact with ⟨_, h0⟩ | ⟨rfl, rfl, h0⟩
        · exact hdue.zwp_armed j r0 inc b h0
        · exact hdue.zwp_armed j row inc b h0
      fin_queued_progress := fun j r0 inc hact => by
        rcases hact_repl.1 j r0 inc hact with ⟨_, h0⟩ | ⟨rfl, rfl, h0⟩
        · exact hdue.fin_queued_progress j r0 inc h0
        · exact hdue.fin_queued_progress j row inc h0
      fin_queued_ready := fun j r0 inc hact => by
        rcases hact_repl.1 j r0 inc hact with ⟨_, h0⟩ | ⟨rfl, rfl, h0⟩
        · exact hdue.fin_queued_ready j r0 inc h0
        · exact hdue.fin_queued_ready j row inc h0
      unsent_progress := fun j r0 inc hact => by
        rcases hact_repl.1 j r0 inc hact with ⟨_, h0⟩ | ⟨rfl, rfl, h0⟩
        · exact hdue.unsent_progress j r0 inc h0
        · exact hdue.unsent_progress j row inc h0
      pending_reset_tracked := fun j r0 hs => by
        rcases hslot_cases j r0 hs with ⟨_, hs0⟩ | ⟨rfl, rfl⟩
        · exact hdue.pending_reset_tracked j r0 hs0
        · exact hdue.pending_reset_tracked j row hslot
      pending_report_pullable := fun j r0 inc hact => by
        rcases hact_repl.1 j r0 inc hact with ⟨_, h0⟩ | ⟨rfl, rfl, h0⟩
        · exact hdue.pending_report_pullable j r0 inc h0
        · exact hdue.pending_report_pullable j row inc h0 }
  refine ⟨s', row', hslot', ⟨hrows', hrec'⟩, hnb', hdue', hisn, hst, hmax, ?_⟩
  change ¬ (seq.CYCLE.val < seq.CYCLE.val)
  exact Nat.lt_irrefl _

end Obstructions

section NativeCounterexamples

variable {B E : Type}
  (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Native counterexample witness for `OfferRowResidual.seat_urgent`:
calling `SEND` of `0` bytes with `urgent = true` on a `SynSent` row
(`send_buffer.len = 0#usize`, `isn = .Due`, `send.max = send.iss`) succeeds,
leaves `row'.incarnation.send_cold.urgent_active = false`, and whenever a
matching log has `urgentEndOffset (entries inc.log) = some 0`, `0 < 0` in the
consequent of `OfferRowResidual.seat_urgent` is false. -/
theorem seat_urgent_zero_native_counterexample
    (lwB : PoolProofs.Lawful bR bM) (row : conn.Conn B E)
    (hRing : RingWf lwB row.send_buffer)
    (hEmpty : row.send_buffer.len = 0#usize)
    (hFin : row.incarnation.send.fin = .None)
    (hSynSent : row.state = .SynSent)
    (hDue : row.incarnation.isn = .Due)
    (hMaxIss : row.incarnation.send.max = row.incarnation.send.iss) :
    ∃ row',
      user.Conn.send_written_urgent bR bM eR eM row 0#usize true =
        ok (core.result.Result.Ok (), row') ∧
      row'.incarnation.isn = .Due ∧
      row'.state = .SynSent ∧
      row'.incarnation.send.max = row'.incarnation.send.iss ∧
      row'.incarnation.send_cold.urgent_active = false ∧
      ¬ (0 < (0 : Nat)) := by
  obtain ⟨row', hcall, hisn, hst, hsend, hurgent⟩ :=
    send_written_urgent_zero_inactive bR bM eR eM lwB row hRing hEmpty hFin hSynSent
  refine ⟨row', hcall, hisn ▸ hDue, hst, ?_, hurgent, Nat.lt_irrefl 0⟩
  rw [hsend]
  exact hMaxIss

/-- Native counterexample witness for `OfferRowResidual.denied_syn_next`:
on a `SynReceived` row (`state ≠ .SynSent`) with `send.una = send.iss`,
`send.una < send.max`, `(cold_mask &&& COLD_DEFERRED) = 0`,
`R1_RETRANSMISSIONS < retransmissions`, and `now - una_since < r2_syn_ms`,
`output.Conn.retransmit_timeout` produces a successor `row'` satisfying every
hypothesis of `OfferRowResidual.denied_syn_next` while setting
`row'.incarnation.send.next = row'.incarnation.send.iss`. -/
theorem denied_syn_next_synRecv_native_counterexample
    (row : conn.Conn B E) (now : U64)
    (hRecv : row.state = .SynReceived)
    (hDef : (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (hUnaIss : row.send.una = row.send.iss)
    (hUnaLtMax : row.send.una.val < row.send.max.val)
    (hDiff : row.send.max.val - row.send.una.val ≤ 1073741826)
    (hMss : row.congestion.mss.val ≤ 65535)
    (hCfg : row.rtt_config = { granularity := 1#u64, initial_rto := 1000#u64,
                               minimum := 1000#u64, maximum := some 60000#u64 })
    (hValid : (RttProofs.config row.rtt_config).Valid)
    (hBounded : (RttProofs.tcp row.rtt).Bounded)
    (hRtoLo : 1000 ≤ row.rtt.rto.val) (hRtoHi : row.rtt.rto.val ≤ 60000)
    (hSince : row.retrans.una_since.val < seq.FAR.val)
    (hR1 : conn.R1_RETRANSMISSIONS.val < row.retrans.retransmissions.val)
    (hR2NotDue : now.val - row.retrans.una_since.val < row.retrans.r2_syn_ms.val) :
    ∃ row',
      output.Conn.retransmit_timeout bR bM eR eM row now = ok row' ∧
      (row'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∧
      row'.send.una.val < row'.send.max.val ∧
      ¬ (row'.send.una ≠ row'.send.iss ∧ row'.send.window = 0#u64 ∧
          row'.incarnation.probe_answered = conn.Answered.Yes) ∧
      conn.R1_RETRANSMISSIONS.val < row'.retrans.retransmissions.val ∧
      row'.state ≠ .SynSent ∧
      row'.send.next = row'.send.iss := by
  have hunaLe : row.send.una.val ≤ row.send.max.val := Nat.le_of_lt hUnaLtMax
  obtain ⟨row', hcall, _, hnotR2⟩ :=
    retransmit_timeout_spec bR bM eR eM row now hunaLe hDiff hMss hCfg hValid hBounded hRtoLo hRtoHi
  have hsyn : decide (row.send.una = row.send.iss) = true := decide_eq_true hUnaIss
  have hzwp : (!decide (row.send.una = row.send.iss) && (row.send.window == 0#u64)) = false := by
    rw [hsyn]; rfl
  have hzwp' : (!true && (row.send.window == 0#u64)) = false := rfl
  have hNotHit : ¬ (
      (if (!decide (row.send.una = row.send.iss) && (row.send.window == 0#u64)) = true
        then row.retrans.probe_since else row.retrans.una_since).val < seq.FAR.val ∧
      conn.R1_RETRANSMISSIONS.val < (rtoExpiryCount row).val ∧
      (if decide (row.send.una = row.send.iss) = true
        then row.retrans.r2_syn_ms else row.settings.r2_ms).val < seq.FAR.val ∧
      (if decide (row.send.una = row.send.iss) = true
        then row.retrans.r2_syn_ms else row.settings.r2_ms).val ≤
        now.val - (if (!decide (row.send.una = row.send.iss) && (row.send.window == 0#u64)) = true
          then row.retrans.probe_since else row.retrans.una_since).val ∧
      ¬ (row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64 ∧
          row.incarnation.probe_answered = conn.Answered.Yes)) := by
    rintro ⟨_, _, _, hle, _⟩
    rw [hsyn, hzwp'] at hle
    exact absurd hle (Nat.not_le_of_lt hR2NotDue)
  rcases hnotR2 hNotHit with ⟨hEq, _⟩ | ⟨_, hEx⟩
  · exact absurd (congrArg UScalar.val hEq).symm (Nat.ne_of_lt hUnaLtMax)
  · obtain ⟨c', cb', rtt', mask, cwr_owed', red_until', pls', ple',
      next', persist', retrans', hmask, _, _, _, _, _, hnext', _, _, _, _, _, hrow'eq, _⟩ := hEx
    have hnext_eq : next' = row.send.iss := by rw [hnext', hsyn]; rfl
    have hcount_gt : conn.R1_RETRANSMISSIONS.val < (rtoExpiryCount row).val := by
      have helig := rtoExpiryCount_of_eligible row
        (by rw [hzwp]; exact hSince)
        (fun h => h.1 hUnaIss)
      rw [helig]
      have hr1 : conn.R1_RETRANSMISSIONS.val = 3 := by simp [conn.R1_RETRANSMISSIONS]
      have h1 : (1#u8).val = 1 := rfl
      rw [core.num.U8.saturating_add_val_eq, u8_max_val_eq, h1, hr1]
      omega
    have hr1Cond :
        (if (!decide (row.incarnation.send.una = row.incarnation.send.iss) &&
            row.incarnation.send.window == 0#u64) = true
          then row.retrans.probe_since else row.retrans.una_since).val < seq.FAR.val ∧
        conn.R1_RETRANSMISSIONS.val ≤ (rtoExpiryCount row).val ∧
        ¬ (row.incarnation.send.una ≠ row.incarnation.send.iss ∧
          row.incarnation.send.window = 0#u64 ∧
          row.incarnation.probe_answered = conn.Answered.Yes) :=
      ⟨by
          have huna' : row.incarnation.send.una = row.incarnation.send.iss := hUnaIss
          simp only [huna', decide_true, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          exact hSince,
       Nat.le_of_lt hcount_gt, fun h => h.1 hUnaIss⟩
    refine ⟨row', hcall, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hrow'eq]
      exact hmask.trans hDef
    · rw [hrow'eq]
      simp only [hr1Cond]
      exact hUnaLtMax
    · rw [hrow'eq]
      simp only [hr1Cond]
      rintro ⟨hne, -⟩
      exact hne hUnaIss
    · rw [hrow'eq]
      simp only [hr1Cond]
      exact hcount_gt
    · rw [hrow'eq]
      simp only [hr1Cond]
      change row.state ≠ .SynSent; rw [hRecv]; intro h; cases h
    · rw [hrow'eq]
      simp only [hr1Cond]
      exact hnext_eq

/-- Concrete check for zero-octet urgent `SEND` followed by `user.Conn.seat_iss`:
calling `send_written_urgent` with `0` bytes and `urgent = true` on a `SynSent`
row (`send_buffer.len = 0`, `isn = .Due`, `send.max = send.iss`) leaves
`urgent_active = false`, and seating any fresh 32-bit `iss` (`start = seq.CYCLE + iss`)
via `user.Conn.seat_iss` keeps `urgent_active = false`, rebases `send.iss := start`,
and preserves `RowMatchesInc` (in particular `urgent_sync` when
`urgentEndOffset (entries inc.log) = some 0`). -/
theorem seat_iss_zero_urgent_preserves_urgent_sync
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {net : Network} {cfg : LocalConfig}
    (row : conn.Conn B E) (inc : Inc Msg) (iss : U32)
    (hRing : RingWf lwB row.send_buffer)
    (hEmpty : row.send_buffer.len = 0#usize)
    (hFin : row.incarnation.send.fin = .None)
    (hSynSent : row.state = .SynSent)
    (hDue : row.incarnation.isn = .Due)
    (hUnaIss : row.incarnation.send.una = row.incarnation.send.iss)
    (hMaxIss : row.incarnation.send.max = row.incarnation.send.iss)
    (hRed : row.incarnation.ecn.reduced_until.val < seq.CYCLE.val)
    (hShape : ShapeOk (entries inc.log))
    (hEvOk : ∀ pe ∈ withPrefix inc.proto, EventOk net cfg inc.agreed pe)
    (hMatchAfterSend : ∀ row1,
      user.Conn.send_written_urgent bR bM eR eM row 0#usize true =
        ok (core.result.Result.Ok (), row1) →
      RowMatchesInc lwB lwE l nm row1 inc) :
    ∃ row1 seated start,
      user.Conn.send_written_urgent bR bM eR eM row 0#usize true =
        ok (core.result.Result.Ok (), row1) ∧
      seq.CYCLE + (core.convert.num.FromU64U32.from iss) = ok start ∧
      user.Conn.seat_iss bR bM eR eM row1 iss = ok seated ∧
      seated.incarnation.send.iss = start ∧
      seated.incarnation.send_cold.urgent_active = false ∧
      RowMatchesInc lwB lwE l nm seated inc := by
  obtain ⟨row1, hsend, hisn1, hst1, hsend1, hurgent1⟩ :=
    send_written_urgent_zero_inactive bR bM eR eM lwB row hRing hEmpty hFin hSynSent
  have hi_val : (core.convert.num.FromU64U32.from iss).val = iss.val := by
    simp [core.convert.num.FromU64U32.from]
  have hcyc_val : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
  have hlim_val : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
  have hu64_val : U64.max = 2 ^ 64 - 1 := u64_max_eq
  have hiss_bound : iss.val < 2 ^ 32 := by
    have := iss.hBounds
    simpa [UScalarTy.numBits] using this
  have hadd_ok : seq.CYCLE.val + (core.convert.num.FromU64U32.from iss).val ≤ U64.max := by omega
  obtain ⟨start, hstart_ok, hstart_val⟩ :=
    U64.add_spec (x := seq.CYCLE) (y := core.convert.num.FromU64U32.from iss) hadd_ok
  have hseat_ok : user.Conn.seat_iss bR bM eR eM row1 iss = ok
      { row1 with
        incarnation :=
          { row1.incarnation with
            send := { row1.incarnation.send with
              iss := start, una := start, next := start, max := start, wl2 := start },
            congestion := { row1.incarnation.congestion with recover := start },
            isn := conn.Isn.Seated } } := by
    unfold user.Conn.seat_iss
    simp only [lift, bind_ok, hstart_ok, hurgent1, Bool.false_eq_true, ↓reduceIte]
  have hbuf1 : row1.send_buffer.len.val ≤ U64.max - seq.LIMIT.val := by
    have hsb_len : row1.send_buffer.len = 0#usize := by
      unfold user.Conn.send_written_urgent at hsend
      have hne_c : ¬ (row.incarnation.state = conn.State.Closed) := by rw [hSynSent]; decide
      have hne_l : ¬ (row.incarnation.state = conn.State.Listen) := by rw [hSynSent]; decide
      simp only [hne_c, hne_l, hFin, Bool.false_eq_true, ↓reduceIte, bind_ok] at hsend
      obtain ⟨r1, hr1, hsend'⟩ := TcpLayerScoreboard.bind_ok_inv hsend
      have hr1_len : r1.len = 0#usize := by
        unfold ring.Ring.commit at hr1
        have hroom : (0#usize).val ≤ (lwB.view row.send_buffer.storage).length - row.send_buffer.len.val :=
          Nat.zero_le _
        have hlen_val : r1.len.val = row.send_buffer.len.val + (0#usize).val := by
          have := TcpLayerTopDataRing.ring_commit_spec lwB hRing hroom
          obtain ⟨r1', hr1', hlen', _⟩ := this
          rw [hr1] at hr1'
          cases TcpLayerScoreboard.ok_inj hr1'
          exact hlen'
        exact UScalar.eq_of_val_eq (by rw [hlen_val, hEmpty]; rfl)
      obtain ⟨_, _, _, hsend''⟩ := TcpLayerScoreboard.bind_ok_inv hsend'
      -- Extract `row1.send_buffer` directly from the remaining `if urgent` branch.
      cases hrem : (if row.incarnation.send.una >=
          core.num.U64.saturating_add row.incarnation.send.iss 1#u64
          then ok row.incarnation.send.una
          else ok (core.num.U64.saturating_add row.incarnation.send.iss 1#u64)) with
      | ok _ =>
        simp only [lift, bind_ok, ↓reduceIte] at hsend'
        obtain ⟨_, hrow_eq⟩ := Prod.mk.inj (TcpLayerScoreboard.ok_inj hsend')
        rw [← hrow_eq]
        exact hr1_len
      | fail _ => simp at hrem
      | div => simp at hrem
    rw [hsb_len]
    have h0 : (0#usize).val = 0 := rfl
    omega
  have hred1 : row1.incarnation.ecn.reduced_until.val < seq.CYCLE.val := by
    unfold user.Conn.send_written_urgent at hsend
    have hne_c : ¬ (row.incarnation.state = conn.State.Closed) := by rw [hSynSent]; decide
    have hne_l : ¬ (row.incarnation.state = conn.State.Listen) := by rw [hSynSent]; decide
    simp only [hne_c, hne_l, hFin, Bool.false_eq_true, ↓reduceIte, bind_ok] at hsend
    obtain ⟨r1, _, hsend'⟩ := TcpLayerScoreboard.bind_ok_inv hsend
    simp only [lift, bind_ok, ↓reduceIte] at hsend'
    obtain ⟨_, hrow_eq⟩ := Prod.mk.inj (TcpLayerScoreboard.ok_inj hsend')
    rw [← hrow_eq]
    exact hRed
  have hm1 := hMatchAfterSend row1 hsend
  let seated : conn.Conn B E :=
    { row1 with
      incarnation :=
        { row1.incarnation with
          send := { row1.incarnation.send with
            iss := start, una := start, next := start, max := start, wl2 := start },
          congestion := { row1.incarnation.congestion with recover := start },
          isn := conn.Isn.Seated } }
  have hrmi_seated : RowMatchesInc lwB lwE l nm seated inc :=
    TcpLayerTopTimersOfferRow.rmi_seat_syn_iss hm1 hShape hEvOk (Or.inl hst1)
      (by rw [hsend1]; exact hUnaIss) (by rw [hsend1]; exact hMaxIss)
      (by omega) (by omega) (Nat.le_refl _) hred1 hbuf1
      (by
        dsimp only [seated]
        simp only [hurgent1, Bool.false_eq_true, ↓reduceIte])
  exact ⟨row1, seated, start, hsend, hstart_ok, hseat_ok, rfl, hurgent1, hrmi_seated⟩

/-- Concrete check for nonzero active urgent data through `user.Conn.seat_iss`
and emission (`TcpLayerTopTimersRowEmitInputs.emitSendLocal`):
seating a fresh 32-bit `iss` (`start = seq.CYCLE + iss`) on a `SynSent` or
`SynReceived` row with `urgent_active = true`, `urgentEndOffset = some off`,
and `RingWf` preserves `urgent_active = true`, rebases
`seated.send_cold.urgent.val = start.val + 1 + off`, preserves `RowMatchesInc`
(including `urgent_sync`), and yields `sndUp = some (UInt32.ofNat (start.val + 1 + off))`
on non-SYN emission at any `planSeq ∈ [start, start + 1 + off)`. -/
theorem seat_iss_nonzero_urgent_preserves_urgent_sync_and_emit
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {net : Network} {cfg : LocalConfig}
    (row : conn.Conn B E) (inc : Inc Msg) (iss : U32) (off : Nat)
    (hm : RowMatchesInc lwB lwE l nm row inc)
    (hRing : RingWf lwB row.send_buffer)
    (hState : row.state = .SynSent ∨ row.state = .SynReceived)
    (hUnaIss : row.incarnation.send.una = row.incarnation.send.iss)
    (hMaxIss : row.incarnation.send.max = row.incarnation.send.iss)
    (hRed : row.incarnation.ecn.reduced_until.val < seq.CYCLE.val)
    (hShape : ShapeOk (entries inc.log))
    (hEvOk : ∀ pe ∈ withPrefix inc.proto, EventOk net cfg inc.agreed pe)
    (hUrgOff : urgentEndOffset (entries inc.log) = some off)
    (hUrgAct : row.incarnation.send_cold.urgent_active = true) :
    ∃ seated start,
      seq.CYCLE + (core.convert.num.FromU64U32.from iss) = ok start ∧
      user.Conn.seat_iss bR bM eR eM row iss = ok seated ∧
      seated.incarnation.send.iss = start ∧
      seated.incarnation.send_cold.urgent_active = true ∧
      seated.incarnation.send_cold.urgent.val = start.val + 1 + off ∧
      RowMatchesInc lwB lwE l nm seated inc ∧
      ∀ (planSeq : U64) (seg : TcpProtoSpec.Segment),
        seg.header.flags.syn = false →
        start.val ≤ planSeq.val →
        planSeq.val < start.val + 1 + off →
        (TcpLayerTopTimersRowEmitInputs.emitSendLocal inc.agreed inc.proto seated planSeq seg).sndUp =
          some (UInt32.ofNat (start.val + 1 + off)) := by
  have hfour : HasFourTuple row.state := synOrRecv_hasFourTuple hState
  have hi_val : (core.convert.num.FromU64U32.from iss).val = iss.val := by
    simp [core.convert.num.FromU64U32.from]
  have hcyc_val : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
  have hlim_val : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
  have hu64_val : U64.max = 2 ^ 64 - 1 := u64_max_eq
  have hiss_bound : iss.val < 2 ^ 32 := by
    have := iss.hBounds
    simpa [UScalarTy.numBits] using this
  have hadd_ok : seq.CYCLE.val + (core.convert.num.FromU64U32.from iss).val ≤ U64.max := by omega
  obtain ⟨start, hstart_ok, hstart_val⟩ :=
    U64.add_spec (x := seq.CYCLE) (y := core.convert.num.FromU64U32.from iss) hadd_ok
  have hbuf : row.send_buffer.len.val ≤ U64.max - seq.LIMIT.val := by
    have hle : row.send_buffer.len.val ≤ Usize.max / 2 := Nat.le_trans hRing.2.1 hRing.1
    have husize : Usize.max ≤ U64.max := by
      rw [Usize.max_def, U64.max_def]
      rcases System.Platform.numBits_eq with h | h <;> simp [Usize.numBits, U64.numBits, h]
    omega
  have hsub0 : seq.sub0 row.incarnation.send_cold.urgent
      (core.num.U64.saturating_add row.incarnation.send.iss 1#u64) =
      ok (core.num.U64.saturating_sub row.incarnation.send_cold.urgent
        (core.num.U64.saturating_add row.incarnation.send.iss 1#u64)) := by
    unfold seq.sub0
    rfl
  let seated : conn.Conn B E :=
    { row with
      incarnation :=
        { row.incarnation with
          send := { row.incarnation.send with
            iss := start, una := start, next := start, max := start, wl2 := start },
          congestion := { row.incarnation.congestion with recover := start },
          isn := conn.Isn.Seated,
          send_cold :=
            { row.incarnation.send_cold with
              urgent := core.num.U64.saturating_add
                (core.num.U64.saturating_add start 1#u64)
                (core.num.U64.saturating_sub row.incarnation.send_cold.urgent
                  (core.num.U64.saturating_add row.incarnation.send.iss 1#u64)) } } }
  have hseat_ok : user.Conn.seat_iss bR bM eR eM row iss = ok seated := by
    unfold user.Conn.seat_iss
    simp only [lift, bind_ok, hstart_ok, hUrgAct, ↓reduceIte, hsub0, seated]
  have hrmi_seated : RowMatchesInc lwB lwE l nm seated inc :=
    TcpLayerTopTimersOfferRow.rmi_seat_syn_iss hm hShape hEvOk hState hUnaIss hMaxIss
      (by omega) (by omega) (Nat.le_refl _) hRed hbuf
      (by
        dsimp only [seated]
        simp only [hUrgAct, ↓reduceIte])
  have hurg_seated : seated.incarnation.send_cold.urgent.val = start.val + 1 + off := by
    have hu := hrmi_seated.urgent_sync hfour
    rw [hUrgOff] at hu
    exact hu.1 hUrgAct
  refine ⟨seated, start, hstart_ok, hseat_ok, rfl, hUrgAct, hurg_seated, hrmi_seated, ?_⟩
  intro planSeq seg hnsyn hlo hhi
  unfold TcpLayerTopTimersRowEmitInputs.emitSendLocal
  have huna_s : seated.incarnation.send.una.val = start.val := rfl
  simp only [hUrgAct, hnsyn, Bool.not_false, Bool.and_true, huna_s, hurg_seated, hlo, hhi,
    and_self, decide_true, ↓reduceIte]

end NativeCounterexamples

#print axioms seat_reduced_le_max
#print axioms seat_reduced_lt_iss_of_not_reduced
#print axioms seat_urgent_acked_of_rowsInv
#print axioms urgentEndOffset_le_written
#print axioms seat_urgent_off_le_send_buffer
#print axioms seat_urgent_limit_of_buf_bound
#print axioms denied_syn_next_of_iss_lt_una
#print axioms denied_syn_next_of_post_syn_state
#print axioms offerRowResidual_of_gap
#print axioms prepareStep_of_offerGap_plus
#print axioms rto_gap_obstructed_of_owes
#print axioms rto_gap_obstructed_of_not_four
#print axioms seat_reduced_obstructed_of_inv
#print axioms seat_urgent_zero_native_counterexample
#print axioms denied_syn_next_synRecv_native_counterexample
#print axioms seat_iss_zero_urgent_preserves_urgent_sync
#print axioms seat_iss_nonzero_urgent_preserves_urgent_sync_and_emit

end TcpLayerTopTimersOfferRowResidual
