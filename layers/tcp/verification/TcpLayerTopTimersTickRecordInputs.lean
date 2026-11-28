import TcpLayerTopTimersTickRtoOk
import TcpLayerTopRowsInvPlus
import TcpLayerTopRouteFree

/-! # Phase 4: `TickRecordInputs` producers from `RowsInvPlus` (`TcpLayerTopTimersTickRecordInputs`)

Connects `TcpLayerTopRowsInvPlus` (`RowRecovery`, `RowReads`, `RowPathCong`,
`RowSackCong`) and `TcpLayerTopRouteFree` to the three branches of
`TcpLayerTopTimersTickRtoOk.TickRecordInputs`:

1. **`ecnRelease_no_rto_of_rowsInvPlus` (100% discharged from `RowsInvPlus`):**
   On `TickEcnRelease r clk` with `r.retrans.first_handoff = .None`, `SND.UNA = SND.MAX`
   gives `earliestOutstanding = none` and `RowRecovery.handoff_sync` gives
   `deferredRtoOrigin = none`, so `earliestRtoPosition = none` unconditionally.
2. **`synRetryMatches_of_rowsInvPlus_flight` (100% discharged from `RowsInvPlus`
   on in-flight rows `r.send.una.val < r.send.max.val`):**
   `RowRecovery.retry` directly supplies `ordinaryRtoStallSince = some una_since`
   and the saturated `retransmissionTimeouts` count required by `SynRetryMatches`.
3. **`smss_le_smssCap_of_rowsInvPlus` (100% discharged from `TcpTopRel` +
   `HostReads` + `RowsInvPlus`):**
   Combines `TcpLayerTopRouteFree.routeFree_of_kept` with `RowsInvPlus.path` and
   `RowPathCong.smss_le_smssCap` to discharge the `smssCap` bound of `BackoffRetry`.
4. **`rtoStallSince_of_rowRecovery` & `rtoExpiryCount_after_timeout`:**
   Derives `rtoStallSince` (exact `if rtoSince r = seq.FAR then none else some (rtoSince r).val`)
   and the prospective `rtoExpiryCount` saturation formula after `.timerExpired clk.val`
   for both `BackoffRetry` and `R2RetryMatches` on the selected record's incarnation.
5. **`TickRecordResidual` & `tickRecordInputs_of_rowsInvPlus` /
   `timerTickRecordInputs_of_rowsInvPlus`:**
   Packages the exact remaining per-row / interface obligations needed to assemble
   the verbatim `TickRecordInputs laws config key cs i row (effNow s now)` signature
   consumed by `TcpLayerTopAssemblyDischarges`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowsInvPlus (RowsInvPlus TcpTopInvPlus)
open TcpLayerTopTimersTickRto (rtoExpiryCount)
open TcpLayerTopTimersTickRtoShape (TickRtoBackoff RtoR2Hit)
open TcpLayerTopTimersTickRtoCond (rtoSyn rtoZwp rtoSince rtoZwpAnswered)
open TcpLayerTopTimersTickEcnShape (TickEcnRelease)
open TcpLayerTopTimersTickReturnListenStep (SynRetryMatches)
open TcpLayerTopTimersTickCloseR2 (R2RetryMatches R2RetryMatchesCs)
open TcpLayerTopTimersTickRtoOk (TickRecordInputs TickRecordInputsCs TimerResentRange BackoffRetry)

set_option autoImplicit false

namespace TcpLayerTopTimersTickRecordInputs

private theorem min_min_add_one (n m : Nat) : min (min n m + 1) m = min (n + 1) m := by
  omega

private theorem u8_saturating_add_one_val (x : U8) :
    (core.num.U8.saturating_add x 1#u8).val = min (x.val + 1) U8.max := by
  rw [core.num.U8.saturating_add_val_eq]
  simp only [U8.max, UScalar.max, U8.numBits, UScalarTy.numBits]
  have h1 : (1#u8 : U8).val = 1 := rfl
  omega

/-- Any slot with `timers.wake < seq.FAR` in `RowsInv` is in a four-tuple state. -/
theorem hasFourTuple_of_wake_lt_far {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {i : Usize} {r : conn.Conn Bf Rn}
    (rows : RowsInv mem laws config key s cs l)
    (slot : SlotSome mem s i r)
    (wake : r.timers.wake.val < seq.FAR.val) :
    HasFourTuple r.state := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hcl, hli, _⟩ := rows.slot_wf i r slot
  have hnc : r.state ≠ .Closed := fun hc => by
    rw [(hcl hc).2.1] at wake
    exact Nat.lt_irrefl _ wake
  have hnl : r.state ≠ .Listen := fun hl => by
    rw [(hli hl).1] at wake
    exact Nat.lt_irrefl _ wake
  cases hst : r.state <;> first | exact absurd hst hnc | exact absurd hst hnl | trivial

/-- Extract the unique last incarnation and `RowMatchesInc` for a four-tuple slot. -/
theorem rowMatchesInc_of_last {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {i : Usize} {r : conn.Conn Bf Rn} {inc : Inc Msg}
    (rows : RowsInv mem laws config key s cs l)
    (slot : SlotSome mem s i r)
    (four : HasFourTuple r.state)
    (last : (cs (slotRecordId i r)).getLast? = some inc) :
    r.send.iss.val ≤ r.send.una.val ∧
    r.send.una.val ≤ r.send.max.val ∧
    r.send.max.val - r.send.una.val ≤ 1073741826 ∧
    RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i r) r inc := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hft4⟩ := rows.slot_wf i r slot
  obtain ⟨_, issUna, unaNext, nextMax, _, flight, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, inc0, last0, rmi0, _⟩ := hft4 four
  rw [last] at last0
  obtain rfl := Option.some.inj last0
  exact ⟨issUna, unaNext.trans nextMax, flight, rmi0⟩

/-- An established protocol log cannot belong to a `SynSent` row. -/
theorem not_synSent_of_established {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {r : conn.Conn Bf Rn} {inc : Inc Msg}
    (hrm : RowMatchesInc lwB lwE l nm r inc)
    (hest : established inc.agreed inc.proto = true) :
    r.state ≠ .SynSent := by
  intro hss
  have hph := hrm.phase_eq
  unfold phase at hph
  simp only [hest, Bool.true_or, ↓reduceIte] at hph
  unfold rowPhase at hph
  rw [hss] at hph
  by_cases hlt : r.send.iss.val < r.send.max.val <;> simp [hlt] at hph

/-! ## 1. Branch 3: `TickEcnRelease` with `first_handoff = .None` (100% closed) -/

/-- **Unconditional discharge of Branch 3 of `TickRecordInputs`** from `RowsInvPlus`. -/
theorem ecnRelease_no_rto_of_rowsInvPlus {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {i : Usize} {r : conn.Conn Bf Rn} {clk : U64}
    (rowsPlus : RowsInvPlus mem laws config key s cs l)
    (slot : SlotSome mem s i r) :
    TickEcnRelease r clk → r.retrans.first_handoff = .None →
      ∀ inc, (cs (slotRecordId i r)).getLast? = some inc →
        earliestRtoPosition inc.agreed (entries inc.log) = none := by
  intro rel marker inc last
  have four := hasFourTuple_of_wake_lt_far rowsPlus.rows slot rel.2.1.2
  obtain ⟨issUna, unaMax, flight, rmi⟩ := rowMatchesInc_of_last rowsPlus.rows slot four last
  have notLt : ¬ r.send.una.val < r.send.max.val := rel.2.2.2.2.1
  have unaEq : r.send.una = r.send.max := UScalar.eq_of_val_eq (by omega)
  have noOut : earliestOutstanding inc.agreed (proj (entries inc.log)) = none := by
    change earliestOutstanding inc.agreed inc.proto = none
    have heo := TcpLayerTopTimersTickRow.earliestOutstanding_of_row rmi four issUna unaMax flight
    rwa [ite_eq_right notLt] at heo
  have hrec : RowRecovery r inc := rowsPlus.recovery slot last
  have noDef : deferredRtoOrigin inc.agreed (entries inc.log) = none :=
    (hrec.handoff_sync four unaEq).2 marker
  simp [earliestRtoPosition, noOut, noDef]

/-! ## 2. `SynRetryMatches` and `BackoffRetry` SMSS cap (100% closed on in-flight rows) -/

/-- **Unconditional discharge of `SynRetryMatches`** from `RowsInvPlus` on any
four-tuple row with unacknowledged sequence space (`r.send.una.val < r.send.max.val`). -/
theorem synRetryMatches_of_rowsInvPlus_flight {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {i : Usize} {r : conn.Conn Bf Rn}
    (rowsPlus : RowsInvPlus mem laws config key s cs l)
    (slot : SlotSome mem s i r)
    (four : HasFourTuple r.state)
    (flight : r.send.una.val < r.send.max.val) :
    SynRetryMatches (cs := cs) i r := by
  intro inc last
  exact (rowsPlus.recovery slot last).retry four flight

/-- Corollary of `synRetryMatches_of_rowsInvPlus_flight` for any armed/due row
(`r.timers.wake.val < seq.FAR.val`). -/
theorem synRetryMatches_of_rowsInvPlus_wake {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {i : Usize} {r : conn.Conn Bf Rn}
    (rowsPlus : RowsInvPlus mem laws config key s cs l)
    (slot : SlotSome mem s i r)
    (wake : r.timers.wake.val < seq.FAR.val)
    (flight : r.send.una.val < r.send.max.val) :
    SynRetryMatches (cs := cs) i r :=
  synRetryMatches_of_rowsInvPlus_flight rowsPlus slot
    (hasFourTuple_of_wake_lt_far rowsPlus.rows slot wake) flight

/-- **Unconditional discharge of the `smssCap` conjunct of `BackoffRetry`** from
`TcpTopRel`, `HostReads`, and `RowsInvPlus`. -/
theorem smss_le_smssCap_of_rowsInvPlus {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {r : conn.Conn Bf Rn} {inc : Inc Msg}
    (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rowsPlus : RowsInvPlus mem laws config key s cs l)
    (slot : SlotSome mem s i r)
    (four : HasFourTuple r.state)
    (flight : r.send.una.val < r.send.max.val)
    (last : (cs (slotRecordId i r)).getLast? = some inc) :
    established inc.agreed inc.proto = true → ∀ net, network inc.pair = some net →
      r.congestion.mss.val ≤
        smssCap (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log) := by
  intro hest net hnet
  obtain ⟨_, _, _, rmi⟩ := rowMatchesInc_of_last rowsPlus.rows slot four last
  have noTw : r.state ≠ .TimeWait := fun tw => by
    rw [rmi.tw_una_max tw] at flight
    exact Nat.lt_irrefl _ flight
  have noSs : r.state ≠ .SynSent := not_synSent_of_established rmi hest
  have hp : RowPathCong r inc := rowsPlus.path slot last
  have memInc : inc ∈ cs (slotRecordId i r) := List.mem_of_getLast? last
  have hroute := TcpLayerTopRouteFree.routeFree_of_kept rel.kept.below rel.kept.above
    reads rmi.in_names inc memInc
  exact hp.smss_le_smssCap rmi hroute four noTw noSs hest config.receive_bytes key net hnet

/-! ## 3. `zeroWindowRegime`, `rtoStallSince`, and `rtoExpiryCount` bridges -/

/-- On an active non-`TimeWait` row with unacknowledged data, `zeroWindowRegime`
matches `rtoZwp r`. -/
theorem zeroWindowRegime_eq_rtoZwp {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {r : conn.Conn Bf Rn} {inc : Inc Msg}
    (hrm : RowMatchesInc lwB lwE l nm r inc)
    (four : HasFourTuple r.state) (noTimeWait : r.state ≠ .TimeWait)
    (issUna : r.send.iss.val ≤ r.send.una.val)
    (outstanding : r.send.una.val < r.send.max.val) :
    zeroWindowRegime inc.agreed inc.proto = rtoZwp r := by
  have synAcked := TcpLayerTopTimersTickRtoCond.synAcked_false_iff hrm four issUna outstanding
  by_cases syn : r.send.una = r.send.iss
  · simp [zeroWindowRegime, synAcked.mpr syn, rtoZwp, rtoSyn, syn]
  · have acked : (sndState inc.agreed inc.proto).synAcked = true := by
      cases word : (sndState inc.agreed inc.proto).synAcked
      · exact absurd (synAcked.mp word) syn
      · rfl
    have hasWindow := TcpLayerTopTimersRtoRfc.sndState_wnd_isSome_of_synAcked inc.agreed inc.proto acked
    cases window : (sndState inc.agreed inc.proto).wnd with
    | none => rw [window] at hasWindow; cases hasWindow
    | some w =>
      have size := ((hrm.snd_sync four (by omega)).2.2.2.2.2 noTimeWait
        w.1 w.2.1 w.2.2 window).2.2
      unfold zeroWindowRegime adoptedZero effectiveWindow
      dsimp only
      rw [window]
      simp only [Option.map_some, Option.any_some, Bool.true_and, acked, size]
      by_cases zero : r.send.window = 0#u64
      · simp [rtoZwp, rtoSyn, syn, zero]
      · have positive : r.send.window.val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq h)
        simp [rtoZwp, rtoSyn, syn, zero, positive]

/-- Outside zero-window probing (`rtoZwp r = false`), `RowRecovery.retrans_origin_sync`
gives `rtoStallSince = some (rtoSince r).val` unconditionally. -/
theorem rtoStallSince_of_not_zwp {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {r : conn.Conn Bf Rn} {inc : Inc Msg}
    (hrm : RowMatchesInc lwB lwE l nm r inc)
    (rec : RowRecovery r inc)
    (four : HasFourTuple r.state)
    (issUna : r.send.iss.val ≤ r.send.una.val)
    (outstanding : r.send.una.val < r.send.max.val)
    (notZwp : rtoZwp r = false) :
    rtoStallSince inc.agreed (entries inc.log) (UInt32.ofNat r.send.una.val) =
      some (rtoSince r).val := by
  have noTw : r.state ≠ .TimeWait := fun tw => by
    rw [hrm.tw_una_max tw] at outstanding
    exact Nat.lt_irrefl _ outstanding
  have hreg : zeroWindowRegime inc.agreed (proj (entries inc.log)) = false :=
    (zeroWindowRegime_eq_rtoZwp hrm four noTw issUna outstanding).trans notZwp
  unfold rtoStallSince rtoSince
  rw [hreg, notZwp]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact (rec.retrans_origin_sync four outstanding).2.1

/-- General `rtoStallSince` readback from `RowMatchesInc` and `RowRecovery`:
matches `if rtoSince r = seq.FAR then none else some (rtoSince r).val` once
`una_since ≠ seq.FAR` (in open window) and any deferred origin probe agrees with
`probe_since` (in zero window). -/
theorem rtoStallSince_of_rowRecovery {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {r : conn.Conn Bf Rn} {inc : Inc Msg}
    (hrm : RowMatchesInc lwB lwE l nm r inc)
    (rec : RowRecovery r inc)
    (four : HasFourTuple r.state)
    (issUna : r.send.iss.val ≤ r.send.una.val)
    (outstanding : r.send.una.val < r.send.max.val)
    (unaFinite : rtoZwp r = false → r.retrans.una_since ≠ seq.FAR)
    (defProbe : rtoZwp r = true →
      (((deferredRtoOrigin inc.agreed (entries inc.log)).filter
        (fun o => o.seq == UInt32.ofNat r.send.una.val)).bind (·.probe)) = none) :
    rtoStallSince inc.agreed (entries inc.log) (UInt32.ofNat r.send.una.val) =
      if rtoSince r = seq.FAR then none else some (rtoSince r).val := by
  have noTw : r.state ≠ .TimeWait := fun tw => by
    rw [hrm.tw_una_max tw] at outstanding
    exact Nat.lt_irrefl _ outstanding
  cases hzwp : rtoZwp r with
  | false =>
    rw [rtoStallSince_of_not_zwp hrm rec four issUna outstanding hzwp]
    have hne : rtoSince r ≠ seq.FAR := by
      unfold rtoSince
      rw [hzwp]
      exact unaFinite hzwp
    simp [hne]
  | true =>
    have hreg : zeroWindowRegime inc.agreed (proj (entries inc.log)) = true :=
      (zeroWindowRegime_eq_rtoZwp hrm four noTw issUna outstanding).trans hzwp
    have hwin0 : r.send.window = 0#u64 := by
      unfold rtoZwp at hzwp
      simp only [Bool.and_eq_true, beq_iff_eq] at hzwp
      exact hzwp.2
    unfold rtoStallSince rtoProbeSince rtoSince
    rw [hreg, hzwp]
    simp only [↓reduceIte]
    rw [defProbe hzwp, Option.none_or]
    exact (hrm.retrans_sync four outstanding).2.2.1 hwin0

/-- Prospective timeout count after `.timerExpired clk.val` from `RowMatchesInc`,
`RowRecovery`, and the `rtoStallSince` readback (covers both `rtoSince < FAR`
and `rtoSince = FAR`). -/
theorem rtoExpiryCount_after_timeout {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {r : conn.Conn Bf Rn} {inc : Inc Msg}
    (clk : U64)
    (hrm : RowMatchesInc lwB lwE l nm r inc)
    (hrec : RowRecovery r inc)
    (four : HasFourTuple r.state)
    (issUna : r.send.iss.val ≤ r.send.una.val)
    (outstanding : r.send.una.val < r.send.max.val)
    (flightLe : r.send.max.val - r.send.una.val ≤ 1073741826)
    (hstall : rtoStallSince inc.agreed (entries inc.log) (UInt32.ofNat r.send.una.val) =
      if rtoSince r = seq.FAR then none else some (rtoSince r).val) :
    (rtoExpiryCount r).val =
      min (retransmissionTimeouts inc.agreed (entries inc.log ++ [.timerExpired clk.val])
        (UInt32.ofNat r.send.una.val)) U8.max := by
  set pos := UInt32.ofNat r.send.una.val
  have noTw : r.state ≠ .TimeWait := fun tw => by
    rw [hrm.tw_una_max tw] at outstanding
    exact Nat.lt_irrefl _ outstanding
  have heo : earliestOutstanding inc.agreed (proj (entries inc.log)) = some pos := by
    change earliestOutstanding inc.agreed inc.proto = some pos
    have h0 := TcpLayerTopTimersTickRow.earliestOutstanding_of_row hrm four issUna
      (Nat.le_of_lt outstanding) flightLe
    rwa [ite_eq_left outstanding] at h0
  have hpos : earliestRtoPosition inc.agreed (entries inc.log) = some pos := by
    simp [earliestRtoPosition, heo]
  have hbase : r.retrans.retransmissions.val =
      min (retransmissionTimeouts inc.agreed (entries inc.log) pos) U8.max :=
    (hrec.retrans_origin_sync four outstanding).2.2
  have hbne : (some pos != some pos) = false := bne_self_eq_false (some pos)
  rw [retransmissionTimeouts_snoc_timeout, hpos, hbne]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hzwp_eq : (decide (r.send.una ≠ r.send.iss) && decide (r.send.window = 0#u64)) = rtoZwp r := by
    by_cases hs : r.send.una = r.send.iss <;> by_cases hw : r.send.window = 0#u64 <;>
      simp [rtoZwp, rtoSyn, hs, hw]
  have hsince_iff : (rtoSince r < seq.FAR) ↔ rtoSince r ≠ seq.FAR := by
    constructor
    · intro hlt heq
      rw [heq] at hlt
      exact Nat.lt_irrefl _ hlt
    · intro hne
      change (rtoSince r).val < seq.FAR.val
      have hb := (rtoSince r).hBounds
      have hne_val : (rtoSince r).val ≠ seq.FAR.val := fun hv => hne (UScalar.eq_of_val_eq hv)
      rw [TcpLayerTopTimersTickRow.seq_FAR_nat] at hne_val ⊢
      dsimp only [UScalar.max, UScalarTy.numBits] at hb
      omega
  have hpa_iff : (zeroWindowRegime inc.agreed (proj (entries inc.log)) &&
      probesAnswered inc.agreed (proj (entries inc.log))) =
      (rtoZwp r && (match r.incarnation.probe_answered with | .Yes => true | .No => false)) := by
    change (zeroWindowRegime inc.agreed inc.proto && probesAnswered inc.agreed inc.proto) = _
    rw [zeroWindowRegime_eq_rtoZwp hrm four noTw issUna outstanding]
    cases hz : rtoZwp r with
    | false => rfl
    | true =>
      have hw0 : r.send.window = 0#u64 := by
        unfold rtoZwp at hz
        simp only [Bool.and_eq_true, beq_iff_eq] at hz
        exact hz.2
      have halive := (hrm.alive_sync four).2.2 noTw
      cases hpa : r.incarnation.probe_answered with
      | No =>
        simp only [Bool.true_and]
        cases hp : probesAnswered inc.agreed inc.proto
        · rfl
        · obtain ⟨_, hyes⟩ := halive.mpr hp
          change r.incarnation.probe_answered = .Yes at hyes
          rw [hpa] at hyes
          cases hyes
      | Yes =>
        simp only [Bool.true_and]
        exact halive.mp ⟨hw0, hpa⟩
  unfold rtoExpiryCount rtoCounts
  dsimp only
  rw [hzwp_eq]
  change (if (decide (rtoSince r < seq.FAR) &&
      decide (¬ (rtoZwp r &&
        match r.incarnation.probe_answered with | .Yes => true | .No => false) = true)) = true then
      core.num.U8.saturating_add r.retrans.retransmissions 1#u8
    else r.retrans.retransmissions).val = _
  rw [hstall, hpa_iff]
  by_cases hfar : rtoSince r = seq.FAR
  · simp [hfar, hbase]
  · have hlt : rtoSince r < seq.FAR := hsince_iff.mpr hfar
    simp only [hfar, ↓reduceIte, Option.isSome_some, Bool.true_and, decide_eq_true hlt]
    cases hza : (rtoZwp r && match r.incarnation.probe_answered with | .Yes => true | .No => false) with
    | true =>
      simp [hbase]
    | false =>
      simp only [Bool.false_eq_true, not_false_eq_true, decide_true, Bool.not_false, ↓reduceIte]
      rw [u8_saturating_add_one_val, hbase, min_min_add_one]

/-- Relaxed ZWP `rtoStallSince` readback: works both when `deferred.bind (·.probe) = none`
and when a ZWP was `.lowerDeferred` and then `.sent` (`deferred.bind (·.probe) = some probe_since.val`
with `probe_since ≠ seq.FAR`). -/
theorem rtoStallSince_of_zwp_deferred_sync {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {r : conn.Conn Bf Rn} {inc : Inc Msg}
    (hrm : RowMatchesInc lwB lwE l nm r inc)
    (rec : RowRecovery r inc)
    (four : HasFourTuple r.state)
    (issUna : r.send.iss.val ≤ r.send.una.val)
    (outstanding : r.send.una.val < r.send.max.val)
    (unaFinite : rtoZwp r = false → r.retrans.una_since ≠ seq.FAR)
    (defProbe : rtoZwp r = true →
      let p := ((deferredRtoOrigin inc.agreed (entries inc.log)).filter
        (fun o => o.seq == UInt32.ofNat r.send.una.val)).bind (·.probe)
      p = none ∨ (r.retrans.probe_since ≠ seq.FAR ∧ p = some r.retrans.probe_since.val)) :
    rtoStallSince inc.agreed (entries inc.log) (UInt32.ofNat r.send.una.val) =
      if rtoSince r = seq.FAR then none else some (rtoSince r).val := by
  cases hzwp : rtoZwp r with
  | false =>
    rw [rtoStallSince_of_not_zwp hrm rec four issUna outstanding hzwp]
    have hne : rtoSince r ≠ seq.FAR := by
      unfold rtoSince; rw [hzwp]; exact unaFinite hzwp
    simp [hne]
  | true =>
    rcases defProbe hzwp with hnone | ⟨hpNe, hsome⟩
    · exact rtoStallSince_of_rowRecovery hrm rec four issUna outstanding
        (fun hf => by rw [hzwp] at hf; cases hf) (fun _ => hnone)
    · have noTw : r.state ≠ .TimeWait := fun tw => by
        rw [hrm.tw_una_max tw] at outstanding
        exact Nat.lt_irrefl _ outstanding
      have hreg : zeroWindowRegime inc.agreed (proj (entries inc.log)) = true :=
        (zeroWindowRegime_eq_rtoZwp hrm four noTw issUna outstanding).trans hzwp
      unfold rtoStallSince rtoProbeSince rtoSince
      rw [hreg, hzwp]
      simp only [↓reduceIte, hsome, Option.some_or, hpNe]

/-- Selected-record `R2RetryMatchesCs` on the actual incarnation `inc` in `cs`
when `r.send.una.val < r.send.max.val` and `RtoR2Hit r clk` holds. -/
theorem r2RetryMatchesCs_of_rowsInvPlus {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {i : Usize} {r : conn.Conn Bf Rn} {clk : U64}
    (rowsPlus : RowsInvPlus mem laws config key s cs l)
    (slot : SlotSome mem s i r)
    (four : HasFourTuple r.state)
    (flight : r.send.una.val < r.send.max.val)
    (hit : RtoR2Hit r clk)
    (defProbe : ∀ inc, (cs (slotRecordId i r)).getLast? = some inc → rtoZwp r = true →
      let p := ((deferredRtoOrigin inc.agreed (entries inc.log)).filter
        (fun o => o.seq == UInt32.ofNat r.send.una.val)).bind (·.probe)
      p = none ∨ (r.retrans.probe_since ≠ seq.FAR ∧ p = some r.retrans.probe_since.val)) :
    R2RetryMatchesCs cs i r clk := by
  intro inc last
  obtain ⟨issUna, _, flightLe, rmi⟩ := rowMatchesInc_of_last rowsPlus.rows slot four last
  have hrec : RowRecovery r inc := rowsPlus.recovery slot last
  have hsince_lt : (rtoSince r).val < seq.FAR.val := hit.1
  have hsince_ne : rtoSince r ≠ seq.FAR := fun heq => by
    rw [heq] at hsince_lt
    exact Nat.lt_irrefl _ hsince_lt
  have huna_ne : rtoZwp r = false → r.retrans.una_since ≠ seq.FAR := by
    intro hz
    have h0 : rtoSince r = r.retrans.una_since := by unfold rtoSince; rw [hz]; rfl
    exact h0 ▸ hsince_ne
  have hstall := rtoStallSince_of_zwp_deferred_sync rmi hrec four issUna flight huna_ne (defProbe inc last)
  have hcnt := rtoExpiryCount_after_timeout clk rmi hrec four issUna flight flightLe hstall
  rw [ite_eq_right hsince_ne] at hstall
  refine ⟨?_, hcnt⟩
  rw [hstall]
  apply congrArg some
  unfold rtoSince
  by_cases hs : r.send.una = r.send.iss <;> by_cases hw : r.send.window = 0#u64 <;>
    simp [rtoZwp, rtoSyn, hs, hw]

/-- Selected-record `R2RetryMatches` on the actual incarnation `inc` in `cs`
when `r.send.una.val < r.send.max.val` and `RtoR2Hit r clk` holds. -/
theorem r2RetryMatches_last_of_rowsInvPlus {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {i : Usize} {r : conn.Conn Bf Rn} {clk : U64}
    (rowsPlus : RowsInvPlus mem laws config key s cs l)
    (slot : SlotSome mem s i r)
    (four : HasFourTuple r.state)
    (flight : r.send.una.val < r.send.max.val)
    (hit : RtoR2Hit r clk)
    (defProbe : ∀ inc, (cs (slotRecordId i r)).getLast? = some inc → rtoZwp r = true →
      (((deferredRtoOrigin inc.agreed (entries inc.log)).filter
        (fun o => o.seq == UInt32.ofNat r.send.una.val)).bind (·.probe)) = none) :
    ∀ inc, (cs (slotRecordId i r)).getLast? = some inc →
      let pos := UInt32.ofNat r.send.una.val
      (rtoStallSince inc.agreed (entries inc.log) pos =
          some (if r.send.una ≠ r.send.iss ∧ r.send.window = 0#u64
            then r.retrans.probe_since.val else r.retrans.una_since.val)) ∧
        (rtoExpiryCount r).val =
          min (retransmissionTimeouts inc.agreed (entries inc.log ++ [.timerExpired clk.val]) pos) U8.max :=
  r2RetryMatchesCs_of_rowsInvPlus rowsPlus slot four flight hit
    (fun inc last hz => Or.inl (defProbe inc last hz))

/-! ## 4. Sound core residual & `TickRecordInputsCs` / `TickRecordInputs` assembly -/

/-- If our SYN is unacknowledged after the whole log, it is unacknowledged after
every prefix (`synAcked` only turns on). -/
theorem synAcked_prefix_false (a : Agreed) {pre tr : List (Entry Msg)}
    (hpfx : pre <+: tr) (hfalse : (sndState a (proj tr)).synAcked = false) :
    (sndState a (proj pre)).synAcked = false := by
  obtain ⟨suf, rfl⟩ := hpfx
  rw [TcpLayerTopDataRfc.proj_append] at hfalse
  cases h : (sndState a (proj pre)).synAcked with
  | false => rfl
  | true =>
    have ht := TcpProtoSpec.SendStream.sndState_synAcked_append a (proj pre) (proj suf) h
    rw [ht] at hfalse
    cases hfalse

/-- The per-row facts a due retransmission tick reads that the row records do not
carry yet: the timer-resent range and the zero-window probe clock of the deferred
origin. -/
structure TickRecordCoreResidual {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} (_laws : TcpStorageLaws mem)
    (cs : Nat → List (Inc Msg)) (i : Usize) (r : conn.Conn Bf Rn) (clk : U64) : Prop where
  resent_range : TickRtoBackoff r clk → ∀ init inc, cs (slotRecordId i r) = init ++ [inc] →
    TimerResentRange r inc
  deferred_probe_sync :
    (TickRtoBackoff r clk ∨ (HasFourTuple r.state ∧ r.send.una.val < r.send.max.val ∧ RtoR2Hit r clk)) →
    ∀ init inc, cs (slotRecordId i r) = init ++ [inc] → rtoZwp r = true →
      let p := ((deferredRtoOrigin inc.agreed (entries inc.log)).filter
        (fun o => o.seq == UInt32.ofNat r.send.una.val)).bind (·.probe)
      p = none ∨ (r.retrans.probe_since ≠ seq.FAR ∧ p = some r.retrans.probe_since.val)

/-- Assemble `TickRecordInputsCs` directly from `TcpTopRel`, `HostReads`, `RowsInvPlus`, and
`TickRecordCoreResidual` (discharging Branch 2 `SynRetryMatches` + `R2RetryMatchesCs` on in-flight
rows, Branch 3, and `BackoffRetry`'s `rtoExpiryCount`, `rtoStallSince`, and `smssCap`). -/
theorem tickRecordInputsCs_of_rowsInvPlus {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {r : conn.Conn Bf Rn} {clk : U64}
    (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rowsPlus : RowsInvPlus mem laws config key s cs l)
    (slot : SlotSome mem s i r)
    (res : TickRecordCoreResidual laws cs i r clk) :
    TickRecordInputsCs laws config key cs i r clk := by
  refine ⟨?_, ?_, ecnRelease_no_rto_of_rowsInvPlus rowsPlus slot⟩
  · intro branch init inc hcs
    have last : (cs (slotRecordId i r)).getLast? = some inc := by simp [hcs]
    have four := hasFourTuple_of_wake_lt_far rowsPlus.rows slot branch.2.1.2
    have flight : r.send.una.val < r.send.max.val := branch.2.2.2.2.1
    obtain ⟨issUna, _, flightLe, rmi⟩ := rowMatchesInc_of_last rowsPlus.rows slot four last
    have hrec : RowRecovery r inc := rowsPlus.recovery slot last
    have hsince : r.retrans.una_since ≠ seq.FAR := fun hs => by
      have hlt := branch.2.2.2.1.2
      rw [hrec.una_since_far four (Or.inl flight) hs] at hlt
      exact Nat.lt_irrefl _ hlt
    have hstall := rtoStallSince_of_zwp_deferred_sync rmi hrec four issUna flight
      (fun _ => hsince)
      (res.deferred_probe_sync (Or.inl branch) init inc hcs)
    have hcnt := rtoExpiryCount_after_timeout clk rmi hrec four issUna flight flightLe hstall
    have hsynIff := TcpLayerTopTimersTickRtoCond.synAcked_false_iff rmi four issUna flight
    have hsyn1 : (deferredRtoOrigin inc.agreed (entries inc.log)).any (·.syn) = true →
        r.send.una = r.send.iss := by
      intro hany
      cases ho : deferredRtoOrigin inc.agreed (entries inc.log) with
      | none => rw [ho] at hany; cases hany
      | some o =>
        rw [ho] at hany
        have hos : o.syn = true := by simpa using hany
        have hpre := (hrec.deferred_origin four).syn_prefix_sync (entries inc.log) (List.prefix_refl _) o ho
        rw [hos] at hpre
        apply hsynIff.mp
        change (sndState inc.agreed (proj (entries inc.log))).synAcked = false
        cases h : (sndState inc.agreed (proj (entries inc.log))).synAcked
        · rfl
        · rw [h] at hpre; cases hpre
    have hsyn2 : r.send.una = r.send.iss → ∀ pre, pre <+: entries inc.log →
        earliestOutstanding inc.agreed (proj pre) = none →
        ∀ origin, deferredRtoOrigin inc.agreed pre = some origin → origin.syn = true := by
      intro hsyn pre hpre _ origin horigin
      have hpf := synAcked_prefix_false inc.agreed hpre (hsynIff.mpr hsyn)
      rw [(hrec.deferred_origin four).syn_prefix_sync pre hpre origin horigin, hpf]
      rfl
    exact ⟨res.resent_range branch init inc hcs,
      hcnt, hstall, hsyn1, hsyn2,
      smss_le_smssCap_of_rowsInvPlus rel reads rowsPlus slot four flight last⟩
  · intro four flight hit
    refine ⟨synRetryMatches_of_rowsInvPlus_flight rowsPlus slot four flight,
      r2RetryMatchesCs_of_rowsInvPlus rowsPlus slot four flight hit ?_⟩
    intro inc last
    obtain ⟨init, hcs⟩ := List.getLast?_eq_some_iff.mp last
    exact res.deferred_probe_sync (Or.inr ⟨four, flight, hit⟩) init inc hcs

/-- Direct producer of `TickRecordInputsCs` at `effNow s now` from `RowsInvPlus` and
`TickRecordCoreResidual`. -/
theorem timerTickRecordInputsCs_of_rowsInvPlus {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {cs : Nat → List (Inc Msg)} (now : U64) {i : Usize} {row : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rowsPlus : RowsInvPlus mem laws config key s cs l)
    (slot : SlotSome mem s i row)
    (res : TickRecordCoreResidual laws cs i row (TcpLayerTopTimersChosen.effNow s now)) :
    TickRecordInputsCs laws config key cs i row (TcpLayerTopTimersChosen.effNow s now) :=
  tickRecordInputsCs_of_rowsInvPlus rel reads rowsPlus slot res

/-- Legacy `TickRecordInputs` residual extending `TickRecordCoreResidual` with the
unguarded / unrestricted-log R2 obligations consumed by legacy `TickRecordInputs` callers. -/
structure TickRecordResidual {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)
    (cs : Nat → List (Inc Msg)) (i : Usize) (r : conn.Conn Bf Rn) (clk : U64) : Prop
    extends TickRecordCoreResidual laws cs i r clk where
  r2_idle_syn : RtoR2Hit r clk → ¬ (HasFourTuple r.state ∧ r.send.una.val < r.send.max.val) →
    SynRetryMatches (cs := cs) i r
  r2_all_logs : RtoR2Hit r clk → ∀ l', R2RetryMatches laws l' i r clk

/-- Assemble legacy `TickRecordInputs` from `TcpTopRel`, `HostReads`, `RowsInvPlus`, and
`TickRecordResidual`. -/
theorem tickRecordInputs_of_rowsInvPlus {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {r : conn.Conn Bf Rn} {clk : U64}
    (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rowsPlus : RowsInvPlus mem laws config key s cs l)
    (slot : SlotSome mem s i r)
    (res : TickRecordResidual laws cs i r clk) :
    TickRecordInputs laws config key cs i r clk := by
  have hcs := tickRecordInputsCs_of_rowsInvPlus rel reads rowsPlus slot res.toTickRecordCoreResidual
  refine ⟨hcs.1, ?_, hcs.2.2⟩
  intro hit
  refine ⟨?_, res.r2_all_logs hit⟩
  by_cases hfl : HasFourTuple r.state ∧ r.send.una.val < r.send.max.val
  · exact synRetryMatches_of_rowsInvPlus_flight rowsPlus slot hfl.1 hfl.2
  · exact res.r2_idle_syn hit hfl

/-- Direct producer matching `TcpLayerTopAssemblyDischarges`'s `timerTickRecordInputs`
shape at `effNow s now` from `RowsInvPlus` and `TickRecordResidual`. -/
theorem timerTickRecordInputs_of_rowsInvPlus {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {cs : Nat → List (Inc Msg)} (now : U64) {i : Usize} {row : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rowsPlus : RowsInvPlus mem laws config key s cs l)
    (slot : SlotSome mem s i row)
    (res : TickRecordResidual laws cs i row (TcpLayerTopTimersChosen.effNow s now)) :
    TickRecordInputs laws config key cs i row (TcpLayerTopTimersChosen.effNow s now) :=
  tickRecordInputs_of_rowsInvPlus rel reads rowsPlus slot res

#print axioms ecnRelease_no_rto_of_rowsInvPlus
#print axioms synRetryMatches_of_rowsInvPlus_flight
#print axioms synRetryMatches_of_rowsInvPlus_wake
#print axioms smss_le_smssCap_of_rowsInvPlus
#print axioms zeroWindowRegime_eq_rtoZwp
#print axioms rtoStallSince_of_not_zwp
#print axioms rtoStallSince_of_rowRecovery
#print axioms rtoExpiryCount_after_timeout
#print axioms rtoStallSince_of_zwp_deferred_sync
#print axioms r2RetryMatchesCs_of_rowsInvPlus
#print axioms r2RetryMatches_last_of_rowsInvPlus
#print axioms tickRecordInputsCs_of_rowsInvPlus
#print axioms timerTickRecordInputsCs_of_rowsInvPlus
#print axioms tickRecordInputs_of_rowsInvPlus
#print axioms timerTickRecordInputs_of_rowsInvPlus

end TcpLayerTopTimersTickRecordInputs
