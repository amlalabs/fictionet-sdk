import TcpLayerTopRowsInvPlus
import TcpLayerTopRowsInvPlusKit
import TcpLayerTopRowsInvPlusSteps
import TcpLayerTopRowsInvPlusTimers
import TcpLayerTopRowsInvPlusArrive
import TcpLayerTopCloseTwStay
import TcpLayerTopCloseTwFacts
import TcpLayerTopCloseArriveTwLeaves
import TcpLayerTopCloseArriveTwNoRoom
import TcpLayerTopCloseArriveReopen
import TcpLayerTopCloseArriveClosingHost
import TcpLayerTopCloseArriveClosingGoStep
import TcpLayerTopCloseArriveClosingArms
import TcpLayerTopCloseArriveClosingLastAck
import TcpLayerTopHandshakeSynSentDue
import TcpLayerTopRowDeferredOriginRx

/-! # Carried row records across Phase 3 close-arrival transitions

Lifts the Phase 3 close-arrival transitions onto the `RowRecords` / `LastRecords` /
`RecordsInv` / `RecordsStep` / `ArriveOblRecords` / `ArriveOblPlus` API:

1. **TIME-WAIT stay** (`TcpLayerTopCloseTwStay`, `TwStayRel`):
   * `twRowFacts_of_recordsInv`, `time_wait_stay_of_recordsInv`, `time_wait_stay_of_plus`,
     `time_wait_challenge_of_recordsInv`, `time_wait_challenge_of_plus`: discharges the
     `CloseArrivalInputs` TIME-WAIT row premises directly from `RecordsInv` / `TcpTopInvPlus`.
   * `rowRecovery_tw_stay`, `rowReads_tw_stay`, `rowRecords_tw_stay`, `lastRecords_tw_stay`,
     `recordsInv_tw_stay`: preserves `RowRecords`, `LastRecords` and `RecordsInv` across
     `TwStayRel` onto `extendLast inc (.entry (.received x m))`.

2. **TIME-WAIT leave / reset & due expiry** (`TcpLayerTopCloseArriveTwLeaves`, `TwResetRel`,
   `TcpLayerTopCloseArriveDue`):
   * `lastRecords_tw_reset`, `recordsInv_tw_reset`: `TwResetRel` leaves the slot `Closed`,
     closing `RecordsInv` via `recordsInv_gone`.
   * `time_wait_arrival_tick_records`: unconditional `RecordsStep` across the due TIME-WAIT
     arrival clock step and `tick_row_for_take` close.
   * `arrive_time_wait_due_full_queue_records`, `arrive_time_wait_due_full_queue_plus`:
     end-to-end `ArriveOblRecords` / `ArriveOblPlus` for a due TIME-WAIT arrival when the
     reset ring is full (either `.Done` offered with `RecordsStep` or second-lookup listener
     with `RecordsStep` on the ticked host).
   * `recordsInv_listener_stay`: preserves `RecordsInv` when a second-lookup listener stays
     `Listen`.

3. **TIME-WAIT no-room** (`TcpLayerTopCloseArriveTwNoRoom`, `RestoreRow`, `restoredRow`):
   * `restoredRow_reads_fields`, `rowRecovery_tw_noRoom`, `rowReads_tw_noRoom`,
     `rowRecords_tw_noRoom`, `lastRecords_tw_noRoom`, `recordsInv_tw_noRoom`: preserves
     `RowRecords`, `LastRecords` and `RecordsInv` across the restored TIME-WAIT row and its
     queued `<RST>` (`rstInc inc x m tx more`).

4. **TIME-WAIT reopen -> SYN-RECEIVED** (`TcpLayerTopCloseArriveReopen`):
   * `savedEst_tw_reopen`: exercises `LastRecords.saved` and `savedEst_of_reopen_extendLast`
     to carry the TIME-WAIT RTT estimator into `c'.reopen.saved` against
     `pre ++ [extendLast inc (.entry (.received x_reop m)), cNew]`.
   * `reopen_from_time_wait_first_handoff`, `rowSackCong_tw_reopen`, `rowPathCong_tw_reopen`,
     `rowRecovery_tw_reopen`: unconditional SACK, path and loss-recovery records for the
     reopened `SYN-RECEIVED` row.
   * `rowReads_tw_reopen`, `rowRecords_tw_reopen`, `lastRecords_tw_reopen`,
     `recordsInv_tw_reopen`.

5. **CLOSING / LAST-ACK removal** (`Closing -> TimeWait`, `LastAck -> Closed`,
   `Closing`/`LastAck` reset -> `Closed`):
   * `lastRecords_lastAck_closed`, `recordsInv_lastAck_closed`, `lastAck_close_recordsStep`:
     `LAST-ACK -> CLOSED` on the ACK of our FIN via `recordsInv_gone`.
   * `recordsInv_arrive_reset`, `arrive_reset_recordsStep`, `recordsInv_closing_due_closed`:
     `CLOSING` / `LAST-ACK` reset or due-tick close -> `CLOSED` via `recordsInv_gone`.
   * `reopenKept_closing_to_timeWait`, `rowPathCong_closing_to_timeWait`,
     `rowSackCong_closing_to_timeWait`, `rowRecovery_closing_to_timeWait`,
     `rowReads_closing_to_timeWait`, `rowRecords_closing_to_timeWait`,
     `lastRecords_closing_to_timeWait`, `recordsInv_closing_to_timeWait`: carries `RowRecords`,
     `LastRecords` and `RecordsInv` across `CLOSING -> TIME-WAIT` (`TwEntered`) on the ACK of
     our FIN.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopRowRecovery TcpLayerTopRowReads TcpLayerTopRowPath TcpLayerTopRowSack
open TcpLayerTopRowsInvPlus TcpLayerTopRowsInvPlusSteps TcpLayerTopRowsInvPlusTimers
open TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec TcpLayerTopCloseArriveCommon
open TcpLayerTopCloseArriveTwClassify TcpLayerTopCloseTwStay
open TcpLayerTopCloseArriveTwNoRoom TcpLayerTopCloseArriveReopen
open TcpLayerTopCloseArriveClosingHost
open TcpLayerTopCloseArriveLastAckBurst (LastAckCloseRel)
open TcpLayerTopHandshakeConnRstStep (rstInc)

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusClose

/-! ## Shared pure log helpers for idle / closing transitions -/

section PureLogHelpers

private theorem entries_snoc_entry {M : Type} (xs : List (Ev M)) (e : Entry M) :
    entries (xs ++ [.entry e]) = entries xs ++ [e] := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    cases x <;> simp only [List.cons_append, entries, ih]

private theorem lt32_ofNat {a b : Nat} (h : a < b) (hd : b - a < 2147483648) :
    lt32 (UInt32.ofNat a) (UInt32.ofNat b) = true := by
  rw [TcpLayerArrive.lt32_nat]
  simp only [UInt32.toNat_ofNat', decide_eq_true_eq]
  have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
  rw [h32]
  omega

private theorem lt32_ofNat_le {a b : Nat}
    (h : lt32 (UInt32.ofNat a) (UInt32.ofNat b) = true)
    (hd : a - b < 2147483648) (hab : b ≤ a) : False := by
  rw [TcpLayerArrive.lt32_nat] at h
  simp only [UInt32.toNat_ofNat', decide_eq_true_eq] at h
  have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
  rw [h32] at h
  omega

/-- Every `TIME-WAIT` row matched to `inc` has `established inc.agreed inc.proto = true`. -/
theorem established_of_timeWait_row {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNb : NotBeforeInv mem laws s cs l)
    (hact : ActiveRowInc mem laws s cs l i row inc)
    (htw : row.state = .TimeWait) :
    established inc.agreed inc.proto = true := by
  have h4t : HasFourTuple row.state := four_of_timeWait htw
  have hnss : row.state ≠ .SynSent := by rw [htw]; exact conn.State.noConfusion
  have ⟨_, _, hlast, hrmi⟩ := hact
  obtain ⟨huna_max, -, -, -, -, -, -, hiss_lt_una, -⟩ :=
    TcpLayerTopCloseArriveCommon.timeWait_send_facts hR hRows hNb hact htw
  obtain ⟨rs, hrs, _⟩ := hrmi.rcv_sync h4t hnss
  have hinc_mem := List.mem_of_getLast? hlast
  obtain ⟨_, _, _, het_inc⟩ :=
    (hR.1 (slotRecordId i row) hrmi.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
  have hpeer : (peerSyn inc.proto).isSome = true := by
    have trace := TcpLayerTopCloseArriveTwSpec.receiveState_isSome_iff_peerSyn_of_valid
      het_inc.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2
    change (receiveState inc.agreed inc.proto).isSome = (peerSyn inc.proto).isSome at trace
    rw [hrs] at trace
    exact trace.symm
  have hiss_lt : row.send.iss.val < row.send.max.val := by rw [← huna_max]; exact hiss_lt_una
  have hack := (hrmi.snd_sync h4t hiss_lt).2.2.2.1
  simp [established, hpeer, hack, hiss_lt_una]

/-- `rtoStep` modifies `.estimate` only on `.rtt` or `.rttCleared`. -/
theorem rtoStep_estimate_other {M : Type} (p : RtoProfile) (a : Agreed) (st : RtoState)
    (pre : List (Entry M)) (e : Entry M)
    (hrtt : ∀ t r, e ≠ .rtt t r) (hclr : ∀ t, e ≠ .rttCleared t) :
    (rtoStep p a st (pre, e)).estimate = st.estimate := by
  unfold rtoStep
  cases e with
  | rtt t r => exact absurd rfl (hrtt t r)
  | rttCleared t => exact absurd rfl (hclr t)
  | timerExpired _ =>
    dsimp only
    split <;> (try split) <;> (try split) <;> rfl
  | _ =>
    dsimp only
    split <;> rfl

/-- Appending any entry other than `.rtt` and `.rttCleared` preserves `(rtoAfter p a tr).estimate`. -/
theorem rtoAfter_estimate_snoc {M : Type} (p : RtoProfile) (a : Agreed)
    (tr : List (Entry M)) (e : Entry M)
    (hrtt : ∀ t r, e ≠ .rtt t r) (hclr : ∀ t, e ≠ .rttCleared t) :
    (rtoAfter p a (tr ++ [e])).estimate = (rtoAfter p a tr).estimate := by
  unfold rtoAfter
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  exact rtoStep_estimate_other p a _ tr e hrtt hclr

/-- Appending a list of entries containing neither `.rtt` nor `.rttCleared` keeps `.estimate`. -/
theorem rtoAfter_estimate_append {M : Type} (p : RtoProfile) (a : Agreed)
    (tr es : List (Entry M))
    (h : ∀ e ∈ es, (∀ t r, e ≠ .rtt t r) ∧ (∀ t, e ≠ .rttCleared t)) :
    (rtoAfter p a (tr ++ es)).estimate = (rtoAfter p a tr).estimate := by
  induction es generalizing tr with
  | nil => simp
  | cons e rest ih =>
    have he := h e List.mem_cons_self
    rw [show tr ++ e :: rest = (tr ++ [e]) ++ rest by simp,
      ih (tr ++ [e]) (fun e' hm => h e' (List.mem_cons_of_mem e hm)),
      rtoAfter_estimate_snoc p a tr e he.1 he.2]

/-- With `SND.UNA` unchanged across `.received x`, `acksNew` is `false`. -/
theorem acksNew_false_of_una_eq (a : Agreed) (p : List Event) (x : Rx)
    (huna : (sndState a (p ++ [.received x])).una = (sndState a p).una) :
    acksNew a p x = false := by
  unfold acksNew
  rw [huna, TcpLayerArrive.lt32_nat]
  simp

/-- With nothing outstanding (`una = nxt`), `isDuplicateAck` is `false`. -/
theorem isDuplicateAck_false_of_idle (a : Agreed) (p : List Event) (x : Rx)
    (hidle : (sndState a p).una = (sndState a p).nxt) :
    isDuplicateAck a p x = false := by
  unfold isDuplicateAck
  simp [hidle]

/-- When `una = nxt`, `earliestOutstanding` is `none`. -/
theorem earliestOutstanding_none_of_idle (a : Agreed) (p : List Event)
    (hidle : (sndState a p).una = (sndState a p).nxt) :
    earliestOutstanding a p = none := by
  unfold earliestOutstanding
  cases h : (sndState a p).iss with
  | none => simp [h]
  | some _ => simp [h, hidle]

/-- With nothing outstanding before `.received x m` and `deferredRtoOrigin = none`,
`deferredRtoOrigin` remains `none`. -/
theorem deferredRtoOrigin_snoc_received_none (a : Agreed) (tr : List (Entry Msg))
    (x : Rx) (m : RecvMore)
    (hbefore : earliestOutstanding a (proj tr) = none)
    (hnone : deferredRtoOrigin a tr = none) :
    deferredRtoOrigin a (tr ++ [.received x m]) = none := by
  unfold deferredRtoOrigin at hnone ⊢
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil, hnone]
  dsimp only
  simp [hbefore]

/-- With nothing outstanding before `.received x m`, `dupAcks` does not grow. -/
theorem dupAcks_snoc_received_idle (a : Agreed) (tr : List (Entry Msg))
    (x : Rx) (m : RecvMore)
    (hidle : (sndState a (proj tr)).una = (sndState a (proj tr)).nxt)
    (huna : (sndState a (proj tr ++ [.received x])).una = (sndState a (proj tr)).una) :
    dupAcks a (tr ++ [.received x m]) = dupAcks a tr := by
  have hno_ack := acksNew_false_of_una_eq a (proj tr) x huna
  have hno_dup := isDuplicateAck_false_of_idle a (proj tr) x hidle
  unfold dupAcks
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only
  simp [hno_ack, hno_dup]

/-- Appending `.sent tx more` keeps `deferredRtoOrigin` unchanged. -/
theorem deferredRtoOrigin_snoc_sent (a : Agreed) (tr : List (Entry Msg))
    (tx : Tx) (more : SendMore) :
    deferredRtoOrigin a (tr ++ [.sent tx more]) = deferredRtoOrigin a tr := by
  unfold deferredRtoOrigin
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Appending `.sent tx more` keeps `dupAcks` unchanged. -/
theorem dupAcks_snoc_sent (a : Agreed) (tr : List (Entry Msg))
    (tx : Tx) (more : SendMore) :
    dupAcks a (tr ++ [.sent tx more]) = dupAcks a tr := by
  unfold dupAcks
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Appending an empty-payload `.sent tx more` (such as `<RST>`) keeps `limitedSent` unchanged. -/
theorem limitedSent_snoc_sent_empty (a : Agreed) (tr : List (Entry Msg))
    (tx : Tx) (more : SendMore)
    (hdata : tx.seg.data = []) :
    limitedSent a (tr ++ [.sent tx more]) = limitedSent a tr := by
  have doct : newOctets a (proj tr) tx.seg = 0 := by
    unfold newOctets
    rw [hdata]
    split <;> rfl
  unfold limitedSent
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only
  split <;> omega

/-- Appending `.sent tx more` keeps `(lossEpisode a tr).1` unchanged. -/
theorem lossEpisode_fst_snoc_sent (a : Agreed) (tr : List (Entry Msg))
    (tx : Tx) (more : SendMore) :
    (lossEpisode a (tr ++ [.sent tx more])).1 = (lossEpisode a tr).1 := by
  unfold lossEpisode
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only
  split <;> (try split) <;> (try split) <;> simp_all

/-- Appending `.sent tx more` keeps `(lossEpisode a tr).1` unchanged when `none`. -/
theorem lossEpisode_fst_snoc_sent_none (a : Agreed) (tr : List (Entry Msg))
    (tx : Tx) (more : SendMore)
    (hnone : (lossEpisode a tr).1 = none) :
    (lossEpisode a (tr ++ [.sent tx more])).1 = none := by
  rw [lossEpisode_fst_snoc_sent, hnone]

/-- Appending `.sent tx more` keeps `rtoRecoveryPoint` unchanged. -/
theorem rtoRecoveryPoint_snoc_sent (a : Agreed) (tr : List (Entry Msg))
    (tx : Tx) (more : SendMore) :
    rtoRecoveryPoint a (tr ++ [.sent tx more]) = rtoRecoveryPoint a tr := by
  unfold rtoRecoveryPoint
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Appending `.received x` keeps `effProbeAny` unchanged. -/
theorem effProbeAny_snoc_received (a : Agreed) (p : List Event) (x : Rx) :
    effProbeAny a (p ++ [.received x]) = effProbeAny a p := by
  unfold effProbeAny
  have hw : withPrefix (p ++ [.received x]) = withPrefix p ++ [(p, Event.received x)] := by
    simpa [withPrefix, withPrefixAux] using
      TcpProtoSpec.Progress.withPrefixAux_append_list [] p [.received x]
  rw [hw, List.any_append]
  simp

/-- Appending `.sent tx` with `isEffProbe a p tx.seg = false` keeps `effProbeAny` unchanged. -/
theorem effProbeAny_snoc_sent_nonProbe (a : Agreed) (p : List Event) (tx : Tx)
    (hnp : isEffProbe a p tx.seg = false) :
    effProbeAny a (p ++ [.sent tx]) = effProbeAny a p := by
  unfold effProbeAny
  have hw : withPrefix (p ++ [.sent tx]) = withPrefix p ++ [(p, Event.sent tx)] := by
    simpa [withPrefix, withPrefixAux] using
      TcpProtoSpec.Progress.withPrefixAux_append_list [] p [.sent tx]
  rw [hw, List.any_append]
  simp [hnp]

/-- An empty-payload segment (such as `<RST>`) is never an effective zero-window probe. -/
theorem isEffProbe_false_of_empty (a : Agreed) (p : List Event) (seg : Segment)
    (hdata : seg.data = []) :
    isEffProbe a p seg = false := by
  unfold isEffProbe
  rw [hdata]
  rfl

/-- Appending `.received x m` keeps `lastTextSendAt` unchanged. -/
theorem lastTextSendAt_snoc_received (tr : List (Entry Msg)) (x : Rx) (m : RecvMore) :
    lastTextSendAt (tr ++ [.received x m]) = lastTextSendAt tr := by
  unfold lastTextSendAt
  rw [proj_snoc_received]
  have htx : txs (proj tr ++ [.received x]) = txs (proj tr) := by
    simp [txs, List.filterMap_append, Event.tx?]
  rw [htx]

/-- Appending `.sent tx more` with `tx.seg.data = []` keeps `lastTextSendAt` unchanged. -/
theorem lastTextSendAt_snoc_sent_empty (tr : List (Entry Msg)) (tx : Tx) (more : SendMore)
    (hdata : tx.seg.data = []) :
    lastTextSendAt (tr ++ [.sent tx more]) = lastTextSendAt tr := by
  unfold lastTextSendAt
  rw [proj_snoc_sent]
  have htx : txs (proj tr ++ [.sent tx]) = txs (proj tr) ++ [tx] := by
    simp [txs, List.filterMap_append, Event.tx?]
  rw [htx, List.filter_append]
  simp [hdata]

/-- Appending `.received x` keeps `ourSyns` unchanged. -/
theorem ourSyns_snoc_received (p : List Event) (x : Rx) :
    ourSyns (p ++ [.received x]) = ourSyns p := by
  simp [ourSyns, txs, List.filterMap_append, Event.tx?]

/-- Appending non-SYN `.sent tx` keeps `ourSyns` unchanged. -/
theorem ourSyns_snoc_sent_nonSyn (p : List Event) (tx : Tx)
    (hsyn : tx.seg.header.flags.syn = false) :
    ourSyns (p ++ [.sent tx]) = ourSyns p := by
  have htx : txs (p ++ [.sent tx]) = txs p ++ [tx] := by
    simp [txs, List.filterMap_append, Event.tx?]
  simp [ourSyns, htx, List.filter_append, Segment.isSyn, hsyn]

/-- `SackBoardInv` (`RunsInv`) with equal bounds forces `len.val = 0`. -/
theorem runs_len_zero_of_eq {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {r : assemble.Runs E} {u : Nat}
    (h : TcpLayerSackInv.RunsInv lwE r u u) : r.len.val = 0 := by
  obtain ⟨hlen_le, hapart, hwithin⟩ := h
  cases hb : TcpLayerSackInv.boardOf (lwE.view r.rows) r.len with
  | nil =>
    have hblen : (TcpLayerSackInv.boardOf (lwE.view r.rows) r.len).length = r.len.val := by
      simp only [TcpLayerSackInv.boardOf, List.length_map, List.length_take]
      exact Nat.min_eq_left hlen_le
    rw [hb] at hblen
    exact hblen.symm
  | cons x rest =>
    exfalso
    rw [hb] at hapart
    have hx := hwithin x (by rw [hb]; exact List.mem_cons_self)
    cases rest with
    | nil =>
      have hlt : x.1 < x.2 := hapart
      omega
    | cons _ _ =>
      have hlt : x.1 < x.2 := hapart.1
      omega

end PureLogHelpers

/-! ## 1. TIME-WAIT stay (`TcpLayerTopCloseTwStay`, `TwStayRel`) -/

section TwStay
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-- `TwRowFacts` directly from `RowsInv` and `RecordsInv`. -/
theorem twRowFacts_of_recordsInv {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} (b : Bl)
    (hRows : RowsInv mem laws config key s cs l)
    (hRec : RecordsInv laws s cs) :
    TwRowFacts mem laws config key s l b where
  idle_off_probes := fun i row _ hsel htw _ => by
    obtain ⟨_, _, _, _, _, _, hact⟩ := hsel.active
    have h4t : HasFourTuple row.state := four_of_timeWait htw
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, connWf⟩ := hRows.slot_wf i row hact.1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      inc, hlast, _, _⟩ := connWf h4t
    exact ((hRec i row hact.1).last inc hlast).2.1.tw_probes_zero htw
  ecn_off_quiet := fun i row _ hsel htw hoff => by
    obtain ⟨_, _, _, _, _, _, hact⟩ := hsel.active
    have h4t : HasFourTuple row.state := four_of_timeWait htw
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, connWf⟩ := hRows.slot_wf i row hact.1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      inc, hlast, _, _⟩ := connWf h4t
    exact ((hRec i row hact.1).last inc hlast).2.1.ecn_off_quiet h4t hoff

/-- The `time_wait_stay` field of `CloseArrivalInputs` from `RowsInv` and `RecordsInv`. -/
theorem time_wait_stay_of_recordsInv {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {now : U64} {b : Bl}
    (hRows : RowsInv mem laws config key s cs l)
    (hRec : RecordsInv laws s cs) :
    ∀ i row hasFin, TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key s l b i row hasFin →
      row.state = .TimeWait → ¬ TcpLayerTopCloseArrivalRoute.TimeWaitArrivalDue s row now →
      ∀ cs0 inc (after : conn.Conn Bf Rn) (rx : Rx) (clock : U64),
        ActiveRowInc mem laws s cs0 l i row inc → TwStayRel row after clock inc rx →
          TcpLayerTopCloseArriveTimeWait.TwStayOpen row after inc rx :=
  TcpLayerTopCloseTwStay.time_wait_stay (twRowFacts_of_recordsInv b hRows hRec)

/-- The `time_wait_stay` field of `CloseArrivalInputs` from `TcpTopInvPlus`. -/
theorem time_wait_stay_of_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {b : Bl}
    (H : TcpTopInvPlus mem laws config key s l h) :
    ∀ i row hasFin, TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key s l b i row hasFin →
      row.state = .TimeWait → ¬ TcpLayerTopCloseArrivalRoute.TimeWaitArrivalDue s row now →
      ∀ cs0 inc (after : conn.Conn Bf Rn) (rx : Rx) (clock : U64),
        ActiveRowInc mem laws s cs0 l i row inc → TwStayRel row after clock inc rx →
          TcpLayerTopCloseArriveTimeWait.TwStayOpen row after inc rx := by
  obtain ⟨cs, _, hRowsPlus, _, _⟩ := H.witness
  exact time_wait_stay_of_recordsInv hRowsPlus.1 hRowsPlus.2

/-- The `time_wait_challenge` bound directly from `RecordsInv` (`RowReads.challenge_sync`). -/
theorem time_wait_challenge_of_recordsInv {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {i : Usize} {row : conn.Conn Bf Rn} {pre : List (Inc Msg)} {inc : Inc Msg}
    (hRec : RecordsInv laws s cs) (hslot : SlotSome mem s i row)
    (htw : row.state = .TimeWait)
    (hcs : cs (slotRecordId i row) = pre ++ [inc]) :
    row.challenge.window_ms.val ≤ row.now.val ∧
    row.challenge.count.val ≤
      TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf config.receive_bytes key)
        inc.agreed (entries inc.log) row.challenge.window_ms.val := by
  have hlast : (cs (slotRecordId i row)).getLast? = some inc := by rw [hcs]; simp
  have hcsync := ((hRec i row hslot).last inc hlast).2.1.challenge_sync (four_of_timeWait htw)
  exact ⟨hcsync.1, hcsync.2 config.receive_bytes key⟩

/-- The `time_wait_challenge` bound directly from `TcpTopInvPlus`. -/
theorem time_wait_challenge_of_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {i : Usize} {row : conn.Conn Bf Rn}
    (H : TcpTopInvPlus mem laws config key s l h)
    (hslot : SlotSome mem s i row) (htw : row.state = .TimeWait) :
    ∃ cs pre inc,
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs ∧
      RowsInvPlus mem laws config key s cs l ∧
      cs (slotRecordId i row) = pre ++ [inc] ∧
      row.challenge.window_ms.val ≤ row.now.val ∧
      row.challenge.count.val ≤
        TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf config.receive_bytes key)
          inc.agreed (entries inc.log) row.challenge.window_ms.val := by
  obtain ⟨cs, hR, hRowsPlus, _, _⟩ := H.witness
  have h4t : HasFourTuple row.state := four_of_timeWait htw
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, connWf⟩ := hRowsPlus.1.slot_wf i row hslot
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    inc, hlast, _, _⟩ := connWf h4t
  have hne : cs (slotRecordId i row) ≠ [] := fun he => by rw [he] at hlast; simp at hlast
  have hcs : cs (slotRecordId i row) = (cs (slotRecordId i row)).dropLast ++ [inc] := by
    have h1 := (List.dropLast_append_getLast hne).symm
    rw [List.getLast?_eq_some_getLast hne] at hlast
    obtain rfl := Option.some.inj hlast
    exact h1
  obtain ⟨hw, hc⟩ := time_wait_challenge_of_recordsInv (config := config) (key := key)
    hRowsPlus.2 hslot htw hcs
  exact ⟨cs, _, inc, hR, hRowsPlus, hcs, hw, hc⟩

/-- `RowRecovery` preserved across `TwStayRel` onto `extendLast inc (.entry (.received x m))`. -/
theorem rowRecovery_tw_stay {row c' : conn.Conn Bf Rn} {now1 : U64}
    {inc : Inc Msg} {x : Rx} {m : RecvMore}
    (old : RowRecovery row inc)
    (oldHandoff : row.state = .TimeWait → row.retrans.first_handoff = .None)
    (htw : row.state = .TimeWait)
    (stay : TwStayRel row c' now1 inc x)
    (hest : established inc.agreed inc.proto = true)
    (huna_max : row.send.una = row.send.max)
    (hu : (sndState inc.agreed inc.proto).una = UInt32.ofNat row.send.una.val)
    (hnxt : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat row.send.max.val)
    (hu' : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat row.send.una.val)
    (hlast_send : row.incarnation.last_send.val ≤ c'.incarnation.last_send.val) :
    RowRecovery c' (TcpLayerTopRecoverable.extendLast inc (.entry (.received x m))) := by
  let inc' := TcpLayerTopRecoverable.extendLast inc (.entry (.received x m))
  have h4t : HasFourTuple row.state := four_of_timeWait htw
  have hag : inc'.agreed = inc.agreed := rfl
  have hent : entries inc'.log = entries inc.log ++ [.received x m] := by
    show entries (inc.carried ++ (inc.own ++ [.entry (.received x m)])) =
      entries (inc.carried ++ inc.own) ++ [.received x m]
    rw [← List.append_assoc, entries_snoc_entry]
  have hidle_p : (sndState inc.agreed (proj (entries inc.log))).una =
      (sndState inc.agreed (proj (entries inc.log))).nxt := by
    change (sndState inc.agreed inc.proto).una = (sndState inc.agreed inc.proto).nxt
    rw [hu, hnxt, huna_max]
  have hu'_p : (sndState inc.agreed (proj (entries inc.log) ++ [.received x])).una =
      (sndState inc.agreed (proj (entries inc.log))).una := by
    change (sndState inc.agreed (inc.proto ++ [.received x])).una = (sndState inc.agreed inc.proto).una
    rw [hu', hu]
  have hno_ack : acksNew inc.agreed (proj (entries inc.log)) x = false :=
    acksNew_false_of_una_eq inc.agreed _ x hu'_p
  have hno_dup : isDuplicateAck inc.agreed (proj (entries inc.log)) x = false :=
    isDuplicateAck_false_of_idle inc.agreed _ x hidle_p
  refine
    { newreno_sync := fun _ hsyn => by
        rw [stay.send_iss, stay.send_max] at hsyn
        have hnre : newRenoRecoveryEnd inc'.agreed (entries inc'.log) =
            newRenoRecoveryEnd inc.agreed (entries inc.log) := by
          rw [hag, hent, newRenoRecoveryEnd_snoc_received, hno_ack, hno_dup]
          simp
        rw [hnre, stay.congestion, stay.send_una, stay.send_max]
        exact old.newreno_sync h4t hsyn
      limited_sync := fun _ _ hep hdup => by
        have hlim : limitedSent inc'.agreed (entries inc'.log) =
            limitedSent inc.agreed (entries inc.log) := by
          rw [hag, hent, limitedSent_snoc_received_old inc.agreed _ x m hno_ack]
        have hlep : (lossEpisode inc.agreed (entries inc.log)).1 = none := by
          rwa [hag, hent, lossEpisode_fst_snoc_received_old inc.agreed _ x m hno_ack] at hep
        have hda : dupAcks inc.agreed (entries inc.log) < 3 := by
          rwa [hag, hent, dupAcks_snoc_received_idle inc.agreed _ x m hidle_p hu'_p] at hdup
        rw [hlim, stay.send_cold]
        exact old.limited_sync h4t hest hlep hda
      retrans_origin_sync := fun _ hflt => by
        rw [stay.send_una, stay.send_max, huna_max] at hflt
        exact absurd hflt (Nat.lt_irrefl _)
      rto_sync := fun _ hsyn rp hrp => by
        rw [stay.send_iss, stay.send_max] at hsyn
        have hrto : rtoRecoveryPoint inc'.agreed (entries inc'.log) =
            rtoRecoveryPoint inc.agreed (entries inc.log) := by
          rw [hag, hent, rtoRecoveryPoint_snoc_received, hno_ack]
          cases rtoRecoveryPoint inc.agreed (entries inc.log) <;> simp
        rw [hrto] at hrp
        rw [stay.congestion, stay.send_una, stay.send_max]
        exact old.rto_sync h4t hsyn rp hrp
      handoff_sync := fun _ _ => by
        have hfh0 : row.retrans.first_handoff = .None := oldHandoff htw
        have hfh' : c'.retrans.first_handoff = .None := by rw [stay.retrans]; exact hfh0
        have hdef0 : deferredRtoOrigin inc.agreed (entries inc.log) = none :=
          (old.handoff_sync h4t huna_max).2 hfh0
        have hdef' : deferredRtoOrigin inc'.agreed (entries inc'.log) = none := by
          rw [hag, hent]
          exact deferredRtoOrigin_snoc_received_none inc.agreed _ x m
            (earliestOutstanding_none_of_idle inc.agreed _ hidle_p) hdef0
        rw [hfh']
        exact ⟨(fun h => by cases h), fun _ => hdef'⟩
      syn_resent_timeout := fun hss => absurd hss (by rw [stay.state]; exact conn.State.noConfusion)
      karn_before := karnBefore_snoc old.karn_before (fun _ => h4t) (by rw [stay.agreed]) stay.karn
        stay.send_una stay.send_max hag hent (fun _ _ h => by cases h)
      rto_est_sync := rtoEst_of_same old.rto_est_sync (fun _ => h4t) stay.rtt
        (by rw [hag, hent, rtoAfter_estimate_snoc _ _ _ _ (fun _ _ h => by cases h)
              (fun _ h => by cases h)])
      last_send_sync := lastSendLe_of old.last_send_sync (fun _ => h4t) hlast_send
        (fun t0 ht0 => Or.inl (by rw [hent, lastTextSendAt_snoc_received] at ht0; exact ht0))
      karn_after := karnAfter_snoc old.karn_after (fun _ => h4t) (by rw [stay.agreed]) stay.karn
        stay.send_una stay.send_max hag hent (fun _ _ h => by cases h)
      deferred_origin := fun _ =>
        have hfh0 : row.retrans.first_handoff = .None := oldHandoff htw
        DeferredOriginRowInv.of_timeWait
          (by first | exact stay.state.trans htw | exact stay.state)
          (by rw [stay.retrans]; exact hfh0)
          (by
            rw [hag, hent]
            exact TcpLayerTopRowDeferredOriginRx.syn_prefix_sync_snoc_none inc.agreed _ _
              (old.deferred_origin h4t).syn_prefix_sync
              (deferredRtoOrigin_snoc_received_none inc.agreed _ x m
                (earliestOutstanding_none_of_idle inc.agreed _ hidle_p)
                ((old.handoff_sync h4t huna_max).2 hfh0)))
      una_since_far := fun _ hcase _ => by
        rcases hcase with hflt | hd
        · rw [stay.send_una, stay.send_max, huna_max] at hflt
          exact absurd hflt (Nat.lt_irrefl _)
        · rw [stay.retrans, oldHandoff htw] at hd; cases hd
      flight_cover := flightCover_of_idle
        (Nat.le_of_eq (by rw [stay.send_max, stay.send_una, huna_max])) }

/-- `RowReads` preserved across `TwStayRel` onto `extendLast inc (.entry (.received x m))`. -/
theorem rowReads_tw_stay {row c' : conn.Conn Bf Rn} {now1 : U64}
    {inc : Inc Msg} {x : Rx} {m : RecvMore}
    (old : RowReads row inc)
    (htw : row.state = .TimeWait)
    (stay : TwStayRel row c' now1 inc x)
    (hnow_le : row.now.val ≤ now1.val)
    (hmay : TcpProtoSpec.ecnMayMark inc.proto = true →
      TcpProtoSpec.ecnMayMark (inc.proto ++ [.received x]) = true)
    (hchal : c'.challenge = row.challenge ∨
      (c'.challenge.window_ms.val ≤ c'.now.val ∧
        ∀ (rb : Usize) (k : Std.Array U8 32#usize), c'.challenge.count.val ≤
          TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb k) inc.agreed
            (entries inc.log ++ [.received x m]) c'.challenge.window_ms.val))
    (huna_max : row.send.una = row.send.max) :
    RowReads c' (TcpLayerTopRecoverable.extendLast inc (.entry (.received x m))) := by
  let inc' := TcpLayerTopRecoverable.extendLast inc (.entry (.received x m))
  have hag : inc'.agreed = inc.agreed := rfl
  have hent : entries inc'.log = entries inc.log ++ [.received x m] := by
    show entries (inc.carried ++ (inc.own ++ [.entry (.received x m)])) =
      entries (inc.carried ++ inc.own) ++ [.received x m]
    rw [← List.append_assoc, entries_snoc_entry]
  have hproto : inc'.proto = inc.proto ++ [.received x] := by
    change proj (entries inc'.log) = proj (entries inc.log) ++ [.received x]
    rw [hent, proj_snoc_received]
  have hprobes0 : c'.probes_unanswered = 0#u8 := by
    rcases stay.alive with ⟨_, _, hz, _, _, _⟩ | ⟨_, hsame, _, _, _⟩
    · exact hz
    · rw [hsame]; exact old.tw_probes_zero htw
  have hst_eq : c'.state = row.state := stay.state.trans htw.symm
  have notSynRecv : c'.state ≠ .SynReceived := by rw [stay.state]; exact conn.State.noConfusion
  obtain ⟨wnd, marker⟩ := unsent_of_not (Or.inl notSynRecv)
  refine
    { ka_off_probes := kaOffProbes_of_zero hprobes0
      tw_probes_zero := twProbesZero_of_zero hprobes0
      ecn_off_quiet := fun _ off => by
        rw [stay.agreed] at off
        rw [stay.ece_off off]
        exact old.ecn_off_quiet (four_of_timeWait htw) off
      ecn_may_mark := ecnMayMark_of_mono old.ecn_may_mark hst_eq
        (by rw [stay.agreed])
        (fun _ => ecnMayMarkReady_of_not_synRecv (by rw [htw]; exact conn.State.noConfusion))
        (fun hm => by rw [hproto]; exact hmay hm)
      tw_no_handoff := twNoHandoff_of_same old.tw_no_handoff hst_eq
        (by rw [stay.retrans])
      challenge_sync := by
        rw [hag, hent]
        rcases hchal with hsame | hexact
        · exact challengeSync_of_append old.challenge_sync hst_eq (stay.now ▸ hnow_le) hsame
        · intro _; exact hexact
      syn_sent := synSent_of_not_synSent (by rw [stay.state]; exact conn.State.noConfusion)
      probe_sync := probeSync_of_same old.probe_sync hst_eq
        (by rw [stay.retrans]) stay.probe_answered
        (by rw [hag, hproto, effProbeAny_snoc_received])
      crossing_taken := crossingTaken_of_not_synRecv notSynRecv
      crossing_awaited := crossingAwaited_of_not_synRecv notSynRecv
      unsent_wnd := wnd
      unsent_crossing := marker
      awaited_syns := awaitedSyns_of_not_synRecv notSynRecv
      reopened_settled := reopenedSettled_of_not_synRecv notSynRecv
      fin_ack_owed := finAckOwed_of_tw stay.state
      awaited_fresh := awaitedFresh_of_not_synRecv notSynRecv
      synrecv_max := synRecvMaxLe_of_not_synRecv notSynRecv
      awaited_open := awaitedOpen_of_not_synRecv notSynRecv
      awaited_quiet := awaitedQuiet_of_not_synRecv notSynRecv
      syn_unseen := synUnseen_of_tw (hst_eq.trans htw)
      synack_head := synackHead_of_tw (hst_eq.trans htw)
      shift_off := shiftOff_of_same old.shift_off (stay.state.trans htw.symm)
        (by rw [stay.agreed]) (by rw [stay.agreed])
      closing_no_text := closingNoText_of_not_closing (by rw [stay.state]; exact conn.State.noConfusion)
      synack_ack := synAckAck_of_tw stay.state
      seat_reads := seatReads_of_tw stay.state
      syn_recv_fresh := synRecvFresh_of_not_synRecv notSynRecv
      rto_armed := rtoArmed_of_una_eq_max (by rw [stay.send_una, stay.send_max]; exact huna_max) }

/-- `RowRecords` preserved across `TwStayRel` onto `extendLast inc (.entry (.received x m))`. -/
theorem rowRecords_tw_stay
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row c' : conn.Conn Bf Rn} {now1 : U64}
    {inc : Inc Msg} {x : Rx} {m : RecvMore}
    (old : RowRecords lwE row inc)
    (htw : row.state = .TimeWait)
    (stay : TwStayRel row c' now1 inc x)
    (hest : established inc.agreed inc.proto = true)
    (huna_max : row.send.una = row.send.max)
    (hu : (sndState inc.agreed inc.proto).una = UInt32.ofNat row.send.una.val)
    (hnxt : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat row.send.max.val)
    (hu' : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat row.send.una.val)
    (hnow_le : row.now.val ≤ now1.val)
    (hlast_send : row.incarnation.last_send.val ≤ c'.incarnation.last_send.val)
    (hmay : TcpProtoSpec.ecnMayMark inc.proto = true →
      TcpProtoSpec.ecnMayMark (inc.proto ++ [.received x]) = true)
    (hchal : c'.challenge = row.challenge ∨
      (c'.challenge.window_ms.val ≤ c'.now.val ∧
        ∀ (rb : Usize) (k : Std.Array U8 32#usize), c'.challenge.count.val ≤
          TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb k) inc.agreed
            (entries inc.log ++ [.received x m]) c'.challenge.window_ms.val)) :
    RowRecords lwE c' (TcpLayerTopRecoverable.extendLast inc (.entry (.received x m))) := by
  let inc' := TcpLayerTopRecoverable.extendLast inc (.entry (.received x m))
  have hent : entries inc'.log = entries inc.log ++ [.received x m] := by
    show entries (inc.carried ++ (inc.own ++ [.entry (.received x m)])) =
      entries (inc.carried ++ inc.own) ++ [.received x m]
    rw [← List.append_assoc, entries_snoc_entry]
  refine ⟨rowRecovery_tw_stay old.1 old.2.1.tw_no_handoff htw stay hest huna_max hu hnxt hu' hlast_send,
    rowReads_tw_stay old.2.1 htw stay hnow_le hmay hchal huna_max,
    RowPathCong.of_idle (fun _ => stay.state),
    old.2.2.2.of_append (fun _ => four_of_timeWait htw) (by rw [stay.sacked]) hent
      (fun e he t => by simp at he; subst he; exact nofun)⟩

/-- `LastRecords` preserved across `TwStayRel` onto `pre ++ [extendLast inc (.entry (.received x m))]`. -/
theorem lastRecords_tw_stay
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row c' : conn.Conn Bf Rn} {now1 : U64}
    {pre : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore}
    (old : LastRecords lwE row (pre ++ [inc]))
    (htw : row.state = .TimeWait)
    (stay : TwStayRel row c' now1 inc x)
    (hest : established inc.agreed inc.proto = true)
    (huna_max : row.send.una = row.send.max)
    (hu : (sndState inc.agreed inc.proto).una = UInt32.ofNat row.send.una.val)
    (hnxt : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat row.send.max.val)
    (hu' : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat row.send.una.val)
    (hnow_le : row.now.val ≤ now1.val)
    (hlast_send : row.incarnation.last_send.val ≤ c'.incarnation.last_send.val)
    (hmay : TcpProtoSpec.ecnMayMark inc.proto = true →
      TcpProtoSpec.ecnMayMark (inc.proto ++ [.received x]) = true)
    (hchal : c'.challenge = row.challenge ∨
      (c'.challenge.window_ms.val ≤ c'.now.val ∧
        ∀ (rb : Usize) (k : Std.Array U8 32#usize), c'.challenge.count.val ≤
          TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb k) inc.agreed
            (entries inc.log ++ [.received x m]) c'.challenge.window_ms.val)) :
    LastRecords lwE c' (pre ++ [TcpLayerTopRecoverable.extendLast inc (.entry (.received x m))]) :=
  old.of_snoc
    (ReopenKept.of_not_synReceived (by rw [stay.state]; exact conn.State.noConfusion))
    (fun r => rowRecords_tw_stay r htw stay hest huna_max hu hnxt hu' hnow_le hlast_send hmay hchal)

/-- `RecordsInv` preserved across a single-slot `TwStayRel` update. -/
theorem recordsInv_tw_stay {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {at_ : Usize} {row c' : conn.Conn Bf Rn} {now1 : U64}
    {pre : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore}
    (hold : RecordsInv laws s cs)
    (count : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (other : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hslot : SlotSome mem s at_ row)
    (at_row : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some c'))
    (hcs_nm : cs (slotRecordId at_ row) = pre ++ [inc])
    (hcs'_nm : cs' (slotRecordId at_ row) =
      pre ++ [TcpLayerTopRecoverable.extendLast inc (.entry (.received x m))])
    (hcs'_other : ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n)
    (htw : row.state = .TimeWait)
    (stay : TwStayRel row c' now1 inc x)
    (hest : established inc.agreed inc.proto = true)
    (huna_max : row.send.una = row.send.max)
    (hu : (sndState inc.agreed inc.proto).una = UInt32.ofNat row.send.una.val)
    (hnxt : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat row.send.max.val)
    (hu' : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat row.send.una.val)
    (hnow_le : row.now.val ≤ now1.val)
    (hlast_send : row.incarnation.last_send.val ≤ c'.incarnation.last_send.val)
    (hmay : TcpProtoSpec.ecnMayMark inc.proto = true →
      TcpProtoSpec.ecnMayMark (inc.proto ++ [.received x]) = true)
    (hchal : c'.challenge = row.challenge ∨
      (c'.challenge.window_ms.val ≤ c'.now.val ∧
        ∀ (rb : Usize) (k : Std.Array U8 32#usize), c'.challenge.count.val ≤
          TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb k) inc.agreed
            (entries inc.log ++ [.received x m]) c'.challenge.window_ms.val)) :
    RecordsInv laws s' cs' := by
  have hid : slotRecordId at_ c' = slotRecordId at_ row :=
    recordId_of_generation stay.generation
  refine recordsInv_step hold count other hcs'_other hslot at_row (fun last => ?_)
  rw [hid, hcs'_nm]
  rw [hcs_nm] at last
  exact lastRecords_tw_stay last htw stay hest huna_max hu hnxt hu' hnow_le hlast_send hmay hchal

end TwStay

/-! ## 2. TIME-WAIT leave / reset & due expiry (`TcpLayerTopCloseArriveTwLeaves`, `TwResetRel`, `Due`) -/

section TwLeaves
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-- `TwResetRel` leaves the row `Closed`, so `LastRecords` holds vacuously against any log. -/
theorem lastRecords_tw_reset
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row c' : conn.Conn Bf Rn} {now1 : U64} (L : List (Inc Msg))
    (hreset : TwResetRel row c' now1) :
    LastRecords lwE c' L :=
  LastRecords.of_not_four (by rw [hreset.state]; exact id)

/-- `RecordsInv` preserved across exact-seq `<RST>` in `TIME-WAIT` (`TwResetRel`, `c'.state = .Closed`). -/
theorem recordsInv_tw_reset {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {at_ : Usize} {row c' : conn.Conn Bf Rn} {now1 : U64}
    (hold : RecordsInv laws s cs)
    (count : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (other : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hslot : SlotSome mem s at_ row)
    (at_row : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some c'))
    (hreset : TwResetRel row c' now1)
    (cs'_other : ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) :
    RecordsInv laws s' cs' :=
  recordsInv_gone hold count other hslot at_row (by rw [hreset.state]; exact id) cs'_other

/-- `RecordsInv` preserved when a second-lookup listener stays in `Listen`. -/
theorem recordsInv_listener_stay {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {index : Usize} {row listener : conn.Conn Bf Rn}
    (hold : RecordsInv laws s cs)
    (count : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (other : ∀ j, j ≠ index → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hslot : SlotSome mem s index row)
    (at_row : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows index = ok (some listener))
    (hlisten : listener.state = .Listen)
    (cs'_other : ∀ n, n ≠ slotRecordId index row → cs' n = cs n) :
    RecordsInv laws s' cs' :=
  recordsInv_gone hold count other hslot at_row (by rw [hlisten]; exact id) cs'_other

/-- Unconditional `RecordsStep` across the due `TIME-WAIT` arrival clock step and
`tick_row_for_take` close (`TcpLayerTopCloseArriveDue.time_wait_arrival_tick`). -/
theorem time_wait_arrival_tick_records {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {i : Usize} {row : conn.Conn Bf Rn}
    (now : U64) (rel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (slot : SlotSome mem s i row)
    (deadline : isTimeWaitDue row (TcpLayerTopTimersChosen.effNow s now) = true) :
    let clock := TcpLayerTopTimersChosen.effNow s now
    let steppedHost := TcpLayerTopTimersChosen.stepped s now
    ∃ after current events,
      Tcp.step_clock mem s now = ok (clock, steppedHost) ∧
      Tcp.tick_row_for_take mem steppedHost i clock = ok (true, after) ∧
      TcpLayerTopTimersTickRelOut.TickFrame mem steppedHost after i ∧
      SlotSome mem after i current ∧ current.state = .Closed ∧
      TcpTopRel mem laws config key after (l ++ events) h ∧
      RecordsStep mem laws config key s cs after (l ++ events) ∧
      (tcpHostForm config.receive_bytes key).At clock.val events ∧
      OnTime (tcpHostForm config.receive_bytes key) l events clock.val clock.val := by
  dsimp only
  let clock := TcpLayerTopTimersChosen.effNow s now
  let steppedHost := TcpLayerTopTimersChosen.stepped s now
  let clockEvents : List (CallsEv Msg) := if now > s.clock then [.clockTick now.val] else []
  obtain ⟨state, hdl⟩ := (isTimeWaitDue_eq_true_iff row clock).mp deadline
  have reached : row.state = .TimeWait ∧
      ((row.timers.time_wait.val ≤ clock.val ∧ row.timers.time_wait.val < seq.FAR.val) ∨
        (clock = seq.FAR ∧ row.incarnation.tw_at_far = true)) :=
    ⟨state, hdl.imp (fun finite => ⟨finite.2, finite.1⟩) id⟩
  obtain ⟨clockRun, sameRows, sameClock, clockTime, steppedRel, steppedReads,
    steppedRows, steppedNotBefore, steppedDue, atClock, onTimeClock⟩ :=
      TcpLayerTopTimersReset.step_clock_rel_with_reads now rel hR hRows hNB hDue
  have steppedSlot : SlotSome mem steppedHost i row := by
    unfold SlotSome
    rw [show steppedHost.rows = s.rows from sameRows]
    exact slot
  obtain ⟨after, current, _, tickRun, frame, currentSlot, currentClosed, mutate, written, actual⟩ :=
    TcpLayerTopCloseArriveDue.time_wait_take_tick laws clock steppedSlot
      (steppedNotBefore.timers_wake_eq i row steppedSlot)
      ((isTimeWaitDue_eq_true_iff row clock).mpr ⟨state, hdl⟩)
  obtain ⟨tickEvents, kept, atTick, _, _, _, closed1, _, cs', reads', rows', nb', due', off', onTimeTick⟩ :=
    TcpLayerTopTimersTickCloseTw.tick_row_tw_rel_with_timing
      steppedRel steppedReads steppedRows steppedNotBefore steppedDue sameClock
      steppedSlot mutate actual reached
  rw [← written] at kept rows' nb' due'
  rw [← clockTime] at atClock onTimeClock
  have hrecStep : RecordsStep mem laws config key s cs after (l ++ (clockEvents ++ tickEvents)) := by
    refine ⟨cs', ?_, ?_, ?_, ?_, fun hold => ?_⟩
    · simpa only [List.append_assoc] using reads'
    · simpa only [List.append_assoc] using rows'
    · simpa only [List.append_assoc] using nb'
    · simpa only [List.append_assoc] using due'
    · have holdStepped : RecordsInv laws steppedHost cs :=
        recordsInv_of_rows_eq hold sameRows
      have hrecAfter := recordsInv_write_gone holdStepped steppedSlot mutate
        (by rw [closed1]; exact id) off'
      rwa [← written] at hrecAfter
  refine ⟨after, current, clockEvents ++ tickEvents, clockRun, tickRun, frame,
    currentSlot, currentClosed, ?_, hrecStep, ?_, ?_⟩
  · simpa only [List.append_assoc] using kept
  · intro e member t timeOf
    rcases List.mem_append.mp member with before | later
    · exact atClock e before t timeOf
    · exact atTick e later t timeOf
  · intro recoverable
    simpa only [List.append_assoc] using onTimeTick (onTimeClock recoverable)

/-- Offered full-queue due `TIME-WAIT` completion carrying `RecordsStep` (`ArriveOblRecords`). -/
theorem finish_time_wait_due_untaken_records
    {s after : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l events : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key s l h)
    (full : s.owed_len = Slice.len ((owedLaw laws).view s.owed))
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (control : (tcpHostForm config.receive_bytes key).controlOnly l
      (tcpReading.below (downs h) (.record b)))
    (arrived : (tcpTakes mem).arrive s now b = ok (.Done, after))
    (kept : TcpTopRel mem laws config key after (l ++ events) h)
    (recStep : RecordsStep mem laws config key s cs after (l ++ events))
    (atTime : (tcpHostForm config.receive_bytes key).At
      ((tcpHostForm config.receive_bytes key).clock l now) events)
    (onTime : OnTime (tcpHostForm config.receive_bytes key) l events
      ((tcpHostForm config.receive_bytes key).clock l now)
      ((tcpHostForm config.receive_bytes key).clock l now)) :
    ArriveOblRecords mem laws config key s cs l h now b := by
  have positive : 0 < s.owed_len.val := by
    rw [full, Slice.len_val]
    exact rel.clock_inv.owed_cap_pos
  have offered : TcpTopRel mem laws config key after (l ++ events) (h ++ [.offered b]) := by
    refine { kept with kept := { kept.kept with below := ?_, above := ?_, up := ?_, down := ?_ } }
    · simpa [tookBelow_append, tookBelow] using kept.kept.below
    · simpa [tookAbove_append, tookAbove] using kept.kept.above
    · simpa only [ups_append, show ups ([.offered b] : List LayerEv) = [] from rfl,
        List.append_nil] using kept.kept.up
    · simpa only [downs_append, show downs ([.offered b] : List LayerEv) = [] from rfl,
        List.append_nil] using kept.kept.down
  exact ⟨.Done, after, arrived, trivial,
    Or.inr ⟨rfl, prepare positive, control, events, ⟨offered, recStep⟩, atTime, onTime⟩⟩

/-- **Carried** `arrive_time_wait_due_full_queue`: a full reset ring leaves a non-reset input
offered with `ArriveOblRecords`, unless the second lookup selects a listener (in which case
`after` also carries `RecordsStep` from `(s, cs)`). -/
theorem arrive_time_wait_due_full_queue_records
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (target : TargetsRow mem s b i row hasFin)
    (deadline : isTimeWaitDue row (TcpLayerTopTimersChosen.effNow s now) = true)
    (unicast : DestinationUnicast b)
    (full : s.owed_len = Slice.len ((owedLaw laws).view s.owed))
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (noReset : ∀ proto dg net bytes decoded seg,
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok seg →
      ((seg.flags &&& arrive.RST) != 0#u8) = false) :
    ArriveOblRecords mem laws config key s cs l h now b ∨
      ∃ rows after events index listener net sourcePort destinationPort,
        let start : Tcp M Bf Rn Rw Ow := { s with rows := rows }
        Tcp.tick_row_for_take mem (TcpLayerTopTimersChosen.stepped start now) i
          (TcpLayerTopTimersChosen.effNow start now) = ok (true, after) ∧
        TcpTopRel mem laws config key after (l ++ events) h ∧
        RecordsStep mem laws config key s cs after (l ++ events) ∧
        index ≠ i ∧ SlotSome mem after index listener ∧ listener.state = .Listen ∧
        Tcp.find_for mem after net sourcePort destinationPort = ok (some index) := by
  have state := ((isTimeWaitDue_eq_true_iff row (TcpLayerTopTimersChosen.effNow s now)).mp deadline).1
  obtain ⟨proto, dg, src, dst, net, bytes, decoded, sy, input, addresses, network, data,
    decode, syns, keep, find, slot, fin⟩ := target
  let ce := dgCeBit dg
  have readCe : ce_of net dg = ok ce := ce_of_eq_dgCeBit addresses network
  have closing : IsClosingState row.state ∨ (IsOpenDataState row.state ∧ hasFin = true) :=
    .inl (by rw [state]; trivial)
  obtain ⟨rows, same, raw⟩ :=
    TcpLayerTopCloseArriveUntaken.take_with_ce_phase3_to_general_received mem laws s net bytes sy ce now
      decode find slot fin closing
  let start : Tcp M Bf Rn Rw Ow := { s with rows := rows }
  have eqStart : TcpLayerTopHandshakeRowSpecs.TcpRowsEquiv mem start s :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, same.1, same.2⟩
  have startRel : TcpTopRel mem laws config key start l h :=
    TcpLayerTopHandshakeRowSpecs.tcpTopRel_of_rowsEquiv eqStart rel
  have startRows : RowsInv mem laws config key start cs l :=
    TcpLayerTopHandshakeSynSentDue.rowsInv_of_rowsEquiv eqStart hRows
  have startNB : NotBeforeInv mem laws start cs l :=
    TcpLayerTopHandshakeSynSentDue.notBeforeInv_of_rowsEquiv eqStart hNB
  have startDue : DueInv mem laws start cs l :=
    TcpLayerTopHandshakeSynSentDue.dueInv_of_rowsEquiv eqStart hDue
  have startSlot : SlotSome mem start i row := by
    obtain ⟨cnt, hcnt, hlt, hr⟩ := slot
    exact ⟨cnt, same.1.trans hcnt, hlt, (same.2 i).trans hr⟩
  have found : Tcp.find_for mem start net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i) :=
    TcpLayerTopCloseArriveUntaken.find_for_congr_ok mem same net _ _ find
  have publicRun : ∀ r after, Tcp.take_general mem start net bytes sy ce now = ok (r, after) →
      (tcpTakes mem).arrive s now b = ok (.Done, after) := by
    intro r after run
    have rerun : Tcp.take_general mem { s with clock := TcpLayerTopTimersChosen.effNow s now, rows := rows }
        net bytes sy ce (TcpLayerTopTimersChosen.effNow s now) =
        Tcp.take_general mem start net bytes sy ce now := by
      unfold Tcp.take_general Tcp.step_clock
      by_cases later : now > s.clock
      · have notLater : ¬ now > now := Nat.lt_irrefl _
        simp only [TcpLayerTopTimersChosen.effNow, later, ↓reduceIte, notLater, start, bind_ok, uncurry_apply_pair]
      · simp only [TcpLayerTopTimersChosen.effNow, later, ↓reduceIte, lt_irrefl, start, bind_ok, uncurry_apply_pair]
    rw [input]
    exact TcpLayerTopCloseArriveUntaken.takes_arrive_of_take_with_ce mem s after now proto dg
      addresses network data syns readCe (raw.trans (rerun.trans run))
      (unicast _ _ _ _ _ input addresses network)
  obtain ⟨_, _, _, offset, _⟩ := TcpLayerTopCloseArriveUntaken.decode_received_ok_hdr_facts decode
  obtain ⟨seg, segment, _, _, flags, _⟩ := TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes offset
  have keepSegment : syn_ignored seg.flags sy net = ok false := by rw [flags]; exact keep
  have rowsSame : (TcpLayerTopTimersChosen.stepped start now).rows = start.rows := by
    unfold TcpLayerTopTimersChosen.stepped
    split <;> rfl
  have findBefore : Tcp.find_for mem (TcpLayerTopTimersChosen.stepped start now) net
      decoded.fields.source_port decoded.fields.destination_port = ok (some i) := by
    unfold Tcp.find_for at found ⊢
    rwa [rowsSame]
  have deadlineStart : isTimeWaitDue row (TcpLayerTopTimersChosen.effNow start now) = true := deadline
  obtain ⟨after, current, events, step, tick, frame, currentSlot, closed, kept, recStepStart, atTime, onTime⟩ :=
    time_wait_arrival_tick_records now startRel hR startRows startNB startDue startSlot deadlineStart
  have recStep : RecordsStep mem laws config key s cs after (l ++ events) := by
    obtain ⟨cs', r1, r2, r3, r4, hrec⟩ := recStepStart
    exact ⟨cs', r1, r2, r3, r4, fun hold =>
      hrec (recordsInv_of_rows hold same.1 same.2)⟩
  rcases TcpLayerTopHandshakeSynRecvTake.find_after_tick_spec laws after i current true net
    decoded.fields.source_port decoded.fields.destination_port currentSlot with next | ⟨_, noMatch⟩
  · obtain ⟨index, listener, listenerSlot, foundNext⟩ := next
    have steppedSlot : SlotSome mem (TcpLayerTopTimersChosen.stepped start now) i row := by
      unfold SlotSome; rwa [rowsSame]
    obtain ⟨_, _, _, _, _, _, steppedRows, _, _, _, _⟩ :=
      TcpLayerTopTimersReset.step_clock_rel_with_reads now startRel hR startRows startNB startDue
    obtain ⟨different, listening⟩ := TcpLayerTopCloseArriveDue.time_wait_next_listener
      steppedRows frame steppedSlot state currentSlot closed listenerSlot findBefore foundNext
    exact .inr ⟨rows, after, events, index, listener, net, decoded.fields.source_port,
      decoded.fields.destination_port, tick, kept, recStep, different, listenerSlot, listening, foundNext⟩
  · have fullAfter : after.owed_len = Slice.len ((owedLaw laws).view after.owed) := by
      rw [frame.owed_len, frame.owed]
      unfold TcpLayerTopTimersChosen.stepped
      split <;> exact full
    have notRst := noReset proto dg net bytes decoded seg input data decode segment
    obtain ⟨present, echo, stamps⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists seg
    have untakenRun := (TcpLayerTopHandshakeSynRecvTake.take_general_after_tick_no_match_spec
      mem laws start (TcpLayerTopTimersChosen.stepped start now) after net bytes sy ce now
      (TcpLayerTopTimersChosen.effNow start now) decoded seg i present echo
      step decode segment keepSegment stamps findBefore tick noMatch).1 fullAfter notRst
    have arrived := publicRun .Untaken after untakenRun
    have four : HasFourTuple row.state := four_of_timeWait state
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, connWf⟩ := hRows.slot_wf i row slot
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      inc, last, matched, _⟩ := connWf four
    have active : ActiveRowInc mem laws s cs l i row inc :=
      ⟨slot, by rw [state]; exact conn.State.noConfusion, last, matched⟩
    have nonempty : cs (slotRecordId i row) ≠ [] := fun e => by rw [e] at last; cases last
    have splitCs : cs (slotRecordId i row) = (cs (slotRecordId i row)).dropLast ++ [inc] := by
      have h1 := (List.dropLast_append_getLast nonempty).symm
      rw [List.getLast?_eq_some_getLast nonempty] at last
      obtain rfl := Option.some.inj last
      exact h1
    obtain ⟨localPort, remotePort, directions⟩ :=
      TcpLayerTopCloseArriveUntaken.find_for_conn_ends mem s net decoded.fields.source_port
        decoded.fields.destination_port i row find slot four
    have reversed : TcpLayerTopCloseArriveUntaken.NetMatches net row.ends.network := by
      cases netEq : net <;> cases rowNet : row.ends.network <;> rw [netEq, rowNet] at directions <;>
        unfold TcpLayerTopCloseArriveUntaken.NetMatches at directions ⊢ <;>
        first | exact False.elim directions | exact ⟨directions.2.symm, directions.1.symm⟩
    obtain ⟨_, _, _, addr0, readFamily, _, _, families⟩ :=
      TcpLayerTopCloseArriveUntaken.dg_addresses_ok dg
    rw [addresses] at addr0; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective addr0)
    rw [network] at readFamily; obtain rfl := Option.some.inj (Result.ok_injective readFamily)
    obtain ⟨remote, local_, _⟩ := pair_addrs_and_network_of_match families reversed
    let pair := matched.pair_eq four
    obtain ⟨spec, received, header, _⟩ :=
      TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
    have wire : Received (TcpSegmentRfc.netOf net) (tcpOcts bytes.val) (.accept spec) := by
      cases net <;> exact received
    have nativeRst := TcpLayerArrive.has_rst seg.flags
    rw [arrive_has_spec, notRst] at nativeRst
    have control := TcpLayerTopCloseArriveTimeWait.timeWait_controlOnly (h := h) (proto := proto)
      hR active splitCs state addresses network data (received_netSwap wire)
      (pair ▸ local_) (pair ▸ remote)
      (by rw [← pair, header]; unfold endsToPair; rw [localPort])
      (by rw [← pair, header]; unfold endsToPair; rw [remotePort])
      (by rw [header, ← flags]; exact (Result.ok_injective nativeRst).symm)
    rw [← input] at control
    have clockEq := TcpLayerTopTimersReset.effNow_eq_clock now rel.clock_inv
    change (tcpHostForm config.receive_bytes key).At (TcpLayerTopTimersChosen.effNow s now).val events at atTime
    change OnTime (tcpHostForm config.receive_bytes key) l events
      (TcpLayerTopTimersChosen.effNow s now).val (TcpLayerTopTimersChosen.effNow s now).val at onTime
    rw [clockEq] at atTime onTime
    exact .inl (finish_time_wait_due_untaken_records now b rel full prepare control arrived kept recStep atTime onTime)

/-- **Carried (`TcpTopInvPlus`)** `arrive_time_wait_due_full_queue`: either `ArriveOblPlus`
holds directly, or the second lookup after the due `TIME-WAIT` close selects a listener on
a `TcpTopInvPlus` host `after`. -/
theorem arrive_time_wait_due_full_queue_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (now : U64) (b : Bl) (H : TcpTopInvPlus mem laws config key s l h)
    (target : TargetsRow mem s b i row hasFin)
    (deadline : isTimeWaitDue row (TcpLayerTopTimersChosen.effNow s now) = true)
    (unicast : DestinationUnicast b)
    (full : s.owed_len = Slice.len ((owedLaw laws).view s.owed))
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (noReset : ∀ proto dg net bytes decoded seg,
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok seg →
      ((seg.flags &&& arrive.RST) != 0#u8) = false) :
    ArriveOblPlus mem laws config key s l h now b ∨
      ∃ rows after events index listener net sourcePort destinationPort,
        let start : Tcp M Bf Rn Rw Ow := { s with rows := rows }
        Tcp.tick_row_for_take mem (TcpLayerTopTimersChosen.stepped start now) i
          (TcpLayerTopTimersChosen.effNow start now) = ok (true, after) ∧
        TcpTopInvPlus mem laws config key after (l ++ events) h ∧
        index ≠ i ∧ SlotSome mem after index listener ∧ listener.state = .Listen ∧
        Tcp.find_for mem after net sourcePort destinationPort = ok (some index) := by
  obtain ⟨cs, hR, hRowsPlus, hNB, hDue⟩ := H.witness
  rcases arrive_time_wait_due_full_queue_records now b H.toRel hR hRowsPlus.1 hNB hDue
    target deadline unicast full prepare noReset with oblRec |
      ⟨rows, after, events, index, listener, net, sp, dp, tick, kept, recStep, diff, slot, lis, found⟩
  · exact .inl (TcpLayerTopArriveOver.ArriveOblOver.mono
      (fun _ _ _ hr => TcpTopInvPlus.of_step hr.1 hr.2 hRowsPlus.2) oblRec)
  · exact .inr ⟨rows, after, events, index, listener, net, sp, dp, tick,
      TcpTopInvPlus.of_step kept recStep hRowsPlus.2, diff, slot, lis, found⟩

end TwLeaves

/-! ## 3. TIME-WAIT no-room (`TcpLayerTopCloseArriveTwNoRoom`, `RestoreRow`, `restoredRow`) -/

section TwNoRoom
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Field equalities and bounds on `restoredRow tentative live.incarnation mask` needed by
`RowRecords` beyond `RestoreRow`. -/
theorem restoredRow_reads_fields {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {lwB : PoolProofs.Lawful bR bM}
    {row live tentative : conn.Conn B E} {now1 : U64} {mask : U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    (pres : TwPreserved row live now1)
    (_facts : ReopenNativeFacts lwB live tentative decoded seg live.ends now1) :
    let c := TcpLayerTopHandshakeSynRecvEndNextResumed.restoredRow tentative live.incarnation mask
    c.retrans.first_handoff = row.retrans.first_handoff ∧
    c.retrans.probe_seen = row.retrans.probe_seen ∧
    c.probe_answered = row.probe_answered ∧
    c.ecn.ece_owed = row.ecn.ece_owed ∧
    c.karn = row.karn ∧
    c.challenge.window_ms = row.challenge.window_ms ∧
    c.challenge.count.val ≤ row.challenge.count.val ∧
    (live.probes_unanswered = 0#u8 → c.probes_unanswered = 0#u8) ∧
    (row.incarnation.last_send.val ≤ live.incarnation.last_send.val →
      row.incarnation.last_send.val ≤ c.incarnation.last_send.val) := by
  dsimp only [TcpLayerTopHandshakeSynRecvEndNextResumed.restoredRow,
    TcpLayerTopTimersTickRto.timeWaitRestoreRow]
  refine ⟨congrArg (·.first_handoff) pres.retrans, congrArg (·.probe_seen) pres.retrans,
    pres.probe_answered, pres.ecn_ece, pres.karn,
    congrArg (·.window_ms) pres.challenge, ?_, id, id⟩
  show (if live.incarnation.challenge.count > tentative.settings.challenge_limit
      then tentative.settings.challenge_limit else live.incarnation.challenge.count).val ≤
    row.challenge.count.val
  have hcnt : live.incarnation.challenge.count.val = row.challenge.count.val :=
    congrArg (fun ch => ch.count.val) pres.challenge
  by_cases hgt : live.incarnation.challenge.count > tentative.settings.challenge_limit
  · have hlt : tentative.settings.challenge_limit.val < live.incarnation.challenge.count.val := hgt
    simp only [hgt, ↓reduceIte]
    omega
  · simp only [hgt, ↓reduceIte]
    omega

/-- `entries (rstInc inc x m tx more).log` expands to `entries inc.log ++ [.received x m, .sent tx more]`. -/
theorem rstInc_entries (inc : Inc Msg) (x : Rx) (m : RecvMore) (tx : Tx) (more : SendMore) :
    entries (rstInc inc x m tx more).log = entries inc.log ++ [.received x m, .sent tx more] := by
  unfold rstInc TcpLayerTopRecoverable.extendLast
  show entries (inc.carried ++ ((inc.own ++ [.entry (.received x m)]) ++ [.entry (.sent tx more)])) =
    entries (inc.carried ++ inc.own) ++ [.received x m, .sent tx more]
  rw [← List.append_assoc, entries_snoc_entry,
    ← List.append_assoc, entries_snoc_entry, List.append_assoc]
  rfl

/-- `(rstInc inc x m tx more).proto` expands to `(inc.proto ++ [.received x]) ++ [.sent tx]`. -/
theorem rstInc_proto (inc : Inc Msg) (x : Rx) (m : RecvMore) (tx : Tx) (more : SendMore) :
    (rstInc inc x m tx more).proto = (inc.proto ++ [.received x]) ++ [.sent tx] := by
  change proj (entries (rstInc inc x m tx more).log) = _
  have hsplit : entries (rstInc inc x m tx more).log =
      (entries inc.log ++ [.received x m]) ++ [.sent tx more] := by
    rw [rstInc_entries]; simp
  rw [hsplit, proj_snoc_sent, proj_snoc_received]
  rfl

/-- `RowRecovery` preserved across `RestoreRow row c` and `rstInc inc x m tx more`
(`TIME-WAIT` no-room `<RST>` reply). -/
theorem rowRecovery_tw_noRoom {row c : conn.Conn Bf Rn}
    {inc : Inc Msg} {x : Rx} {m : RecvMore} {tx : Tx} {more : SendMore}
    (old : RowRecovery row inc)
    (oldHandoff : row.state = .TimeWait → row.retrans.first_handoff = .None)
    (htw : row.state = .TimeWait)
    (R : RestoreRow row c)
    (hest : established inc.agreed inc.proto = true)
    (hhandoff : c.retrans.first_handoff = row.retrans.first_handoff)
    (hlast_send : row.incarnation.last_send.val ≤ c.incarnation.last_send.val)
    (huna_max : row.send.una = row.send.max)
    (hu : (sndState inc.agreed inc.proto).una = UInt32.ofNat row.send.una.val)
    (hnxt : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat row.send.max.val)
    (hx_ne : x.d.action ≠ .process)
    (htx_syn : tx.seg.header.flags.syn = false)
    (htx_data : tx.seg.data = []) :
    RowRecovery c (rstInc inc x m tx more) := by
  let inc2 := rstInc inc x m tx more
  have h4t : HasFourTuple row.state := four_of_timeWait htw
  have hag : inc2.agreed = inc.agreed := rfl
  have hent12 : entries inc2.log = (entries inc.log ++ [.received x m]) ++ [.sent tx more] := by
    rw [rstInc_entries]; simp
  have hsnd_rx : sndState inc.agreed (proj (entries inc.log) ++ [.received x]) =
      sndState inc.agreed (proj (entries inc.log)) :=
    TcpLayerTopDataArriveRfcCore.sndState_snoc_nonProcess inc.agreed (proj (entries inc.log)) x hx_ne
  have hidle_p : (sndState inc.agreed (proj (entries inc.log))).una =
      (sndState inc.agreed (proj (entries inc.log))).nxt := by
    change (sndState inc.agreed inc.proto).una = (sndState inc.agreed inc.proto).nxt
    rw [hu, hnxt, huna_max]
  have hu_rx : (sndState inc.agreed (proj (entries inc.log) ++ [.received x])).una =
      (sndState inc.agreed (proj (entries inc.log))).una := by
    rw [hsnd_rx]
  have hno_ack : acksNew inc.agreed (proj (entries inc.log)) x = false :=
    acksNew_false_of_una_eq inc.agreed _ x hu_rx
  have hno_dup : isDuplicateAck inc.agreed (proj (entries inc.log)) x = false :=
    isDuplicateAck_false_of_idle inc.agreed _ x hidle_p
  have hnot_syn : tx.seg.isSyn = false := by simp [Segment.isSyn, htx_syn]
  refine
    { newreno_sync := fun _ hsyn => by
        rw [R.send] at hsyn
        have hnre1 : newRenoRecoveryEnd inc.agreed (entries inc.log ++ [.received x m]) =
            newRenoRecoveryEnd inc.agreed (entries inc.log) := by
          rw [newRenoRecoveryEnd_snoc_received, hno_ack, hno_dup]; simp
        have hnre2 : newRenoRecoveryEnd inc2.agreed (entries inc2.log) =
            newRenoRecoveryEnd inc.agreed (entries inc.log) := by
          rw [hag, hent12, newRenoRecoveryEnd_snoc_sent, hnot_syn, Bool.and_false]
          simp [hnre1]
        rw [hnre2, R.congestion, R.send]
        exact old.newreno_sync h4t hsyn
      limited_sync := fun _ _ hep hdup => by
        have hlim : limitedSent inc2.agreed (entries inc2.log) =
            limitedSent inc.agreed (entries inc.log) := by
          rw [hag, hent12, limitedSent_snoc_sent_empty _ _ tx more htx_data,
            limitedSent_snoc_received_old inc.agreed _ x m hno_ack]
        have hlep : (lossEpisode inc.agreed (entries inc.log)).1 = none := by
          rwa [hag, hent12, lossEpisode_fst_snoc_sent,
            lossEpisode_fst_snoc_received_old inc.agreed _ x m hno_ack] at hep
        have hda : dupAcks inc.agreed (entries inc.log) < 3 := by
          rwa [hag, hent12, dupAcks_snoc_sent,
            dupAcks_snoc_received_idle inc.agreed _ x m hidle_p hu_rx] at hdup
        rw [hlim, R.send_cold]
        exact old.limited_sync h4t hest hlep hda
      retrans_origin_sync := fun _ hflt => by
        rw [R.send, huna_max] at hflt
        exact absurd hflt (Nat.lt_irrefl _)
      rto_sync := fun _ hsyn rp hrp => by
        rw [R.send] at hsyn
        have hrto2 : rtoRecoveryPoint inc2.agreed (entries inc2.log) =
            rtoRecoveryPoint inc.agreed (entries inc.log) := by
          rw [hag, hent12, rtoRecoveryPoint_snoc_sent, rtoRecoveryPoint_snoc_received, hno_ack]
          cases rtoRecoveryPoint inc.agreed (entries inc.log) <;> simp
        rw [hrto2] at hrp
        rw [R.congestion, R.send]
        exact old.rto_sync h4t hsyn rp hrp
      handoff_sync := fun _ _ => by
        have hfh0 : row.retrans.first_handoff = .None := oldHandoff htw
        have hfh' : c.retrans.first_handoff = .None := hhandoff.trans hfh0
        have hdef0 : deferredRtoOrigin inc.agreed (entries inc.log) = none :=
          (old.handoff_sync h4t huna_max).2 hfh0
        have hdef2 : deferredRtoOrigin inc2.agreed (entries inc2.log) = none := by
          rw [hag, hent12, deferredRtoOrigin_snoc_sent]
          exact deferredRtoOrigin_snoc_received_none inc.agreed _ x m
            (earliestOutstanding_none_of_idle inc.agreed _ hidle_p) hdef0
        rw [hfh']
        exact ⟨(fun h => by cases h), fun _ => hdef2⟩
      syn_resent_timeout := fun hss => absurd hss (by rw [R.state]; exact conn.State.noConfusion)
      karn_before := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ y hy1 hy2 _ => by
        rw [R.send, huna_max] at hy1; rw [R.send] at hy2; omega
      karn_after := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ y hy1 hy2 _ => by
        rw [R.send, huna_max] at hy1; rw [R.send] at hy2; omega
      flight_cover := flightCover_of_idle (Nat.le_of_eq (by rw [R.send, huna_max]))
      rto_est_sync := rtoEst_of_same old.rto_est_sync (fun _ => h4t) R.rtt
        (by rw [hag, rstInc_entries, rtoAfter_estimate_append _ _ _ _
              (fun e he => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                rcases he with rfl | rfl <;> exact ⟨(fun _ _ h => by cases h), (fun _ h => by cases h)⟩)])
      last_send_sync := lastSendLe_of old.last_send_sync (fun _ => h4t) hlast_send
        (fun t0 ht0 => Or.inl (by
          rw [hent12, lastTextSendAt_snoc_sent_empty _ tx more htx_data,
            lastTextSendAt_snoc_received] at ht0
          exact ht0))
      deferred_origin := fun _ =>
        have hfh0 : row.retrans.first_handoff = .None := oldHandoff htw
        have hdef1 : deferredRtoOrigin inc.agreed (entries inc.log ++ [.received x m]) = none :=
          deferredRtoOrigin_snoc_received_none inc.agreed _ x m
            (earliestOutstanding_none_of_idle inc.agreed _ hidle_p)
            ((old.handoff_sync h4t huna_max).2 hfh0)
        DeferredOriginRowInv.of_timeWait
          (by first | exact R.state.trans htw | exact R.state)
          (hhandoff.trans hfh0)
          (by
            rw [hag, hent12]
            exact TcpLayerTopRowDeferredOriginRx.syn_prefix_sync_snoc_none inc.agreed _ _
              (TcpLayerTopRowDeferredOriginRx.syn_prefix_sync_snoc_none inc.agreed _ _
                (old.deferred_origin h4t).syn_prefix_sync hdef1)
              (by rw [deferredRtoOrigin_snoc_sent]; exact hdef1))
      una_since_far := fun _ hcase _ => by
        rcases hcase with hflt | hd
        · rw [R.send, huna_max] at hflt
          exact absurd hflt (Nat.lt_irrefl _)
        · rw [hhandoff, oldHandoff htw] at hd; cases hd }

/-- `RowReads` preserved across `RestoreRow row c` and `rstInc inc x m tx more`
(`TIME-WAIT` no-room `<RST>` reply). -/
theorem rowReads_tw_noRoom {row c : conn.Conn Bf Rn}
    {inc : Inc Msg} {x : Rx} {m : RecvMore} {tx : Tx} {more : SendMore}
    (old : RowReads row inc)
    (htw : row.state = .TimeWait)
    (R : RestoreRow row c)
    (hprobes0 : c.probes_unanswered = 0#u8)
    (hhandoff : c.retrans.first_handoff = row.retrans.first_handoff)
    (hprobe_seen : c.retrans.probe_seen = row.retrans.probe_seen)
    (hprobe_ans : c.probe_answered = row.probe_answered)
    (hece : c.ecn.ece_owed = row.ecn.ece_owed)
    (hchal_win : c.challenge.window_ms = row.challenge.window_ms)
    (hchal_cnt : c.challenge.count.val ≤ row.challenge.count.val)
    (hx_ne : x.d.action ≠ .process)
    (hnc : crossingSynAck inc.proto x = false)
    (htx_syn : tx.seg.header.flags.syn = false)
    (htx_data : tx.seg.data = [])
    (huna_max : row.send.una = row.send.max) :
    RowReads c (rstInc inc x m tx more) := by
  let inc2 := rstInc inc x m tx more
  have hst_eq : c.state = row.state := R.state.trans htw.symm
  have hag : inc2.agreed = inc.agreed := rfl
  have hent : entries inc2.log = entries inc.log ++ [.received x m, .sent tx more] :=
    rstInc_entries inc x m tx more
  have hproto : inc2.proto = (inc.proto ++ [.received x]) ++ [.sent tx] :=
    rstInc_proto inc x m tx more
  have hmay : TcpProtoSpec.ecnMayMark inc.proto = true →
      TcpProtoSpec.ecnMayMark inc2.proto = true := by
    intro hm
    have hm1 : TcpProtoSpec.ecnMayMark (inc.proto ++ [.received x]) = TcpProtoSpec.ecnMayMark inc.proto :=
      (TcpLayerTopDataArriveRfcCore.ecn_observers_snoc_nonProcess inc.agreed inc.proto x hx_ne hnc).2.1
    rw [hproto]
    refine ecnMayMark_append (inc.proto ++ [.received x]) [.sent tx] ?_
      (fun e he => ⟨tx, List.mem_singleton.mp he⟩) (hm1.trans hm)
    intro y hy
    simp [txs, Event.tx?] at hy
    subst hy
    simp [Segment.isSyn, htx_syn]
  have hchal_base := challengeSync_of_append (row := row)
    (row' := { c with incarnation.challenge := row.challenge })
    (es := [.received x m, .sent tx more])
    old.challenge_sync hst_eq R.now_le rfl
  have notSynRecv : c.state ≠ .SynReceived := by rw [R.state]; exact conn.State.noConfusion
  obtain ⟨wnd, marker⟩ := unsent_of_not (Or.inl notSynRecv)
  refine
    { ka_off_probes := kaOffProbes_of_zero hprobes0
      tw_probes_zero := twProbesZero_of_zero hprobes0
      ecn_off_quiet := ecnOffQuiet_of_same old.ecn_off_quiet hst_eq
        (by rw [R.agreed]) hece
      ecn_may_mark := ecnMayMark_of_mono old.ecn_may_mark hst_eq
        (by rw [R.agreed])
        (fun _ => ecnMayMarkReady_of_not_synRecv (by rw [htw]; exact conn.State.noConfusion)) hmay
      tw_no_handoff := twNoHandoff_of_same old.tw_no_handoff hst_eq hhandoff
      challenge_sync := fun four => by
        obtain ⟨hw, hc⟩ := hchal_base four
        refine ⟨by rw [hchal_win]; exact hw, fun rb k => ?_⟩
        rw [hag, hent, hchal_win]
        exact Nat.le_trans hchal_cnt (hc rb k)
      syn_sent := synSent_of_not_synSent (by rw [R.state]; exact conn.State.noConfusion)
      probe_sync := probeSync_of_same old.probe_sync hst_eq hprobe_seen hprobe_ans
        (by rw [hag, hproto, effProbeAny_snoc_sent_nonProbe _ _ tx
              (isEffProbe_false_of_empty _ _ tx.seg htx_data),
              effProbeAny_snoc_received])
      crossing_taken := crossingTaken_of_not_synRecv notSynRecv
      crossing_awaited := crossingAwaited_of_not_synRecv notSynRecv
      unsent_wnd := wnd
      unsent_crossing := marker
      awaited_syns := awaitedSyns_of_not_synRecv notSynRecv
      reopened_settled := reopenedSettled_of_not_synRecv notSynRecv
      fin_ack_owed := finAckOwed_of_tw (hst_eq.trans htw)
      awaited_fresh := awaitedFresh_of_not_synRecv notSynRecv
      synrecv_max := synRecvMaxLe_of_not_synRecv notSynRecv
      awaited_open := awaitedOpen_of_not_synRecv notSynRecv
      awaited_quiet := awaitedQuiet_of_not_synRecv notSynRecv
      syn_unseen := synUnseen_of_tw (hst_eq.trans htw)
      synack_head := synackHead_of_tw (hst_eq.trans htw)
      shift_off := shiftOff_of_same old.shift_off hst_eq
        (by rw [R.agreed]) (by rw [R.agreed])
      closing_no_text := closingNoText_of_not_closing (by rw [R.state]; exact conn.State.noConfusion)
      synack_ack := synAckAck_of_tw (hst_eq.trans htw)
      seat_reads := seatReads_of_tw (hst_eq.trans htw)
      syn_recv_fresh := synRecvFresh_of_not_synRecv notSynRecv
      rto_armed := rtoArmed_of_una_eq_max (by rw [R.send]; exact huna_max) }

/-- `RowRecords` preserved across `RestoreRow row c` and `rstInc inc x m tx more`. -/
theorem rowRecords_tw_noRoom
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row c : conn.Conn Bf Rn}
    {inc : Inc Msg} {x : Rx} {m : RecvMore} {tx : Tx} {more : SendMore}
    (old : RowRecords lwE row inc)
    (htw : row.state = .TimeWait)
    (R : RestoreRow row c)
    (hest : established inc.agreed inc.proto = true)
    (hprobes0 : c.probes_unanswered = 0#u8)
    (hhandoff : c.retrans.first_handoff = row.retrans.first_handoff)
    (hprobe_seen : c.retrans.probe_seen = row.retrans.probe_seen)
    (hprobe_ans : c.probe_answered = row.probe_answered)
    (hece : c.ecn.ece_owed = row.ecn.ece_owed)
    (hlast_send : row.incarnation.last_send.val ≤ c.incarnation.last_send.val)
    (hchal_win : c.challenge.window_ms = row.challenge.window_ms)
    (hchal_cnt : c.challenge.count.val ≤ row.challenge.count.val)
    (huna_max : row.send.una = row.send.max)
    (hu : (sndState inc.agreed inc.proto).una = UInt32.ofNat row.send.una.val)
    (hnxt : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat row.send.max.val)
    (hx_ne : x.d.action ≠ .process)
    (hnc : crossingSynAck inc.proto x = false)
    (htx_syn : tx.seg.header.flags.syn = false)
    (htx_data : tx.seg.data = []) :
    RowRecords lwE c (rstInc inc x m tx more) :=
  ⟨rowRecovery_tw_noRoom old.1 old.2.1.tw_no_handoff htw R hest hhandoff hlast_send
      huna_max hu hnxt hx_ne htx_syn htx_data,
   rowReads_tw_noRoom old.2.1 htw R hprobes0 hhandoff hprobe_seen hprobe_ans hece
      hchal_win hchal_cnt hx_ne hnc htx_syn htx_data huna_max,
   RowPathCong.of_idle (fun _ => R.state),
   RowSackCong.of_empty (by rw [R.sacked]; rfl) (fun _ => by
     show sackedBlocksSinceRto inc.agreed (entries (rstInc inc x m tx more).log) = []
     rw [rstInc_entries, TcpLayerTopRowSack.sackedBlocks_append inc.agreed _ _
       (fun e he t h => by
         simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
         rcases he with rfl | rfl <;> cases h)
       (fun e he x' m' h => by
         simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
         rcases he with rfl | rfl
         · cases h
           exact hx_ne
         · cases h)]
     exact old.2.2.2.hist_nil_of_una_eq_max (by rw [htw]; trivial) (by rw [huna_max]))⟩

/-- `LastRecords` preserved across `RestoreRow row c` onto `init ++ [rstInc inc x m tx more]`. -/
theorem lastRecords_tw_noRoom
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row c : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore} {tx : Tx} {more : SendMore}
    (old : LastRecords lwE row (init ++ [inc]))
    (htw : row.state = .TimeWait)
    (R : RestoreRow row c)
    (hest : established inc.agreed inc.proto = true)
    (hprobes0 : c.probes_unanswered = 0#u8)
    (hhandoff : c.retrans.first_handoff = row.retrans.first_handoff)
    (hprobe_seen : c.retrans.probe_seen = row.retrans.probe_seen)
    (hprobe_ans : c.probe_answered = row.probe_answered)
    (hece : c.ecn.ece_owed = row.ecn.ece_owed)
    (hlast_send : row.incarnation.last_send.val ≤ c.incarnation.last_send.val)
    (hchal_win : c.challenge.window_ms = row.challenge.window_ms)
    (hchal_cnt : c.challenge.count.val ≤ row.challenge.count.val)
    (huna_max : row.send.una = row.send.max)
    (hu : (sndState inc.agreed inc.proto).una = UInt32.ofNat row.send.una.val)
    (hnxt : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat row.send.max.val)
    (hx_ne : x.d.action ≠ .process)
    (hnc : crossingSynAck inc.proto x = false)
    (htx_syn : tx.seg.header.flags.syn = false)
    (htx_data : tx.seg.data = []) :
    LastRecords lwE c (init ++ [rstInc inc x m tx more]) :=
  old.of_snoc
    (ReopenKept.of_not_synReceived (by rw [R.state]; exact conn.State.noConfusion))
    (fun r => rowRecords_tw_noRoom r htw R hest hprobes0 hhandoff hprobe_seen hprobe_ans hece
      hlast_send hchal_win hchal_cnt huna_max hu hnxt hx_ne hnc htx_syn htx_data)

/-- `RecordsInv` preserved across a single-slot `TIME-WAIT` no-room restore step. -/
theorem recordsInv_tw_noRoom {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {at_ : Usize} {row c : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore} {tx : Tx} {more : SendMore}
    (hold : RecordsInv laws s cs)
    (count : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (other : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hslot : SlotSome mem s at_ row)
    (at_row : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some c))
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hcs'_nm : cs' (slotRecordId at_ row) = init ++ [rstInc inc x m tx more])
    (hcs'_other : ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n)
    (htw : row.state = .TimeWait)
    (R : RestoreRow row c)
    (hest : established inc.agreed inc.proto = true)
    (hprobes0 : c.probes_unanswered = 0#u8)
    (hhandoff : c.retrans.first_handoff = row.retrans.first_handoff)
    (hprobe_seen : c.retrans.probe_seen = row.retrans.probe_seen)
    (hprobe_ans : c.probe_answered = row.probe_answered)
    (hece : c.ecn.ece_owed = row.ecn.ece_owed)
    (hlast_send : row.incarnation.last_send.val ≤ c.incarnation.last_send.val)
    (hchal_win : c.challenge.window_ms = row.challenge.window_ms)
    (hchal_cnt : c.challenge.count.val ≤ row.challenge.count.val)
    (huna_max : row.send.una = row.send.max)
    (hu : (sndState inc.agreed inc.proto).una = UInt32.ofNat row.send.una.val)
    (hnxt : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat row.send.max.val)
    (hx_ne : x.d.action ≠ .process)
    (hnc : crossingSynAck inc.proto x = false)
    (htx_syn : tx.seg.header.flags.syn = false)
    (htx_data : tx.seg.data = []) :
    RecordsInv laws s' cs' := by
  have hid : slotRecordId at_ c = slotRecordId at_ row :=
    recordId_of_generation R.generation
  refine recordsInv_step hold count other hcs'_other hslot at_row (fun last => ?_)
  rw [hid, hcs'_nm]
  rw [hcs_nm] at last
  exact lastRecords_tw_noRoom last htw R hest hprobes0 hhandoff hprobe_seen hprobe_ans hece
    hlast_send hchal_win hchal_cnt huna_max hu hnxt hx_ne hnc htx_syn htx_data

end TwNoRoom

/-! ## 4. TIME-WAIT reopen -> `SYN-RECEIVED` (`TcpLayerTopCloseArriveReopen`) -/

section TwReopen
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

private theorem reopen_first_handoff_and_syn_window {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lwB : PoolProofs.Lawful iR iM)
    (c c' : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded)
    (seg : arrive.Seg) (ends : conn.Ends) (now : U64)
    (hrun : arrive.Conn.reopen_from_time_wait iR iM eR eM c decoded seg ends now = ok c') :
    c'.retrans.first_handoff = conn.FirstHandoff.None ∧
      c'.recv.edge.val - c'.recv.next.val ≤ 65535 := by
  obtain ⟨actual, actualRun, native⟩ :=
    reopen_from_time_wait_spec iR iM eR eM lwB c decoded seg ends now
  rw [hrun] at actualRun
  obtain rfl := TcpLayerArrive.ok_inj actualRun
  unfold arrive.Conn.reopen_from_time_wait at hrun
  obtain ⟨_, _, hrun⟩ := TcpLayerArrive.bind_ok_inv hrun
  obtain ⟨accepted, hAcc, hRest⟩ := TcpLayerArrive.bind_ok_inv hrun
  obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ c' hRest
  have firstHandoff := TcpLayerTopHandshakeConnOps.accept_syn_first_handoff_none hAcc
  unfold user.Conn.accept_syn at hAcc
  obtain ⟨_, _, hAcc⟩ := TcpLayerArrive.bind_ok_inv hAcc
  simp only [lift, bind_ok] at hAcc
  obtain ⟨_, _, hAcc⟩ := TcpLayerArrive.bind_ok_inv hAcc
  obtain ⟨_, _, hAcc⟩ := TcpLayerArrive.bind_ok_inv hAcc
  obtain ⟨_, _, hAcc⟩ := TcpLayerArrive.bind_ok_inv hAcc
  iterate 10 (obtain ⟨_, _, hAcc⟩ := TcpLayerArrive.bind_ok_inv hAcc)
  obtain ⟨s3, hs3, hAcc⟩ := TcpLayerArrive.bind_ok_inv hAcc
  obtain ⟨s4, hs4, hAcc⟩ := TcpLayerArrive.bind_ok_inv hAcc
  obtain ⟨edge, rfl⟩ := TcpLayerArrive.offer_syn_window_result iR iM eR eM _ s4 hs4
  obtain rfl := Result.ok_injective hAcc.symm
  have bufferEmpty : s3.recv_buffer.len = 0#usize := by
    exact congrArg ring.Ring.len native.recv_buffer
  have next := native.recv_next
  change s3.recv.next.val = _ at next
  have nextFits : s3.recv.next.val + 65535 ≤ U64.max := by
    have segFits : seg.seq.val < 2 ^ 32 := by scalar_tac
    have cycle : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
    rw [U64.max_eq, next, cycle]
    omega
  obtain ⟨edge', offered, _, edgeLimit⟩ := TcpLayerTopHandshakeConnOps.offer_syn_window_spec
    iR iM eR eM lwB s3 (by rw [bufferEmpty]; exact Nat.zero_le _) nextFits
  rw [hs4] at offered
  have edgeEq : edge = edge' := congrArg (fun r : conn.Conn B E => r.recv.edge)
    (TcpLayerArrive.ok_inj offered)
  refine ⟨firstHandoff, ?_⟩
  change edge.val - s3.recv.next.val ≤ 65535
  rw [edgeEq]
  omega

/-- A reopened SYN-RECEIVED row starts without a deferred first handoff. -/
theorem reopen_from_time_wait_first_handoff {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lwB : PoolProofs.Lawful iR iM)
    (c c' : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded)
    (seg : arrive.Seg) (ends : conn.Ends) (now : U64)
    (run : arrive.Conn.reopen_from_time_wait iR iM eR eM c decoded seg ends now = ok c') :
    c'.retrans.first_handoff = conn.FirstHandoff.None :=
  (reopen_first_handoff_and_syn_window iR iM eR eM lwB c c' decoded seg ends now run).1

/-- The reopened SYN-RECEIVED row offers the unscaled SYN window. -/
theorem reopen_from_time_wait_syn_window {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lwB : PoolProofs.Lawful iR iM)
    (c c' : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded)
    (seg : arrive.Seg) (ends : conn.Ends) (now : U64)
    (run : arrive.Conn.reopen_from_time_wait iR iM eR eM c decoded seg ends now = ok c') :
    c'.recv.edge.val - c'.recv.next.val ≤ 65535 :=
  (reopen_first_handoff_and_syn_window iR iM eR eM lwB c c' decoded seg ends now run).2

/-- **Exercises `LastRecords.saved` / `savedEst_of_reopen_extendLast`**: the TIME-WAIT RTT
estimator saved into `c'.reopen.saved` on `reopen_from_time_wait` contains the spec's
estimate at the end of the closed TIME-WAIT incarnation
(`pre ++ [extendLast inc (.entry (.received x_reop m)), cNew]`). -/
theorem savedEst_tw_reopen
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {row live c' : conn.Conn Bf Rn} {now1 : U64}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg} {ends : conn.Ends}
    {pre : List (Inc Msg)} {inc cNew : Inc Msg} {x_reop : Rx} {m : RecvMore}
    (old : RowRecords lwE row inc)
    (htw : row.state = .TimeWait)
    (hunaMax : row.send.una = row.send.max)
    (hnow : row.now.val ≤ now1.val)
    (hls : live.incarnation.last_send = row.incarnation.last_send)
    (pres : TwPreserved row live now1)
    (facts : ReopenNativeFacts lwB live c' decoded seg ends now1) :
    SavedEst c' (pre ++ [TcpLayerTopRecoverable.extendLast inc (.entry (.received x_reop m)), cNew]) := by
  refine savedEst_of_reopen_extendLast old.1.rto_est_sync (four_of_timeWait htw) ?_ ?_
  · intro sv hsv
    rw [facts.reopen] at hsv
    obtain rfl := Option.some.inj hsv.symm
    exact pres.rtt
  · intro sv hsv
    rw [facts.reopen] at hsv
    obtain rfl := Option.some.inj hsv.symm
    have saved := savedTwRecords_of_reopen (e := .entry (.received x_reop m)) old htw hunaMax hnow
    exact
      { probes_zero := by
          apply UScalar.eq_of_val_eq
          have bound := pres.probes_le
          change live.incarnation.probes_unanswered.val ≤ row.incarnation.probes_unanswered.val at bound
          rw [saved.probes_zero] at bound
          exact Nat.eq_zero_of_le_zero bound
        no_handoff := by change live.retrans.first_handoff = _; rw [pres.retrans]; exact saved.no_handoff
        deferred_none := saved.deferred_none
        ecn_off_quiet := by
          change live.agreed.ecn = .Off → live.ecn.ece_owed = false
          rw [pres.agreed, pres.ecn_ece]; exact saved.ecn_off_quiet
        ecn_may_mark := by change live.agreed.ecn = .On → _; rw [pres.agreed]; exact saved.ecn_may_mark
        challenge_window := by
          change live.challenge.window_ms.val ≤ c'.now.val
          rw [pres.challenge, facts.now_eq]; exact saved.challenge_window
        challenge_count := by
          intro rb key
          rw [show live.incarnation.challenge = row.incarnation.challenge from pres.challenge]
          exact saved.challenge_count rb key
        probe_seen := by change (live.retrans.probe_seen = true ↔ _); rw [pres.retrans]; exact saved.probe_seen
        probe_answered := by
          change live.probe_answered = .Yes → live.retrans.probe_seen = true
          rw [pres.probe_answered, pres.retrans]; exact saved.probe_answered
        newreno_sync := by
          rw [show live.incarnation.send = row.incarnation.send from pres.send,
            show live.incarnation.congestion = row.incarnation.congestion from pres.congestion]
          exact saved.newreno_sync
        limited_sync := by change _ → _ → _ → _ ≤ live.send_cold.limited_sent.val; rw [pres.send_cold]; exact saved.limited_sync
        rto_sync := by
          rw [show live.incarnation.send = row.incarnation.send from pres.send,
            show live.incarnation.congestion = row.incarnation.congestion from pres.congestion]
          exact saved.rto_sync
        last_send_sync := by rw [hls]; exact saved.last_send_sync }

/-- Protocol projection of `reopenCarried old y_syn m` with `own = []` is `[.received y_syn]`. -/
theorem reopen_cNew_proto (old : List (Ev Msg)) (y_syn : Rx) (m : RecvMore)
    (cNew : Inc Msg)
    (hc : cNew.carried = reopenCarried old y_syn m) (hown : cNew.own = []) :
    entries cNew.log = (entries old).filter Entry.setting ++ [.received y_syn m] ∧
    cNew.proto = [.received y_syn] := by
  have hent : entries cNew.log = (entries old).filter Entry.setting ++ [.received y_syn m] := by
    change entries (cNew.carried ++ cNew.own) = _
    rw [hown, List.append_nil, hc, TcpLayerTopCloseArriveReopenRfc.reopenCarried_entries]
  refine ⟨hent, ?_⟩
  change proj (entries cNew.log) = [.received y_syn]
  rw [hent, proj_snoc_received]
  have hpre : proj ((entries old).filter Entry.setting) = [] := by
    rw [← TcpLayerTopCloseArriveReopenRfc.entries_settingsCarried]
    exact settingsCarried_proj old
  rw [hpre, List.nil_append]

/-- `RowSackCong` for the reopened `SYN-RECEIVED` row: `c'.sacked.len = 0`, and the
new log (the carried settings, then the SYN) has an empty SACK history (it has sent
no SYN, so SACK is not agreed on it). -/
theorem rowSackCong_tw_reopen
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {live c' : conn.Conn Bf Rn} {now1 : U64}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg} {ends : conn.Ends}
    {old : List (Ev Msg)} {y_syn : Rx} {m : RecvMore} {cNew : Inc Msg}
    (facts : ReopenNativeFacts lwB live c' decoded seg ends now1)
    (hc : cNew.carried = reopenCarried old y_syn m) (hown : cNew.own = []) :
    RowSackCong lwE c' cNew := by
  refine RowSackCong.of_empty (by rw [facts.sacked]; rfl) (fun _ => ?_)
  apply TcpLayerTopRowSackMerge.sackedBlocks_nil_of_not_agreed
  rw [(reopen_cNew_proto old y_syn m cNew hc hown).1, TcpProtoSpec.SendStream.proj_append,
    show proj ((entries old).filter Entry.setting) = [] by
      rw [← TcpLayerTopCloseArriveReopenRfc.entries_settingsCarried]
      exact settingsCarried_proj old,
    List.nil_append]
  rfl

/-- Unconditional `RowPathCong` for the reopened `SYN-RECEIVED` row (`RowPathCong.fresh`). -/
theorem rowPathCong_tw_reopen
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {lwB : PoolProofs.Lawful bR bM}
    {live c' : conn.Conn Bf Rn} {now1 : U64}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg} {ends : conn.Ends}
    {old : List (Ev Msg)} {y_syn : Rx} {m : RecvMore} {cNew : Inc Msg}
    (facts : ReopenNativeFacts lwB live c' decoded seg ends now1)
    (hc : cNew.carried = reopenCarried old y_syn m) (hown : cNew.own = []) :
    RowPathCong c' cNew := by
  have hfar : c'.send_cold.path_mss = seq.FAR := by
    rw [facts.send_cold]; simp [conn.SendCold.EMPTY]
  have hproto := (reopen_cNew_proto old y_syn m cNew hc hown).2
  exact RowPathCong.fresh hfar (fun cfg => by
    rw [hproto]
    simpa using pathLimit_append_quiet cfg [] [.received y_syn]
      (fun e he _ _ => by simp at he; subst he; exact ⟨nofun, nofun⟩))

/-- Unconditional `RowRecovery` for the reopened `SYN-RECEIVED` row (`RowRecovery.of_idle`). -/
theorem rowRecovery_tw_reopen
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {lwB : PoolProofs.Lawful bR bM}
    {live c' : conn.Conn Bf Rn} {now1 : U64}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg} {ends : conn.Ends}
    {old : List (Ev Msg)} {y_syn : Rx} {m : RecvMore} {cNew : Inc Msg}
    (facts : ReopenNativeFacts lwB live c' decoded seg ends now1)
    (hhandoff : c'.retrans.first_handoff = conn.FirstHandoff.None)
    (hc : cNew.carried = reopenCarried old y_syn m) (hown : cNew.own = []) :
    RowRecovery c' cNew := by
  obtain ⟨hent, hproto⟩ := reopen_cNew_proto old y_syn m cNew hc hown
  let tr0 := (entries old).filter Entry.setting
  have hquiet0 : ∀ e ∈ tr0, Quiet e := by
    intro e he
    have hs := (List.mem_filter.mp he).2
    cases e with
    | user _ call =>
      cases call <;> simp [Entry.setting, UserCall.isSetting] at hs
      all_goals exact ⟨Or.inl rfl, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
    | _ => simp [Entry.setting] at hs
  have hlim0 : limitedSent cNew.agreed tr0 = 0 := by
    have h := TcpLayerTopRowRecovery.append_reaction_of_snoc (limitedSent cNew.agreed)
      (limitedSent_snoc_reaction cNew.agreed) [] tr0 (fun e he => Or.inl (hquiet0 e he))
    rw [List.nil_append] at h
    exact h
  have hpre_proj : proj tr0 = [] := by
    change proj ((entries old).filter Entry.setting) = []
    rw [← TcpLayerTopCloseArriveReopenRfc.entries_settingsCarried]
    exact settingsCarried_proj old
  have huna_rx : (sndState cNew.agreed (proj tr0 ++ [.received y_syn])).una =
      (sndState cNew.agreed (proj tr0)).una := by
    rw [hpre_proj, List.nil_append]
    simp [sndState, sndStep, SndState.init, withPrefix, withPrefixAux]
  have hlim : limitedSent cNew.agreed (entries cNew.log) = 0 := by
    rw [hent, limitedSent_snoc_received_old cNew.agreed tr0 y_syn m
      (acksNew_false_of_una_eq cNew.agreed _ y_syn huna_rx), hlim0]
  have hdef0 : deferredRtoOrigin cNew.agreed tr0 = none := by
    have h := TcpLayerTopRowRecovery.append_reaction_of_snoc (deferredRtoOrigin cNew.agreed)
      (fun tr e hr => by
        rcases hr with hq | ⟨_, _, rfl⟩
        · exact deferredRtoOrigin_snoc_quiet cNew.agreed tr e hq
        · unfold deferredRtoOrigin
          rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil])
      [] tr0 (fun e he => Or.inl (hquiet0 e he))
    rw [List.nil_append] at h
    exact h
  have hdef : deferredRtoOrigin cNew.agreed (entries cNew.log) = none := by
    rw [hent]
    exact deferredRtoOrigin_snoc_received_none cNew.agreed tr0 y_syn m
      (by rw [hpre_proj]; rfl) hdef0
  have hrtoEst : RtoEst c' cNew := by
    intro _
    have hc_none : (RttProofs.tcp c'.rtt).estimate = none := by
      rw [facts.rtt]; rfl
    have hl_none : (rtoAfter tcpEndpointConfig.rto cNew.agreed (entries cNew.log)).estimate = none := by
      have happ := rtoAfter_estimate_append tcpEndpointConfig.rto cNew.agreed [] (entries cNew.log)
        (fun e he => by
          rw [hent, List.mem_append, List.mem_singleton] at he
          rcases he with hset | rfl
          · have hs := (List.mem_filter.mp hset).2
            cases e with
            | rtt _ _ => simp [Entry.setting] at hs
            | rttCleared _ => simp [Entry.setting] at hs
            | _ => exact ⟨(fun _ _ h => by cases h), (fun _ h => by cases h)⟩
          · exact ⟨(fun _ _ h => by cases h), (fun _ h => by cases h)⟩)
      rw [List.nil_append] at happ
      exact happ
    rw [hc_none, hl_none]
    trivial
  have hlastSend : LastSendLe c' cNew :=
    lastSendLe_of_none (by
      unfold lastTextSendAt
      change ((txs cNew.proto).filter _).getLast?.map _ = none
      rw [hproto]; rfl)
  exact RowRecovery.of_idle
    (by rw [facts.send_max, facts.send_iss])
    hlim
    (by rw [facts.send_max, facts.send_una])
    hhandoff
    hdef
    (by rw [hproto]; exact Nat.zero_le 1)
    (karnBefore_of_inactive (by rw [facts.karn]; simp [conn.KarnRtt.OFF]))
    hrtoEst
    hlastSend
    (karnAfter_of_inactive (by rw [facts.karn]; simp [conn.KarnRtt.OFF]))
    (DeferredOriginRowInv.of_clear hhandoff
      (Or.inl (by
        first
          | (rw [facts.timers]; done)
          | (rw [facts.timers]; rfl)
          | simp [facts.timers, conn.Timers.NONE]))
      (by
        intro pre hpre
        rw [hent] at hpre
        rcases prefix_snoc_cases hpre with hp | rfl
        · obtain ⟨suf, hsuf⟩ := hp
          have h := append_quiet_of_snoc (deferredRtoOrigin cNew.agreed)
            (deferredRtoOrigin_snoc_quiet cNew.agreed) [] pre
            (fun e he => hquiet0 e (by rw [← hsuf]; exact List.mem_append_left suf he))
          rw [List.nil_append] at h
          rw [h]
          simp [deferredRtoOrigin, prefixes, prefixesAux]
        · exact hdef))
    (UnaSinceFar.of_disarmed (by
      first
        | (rw [facts.timers]; done)
        | (rw [facts.timers]; rfl)
        | simp [facts.timers, conn.Timers.NONE]))

/-- Read the reopened SYN-RECEIVED row with its native unscaled SYN window. It has not
sent its SYN,ACK (SND.MAX = ISS), so `ecn_may_mark` does not apply yet. -/
theorem rowReads_tw_reopen
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {lwB : PoolProofs.Lawful bR bM}
    {live c' : conn.Conn Bf Rn} {now1 : U64}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg} {ends : conn.Ends}
    {old : List (Ev Msg)} {y_syn : Rx} {m : RecvMore} {cNew : Inc Msg}
    (facts : ReopenNativeFacts lwB live c' decoded seg ends now1)
    (hhandoff : c'.retrans.first_handoff = conn.FirstHandoff.None)
    (window : c'.recv.edge.val - c'.recv.next.val ≤ 65535)
    (hc : cNew.carried = reopenCarried old y_syn m) (hown : cNew.own = []) :
    RowReads c' cNew := by
  have hproto := (reopen_cNew_proto old y_syn m cNew hc hown).2
  have noInitial : (ourSyns cNew.proto).any (·.isInitialSyn) = false := by
    rw [hproto]; simp [ourSyns, txs, Event.tx?]
  have notAwaited : c'.incarnation.send_cold.crossing ≠ .Awaited := by
    change c'.send_cold.crossing ≠ .Awaited
    rw [facts.send_cold]
    simp [conn.SendCold.EMPTY]
  obtain ⟨wnd, marker⟩ := unsent_of_fields window notAwaited
  refine
    { ka_off_probes := kaOffProbes_of_zero facts.probes_unanswered
      tw_probes_zero := twProbesZero_of_not_tw (by rw [facts.state]; exact conn.State.noConfusion)
      ecn_off_quiet := ecnOffQuiet_of_clear (by rw [facts.ecn]; simp [conn.EcnState.OFF])
      ecn_may_mark := fun _ _ ready _ => absurd (ready facts.state)
        (by rw [facts.send_iss, facts.send_max]; exact Nat.lt_irrefl _)
      tw_no_handoff := twNoHandoff_of_not_tw (by rw [facts.state]; exact conn.State.noConfusion)
      challenge_sync := challengeSync_of_zero
        (by rw [facts.challenge]; simp [conn.ChallengeLimit.DEFAULT])
        (by rw [facts.challenge]; simp [conn.ChallengeLimit.DEFAULT])
      syn_sent := synSent_of_not_synSent (by rw [facts.state]; exact conn.State.noConfusion)
      probe_sync := fun _ => by
        rw [facts.probe_seen, facts.probe_answered, hproto]
        exact ⟨by simp [withPrefix, withPrefixAux], fun h => by cases h⟩
      crossing_taken := crossingTaken_of_no_initialSyn noInitial
      crossing_awaited := crossingAwaited_of_not_awaited notAwaited
      unsent_wnd := wnd
      unsent_crossing := marker
      awaited_syns := awaitedSyns_of_not_awaited notAwaited
      reopened_settled := reopenedSettled_of_not_awaited notAwaited
      fin_ack_owed := finAckOwed_of_far (by rw [facts.timers]; simp [conn.Timers.NONE])
      awaited_fresh := awaitedFresh_of_not_awaited notAwaited
      synrecv_max := synRecvMaxLe_of_le (by rw [facts.send_max, facts.send_iss]; omega)
      awaited_open := awaitedOpen_of_not_awaited notAwaited
      awaited_quiet := awaitedQuiet_of_not_awaited notAwaited
      syn_unseen := synUnseen_of_probe_false facts.probe_seen
      synack_head := synackHead_of_head (by
        unfold TcpLayerTopRowSynUnacked.SynAckOwedHead
        rw [hproto]
        exact TcpLayerTopRowSynUnacked.head_single_received _ _)
      shift_off := fun _ _ => by
        rw [facts.agreed_send_shift, facts.agreed_scaling]
        cases decoded.options.window_scale <;> simp
      closing_no_text := closingNoText_of_not_closing (by rw [facts.state]; exact conn.State.noConfusion)
      synack_ack := synAckAck_of_max (facts.send_max.trans facts.send_iss.symm)
      seat_reads := seatReads_of_zero (by rw [facts.ecn]; simp [conn.EcnState.OFF]) hhandoff
      syn_recv_fresh := synRecvFresh_of_cong
        ⟨facts.cong_mss, by rw [facts.cong_recovery]; intro h; cases h,
          by rw [facts.send_cold]; simp [conn.SendCold.EMPTY]⟩
      rto_armed := rtoArmed_of_una_eq_max (by rw [facts.send_una, facts.send_max]) }

/-- `RowRecords` for the reopened `SYN-RECEIVED` row. -/
theorem rowRecords_tw_reopen
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {live c' : conn.Conn Bf Rn} {now1 : U64}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg} {ends : conn.Ends}
    {old : List (Ev Msg)} {y_syn : Rx} {m : RecvMore} {cNew : Inc Msg}
    (facts : ReopenNativeFacts lwB live c' decoded seg ends now1)
    (hhandoff : c'.retrans.first_handoff = conn.FirstHandoff.None)
    (window : c'.recv.edge.val - c'.recv.next.val ≤ 65535)
    (hc : cNew.carried = reopenCarried old y_syn m) (hown : cNew.own = []) :
    RowRecords lwE c' cNew :=
  ⟨rowRecovery_tw_reopen facts hhandoff hc hown,
   rowReads_tw_reopen facts hhandoff window hc hown,
   rowPathCong_tw_reopen facts hc hown,
   rowSackCong_tw_reopen facts hc hown⟩

/-- `LastRecords` for the reopened `SYN-RECEIVED` row against
`pre ++ [extendLast inc (.entry (.received x_reop m)), cNew]`, combining `rowRecords_tw_reopen`
and `savedEst_tw_reopen`. -/
theorem lastRecords_tw_reopen
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {row live c' : conn.Conn Bf Rn} {now1 : U64}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg} {ends : conn.Ends}
    {pre : List (Inc Msg)} {inc cNew : Inc Msg}
    {x_reop y_syn : Rx} {m : RecvMore}
    (old : LastRecords lwE row (pre ++ [inc]))
    (htw : row.state = .TimeWait)
    (hunaMax : row.send.una = row.send.max)
    (hnow : row.now.val ≤ now1.val)
    (hls : live.incarnation.last_send = row.incarnation.last_send)
    (pres : TwPreserved row live now1)
    (facts : ReopenNativeFacts lwB live c' decoded seg ends now1)
    (hhandoff : c'.retrans.first_handoff = conn.FirstHandoff.None)
    (window : c'.recv.edge.val - c'.recv.next.val ≤ 65535)
    (hc : cNew.carried = reopenCarried inc.log y_syn m) (hown : cNew.own = []) :
    LastRecords lwE c'
      (pre ++ [TcpLayerTopRecoverable.extendLast inc (.entry (.received x_reop m)), cNew]) where
  last := fun inc' hlast => by
    have hlast_eq : (pre ++ [TcpLayerTopRecoverable.extendLast inc (.entry (.received x_reop m)),
        cNew]).getLast? = some cNew := by simp
    rw [hlast_eq] at hlast
    obtain rfl := Option.some.inj hlast.symm
    exact rowRecords_tw_reopen facts hhandoff window hc hown
  saved := savedEst_tw_reopen (old.last inc (by simp)) htw hunaMax hnow hls pres facts

/-- `RecordsInv` preserved across `TIME-WAIT` reopen -> `SYN-RECEIVED` (`csReopen`). -/
theorem recordsInv_tw_reopen {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {at_ : Usize} {row live c' : conn.Conn Bf Rn} {now1 : U64}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg} {ends : conn.Ends}
    {pre : List (Inc Msg)} {inc cNew : Inc Msg}
    {x_reop y_syn : Rx} {m : RecvMore}
    (hold : RecordsInv laws s cs)
    (count : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (other : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hslot : SlotSome mem s at_ row)
    (at_row : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some c'))
    (hcs_nm : cs (slotRecordId at_ row) = pre ++ [inc])
    (hcs'_nm : cs' (slotRecordId at_ row) =
      pre ++ [TcpLayerTopRecoverable.extendLast inc (.entry (.received x_reop m)), cNew])
    (hcs'_other : ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n)
    (htw : row.state = .TimeWait)
    (hunaMax : row.send.una = row.send.max)
    (hnow : row.now.val ≤ now1.val)
    (hls : live.incarnation.last_send = row.incarnation.last_send)
    (pres : TwPreserved row live now1)
    (facts : ReopenNativeFacts (bufLaw laws) live c' decoded seg ends now1)
    (hhandoff : c'.retrans.first_handoff = conn.FirstHandoff.None)
    (window : c'.recv.edge.val - c'.recv.next.val ≤ 65535)
    (hc : cNew.carried = reopenCarried inc.log y_syn m) (hown : cNew.own = []) :
    RecordsInv laws s' cs' := by
  have hid : slotRecordId at_ c' = slotRecordId at_ row :=
    recordId_of_generation (facts.generation.trans pres.generation)
  refine recordsInv_step hold count other hcs'_other hslot at_row (fun last => ?_)
  rw [hid, hcs'_nm]
  rw [hcs_nm] at last
  exact lastRecords_tw_reopen last htw hunaMax hnow hls pres facts hhandoff window hc hown

end TwReopen

/-! ## 5. CLOSING / LAST-ACK removal (`LastAck -> Closed`, reset -> `Closed`, `Closing -> TimeWait`) -/

section ClosingLastAck
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-! ### 5a. `LAST-ACK -> CLOSED` on the ACK of our FIN -/

/-- `LastAckCloseRel` leaves the row `Closed`, so `LastRecords` holds vacuously against any log. -/
theorem lastRecords_lastAck_closed
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {i : Usize} {row c' : conn.Conn Bf Rn} {now1 : U64} (L : List (Inc Msg))
    (hclose : LastAckCloseRel laws config i row c' now1) :
    LastRecords lwE c' L :=
  LastRecords.of_not_four (by rw [hclose.state]; exact id)

/-- `RecordsInv` preserved across `LAST-ACK -> CLOSED` (`LastAckCloseRel`) via `recordsInv_gone`. -/
theorem recordsInv_lastAck_closed {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {i : Usize} {row c' : conn.Conn Bf Rn} {now1 : U64}
    (hold : RecordsInv laws s cs)
    (count : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (other : ∀ j, j ≠ i → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hslot : SlotSome mem s i row)
    (at_row : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows i = ok (some c'))
    (hclose : LastAckCloseRel laws config i row c' now1)
    (cs'_other : ∀ n, n ≠ slotRecordId i row → cs' n = cs n) :
    RecordsInv laws s' cs' :=
  recordsInv_gone hold count other hslot at_row (by rw [hclose.state]; exact id) cs'_other

/-- Lifts a `LAST-ACK -> CLOSED` witness tuple to `RecordsStep`. -/
theorem lastAck_close_recordsStep {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l' : List (CallsEv Msg)} {i : Usize} {row c' : conn.Conn Bf Rn} {now1 : U64}
    (count : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (other : ∀ j, j ≠ i → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hslot : SlotSome mem s i row)
    (at_row : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows i = ok (some c'))
    (hclose : LastAckCloseRel laws config i row c' now1)
    (H : ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l') cs' ∧
      RowsInv mem laws config key s' cs' l' ∧ NotBeforeInv mem laws s' cs' l' ∧
      DueInv mem laws s' cs' l' ∧ ∀ n, n ≠ slotRecordId i row → cs' n = cs n) :
    RecordsStep mem laws config key s cs s' l' :=
  recordsStep_of_tuple H (fun _ off hold =>
    recordsInv_lastAck_closed hold count other hslot at_row hclose off)

/-! ### 5b. `CLOSING` / `LAST-ACK` reset & due-tick close -> `CLOSED` -/

/-- `RecordsInv` preserved across an accepted `<RST>` closing slot `at_` (`row'.state = .Closed`)
via `recordsInv_gone`. -/
theorem recordsInv_arrive_reset {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {at_ : Usize} {row row' : conn.Conn Bf Rn}
    (hold : RecordsInv laws s cs)
    (count : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (other : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hslot : SlotSome mem s at_ row)
    (at_row : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some row'))
    (hstate : row'.state = .Closed)
    (cs'_other : ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) :
    RecordsInv laws s' cs' :=
  recordsInv_gone hold count other hslot at_row (by rw [hstate]; exact id) cs'_other

/-- Lifts an accepted `<RST>` (`arrive_reset_step_rel`) witness tuple to `RecordsStep`. -/
theorem arrive_reset_recordsStep {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l' : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
    (count : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (other : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hslot : SlotSome mem s at_ row)
    (at_row : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some row'))
    (hstate : row'.state = .Closed)
    (H : ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l') cs' ∧
      RowsInv mem laws config key s' cs' l' ∧ NotBeforeInv mem laws s' cs' l' ∧
      DueInv mem laws s' cs' l' ∧ ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) :
    RecordsStep mem laws config key s cs s' l' :=
  recordsStep_of_tuple H (fun _ off hold =>
    recordsInv_arrive_reset hold count other hslot at_row hstate off)

/-- `RecordsInv` preserved when `tick_row_for_take` closes a due `CLOSING` / `LAST-ACK` row
before the second lookup (`TickRowOut ... true s'`). -/
theorem recordsInv_closing_due_closed {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {at_ : Usize} {row : conn.Conn Bf Rn} {now : U64}
    (hold : RecordsInv laws s cs)
    (hslot : SlotSome mem s at_ row)
    (out : TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key s l h at_ row now true s')
    (hclosed : ∀ r, SlotSome mem s' at_ r → r.state = .Closed)
    (cs'_other : ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) :
    RecordsInv laws s' cs' :=
  recordsInv_out_gone hold hslot out
    (fun r hr => by rw [hclosed r hr]; exact id) cs'_other

/-! ### 5c. `CLOSING -> TIME-WAIT` on the ACK of our FIN (`TwEntered` / `close_go_procOut`) -/

/-- `ReopenKept` holds automatically for `CLOSING -> TIME-WAIT` (`c'.state = .TimeWait`). -/
theorem reopenKept_closing_to_timeWait {row c' : conn.Conn Bf Rn}
    (htw : c'.state = .TimeWait) :
    ReopenKept row c' :=
  ReopenKept.of_not_synReceived (by rw [htw]; exact conn.State.noConfusion)

/-- `RowPathCong` holds automatically for `CLOSING -> TIME-WAIT` (`RowPathCong.of_idle`). -/
theorem rowPathCong_closing_to_timeWait {c' : conn.Conn Bf Rn} {inc' : Inc Msg}
    (htw : c'.state = .TimeWait) :
    RowPathCong c' inc' :=
  RowPathCong.of_idle (fun _ => htw)

/-- `RowSackCong` for `CLOSING -> TIME-WAIT` once our FIN is acknowledged
(`c'.send.una = c'.send.max` forces `c'.sacked.len.val = 0` via `RunsInv`; the ACK
to SND.MAX empties the SACK history, `sackedBlocks_ack_to_max`, and the reactions
after it are no arrival). -/
theorem rowSackCong_closing_to_timeWait
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row c' : conn.Conn Bf Rn} {inc inc' : Inc Msg} {x : Rx} {m : RecvMore}
    {es : List (Entry Msg)}
    (oldSack : RowSackCong lwE row inc) (four : HasFourTuple row.state)
    (hsacked : TcpLayerSackInv.RunsInv lwE c'.sacked c'.send.una.val c'.send.max.val)
    (huna_max : c'.send.una = c'.send.max)
    (hadv : row.send.una.val < row.send.max.val)
    (hflight : row.send.max.val - row.send.una.val ≤ 1073741826)
    (hu : (sndState inc.agreed (proj (entries inc.log))).una = UInt32.ofNat row.send.una.val)
    (hu' : (sndState inc.agreed (proj (entries inc.log) ++ [.received x])).una =
      UInt32.ofNat row.send.max.val)
    (hnxt' : (sndState inc.agreed (proj (entries inc.log) ++ [.received x])).nxt =
      UInt32.ofNat row.send.max.val)
    (hag : inc'.agreed = inc.agreed)
    (hlog : entries inc'.log = entries inc.log ++ .received x m :: es)
    (hreact : ∀ e ∈ es, Reaction e) :
    RowSackCong lwE c' inc' := by
  rw [huna_max] at hsacked
  refine RowSackCong.of_empty (runs_len_zero_of_eq hsacked) (fun _ => ?_)
  have hq : ∀ e ∈ es, ∀ t, e ≠ .timerExpired t := fun e he t h => by
    rcases hreact e he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> cases h
  have hr : ∀ e ∈ es, ∀ x' m', e = .received x' m' → x'.d.action ≠ .process :=
    fun e he x' m' h => by
      rcases hreact e he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> cases h
  rw [hag, hlog,
    show entries inc.log ++ Entry.received x m :: es = (entries inc.log ++ [Entry.received x m]) ++ es
      by simp,
    TcpLayerTopRowSack.sackedBlocks_append _ _ es hq hr]
  exact TcpLayerTopRowSackMerge.sackedBlocks_ack_to_max inc.agreed (entries inc.log) x m hadv
    (by omega) (fun blk hb => (oldSack.sack_right four blk hb).2) hu hu'
    ((TcpLayerTopRowSackMerge.sndState_nxt_snoc_rx _ _ _).symm.trans hnxt')

/-- `RowRecovery` across `CLOSING -> TIME-WAIT` when an in-range ACK advances `SND.UNA` to
`SND.MAX` (acknowledging our FIN) with reaction entries `es`. -/
theorem rowRecovery_closing_to_timeWait {row c' : conn.Conn Bf Rn}
    {inc inc' : Inc Msg} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (old : RowRecovery row inc)
    (hcl : row.state = .Closing)
    (htw : c'.state = .TimeWait)
    (hiss : c'.send.iss = row.send.iss)
    (hsmax : c'.send.max = row.send.max)
    (huna_max' : c'.send.una = row.send.max)
    (hadv : row.send.una.val < row.send.max.val)
    (hflight : row.send.max.val - row.send.una.val ≤ 1073741826)
    (hu : (sndState inc.agreed (proj (entries inc.log))).una = UInt32.ofNat row.send.una.val)
    (hu' : (sndState inc.agreed (proj (entries inc.log) ++ [.received x])).una =
      UInt32.ofNat row.send.max.val)
    (hnxt' : (sndState inc.agreed (proj (entries inc.log) ++ [.received x])).nxt =
      UInt32.ofNat row.send.max.val)
    (hbefore_out : (earliestOutstanding inc.agreed (proj (entries inc.log))).isSome = true)
    (hrecover : c'.congestion.recover = row.congestion.recover ∨
      (c'.congestion.recover.val + 1 = row.send.max.val ∧
        newRenoRecoveryEnd inc'.agreed (entries inc'.log) = some (UInt32.ofNat row.send.max.val)))
    (hloss : (∃ t y, Entry.lossDetected t y ∈ es) →
      newRenoRecoveryEnd inc'.agreed (entries inc'.log) = some (UInt32.ofNat row.send.max.val) →
      c'.congestion.recover.val + 1 = row.send.max.val)
    (hhandoff : c'.retrans.first_handoff = conn.FirstHandoff.None)
    (hrtoEst : RtoEst c' inc')
    (hlast_send : row.incarnation.last_send.val ≤ c'.incarnation.last_send.val)
    (hag : inc'.agreed = inc.agreed)
    (hlog : entries inc'.log = entries inc.log ++ .received x m :: es)
    (hreact : ∀ e ∈ es, Reaction e) :
    RowRecovery c' inc' := by
  have h4t : HasFourTuple row.state := by rw [hcl]; trivial
  have hlog' : entries inc'.log = (entries inc.log ++ [.received x m]) ++ es := by
    rw [hlog]; simp
  have hack_new : acksNew inc.agreed (proj (entries inc.log)) x = true := by
    unfold acksNew
    rw [hu, hu']
    exact lt32_ofNat hadv (by omega)
  have hdef1o : deferredRtoOrigin inc.agreed (entries inc.log ++ [.received x m]) = none := by
    have hafter_none : earliestOutstanding inc.agreed
        (proj (entries inc.log ++ [.received x m])) = none := by
      rw [proj_snoc_received]
      exact earliestOutstanding_none_of_idle inc.agreed _ (hu'.trans hnxt'.symm)
    unfold deferredRtoOrigin
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only
    cases hb : earliestOutstanding inc.agreed (proj (entries inc.log)) with
    | none => rw [hb] at hbefore_out; cases hbefore_out
    | some _ => simp [hafter_none]
  have hdef_snoco : ∀ tr e, Reaction e →
      deferredRtoOrigin inc.agreed (tr ++ [e]) = deferredRtoOrigin inc.agreed tr := by
    intro tr e hr
    rcases hr with hq | ⟨_, _, rfl⟩
    · exact deferredRtoOrigin_snoc_quiet inc.agreed tr e hq
    · unfold deferredRtoOrigin
      rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  refine
    { newreno_sync := fun _ hsyn => by
        rw [hiss, hsmax] at hsyn
        obtain ⟨hold, holdNone⟩ := old.newreno_sync h4t hsyn
        rw [hsmax, huna_max']
        have hfinal := newRenoRecoveryEnd_append_reaction inc.agreed
          (entries inc.log ++ [.received x m]) es hreact
        rw [proj_snoc_received, hnxt'] at hfinal
        rw [← hag, ← hlog'] at hfinal
        have atMax : newRenoRecoveryEnd inc'.agreed (entries inc'.log) =
            some (UInt32.ofNat row.send.max.val) →
            c'.congestion.recover.val + 1 = row.send.max.val →
            (∀ e, newRenoRecoveryEnd inc'.agreed (entries inc'.log) = some e →
              e = UInt32.ofNat (c'.congestion.recover.val + 1) ∧
              row.send.max.val ≤ c'.congestion.recover.val + 1 ∧
              c'.congestion.recover.val + 1 ≤ row.send.max.val) ∧
            (newRenoRecoveryEnd inc'.agreed (entries inc'.log) = none →
              c'.congestion.recover.val + 1 < row.send.max.val) := by
          intro hend hr
          rw [hend, hr]
          refine ⟨(fun e he => ?_), (fun he => by cases he)⟩
          cases he
          exact ⟨rfl, Nat.le_refl _, Nat.le_refl _⟩
        rcases hfinal with hsame | ⟨hl, hmoved⟩
        swap
        · exact atMax hmoved (hloss hl hmoved)
        rcases hrecover with hr | ⟨hr, hend⟩
        swap
        · exact atMax hend hr
        rw [hr, hsame, hag, newRenoRecoveryEnd_snoc_received,
          ite_eq_left_of_eq_true _ _ (eq_true hack_new)]
        cases hb : newRenoRecoveryEnd inc.agreed (entries inc.log) with
        | none =>
          have := holdNone hb
          exact ⟨(fun e he => by cases he), (fun _ => by omega)⟩
        | some e0 =>
          dsimp only
          obtain ⟨hE, h1, h2⟩ := hold e0 hb
          by_cases hlt : lt32 e0 (sndState inc.agreed (proj (entries inc.log) ++ [.received x])).una = true
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
            refine ⟨(fun e he => by cases he), (fun _ => ?_)⟩
            rw [hE, hu'] at hlt
            by_contra hge
            exact lt32_ofNat_le hlt (by omega) (by omega)
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)]
            refine ⟨(fun e he => ?_), (fun he => by cases he)⟩
            cases he
            refine ⟨hE, ?_, h2⟩
            by_contra hgt
            apply hlt
            rw [hE, hu']
            exact lt32_ofNat (by omega) (by omega)
      limited_sync := fun _ _ _ _ => by
        have hlim0 : limitedSent inc.agreed (entries inc.log ++ [.received x m]) = 0 := by
          unfold limitedSent
          rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
          simp [hack_new]
        have hlim : limitedSent inc'.agreed (entries inc'.log) = 0 := by
          rw [hag, hlog', TcpLayerTopRowRecovery.append_reaction_of_snoc (limitedSent inc.agreed)
            (limitedSent_snoc_reaction inc.agreed) _ es hreact, hlim0]
        rw [hlim]
        exact Nat.zero_le _
      retrans_origin_sync := fun _ hflt => by
        rw [huna_max', hsmax] at hflt
        exact absurd hflt (Nat.lt_irrefl _)
      rto_sync := fun _ hsyn rp hrp => by
        rw [hiss, hsmax] at hsyn
        rw [hag, hlog', TcpLayerTopRowRecovery.append_reaction_of_snoc _
          (rtoRecoveryPoint_snoc_reaction inc.agreed) _ es hreact,
          rtoRecoveryPoint_snoc_received, proj_snoc_received] at hrp
        cases hr0 : rtoRecoveryPoint inc.agreed (entries inc.log) with
        | none => rw [hr0] at hrp; cases hrp
        | some r0 =>
          rw [hr0] at hrp
          dsimp only at hrp
          obtain ⟨hE, h1, h2⟩ := old.rto_sync h4t hsyn r0 hr0
          have hle : le32 r0 (sndState inc.agreed (proj (entries inc.log) ++ [.received x])).una = true := by
            rw [hE, hu']
            unfold le32
            by_cases heq : row.congestion.recover.val + 1 = row.send.max.val
            · rw [heq]; simp
            · rw [lt32_ofNat (by omega) (by omega), Bool.or_true]
          rw [hack_new, hle] at hrp
          simp at hrp
      handoff_sync := fun _ _ => by
        have hafter_none : earliestOutstanding inc.agreed
            (proj (entries inc.log ++ [.received x m])) = none := by
          rw [proj_snoc_received]
          exact earliestOutstanding_none_of_idle inc.agreed _ (hu'.trans hnxt'.symm)
        have hdef1 : deferredRtoOrigin inc.agreed (entries inc.log ++ [.received x m]) = none := by
          unfold deferredRtoOrigin
          rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
          dsimp only
          cases hb : earliestOutstanding inc.agreed (proj (entries inc.log)) with
          | none => rw [hb] at hbefore_out; cases hbefore_out
          | some _ => simp [hafter_none]
        have hdef_snoc : ∀ tr e, Reaction e →
            deferredRtoOrigin inc.agreed (tr ++ [e]) = deferredRtoOrigin inc.agreed tr := by
          intro tr e hr
          rcases hr with hq | ⟨_, _, rfl⟩
          · exact deferredRtoOrigin_snoc_quiet inc.agreed tr e hq
          · unfold deferredRtoOrigin
            rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hdef' : deferredRtoOrigin inc'.agreed (entries inc'.log) = none := by
          rw [hag, hlog', TcpLayerTopRowRecovery.append_reaction_of_snoc _ hdef_snoc _ es hreact, hdef1]
        rw [hhandoff]
        exact ⟨(fun h => by cases h), fun _ => hdef'⟩
      syn_resent_timeout := fun hss => absurd hss (by rw [htw]; exact conn.State.noConfusion)
      karn_before := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ y hy1 hy2 _ => by
        rw [huna_max'] at hy1; rw [hsmax] at hy2; omega
      karn_after := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ y hy1 hy2 _ => by
        rw [huna_max'] at hy1; rw [hsmax] at hy2; omega
      flight_cover := flightCover_of_idle (Nat.le_of_eq (by rw [hsmax, huna_max']))
      rto_est_sync := hrtoEst
      last_send_sync := lastSendLe_of old.last_send_sync (fun _ => h4t) hlast_send
        (fun t0 ht0 => Or.inl (by
          have htx_es : ∀ tr (es0 : List (Entry Msg)), (∀ e ∈ es0, Reaction e) →
              lastTextSendAt (tr ++ es0) = lastTextSendAt tr := by
            intro tr es0 hre
            induction es0 generalizing tr with
            | nil => simp
            | cons e rest ih =>
              rw [show tr ++ e :: rest = (tr ++ [e]) ++ rest by simp,
                ih (tr ++ [e]) (fun e' hm => hre e' (List.mem_cons_of_mem e hm))]
              rcases hre e List.mem_cons_self with hq | ⟨tl, yl, rfl⟩
              · simpa using lastTextSendAt_append_quiet tr [e] (by simpa using hq)
              · have hp : proj (tr ++ [.lossDetected tl yl]) = proj tr := by
                  unfold proj
                  rw [List.filterMap_append]
                  have hnil : List.filterMap (@Entry.event? Msg) [Entry.lossDetected tl yl] = [] := rfl
                  rw [hnil, List.append_nil]
                unfold lastTextSendAt
                rw [hp]
          rw [hlog', htx_es _ es hreact, lastTextSendAt_snoc_received] at ht0
          exact ht0))
      deferred_origin := fun _ => DeferredOriginRowInv.of_timeWait htw hhandoff (by
        rw [hag, hlog']
        exact TcpLayerTopRowDeferredOriginRx.syn_prefix_sync_append_none inc.agreed _ es
          (TcpLayerTopRowDeferredOriginRx.syn_prefix_sync_snoc_none inc.agreed _ _
            (old.deferred_origin h4t).syn_prefix_sync hdef1o)
          hdef1o (fun tr e he => hdef_snoco tr e (hreact e he)))
      una_since_far := fun _ hcase _ => by
        rcases hcase with hflt | hd
        · rw [huna_max', hsmax] at hflt
          exact absurd hflt (Nat.lt_irrefl _)
        · rw [hhandoff] at hd; cases hd }

/-- `RowReads` across `CLOSING -> TIME-WAIT` (`TwEntered`). Note `c'.probes_unanswered = 0#u8`
follows from `heard` clearing `probes_unanswered` when `row.idle = .On`, and from
`old.ka_off_probes` when `row.idle = .Off` (`row.keep_alive_ms = seq.FAR`). -/
theorem rowReads_closing_to_timeWait {row c' : conn.Conn Bf Rn}
    {inc inc' : Inc Msg} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (old : RowReads row inc)
    (hcl : row.state = .Closing)
    (htw : c'.state = .TimeWait)
    (hprobes_on_or_off : c'.probes_unanswered = 0#u8 ∨
      (row.keep_alive_ms = seq.FAR ∧ c'.probes_unanswered = row.probes_unanswered))
    (hagreed_ecn : c'.agreed.ecn = row.agreed.ecn)
    (hshift : ShiftOff row → ShiftOff c')
    (hece_off : row.agreed.ecn = conn.Ecn.Off → c'.ecn.ece_owed = row.ecn.ece_owed)
    (hmay : TcpProtoSpec.ecnMayMark inc.proto = true → TcpProtoSpec.ecnMayMark inc'.proto = true)
    (hhandoff : c'.retrans.first_handoff = conn.FirstHandoff.None)
    (hnow_le : row.now.val ≤ c'.now.val)
    (hchal : c'.challenge = row.challenge ∨
      (c'.challenge.window_ms.val ≤ c'.now.val ∧
        ∀ (rb : Usize) (k : Std.Array U8 32#usize), c'.challenge.count.val ≤
          TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb k) inc'.agreed
            (entries inc'.log) c'.challenge.window_ms.val))
    (hprobe_seen : c'.retrans.probe_seen = row.retrans.probe_seen)
    (hprobe_ans : c'.probe_answered = row.probe_answered ∨
      (c'.probe_answered = .Yes → c'.retrans.probe_seen = true))
    (heff_probes : effProbeAny inc'.agreed inc'.proto = effProbeAny inc.agreed inc.proto)
    (hag : inc'.agreed = inc.agreed)
    (hlog : entries inc'.log = entries inc.log ++ .received x m :: es)
    (huna_max : c'.send.una = c'.send.max) :
    RowReads c' inc' := by
  have h4t : HasFourTuple row.state := by rw [hcl]; trivial
  have hnss : row.state ≠ .SynSent := by rw [hcl]; exact conn.State.noConfusion
  have hprobes0 : c'.probes_unanswered = 0#u8 := by
    rcases hprobes_on_or_off with hz | ⟨hka_far, hsame⟩
    · exact hz
    · rw [hsame]; exact old.ka_off_probes h4t hka_far
  have notSynRecv : c'.state ≠ .SynReceived := by rw [htw]; exact conn.State.noConfusion
  obtain ⟨wnd, marker⟩ := unsent_of_not (Or.inl notSynRecv)
  refine
    { ka_off_probes := kaOffProbes_of_zero hprobes0
      tw_probes_zero := twProbesZero_of_zero hprobes0
      ecn_off_quiet := fun _ hoff => by
        rw [hagreed_ecn] at hoff
        rw [hece_off hoff]
        exact old.ecn_off_quiet h4t hoff
      ecn_may_mark := fun _ _ _ hon => by
        rw [hagreed_ecn] at hon
        exact hmay (old.ecn_may_mark h4t hnss
          (ecnMayMarkReady_of_not_synRecv (by rw [hcl]; exact conn.State.noConfusion)) hon)
      tw_no_handoff := twNoHandoff_of_none hhandoff
      challenge_sync := by
        rcases hchal with hsame | hexact
        · intro _
          have hbase := challengeSync_of_append (row := row)
            (row' := { c' with incarnation.state := row.state })
            (es := .received x m :: es)
            old.challenge_sync rfl hnow_le hsame h4t
          rw [hag, hlog]
          exact hbase
        · intro _; exact hexact
      syn_sent := synSent_of_not_synSent (by rw [htw]; exact conn.State.noConfusion)
      probe_sync := fun _ => by
        obtain ⟨hiff, hans0⟩ := old.probe_sync h4t
        refine ⟨?_, ?_⟩
        · show (c'.retrans.probe_seen = true ↔ effProbeAny inc'.agreed inc'.proto = true)
          rw [hprobe_seen, heff_probes]
          exact hiff
        · rcases hprobe_ans with hans_eq | hans_imp
          · rw [hans_eq, hprobe_seen]; exact hans0
          · exact hans_imp
      crossing_taken := crossingTaken_of_not_synRecv notSynRecv
      crossing_awaited := crossingAwaited_of_not_synRecv notSynRecv
      unsent_wnd := wnd
      unsent_crossing := marker
      awaited_syns := awaitedSyns_of_not_synRecv notSynRecv
      reopened_settled := reopenedSettled_of_not_synRecv notSynRecv
      fin_ack_owed := finAckOwed_of_tw htw
      awaited_fresh := awaitedFresh_of_not_synRecv notSynRecv
      synrecv_max := synRecvMaxLe_of_not_synRecv notSynRecv
      awaited_open := awaitedOpen_of_not_synRecv notSynRecv
      awaited_quiet := awaitedQuiet_of_not_synRecv notSynRecv
      syn_unseen := synUnseen_of_tw htw
      synack_head := synackHead_of_tw htw
      shift_off := hshift old.shift_off
      closing_no_text := closingNoText_of_not_closing (by rw [htw]; exact conn.State.noConfusion)
      synack_ack := synAckAck_of_tw htw
      seat_reads := seatReads_of_tw htw
      syn_recv_fresh := synRecvFresh_of_not_synRecv notSynRecv
      rto_armed := rtoArmed_of_una_eq_max huna_max }

/-- Complete `RowRecords` producer across `CLOSING -> TIME-WAIT` (plugs directly into
`TcpLayerTopRowsInvPlusProc.arrive_process_step_records` alongside
`reopenKept_closing_to_timeWait`). -/
theorem rowRecords_closing_to_timeWait
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row c' : conn.Conn Bf Rn}
    {inc inc' : Inc Msg} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (old : RowRecords lwE row inc)
    (hcl : row.state = .Closing)
    (htw : c'.state = .TimeWait)
    (hsacked : TcpLayerSackInv.RunsInv lwE c'.sacked c'.send.una.val c'.send.max.val)
    (hiss : c'.send.iss = row.send.iss)
    (hsmax : c'.send.max = row.send.max)
    (huna_max' : c'.send.una = row.send.max)
    (hadv : row.send.una.val < row.send.max.val)
    (hflight : row.send.max.val - row.send.una.val ≤ 1073741826)
    (hu : (sndState inc.agreed (proj (entries inc.log))).una = UInt32.ofNat row.send.una.val)
    (hu' : (sndState inc.agreed (proj (entries inc.log) ++ [.received x])).una =
      UInt32.ofNat row.send.max.val)
    (hnxt' : (sndState inc.agreed (proj (entries inc.log) ++ [.received x])).nxt =
      UInt32.ofNat row.send.max.val)
    (hbefore_out : (earliestOutstanding inc.agreed (proj (entries inc.log))).isSome = true)
    (hrecover : c'.congestion.recover = row.congestion.recover ∨
      (c'.congestion.recover.val + 1 = row.send.max.val ∧
        newRenoRecoveryEnd inc'.agreed (entries inc'.log) = some (UInt32.ofNat row.send.max.val)))
    (hloss : (∃ t y, Entry.lossDetected t y ∈ es) →
      newRenoRecoveryEnd inc'.agreed (entries inc'.log) = some (UInt32.ofNat row.send.max.val) →
      c'.congestion.recover.val + 1 = row.send.max.val)
    (hhandoff : c'.retrans.first_handoff = conn.FirstHandoff.None)
    (hrtoEst : RtoEst c' inc')
    (hlast_send : row.incarnation.last_send.val ≤ c'.incarnation.last_send.val)
    (hprobes_on_or_off : c'.probes_unanswered = 0#u8 ∨
      (row.keep_alive_ms = seq.FAR ∧ c'.probes_unanswered = row.probes_unanswered))
    (hagreed_ecn : c'.agreed.ecn = row.agreed.ecn)
    (hshift : ShiftOff row → ShiftOff c')
    (hece_off : row.agreed.ecn = conn.Ecn.Off → c'.ecn.ece_owed = row.ecn.ece_owed)
    (hmay : TcpProtoSpec.ecnMayMark inc.proto = true → TcpProtoSpec.ecnMayMark inc'.proto = true)
    (hnow_le : row.now.val ≤ c'.now.val)
    (hchal : c'.challenge = row.challenge ∨
      (c'.challenge.window_ms.val ≤ c'.now.val ∧
        ∀ (rb : Usize) (k : Std.Array U8 32#usize), c'.challenge.count.val ≤
          TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb k) inc'.agreed
            (entries inc'.log) c'.challenge.window_ms.val))
    (hprobe_seen : c'.retrans.probe_seen = row.retrans.probe_seen)
    (hprobe_ans : c'.probe_answered = row.probe_answered ∨
      (c'.probe_answered = .Yes → c'.retrans.probe_seen = true))
    (heff_probes : effProbeAny inc'.agreed inc'.proto = effProbeAny inc.agreed inc.proto)
    (hag : inc'.agreed = inc.agreed)
    (hlog : entries inc'.log = entries inc.log ++ .received x m :: es)
    (hreact : ∀ e ∈ es, Reaction e) :
    RowRecords lwE c' inc' :=
  ⟨rowRecovery_closing_to_timeWait old.1 hcl htw hiss hsmax huna_max' hadv hflight
      hu hu' hnxt' hbefore_out hrecover hloss hhandoff hrtoEst hlast_send hag hlog hreact,
   rowReads_closing_to_timeWait old.2.1 hcl htw hprobes_on_or_off hagreed_ecn hshift hece_off
      hmay hhandoff hnow_le hchal hprobe_seen hprobe_ans heff_probes hag hlog
      (huna_max'.trans hsmax.symm),
   rowPathCong_closing_to_timeWait htw,
   rowSackCong_closing_to_timeWait old.2.2.2 (by rw [hcl]; trivial) hsacked
      (huna_max'.trans hsmax.symm) hadv hflight hu hu' hnxt' hag hlog hreact⟩

/-- `LastRecords` across `CLOSING -> TIME-WAIT` onto `init ++ [inc']`. -/
theorem lastRecords_closing_to_timeWait
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc inc' : Inc Msg}
    (old : LastRecords lwE row (init ++ [inc]))
    (htw : c'.state = .TimeWait)
    (hrecords : RowRecords lwE row inc → RowRecords lwE c' inc') :
    LastRecords lwE c' (init ++ [inc']) :=
  old.of_snoc (reopenKept_closing_to_timeWait htw) hrecords

/-- `RecordsInv` preserved across a single-slot `CLOSING -> TIME-WAIT` step. -/
theorem recordsInv_closing_to_timeWait {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {at_ : Usize} {row c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc inc' : Inc Msg}
    (hold : RecordsInv laws s cs)
    (count : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (other : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hslot : SlotSome mem s at_ row)
    (at_row : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some c'))
    (hgen : c'.generation = row.generation)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hcs'_nm : cs' (slotRecordId at_ row) = init ++ [inc'])
    (hcs'_other : ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n)
    (htw : c'.state = .TimeWait)
    (hrecords : RowRecords (runsLaw laws) row inc → RowRecords (runsLaw laws) c' inc') :
    RecordsInv laws s' cs' := by
  have hid : slotRecordId at_ c' = slotRecordId at_ row := recordId_of_generation hgen
  refine recordsInv_step hold count other hcs'_other hslot at_row (fun last => ?_)
  rw [hid, hcs'_nm]
  rw [hcs_nm] at last
  exact lastRecords_closing_to_timeWait last htw hrecords

end ClosingLastAck

end TcpLayerTopRowsInvPlusClose

#print axioms TcpLayerTopRowsInvPlusClose.established_of_timeWait_row
#print axioms TcpLayerTopRowsInvPlusClose.rtoAfter_estimate_snoc
#print axioms TcpLayerTopRowsInvPlusClose.rtoAfter_estimate_append
#print axioms TcpLayerTopRowsInvPlusClose.runs_len_zero_of_eq
#print axioms TcpLayerTopRowsInvPlusClose.twRowFacts_of_recordsInv
#print axioms TcpLayerTopRowsInvPlusClose.time_wait_stay_of_recordsInv
#print axioms TcpLayerTopRowsInvPlusClose.time_wait_stay_of_plus
#print axioms TcpLayerTopRowsInvPlusClose.time_wait_challenge_of_recordsInv
#print axioms TcpLayerTopRowsInvPlusClose.time_wait_challenge_of_plus
#print axioms TcpLayerTopRowsInvPlusClose.rowRecovery_tw_stay
#print axioms TcpLayerTopRowsInvPlusClose.rowReads_tw_stay
#print axioms TcpLayerTopRowsInvPlusClose.rowRecords_tw_stay
#print axioms TcpLayerTopRowsInvPlusClose.lastRecords_tw_stay
#print axioms TcpLayerTopRowsInvPlusClose.recordsInv_tw_stay
#print axioms TcpLayerTopRowsInvPlusClose.lastRecords_tw_reset
#print axioms TcpLayerTopRowsInvPlusClose.recordsInv_tw_reset
#print axioms TcpLayerTopRowsInvPlusClose.recordsInv_listener_stay
#print axioms TcpLayerTopRowsInvPlusClose.time_wait_arrival_tick_records
#print axioms TcpLayerTopRowsInvPlusClose.finish_time_wait_due_untaken_records
#print axioms TcpLayerTopRowsInvPlusClose.arrive_time_wait_due_full_queue_records
#print axioms TcpLayerTopRowsInvPlusClose.arrive_time_wait_due_full_queue_plus
#print axioms TcpLayerTopRowsInvPlusClose.restoredRow_reads_fields
#print axioms TcpLayerTopRowsInvPlusClose.rowRecovery_tw_noRoom
#print axioms TcpLayerTopRowsInvPlusClose.rowReads_tw_noRoom
#print axioms TcpLayerTopRowsInvPlusClose.rowRecords_tw_noRoom
#print axioms TcpLayerTopRowsInvPlusClose.lastRecords_tw_noRoom
#print axioms TcpLayerTopRowsInvPlusClose.recordsInv_tw_noRoom
#print axioms TcpLayerTopRowsInvPlusClose.reopen_from_time_wait_first_handoff
#print axioms TcpLayerTopRowsInvPlusClose.reopen_from_time_wait_syn_window
#print axioms TcpLayerTopRowsInvPlusClose.savedEst_tw_reopen
#print axioms TcpLayerTopRowsInvPlusClose.rowSackCong_tw_reopen
#print axioms TcpLayerTopRowsInvPlusClose.rowPathCong_tw_reopen
#print axioms TcpLayerTopRowsInvPlusClose.rowRecovery_tw_reopen
#print axioms TcpLayerTopRowsInvPlusClose.rowReads_tw_reopen
#print axioms TcpLayerTopRowsInvPlusClose.rowRecords_tw_reopen
#print axioms TcpLayerTopRowsInvPlusClose.lastRecords_tw_reopen
#print axioms TcpLayerTopRowsInvPlusClose.recordsInv_tw_reopen
#print axioms TcpLayerTopRowsInvPlusClose.lastRecords_lastAck_closed
#print axioms TcpLayerTopRowsInvPlusClose.recordsInv_lastAck_closed
#print axioms TcpLayerTopRowsInvPlusClose.lastAck_close_recordsStep
#print axioms TcpLayerTopRowsInvPlusClose.recordsInv_arrive_reset
#print axioms TcpLayerTopRowsInvPlusClose.arrive_reset_recordsStep
#print axioms TcpLayerTopRowsInvPlusClose.recordsInv_closing_due_closed
#print axioms TcpLayerTopRowsInvPlusClose.reopenKept_closing_to_timeWait
#print axioms TcpLayerTopRowsInvPlusClose.rowPathCong_closing_to_timeWait
#print axioms TcpLayerTopRowsInvPlusClose.rowSackCong_closing_to_timeWait
#print axioms TcpLayerTopRowsInvPlusClose.rowRecovery_closing_to_timeWait
#print axioms TcpLayerTopRowsInvPlusClose.rowReads_closing_to_timeWait
#print axioms TcpLayerTopRowsInvPlusClose.rowRecords_closing_to_timeWait
#print axioms TcpLayerTopRowsInvPlusClose.lastRecords_closing_to_timeWait
#print axioms TcpLayerTopRowsInvPlusClose.recordsInv_closing_to_timeWait
