import TcpLayerTopDataArriveQuietInputs
import TcpLayerTopDataGeneralGoTextStay
import TcpLayerTopCloseArriveClosingGoStep
import TcpLayerTopCloseArrivePeerFinInputs
import TcpLayerTopTimersIdleRestart
import TcpLayerTopDataProcTail

/-! # Further Discharged `DataQuietGoResidual` Sub-Obligations (`TcpLayerTopDataArriveQuietResidual`)

Discharges provable sub-obligations of `TcpLayerTopDataArriveQuietInputs.DataQuietGoResidual`
from landed modules on `rel/main-candidate`:

1. **Serial `owed_sync` on `established_adv_accept` and `established_same_quiet`**: proved by
   `TcpLayerTopDataGeneralGoProcFields.adv_owed_sync` and
   `TcpLayerTopDataGeneralGoSameAckFields.same_ack_owed_sync_slice` for every segment: RCV.NXT
   moves forward up to the offered edge the run keeps, and `owed_sync` keeps each owed ACK at or
   below that edge.

2. **Reno AND CUBIC advancing-ACK `AdvReactionOk` outside fast recovery on `established_adv_accept`**:
   - `not_fast2_of_not_fast_and_not_advEntered`: proves `c2.congestion.recovery ≠ .Fast` directly
     from `c.congestion.recovery ≠ .Fast` and `¬ advEntered c c2 ack`.
   - `adv_ece_no_eceCut_congestion` & `adv_cc_ack_of_no_eceCut`: proves that on any `Established`
     advancing ACK outside fast recovery with `¬ advEntered c c2 ack` and `¬ eceCut c sg`,
     `CcAck c.settings.algorithm c.congestion c'.congestion c.send.una.val c.send.max.val` (and
     `OpenAck` when `c.settings.algorithm = .Reno`) holds **unconditionally** — with **zero**
     `c.agreed.ecn = .Off` and **zero** `c.send_cold.prev_loss_end = 0#u64` premises.
   - `est_adv_honce_of_karn_or_sample`, `est_adv_reno_reaction_ok_of_no_eceCut`,
     `est_adv_reno_reaction_ok_of_karn_or_sample`, and
     `est_adv_reno_reaction_ok_of_full_ack_stamps_off`: direct Reno `AdvReactionOk` producers
     for ECN on or off and any `prev_loss_end`.
   - `adv_record_ca_cubic`, `repair_old_cubic`, `record_repair_cubic`, `adv_cubic_record`,
     `est_adv_cubic_reaction_ok_of_no_eceCut`, `est_adv_cubic_reaction_ok_of_karn_or_sample`,
     `est_adv_cubic_reaction_ok_of_slow_start_or_no_grow`, and unified
     `est_adv_cc_reaction_ok_of_karn_or_sample`: direct CUBIC and unified controller
     `AdvReactionOk` producers outside fast recovery.

3. **Advancing-ACK `Fld.ecn_sync` clock-margin elimination & narrowing (`¬ eceCut c sg`)**:
   - `adv_ecn_walk_nocut`, `adv_ecn_sync_slice_nocut_of_hold_clock`, and
     `est_adv_procOut_of_hold_clock`: proves `c2.ecn = c.ecn` when `¬ eceCut c sg`, completely
     eliminating `c.now.val + c.rtt.rto.val < seq.FAR.val` and narrowing
     `c.now.val + c'.rtt.rto.val < seq.FAR.val` to
     `c.ecn.timer_hold = true → c.now.val + c'.rtt.rto.val < seq.FAR.val`.

4. **Unconditional `ReactionStep` (`hstep`), `fastRetransmitRecord` latch (`hlatch`),
   `Fld.ecn_sync` without `hclock`, `Fld.retrans_timer_ge_lastSend` without `hrtimer_armed`,
   and no-flight `Fld.retrans_sync` on `established_same_quiet` when `¬ eceCut c sg`**:
   - `retrans_timer_ge_lastSend_of_timer_eq`: proves `Fld.retrans_timer_ge_lastSend.holds`
     directly from `c'.timers.retransmit = c.timers.retransmit` (which holds whenever
     `¬ eceCut c sg` by `same_ack_ecn_row`), needing zero `hrtimer_armed` premise.
   - `same_ack_retrans_sync_of_no_flight`: proves `Fld.retrans_sync.holds` whenever
     `¬ (c.send.una.val < c.send.max.val)` (empty send flight).
   - `same_ack_no_eceCut_not_fast_cong_eq` & `same_ack_no_eceCut_not_fast_quietReaction_nil`:
     proves that on an `Established` quiet same-ACK arrival with `¬ eceCut c sg` and
     `c.congestion.recovery ≠ .Fast`, `c'.congestion.cwnd = c.congestion.cwnd`,
     `c'.congestion.ssthresh = c.congestion.ssthresh`, and
     `c'.ecn.reduced_until = c.ecn.reduced_until`, so
     `quietReaction c c' t (decide (eceCut c sg)) = []`.
   - `est_same_ack_quiet_step_and_latch_of_no_eceCut`: proves BOTH `hstep` AND `hlatch` on
     `established_same_quiet` **100% unconditionally** whenever `¬ eceCut c sg`.
   - `same_ack_ecn_sync_slice_cut`, `same_ack_ecn_sync_quiet_no_eceCut`, and
     `est_same_ack_quiet_no_eceCut_procOut`.

5. **Third-duplicate-ACK budget (`hbudget`) and `other_go` universal discharges**:
   - `third_budget_of_gt_one` with `flight_le_outstandingSegments`: `hbudget` on
     `established_same_third`, from `RowRecovery.flight_cover`
     whenever `c'.send_cold.ep_seg_budget.val ≤ 1`.
   - `rxVerd_accept_or_outsideWindow`, `outsideWindow_zeroWindow_of_actionOk`,
     `open_go_missingStamp_and_checksPass`, `receiveQueueOk_of_untaken_or_nil`,
     `open_data_peerFinSeq_isSome_eq_recv_fin`, `open_data_ourFinAcked_eq`,
     `open_data_crossingAckCompatible`, and `other_go_procOut_of_procRowOk`:
     universal `other_go` discharges for `.outsideWindow` (zero-window allowance +
     `missingStamp = false` + `ChecksPass`), `ReceiveQueueOk`, `peerFinSeq.isSome = c.recv.fin`,
     `ourFinAcked`, host fields from `ProcRowOk`, `CrossingAckCompatible`, RTT witness, and
     `old_ack_deadlines`.

6. **Minimal residual bundle (`DataQuietGoLeafResidual`) and drop-in `TcpTopInvPlus` producers**:
   - `dataQuietGoPlusStep_of_leaf : DataQuietGoLeafResidual → DataQuietGoPlusStep`
   - `dataQuietEst_plus_of_leaf`, `dataQuietOther_plus_of_leaf`,
     `dataArrive_plus_of_due_and_leaf`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopPhases
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralDefs
  (TcpObsEq tcpTopRel_of_obsEq tcpTopRel_of_obsEq_with_records)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (ProcOut UrgentSet segRel_of_take connectionPortsOk_snoc_rx)
open TcpLayerTopDataGeneralGoHost (ackView takeSeg takeSeg_spec go_slice_ack_view_with_retransmit)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep reactionStep_nil reactCall lossSuffix)
open TcpLayerTopDataGeneralGoAdvReact (AdvReactionOk CrossingAckCompatible burstEs tailEs advRest
  go_slice_reads_open_compatible procOut_of_adv)
open TcpLayerTopDataGeneralGoAdvCong (OpenAck headEs open_ack_step adv_open_congestion)
open TcpLayerTopDataGeneralGoAdvCongCc (advEntered entryReaction)
open TcpLayerTopDataGeneralGoSameAckFields
  (eceBlock eceGuard eceCut SameAckFirst same_ack_ecn_row same_ack_ecn_sync ece_bit open_fields
   quietReaction_time)
open TcpLayerTopDataGeneralGoSameAckCong (quietReaction)
open TcpLayerTopDataGeneralGoSameAckReact
  (QuietReact quietReact_reaction quietReact_react quietReaction_quiet lossSuffix_quiet
   react_kept react_frame procInc_cons_split reads_kept same_ack_procRowOk_react)
open TcpLayerTopDataGeneralGoRttInputs (sampOf rttOf open_rtt_inputs w_rtt_native_of)
open TcpLayerTopDataGeneralGoReactInputs (routes_of_rel hcap_open adv_reaction_rest_open
  adv_reaction_ok_open_all no_further_reactions)
open TcpLayerTopDataGeneralGoAckInputs (old_ack_deadlines)
open TcpLayerTopDataProcBurst (optEntry optCwnd ReceiveRttWitness)
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock sackUsed)
open TcpLayerTopCloseArriveClosingGo (below_of_dgArrival takeSeg_facts)
open TcpLayerTopCloseArrivePeerFin
  (open_data_state_ne open_data_state6 open_data_has_four_tuple open_data_sync_state
   open_data_open_with_state open_data_rowPhase open_data_ack_always_go
   take_general_open_ticked take_general_open_ticked_closed arrivalClock_val)
open TcpLayerTopHandshakeSynRecvEndNextDefs (slotWf_of_rowsInv)
open TcpLayerTopDataArriveQuiet
  (DataQuietGoStep DataQuietGoInputs arrivalClock_eq_effNow effNow_route_eq
   una_ne_iss_of_not_finWait1 fin_bit_u8_false_of_nat flags_fin_false_of_u8
   arrive_open_with_open_data_reduce_and_total dataQuietEst_live dataQuietOther_live
   dataArrive_of_due_and_go)
open TcpLayerTopTimersChosen (effNow)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopRowsInvPlus
  (RowRecords SavedEst LastRecords RecordsInv RowsInvPlus TcpTopInvPlus)
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (boardSeqs)
open TcpLayerTopDataArriveQuietInputs

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataArriveQuietResidual

/-! ## Section 1: Discharged Sub-Obligations on `Established` Pre-FIN `.accept` Slices -/

section DischargedSubObligations

variable {M Bf Rn Rw Ow : Type}
  {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **`Fld.retrans_timer_ge_lastSend` when `c'.timers.retransmit = c.timers.retransmit`**
(which holds on the same-ACK slice whenever `¬ eceCut c sg` by `same_ack_ecn_row`):
requires zero `hrtimer_armed` premise. -/
theorem retrans_timer_ge_lastSend_of_timer_eq {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c' : conn.Conn B E} {inc inc' : Inc Msg}
    {x : Rx} {m : RecvMore}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hentries : entries inc'.log = entries inc.log ++ [Entry.received x m])
    (hagreed : inc'.agreed = inc.agreed)
    (hu : c'.send.una = c.send.una) (hmax : c'.send.max = c.send.max)
    (htimer : c'.timers.retransmit = c.timers.retransmit)
    (hno : synRtoReinit tcpEndpointConfig.rto inc.agreed (entries inc.log) (Entry.received x m) = false) :
    Fld.retrans_timer_ge_lastSend.holds lwB lwE l' nm' c' inc' := by
  dsimp only [Fld.holds]
  intro _ running outstanding t0 r0 last
  rw [hentries, hagreed, TcpLayerTopDataProcRetransObs.lastSend_snoc_nonSent_nonRtt
    tcpEndpointConfig.rto inc.agreed (entries inc.log) (Entry.received x m) _ trivial hno, hu] at last
  rw [hu, hmax] at outstanding
  rw [htimer] at running ⊢
  exact hm.retrans_timer_ge_lastSend hft running outstanding t0 r0 last

/-- **`Fld.retrans_sync` on the same-ACK slice when `¬ (c.send.una.val < c.send.max.val)`**
(no unacknowledged data in flight): vacuously true since `c'.send.una = c.send.una` and
`c'.send.max = c.send.max`. -/
theorem same_ack_retrans_sync_of_no_flight {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm' : Nat} {c c' : conn.Conn B E} {inc' : Inc Msg}
    (huna : c'.send.una = c.send.una) (hmax : c'.send.max = c.send.max)
    (hno_flight : ¬ (c.send.una.val < c.send.max.val)) :
    Fld.retrans_sync.holds lwB lwE l' nm' c' inc' := by
  dsimp only [Fld.holds]
  intro _ hlt
  rw [huna, hmax] at hlt
  exact (hno_flight hlt).elim

/-! ### The flight coverage count (RFC 5681 section 4.3)

`FlightCover` places every outstanding data octet within `largest_flight_segment` of the
start of a counted send; at most that many octets of a window narrower than `2^32` share
one wire start, so the data flight is at most the log's outstanding segments times
`largest_flight_segment`. -/

/-- `(tr.take i, e)` is a prefix pair of the log when `e` is its `i`-th entry. -/
theorem mem_prefixes_of_getElem {α : Type} {tr : List α} {i : Nat} {e : α}
    (hk : tr[i]? = some e) : (tr.take i, e) ∈ prefixes tr := by
  suffices ∀ acc xs j, xs[j]? = some e → (acc ++ xs.take j, e) ∈ prefixesAux acc xs from
    this [] tr i hk
  intro acc xs
  induction xs generalizing acc with
  | nil => intro _ h; cases h
  | cons u v ih =>
    intro j hj
    cases j with
    | zero => simp at hj; subst hj; simp [prefixesAux]
    | succ j' =>
      simp only [List.getElem?_cons_succ] at hj
      simp only [prefixesAux, List.mem_cons, List.take_succ_cons]
      right; simpa [List.append_assoc] using ih (acc ++ [u]) j' hj

/-- At most `L` positions of a window narrower than `2^32` lie within `L` of one wire
start `u`. -/
theorem fiber_length_le (u : UInt32) (L lo : Nat) (F : List Nat) (nd : F.Nodup)
    (win : ∀ k ∈ F, lo ≤ k ∧ k < lo + 4294967296)
    (near : ∀ k ∈ F, (UInt32.ofNat k - u).toNat < L) : F.length ≤ L := by
  have hinj : ∀ a ∈ F, ∀ b ∈ F,
      (UInt32.ofNat a - u).toNat = (UInt32.ofNat b - u).toNat → a = b := by
    intro a ha b hb hab
    rw [UInt32.toNat_sub, UInt32.toNat_sub, TcpLayerArrive.ofNat32, TcpLayerArrive.ofNat32] at hab
    have hu : u.toNat < 4294967296 := u.toNat_lt
    have wa := win a ha
    have wb := win b hb
    simp only [Nat.reducePow] at hab
    omega
  have hnd : (F.map fun k => (UInt32.ofNat k - u).toNat).Nodup :=
    List.pairwise_map.2 (List.Pairwise.imp_of_mem
      (fun ha hb hne heq => hne (hinj _ ha _ hb heq)) nd)
  have hsub : (F.map fun k => (UInt32.ofNat k - u).toNat) ⊆ List.range L := by
    intro v hv
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hv
    exact List.mem_range.mpr (near k hk)
  have hlen := hnd.length_le_of_subset hsub
  simpa using hlen

/-- A window of positions narrower than `2^32`, each within `L` of some wire start in `U`,
has at most `U.length * L` positions. -/
theorem cover_length_le (L lo : Nat) : ∀ (U : List UInt32) (D : List Nat), D.Nodup →
    (∀ k ∈ D, lo ≤ k ∧ k < lo + 4294967296) →
    (∀ k ∈ D, ∃ u ∈ U, (UInt32.ofNat k - u).toNat < L) → D.length ≤ U.length * L
  | [], D, _, _, cov => by
    cases D with
    | nil => simp
    | cons k D =>
      obtain ⟨u, hu, _⟩ := cov k List.mem_cons_self
      cases hu
  | u :: U, D, nd, win, cov => by
    have h1 : D.countP (fun k => decide ((UInt32.ofNat k - u).toNat < L)) ≤ L := by
      rw [List.countP_eq_length_filter]
      exact fiber_length_le u L lo _ (List.Nodup.sublist List.filter_sublist nd)
        (fun k hk => win k ((List.mem_filter.mp hk).1))
        (fun k hk => of_decide_eq_true (List.mem_filter.mp hk).2)
    have h2 : D.countP (fun k => ¬ decide ((UInt32.ofNat k - u).toNat < L)) ≤ U.length * L := by
      rw [List.countP_eq_length_filter]
      exact cover_length_le L lo U _ (List.Nodup.sublist List.filter_sublist nd)
        (fun k hk => win k ((List.mem_filter.mp hk).1))
        (fun k hk => by
          obtain ⟨hkD, hnp⟩ := List.mem_filter.mp hk
          obtain ⟨v, hv, hlt⟩ := cov k hkD
          rcases List.mem_cons.mp hv with rfl | hv
          · exfalso; simp [hlt] at hnp
          · exact ⟨v, hv, hlt⟩)
    rw [List.length_eq_countP_add_countP (fun k => decide ((UInt32.ofNat k - u).toNat < L)),
      List.length_cons, Nat.succ_mul]
    omega

/-- No FIN to leave out: every position of the range. -/
theorem filter_range_none_length (lo n : Nat) :
    n ≤ ((List.range' lo n).filter (fun k => decide ((none : Option Nat) ≠ some k))).length := by
  have hall : (List.range' lo n).filter (fun k => decide ((none : Option Nat) ≠ some k)) =
      List.range' lo n :=
    List.filter_eq_self.mpr (fun k _ => by simp)
  exact Nat.le_of_eq (by rw [hall, List.length_range'])

/-- A FIN at `p` leaves out at most `p` itself, and nothing when `p` is outside the range. -/
theorem filter_range_some_length (lo n p : Nat) :
    n ≤ ((List.range' lo n).filter (fun k => decide (some p ≠ some k))).length +
      (if lo ≤ p ∧ p < lo + n then 1 else 0) := by
  have hsplit := List.length_eq_countP_add_countP (fun k => decide (some p ≠ some k))
    (l := List.range' lo n)
  rw [List.length_range'] at hsplit
  have hc : (List.range' lo n).countP (fun k => ¬ decide (some p ≠ some k)) ≤
      (if lo ≤ p ∧ p < lo + n then 1 else 0) := by
    split
    · rw [List.countP_eq_length_filter]
      have hsub : ((List.range' lo n).filter (fun k => ¬ decide (some p ≠ some k))) ⊆ [p] := by
        intro k hk
        have hk2 := (List.mem_filter.mp hk).2
        simp at hk2
        simp [hk2]
      have hlen := (List.Nodup.sublist List.filter_sublist
        (List.nodup_range' (s := lo) (n := n))).length_le_of_subset hsub
      simpa using hlen
    · rename_i hp
      refine Nat.le_of_eq (List.countP_eq_zero.mpr fun k hk hk2 => ?_)
      simp at hk2
      rw [List.mem_range'_1] at hk
      exact hp (by rw [hk2]; exact hk)
  rw [← List.countP_eq_length_filter]
  omega

/-- **The counting core.** Positions from SND.UNA to SND.MAX less the SYN (when SND.UNA is
ISS) and the FIN, each within `L` of a wire start of `U`. -/
theorem data_cover_count (una mx iss L S F : Nat) (fp : Option Nat) (U : List UInt32)
    (hS : (S = 1 ∧ una = iss ∧ una < mx) ∨ (S = 0 ∧ ¬ (una = iss ∧ una < mx)))
    (hF : ∀ p, fp = some p → una ≤ p → p < mx → 1 ≤ F)
    (hissle : iss ≤ una) (hspan : mx - una < 4294967296)
    (cov : ∀ k, una ≤ k → k < mx → k ≠ iss → fp ≠ some k →
      ∃ u ∈ U, (UInt32.ofNat k - u).toNat < L) :
    (mx - una) - (S + F) ≤ U.length * L := by
  have hD := cover_length_le L una U
    ((List.range' (una + S) (mx - (una + S))).filter (fun k => decide (fp ≠ some k)))
    (List.Nodup.sublist List.filter_sublist List.nodup_range')
    (fun k hk => by
      have hk' := List.mem_range'_1.mp ((List.mem_filter.mp hk).1)
      omega)
    (fun k hk => by
      have hk' := List.mem_range'_1.mp ((List.mem_filter.mp hk).1)
      have hfk : fp ≠ some k := of_decide_eq_true (List.mem_filter.mp hk).2
      refine cov k (by omega) (by omega) ?_ hfk
      rcases hS with ⟨h1, h2, _⟩ | ⟨h1, h2⟩ <;> omega)
  cases fp with
  | none =>
    have hA := filter_range_none_length (una + S) (mx - (una + S))
    have hS1 : S ≤ 1 := by rcases hS with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
    omega
  | some p =>
    have hA := filter_range_some_length (una + S) (mx - (una + S)) p
    have hS1 : S ≤ 1 := by rcases hS with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
    split at hA
    · have := hF p rfl (by omega) (by omega)
      omega
    · omega

/-- **The data flight against the log's outstanding segments.** -/
theorem flight_le_outstandingSegments {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : TcpLayerTopRowRecovery.FlightCover row inc) (four : HasFourTuple row.state)
    (hiss : (sndState inc.agreed (proj (entries inc.log))).iss.isSome = true)
    (hU : (sndState inc.agreed (proj (entries inc.log))).una = UInt32.ofNat row.send.una.val)
    (hN : (sndState inc.agreed (proj (entries inc.log))).nxt = UInt32.ofNat row.send.max.val)
    (hspan : row.send.max.val - row.send.una.val < 4294967296)
    (hissle : row.send.iss.val ≤ row.send.una.val) :
    (row.send.max.val - row.send.una.val) -
        (TcpLayerTopCloseArriveCcSpec.recoverySynLen row row.send.una row.send.max +
          TcpLayerTopCloseArriveCcSpec.recoveryFinLen row row.send.una row.send.max) ≤
      outstandingSegments inc.agreed (entries inc.log) * row.send_cold.largest_flight_segment.val := by
  have hS : (TcpLayerTopCloseArriveCcSpec.recoverySynLen row row.send.una row.send.max = 1 ∧
        row.send.una.val = row.send.iss.val ∧ row.send.una.val < row.send.max.val) ∨
      (TcpLayerTopCloseArriveCcSpec.recoverySynLen row row.send.una row.send.max = 0 ∧
        ¬ (row.send.una.val = row.send.iss.val ∧ row.send.una.val < row.send.max.val)) := by
    unfold TcpLayerTopCloseArriveCcSpec.recoverySynLen
    by_cases hc : row.send.una.val = row.incarnation.send.iss.val ∧
        row.send.una.val < row.send.max.val
    · exact Or.inl ⟨if_pos hc, hc⟩
    · exact Or.inr ⟨if_neg hc, hc⟩
  have hF : ∀ p, (match row.incarnation.send.fin with
        | .Sent q => some q.val
        | _ => none) = some p →
      row.send.una.val ≤ p → p < row.send.max.val →
      1 ≤ TcpLayerTopCloseArriveCcSpec.recoveryFinLen row row.send.una row.send.max := by
    intro p hp h1 h2
    unfold TcpLayerTopCloseArriveCcSpec.recoveryFinLen
    cases hf : row.incarnation.send.fin with
    | None => rw [hf] at hp; simp at hp
    | Queued => rw [hf] at hp; simp at hp
    | Sent q =>
      rw [hf] at hp
      have hqp : q.val = p := Option.some.inj hp
      show 1 ≤ (if row.send.una.val ≤ q.val ∧ q.val < row.send.max.val then 1 else 0)
      split
      · exact Nat.le_refl 1
      · rename_i hn
        exact absurd ⟨by omega, by omega⟩ hn
  unfold outstandingSegments
  try dsimp only
  refine data_cover_count row.send.una.val row.send.max.val row.send.iss.val
    row.send_cold.largest_flight_segment.val _ _
    (match row.incarnation.send.fin with | .Sent q => some q.val | _ => none) _ hS hF hissle hspan
    (fun k h1 h2 hk hfk => ?_)
  obtain ⟨i, s, n, σ, hi, hs, hseq, c1, c2, c3⟩ := h four k h1 h2 hk (fun p hp hkp => by
    apply hfk
    subst hkp
    have hp' : row.incarnation.send.fin = .Sent p := hp
    rw [hp'] <;> rfl)
  refine ⟨s.seg.header.seq, ?_, ?_⟩
  · rw [List.mem_eraseDups]
    refine List.mem_filterMap.mpr ⟨((entries inc.log).take i, .sent s n),
      mem_prefixes_of_getElem hi, ?_⟩
    show (if streamSend inc.agreed (proj ((entries inc.log).take i)) s.seg &&
        (List.range s.seg.segLen).any (fun j => outstanding (sndState inc.agreed
          (proj (entries inc.log))) (s.seg.header.seq + UInt32.ofNat j))
      then some s.seg.header.seq else none) = some s.seg.header.seq
    have hcond : (streamSend inc.agreed (proj ((entries inc.log).take i)) s.seg &&
        (List.range s.seg.segLen).any (fun j => outstanding (sndState inc.agreed
          (proj (entries inc.log))) (s.seg.header.seq + UInt32.ofNat j))) = true := by
      rw [hs, Bool.true_and]
      exact List.any_eq_true.mpr ⟨k - σ, List.mem_range.mpr (by omega), by
        show outstanding (sndState inc.agreed (proj (entries inc.log)))
          (s.seg.header.seq + UInt32.ofNat (k - σ)) = true
        rw [hseq, ← UInt32.ofNat_add, show σ + (k - σ) = k by omega]
        exact TcpLayerTopDataGeneralGoAdvRow.outstanding_of_nat _ _ _ _ hiss hU hN h1 h2 hspan⟩
    rw [if_pos hcond]
  · rw [hseq, UInt32.toNat_sub, TcpLayerArrive.ofNat32, TcpLayerArrive.ofNat32]
    simp only [Nat.reducePow]
    omega

/-- A processed ACK of SND.UNA keeps the log's outstanding segments. -/
theorem outstandingSegments_snoc_received_at_una (a : Agreed) (tr : List (Entry Msg)) (x : Rx)
    (m : RecvMore) (hak : x.seg.header.ack = (sndState a (proj tr)).una) :
    outstandingSegments a (tr ++ [.received x m]) = outstandingSegments a tr := by
  have hp : proj (tr ++ [.received x m]) = proj tr ++ [.received x] :=
    TcpLayerTopRowRecovery.proj_snoc_received tr x m
  obtain ⟨hi, hn⟩ := TcpLayerTopDataGeneralGoHost.sndState_snoc_rx_iss_nxt a (proj tr) x
  have hu := TcpLayerTopDataGeneralGo.sndState_una_snoc_rx_at_una a (proj tr) x hak
  have hout : ∀ y, outstanding (sndState a (proj (tr ++ [.received x m]))) y =
      outstanding (sndState a (proj tr)) y := by
    intro y; unfold outstanding; rw [hp, hi, hn, hu]
  unfold outstandingSegments
  simp only [hout, TcpLayerUser.prefixes_snoc, List.filterMap_append, List.filterMap_cons,
    List.filterMap_nil, List.append_nil]

/-- **Third-duplicate-ACK `hbudget` discharge** when `c'.send_cold.ep_seg_budget.val ≤ 1`
(since `1 ≤ max _ 1`) or from conditional budget hypothesis when `1 < c'.send_cold.ep_seg_budget.val`. -/
theorem third_budget_of_gt_one {B E : Type} {c' : conn.Conn B E} {n : Nat}
    (hgt : 1 < c'.send_cold.ep_seg_budget.val → c'.send_cold.ep_seg_budget.val ≤ max (n / 2) 1) :
    c'.send_cold.ep_seg_budget.val ≤ max (n / 2) 1 := by
  by_cases h : 1 < c'.send_cold.ep_seg_budget.val
  · exact hgt h
  · have hle : c'.send_cold.ep_seg_budget.val ≤ 1 := Nat.le_of_not_lt h
    exact le_trans hle (Nat.le_max_right _ _)

/-- **Unconditional `honce` (`RttSamplingPossible`) discharge for Reno advancing ACKs**:
holds whenever `(rttOf c sg.stamps ack tv).isSome = true` or
`c.agreed.stamps = .Off ∧ (c.karn.active = false ∨ c.karn.seq.val ≤ ack.val)`. -/
theorem est_adv_honce_of_karn_or_sample {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {at_ : Usize} {c : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {ce : Bool} {ack : U64} {tv : U32}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (_hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hest : c.state = .Established)
    (hadv : c.send.una.val < ack.val)
    (hkarn_or_samp : (rttOf c sg.stamps ack tv).isSome = true ∨
      (c.agreed.stamps = .Off ∧ (c.karn.active = false ∨ c.karn.seq.val ≤ ack.val))) :
    ∀ (q : List UInt32) i s0 n,
      let xq := openRx c c.now.val bts arv .process (ce && ecnOn c) q (sampOf c sg.stamps ack tv)
      i < (entries inc.log).length → (entries inc.log)[i]? = some (.sent s0 n) →
      streamSend inc.agreed (proj ((entries inc.log).take i)) s0.seg = true →
      sentOnce inc.agreed (entries inc.log) i s0 →
      (∃ y, occupies s0.seg y = true ∧
        outstanding (sndState inc.agreed (proj (entries inc.log))) y = true ∧
        lt32 y (sndState inc.agreed (proj (entries inc.log) ++ [Event.received xq])).una = true) →
      RttSamplingPossible inc.agreed (entries inc.log ++ [.received xq m]) i
        (entries inc.log).length →
      (∃ k t r, i < k ∧ k < (entries inc.log).length ∧ (entries inc.log)[k]? = some (.rtt t r)) ∨
        ∃ r, rttOf c sg.stamps ack tv = some r := by
  intro q i s0 n xq hi hget hss hso ⟨y, hocc, hout, _⟩ hposs
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  rcases hkarn_or_samp with hsamp | ⟨hoff, hkarn⟩
  · exact Or.inr (Option.isSome_iff_exists.mp hsamp)
  · have hne : c.state ≠ .SynSent := by rw [hest]; exact conn.State.noConfusion
    have hTsOff : inc.agreed.tsOk = false := by
      simpa only [hoff] using (hmatch0.agreed_sync hft hne).2.2.2.1
    rcases hkarn with hact_false | hcov
    · have hfl : c.send.max.val - c.send.una.val < 4294967296 := by
        have := env.flight_le; omega
      obtain ⟨yN, hy1, hy2, hyEq⟩ :=
        TcpLayerTopDataGeneralGoAckSeq.outstanding_nat (sndState inc.agreed inc.proto)
          c.send.una.val c.send.max.val y env.snd_una env.snd_nxt env.una_le_max hfl hout
      rw [← hyEq] at hocc
      rcases (hmatch0.karn_sync hft).2 hoff hact_false i s0 n hi hget hss hso yN hy1 hy2 hocc with
        hrtt | ⟨k, e, hik, hkl, hk, he⟩
      · exact Or.inl hrtt
      · exfalso
        have htsFalse : tsOkNow inc.agreed
            (proj ((entries inc.log ++ [Entry.received xq m]).take ((entries inc.log).length + 1))) =
              false := by
          simp [tsOkNow, hTsOff]
        have hk_app : (entries inc.log ++ [Entry.received xq m])[k]? = some e := by
          rw [List.getElem?_append_left hkl]; exact hk
        have htake_app : ((entries inc.log ++ [Entry.received xq m]).take k) =
            (entries inc.log).take k :=
          List.take_append_of_le_length (Nat.le_of_lt hkl)
        have hnot := (hposs.1 htsFalse).2.1 k e hik hkl hk_app
        rw [htake_app] at hnot
        cases e <;> simp_all
    · by_cases hact : c.karn.active = true
      · have hmem : inc ∈ cs (slotRecordId at_ c) := by
          rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
        have htime : ∀ e ∈ entries inc.log, e.time ≤ c.now.val := by
          have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
            intro ev hev te hte
            have h1 := hrel.clock_inv.host_time_le ev hev te hte
            have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes key).clock l now := by
              rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
            rw [hnow]; omega
          exact TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc hmem
        exact Or.inr (TcpLayerTopDataGeneralGoRttInputs.karn_sample_of_covered
          hmatch0 hft hadv htime hoff hact hcov)
      · have hact_false : c.karn.active = false := Bool.eq_false_iff.mpr hact
        have hfl : c.send.max.val - c.send.una.val < 4294967296 := by
          have := env.flight_le; omega
        obtain ⟨yN, hy1, hy2, hyEq⟩ :=
          TcpLayerTopDataGeneralGoAckSeq.outstanding_nat (sndState inc.agreed inc.proto)
            c.send.una.val c.send.max.val y env.snd_una env.snd_nxt env.una_le_max hfl hout
        rw [← hyEq] at hocc
        rcases (hmatch0.karn_sync hft).2 hoff hact_false i s0 n hi hget hss hso yN hy1 hy2 hocc with
          hrtt | ⟨k, e, hik, hkl, hk, he⟩
        · exact Or.inl hrtt
        · exfalso
          have htsFalse : tsOkNow inc.agreed
              (proj ((entries inc.log ++ [Entry.received xq m]).take ((entries inc.log).length + 1))) =
                false := by
            simp [tsOkNow, hTsOff]
          have hk_app : (entries inc.log ++ [Entry.received xq m])[k]? = some e := by
            rw [List.getElem?_append_left hkl]; exact hk
          have htake_app : ((entries inc.log ++ [Entry.received xq m]).take k) =
              (entries inc.log).take k :=
            List.take_append_of_le_length (Nat.le_of_lt hkl)
          have hnot := (hposs.1 htsFalse).2.1 k e hik hkl hk_app
          rw [htake_app] at hnot
          cases e <;> simp_all

/-- Outside fast recovery (`c.congestion.recovery ≠ .Fast`), `¬ advEntered c c2 ack`
immediately implies `c2.congestion.recovery ≠ .Fast`. -/
theorem not_fast2_of_not_fast_and_not_advEntered {B E : Type}
    {c c2 : conn.Conn B E} {ack : U64}
    (hnf : c.congestion.recovery ≠ .Fast) (hno_ent : ¬ advEntered c c2 ack) :
    c2.congestion.recovery ≠ .Fast :=
  fun h2 => hno_ent ⟨h2, fun ⟨h1, _⟩ => hnf h1⟩

open TcpLayerArrive (bind_ok_inv ok_inj) in
open TcpLayerTopDataGeneralGoSameAckCong (ColdKeep) in
open TcpLayerTopDataGeneralGoAdvCong (take_window_cc zwp_acked_cc) in
open TcpLayerTopDataGeneralGoAdvCongCc (LossKeep advance_una_inner_ece) in
/-- On an `Established` advancing ACK with `c.agreed.ecn = .On`, `ECE = true`, `¬ eceCut c seg`,
outside fast recovery (`c.congestion.recovery ≠ .Fast`, `c2.congestion.recovery ≠ .Fast`),
`handle_ece` is a no-op (`self2 = self1`) and `advance_una_inner_ece` leaves
`c2.congestion = { c.congestion with duplicate_acks := 0#u64, recovery := .None }`. -/
theorem adv_ece_no_eceCut_congestion {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.send.una.val c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val) (hwfc : CongestionWf c.congestion c.cc.cubic)
    (hest : c.state = .Established) (hiu : c.send.iss.val < c.send.una.val)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una seg.ack = ok ack)
    (hadv : c.send.una.val < ack.val) (hle : ack.val ≤ c.send.max.val)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hon : c.agreed.ecn = .On) (hece : (TcpProtoSpec.Flags.ofNat seg.flags.val).ece = true)
    (hnc : ¬ eceCut c seg)
    (quiet : c2.congestion.recovery ≠ .Fast) :
    c2.congestion = { c.congestion with duplicate_acks := 0#u64, recovery := .None } := by
  have hmss : c.congestion.mss.val ≤ 65535 := hwfc.1
  obtain ⟨low, lowRun, lowVal⟩ := TcpLayerTopCloseArriveSyncSpec.seq_sub0_spec c.send.una
    c.send.max_window
  have inside : ((ack < low) || (ack > c.send.max)) = false := by
    have below : ¬ ack < low := by change ¬ ack.val < low.val; omega
    have above : ¬ ack > c.send.max := by change ¬ c.send.max.val < ack.val; omega
    simp [below, above]
  have notSynReceived : c.state ≠ .SynReceived := by rw [hest]; intro h; cases h
  have notInitial : ¬ (c.send.una = c.send.iss ∧ c.send.una.val < ack.val) := by
    rintro ⟨same, _⟩; rw [same] at hiu; exact Nat.lt_irrefl _ hiu
  obtain ⟨wrapper, _⟩ := TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_accept_spec
    iR iM eR eM c seg sack sack_len ack low hlift lowRun inside notSynReceived
  rw [wrapper notInitial] at hgo
  unfold arrive.Conn.accept_ack at hgo
  obtain ⟨i, -, hgo⟩ := bind_ok_inv hgo
  obtain ⟨offered, -, hgo⟩ := bind_ok_inv hgo
  obtain ⟨mw, -, hgo⟩ := bind_ok_inv hgo
  rw [show c.incarnation.state = .Established from hest] at hgo
  simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hgo
  obtain ⟨⟨s1, b1⟩, hs1, hgo⟩ := bind_ok_inv hgo
  have hs1e : s1 = c.agreed.sack := by
    cases hk : c.agreed.sack <;> rw [hk] at hs1 <;> exact (Prod.mk.inj (ok_inj hs1)).1.symm
  subst hs1e
  obtain ⟨⟨self1, newSack⟩, h1, hgo⟩ := bind_ok_inv hgo
  simp only [uncurry_apply_pair] at hgo
  have hself1 : self1.ecn = c.ecn ∧ self1.congestion = c.congestion ∧
      self1.send.una = c.send.una ∧ self1.send.max = c.send.max ∧
      self1.state = .Established ∧ self1.agreed.ecn = c.agreed.ecn := by
    split at h1
    · obtain ⟨⟨learned, row1⟩, ingested, h1⟩ := bind_ok_inv h1
      obtain ⟨_, _, _, _, hrun, _, _, _, _⟩ :=
        TcpLayerTopCloseArriveAckSpec.ingest_sack_blocks_total_spec iR iM eR eM lwE
          ({ c with
            incarnation.state := conn.State.Established,
            incarnation.agreed := { c.agreed with sack := c.agreed.sack },
            incarnation.send := { c.send with max_window := mw } } : conn.Conn B E)
          sack sack_len _ hsacked hlim
      rw [hrun] at ingested
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj ingested)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h1)
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h1)
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨s1EcnField, s1Cong, s1Una, s1Max, s1State, s1Ecn⟩ := hself1
  obtain ⟨⟨e, b2⟩, he, hgo⟩ := bind_ok_inv hgo
  have hb2 : e = .On ∧ b2 = true := by
    rw [show self1.incarnation.agreed.ecn = .On from s1Ecn.trans hon] at he
    exact ⟨(Prod.mk.inj (ok_inj he)).1.symm, (Prod.mk.inj (ok_inj he)).2.symm⟩
  obtain ⟨rfl, rfl⟩ := hb2
  obtain ⟨b3, hb3, hgo⟩ := bind_ok_inv hgo
  have hb3t : b3 = true := by
    rw [TcpLayerTopCloseArriveSpec.arrive_has_spec seg.flags arrive.ECE] at hb3
    rw [← (ok_inj hb3), ece_bit]
    exact hece
  subst hb3t
  obtain ⟨self2, h2, hgo⟩ := bind_ok_inv hgo
  simp only [Bool.and_self, eq_self_iff_true, ite_true, ↓reduceIte] at h2
  have hs1eta : ({ self1 with incarnation.agreed := { self1.agreed with ecn := .On } } :
      conn.Conn B E) = self1 := by
    have : self1.agreed.ecn = .On := s1Ecn.trans hon
    rw [← this]
  rw [hs1eta] at h2
  have hbc : eceBlock c seg = true := by
    unfold eceBlock ecnOn
    rw [hon, ece_bit, hece]; rfl
  have hg : eceGuard c := by
    by_contra hng; exact hnc ⟨hbc, hng⟩
  have hg1 : self1.incarnation.send.una.val < self1.incarnation.ecn.reduced_until.val ∨
      self1.incarnation.send.max.val ≤ self1.incarnation.ecn.reduced_until.val := by
    change self1.send.una.val < self1.ecn.reduced_until.val ∨
      self1.send.max.val ≤ self1.ecn.reduced_until.val
    rw [s1Una, s1Max, s1EcnField]; exact hg
  have hs2eq : self1 = self2 := ((TcpLayerSackEcn.handle_ece_rfc iR iM eR eM self1 self2 h2).1 hg1).symm
  subst hs2eq
  obtain ⟨self3, h3, hgo⟩ := bind_ok_inv hgo
  have hadv3 : ((self1.incarnation.send.una < ack) && (ack <= self1.incarnation.send.max)) =
      true := by
    rw [show self1.incarnation.send.una = c.send.una from s1Una,
      show self1.incarnation.send.max = c.send.max from s1Max]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hadv, hle⟩
  simp only [hadv3, ↓reduceIte, Bool.and_self] at h3
  obtain ⟨hc3, -⟩ := advance_una_inner_ece (iR := iR) (iM := iM) (eR := eR) (eM := eM) h3
    (by rw [s1Cong]; exact hnf)
  rw [s1Cong] at hc3
  have advanceFrame := TcpLayerArrive.advance_una_inner_frame iR iM eR eM _ _ _ _ _ h3
  have hst3 : self3.state = .Established := advanceFrame.2.1.trans s1State
  have entryMss : self3.congestion.mss.val ≤ 65535 := by
    rw [hc3]; exact hmss
  obtain ⟨entered, entryRun, hgo⟩ := bind_ok_inv hgo
  have entry : entered.state = self3.state ∧
      (entered = self3 ∨
        TcpLayerTopDataGeneralGoReactCong.SackEntryCong (eR := eR) (eM := eM)
          self3 self3.sacked entered.congestion) := by
    have keep (same : entered = self3) : entered.state = self3.state ∧
        (entered = self3 ∨
          TcpLayerTopDataGeneralGoReactCong.SackEntryCong (eR := eR) (eM := eM)
            self3 self3.sacked entered.congestion) :=
      ⟨congrArg conn.Conn.state same, Or.inl same⟩
    split at entryRun
    · split at entryRun
      · split at entryRun
        · obtain ⟨-, -, -, state, outcome⟩ :=
            TcpLayerTopDataGeneralGoReactCong.enter_sack_recovery_cong entryMss entryRun
          exact ⟨state, outcome⟩
        · exact keep (ok_inj entryRun).symm
      · exact keep (ok_inj entryRun).symm
    · exact keep (ok_inj entryRun).symm
  have enteredState : entered.state = .Established := entry.1.trans hst3
  have hrest : c2.congestion = entered.congestion := by
    obtain ⟨self4, h4, hgo⟩ := bind_ok_inv hgo
    have s4 : self4.state = .Established := by
      split at h4
      · obtain ⟨_, _, h4⟩ := bind_ok_inv h4
        exact (TcpLayerArrive.take_window_frame iR iM eR eM _ _ _ _ _ _ h4).2.1.trans enteredState
      · rw [← ok_inj h4]; exact enteredState
    have e4 : self4.congestion = entered.congestion := by
      split at h4
      · obtain ⟨_, _, h4⟩ := bind_ok_inv h4
        exact (take_window_cc h4).1
      · rw [← ok_inj h4]
    obtain ⟨self5, h5, hgo⟩ := bind_ok_inv hgo
    have e5 : self5.congestion = self4.congestion := by
      split at h5
      · exact (zwp_acked_cc h5).1
      · rw [← ok_inj h5]
    obtain ⟨b4, -, hgo⟩ := bind_ok_inv hgo
    obtain ⟨self6, h6, hgo⟩ := bind_ok_inv hgo
    have e6 : self6.congestion = self5.congestion ∧ self6.state = self5.state := by
      split at h6
      · obtain ⟨_, _, hrun, -⟩ := TcpLayerTopCloseArriveSpec.arm_idle_general_spec iR iM eR eM self5
        rw [hrun] at h6
        rw [← ok_inj h6]; exact ⟨rfl, rfl⟩
      · rw [← ok_inj h6]; exact ⟨rfl, rfl⟩
    have s5 : self5.state = .Established := by
      split at h5
      · exact (TcpLayerArrive.zwp_acked_frame iR iM eR eM _ _ h5).2.1.trans s4
      · rw [← ok_inj h5]; exact s4
    rw [TcpLayerTopDataGeneralGoAdvCong.after_ack_est hgo (by rw [e6.2]; exact s5)]
    exact e6.1.trans (e5.trans e4)
  rcases entry.2 with rfl | hsec
  · exact hrest.trans hc3
  · exact (quiet ((congrArg congestion.Congestion.recovery hrest).trans hsec.2.2.2.2.1)).elim

open TcpLayerTopDataGeneralGoAdvCongCc (CcAck CubicShape adv_open_congestion_cc cc_ack_of) in
/-- **Universal `CcAck` and Reno `OpenAck` on `established_adv_accept` outside fast recovery**:
requires **zero** `c.agreed.ecn = .Off` and **zero** `c.send_cold.prev_loss_end = 0#u64`
premises. -/
theorem adv_cc_ack_of_no_eceCut
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs0 : ReceiveState} {arv : Arrival} {sg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool} {ack : U64}
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hno_ent : ¬ advEntered c c2 ack)
    (hncut : ¬ eceCut c sg) :
    CcAck c.settings.algorithm c.congestion c'.congestion c.send.una.val c.send.max.val ∧
      (c.settings.algorithm = .Reno →
        OpenAck c.congestion c'.congestion c.send.una.val c.send.max.val) := by
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hwf := hRows.slot_wf at_ c hslot
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hle, -, -, hedge, -, -, -, -, -, -,
    -, -, -, -, -, hroom, -⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  have hedge' : c.recv.edge.val < seq.LIMIT.val := Nat.lt_of_lt_of_le hedge (Nat.sub_le _ _)
  have hiu : c.send.iss.val < c.send.una.val := by
    have hne := (hRows.syn_una_iss_sync at_ c hslot hft).2
    by_contra hge
    have heq : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by have := env.iss_le_una; omega)
    rcases hne heq with h0 | h0 | h0 | h0 <;> rw [hest] at h0 <;> cases h0
  obtain ⟨ack', hlift', _, hack_le⟩ := open_go_ack_lift env hgo
  rw [hlift] at hlift'
  obtain rfl := TcpLayerArrive.ok_inj hlift'
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  have hquiet : c2.congestion.recovery ≠ .Fast :=
    not_fast2_of_not_fast_and_not_advEntered hnf hno_ent
  obtain ⟨view, -, -, -, -, -, -⟩ :=
    go_slice_ack_view_with_retransmit (bufLaw laws) (runsLaw laws)
      env hmatch0 hwf.1 hwf.2.2.2.2.2.2.2.1 hroom hle hedge' hseg hrst hsyn hack hgo hrun hest
      hrfin hgeometry hfin hverd hbytes
  simp only [ackView, Prod.mk.injEq] at view
  have hc'cong : c'.congestion = c2.congestion := view.2.2.2.2.1
  have hcc : CcAck c.settings.algorithm c.congestion c'.congestion c.send.una.val c.send.max.val := by
    by_cases hece_on : c.agreed.ecn = .On ∧ (TcpProtoSpec.Flags.ofNat sg.flags.val).ece = true
    · have hc2 := adv_ece_no_eceCut_congestion
        (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
        (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst)
        (runsLaw laws) env.sacked hlim env.cong hest hiu hgo hlift hadv hack_le hnf
        hece_on.1 hece_on.2 hncut hquiet
      left
      rw [hc'cong, hc2]
      exact ⟨rfl, Nat.le_refl _, Nat.le_add_right _ _, Or.inl ⟨rfl, fun _ => rfl⟩⟩
    · have hnoece : c.agreed.ecn = .Off ∨ (TcpProtoSpec.Flags.ofNat sg.flags.val).ece = false := by
        cases h1 : c.agreed.ecn
        · exact Or.inl rfl
        · cases h2 : (TcpProtoSpec.Flags.ofNat sg.flags.val).ece
          · exact Or.inr rfl
          · exact (hece_on ⟨h1, h2⟩).elim
      obtain ⟨_, cg, hcg, hc2, -, -⟩ := adv_open_congestion_cc
        (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
        (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst)
        (runsLaw laws) env.sacked hlim env.cong.1 hest hiu hgo hlift hadv hack_le hnf hnoece
        env.cold hquiet
      rw [hc'cong, hc2]
      exact cc_ack_of hcg
  refine ⟨hcc, fun hreno => ?_⟩
  rcases hcc with hopen | ⟨halg, _⟩
  · exact hopen
  · rw [hreno] at halg; cases halg

/-- Strengthened **`est_adv_reno_reaction_ok_of_no_eceCut`** for Reno advancing ACKs outside fast
recovery: drops both `c.agreed.ecn = .Off` and `c.send_cold.prev_loss_end = 0#u64`, and derives
`c2.congestion.recovery ≠ .Fast` from `¬ advEntered c c2 ack`. -/
theorem est_adv_reno_reaction_ok_of_no_eceCut
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool} {ack : U64} {tv : U32}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords (runsLaw laws) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hnet : network inc.pair = some net)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hrr : arv.returnRoute = none)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (htv : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv)
    (hreno : c.settings.algorithm = .Reno)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hno_ent : ¬ advEntered c c2 ack)
    (hncut : ¬ eceCut c sg)
    (honce : ∀ (q : List UInt32) i s0 n,
      let xq := openRx c c.now.val bts arv .process (ce && ecnOn c) q (sampOf c sg.stamps ack tv)
      i < (entries inc.log).length → (entries inc.log)[i]? = some (.sent s0 n) →
      streamSend inc.agreed (proj ((entries inc.log).take i)) s0.seg = true →
      sentOnce inc.agreed (entries inc.log) i s0 →
      (∃ y, occupies s0.seg y = true ∧
        outstanding (sndState inc.agreed (proj (entries inc.log))) y = true ∧
        lt32 y (sndState inc.agreed (proj (entries inc.log) ++ [Event.received xq])).una = true) →
      RttSamplingPossible inc.agreed (entries inc.log ++ [.received xq m]) i
        (entries inc.log).length →
      (∃ k t r, i < k ∧ k < (entries inc.log).length ∧ (entries inc.log)[k]? = some (.rtt t r)) ∨
        ∃ r, rttOf c sg.stamps ack tv = some r) :
    ∀ q (optUrg : Option Nat),
      AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
        (openRx c c.now.val bts arv .process (ce && ecnOn c) q (sampOf c sg.stamps ack tv))
        m (rttOf c sg.stamps ack tv) optUrg
        (some ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩)
        false := by
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hwf := hRows.slot_wf at_ c hslot
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hle, -, -, hedge, -, -, -, -, -, -,
    -, -, -, -, -, hroom, -⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  have hedge' : c.recv.edge.val < seq.LIMIT.val := Nat.lt_of_lt_of_le hedge (Nat.sub_le _ _)
  have hiu : c.send.iss.val < c.send.una.val := by
    have hne := (hRows.syn_una_iss_sync at_ c hslot hft).2
    by_contra hge
    have heq : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by have := env.iss_le_una; omega)
    rcases hne heq with h0 | h0 | h0 | h0 <;> rw [hest] at h0 <;> cases h0
  have hss0 := hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)
  have hestL : established inc.agreed inc.proto = true := by
    unfold established
    rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
  have hopen : OpenAck c.congestion c'.congestion c.send.una.val c.send.max.val :=
    (adv_cc_ack_of_no_eceCut hRows hslot hmatch0 env hseg hrst hsyn hack hgo hrun hest hrfin
      hgeometry hfin hverd hbytes hlift hadv hnf hno_ent hncut).2 hreno
  have hcub : cubicOn (entries inc.log) = false := by
    rw [hmatch0.settings_sync.2.1, hreno]
  have hshift := TcpLayerTopDataGeneralEnvTrace.snd_shift_of_slot hR (Or.inl hest)
    (by rw [hcs_nm]; simp) hmatch0 hiu env.una_le_max
  have hfl : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨view, -, -, -, -, -, -⟩ :=
    go_slice_ack_view_with_retransmit (bufLaw laws) (runsLaw laws)
      env hmatch0 hwf.1 hwf.2.2.2.2.2.2.2.1 hroom hle hedge' hseg hrst hsyn hack hgo hrun hest
      hrfin hgeometry hfin hverd hbytes
  simp only [ackView, Prod.mk.injEq] at view
  obtain ⟨a0, st0, r0, hs0, hl0, ho0, hi0, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sack_len env.state env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hfl
  rw [hgo] at hs0; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hs0)
  rw [hlift] at hl0; obtain rfl := TcpLayerArrive.ok_inj hl0
  have hrng : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn; cases (ho0 (by omega)).1
  obtain ⟨t_st, -⟩ :=
    est_tail_alive_fields (bufLaw laws) (runsLaw laws) env hmatch0 hwf.1
      hwf.2.2.2.2.2.2.2.1 hroom hle hedge' hseg hrst hsyn hack hgo hrun hest
      hrfin hgeometry hfin hverd hbytes
  have hft' : HasFourTuple c'.state := by rw [t_st]; trivial
  have iss2 : c2.send.iss = c.send.iss := (hi0 hrng).2.2.2.2.2.2.2.2.2.1
  have una2 : c2.send.una = (if c.send.una.val < ack.val then ack else c.send.una) :=
    (hi0 hrng).2.2.2.2.2.2.2.2.2.2.1
  have max2 : c2.send.max = c.send.max := (hi0 hrng).2.2.2.2.2.2.2.2.2.2.2.1
  have hc'una : c'.send.una = ack := by rw [view.2.1, una2]; simp [hadv]
  have hc'im : c'.send.iss.val < c'.send.max.val := by
    rw [view.2.1, iss2, max2]; exact Nat.lt_of_lt_of_le hiu env.una_le_max
  have hnew : ∀ q, acksNew inc.agreed inc.proto
      (openRx c c.now.val bts arv .process (ce && ecnOn c) q (sampOf c sg.stamps ack tv)) = true := by
    intro q
    let xq := openRx c c.now.val bts arv .process (ce && ecnOn c) q (sampOf c sg.stamps ack tv)
    have hsndq := TcpLayerTopDataGeneralGoAckSndRow.go_snd_sync (l := l) (nm := slotRecordId at_ c)
      (m := m) (x := xq) (bufLaw laws) (runsLaw laws) env hmatch0 hest hiu hshift hseg hsyn hack
      rfl rfl hgo view.2.1 hft' hc'im
    have hunaq : (sndState inc.agreed (inc.proto ++ [.received xq])).una = UInt32.ofNat ack.val := by
      have h1 := hsndq.2.1
      rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc inc xq m [],
        show proj ([] : List (Entry Msg)) = [] from rfl, List.append_nil, hc'una] at h1
      exact h1
    unfold acksNew
    rw [env.snd_una, hunaq, ← TcpProtoSpec.SerialEquivalence.lt32_eq]
    simp only [TcpProtoSpec.Before.lt32,
      TcpLayerTopDataProcPos.ofNat32_sub_toNat (Nat.le_of_lt hadv)
        (by have := env.flight_le; omega),
      Bool.and_eq_true, decide_eq_true_eq]
    have := env.flight_le
    constructor <;> omega
  obtain ⟨_, hrtt⟩ := open_rtt_inputs (config := config) (key := key)
    hRows hslot hmatch0 env hseg hrst hsyn hack hnet hdst hsrc hgo hlift htv
  have hrb := open_go_records_bundle (now := c.now) (bts := bts) (arv := arv) (m := m) (sg := sg)
    hrel hR hRows hslot (by simp [IsOpenDataState, hest]) hcs_nm hmatch0 hrec hnet hsyn
  exact adv_reaction_ok_open_all (tcpLocalConfigOf config.receive_bytes key) net hmatch0 hft hestL
    hnf hnew hcub hopen
    (fun q optUrg => hrb.smss_cap hestL hrr (ce && ecnOn c) (sampOf c sg.stamps ack tv)
      (rttOf c sg.stamps ack tv) optUrg q)
    hss0.2.1 hss0.2.2.1 env.una_le_max (by have := env.flight_le; omega)
    (fun q optUrg => adv_reaction_rest_open hmatch0 hft hestL
      (by rw [hest]; intro h0; cases h0) hcub hopen hss0.2.1 hss0.2.2.1 env.una_le_max
      (by have := env.flight_le; omega)
      (fun r hr => hrtt bts (ce && ecnOn c) q r hr) (honce q))

/-- **Unconditional `AdvReactionOk` for Reno advancing ACKs outside fast recovery**
(for ECN on or off and any `prev_loss_end`) whenever `(rttOf c sg.stamps ack tv).isSome = true`
or `c.agreed.stamps = .Off ∧ (c.karn.active = false ∨ c.karn.seq.val ≤ ack.val)`. -/
theorem est_adv_reno_reaction_ok_of_karn_or_sample
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool} {ack : U64} {tv : U32}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords (runsLaw laws) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hnet : network inc.pair = some net)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hrr : arv.returnRoute = none)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (htv : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv)
    (hreno : c.settings.algorithm = .Reno)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hno_ent : ¬ advEntered c c2 ack)
    (hncut : ¬ eceCut c sg)
    (hkarn_or_samp : (rttOf c sg.stamps ack tv).isSome = true ∨
      (c.agreed.stamps = .Off ∧ (c.karn.active = false ∨ c.karn.seq.val ≤ ack.val))) :
    ∀ q (optUrg : Option Nat),
      AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
        (openRx c c.now.val bts arv .process (ce && ecnOn c) q (sampOf c sg.stamps ack tv))
        m (rttOf c sg.stamps ack tv) optUrg
        (some ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩)
        false :=
  est_adv_reno_reaction_ok_of_no_eceCut hrel hR hRows hslot hcs_nm hmatch0 hrec env hseg hrst hsyn
    hack hnet hdst hsrc hrr hgo hrun hest hrfin hgeometry hfin hverd hbytes hlift hadv htv hreno hnf
    hno_ent hncut
    (est_adv_honce_of_karn_or_sample hrel hR hslot hcs_nm hmatch0 env hnow hest hadv hkarn_or_samp)

/-- **Unconditional `AdvReactionOk` for Reno full ACKs (`ack = c.send.max`) with Timestamps off**
(for ECN on or off and any `prev_loss_end`): when `ack = c.send.max`, any active Karn marker has
`c.karn.seq.val ≤ c.send.max.val = ack.val` by `RowMatchesInc.karn_sync`. -/
theorem est_adv_reno_reaction_ok_of_full_ack_stamps_off
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool} {ack : U64} {tv : U32}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords (runsLaw laws) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hnet : network inc.pair = some net)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hrr : arv.returnRoute = none)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (htv : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv)
    (hreno : c.settings.algorithm = .Reno)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hno_ent : ¬ advEntered c c2 ack)
    (hncut : ¬ eceCut c sg)
    (hoff : c.agreed.stamps = .Off)
    (hfull : ack = c.send.max) :
    ∀ q (optUrg : Option Nat),
      AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
        (openRx c c.now.val bts arv .process (ce && ecnOn c) q (sampOf c sg.stamps ack tv))
        m (rttOf c sg.stamps ack tv) optUrg
        (some ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩)
        false := by
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hkarn : c.karn.active = false ∨ c.karn.seq.val ≤ ack.val := by
    cases hact : c.karn.active with
    | false => exact Or.inl rfl
    | true =>
      rw [hfull]
      exact Or.inr ((hmatch0.karn_sync hft).1 hact).2.1
  exact est_adv_reno_reaction_ok_of_karn_or_sample hrel hR hRows hslot hcs_nm hmatch0 hrec env
    hnow hseg hrst hsyn hack hnet hdst hsrc hrr hgo hrun hest hrfin (Or.inl hnoKept) hfin hverd hbytes hlift
    hadv htv hreno hnf hno_ent hncut (Or.inr ⟨hoff, hkarn⟩)

open TcpLayerTopDataGeneralGoAdvCongCc (CcAck CubicShape cubicOn_head avoid_tail_zero
  adv_avoid_quiet) in
open TcpLayerTopDataGeneralGoAdvCong (RecordCaClause headEs_noCong headEs_react headEs_quiet3
  congestionNow_head maxSmss_append_le reactionEnd_le_last le_of_round_cases sum_map_le
  sum_filter_le adv_ca_acked adv_repair_acked) in
open TcpLayerTopDataGeneralGoSameAckCong (get_at_arrival get_after_arrival index_split) in
open TcpLayerTopDataGeneralGoReactInputs (RecordRepairClause) in
/-- Every `CcAck` preserves `mss` and `ssthresh`, and either preserves `round_end` or advances
it to `next`. -/
theorem ccAck_frame {alg : congestion.Algorithm} {od nw : congestion.Congestion}
    {una : Nat} {next : U64}
    (h : CcAck alg od nw una next.val) :
    nw.mss = od.mss ∧ nw.ssthresh = od.ssthresh ∧
      (nw.round_end = od.round_end ∨ nw.round_end = next) := by
  rcases h with ⟨heq, -, -, hround⟩ | ⟨_, hshape⟩
  · refine ⟨by rw [heq], by rw [heq], ?_⟩
    rcases hround with ⟨hre, -⟩ | ⟨hre, -⟩
    · exact Or.inl hre
    · exact Or.inr (UScalar.eq_of_val_eq hre)
  · exact ⟨by rw [hshape], by rw [hshape], Or.inl (by rw [hshape])⟩

open TcpLayerTopDataGeneralGoAdvCongCc (adv_avoid_quiet) in
open TcpLayerTopDataGeneralGoAdvCong (RecordCaClause headEs_quiet3 reactionEnd_le_last
  le_of_round_cases sum_map_le) in
open TcpLayerTopDataGeneralGoSameAckCong (get_after_arrival) in
/-- **`RecordCaClause` for CUBIC (`cubicOn (entries inc.log) = true`)** when `round_end` is kept
or moved to `c.send.max` (RFC 9438 / `adv_avoid_quiet`). -/
theorem adv_record_ca_cubic {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {optRtt optUrg : Option Nat} {nw : congestion.Congestion}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hestL : established inc.agreed inc.proto = true)
    (hcub : cubicOn (entries inc.log) = true)
    (hre : nw.round_end = c.congestion.round_end ∨ nw.round_end = c.send.max)
    (hU : (sndState inc.agreed inc.proto).una = UInt32.ofNat c.send.una.val)
    (hN : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat c.send.max.val)
    (hle : c.send.una.val ≤ c.send.max.val)
    (hspan : c.send.max.val - c.send.una.val < 4294967296) :
    RecordCaClause inc.agreed (entries inc.log) x m optRtt optUrg
      ⟨nw.cwnd.val, nw.ssthresh.val, nw.mss.val⟩ := by
  unfold RecordCaClause
  set cv : CongestionVars := ⟨nw.cwnd.val, nw.ssthresh.val, nw.mss.val⟩ with hcv
  intro tr3 i j s n x0 m0 hij hj hgi hgj hre_end hss hy
  set tr := entries inc.log with htr
  have htr3 : tr3 = tr ++ Entry.received x m :: headEs x.t optRtt optUrg := rfl
  have hjL : j = tr.length := by
    rcases Nat.lt_trichotomy j tr.length with h | h | h
    · have := reactionEnd_le_last tr (headEs x.t optRtt optUrg) x m j h
      rw [← htr3, hre_end] at this
      rw [htr3, List.length_append, List.length_cons] at this
      omega
    · exact h
    · exfalso
      rw [htr3] at hgj
      obtain ⟨k, rfl⟩ : ∃ k, j = tr.length + 1 + k := ⟨j - tr.length - 1, by omega⟩
      rw [get_after_arrival] at hgj
      rcases (headEs_quiet3 (M := Msg) x.t optRtt optUrg _ (List.mem_of_getElem? hgj)).1 with
        ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  subst hjL
  have hi : i < tr.length := hij
  have htakeJ : tr3.take tr.length = tr := by rw [htr3]; exact List.take_left' rfl
  have hget : tr[i]? = some (.sent s n) := by
    rw [htr3, List.getElem?_append_left hi] at hgi; exact hgi
  have htakeI : tr3.take i = tr.take i := by
    rw [htr3, List.take_append_of_le_length (Nat.le_of_lt hi)]
  rw [htakeI] at hss
  obtain ⟨y, hocc, hout, -⟩ := hy
  rw [htakeJ] at hout
  obtain ⟨yN, h1, h2, rfl⟩ := TcpLayerTopDataGeneralGoAckSeq.outstanding_nat _ _ _ y hU hN hle
    hspan hout
  obtain ⟨⟨pc, hpc, hpcw, -, -⟩, -, -, -, -, -, -, -, -, -, -, -, avoid, -⟩ :=
    hm.cong_sync hft hestL
  have hA := adv_avoid_quiet c inc nw x m x.t optRtt optUrg pc hpc hpcw (Or.inl hcub) hre avoid
    hi hget hss h1 h2 hocc
  dsimp only at hA
  have hS := le_of_round_cases hA
  rw [List.length_append, List.length_singleton, Nat.add_sub_cancel] at hS
  rw [htr3]
  refine Nat.le_trans (sum_map_le _ _ _ fun k _ => ?_) hS
  generalize congestionNow (((tr ++ Entry.received x m :: headEs x.t optRtt optUrg) ++
    [Entry.congestion x.t cv]).take k) = q
  generalize ((tr ++ Entry.received x m :: headEs x.t optRtt optUrg) ++
    [Entry.congestion x.t cv])[k]? = o
  rcases o with _ | e
  · exact Nat.le_refl _
  · cases e <;> try exact Nat.le_refl _
    rcases q with _ | pc
    · exact Nat.le_refl _
    · dsimp only
      split_ifs with hp hq
      · exact Nat.le_refl _
      · exact absurd ⟨hp.1, Nat.le_of_lt hp.2.1, hp.2.2⟩ hq
      · exact Nat.zero_le _
      · exact Nat.zero_le _

open TcpLayerTopDataGeneralGoAdvCongCc (cubicOn_head avoid_tail_zero) in
open TcpLayerTopDataGeneralGoAdvCong (headEs_quiet3 congestionNow_head maxSmss_append_le
  reactionEnd_le_last le_of_round_cases sum_map_le) in
open TcpLayerTopDataGeneralGoSameAckCong (get_at_arrival get_after_arrival index_split) in
open TcpLayerTopDataGeneralGoReactInputs (RecordRepairClause) in
/-- **`RecordRepairClause` for CUBIC (`cubicOn (entries inc.log) = true`)** when `round_end` is
kept or moved to `c.send.max`. -/
theorem record_repair_cubic {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {optRtt optUrg : Option Nat} {nw : congestion.Congestion}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hestL : established inc.agreed inc.proto = true)
    (hcub : cubicOn (entries inc.log) = true)
    (hre : nw.round_end = c.congestion.round_end ∨ nw.round_end = c.send.max)
    (hU : (sndState inc.agreed inc.proto).una = UInt32.ofNat c.send.una.val)
    (hN : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat c.send.max.val)
    (hle : c.send.una.val ≤ c.send.max.val)
    (hspan : c.send.max.val - c.send.una.val < 4294967296) :
    RecordRepairClause inc.agreed (entries inc.log) x m optRtt optUrg
      ⟨nw.cwnd.val, nw.ssthresh.val, nw.mss.val⟩ := by
  unfold RecordRepairClause
  set cv : CongestionVars := ⟨nw.cwnd.val, nw.ssthresh.val, nw.mss.val⟩ with hcv
  intro tr3 i j s n x0 m0 hi hgi hrep i' hii' hi'j hj hgi' hss x' m' hgj hre_end hy hprem
  set tr := entries inc.log with htr
  set hs : List (Entry Msg) := headEs x.t optRtt optUrg with hhs
  have htr3 : tr3 = tr ++ Entry.received x m :: hs := rfl
  have hjL : j = tr.length := by
    rcases Nat.lt_trichotomy j tr.length with h | h | h
    · have := reactionEnd_le_last tr hs x m j h
      rw [← htr3, hre_end] at this
      rw [htr3, List.length_append, List.length_cons] at this
      omega
    · exact h
    · exfalso
      rw [htr3] at hgj
      obtain ⟨k, rfl⟩ : ∃ k, j = tr.length + 1 + k := ⟨j - tr.length - 1, by omega⟩
      rw [get_after_arrival] at hgj
      rcases (headEs_quiet3 (M := Msg) x.t optRtt optUrg _ (List.mem_of_getElem? hgj)).1 with
        ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  subst hjL
  have hi'L : i' < tr.length := hi'j
  have hiL : i < tr.length := by omega
  have htakeJ : tr3.take tr.length = tr := by rw [htr3]; exact List.take_left' rfl
  have hget' : tr[i']? = some (.sent s n) := by
    rw [htr3, List.getElem?_append_left hi'L] at hgi'; exact hgi'
  have hgetr : tr[i]? = some (.received x0 m0) := by
    rw [htr3, List.getElem?_append_left hiL] at hgi; exact hgi
  have hrep' : repairs inc.agreed (tr.take i) x0 = true := by
    rw [htr3, List.take_append_of_le_length (Nat.le_of_lt hiL)] at hrep; exact hrep
  have hss' : streamSend inc.agreed (proj (tr.take i')) s.seg = true := by
    rw [htr3, List.take_append_of_le_length (Nat.le_of_lt hi'L)] at hss; exact hss
  have hprem' : ∀ k, i < k → k < tr.length → ∀ e', tr[k]? = some e' →
      (match e' with
       | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
       | .congestion _ c' =>
           reactionEnd tr i ≤ k →
           ∀ pc', congestionNow (tr.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
       | _ => True) := by
    intro k hk1 hk2 e' he
    have h := hprem k hk1 (by rw [htr3, List.length_append]; simp; omega) e'
      (by rw [htr3, List.getElem?_append_left hk2]; exact he)
    cases e' <;> try exact h
    intro hre' pc' hpc'
    exact h (by rw [htr3, repairHist_reactionEnd_append _ _ _ (by omega)]; exact hre') pc'
      (by rw [htr3, List.take_append_of_le_length (by omega)]; exact hpc')
  obtain ⟨y, hocc, hout, -⟩ := hy
  rw [htakeJ] at hout
  obtain ⟨yN, h1, h2, rfl⟩ := TcpLayerTopDataGeneralGoAckSeq.outstanding_nat _ _ _ y hU hN hle
    hspan hout
  obtain ⟨⟨pc, hpc, -, -, -⟩, -, -, -, -, -, -, -, -, -, -, -, -, rep⟩ :=
    hm.cong_sync hft hestL
  unfold rowRepairHistory at rep
  dsimp only at rep
  obtain ⟨-, hsum⟩ := rep i x0 m0 hiL hgetr hrep' hprem'
  have old := hsum i' s n hii' hi'L hget' hss' yN h1 h2 hocc
  have hlen0 : (tr ++ Entry.received x m :: hs).length = tr.length + 1 + hs.length := by
    simp only [List.length_append, List.length_cons]; omega
  have hnow0 : congestionNow (tr ++ Entry.received x m :: hs) = some pc := by
    rw [hhs, congestionNow_head]; exact hpc
  have hcub0 : cubicOn (tr ++ Entry.received x m :: hs) = cubicOn tr :=
    cubicOn_head tr x m x.t _ _
  have hA : (nw.round_end.val ≤ yN →
      (((List.range ((tr ++ Entry.received x m :: hs) ++ [Entry.congestion x.t cv]).length).filter
        (fun k => decide (i' < k ∧ k ≤ ((tr ++ Entry.received x m :: hs) ++ [Entry.congestion x.t cv]).length - 1))).map
        fun k =>
          match ((tr ++ Entry.received x m :: hs) ++ [Entry.congestion x.t cv])[k]?,
            congestionNow (((tr ++ Entry.received x m :: hs) ++ [Entry.congestion x.t cv]).take k) with
          | some (Entry.congestion _ c0), some pc =>
            if cubicOn (((tr ++ Entry.received x m :: hs) ++ [Entry.congestion x.t cv]).take k) = false
            then c0.cwnd - pc.cwnd else 0
          | _, _ => 0).sum = 0) ∧
    (yN < nw.round_end.val →
      (((List.range ((tr ++ Entry.received x m :: hs) ++ [Entry.congestion x.t cv]).length).filter
        (fun k => decide (i' < k ∧ k ≤ ((tr ++ Entry.received x m :: hs) ++ [Entry.congestion x.t cv]).length - 1))).map
        fun k =>
          match ((tr ++ Entry.received x m :: hs) ++ [Entry.congestion x.t cv])[k]?,
            congestionNow (((tr ++ Entry.received x m :: hs) ++ [Entry.congestion x.t cv]).take k) with
          | some (Entry.congestion _ c0), some pc =>
            if cubicOn (((tr ++ Entry.received x m :: hs) ++ [Entry.congestion x.t cv]).take k) = false
            then c0.cwnd - pc.cwnd else 0
          | _, _ => 0).sum ≤
        maxSmssInRange ((tr ++ Entry.received x m :: hs) ++ [Entry.congestion x.t cv]) i'
          (((tr ++ Entry.received x m :: hs) ++ [Entry.congestion x.t cv]).length - 1)) := by
    refine avoid_tail_zero tr.length (tr ++ Entry.received x m :: hs).length _ i' yN
      c.congestion.round_end.val nw.round_end.val _ _ _ _ (by simp; omega) hi'L
      (by rw [hlen0]; omega) (fun k hk => ?_) (fun k hk1 hk2 => ?_) old
      (maxSmss_append_le tr (Entry.received x m :: hs ++ [Entry.congestion x.t cv]) i' |>.trans
        (by rw [List.append_assoc])) ?_
      (hre.imp (congrArg UScalar.val) (fun h => by rw [h]; exact h2))
    · rw [List.append_assoc, List.getElem?_append_left hk,
        List.take_append_of_le_length (Nat.le_of_lt hk)]; rfl
    · rw [List.getElem?_append_left hk2]
      rcases index_split hk1 with rfl | ⟨j0, rfl⟩
      · rw [get_at_arrival]
      · rw [get_after_arrival]
        rw [hlen0] at hk2
        have hj0 : j0 < hs.length := by omega
        obtain ⟨e, he⟩ : ∃ e, hs[j0]? = some e := ⟨hs[j0], List.getElem?_eq_getElem hj0⟩
        rw [he]
        rcases (headEs_quiet3 (M := Msg) x.t optRtt optUrg _ (List.mem_of_getElem? he)).1 with
          ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, h⟩
        · rfl
        · rfl
        · exact absurd h ((headEs_quiet3 (M := Msg) x.t optRtt optUrg _
            (List.mem_of_getElem? he)).2 _ _)
    · have hgetL : ((tr ++ Entry.received x m :: hs) ++ [Entry.congestion x.t cv])[
          (tr ++ Entry.received x m :: hs).length]? = some (Entry.congestion x.t cv) := by
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
      have htakeL : ((tr ++ Entry.received x m :: hs) ++ [Entry.congestion x.t cv]).take
          (tr ++ Entry.received x m :: hs).length = tr ++ Entry.received x m :: hs :=
        List.take_left' rfl
      simp only [hgetL, htakeL, hnow0, hcub0, hcub, Bool.true_eq_false, ↓reduceIte]
  have hS := le_of_round_cases hA
  rw [List.length_append, List.length_singleton, Nat.add_sub_cancel] at hS
  rw [htr3]
  refine Nat.le_trans (sum_map_le _ _ _ fun k _ => ?_) hS
  generalize congestionNow (((tr ++ Entry.received x m :: hs) ++
    [Entry.congestion x.t cv]).take k) = q
  generalize ((tr ++ Entry.received x m :: hs) ++
    [Entry.congestion x.t cv])[k]? = o
  rcases o with _ | e
  · exact Nat.le_refl _
  · cases e <;> try exact Nat.le_refl _
    rcases q with _ | pc <;> exact Nat.le_refl _

open TcpLayerTopDataGeneralGoAdvCong (headEs_noCong headEs_react congestionNow_head) in
/-- **`CongestionRecordOk` for CUBIC advancing ACKs outside fast recovery**:
by `TcpLayerTopDataProcTail.congestionStepOk_of_open_ack` and
`TcpLayerTopTimersIdleRestart.cubicCaBounds_ge_of_open_ack_tail` (which proves
`c.congestion.cwnd.val ≤ (cubicCaBounds inc.agreed tr3).1` unconditionally), holds
unconditionally whenever `nw.cwnd.val ≤ c.congestion.cwnd.val` (no cwnd growth) or
`c.congestion.cwnd.val ≤ c.congestion.ssthresh.val ∧ nw.cwnd.val ≤ c.congestion.cwnd.val + c.congestion.mss.val`
(slow start), and in general reduces to `hcw_bound`. -/
theorem adv_cubic_record {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    (lcfg : LocalConfig) (net : Network)
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {optRtt optUrg : Option Nat} {nw : congestion.Congestion}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hestL : established inc.agreed inc.proto = true)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hnew : acksNew inc.agreed inc.proto x = true)
    (hcub : cubicOn (entries inc.log) = true)
    (hms : nw.mss = c.congestion.mss)
    (hss : nw.ssthresh = c.congestion.ssthresh)
    (hcap : c.congestion.mss.val ≤ smssCap lcfg net inc.agreed
      (entries inc.log ++ Entry.received x m :: headEs x.t optRtt optUrg))
    (hcw_bound : c.congestion.cwnd.val < nw.cwnd.val →
      nw.cwnd.val ≤ c.congestion.cwnd.val + c.congestion.mss.val ∧
      (c.congestion.ssthresh.val < c.congestion.cwnd.val →
        nw.cwnd.val ≤ (cubicCaBounds inc.agreed
          (entries inc.log ++ Entry.received x m :: headEs x.t optRtt optUrg)).1)) :
    let cv : CongestionVars := ⟨nw.cwnd.val, nw.ssthresh.val, nw.mss.val⟩
    let tr3 := entries inc.log ++ Entry.received x m :: headEs x.t optRtt optUrg
    CongestionRecordOk lcfg net inc.agreed tr3 cv ∧
      inRecovery inc.agreed (entries inc.log) = false ∧
      (lossEpisode inc.agreed (entries inc.log)).1 = none := by
  intro cv tr3
  obtain ⟨⟨pc, hpc, hpcw, hpss, hpsm⟩, o2, o3, -, -, o6, -⟩ := hm.cong_sync hft hestL
  have hnot : ¬ (inRecovery inc.agreed (entries inc.log) = true ∨
      (lossEpisode inc.agreed (entries inc.log)).1.isSome = true) := fun h => hnf (o6.mpr h)
  have hrec : inRecovery inc.agreed (entries inc.log) = false := by
    cases h : inRecovery inc.agreed (entries inc.log)
    · rfl
    · exact absurd (Or.inl h) hnot
  have hep : (lossEpisode inc.agreed (entries inc.log)).1 = none := by
    cases h : (lossEpisode inc.agreed (entries inc.log)).1
    · rfl
    · exact absurd (Or.inr (by rw [h]; rfl)) hnot
  have hnow : congestionNow tr3 = some pc := by
    show congestionNow (entries inc.log ++ Entry.received x m :: headEs x.t optRtt optUrg) = some pc
    rw [congestionNow_head]
    exact hpc
  have hstep : CongestionStepOk inc.agreed tr3 (some pc) cv := by
    refine TcpLayerTopDataProcTail.congestionStepOk_of_open_ack
      (headEs_react x.t optRtt optUrg) (headEs_noCong x.t optRtt optUrg)
      hnew hep hrec ?_ ?_ ?_
    · show nw.ssthresh.val ≤ pc.ssthresh
      rw [hpss, hss]
    · show nw.cwnd.val ≤ pc.cwnd + nw.mss.val
      rw [hpcw, hms]
      by_cases hlt : c.congestion.cwnd.val < nw.cwnd.val
      · exact (hcw_bound hlt).1
      · omega
    · intro _ hss_lt
      show nw.cwnd.val ≤ (cubicCaBounds inc.agreed tr3).1
      by_cases hlt : c.congestion.cwnd.val < nw.cwnd.val
      · exact (hcw_bound hlt).2 (by rw [hpss, hpcw] at hss_lt; exact hss_lt)
      · have hge : pc.cwnd ≤ (cubicCaBounds inc.agreed tr3).1 := by
          have hlt_trig := TcpLayerTopDataProcTail.lastTrigger_append_head_react
            (entries inc.log) (.received x m) (headEs x.t optRtt optUrg) rfl
            (headEs_react x.t optRtt optUrg)
          have hdrop : (tr3.drop ((entries inc.log).length + 1)).any Entry.isCongestion = false := by
            show ((entries inc.log ++ Entry.received x m :: headEs x.t optRtt optUrg).drop
              ((entries inc.log).length + 1)).any Entry.isCongestion = false
            rw [TcpLayerTopDataProcTail.drop_append_head_react]
            exact headEs_noCong x.t optRtt optUrg
          have htake : tr3.take (entries inc.log).length = entries inc.log :=
            TcpLayerTopDataProcTail.take_append_head_react _ _ _
          exact TcpLayerTopTimersIdleRestart.cubicCaBounds_ge_of_open_ack_tail inc.agreed tr3
            hlt_trig hdrop (by rw [htake]; exact hcub) (by rw [htake]; exact hnew)
            (by rw [htake]; exact hrec) (by rw [htake]; exact hep)
            (by rw [htake]; exact hpc) hss_lt
        rw [hpcw] at hge
        omega
  refine ⟨⟨by rw [hnow]; exact hstep, by show nw.mss.val ≤ _; rw [hms]; exact hcap, ?_⟩, hrec, hep⟩
  intro pc1 hpc1
  rw [hnow] at hpc1
  obtain rfl := Option.some.inj hpc1
  left
  show nw.mss.val ≤ pc.smss
  rw [hms, hpsm]

open TcpLayerTopDataGeneralGoAdvCongCc (cubicOn_head) in
open TcpLayerTopDataGeneralGoAdvCong (adv_ca_acked adv_repair_acked) in
/-- **`AdvReactionOk` for CUBIC advancing ACKs outside fast recovery** (`c.settings.algorithm = .Cubic`,
`c.congestion.recovery ≠ .Fast`, `¬ advEntered c c2 ack`, `¬ eceCut c sg`):
all clauses except `honce` and `hcw_bound` (when `c.congestion.cwnd.val < c'.congestion.cwnd.val`)
are discharged unconditionally. -/
theorem est_adv_cubic_reaction_ok_of_no_eceCut
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool} {ack : U64} {tv : U32}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords (runsLaw laws) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hnet : network inc.pair = some net)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hrr : arv.returnRoute = none)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (htv : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv)
    (hcub_alg : c.settings.algorithm = .Cubic)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hno_ent : ¬ advEntered c c2 ack)
    (hncut : ¬ eceCut c sg)
    (hcw_bound : ∀ q (optUrg : Option Nat),
      c.congestion.cwnd.val < c'.congestion.cwnd.val →
      c'.congestion.cwnd.val ≤ c.congestion.cwnd.val + c.congestion.mss.val ∧
      (c.congestion.ssthresh.val < c.congestion.cwnd.val →
        c'.congestion.cwnd.val ≤ (cubicCaBounds inc.agreed
          (entries inc.log ++
            Entry.received (openRx c c.now.val bts arv .process (ce && ecnOn c) q
              (sampOf c sg.stamps ack tv)) m ::
            headEs c.now.val (rttOf c sg.stamps ack tv) optUrg)).1))
    (honce : ∀ (q : List UInt32) i s0 n,
      let xq := openRx c c.now.val bts arv .process (ce && ecnOn c) q (sampOf c sg.stamps ack tv)
      i < (entries inc.log).length → (entries inc.log)[i]? = some (.sent s0 n) →
      streamSend inc.agreed (proj ((entries inc.log).take i)) s0.seg = true →
      sentOnce inc.agreed (entries inc.log) i s0 →
      (∃ y, occupies s0.seg y = true ∧
        outstanding (sndState inc.agreed (proj (entries inc.log))) y = true ∧
        lt32 y (sndState inc.agreed (proj (entries inc.log) ++ [Event.received xq])).una = true) →
      RttSamplingPossible inc.agreed (entries inc.log ++ [.received xq m]) i
        (entries inc.log).length →
      (∃ k t r, i < k ∧ k < (entries inc.log).length ∧ (entries inc.log)[k]? = some (.rtt t r)) ∨
        ∃ r, rttOf c sg.stamps ack tv = some r) :
    ∀ q (optUrg : Option Nat),
      AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
        (openRx c c.now.val bts arv .process (ce && ecnOn c) q (sampOf c sg.stamps ack tv))
        m (rttOf c sg.stamps ack tv) optUrg
        (some ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩)
        false := by
  intro q optUrg
  let xq := openRx c c.now.val bts arv .process (ce && ecnOn c) q (sampOf c sg.stamps ack tv)
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hwf := hRows.slot_wf at_ c hslot
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hle, -, -, hedge, -, -, -, -, -, -,
    -, -, -, -, -, hroom, -⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  have hedge' : c.recv.edge.val < seq.LIMIT.val := Nat.lt_of_lt_of_le hedge (Nat.sub_le _ _)
  have hiu : c.send.iss.val < c.send.una.val := by
    have hne := (hRows.syn_una_iss_sync at_ c hslot hft).2
    by_contra hge
    have heq : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by have := env.iss_le_una; omega)
    rcases hne heq with h0 | h0 | h0 | h0 <;> rw [hest] at h0 <;> cases h0
  have hss0 := hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)
  have hestL : established inc.agreed inc.proto = true := by
    unfold established
    rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
  have hcc := (adv_cc_ack_of_no_eceCut hRows hslot hmatch0 env hseg hrst hsyn hack hgo hrun hest
    hrfin hgeometry hfin hverd hbytes hlift hadv hnf hno_ent hncut).1
  obtain ⟨hms, hss, hre⟩ := ccAck_frame hcc
  have hcub : cubicOn (entries inc.log) = true := by
    have h := hmatch0.settings_sync.2.1
    rw [hcub_alg] at h
    exact h
  have hshift := TcpLayerTopDataGeneralEnvTrace.snd_shift_of_slot hR (Or.inl hest)
    (by rw [hcs_nm]; simp) hmatch0 hiu env.una_le_max
  have hfl : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨view, -, -, -, -, -, -⟩ :=
    go_slice_ack_view_with_retransmit (bufLaw laws) (runsLaw laws)
      env hmatch0 hwf.1 hwf.2.2.2.2.2.2.2.1 hroom hle hedge' hseg hrst hsyn hack hgo hrun hest
      hrfin hgeometry hfin hverd hbytes
  simp only [ackView, Prod.mk.injEq] at view
  obtain ⟨a0, st0, r0, hs0, hl0, ho0, hi0, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sack_len env.state env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hfl
  rw [hgo] at hs0; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hs0)
  rw [hlift] at hl0; obtain rfl := TcpLayerArrive.ok_inj hl0
  have hrng : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn; cases (ho0 (by omega)).1
  obtain ⟨t_st, -⟩ :=
    est_tail_alive_fields (bufLaw laws) (runsLaw laws) env hmatch0 hwf.1
      hwf.2.2.2.2.2.2.2.1 hroom hle hedge' hseg hrst hsyn hack hgo hrun hest
      hrfin hgeometry hfin hverd hbytes
  have hft' : HasFourTuple c'.state := by rw [t_st]; trivial
  have iss2 : c2.send.iss = c.send.iss := (hi0 hrng).2.2.2.2.2.2.2.2.2.1
  have una2 : c2.send.una = (if c.send.una.val < ack.val then ack else c.send.una) :=
    (hi0 hrng).2.2.2.2.2.2.2.2.2.2.1
  have max2 : c2.send.max = c.send.max := (hi0 hrng).2.2.2.2.2.2.2.2.2.2.2.1
  have hc'una : c'.send.una = ack := by rw [view.2.1, una2]; simp [hadv]
  have hc'im : c'.send.iss.val < c'.send.max.val := by
    rw [view.2.1, iss2, max2]; exact Nat.lt_of_lt_of_le hiu env.una_le_max
  have hnew : acksNew inc.agreed inc.proto xq = true := by
    have hsndq := TcpLayerTopDataGeneralGoAckSndRow.go_snd_sync (l := l) (nm := slotRecordId at_ c)
      (m := m) (x := xq) (bufLaw laws) (runsLaw laws) env hmatch0 hest hiu hshift hseg hsyn hack
      rfl rfl hgo view.2.1 hft' hc'im
    have hunaq : (sndState inc.agreed (inc.proto ++ [.received xq])).una = UInt32.ofNat ack.val := by
      have h1 := hsndq.2.1
      rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc inc xq m [],
        show proj ([] : List (Entry Msg)) = [] from rfl, List.append_nil, hc'una] at h1
      exact h1
    unfold acksNew
    rw [env.snd_una, hunaq, ← TcpProtoSpec.SerialEquivalence.lt32_eq]
    simp only [TcpProtoSpec.Before.lt32,
      TcpLayerTopDataProcPos.ofNat32_sub_toNat (Nat.le_of_lt hadv)
        (by have := env.flight_le; omega),
      Bool.and_eq_true, decide_eq_true_eq]
    have := env.flight_le
    constructor <;> omega
  obtain ⟨_, hrtt⟩ := open_rtt_inputs (config := config) (key := key)
    hRows hslot hmatch0 env hseg hrst hsyn hack hnet hdst hsrc hgo hlift htv
  have hrb := open_go_records_bundle (now := c.now) (bts := bts) (arv := arv) (m := m) (sg := sg)
    hrel hR hRows hslot (by simp [IsOpenDataState, hest]) hcs_nm hmatch0 hrec hnet hsyn
  have hcap := hrb.smss_cap hestL hrr (ce && ecnOn c) (sampOf c sg.stamps ack tv)
    (rttOf c sg.stamps ack tv) optUrg q
  have hspan : c.send.max.val - c.send.una.val < 4294967296 := by have := env.flight_le; omega
  obtain ⟨record, -, hep⟩ := adv_cubic_record (m := m) (optRtt := rttOf c sg.stamps ack tv)
    (optUrg := optUrg) (nw := c'.congestion) (x := xq)
    (tcpLocalConfigOf config.receive_bytes key) net hmatch0 hft hestL hnf hnew hcub hms hss hcap
    (hcw_bound q optUrg)
  refine ⟨adv_ca_acked hmatch0 hft hestL hss0.2.1 hss0.2.2.1 env.una_le_max hspan,
    adv_repair_acked hmatch0 hft hestL hss0.2.1 hss0.2.2.1 env.una_le_max hspan,
    fun r hr => hrtt bts (ce && ecnOn c) q r hr,
    fun cv hc => ?_, fun h => absurd h (by simp), fun h => ?_, honce q⟩
  · obtain rfl := (Option.some.inj hc).symm
    refine ⟨record,
      adv_record_ca_cubic (x := xq) (m := m) (optRtt := rttOf c sg.stamps ack tv)
        (optUrg := optUrg) (nw := c'.congestion) hmatch0 hft hestL hcub hre hss0.2.1 hss0.2.2.1
        env.una_le_max hspan,
      fun _ _ _ _ _ _ _ hcub_false => ?_,
      record_repair_cubic (x := xq) (m := m) (optRtt := rttOf c sg.stamps ack tv)
        (optUrg := optUrg) (nw := c'.congestion) hmatch0 hft hestL hcub hre hss0.2.1 hss0.2.2.1
        env.una_le_max hspan⟩
    exfalso
    have hcub3 : cubicOn (entries inc.log ++ Entry.received xq m ::
        headEs xq.t (rttOf c sg.stamps ack tv) optUrg) = cubicOn (entries inc.log) :=
      cubicOn_head (entries inc.log) xq m xq.t _ _
    change cubicOn (entries inc.log ++ Entry.received xq m ::
        headEs xq.t (rttOf c sg.stamps ack tv) optUrg) = false at hcub_false
    rw [hcub3, hcub] at hcub_false
    cases hcub_false
  · unfold repairs at h
    rw [hep] at h
    cases h

/-- **`AdvReactionOk` for CUBIC advancing ACKs outside fast recovery** when
`(rttOf c sg.stamps ack tv).isSome = true ∨ (c.agreed.stamps = .Off ∧ (c.karn.active = false ∨ c.karn.seq.val ≤ ack.val))`
and either `c'.congestion.cwnd.val ≤ c.congestion.cwnd.val` (no cwnd growth) or
`c.congestion.cwnd.val ≤ c.congestion.ssthresh.val ∧ c'.congestion.cwnd.val ≤ c.congestion.cwnd.val + c.congestion.mss.val`
(slow start). -/
theorem est_adv_cubic_reaction_ok_of_slow_start_or_no_grow
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool} {ack : U64} {tv : U32}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords (runsLaw laws) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hnet : network inc.pair = some net)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hrr : arv.returnRoute = none)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (htv : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv)
    (hcub_alg : c.settings.algorithm = .Cubic)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hno_ent : ¬ advEntered c c2 ack)
    (hncut : ¬ eceCut c sg)
    (hcw : c'.congestion.cwnd.val ≤ c.congestion.cwnd.val ∨
      (c.congestion.cwnd.val ≤ c.congestion.ssthresh.val ∧
        c'.congestion.cwnd.val ≤ c.congestion.cwnd.val + c.congestion.mss.val))
    (hkarn_or_samp : (rttOf c sg.stamps ack tv).isSome = true ∨
      (c.agreed.stamps = .Off ∧ (c.karn.active = false ∨ c.karn.seq.val ≤ ack.val))) :
    ∀ q (optUrg : Option Nat),
      AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
        (openRx c c.now.val bts arv .process (ce && ecnOn c) q (sampOf c sg.stamps ack tv))
        m (rttOf c sg.stamps ack tv) optUrg
        (some ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩)
        false := by
  refine est_adv_cubic_reaction_ok_of_no_eceCut hrel hR hRows hslot hcs_nm hmatch0 hrec env hseg
    hrst hsyn hack hnet hdst hsrc hrr hgo hrun hest hrfin hgeometry hfin hverd hbytes hlift hadv htv
    hcub_alg hnf hno_ent hncut (fun _ _ hlt => ?_)
    (est_adv_honce_of_karn_or_sample hrel hR hslot hcs_nm hmatch0 env hnow hest hadv hkarn_or_samp)
  rcases hcw with hle | ⟨hss_le, hgrow⟩
  · omega
  · exact ⟨hgrow, fun hss_lt => by omega⟩

/-- **Unified `AdvReactionOk` producer for either controller (Reno unconditionally, CUBIC under
no growth or slow start)** outside fast recovery. -/
theorem est_adv_cc_reaction_ok_of_karn_or_sample
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool} {ack : U64} {tv : U32}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords (runsLaw laws) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hnet : network inc.pair = some net)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hrr : arv.returnRoute = none)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (htv : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hno_ent : ¬ advEntered c c2 ack)
    (hncut : ¬ eceCut c sg)
    (hkarn_or_samp : (rttOf c sg.stamps ack tv).isSome = true ∨
      (c.agreed.stamps = .Off ∧ (c.karn.active = false ∨ c.karn.seq.val ≤ ack.val)))
    (hcc_cond : c.settings.algorithm = .Reno ∨
      (c.settings.algorithm = .Cubic ∧
        (c'.congestion.cwnd.val ≤ c.congestion.cwnd.val ∨
          (c.congestion.cwnd.val ≤ c.congestion.ssthresh.val ∧
            c'.congestion.cwnd.val ≤ c.congestion.cwnd.val + c.congestion.mss.val)))) :
    ∀ q (optUrg : Option Nat),
      AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
        (openRx c c.now.val bts arv .process (ce && ecnOn c) q (sampOf c sg.stamps ack tv))
        m (rttOf c sg.stamps ack tv) optUrg
        (some ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩)
        false := by
  rcases hcc_cond with hreno | ⟨hcub_alg, hcw⟩
  · exact est_adv_reno_reaction_ok_of_karn_or_sample hrel hR hRows hslot hcs_nm hmatch0 hrec env
      hnow hseg hrst hsyn hack hnet hdst hsrc hrr hgo hrun hest hrfin hgeometry hfin hverd hbytes
      hlift hadv htv hreno hnf hno_ent hncut hkarn_or_samp
  · exact est_adv_cubic_reaction_ok_of_slow_start_or_no_grow hrel hR hRows hslot hcs_nm hmatch0
      hrec env hnow hseg hrst hsyn hack hnet hdst hsrc hrr hgo hrun hest hrfin hgeometry hfin hverd
      hbytes hlift hadv htv hcub_alg hnf hno_ent hncut hcw hkarn_or_samp

open TcpLayerArrive (bind_ok_inv ok_inj) in
/-- On an `Established` same-ACK `.Go` step without `eceCut`, without `SameAckFirst`,
keeping recovery (`c2.congestion.recovery = c.congestion.recovery`), and outside fast
recovery (`c.congestion.recovery ≠ .Fast`), `arrive_ack_with` leaves both `cwnd` and
`ssthresh` unchanged (`c2.congestion.cwnd = c.congestion.cwnd` and
`c2.congestion.ssthresh = c.congestion.ssthresh`). -/
theorem same_ack_no_eceCut_not_fast_cong_eq {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.send.una.val c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val)
    (hwf : TcpLayerTopInv.CongestionWf c.congestion c.cc.cubic)
    (hest : c.state = .Established)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una seg.ack = ok c.send.una)
    (hncut : ¬ eceCut c seg)
    (hquiet : ¬ SameAckFirst c seg)
    (hkept : c2.congestion.recovery = c.congestion.recovery)
    (hnf : c.congestion.recovery ≠ .Fast) :
    c2.congestion.cwnd = c.congestion.cwnd ∧ c2.congestion.ssthresh = c.congestion.ssthresh := by
  have hest' : c.incarnation.state = .Established := hest
  unfold arrive.Conn.arrive_ack_with at hgo
  rw [hlift, bind_ok] at hgo
  obtain ⟨low, -, hgo⟩ := bind_ok_inv hgo
  split at hgo
  · cases (Prod.mk.inj (ok_inj hgo)).1
  rw [hest'] at hgo
  simp only [bind_ok, uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    Bool.false_or, lt_self_iff_false, decide_false, Bool.and_false] at hgo
  have hc : ({ c with incarnation.state := conn.State.Established } : conn.Conn B E) = c := by
    rw [← hest']
  rw [hc] at hgo
  unfold arrive.Conn.accept_ack at hgo
  obtain ⟨i, -, hgo⟩ := bind_ok_inv hgo
  obtain ⟨offered, -, hgo⟩ := bind_ok_inv hgo
  obtain ⟨mw, -, hgo⟩ := bind_ok_inv hgo
  rw [hest'] at hgo
  simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hgo
  obtain ⟨⟨s1, b1⟩, hs1, hgo⟩ := bind_ok_inv hgo
  have hs1e : s1 = c.agreed.sack := by
    cases hk : c.agreed.sack <;> rw [hk] at hs1 <;> exact (Prod.mk.inj (ok_inj hs1)).1.symm
  subst hs1e
  obtain ⟨⟨self1, newSack⟩, h1, hgo⟩ := bind_ok_inv hgo
  simp only [uncurry_apply_pair] at hgo
  have hself1 : self1.ecn = c.ecn ∧ self1.congestion = c.congestion ∧
      self1.send.una = c.send.una ∧ self1.send.max = c.send.max ∧
      self1.agreed.ecn = c.agreed.ecn ∧ self1.state = .Established ∧
      self1.has_rx_ack_window = c.has_rx_ack_window ∧
      self1.last_rx_ack_window = c.last_rx_ack_window := by
    split at h1
    · obtain ⟨⟨learned, row1⟩, hing, h1⟩ := bind_ok_inv h1
      obtain ⟨l1, sk, segs, mask, hrun, -⟩ :=
        TcpLayerTopCloseArriveAckSpec.ingest_sack_blocks_total_spec iR iM eR eM lwE
          ({ c with
              incarnation.state := conn.State.Established,
              incarnation.agreed := { c.agreed with sack := c.agreed.sack },
              incarnation.send := { c.send with max_window := mw } } : conn.Conn B E)
          sack sack_len _ hsacked hlim
      rw [hrun] at hing
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hing)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h1)
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h1)
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨⟨e, b2⟩, he, hgo⟩ := bind_ok_inv hgo
  have hee : e = self1.agreed.ecn ∧ (b2 = true ↔ self1.agreed.ecn = .On) := by
    cases hk : self1.agreed.ecn <;> rw [hk] at he <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj he) <;> simp
  obtain ⟨hee1, hee2⟩ := hee
  subst hee1
  have hs1eta : ({ self1 with incarnation.agreed := { self1.agreed with ecn := self1.agreed.ecn } } :
      conn.Conn B E) = self1 := rfl
  obtain ⟨b3, hb3, hgo⟩ := bind_ok_inv hgo
  rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at hb3
  have hb3e := (ok_inj hb3).symm
  subst hb3e
  have hece : eceBlock c seg = (b2 && ((seg.flags &&& arrive.ECE) != 0#u8)) := by
    unfold eceBlock
    congr 1
    cases hk : b2
    · cases hc' : c.agreed.ecn
      · simp [ecnOn, hc']
      · exfalso
        have := hee2.mpr (by rw [hself1.2.2.2.2.1, hc'])
        rw [hk] at this; cases this
    · have := hee2.mp hk
      rw [hself1.2.2.2.2.1] at this
      simp [ecnOn, this]
  obtain ⟨self2, h2, hgo⟩ := bind_ok_inv hgo
  rw [hs1eta] at h2
  have hs2eq : self1 = self2 := by
    split at h2
    · rename_i hb
      have hbc : eceBlock c seg = true := hece.trans hb
      have hg : eceGuard c := by
        by_contra hng; exact hncut ⟨hbc, hng⟩
      have hg1 : self1.incarnation.send.una.val < self1.incarnation.ecn.reduced_until.val ∨
          self1.incarnation.send.max.val ≤ self1.incarnation.ecn.reduced_until.val := by
        change self1.send.una.val < self1.ecn.reduced_until.val ∨
          self1.send.max.val ≤ self1.ecn.reduced_until.val
        rw [hself1.2.2.1, hself1.2.2.2.1, hself1.1]; exact hg
      exact ((TcpLayerSackEcn.handle_ece_rfc iR iM eR eM self1 self2 h2).1 hg1).symm
    · exact ok_inj h2
  subst hs2eq
  obtain ⟨e1ecn, e1cong, e1una, e1max, _, e1st, e1has, e1last⟩ := hself1
  obtain ⟨self3, h3, hgo⟩ := bind_ok_inv hgo
  have hnoadv : ((self1.send.una < c.send.una) && (c.send.una <= self1.send.max)) = false := by
    rw [e1una]; simp
  rw [hnoadv] at h3
  simp only [Bool.false_eq_true, ↓reduceIte, TcpLayerTopCloseArriveSpec.arrive_has_spec,
    bind_ok] at h3
  have hmss1 : self1.congestion.mss.val ≤ 65535 := by rw [e1cong]; exact hwf.1
  have h3facts : self3.state = .Established ∧
      self3.congestion.cwnd = c.congestion.cwnd ∧
      self3.congestion.ssthresh = c.congestion.ssthresh ∧
      self3.congestion.recovery = c.congestion.recovery ∧
      self3.congestion.mss = c.congestion.mss := by
    split at h3
    · rename_i hd
      have hst3 : self3.state = .Established :=
        (TcpLayerArrive.duplicate_frame iR iM eR eM _ _ _ _ _ h3).2.1.trans e1st
      have hdv := hd
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hdv
      have htxt : seg.text = 0#usize := hdv.1.1.2
      have hfl : c.send.una.val < c.send.max.val := by
        have := hdv.2; rw [e1max, e1una] at this; exact this
      obtain ⟨hw_moved, hw_same⟩ := TcpLayerTopDataGeneralGoReactCong.duplicate_quiet hmss1 h3
      by_cases hw : self1.has_rx_ack_window = true ∧ self1.last_rx_ack_window = seg.window
      · have hng : ¬ TcpLayerTopCloseArriveCcSpec.DupFirstGuard self1.congestion self1.send.una := by
          intro hg
          apply hquiet
          refine ⟨htxt, hfl, e1has.symm.trans hw.1, e1last.symm.trans hw.2, ?_⟩
          unfold TcpLayerTopCloseArriveCcSpec.DupFirstGuard at hg
          rw [e1cong, e1una] at hg; exact hg
        obtain ⟨hq, -, -⟩ := hw_same hw.1 hw.2 hng
        have hcw : self3.congestion.cwnd = c.congestion.cwnd := by
          rw [hq.2.2.2 (by rw [e1cong]; exact hnf), e1cong]
        have hss : self3.congestion.ssthresh = c.congestion.ssthresh := by
          rw [(congrArg congestion.Congestion.ssthresh hq.1), e1cong]
        have hrec : self3.congestion.recovery = c.congestion.recovery := by
          rw [(congrArg congestion.Congestion.recovery hq.1), e1cong]
        have hms : self3.congestion.mss = c.congestion.mss := by
          rw [(congrArg congestion.Congestion.mss hq.1), e1cong]
        exact ⟨hst3, hcw, hss, hrec, hms⟩
      · have hmoved : self1.has_rx_ack_window = false ∨ self1.last_rx_ack_window ≠ seg.window := by
          cases hh : self1.has_rx_ack_window
          · exact Or.inl rfl
          · exact Or.inr (fun hl => hw ⟨hh, hl⟩)
        have heq3 : self3 = self1 := (hw_moved hmoved).1 (by rw [e1cong]; exact hnf)
        rw [heq3, e1cong]
        exact ⟨e1st, rfl, rfl, rfl, rfl⟩
    · have heq3 : self3 = self1 := (ok_inj h3).symm
      rw [heq3, e1cong]
      exact ⟨e1st, rfl, rfl, rfl, rfl⟩
  obtain ⟨hst3, hcw3, hss3, hrec3, hms3⟩ := h3facts
  have hmss3 : self3.congestion.mss.val ≤ 65535 := by rw [hms3]; exact hwf.1
  obtain ⟨self4, h4, hgo⟩ := bind_ok_inv hgo
  have hentry : self4.state = self3.state ∧
      (self4 = self3 ∨ TcpLayerTopDataGeneralGoReactCong.SackEntryCong (eR := eR) (eM := eM)
        self3 self3.sacked self4.congestion) := by
    have keep (h : self4 = self3) : self4.state = self3.state ∧
        (self4 = self3 ∨ TcpLayerTopDataGeneralGoReactCong.SackEntryCong (eR := eR) (eM := eM)
          self3 self3.sacked self4.congestion) := by
      subst h; exact ⟨rfl, Or.inl rfl⟩
    split at h4
    · split at h4
      · split at h4
        · obtain ⟨-, -, -, kstate, kout⟩ :=
            TcpLayerTopDataGeneralGoReactCong.enter_sack_recovery_cong hmss3 h4
          exact ⟨kstate, kout⟩
        · exact keep (ok_inj h4).symm
      · exact keep (ok_inj h4).symm
    · exact keep (ok_inj h4).symm
  have hrest : c2.congestion = self4.congestion := by
    obtain ⟨self5, h5, hgo⟩ := bind_ok_inv hgo
    have s5 : self5.state = .Established := by
      split at h5
      · obtain ⟨_, _, h5⟩ := bind_ok_inv h5
        exact (TcpLayerArrive.take_window_frame iR iM eR eM _ _ _ _ _ _ h5).2.1.trans
          (hentry.1.trans hst3)
      · rw [← ok_inj h5, ← hst3, ← hentry.1]
    have e5 : self5.congestion = self4.congestion := by
      split at h5
      · obtain ⟨_, _, h5⟩ := bind_ok_inv h5
        exact (TcpLayerTopDataGeneralGoReactCong.take_window_cong h5).1
      · rw [← ok_inj h5]
    obtain ⟨self6, h6, hgo⟩ := bind_ok_inv hgo
    have e6 : self6.congestion = self5.congestion := by
      split at h6
      · exact (TcpLayerTopDataGeneralGoReactCong.zwp_acked_cong h6).1
      · rw [← ok_inj h6]
    have s6 : self6.state = .Established := by
      split at h6
      · exact (TcpLayerArrive.zwp_acked_frame iR iM eR eM _ _ h6).2.1.trans s5
      · rw [← ok_inj h6]; exact s5
    obtain ⟨b4, -, hgo⟩ := bind_ok_inv hgo
    obtain ⟨self7, h7, hgo⟩ := bind_ok_inv hgo
    have e7 : self7.congestion = self6.congestion ∧ self7.state = self6.state := by
      split at h7
      · obtain ⟨idl, w, hrun, -⟩ :=
          TcpLayerTopCloseArriveSpec.arm_idle_general_spec iR iM eR eM self6
        rw [hrun] at h7
        rw [← ok_inj h7]; exact ⟨rfl, rfl⟩
      · rw [← ok_inj h7]; exact ⟨rfl, rfl⟩
    obtain ⟨a1, -, -⟩ :=
      TcpLayerTopDataGeneralGoReactCong.after_ack_cong hgo (by rw [e7.2]; exact Or.inl s6)
    exact a1.trans (e7.1.trans (e6.trans e5))
  rcases hentry.2 with rfl | hsec
  · rw [hrest]; exact ⟨hcw3, hss3⟩
  · exfalso
    obtain ⟨enone, -, -, -, efast, -⟩ := hsec
    rw [hrec3] at enone
    rw [← hrest, hkept, enone] at efast
    cases efast

/-- On an `Established` pre-FIN `.accept` quiet same-ACK arrival without `eceCut` and outside
fast recovery (`c.congestion.recovery ≠ .Fast`), `c'.congestion.cwnd = c.congestion.cwnd`,
`c'.congestion.ssthresh = c.congestion.ssthresh`, `c'.ecn.reduced_until = c.ecn.reduced_until`,
and `quietReaction c c' t (decide (eceCut c sg)) = []`. -/
theorem same_ack_no_eceCut_not_fast_quietReaction_nil {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} (t : Nat)
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg x.seg)
    (hrst : x.seg.header.flags.rst = false) (hsyn : x.seg.header.flags.syn = false)
    (hack : x.seg.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hfin : x.seg.header.flags.fin = false) (hverd : rxVerd c x.seg = .accept)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hak : x.seg.header.ack = UInt32.ofNat c.send.una.val)
    (hncut : ¬ eceCut c sg)
    (hquiet : ¬ SameAckFirst c sg)
    (hkept : c2.congestion.recovery = c.congestion.recovery)
    (hnf : c.congestion.recovery ≠ .Fast) :
    quietReaction c c' t (decide (eceCut c sg)) = [] := by
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  have hlift := TcpLayerTopDataGeneralGoReact.same_ack_lift lwB lwE env hseg hak
  obtain ⟨hcw2, hss2⟩ := same_ack_no_eceCut_not_fast_cong_eq lwE env.sacked hlim env.cong hest
    hgo hlift hncut hquiet hkept hnf
  obtain ⟨view, -, -, -, -, -, -⟩ :=
    go_slice_ack_view_with_retransmit lwB lwE env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun hest hrfin (Or.inl hnoKept) hfin hverd hbytes
  simp only [ackView, Prod.mk.injEq] at view
  have hc'cong : c'.congestion = c2.congestion := view.2.2.2.2.1
  obtain ⟨-, -, -, -, -, -, r4, -⟩ :=
    same_ack_ecn_row lwB lwE env hm hwf hruns hroom hle hedge hseg hrst hsyn hack hgo hrun hest
      hrfin hnoKept hfin hverd hbytes hak
  have hru : c'.ecn.reduced_until = c.ecn.reduced_until := (r4 hncut hquiet).2
  have hu : c'.congestion.cwnd = c.congestion.cwnd ∧
      c'.congestion.ssthresh = c.congestion.ssthresh ∧
      c'.ecn.reduced_until = c.ecn.reduced_until := by
    rw [hc'cong]; exact ⟨hcw2, hss2, hru⟩
  unfold quietReaction
  exact ite_eq_left_of_eq_true _ _ (eq_true hu)

/-- **Unconditional `ReactionStep` (`hstep`) and `fastRetransmitRecord` latch (`hlatch`)**
on `established_same_quiet` whenever `¬ eceCut c sg`:
- when `c.congestion.recovery ≠ .Fast`, `quietReaction = []`, so `reactionStep_nil` discharges
  `hstep` and `hlatch` is vacuous;
- when `c.congestion.recovery = .Fast`, `hlatch` holds immediately (`fun _ _ => hfast`) and
  `same_ack_record_step` with `reduced := false` discharges `hstep` (with `hthird` vacuous
  since `inRecovery = true ∨ (lossEpisode _).1.isSome = true` from `RowMatchesInc.cong_sync`). -/
theorem est_same_ack_quiet_step_and_latch_of_no_eceCut
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords (runsLaw laws) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hseg : SegRel sg arv.segment)
    (hnet : network inc.pair = some net)
    (hrr : arv.returnRoute = none)
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hverd : rxVerd c arv.segment = .accept)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true) (hfin : arv.segment.header.flags.fin = false)
    (hak : arv.segment.header.ack = UInt32.ofNat c.send.una.val)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hquietc : ¬ (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
      TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window))
    (hrecKept : c2.congestion.recovery = c.congestion.recovery)
    (hncut : ¬ eceCut c sg) :
    let x := openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c)
      (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len)) none
    let rs := quietReaction c c' c.now.val (decide (eceCut c sg))
    (∀ q (optUrg : Option Nat),
      ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
        (entries inc.log ++
          Entry.received (openRx c c.now.val (tcpOcts bytes.val) arv .process
            (ce && ecnOn c) q none) m ::
          optEntry optUrg (fun n => Entry.report c.now.val (.urgent n)))
        rs) ∧
    (rs ≠ [] →
      fastRetransmitRecord inc.agreed (entries inc.log ++ [Entry.received x m]) = true →
      c.congestion.recovery = .Fast) := by
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have timerWf := hRows.slot_wf at_ c hslot
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, recvLe, -, -, recvLimit, -, -, -, -, -, -,
    -, -, -, -, -, recvRoom, -⟩ := timerWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  have hedge' : c.recv.edge.val < seq.LIMIT.val := Nat.lt_of_lt_of_le recvLimit (Nat.sub_le _ _)
  let x := openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c)
    (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len)) none
  by_cases hfast : c.congestion.recovery = .Fast
  · refine ⟨fun q optUrg => ?_, fun _ _ => hfast⟩
    by_cases hu : c'.congestion.cwnd = c.congestion.cwnd ∧
        c'.congestion.ssthresh = c.congestion.ssthresh ∧
        c'.ecn.reduced_until = c.ecn.reduced_until
    · have hnil : quietReaction c c' c.now.val (decide (eceCut c sg)) = [] := by
        unfold quietReaction
        exact ite_eq_left_of_eq_true _ _ (eq_true hu)
      rw [hnil]
      exact TcpLayerTopDataGeneralGoReact.reactionStep_nil _ _ _ _ _ _
    · have hrs_eq : quietReaction c c' c.now.val (decide (eceCut c sg)) =
          Entry.congestion c.now.val
            ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩ ::
          TcpLayerTopDataProcBurst.optCwnd false c.now.val := by
        unfold quietReaction
        rw [ite_eq_right_of_eq_false _ _ (eq_false hu), decide_eq_false hncut]
      rw [hrs_eq]
      obtain ⟨view, -, -, -, -, -, -⟩ :=
        go_slice_ack_view_with_retransmit (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.1
          timerWf.2.2.2.2.2.2.2.1 recvRoom recvLe hedge' hseg hrst hsyn hack hgo hrun hest
          hrfin (Or.inl hnoKept) hfin hverd hbytes
      simp only [ackView, Prod.mk.injEq] at view
      have hc'cong : c'.congestion = c2.congestion := view.2.2.2.2.1
      rw [hc'cong]
      have hiu : c.send.iss.val < c.send.una.val := by
        have states := (hRows.syn_una_iss_sync at_ c hslot hft).2
        by_contra notPast
        have same : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by have := env.iss_le_una; omega)
        rcases states same with h0 | h0 | h0 | h0 <;> rw [hest] at h0 <;> cases h0
      have hss0 := hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)
      have hestL : established inc.agreed inc.proto = true := by
        unfold established; rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
      have hmem : inc ∈ cs (slotRecordId at_ c) := by
        rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
      have htime : ∀ y ∈ entries inc.log, y.time ≤ c.now.val := by
        have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
          intro ev hev te hte
          have h1 := hrel.clock_inv.host_time_le ev hev te hte
          have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes key).clock l now := by
            rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
          rw [hnow]; omega
        exact TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc hmem
      have hrb := open_go_records_bundle (now := c.now) (bts := tcpOcts bytes.val) (arv := arv)
        (m := m) (sg := sg) hrel hR hRows hslot (by simp [IsOpenDataState, hest]) hcs_nm hmatch0
        hrec hnet hsyn
      have hsmssCap : c.congestion.mss.val ≤
          smssCap (tcpLocalConfigOf config.receive_bytes key) net inc.agreed
            (entries inc.log ++
              [Entry.received (openRx c c.now.val (tcpOcts bytes.val) arv .process
                (ce && ecnOn c) q none) m]) := by
        simpa [headEs, optEntry] using hrb.smss_cap hestL hrr (ce && ecnOn c) none none none q
      exact TcpLayerTopDataGeneralGoReactCong.same_ack_record_step config.receive_bytes key net
        (bufLaw laws) (runsLaw laws) env hmatch0 hest hiu hgo hseg rfl hack hsyn hfin hak
        hquietc hrecKept htime
        (fun _ _ hinRec hnoEp => by
          exfalso
          rcases (hmatch0.cong_sync hft hestL).2.2.2.2.2.1.mp hfast with h1 | h2
          · rw [hinRec] at h1; cases h1
          · rw [hnoEp] at h2; cases h2)
        (fun h0 => by cases h0)
        hsmssCap
  · have hnil : quietReaction c c' c.now.val (decide (eceCut c sg)) = [] :=
      same_ack_no_eceCut_not_fast_quietReaction_nil (x := x) (bufLaw laws) (runsLaw laws)
        c.now.val env hmatch0 timerWf.1 timerWf.2.2.2.2.2.2.2.1 recvRoom recvLe hedge' hseg
        hrst hsyn hack hgo hrun hest hrfin hnoKept hfin hverd hbytes hak hncut hquietc hrecKept
        hfast
    refine ⟨fun q optUrg => ?_, fun hne => (hne hnil).elim⟩
    show ReactionStep _ _ _ _ _ _ (quietReaction c c' c.now.val (decide (eceCut c sg)))
    rw [hnil]
    exact TcpLayerTopDataGeneralGoReact.reactionStep_nil _ _ _ _ _ _

/-- Strengthened `same_ack_ecn_sync_slice` requiring `hclock` ONLY when `eceCut c sg` holds
(rather than `eceBlock c sg = true`). -/
theorem same_ack_ecn_sync_slice_cut {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {es : List (Entry Msg)}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg x.seg)
    (hrst : x.seg.header.flags.rst = false) (hsyn : x.seg.header.flags.syn = false)
    (hack : x.seg.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hfin : x.seg.header.flags.fin = false) (hverd : rxVerd c x.seg = .accept)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hak : x.seg.header.ack = UInt32.ofNat c.send.una.val)
    (hiu : c.send.iss.val < c.send.una.val)
    (hact : x.d.action = .process) (hceh : x.d.ceHonored = (ce && ecnOn c))
    (hxt : x.t = c.now.val)
    (hestL1 : established inc.agreed (inc.proto ++ [.received x]) = true)
    (hes : ∀ e ∈ es, QuietReact e)
    (hshape : (proj es = [] ∧ ¬ eceCut c sg ∧ (SameAckFirst c sg → c.agreed.ecn = .Off)) ∨
      (∃ es0 t, es = es0 ++ [.wire (.cwndReduced t)] ∧
        (eceCut c sg ∨ (SameAckFirst c sg ∧ c.agreed.ecn = .On)) ∧
        congestionSignal inc.agreed (entries inc.log ++ Entry.received x m :: es0) = true))
    (hoff : c.agreed.ecn = .Off → c.ecn.ece_owed = false)
    (hclock : eceCut c sg → c.now.val + c.rtt.rto.val < seq.FAR.val) :
    Fld.ecn_sync.holds lwB lwE l' nm' c' (procInc inc (Entry.received x m :: es)) := by
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hestL : established inc.agreed inc.proto = true := by
    have hsynA : (sndState inc.agreed inc.proto).synAcked = true := by
      have hss := hm.snd_sync hft (by have := env.una_le_max; omega)
      rw [hss.2.2.2.1]; exact decide_eq_true hiu
    unfold established; rw [env.peer_syn, hsynA]; rfl
  obtain ⟨ragr, runa, rmax, rst, rece, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12⟩ :=
    same_ack_ecn_row lwB lwE env hm hwf hruns hroom hle hedge hseg hrst hsyn hack hgo hrun hest
      hrfin hnoKept hfin hverd hbytes hak
  have hack_una : x.seg.header.ack = (sndState inc.agreed inc.proto).una :=
    hak.trans env.snd_una.symm
  have hun := TcpLayerTopDataGeneralGo.sndState_una_snoc_rx_at_una inc.agreed inc.proto x hack_una
  have hfl : x.seg.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hntw : c.state ≠ .TimeWait := by rw [hest]; intro h; cases h
  have hsat : eceCut c sg →
      (core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c)).val =
        c.now.val + c.rtt.rto.val := by
    intro hcut
    have hc := hclock hcut
    rw [TcpLayerTopHandshakeConnSpecs.sat_add_u64_val_far,
      TcpLayerTopDataGeneralGo.connRtoU64_val_far]
    have : min c.rtt.rto.val seq.FAR.val = c.rtt.rto.val := Nat.min_eq_left (by omega)
    rw [this]; exact Nat.min_eq_left (by omega)
  apply same_ack_ecn_sync hm hft hest hestL hestL1 hact hsyn hun hxt hes ragr runa rmax rst
    ?_ hoff ?_ r7 r11 ?_ ?_
  · rw [rece, hceh, hfl]
    have hb : TcpLayerTopDataGeneralGo.ecnB c.agreed.ecn = ecnOn c := by
      unfold TcpLayerTopDataGeneralGo.ecnB ecnOn; rfl
    rw [hb]
  · rcases hshape with ⟨h0, hnc, hfoff⟩ | ⟨es0, t, hes0, hcut, hsig⟩
    · left
      refine ⟨h0, ?_⟩
      by_cases hF : SameAckFirst c sg
      · exact r6 hF (hfoff hF)
      · exact r4 hnc hF
    · right
      have hpair : c'.ecn.cwr_owed = true ∧ c'.ecn.reduced_until = c.send.max := by
        rcases hcut with hc | ⟨hF, hon⟩
        · exact r3 hc
        · exact r5 hF hon
      exact ⟨es0, t, hes0, hpair.1, hpair.2, hsig⟩
  · intro hh
    by_cases hc : eceCut c sg
    · have hsv := hsat hc
      have hsfar : core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c) ≠ seq.FAR := by
        intro he
        have := congrArg UScalar.val he
        have := hclock hc
        omega
      rcases r10 with hk | hs
      · rw [hk]
        rcases r8 hh with hold | ⟨-, hcw⟩
        · exact (hm.ecn_sync hft).2.2.2.2.2.2.2.1 hntw hold
        · intro hfar
          have := (r9 hc hcw).2.2 hfar
          exact hsfar (this.symm.trans (hk.trans hfar))
      · rw [hs]; exact hsfar
    · rw [r12 hc]
      rcases r8 hh with hold | ⟨hc', -⟩
      · exact (hm.ecn_sync hft).2.2.2.2.2.2.2.1 hntw hold
      · exact absurd hc' hc
  · intro hece hon hng hcw
    have hb : eceBlock c sg = true := by
      unfold eceBlock ecnOn
      rw [hon, ece_bit, ← hfl]
      simp [hece]
    have hc : eceCut c sg := ⟨hb, hng⟩
    obtain ⟨hh, hr, -⟩ := r9 hc hcw
    refine ⟨hh, ?_⟩
    rw [hsat hc] at hr
    exact_mod_cast hr

/-- **`Fld.ecn_sync` on the quiet same-ACK slice when `¬ eceCut c sg`**: requires zero `hclock`
hypothesis. -/
theorem same_ack_ecn_sync_quiet_no_eceCut {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg x.seg)
    (hrst : x.seg.header.flags.rst = false) (hsyn : x.seg.header.flags.syn = false)
    (hack : x.seg.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hfin : x.seg.header.flags.fin = false) (hverd : rxVerd c x.seg = .accept)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hak : x.seg.header.ack = UInt32.ofNat c.send.una.val)
    (hiu : c.send.iss.val < c.send.una.val)
    (hact : x.d.action = .process) (hceh : x.d.ceHonored = (ce && ecnOn c))
    (hxt : x.t = c.now.val)
    (hestL1 : established inc.agreed (inc.proto ++ [.received x]) = true)
    (hoff : c.agreed.ecn = .Off → c.ecn.ece_owed = false)
    (hquiet : ¬ SameAckFirst c sg)
    (hncut : ¬ eceCut c sg) :
    Fld.ecn_sync.holds lwB lwE l' nm' c'
      (procInc inc (Entry.received x m ::
        quietReaction c c' x.t (decide (eceCut c sg)))) := by
  refine same_ack_ecn_sync_slice_cut lwB lwE env hm hwf hruns hroom hle hedge hseg hrst hsyn hack
    hgo hrun hest hrfin hnoKept hfin hverd hbytes hak hiu hact hceh hxt hestL1
    (quietReaction_quiet c c' x.t _) ?_ hoff (fun hc => absurd hc hncut)
  left
  refine ⟨?_, hncut, fun hF => absurd hF hquiet⟩
  unfold quietReaction
  rw [decide_eq_false hncut]
  split <;> rfl

/-- **Discharged quiet same-ACK `ProcOut` + `ContainsEstimate` producer when `¬ eceCut c sg`**:
discharges `hstep`, `hlatch`, `hclock`, and `hrtimer_armed` **100% unconditionally**, leaving
only `hretrans` (when `c.send.una.val < c.send.max.val`). -/
theorem est_same_ack_quiet_no_eceCut_procOut {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l) (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords (runsLaw laws) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hrecv : Received net (tcpOcts bytes.val) (.accept arv.segment))
    (hdec : fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded))
    (hsg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (harv : arv.segment = takeSeg hdec)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hce : ce = true → arv.ce = true)
    (hce_back : arv.ce = true → c.agreed.ecn = .On → ce = true)
    (hnet : network inc.pair = some net)
    (hloc : m.localAddress = inc.pair.localSocket.address)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hrr_none : arv.returnRoute = none)
    (hingress : Lookup.discardsIngress arv = false)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true) (hfin : arv.segment.header.flags.fin = false)
    (hurg : arv.segment.header.flags.urg = false)
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c) (hverd : rxVerd c arv.segment = .accept)
    (hak : arv.segment.header.ack = UInt32.ofNat c.send.una.val)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hquietc : ¬ (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
      TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window))
    (hrecKept : c2.congestion.recovery = c.congestion.recovery)
    (hsentKept : c2.send_cold.ep_seg_sent = c.send_cold.ep_seg_sent)
    (hncut : ¬ eceCut c sg)
    (hclk : s.clock.val ≤ s'.clock.val) (hnow' : c.now.val ≤ s'.clock.val)
    (hretrans :
      let x := openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c)
        (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len)) none
      let rs := quietReaction c c' c.now.val (decide (eceCut c sg))
      c.send.una.val < c.send.max.val →
        Fld.retrans_sync.holds (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rs.map (reactCall (slotRecordId at_ c)))
          (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: rs))) :
    let x := openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c)
      (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len)) none
    let rs := quietReaction c c' c.now.val (decide (eceCut c sg))
    let inc' := procInc inc (Entry.received x m :: rs)
    ProcOut mem laws config key s' cs l
      ((tcpHostForm config.receive_bytes key).clock l now)
      at_ c c' init inc x m (rs.map (reactCall (slotRecordId at_ c))) inc' none ∧
    RttSpec.Precision.ContainsEstimate (RttProofs.tcp c'.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto inc'.agreed (entries inc'.log)).estimate := by
  intro x rs inc'
  obtain ⟨hrecv0, hrep0⟩ := takeSeg_spec hdec
  rw [← harv] at hrecv0 hrep0
  obtain ⟨hseg, hbytes, hdata, -⟩ := segRel_of_take hdec hsg hrecv0 hrep0
  have hdisc0 : (discardsSyn arv ||
      (arv.segment.header.flags.syn && (TcpSegmentRfc.netOf netR).localGroup)) = false := by
    rw [hsyn] at hdisc ⊢; simpa using hdisc
  obtain ⟨-, -, t_agr, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      sameUna, sameMax, -, -, -, -, -, -, -, t_est⟩ :=
    TcpLayerTopDataGeneralGoHost.go_slice_tail_owes (config := config) (key := key)
      hRows hslot hmatch0 env hrecv0 hseg hdisc0 hce hrst hsyn hack hgo hrun hest hrfin hnoKept
      hfin hverd hak hurg hce_back hbytes hdata none (fun _ _ hs => nomatch hs)
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hrb := open_go_records_bundle (now := now) (bts := tcpOcts bytes.val) (arv := arv)
    (m := m) (sg := sg) hrel hR hRows hslot (by simp [IsOpenDataState, hest]) hcs_nm hmatch0 hrec
    hnet hsyn
  have timerWf := hRows.slot_wf at_ c hslot
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, recvLe, -, -, recvLimit, -, -, -, -, -, -,
    -, -, -, -, -, recvRoom, -⟩ := timerWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  have oldSynAcked : c.send.iss.val < c.send.una.val := by
    have states := (hRows.syn_una_iss_sync at_ c hslot hft).2
    by_contra notPast
    have same : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by have := env.iss_le_una; omega)
    rcases states same with h0 | h0 | h0 | h0 <;> rw [hest] at h0 <;> cases h0
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hret_no_cut⟩ :=
    same_ack_ecn_row (x := x) (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.1
      timerWf.2.2.2.2.2.2.2.1 recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun hest hrfin
      hnoKept hfin hverd hbytes hak
  have hunack := TcpLayerTopDataGeneralGoSameAck.go_slice_unack
    (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.1 timerWf.2.2.2.2.2.2.2.1 recvRoom recvLe
    (by omega) hseg hrst hsyn hack hgo hrun hest hrfin hnoKept hfin hverd hbytes
  let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m ::
    rs.map (reactCall (slotRecordId at_ c))
  have hrtimer1 : Fld.retrans_timer_ge_lastSend.holds (bufLaw laws) (runsLaw laws)
      (l ++ [procEv (slotRecordId at_ c) inc.pair x m]) (slotRecordId at_ c') c'
      (procInc inc [Entry.received x m]) :=
    retrans_timer_ge_lastSend_of_timer_eq hmatch0 hft
      (TcpLayerTopDataGeneralGoLog.procInc_entries inc _) rfl sameUna sameMax (hret_no_cut hncut)
      (synRtoReinit_false_of_established _ (show established inc.agreed inc.proto = true by
        unfold established
        rw [env.peer_syn, (hmatch0.snd_sync hft (Nat.lt_of_lt_of_le oldSynAcked env.una_le_max)).2.2.2.1,
          decide_eq_true oldSynAcked]
        rfl))
  have hallow1 : Fld.ack_allowance_sync.holds (bufLaw laws) (runsLaw laws)
      (l ++ [procEv (slotRecordId at_ c) inc.pair x m]) (slotRecordId at_ c') c'
      (procInc inc [Entry.received x m]) :=
    TcpLayerTopDataGeneralGoSameAck.same_ack_ack_allowance_sync (x := x) hmatch0 hft
      (by rw [hest]; intro h0; cases h0)
      (by rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc]; simp [proj]) rfl rfl hunack
  have hest1 : established (procInc inc [Entry.received x m]).agreed
      (procInc inc [Entry.received x m]).proto = true := by
    show established inc.agreed _ = true
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc,
      show proj ([] : List (Entry Msg)) = [] from rfl, List.append_nil]
    exact t_est
  have hkept := react_kept (slotRecordId at_ c') (l ++ [procEv (slotRecordId at_ c) inc.pair x m])
    (procInc inc [Entry.received x m]) (rs.map (reactCall (slotRecordId at_ c))) rs
    (quietReaction_quiet c c' c.now.val (decide (eceCut c sg))) hest1
  have hsplit : inc' = TcpLayerTopFrame.Inc.appendOwn (procInc inc [Entry.received x m]) (rs.map Ev.entry) :=
    procInc_cons_split inc _ _
  have hl1 : l' = (l ++ [procEv (slotRecordId at_ c) inc.pair x m]) ++
      rs.map (reactCall (slotRecordId at_ c)) := by simp [l']
  have hrtimer : Fld.retrans_timer_ge_lastSend.holds (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ c') c' inc' := by
    rw [hsplit, hl1]
    exact react_frame .retrans_timer_ge_lastSend (by decide)
      (fun o ho => hkept o (by simp only [Fld.logReads, List.mem_singleton] at ho; subst ho; decide))
      hrtimer1
  have hallow : Fld.ack_allowance_sync.holds (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ c') c' inc' := by
    rw [hsplit, hl1]
    exact react_frame .ack_allowance_sync (by decide)
      (fun o ho => hkept o (by
        simp only [Fld.logReads, List.mem_cons, List.mem_nil_iff, or_false] at ho
        rcases ho with rfl | rfl <;> decide))
      hallow1
  obtain ⟨hstep, hlatch⟩ := est_same_ack_quiet_step_and_latch_of_no_eceCut (m := m)
    hrel hR hRows hslot hcs_nm hmatch0 hrec env hnow hseg hnet hrr_none hest hrfin hnoKept hverd
    hrst hsyn hack hfin hak hgo hrun hbytes hquietc hrecKept hncut
  have hcong : Fld.cong_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' :=
    TcpLayerTopDataGeneralGoSameAckCong.same_ack_cong_sync_slice (bufLaw laws) (runsLaw laws) env
      hmatch0 timerWf.1 timerWf.2.2.2.2.2.2.2.1 recvRoom recvLe (by omega) hseg hrst hsyn hack hgo
      hrun hest hrfin hnoKept hfin hverd hbytes oldSynAcked rfl hak hquietc hrecKept hsentKept
      (decide (eceCut c sg)) hlatch
  have hkarn : Fld.karn_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' :=
    TcpLayerTopDataGeneralGoReact.same_ack_karn_quiet (optUrg := none) (bufLaw laws) (runsLaw laws)
      env hmatch0 timerWf.1 timerWf.2.2.2.2.2.2.2.1 recvRoom recvLe (by omega) hseg hrst hsyn hack
      hgo hrun hest hrfin hnoKept hfin hverd hbytes hak hquietc ⟨sameUna, sameMax⟩ (by rw [t_agr])
      (fun e he => quietReact_reaction (quietReaction_quiet c c' c.now.val (decide (eceCut c sg)) e he))
  have hestL1 : established inc.agreed (inc.proto ++ [.received x]) = true := t_est
  have hecn : Fld.ecn_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' :=
    same_ack_ecn_sync_quiet_no_eceCut (bufLaw laws) (runsLaw laws) env
      hmatch0 timerWf.1 timerWf.2.2.2.2.2.2.2.1 recvRoom recvLe (by omega) hseg hrst hsyn hack hgo
      hrun hest hrfin hnoKept hfin hverd hbytes hak oldSynAcked rfl rfl rfl hestL1
      hrb.ecn_off_quiet hquietc hncut
  have howed : Fld.owed_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' :=
    TcpLayerTopDataGeneralGoSameAckFields.same_ack_owed_sync_slice (bufLaw laws) (runsLaw laws) env
      hmatch0 timerWf.1 timerWf.2.2.2.2.2.2.2.1 recvRoom recvLe (by omega) hseg hrst hsyn hack hgo
      hrun hest hrfin hnoKept hfin hverd hbytes hak rfl hverd
      (quietReaction_quiet c c' _ _)
  have halive : Fld.alive_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' :=
    est_proc_alive_sync (l' := l') (x := x) (m := m) (es := rs) hR hRows hslot hcs_nm hmatch0
      hrec.2.1 env hseg hrst hsyn hack hgo hrun hest hrfin (Or.inl hnoKept) hfin hverd hbytes rfl rfl rfl
      (fun e he => quietReact_react (quietReaction_quiet c c' c.now.val (decide (eceCut c sg)) e he))
  have hretrans_full : Fld.retrans_sync.holds (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ c') c' inc' := by
    by_cases hfl : c.send.una.val < c.send.max.val
    · exact hretrans hfl
    · exact same_ack_retrans_sync_of_no_flight sameUna sameMax hfl
  obtain ⟨hout, hcont⟩ := est_same_ack_procOut_react (s' := s')
    hrel hR hRows hNB hDue hslot hcs_nm hmatch0 env hnow hrecv hdec hsg harv hdisc hce hce_back
    hnet hloc hdst hsrc hret hingress hrst hsyn hack hfin hurg hest hrfin hnoKept hverd hak hgo
    hrun hrb.old_deadlines (quietReaction_quiet c c' c.now.val (decide (eceCut c sg)))
    (quietReaction_time c c' c.now.val (decide (eceCut c sg))) hstep rfl rfl rfl hclk hnow'
    (open_fields hcong hecn howed halive hallow hretrans_full hkarn hrtimer)
  exact ⟨hout, hcont hrb.w_rtt_contained⟩

/-- **Discharged `hrtimer_armed` on same-ACK slices when `c.now.val + c.rtt.rto.val < seq.FAR.val`**:
follows directly from `lastSend_time`, `entries_time_le_of_hostReads`, `RowMatchesInc.last_send_rto`,
and `RowMatchesInc.rto_sync`. -/
theorem same_ack_rtimer_armed_of_clock {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {at_ : Usize} {c : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hest : c.state = .Established)
    (hiu : c.send.iss.val < c.send.una.val)
    (hclock : c.now.val + c.rtt.rto.val < seq.FAR.val) :
    c.timers.retransmit = seq.FAR → c.send.una.val < c.send.max.val →
      ∀ t0 r0, lastSend tcpEndpointConfig.rto inc.agreed (entries inc.log)
          (UInt32.ofNat c.send.una.val) = some (t0, r0) →
        (t0 : Rat) + r0 ≤
          ((core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c)).val : Rat) := by
  intro _ hfl t0 r0 hls
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hmem : inc ∈ cs (slotRecordId at_ c) := by
    rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have htime : ∀ y ∈ entries inc.log, y.time ≤ c.now.val := by
    have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
      intro ev hev te hte
      have h1 := hrel.clock_inv.host_time_le ev hev te hte
      have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes key).clock l now := by
        rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
      rw [hnow]; omega
    exact TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc hmem
  obtain ⟨e, he, rfl⟩ := TcpLayerTopDataGeneralGoAdvRtt.lastSend_time _ _ _ _ hls
  have het : e.time ≤ c.now.val := htime e he
  have hss0 := hmatch0.snd_sync hft (Nat.lt_trans hiu hfl)
  have hestL : established inc.agreed inc.proto = true := by
    unfold established; rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
  have hout : outstanding (sndState inc.agreed inc.proto) (UInt32.ofNat c.send.una.val) = true :=
    TcpLayerTopFrame.outstanding_una_of _ _ _ (by rw [hss0.1]; rfl)
      hss0.2.1 hss0.2.2.1 hfl env.flight_le
  have hr0_le : r0 ≤ (c.rtt.rto.val : Rat) := by
    exact (hmatch0.last_send_rto hft hestL _ _ _ hout hls).trans (hmatch0.rto_sync hft).1
  have hsat : (core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c)).val =
      c.now.val + c.rtt.rto.val := by
    rw [TcpLayerTopHandshakeConnSpecs.sat_add_u64_val_far,
      TcpLayerTopDataGeneralGo.connRtoU64_val_far]
    have : min c.rtt.rto.val seq.FAR.val = c.rtt.rto.val := Nat.min_eq_left (by omega)
    rw [this]; exact Nat.min_eq_left (by omega)
  rw [hsat]
  have het' : (e.time : Rat) ≤ (c.now.val : Rat) := by exact_mod_cast het
  have hcast : ((c.now.val + c.rtt.rto.val : Nat) : Rat) = (c.now.val : Rat) + (c.rtt.rto.val : Rat) := by
    exact_mod_cast rfl
  rw [hcast]
  linarith

private theorem sndStep_effWnd_le_wnd (a : Agreed) (st : SndState) (pe : List Event × Event)
    (h : ∀ w, st.wnd = some w → st.effWnd ≤ w.2.2) :
    ∀ w, (sndStep a st pe).wnd = some w → (sndStep a st pe).effWnd ≤ w.2.2 := by
  unfold sndStep
  cases pe.2 with
  | sent x =>
    dsimp only
    by_cases h1 : x.seg.header.flags.rst || keepAliveForm st x.seg
    · simp only [h1, ↓reduceIte]; exact h
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      cases hiss : st.iss with
      | none =>
        by_cases hs : x.seg.isSyn
        · simp only [hs, ↓reduceIte]; exact h
        · simp only [hs, Bool.false_eq_true, ↓reduceIte]; exact h
      | some _ => exact h
  | received r =>
    dsimp only
    by_cases h1 : r.d.action == .process && r.seg.header.flags.ack && st.iss.isSome
    · simp only [h1, ↓reduceIte]
      split_ifs
      · intro w hw
        obtain rfl := Option.some.inj hw
        exact le_rfl
      · intro w hw
        exact (Nat.sub_le _ _).trans (h w hw)
      · exact h
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : r.d.action == .process && r.seg.isInitialSyn && st.iss.isSome && st.wnd.isNone
      · simp only [h2, ↓reduceIte]
        intro w hw
        obtain rfl := Option.some.inj hw
        exact le_rfl
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]; exact h
  | closed _ _ | cwndReduced _ | pathMtuReduced _ _ | pathMtuConfirmed _ _
  | pathProbeRequested _ _ _ | closeRequested _ => exact h

/-- The effective window `(sndState a p).effWnd` never exceeds the adopted raw window `w.2.2`
in `(sndState a p).wnd = some w`. -/
theorem sndState_effWnd_le_wnd (a : Agreed) (p : List Event) :
    ∀ w, (sndState a p).wnd = some w → (sndState a p).effWnd ≤ w.2.2 := by
  have hfold : ∀ (xs : List (List Event × Event)) (st : SndState),
      (∀ w, st.wnd = some w → st.effWnd ≤ w.2.2) →
      ∀ w, (xs.foldl (sndStep a) st).wnd = some w → (xs.foldl (sndStep a) st).effWnd ≤ w.2.2 := by
    intro xs; induction xs with
    | nil => intro st hst; exact hst
    | cons pe rest ih =>
      intro st hst
      simp only [List.foldl_cons]
      exact ih (sndStep a st pe) (sndStep_effWnd_le_wnd a st pe hst)
  unfold sndState
  exact hfold (withPrefix p) SndState.init (fun _ hw => by cases hw)

/-- If `peerAckWindow a p = some (u, 0)` on a SYN-acknowledged protocol trace, then
`(sndState a p).effWnd = 0` and `zeroWindowRegime a p = true`. -/
theorem zeroWindowRegime_of_peerAckWindow_zero (a : Agreed) (p : List Event) (u : UInt32)
    (hsa : (sndState a p).synAcked = true)
    (hpw : peerAckWindow a p = some (u, 0)) :
    zeroWindowRegime a p = true := by
  unfold peerAckWindow at hpw
  cases hw : (sndState a p).wnd with
  | none => rw [hw] at hpw; cases hpw
  | some w =>
    rw [hw, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hpw
    have heff : (sndState a p).effWnd = 0 := by
      have := sndState_effWnd_le_wnd a p w hw
      omega
    unfold zeroWindowRegime adoptedZero effectiveWindow
    dsimp only
    rw [hsa, hw]
    simp [heff]

private theorem quietReact_nonTxRx {e : Entry Msg} (he : QuietReact e) :
    TcpLayerTopTimersUserTimeout.IsNonWireTxRx e := by
  rcases he with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;>
    exact ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h),
      (fun _ h => nomatch h), fun _ h => nomatch h⟩

/-- Appending quiet reactions preserves the stall and probe observers of an outstanding position. -/
theorem retrans_obs_append_quiet (a : Agreed) (tr es : List (Entry Msg)) (y : UInt32)
    (hes : ∀ e ∈ es, QuietReact e)
    (hout : outstanding (sndState a (proj tr)) y = true) :
    stalledSince a (tr ++ es) y = stalledSince a tr y ∧
    probeTransmissions a (tr ++ es) y = probeTransmissions a tr y := by
  have hquiet : ∀ e ∈ es, TcpLayerTopTimersTickRtoRmiLog.StallQuiet e := by
    intro e he
    have h := hes e he
    refine ⟨quietReact_nonTxRx h, fun _ _ eq => ?_, fun _ _ eq => ?_, fun _ _ _ eq => ?_⟩
    all_goals
      rcases h with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> cases eq
  obtain ⟨_, hstall, hprobe, _⟩ :=
    TcpLayerTopTimersTickRtoRmiLog.stall_append tcpEndpointConfig a y 0 es tr hquiet hout
  exact ⟨hstall, hprobe⟩

/-- Appending quiet reactions preserves the same stall through the end of the log. -/
theorem sameStall_append_quiet (a : Agreed) (tr es : List (Entry Msg))
    (k : Nat) (y : UInt32) (hes : ∀ e ∈ es, QuietReact e)
    (h : sameStall a tr y k tr.length) : sameStall a (tr ++ es) y k (tr ++ es).length :=
  TcpLayerTopTimersTickRtoRmiLog.sameStall_append a tr es y k
    (fun e he => quietReact_nonTxRx (hes e he)) h

/-- Appending a same-ACK `.received` entry outside zero-window regime preserves `sameStall`. -/
theorem sameStall_snoc_received (a : Agreed) (tr : List (Entry Msg)) (x : Rx) (m : RecvMore)
    (k : Nat) (y : UInt32)
    (h : sameStall a tr y k tr.length)
    (huna : (sndState a (proj tr)).una = y)
    (huna' : (sndState a (proj tr ++ [.received x])).una = y)
    (hout' : outstanding (sndState a (proj tr ++ [.received x])) y = true)
    (hsa : (sndState a (proj tr)).synAcked = true)
    (hsa' : (sndState a (proj tr ++ [.received x])).synAcked = true)
    (hzw : zeroWindowRegime a (proj tr) = false)
    (hzw' : zeroWindowRegime a (proj tr ++ [.received x]) = false) :
    sameStall a (tr ++ [Entry.received x m]) y k (tr ++ [Entry.received x m]).length := by
  obtain ⟨hk, h1, h2⟩ := h
  have hlen : (tr ++ [Entry.received x m]).length = tr.length + 1 := by simp
  have hpost : proj ((tr ++ [Entry.received x m]).take (tr ++ [Entry.received x m]).length) =
      proj tr ++ [.received x] := by
    rw [List.take_length, TcpLayerTopHandshakePreEstRxTrace.proj_snoc_rx]
  refine ⟨Nat.lt_trans hk (by simp), fun l hkl hle => ?_, fun l r m' hkl hlt hget hack hact => ?_⟩
  · rw [hpost]
    by_cases hlt : l ≤ tr.length
    · rw [List.take_append_of_le_length hlt]
      simpa only [List.take_length, huna, huna'] using h1 l hkl hlt
    · have heq : l = (tr ++ [Entry.received x m]).length := by omega
      rw [heq, hpost]
      exact ⟨hout', rfl⟩
  · by_cases hlt' : l < tr.length
    · rw [List.getElem?_append_left hlt'] at hget
      rw [List.take_append_of_le_length (Nat.le_of_lt hlt'),
        List.take_append_of_le_length hlt']
      exact h2 l r m' hkl hlt' hget hack hact
    · have heq : l = tr.length := by simp at hlt; omega
      subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_cons_zero] at hget
      cases hget
      have htake0 : (tr ++ [Entry.received x m]).take tr.length = tr := by
        rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
      have htake1 : (tr ++ [Entry.received x m]).take (tr.length + 1) =
          tr ++ [Entry.received x m] := by simp
      rw [htake0, htake1, TcpLayerTopHandshakePreEstRxTrace.proj_snoc_rx]
      have noZero (q : List Event) (sa : (sndState a q).synAcked = true)
          (zw : zeroWindowRegime a q = false) :
          (match peerAckWindow a q with | some (_, 0) => False | _ => True) := by
        split
        · rename_i u hu
          rw [zeroWindowRegime_of_peerAckWindow_zero a q u sa hu] at zw
          cases zw
        · trivial
      exact ⟨noZero _ hsa hzw, noZero _ hsa' hzw'⟩

private def RetKeep {B E : Type} (x d : conn.Conn B E) : Prop :=
  d.retrans = x.retrans ∧ d.outstanding_since = x.outstanding_since ∧
  d.now = x.now ∧ d.state = x.state ∧ d.send.una = x.send.una ∧
  d.send.max = x.send.max ∧ d.send.window = x.send.window ∧ d.recv.next = x.recv.next

private theorem RetKeep.refl {B E : Type} (x : conn.Conn B E) : RetKeep x x :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem RetKeep.trans {B E : Type} {x y z : conn.Conn B E}
    (h1 : RetKeep x y) (h2 : RetKeep y z) : RetKeep x z :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
    h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.1.trans h1.2.2.2.2.1,
    h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1, h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1,
    h2.2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2.2⟩

open TcpLayerArrive (bind_ok_inv ok_inj) in
private theorem refresh_cold_mask_rk {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x d : conn.Conn B E}
    (h : conn.Conn.refresh_cold_mask iR iM eR eM x = ok d) : RetKeep x d := by
  obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM x d h
  exact RetKeep.refl _

open TcpLayerArrive (bind_ok_inv ok_inj) in
private theorem handle_ece_rk {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x d : conn.Conn B E}
    (h : arrive.Conn.handle_ece iR iM eR eM x = ok d) : RetKeep x d := by
  unfold arrive.Conn.handle_ece at h
  split at h
  · rw [← ok_inj h]; exact RetKeep.refl _
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      simp only [lift, bind_ok] at h
      obtain ⟨x1, hx1, h⟩ := bind_ok_inv h
      have h1 : RetKeep x x1 := by
        split at hx1
        · unfold conn.Conn.set_retransmit at hx1
          obtain ⟨_, _, hx1⟩ := bind_ok_inv hx1
          rw [← ok_inj hx1]; exact RetKeep.refl _
        · rw [← ok_inj hx1]; exact RetKeep.refl _
      obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
      have hkeep := refresh_cold_mask_rk (iR := iR) (iM := iM) (eR := eR) (eM := eM) h
      exact h1.trans (show RetKeep x1 d from hkeep)
    · obtain ⟨⟨_, _, _, _, _, _, _, _, _⟩, _, h⟩ := bind_ok_inv h
      have hkeep := refresh_cold_mask_rk (iR := iR) (iM := iM) (eR := eR) (eM := eM) h
      exact hkeep

open TcpLayerArrive (bind_ok_inv ok_inj) in
private theorem clear_limited_transmit_rk {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x d : conn.Conn B E}
    (h : conn.Conn.clear_limited_transmit iR iM eR eM x = ok d) : RetKeep x d := by
  unfold conn.Conn.clear_limited_transmit at h
  simp only [lift, bind_ok] at h
  split at h <;> (rw [← ok_inj h]; exact RetKeep.refl _)

open TcpLayerArrive (bind_ok_inv ok_inj) in
private theorem init_recovery_budget_rk {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x d : conn.Conn B E} {fl una nx : U64}
    (h : arrive.Conn.init_recovery_budget iR iM eR eM x fl una nx = ok d) : RetKeep x d := by
  unfold arrive.Conn.init_recovery_budget at h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  iterate 6 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
  rw [← ok_inj h]
  exact RetKeep.refl _

open TcpLayerArrive (bind_ok_inv ok_inj) in
private theorem cap_successive_loss_rk {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x d : conn.Conn B E} {una cwnd thresh : U64}
    (h : arrive.Conn.cap_successive_loss iR iM eR eM x una cwnd thresh = ok d) : RetKeep x d := by
  unfold arrive.Conn.cap_successive_loss at h
  split at h
  · rw [← ok_inj h]; exact RetKeep.refl _
  · iterate 3 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    iterate 2 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
    rw [← ok_inj h]; exact RetKeep.refl _

open TcpLayerArrive (bind_ok_inv ok_inj) in
private theorem duplicate_rk {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x d : conn.Conn B E} {window : U16} {ece_block new_sack : Bool}
    (h : arrive.Conn.duplicate iR iM eR eM x window ece_block new_sack = ok d) : RetKeep x d := by
  unfold arrive.Conn.duplicate at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨first, firstRun, h⟩ := bind_ok_inv h
  have firstFrame : RetKeep x first := by
    split at firstRun
    · obtain ⟨_, rfl⟩ := TcpLayerArrive.ep_round_check_result iR iM eR eM _ first false firstRun
      exact RetKeep.refl _
    · rw [← ok_inj firstRun]; exact RetKeep.refl _
  split at h
  · obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    split at h
    · obtain ⟨_, _, _, rfl⟩ := TcpLayerArrive.sack_recovery_changes iR iM eR eM _ d h
      exact firstFrame
    · rw [← ok_inj h]; exact firstFrame
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨_, _, _⟩, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨credited, creditRun, h⟩ := bind_ok_inv h
    have creditFrame : RetKeep x credited := by
      split at creditRun
      · unfold conn.Conn.end_limited_credit at creditRun
        rw [← ok_inj creditRun]; exact firstFrame
      · obtain ⟨⟨_, _⟩, _, creditRun⟩ := bind_ok_inv creditRun
        obtain ⟨_, _, creditRun⟩ := bind_ok_inv creditRun
        obtain ⟨⟨_, _⟩, _, creditRun⟩ := bind_ok_inv creditRun
        rw [← ok_inj creditRun]; exact firstFrame
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨third, thirdRun, h⟩ := bind_ok_inv h
    have thirdFrame : RetKeep x third := by
      split at thirdRun
      · obtain ⟨cleared, clearedRun, thirdRun⟩ := bind_ok_inv thirdRun
        have clearedFrame := creditFrame.trans (clear_limited_transmit_rk clearedRun)
        obtain ⟨prepared, preparedRun, thirdRun⟩ := bind_ok_inv thirdRun
        have preparedFrame : RetKeep x prepared := by
          split at preparedRun
          · rw [← ok_inj preparedRun]; exact clearedFrame
          · have hkeep := init_recovery_budget_rk (iR := iR) (iM := iM) (eR := eR) (eM := eM) preparedRun
            exact clearedFrame.trans (show RetKeep cleared prepared from hkeep)
        obtain ⟨capped, cappedRun, thirdRun⟩ := bind_ok_inv thirdRun
        have cappedFrame : RetKeep x capped := by
          split at cappedRun
          · rw [← ok_inj cappedRun]; exact preparedFrame
          · exact preparedFrame.trans (cap_successive_loss_rk cappedRun)
        obtain ⟨eced, ecedRun, thirdRun⟩ := bind_ok_inv thirdRun
        have ecedFrame : RetKeep x eced := by
          split at ecedRun
          · iterate 3 (obtain ⟨_, _, ecedRun⟩ := bind_ok_inv ecedRun)
            rw [← ok_inj ecedRun]; exact cappedFrame
          · rw [← ok_inj ecedRun]; exact cappedFrame
        obtain ⟨⟨_, _⟩, _, thirdRun⟩ := bind_ok_inv thirdRun
        obtain ⟨⟨send, _⟩, sendRun, thirdRun⟩ := bind_ok_inv thirdRun
        have sameSend : send = eced.send := by
          split at sendRun <;> exact (Prod.mk.inj (ok_inj sendRun)).1.symm
        subst sameSend
        have hkeep := refresh_cold_mask_rk (iR := iR) (iM := iM) (eR := eR) (eM := eM) thirdRun
        exact ecedFrame.trans (show RetKeep eced third from hkeep)
      · rw [← ok_inj thirdRun]; exact creditFrame
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    split at h
    · obtain ⟨_, _, _, rfl⟩ := TcpLayerArrive.sack_recovery_changes iR iM eR eM _ d h
      exact thirdFrame
    · rw [← ok_inj h]; exact thirdFrame

open TcpLayerArrive (bind_ok_inv ok_inj) in
private theorem enter_sack_recovery_rk {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x d : conn.Conn B E} {ece : Bool}
    (h : arrive.Conn.enter_sack_recovery iR iM eR eM x ece = ok d) : RetKeep x d := by
  unfold arrive.Conn.enter_sack_recovery at h
  obtain ⟨⟨r, b⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · rw [← ok_inj h]; exact RetKeep.refl _
    split at h
    · rw [← ok_inj h]; exact RetKeep.refl _
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · rw [← ok_inj h]; exact RetKeep.refl _
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨s1, hs1, h⟩ := bind_ok_inv h
    have k1 := cap_successive_loss_rk hs1
    obtain ⟨s2, hs2, h⟩ := bind_ok_inv h
    have k2 : RetKeep s1 s2 := by
      split at hs2
      · obtain ⟨_, _, hs2⟩ := bind_ok_inv hs2
        rw [← ok_inj hs2]; exact RetKeep.refl _
      · rw [← ok_inj hs2]; exact RetKeep.refl _
    obtain ⟨s3, hs3, h⟩ := bind_ok_inv h
    have k3 := clear_limited_transmit_rk hs3
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨s4, hs4, h⟩ := bind_ok_inv h
    have k4 := init_recovery_budget_rk hs4
    have k5 := refresh_cold_mask_rk h
    exact k1.trans (k2.trans (k3.trans (k4.trans k5)))
  · rw [← ok_inj h]; exact RetKeep.refl _

open TcpLayerArrive (bind_ok_inv ok_inj) in
private theorem take_window_rk {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x d : conn.Conn B E} {p u a w : U64}
    (h : arrive.Conn.take_window iR iM eR eM x p u a w = ok d) :
    d.now = x.now ∧ d.state = x.state ∧
    ((d.retrans = x.retrans ∧ d.outstanding_since = x.outstanding_since) ∨
      d.send.window = 0#u64) := by
  unfold arrive.Conn.take_window at h
  obtain ⟨y, hy, h⟩ := bind_ok_inv h
  have hy_keep : y.now = x.now ∧ y.state = x.state ∧
      y.retrans = x.retrans ∧ y.outstanding_since = x.outstanding_since := by
    unfold arrive.Conn.update_window_scaled at hy
    iterate 4 (obtain ⟨_, _, hy⟩ := bind_ok_inv hy)
    split at hy <;> (rw [← ok_inj hy]; exact ⟨rfl, rfl, rfl, rfl⟩)
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨w0, _, h⟩ := bind_ok_inv h
    split at h
    · rename_i hw0
      obtain ⟨cm, hzwp, -⟩ := TcpLayerTopCloseArriveSyncSpec.zwp_acked_spec iR iM eR eM
        { y with incarnation.send := { y.incarnation.send with window := w0 } }
      rw [hzwp] at h
      rw [← ok_inj h]
      exact ⟨hy_keep.1, hy_keep.2.1, Or.inr hw0⟩
    · rw [← ok_inj h]
      exact ⟨hy_keep.1, hy_keep.2.1, Or.inl ⟨hy_keep.2.2.1, hy_keep.2.2.2⟩⟩
  · rw [← ok_inj h]
    exact ⟨hy_keep.1, hy_keep.2.1, Or.inl ⟨hy_keep.2.2.1, hy_keep.2.2.2⟩⟩

open TcpLayerArrive (bind_ok_inv ok_inj) in
/-- Native readback of `c2.retrans` and `c2.outstanding_since` across `arrive_ack_with` on an
`Established` same-ACK `.Go` step (`hlift : seq.lift_seq c.send.una seg.ack = ok c.send.una`):
- if `c.send.window = 0#u64 ∨ c2.send.window = 0#u64`, Step 5 runs `zwp_acked`, so
  `c2.retrans.una_since = c.now`, `c2.retrans.probe_since = seq.FAR`,
  `c2.retrans.r1_advised = false`, and `c2.outstanding_since = c.now`;
- if `c.send.window ≠ 0#u64 ∧ c2.send.window ≠ 0#u64`, neither Step 4 nor Step 5 runs `zwp_acked`,
  so `c2.retrans = c.retrans` and `c2.outstanding_since = c.outstanding_since`. -/
theorem same_ack_retrans_walk {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.send.una.val c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val)
    (hest : c.state = .Established)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una seg.ack = ok c.send.una) :
    ((c.send.window = 0#u64 ∨ c2.send.window = 0#u64) →
      c2.retrans.una_since = c.now ∧ c2.retrans.probe_since = seq.FAR ∧
      c2.retrans.r1_advised = false ∧ c2.outstanding_since = c.now) ∧
    (c.send.window ≠ 0#u64 → c2.send.window ≠ 0#u64 →
      c2.retrans = c.retrans ∧ c2.outstanding_since = c.outstanding_since) := by
  have hest' : c.incarnation.state = .Established := hest
  unfold arrive.Conn.arrive_ack_with at hgo
  rw [hlift, bind_ok] at hgo
  obtain ⟨low, -, hgo⟩ := bind_ok_inv hgo
  split at hgo
  · cases (Prod.mk.inj (ok_inj hgo)).1
  rw [hest'] at hgo
  simp only [bind_ok, uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    Bool.false_or, lt_self_iff_false, decide_false, Bool.and_false] at hgo
  have hc : ({ c with incarnation.state := conn.State.Established } : conn.Conn B E) = c := by
    rw [← hest']
  rw [hc] at hgo
  unfold arrive.Conn.accept_ack at hgo
  obtain ⟨i, -, hgo⟩ := bind_ok_inv hgo
  obtain ⟨offered, -, hgo⟩ := bind_ok_inv hgo
  obtain ⟨mw, -, hgo⟩ := bind_ok_inv hgo
  rw [hest'] at hgo
  simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hgo
  obtain ⟨⟨s1, b1⟩, hs1, hgo⟩ := bind_ok_inv hgo
  have hs1e : s1 = c.agreed.sack := by
    cases hk : c.agreed.sack <;> rw [hk] at hs1 <;> exact (Prod.mk.inj (ok_inj hs1)).1.symm
  subst hs1e
  obtain ⟨⟨self1, newSack⟩, h1, hgo⟩ := bind_ok_inv hgo
  simp only [uncurry_apply_pair] at hgo
  have rk1 : RetKeep c self1 := by
    split at h1
    · obtain ⟨⟨learned, row1⟩, hing, h1⟩ := bind_ok_inv h1
      obtain ⟨l1, sk, segs, mask, hrun, -⟩ :=
        TcpLayerTopCloseArriveAckSpec.ingest_sack_blocks_total_spec iR iM eR eM lwE
          ({ c with
              incarnation.state := conn.State.Established,
              incarnation.agreed := { c.agreed with sack := c.agreed.sack },
              incarnation.send := { c.send with max_window := mw } } : conn.Conn B E)
          sack sack_len _ hsacked hlim
      rw [hrun] at hing
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hing)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h1)
      exact ⟨rfl, rfl, rfl, hest.symm, rfl, rfl, rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h1)
      exact ⟨rfl, rfl, rfl, hest.symm, rfl, rfl, rfl, rfl⟩
  obtain ⟨⟨e, b2⟩, he, hgo⟩ := bind_ok_inv hgo
  have hee1 : e = self1.agreed.ecn := by
    cases hk : self1.agreed.ecn <;> rw [hk] at he <;> exact (Prod.mk.inj (ok_inj he)).1.symm
  subst hee1
  have hs1eta : ({ self1 with incarnation.agreed := { self1.agreed with ecn := self1.agreed.ecn } } :
      conn.Conn B E) = self1 := rfl
  obtain ⟨b3, hb3, hgo⟩ := bind_ok_inv hgo
  rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at hb3
  have hb3e := (ok_inj hb3).symm
  subst hb3e
  obtain ⟨self2, h2, hgo⟩ := bind_ok_inv hgo
  rw [hs1eta] at h2
  have rk2 : RetKeep c self2 := by
    split at h2
    · exact rk1.trans (handle_ece_rk h2)
    · rw [← ok_inj h2]; exact rk1
  obtain ⟨self3, h3, hgo⟩ := bind_ok_inv hgo
  have hnoadv : ((self2.send.una < c.send.una) && (c.send.una <= self2.send.max)) = false := by
    rw [rk2.2.2.2.2.1]; simp
  rw [hnoadv] at h3
  simp only [Bool.false_eq_true, ↓reduceIte, TcpLayerTopCloseArriveSpec.arrive_has_spec,
    bind_ok] at h3
  have rk3 : RetKeep c self3 := by
    split at h3
    · exact rk2.trans (duplicate_rk h3)
    · rw [← ok_inj h3]; exact rk2
  obtain ⟨self4, h4, hgo⟩ := bind_ok_inv hgo
  have rk4 : RetKeep c self4 := by
    split at h4
    · split at h4
      · split at h4
        · exact rk3.trans (enter_sack_recovery_rk h4)
        · rw [← ok_inj h4]; exact rk3
      · rw [← ok_inj h4]; exact rk3
    · rw [← ok_inj h4]; exact rk3
  obtain ⟨self5, h5, hgo⟩ := bind_ok_inv hgo
  have h5_keep : self5.now = c.now ∧ self5.state = .Established ∧
      ((self5.retrans = c.retrans ∧ self5.outstanding_since = c.outstanding_since) ∨
        self5.send.window = 0#u64) := by
    split at h5
    · obtain ⟨_, _, h5⟩ := bind_ok_inv h5
      obtain ⟨hn, hst, hro⟩ := take_window_rk h5
      exact ⟨hn.trans rk4.2.2.1, hst.trans (rk4.2.2.2.1.trans hest),
        hro.imp (fun ⟨hr, ho⟩ => ⟨hr.trans rk4.1, ho.trans rk4.2.1⟩) id⟩
    · rw [← ok_inj h5]
      exact ⟨rk4.2.2.1, rk4.2.2.2.1.trans hest, Or.inl ⟨rk4.1, rk4.2.1⟩⟩
  obtain ⟨self6, h6, tail⟩ := bind_ok_inv hgo
  have e6 : self6.state = .Established ∧ self6.send = self5.send ∧
      ((c.send.window = 0#u64 ∨ self6.send.window = 0#u64) →
        self6.retrans.una_since = c.now ∧ self6.retrans.probe_since = seq.FAR ∧
        self6.retrans.r1_advised = false ∧ self6.outstanding_since = c.now) ∧
      (c.send.window ≠ 0#u64 → self6.send.window ≠ 0#u64 →
        self6.retrans = c.retrans ∧ self6.outstanding_since = c.outstanding_since) := by
    rw [rk4.2.2.2.2.2.2.1] at h6
    split at h6
    · rename_i hz
      obtain ⟨cm, hzwp, -⟩ := TcpLayerTopCloseArriveSyncSpec.zwp_acked_spec iR iM eR eM self5
      rw [hzwp] at h6
      rw [← ok_inj h6]
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hz
      exact ⟨h5_keep.2.1, rfl, fun _ => ⟨h5_keep.1, rfl, rfl, h5_keep.1⟩,
        fun hw0 hw1 => (hz.elim hw0 hw1).elim⟩
    · rename_i hnz
      rw [← ok_inj h6]
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hnz
      rcases h5_keep.2.2 with ⟨hret, hos⟩ | hw0
      · exact ⟨h5_keep.2.1, rfl, fun hz => (hz.elim hnz.1 hnz.2).elim,
          fun _ _ => ⟨hret, hos⟩⟩
      · exact (hnz.2 hw0).elim
  obtain ⟨b4, -, tail⟩ := bind_ok_inv tail
  obtain ⟨self7, h7, after⟩ := bind_ok_inv tail
  have e7 : self7.retrans = self6.retrans ∧ self7.outstanding_since = self6.outstanding_since ∧
      self7.send = self6.send ∧ self7.state = self6.state := by
    split at h7
    · obtain ⟨idl, w, run, -⟩ :=
        TcpLayerTopCloseArriveSpec.arm_idle_general_spec iR iM eR eM self6
      rw [run] at h7
      rw [← ok_inj h7]; exact ⟨rfl, rfl, rfl, rfl⟩
    · rw [← ok_inj h7]; exact ⟨rfl, rfl, rfl, rfl⟩
  have hc2 := TcpLayerTopDataGeneralGoSameAckFields.after_ack_established after
    (e7.2.2.2.trans e6.1)
  rw [hc2, e7.1, e7.2.1, e7.2.2.1]
  exact e6.2.2

/-- Combined `arrive_ack_with` + `go_tail_keep` readback of `.retrans`, `.outstanding_since`,
`.send`, `.state`, and `.idle` on an `Established` pre-FIN `.accept` same-ACK `.Go` arrival. -/
theorem same_ack_retrans_fields {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hak : arv.segment.header.ack = UInt32.ofNat c.send.una.val) :
    c'.send = c2.send ∧ c'.send.una = c.send.una ∧ c'.send.max = c.send.max ∧
    c'.state = .Established ∧ c'.idle = c.idle ∧ c'.send.iss = c.send.iss ∧
    ((c.send.window = 0#u64 ∨ c'.send.window = 0#u64) →
      c'.retrans.una_since = c.now ∧ c'.retrans.probe_since = seq.FAR ∧
      c'.retrans.r1_advised = false ∧ c'.outstanding_since = c.now) ∧
    (c.send.window ≠ 0#u64 → c'.send.window ≠ 0#u64 →
      c'.retrans = c.retrans ∧ c'.outstanding_since = c.outstanding_since) := by
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  have hlift := TcpLayerTopDataGeneralGoReact.same_ack_lift lwB lwE env hseg hak
  obtain ⟨hwalk_zero, hwalk_nz⟩ :=
    same_ack_retrans_walk lwE env.sacked hlim hest hgo hlift
  obtain ⟨-, -, -, -, t_send, -, t_st, -, -, t_retrans, t_os, -, t_idle, -⟩ :=
    TcpLayerTopDataGeneralGoAdvTail.go_tail_keep lwB lwE env hm hwf hruns hroom hle hedge hseg
      hrst hsyn hack hgo hrun hest hrfin (Or.inl hnoKept) hfin hverd hbytes
  let x0 := openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c) [] none
  obtain ⟨-, sameUna, sameMax, -⟩ :=
    same_ack_ecn_row (x := x0) lwB lwE env hm hwf hruns hroom hle hedge hseg hrst hsyn hack hgo hrun
      hest hrfin hnoKept hfin hverd hbytes hak
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', -, hout, hin2, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      lwB lwE c sg sack sack_len env.state env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn; cases (hout (by omega)).1
  have a_idle : c2.idle = c.idle := (hin2 hrange).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have a_iss : c2.send.iss = c.send.iss := (hin2 hrange).2.2.2.2.2.2.2.2.2.1
  rw [t_retrans, t_os]
  exact ⟨t_send, sameUna, sameMax, t_st, t_idle.trans a_idle, by rw [t_send, a_iss],
    fun hz => hwalk_zero (by rwa [t_send] at hz),
    fun h0 h1 => hwalk_nz h0 (by rwa [t_send] at h1)⟩

/-- For any non-`TimeWait` row satisfying `Fld.snd_sync` with SYN acknowledged (`ISS < SND.UNA ≤ SND.MAX`),
`zeroWindowRegime inc.agreed inc.proto` agrees with `decide (c.send.window = 0#u64)`. -/
theorem zeroWindowRegime_of_row_snd_sync {c : conn.Conn Bf Rn} {l : List (CallsEv Msg)} {nm : Nat}
    {inc : Inc Msg}
    (hsnd : Fld.snd_sync.holds (bufLaw laws) (runsLaw laws) l nm c inc)
    (hft : HasFourTuple c.state) (hnot_tw : c.state ≠ .TimeWait)
    (hiu : c.send.iss.val < c.send.una.val)
    (hum : c.send.una.val ≤ c.send.max.val) :
    zeroWindowRegime inc.agreed inc.proto = decide (c.send.window = 0#u64) := by
  have hss := hsnd hft (Nat.lt_of_lt_of_le hiu hum)
  have hsa : (sndState inc.agreed inc.proto).synAcked = true := by
    rw [hss.2.2.2.1]; exact decide_eq_true hiu
  have hwnd_some :=
    TcpLayerTopTimersRtoRfc.sndState_wnd_isSome_of_synAcked inc.agreed inc.proto hsa
  cases hw : (sndState inc.agreed inc.proto).wnd with
  | none => rw [hw] at hwnd_some; cases hwnd_some
  | some w =>
    obtain ⟨_, _, hw_eq⟩ := hss.2.2.2.2.2 hnot_tw w.1 w.2.1 w.2.2 hw
    unfold zeroWindowRegime adoptedZero effectiveWindow
    dsimp only
    rw [hsa, hw]
    simp only [Bool.true_and, Option.map_some, Option.any_some, hw_eq]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    exact ⟨fun hv => UScalar.eq_of_val_eq hv, fun hv => congrArg UScalar.val hv⟩

/-- **Unconditional `Fld.retrans_sync` on `Established` pre-FIN `.accept` same-ACK `.Go` slices**
(both `established_same_quiet` and `established_same_third`, for any `rs` with `∀ e ∈ rs, QuietReact e`). -/
theorem same_ack_retrans_sync_any {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l l' : List (CallsEv Msg)} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {x : Rx} {m : RecvMore} {rs : List (Entry Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hak : arv.segment.header.ack = UInt32.ofNat c.send.una.val)
    (harr_x : x.arrival = arv) (hact_x : x.d.action = .process) (hxt : x.t = c.now.val)
    (hrs : ∀ e ∈ rs, QuietReact e) :
    Fld.retrans_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c'
      (procInc inc (Entry.received x m :: rs)) := by
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hwf := hRows.slot_wf at_ c hslot
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hle, -, -, hedge, -, -, -, -, -, -,
    -, -, -, -, -, hroom, -⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  have hedge' : c.recv.edge.val < seq.LIMIT.val := Nat.lt_of_lt_of_le hedge (Nat.sub_le _ _)
  have hiu : c.send.iss.val < c.send.una.val := by
    have hne := (hRows.syn_una_iss_sync at_ c hslot hft).2
    by_contra hge
    have heq : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by have := env.iss_le_una; omega)
    rcases hne heq with h0 | h0 | h0 | h0 <;> rw [hest] at h0 <;> cases h0
  obtain ⟨t_send, huna_eq, hmax_eq, t_st, t_idle, hiss', hzero_case, hnz_case⟩ :=
    same_ack_retrans_fields (bufLaw laws) (runsLaw laws) env hmatch0 hwf.1
      hwf.2.2.2.2.2.2.2.1 hroom hle hedge' hseg hrst hsyn hack hgo hrun hest hrfin hnoKept
      hfin hverd hbytes hak
  dsimp only [Fld.holds]
  intro hft' hfl'
  have hfl : c.send.una.val < c.send.max.val := by rwa [huna_eq, hmax_eq] at hfl'
  have hshift := TcpLayerTopDataGeneralEnvTrace.snd_shift_of_slot hR (Or.inl hest)
    (by rw [hcs_nm]; simp) hmatch0 hiu env.una_le_max
  have hsnd1 : Fld.snd_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c'
      (procInc inc [Entry.received x m]) :=
    TcpLayerTopDataGeneralGoAckSndRow.go_snd_sync (m := m) (x := x)
      (bufLaw laws) (runsLaw laws) env hmatch0 hest hiu hshift hseg hsyn hack harr_x hact_x
      hgo t_send
  let y := UInt32.ofNat c.send.una.val
  have hy' : UInt32.ofNat c'.send.una.val = y := by rw [huna_eq]
  have hss0 := hmatch0.snd_sync hft (Nat.lt_trans hiu hfl)
  have hsa0 : (sndState inc.agreed (proj (entries inc.log))).synAcked = true := by
    change (sndState inc.agreed inc.proto).synAcked = true
    rw [hss0.2.2.2.1]; exact decide_eq_true hiu
  have hiu' : c'.send.iss.val < c'.send.una.val := by rwa [hiss', huna_eq]
  have hss1 := hsnd1 hft' (Nat.lt_trans hiu' hfl')
  have hp1 : (procInc inc [Entry.received x m]).proto = inc.proto ++ [.received x] := by
    rw [TcpLayerTopDataGeneralGoProcAlive.proto_procInc inc x m []]; exact List.append_nil _
  have hsa1 : (sndState inc.agreed (proj (entries inc.log) ++ [.received x])).synAcked = true := by
    change (sndState inc.agreed (inc.proto ++ [.received x])).synAcked = true
    have h1 := hss1.2.2.2.1
    rw [hp1, show (procInc inc [Entry.received x m]).agreed = inc.agreed from rfl] at h1
    rw [h1, decide_eq_true hiu']
  have hout0 : outstanding (sndState inc.agreed (proj (entries inc.log))) y = true := by
    change outstanding (sndState inc.agreed inc.proto) y = true
    exact TcpLayerTopFrame.outstanding_una_of _ _ _ (by rw [hss0.1]; rfl)
      hss0.2.1 hss0.2.2.1 hfl env.flight_le
  have hack_x : x.seg.header.flags.ack = true := by
    show x.arrival.segment.header.flags.ack = true; rw [harr_x]; exact hack
  have hsyn_x : x.seg.header.flags.syn = false := by
    show x.arrival.segment.header.flags.syn = false; rw [harr_x]; exact hsyn
  have hak_x : x.seg.header.ack = (sndState inc.agreed (proj (entries inc.log))).una := by
    show x.arrival.segment.header.ack = (sndState inc.agreed inc.proto).una
    rw [harr_x, hak, env.snd_una]
  have huna1 : (sndState inc.agreed (proj (entries inc.log) ++ [.received x])).una = y := by
    change (sndState inc.agreed (inc.proto ++ [.received x])).una = y
    rw [TcpLayerTopDataGeneralGo.sndState_una_snoc_rx_at_una inc.agreed inc.proto x hak_x,
      env.snd_una]
  obtain ⟨hiss1, hnxt1⟩ :=
    TcpLayerTopDataGeneralGoHost.sndState_snoc_rx_iss_nxt inc.agreed (proj (entries inc.log)) x
  have hout1 : outstanding (sndState inc.agreed (proj (entries inc.log) ++ [.received x])) y = true := by
    unfold outstanding at hout0 ⊢
    have hbaseUna : (sndState inc.agreed (proj (entries inc.log))).una = y := env.snd_una
    rw [hiss1, hnxt1, huna1]
    rw [hbaseUna] at hout0
    exact hout0
  have hzw0_eq : zeroWindowRegime inc.agreed (proj (entries inc.log)) = decide (c.send.window = 0#u64) :=
    zeroWindowRegime_of_row_snd_sync (laws := laws) (l := l) (nm := slotRecordId at_ c)
      hmatch0.snd_sync hft (by rw [hest]; intro h; cases h) hiu env.una_le_max
  have hzw1_eq : zeroWindowRegime inc.agreed (proj (entries inc.log ++ [Entry.received x m])) =
      decide (c'.send.window = 0#u64) := by
    have hadz := adoptedZero_of_snd_sync (laws := laws) (l1 := l') (nm' := slotRecordId at_ c')
      (inc := inc) (x := x) (m := m) hsnd1 hft' (by rw [t_st]; intro h; cases h)
      hiu' (Nat.le_of_lt hfl')
    rw [TcpLayerTopHandshakePreEstRxTrace.proj_snoc_rx]
    unfold zeroWindowRegime
    rw [hsa1, Bool.true_and]
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact hadz
  have hentries : entries (procInc inc (Entry.received x m :: rs)).log =
      (entries inc.log ++ [Entry.received x m]) ++ rs := by
    rw [TcpLayerTopDataGeneralGoLog.procInc_entries]; simp
  have hagreed : (procInc inc (Entry.received x m :: rs)).agreed = inc.agreed := rfl
  have hout1' : outstanding (sndState inc.agreed (proj (entries inc.log ++ [Entry.received x m]))) y = true := by
    rwa [TcpLayerTopHandshakePreEstRxTrace.proj_snoc_rx]
  obtain ⟨hstall_rs, hprobe_rs⟩ :=
    retrans_obs_append_quiet inc.agreed (entries inc.log ++ [Entry.received x m]) rs y hrs hout1'
  obtain ⟨_, hstall_rx, hprobe_rx, _, _⟩ :=
    TcpLayerTopDataProcRetransObs.retrans_obs_snoc_received inc.agreed (entries inc.log) x m
  rw [hagreed, hentries, hy']
  by_cases hz : c.send.window = 0#u64 ∨ c'.send.window = 0#u64
  · obtain ⟨huna_s, hprobe_s, hr1_s, hos_s⟩ := hzero_case hz
    have hzeroNow : (zeroWindowRegime inc.agreed (proj (entries inc.log)) ||
        zeroWindowRegime inc.agreed (proj (entries inc.log ++ [Entry.received x m]))) = true := by
      rw [hzw0_eq, hzw1_eq]
      rcases hz with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hstall_rs, hprobe_rs, hstall_rx y, hprobe_rx y]
    rw [TcpLayerTopHandshakePreEstRxTrace.proj_snoc_rx] at hzeroNow
    simp only [hout1, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      hack_x, hact_x, beq_self_eq_true, Bool.true_and, hzeroNow, Bool.or_true]
    refine ⟨by rw [huna_s, hxt], fun _ => by rw [hos_s, huna_s], fun _ => by rw [hprobe_s]; simp,
      fun hr1 => by rw [hr1_s] at hr1; cases hr1⟩
  · simp only [not_or] at hz
    obtain ⟨hw0, hw1⟩ := hz
    obtain ⟨hret_eq, hos_eq⟩ := hnz_case hw0 hw1
    have hzw0 : zeroWindowRegime inc.agreed (proj (entries inc.log)) = false := by
      rw [hzw0_eq]; exact decide_eq_false hw0
    have hzw1 : zeroWindowRegime inc.agreed (proj (entries inc.log ++ [Entry.received x m])) = false := by
      rw [hzw1_eq]; exact decide_eq_false hw1
    have hzeroNow : (zeroWindowRegime inc.agreed (proj (entries inc.log)) ||
        zeroWindowRegime inc.agreed (proj (entries inc.log ++ [Entry.received x m]))) = false := by
      rw [hzw0, hzw1]; rfl
    have huna_ne_false : ((sndState inc.agreed (proj (entries inc.log))).una !=
        (sndState inc.agreed (proj (entries inc.log) ++ [.received x])).una) = false := by
      rw [huna1]
      change ((sndState inc.agreed inc.proto).una != y) = false
      rw [env.snd_una]; exact bne_self_eq_false _
    have hret0 := hmatch0.retrans_sync hft hfl
    rw [hstall_rs, hstall_rx y]
    rw [TcpLayerTopHandshakePreEstRxTrace.proj_snoc_rx] at hzeroNow
    simp only [hout1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hack_x, hact_x,
      beq_self_eq_true, Bool.true_and, hzeroNow, huna_ne_false, Bool.false_or]
    refine ⟨by rw [hret_eq]; exact hret0.1,
      fun hon => by rw [hos_eq, hret_eq]; exact hret0.2.1 (t_idle.symm.trans hon),
      fun h0 => (hw1 h0).elim,
      fun hr1 hrep' => ?_⟩
    rw [hret_eq] at hr1
    have hrep1 := (TcpLayerTopDataProcSnd.settings_observers_snoc_process_open inc.agreed
      tcpEndpointConfig (entries inc.log) x m hact_x hsyn_x hmatch0.not_ended).2.2.2.2.2.1
    have hrep2 : reportsOn tcpEndpointConfig ((entries inc.log ++ [Entry.received x m]) ++ rs) =
        reportsOn tcpEndpointConfig (entries inc.log ++ [Entry.received x m]) := by
      unfold reportsOn settingsNow
      rw [Settings.read_append]
      apply congrArg Settings.reports
      apply Settings.read_of_noSettings
      intro e he
      rcases hrs e he with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
    rw [hrep2, hrep1] at hrep'
    obtain ⟨k, t, hstall, hreach, hget⟩ := hret0.2.2.2 hr1 hrep'
    have hk_lt1 : k < (entries inc.log ++ [Entry.received x m]).length :=
      Nat.lt_trans hstall.1 (by simp)
    refine ⟨k, t, ?_, ?_, ?_⟩
    · exact sameStall_append_quiet inc.agreed (entries inc.log ++ [Entry.received x m]) rs k y hrs
        (sameStall_snoc_received inc.agreed (entries inc.log) x m k y hstall env.snd_una huna1 hout1 hsa0 hsa1
          hzw0 (by rwa [TcpLayerTopHandshakePreEstRxTrace.proj_snoc_rx] at hzw1))
    · rw [List.take_append_of_le_length (Nat.le_of_lt hk_lt1),
        List.take_append_of_le_length (Nat.le_of_lt hstall.1)]
      exact hreach
    · rw [List.getElem?_append_left hk_lt1, List.getElem?_append_left hstall.1]
      exact hget

/-- Strengthened `same_ack_ecn_sync_third` requiring `hclock` ONLY when `eceCut c sg` holds
(rather than `eceBlock c sg = true`). -/
theorem same_ack_ecn_sync_third_cut {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg x.seg)
    (hrst : x.seg.header.flags.rst = false) (hsyn : x.seg.header.flags.syn = false)
    (hack : x.seg.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hfin : x.seg.header.flags.fin = false) (hverd : rxVerd c x.seg = .accept)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hak : x.seg.header.ack = UInt32.ofNat c.send.una.val)
    (hiu : c.send.iss.val < c.send.una.val)
    (hact : x.d.action = .process) (hceh : x.d.ceHonored = (ce && ecnOn c))
    (hxt : x.t = c.now.val)
    (hestL1 : established inc.agreed (inc.proto ++ [.received x]) = true)
    (hoff : c.agreed.ecn = .Off → c.ecn.ece_owed = false)
    (hclock : eceCut c sg → c.now.val + c.rtt.rto.val < seq.FAR.val)
    (hthird : SameAckFirst c sg) :
    Fld.ecn_sync.holds lwB lwE l' nm' c'
      (procInc inc (Entry.received x m ::
        TcpLayerTopDataGeneralGoReact.lossSuffix c c' x.t (ecnOn c))) := by
  refine same_ack_ecn_sync_slice_cut lwB lwE env hm hwf hruns hroom hle hedge hseg hrst hsyn hack hgo
    hrun hest hrfin hnoKept hfin hverd hbytes hak hiu hact hceh hxt hestL1
    (TcpLayerTopDataGeneralGoSameAckReact.lossSuffix_quiet c c' x.t _) ?_ hoff hclock
  cases hon : ecnOn c
  · left
    have hoff' : c.agreed.ecn = .Off := by
      unfold ecnOn at hon; cases h : c.agreed.ecn <;> simp_all
    refine ⟨rfl, fun hc => ?_, fun _ => hoff'⟩
    have := hc.1
    unfold eceBlock at this
    rw [hon] at this; cases this
  · right
    have hon' : c.agreed.ecn = .On := by
      unfold ecnOn at hon; cases h : c.agreed.ecn <;> simp_all
    have hsig : congestionSignal inc.agreed (entries inc.log ++ Entry.received x m ::
        [Entry.lossDetected x.t (UInt32.ofNat c.send.una.val),
          Entry.congestion x.t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
            c'.congestion.mss.val⟩]) = true := by
      unfold congestionSignal
      rw [show entries inc.log ++ Entry.received x m ::
          [Entry.lossDetected x.t (UInt32.ofNat c.send.una.val),
            Entry.congestion x.t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
              c'.congestion.mss.val⟩] =
          (entries inc.log ++ [Entry.received x m]) ++
            Entry.lossDetected x.t (UInt32.ofNat c.send.una.val) ::
              [Entry.congestion x.t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
                c'.congestion.mss.val⟩] by simp,
        TcpLayerTopDataProcTail.lastTrigger_append_head_react _ _ _ rfl
          (fun e he => by rw [List.mem_singleton] at he; rw [he]; rfl)]
    exact ⟨[Entry.lossDetected x.t (UInt32.ofNat c.send.una.val),
      Entry.congestion x.t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
        c'.congestion.mss.val⟩], x.t, rfl, Or.inr ⟨hthird, hon'⟩, hsig⟩

/-- **Discharged third-duplicate-ACK `ProcOut` + `ContainsEstimate` producer**:
discharges `Fld.retrans_sync` (`same_ack_retrans_sync_any`) and `hrtimer_armed`
(`retrans_timer_ge_lastSend_of_timer_eq` when `¬ eceCut c sg` and `same_ack_rtimer_armed_of_clock`
when `eceCut c sg`) **100% unconditionally**, and narrows `hclock` to
`eceCut c sg → c.now.val + c.rtt.rto.val < seq.FAR.val`. -/
theorem est_same_ack_third_procOut_of_cut_clock {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l) (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords (runsLaw laws) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hrecv : Received net (tcpOcts bytes.val) (.accept arv.segment))
    (hdec : fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded))
    (hsg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (harv : arv.segment = takeSeg hdec)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hce : ce = true → arv.ce = true)
    (hce_back : arv.ce = true → c.agreed.ecn = .On → ce = true)
    (hnet : network inc.pair = some net)
    (hloc : m.localAddress = inc.pair.localSocket.address)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hrr_none : arv.returnRoute = none)
    (hingress : Lookup.discardsIngress arv = false)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true) (hfin : arv.segment.header.flags.fin = false)
    (hurg : arv.segment.header.flags.urg = false)
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c) (hverd : rxVerd c arv.segment = .accept)
    (hak : arv.segment.header.ack = UInt32.ofNat c.send.una.val)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hthird : sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
      TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window)
    (hclk : s.clock.val ≤ s'.clock.val) (hnow' : c.now.val ≤ s'.clock.val)
    (hclock : eceCut c sg → c.now.val + c.rtt.rto.val < seq.FAR.val) :
    let x := openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c)
      (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len)) none
    let rs := lossSuffix c c' c.now.val (ecnOn c)
    let inc' := procInc inc (Entry.received x m :: rs)
    ProcOut mem laws config key s' cs l
      ((tcpHostForm config.receive_bytes key).clock l now)
      at_ c c' init inc x m (rs.map (reactCall (slotRecordId at_ c))) inc' none ∧
    RttSpec.Precision.ContainsEstimate (RttProofs.tcp c'.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto inc'.agreed (entries inc'.log)).estimate := by
  intro x rs inc'
  obtain ⟨hrecv0, hrep0⟩ := takeSeg_spec hdec
  rw [← harv] at hrecv0 hrep0
  obtain ⟨hseg, hbytes, hdata, -⟩ := segRel_of_take hdec hsg hrecv0 hrep0
  have hdisc0 : (discardsSyn arv ||
      (arv.segment.header.flags.syn && (TcpSegmentRfc.netOf netR).localGroup)) = false := by
    rw [hsyn] at hdisc ⊢; simpa using hdisc
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      sameUna, sameMax, -, -, -, -, -, -, -, t_est⟩ :=
    TcpLayerTopDataGeneralGoHost.go_slice_tail_owes (config := config) (key := key)
      hRows hslot hmatch0 env hrecv0 hseg hdisc0 hce hrst hsyn hack hgo hrun hest hrfin hnoKept
      hfin hverd hak hurg hce_back hbytes hdata none (fun _ _ hs => nomatch hs)
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hrb := open_go_records_bundle (now := now) (bts := tcpOcts bytes.val) (arv := arv)
    (m := m) (sg := sg) hrel hR hRows hslot (by simp [IsOpenDataState, hest]) hcs_nm hmatch0 hrec
    hnet hsyn
  have timerWf := hRows.slot_wf at_ c hslot
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, recvLe, -, -, recvLimit, -, -, -, -, -, -,
    -, -, -, -, -, recvRoom, -⟩ := timerWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  have oldSynAcked : c.send.iss.val < c.send.una.val := by
    have states := (hRows.syn_una_iss_sync at_ c hslot hft).2
    by_contra notPast
    have same : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by have := env.iss_le_una; omega)
    rcases states same with h0 | h0 | h0 | h0 <;> rw [hest] at h0 <;> cases h0
  have hss0 := hmatch0.snd_sync hft (Nat.lt_of_lt_of_le oldSynAcked env.una_le_max)
  have hestL : established inc.agreed inc.proto = true := by
    unfold established; rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true oldSynAcked]; rfl
  obtain ⟨_, -, -, _, hdup_eq, hfast_iff, -⟩ := hmatch0.cong_sync hft hestL
  have ⟨_, _, _, _, hnf0, hdup2, _⟩ := hthird
  have hno_ep : (lossEpisode inc.agreed (entries inc.log)).1 = none := by
    cases hep : (lossEpisode inc.agreed (entries inc.log)).1 with
    | none => rfl
    | some p =>
      exfalso
      exact hnf0 (hfast_iff.mpr (Or.inr (by simp [hep])))
  have hdup2v : c.congestion.duplicate_acks.val = 2 := by rw [hdup2]
  have hdup_lt3 : dupAcks inc.agreed (entries inc.log) < 3 := by
    have hd := hdup_eq (by omega)
    omega
  have hnewreno := hrb.newreno (Nat.lt_trans oldSynAcked hthird.2.1)
  have hlimited := hrb.limited hestL hno_ep hdup_lt3
  have hsmssCap : ∀ q0, c.congestion.mss.val ≤
      smssCap (tcpLocalConfigOf config.receive_bytes key) net inc.agreed
        (entries inc.log ++
          [Entry.received (openRx c c.now.val (tcpOcts bytes.val) arv .process
            (ce && ecnOn c) q0 none) m]) := by
    intro q0
    simpa [headEs, optEntry] using hrb.smss_cap hestL hrr_none (ce && ecnOn c) none none none q0
  obtain ⟨view, -, -, -, -, -, -⟩ :=
    TcpLayerTopDataGeneralGoHost.go_slice_ack_view_with_retransmit (bufLaw laws) (runsLaw laws)
      env hmatch0 timerWf.1 timerWf.2.2.2.2.2.2.2.1 recvRoom recvLe (by omega) hseg hrst hsyn hack
      hgo hrun hest hrfin (Or.inl hnoKept) hfin hverd hbytes
  simp only [ackView, Prod.mk.injEq] at view
  have hc2 : lossSuffix c c2 c.now.val (ecnOn c) = lossSuffix c c' c.now.val (ecnOn c) := by
    unfold lossSuffix; rw [view.2.2.2.2.1]
  have hmem : inc ∈ cs (slotRecordId at_ c) := by
    rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have htime : ∀ y ∈ entries inc.log, y.time ≤ c.now.val := by
    have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
      intro ev hev te hte
      have h1 := hrel.clock_inv.host_time_le ev hev te hte
      have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes key).clock l now := by
        rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
      rw [hnow]; omega
    exact TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc hmem
  have hstep : ∀ q0 (optUrg : Option Nat),
      ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
        (entries inc.log ++
          Entry.received (openRx c c.now.val (tcpOcts bytes.val) arv .process
            (ce && ecnOn c) q0 none) m ::
          optEntry optUrg (fun n => Entry.report c.now.val (.urgent n)))
        rs := by
    intro q0 optUrg
    show ReactionStep _ _ _ _ _ _ (lossSuffix c c' c.now.val (ecnOn c))
    rw [← hc2]
    exact TcpLayerTopDataGeneralGoReact.go_slice_third_duplicate_step config.receive_bytes key
      net (bufLaw laws) (runsLaw laws) env hmatch0 hest oldSynAcked hrfin
      timerWf.2.2.2.2.2.2.2.1 hgo hseg rfl hverd hack hsyn hfin hak hthird.1 hthird.2.1
      hthird.2.2 htime (ecnOn c) optUrg hnewreno hlimited (hsmssCap q0)
  have timer := TcpLayerTopDataGeneralGoSameAck.same_ack_retransmit
    (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.1 timerWf.2.2.2.2.2.2.2.1 recvRoom recvLe
    (by omega) hseg hrst hsyn hack hgo hrun hest hrfin hnoKept hfin hverd hbytes sameUna
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hret_no_cut⟩ :=
    same_ack_ecn_row (x := x) (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.1
      timerWf.2.2.2.2.2.2.2.1 recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun hest hrfin
      hnoKept hfin hverd hbytes hak
  have hunack := TcpLayerTopDataGeneralGoSameAck.go_slice_unack
    (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.1 timerWf.2.2.2.2.2.2.2.1 recvRoom recvLe
    (by omega) hseg hrst hsyn hack hgo hrun hest hrfin hnoKept hfin hverd hbytes
  let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m ::
    rs.map (reactCall (slotRecordId at_ c))
  have hrtimer1 : Fld.retrans_timer_ge_lastSend.holds (bufLaw laws) (runsLaw laws)
      (l ++ [procEv (slotRecordId at_ c) inc.pair x m]) (slotRecordId at_ c') c'
      (procInc inc [Entry.received x m]) := by
    by_cases hcut : eceCut c sg
    · exact TcpLayerTopDataGeneralGoSameAck.same_ack_retrans_timer_ge_lastSend hmatch0 hft
        (hno := synRtoReinit_false_of_established _ (show established inc.agreed inc.proto = true by
          unfold established
          rw [env.peer_syn, (hmatch0.snd_sync hft (Nat.lt_of_lt_of_le oldSynAcked env.una_le_max)).2.2.2.1,
            decide_eq_true oldSynAcked]
          rfl))
        (TcpLayerTopDataGeneralGoLog.procInc_entries inc _) rfl sameUna sameMax timer
        (same_ack_rtimer_armed_of_clock hrel hR hcs_nm hmatch0 env hnow hest oldSynAcked (hclock hcut))
    · exact retrans_timer_ge_lastSend_of_timer_eq hmatch0 hft
        (TcpLayerTopDataGeneralGoLog.procInc_entries inc _) rfl sameUna sameMax (hret_no_cut hcut)
        (synRtoReinit_false_of_established _ (show established inc.agreed inc.proto = true by
        unfold established
        rw [env.peer_syn, (hmatch0.snd_sync hft (Nat.lt_of_lt_of_le oldSynAcked env.una_le_max)).2.2.2.1,
          decide_eq_true oldSynAcked]
        rfl))
  have hallow1 : Fld.ack_allowance_sync.holds (bufLaw laws) (runsLaw laws)
      (l ++ [procEv (slotRecordId at_ c) inc.pair x m]) (slotRecordId at_ c') c'
      (procInc inc [Entry.received x m]) :=
    TcpLayerTopDataGeneralGoSameAck.same_ack_ack_allowance_sync (x := x) hmatch0 hft
      (by rw [hest]; intro h0; cases h0)
      (by rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc]; simp [proj]) rfl rfl hunack
  have hest1 : established (procInc inc [Entry.received x m]).agreed
      (procInc inc [Entry.received x m]).proto = true := by
    show established inc.agreed _ = true
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc,
      show proj ([] : List (Entry Msg)) = [] from rfl, List.append_nil]
    exact t_est
  have hkept := react_kept (slotRecordId at_ c') (l ++ [procEv (slotRecordId at_ c) inc.pair x m])
    (procInc inc [Entry.received x m]) (rs.map (reactCall (slotRecordId at_ c))) rs
    (lossSuffix_quiet c c' c.now.val (ecnOn c)) hest1
  have hsplit : inc' = TcpLayerTopFrame.Inc.appendOwn (procInc inc [Entry.received x m]) (rs.map Ev.entry) :=
    procInc_cons_split inc _ _
  have hl1 : l' = (l ++ [procEv (slotRecordId at_ c) inc.pair x m]) ++
      rs.map (reactCall (slotRecordId at_ c)) := by simp [l']
  have hrtimer : Fld.retrans_timer_ge_lastSend.holds (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ c') c' inc' := by
    rw [hsplit, hl1]
    exact react_frame .retrans_timer_ge_lastSend (by decide)
      (fun o ho => hkept o (by simp only [Fld.logReads, List.mem_singleton] at ho; subst ho; decide))
      hrtimer1
  have hallow : Fld.ack_allowance_sync.holds (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ c') c' inc' := by
    rw [hsplit, hl1]
    exact react_frame .ack_allowance_sync (by decide)
      (fun o ho => hkept o (by
        simp only [Fld.logReads, List.mem_cons, List.mem_nil_iff, or_false] at ho
        rcases ho with rfl | rfl <;> decide))
      hallow1
  have hbudget : c'.send_cold.ep_seg_budget.val ≤
      max (outstandingSegments inc.agreed (entries inc.log ++ [Entry.received x m]) / 2) 1 := by
    refine third_budget_of_gt_one (fun hgt => ?_)
    obtain ⟨hpos, hb⟩ := TcpLayerTopDataGeneralGoSameAckCong.same_ack_third_budget
      (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.1 timerWf.2.2.2.2.2.2.2.1 recvRoom recvLe
      (by omega) hseg hrst hsyn hack hgo hrun hest hrfin hnoKept hfin hverd hbytes hak hthird hgt
    have hissSome : (sndState inc.agreed (proj (entries inc.log))).iss.isSome = true := by
      change (sndState inc.agreed inc.proto).iss.isSome = true
      simp only [(TcpLayerTopDataGeneralGoAckSeq.snd_una_nxt hmatch0 hft
        (Nat.lt_of_lt_of_le oldSynAcked env.una_le_max)).1, Option.isSome_some]
    have hcov := flight_le_outstandingSegments hrec.1.flight_cover hft hissSome env.snd_una
      env.snd_nxt (by have := env.flight_le; omega) env.iss_le_una
    rw [outstandingSegments_snoc_received_at_una inc.agreed (entries inc.log) x m
      (hak.trans env.snd_una.symm)]
    exact Nat.le_trans hb (TcpProtoSpec.recovery_budget_le_of_segment_coverage hpos hcov)
  have hcong : Fld.cong_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' :=
    TcpLayerTopDataGeneralGoSameAckCong.same_ack_cong_sync_slice_third (bufLaw laws) (runsLaw laws)
      env hmatch0 timerWf.1 timerWf.2.2.2.2.2.2.2.1 recvRoom recvLe (by omega) hseg hrst hsyn hack
      hgo hrun hest hrfin hnoKept hfin hverd hbytes oldSynAcked rfl hak hthird (ecnOn c) hnewreno
      hbudget
  have hkarn : Fld.karn_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' := by
    show Fld.karn_sync.holds _ _ _ _ _ (procInc inc (Entry.received x m :: lossSuffix c c' c.now.val (ecnOn c)))
    rw [← hc2]
    exact TcpLayerTopDataGeneralGoReact.same_ack_karn_third (optUrg := none) (reduced := ecnOn c)
      (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.1 timerWf.2.2.2.2.2.2.2.1 recvRoom recvLe
      (by omega) hseg hrst hsyn hack hgo hrun hest hrfin hnoKept hfin hverd hbytes hak
      hthird.1 hthird.2.1 hthird.2.2
  have hecn : Fld.ecn_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' :=
    same_ack_ecn_sync_third_cut (bufLaw laws) (runsLaw laws) env
      hmatch0 timerWf.1 timerWf.2.2.2.2.2.2.2.1 recvRoom recvLe (by omega) hseg hrst hsyn hack hgo
      hrun hest hrfin hnoKept hfin hverd hbytes hak oldSynAcked rfl rfl rfl t_est
      hrb.ecn_off_quiet hclock hthird
  have howed : Fld.owed_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' :=
    TcpLayerTopDataGeneralGoSameAckFields.same_ack_owed_sync_slice (bufLaw laws) (runsLaw laws) env
      hmatch0 timerWf.1 timerWf.2.2.2.2.2.2.2.1 recvRoom recvLe (by omega) hseg hrst hsyn hack hgo
      hrun hest hrfin hnoKept hfin hverd hbytes hak rfl hverd (lossSuffix_quiet c c' _ _)
  have halive : Fld.alive_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' :=
    est_proc_alive_sync (l' := l') (x := x) (m := m) (es := rs) hR hRows hslot hcs_nm hmatch0
      hrec.2.1 env hseg hrst hsyn hack hgo hrun hest hrfin (Or.inl hnoKept) hfin hverd hbytes rfl rfl rfl
      (fun e he => quietReact_react (lossSuffix_quiet c c' c.now.val (ecnOn c) e he))
  have hretrans : Fld.retrans_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' :=
    same_ack_retrans_sync_any (l' := l') (x := x) (m := m) (rs := rs) hR hRows hslot hcs_nm hmatch0
      env hseg hrst hsyn hack hgo hrun hest hrfin hnoKept hfin hverd hbytes hak rfl rfl rfl
      (lossSuffix_quiet c c' c.now.val (ecnOn c))
  obtain ⟨hout, hcont⟩ := est_same_ack_procOut_react (s' := s')
    hrel hR hRows hNB hDue hslot hcs_nm hmatch0 env hnow hrecv hdec hsg harv hdisc hce hce_back
    hnet hloc hdst hsrc hret hingress hrst hsyn hack hfin hurg hest hrfin hnoKept hverd hak hgo
    hrun hrb.old_deadlines (lossSuffix_quiet c c' c.now.val (ecnOn c))
    (fun e he => ((TcpLayerTopDataGeneralGoReact.lossSuffix_reaction c c' c.now.val (ecnOn c)) e he).2)
    hstep rfl rfl rfl hclk hnow'
    (open_fields hcong hecn howed halive hallow hretrans hkarn hrtimer)
  exact ⟨hout, hcont hrb.w_rtt_contained⟩

open TcpLayerArrive (bind_ok_inv ok_inj) in
open TcpLayerTopDataGeneralGoAdvEcn (TailKeep advance_una_inner_hold enter_sack_recovery_tk
  take_window_tk zwp_acked_tk) in
/-- **`adv_ecn_walk` when `¬ eceCut c seg`**: `handle_ece` is a no-op (`self2 = self1`), so
`c2.ecn = c.ecn` and `c.now.val + c.rtt.rto.val < seq.FAR.val` is **not** needed at all. -/
theorem adv_ecn_walk_nocut {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    (hcms : ColdMaskSound c) (hsend_buf : RingWf lwB c.send_buffer)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.send.una.val c.send.max.val)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hmlim : c.send.max.val < seq.LIMIT.val)
    (hwfc : CongestionWf c.congestion c.cc.cubic)
    (hvalid : (RttProofs.config c.rtt_config).Valid) (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hflight : c.send.max.val - c.send.una.val ≤ 1073741826)
    (hest : c.state = .Established) (hiu : c.send.iss.val < c.send.una.val)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una seg.ack = ok ack)
    (hadv : c.send.una.val < ack.val) (hle : ack.val ≤ c.send.max.val)
    (hnc : ¬ eceCut c seg) :
    c2.ecn = c.ecn ∧
    (c.ecn.timer_hold = true →
      (c.timers.retransmit ≠ seq.FAR → c.timers.retransmit.val ≤ c2.timers.retransmit.val) ∧
      (core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c2)).val ≤
        c2.timers.retransmit.val ∧
      (c2.timers.retransmit = core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c2) ∨
        c2.timers.retransmit ≠ seq.FAR)) := by
  have hlim : c.send.una.val < seq.LIMIT.val := by omega
  have hest' : c.incarnation.state = .Established := hest
  obtain ⟨low, lowRun, lowVal⟩ := TcpLayerTopCloseArriveSyncSpec.seq_sub0_spec c.send.una
    c.send.max_window
  have inside : ((ack < low) || (ack > c.send.max)) = false := by
    have below : ¬ ack < low := by change ¬ ack.val < low.val; omega
    have above : ¬ ack > c.send.max := by change ¬ c.send.max.val < ack.val; omega
    simp [below, above]
  have notSynReceived : c.state ≠ .SynReceived := by rw [hest]; intro h; cases h
  have notInitial : ¬ (c.send.una = c.send.iss ∧ c.send.una.val < ack.val) := by
    rintro ⟨same, _⟩; rw [same] at hiu; exact Nat.lt_irrefl _ hiu
  obtain ⟨wrapper, _⟩ := TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_accept_spec
    iR iM eR eM c seg sack sack_len ack low hlift lowRun inside notSynReceived
  rw [wrapper notInitial] at hgo
  unfold arrive.Conn.accept_ack at hgo
  obtain ⟨i, -, hgo⟩ := bind_ok_inv hgo
  obtain ⟨offered, -, hgo⟩ := bind_ok_inv hgo
  obtain ⟨mw, -, hgo⟩ := bind_ok_inv hgo
  rw [hest'] at hgo
  simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hgo
  obtain ⟨⟨s1, b1⟩, hs1, hgo⟩ := bind_ok_inv hgo
  have hs1e : s1 = c.agreed.sack := by
    cases hk : c.agreed.sack <;> rw [hk] at hs1 <;> exact (Prod.mk.inj (ok_inj hs1)).1.symm
  subst hs1e
  obtain ⟨⟨self1, newSack⟩, h1, hgo⟩ := bind_ok_inv hgo
  simp only [uncurry_apply_pair] at hgo
  have hself1 : self1.ecn = c.ecn ∧ self1.timers = c.timers ∧ self1.congestion = c.congestion ∧
      self1.send.una = c.send.una ∧ self1.send.max = c.send.max ∧ self1.send.iss = c.send.iss ∧
      self1.now = c.now ∧ self1.rtt = c.rtt ∧ self1.rtt_config = c.rtt_config ∧
      self1.agreed.ecn = c.agreed.ecn ∧ self1.cc = c.cc ∧ self1.state = .Established ∧
      self1.send_buffer = c.send_buffer ∧ ColdMaskSound self1 ∧
      TcpLayerSackInv.RunsInv lwE self1.sacked self1.send.una.val self1.send.max.val := by
    split at h1
    · obtain ⟨⟨learned, row1⟩, ingested, h1⟩ := bind_ok_inv h1
      obtain ⟨_, _, _, _, hrun, hinv, -, -, hsound⟩ :=
        TcpLayerTopCloseArriveAckSpec.ingest_sack_blocks_total_spec iR iM eR eM lwE
          ({ c with
            incarnation.state := conn.State.Established,
            incarnation.agreed := { c.agreed with sack := c.agreed.sack },
            incarnation.send := { c.send with max_window := mw } } : conn.Conn B E)
          sack sack_len _ hsacked hlim
      rw [hrun] at ingested
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj ingested)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h1)
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsound, hinv⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h1)
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, hsacked⟩
      rw [← hest']; exact hcms
  obtain ⟨e1ecn, e1tim, e1cong, e1una, e1max, e1iss, e1now, e1rtt, e1cfg, e1agr, e1cc, e1st,
    e1buf, e1cms, e1runs⟩ := hself1
  obtain ⟨⟨e, b2⟩, he, hgo⟩ := bind_ok_inv hgo
  have hee : e = self1.agreed.ecn ∧ (b2 = true ↔ self1.agreed.ecn = .On) := by
    cases hk : self1.agreed.ecn <;> rw [hk] at he <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj he) <;> simp
  obtain ⟨hee1, hee2⟩ := hee
  subst hee1
  have hs1eta : ({ self1 with incarnation.agreed := { self1.agreed with ecn := self1.agreed.ecn } } :
      conn.Conn B E) = self1 := rfl
  obtain ⟨b3, hb3, hgo⟩ := bind_ok_inv hgo
  rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at hb3
  have hb3e := (ok_inj hb3).symm
  subst hb3e
  have hblock : eceBlock c seg = (b2 && ((seg.flags &&& arrive.ECE) != 0#u8)) := by
    unfold eceBlock
    congr 1
    cases hk : b2
    · cases hc' : c.agreed.ecn
      · simp [ecnOn, hc']
      · exfalso
        have := hee2.mpr (by rw [e1agr, hc'])
        rw [hk] at this; cases this
    · have := hee2.mp hk
      rw [e1agr] at this
      simp [ecnOn, this]
  obtain ⟨self2, h2, hgo⟩ := bind_ok_inv hgo
  rw [hs1eta] at h2
  have hs2eq : self1 = self2 := by
    split at h2
    · rename_i hb
      have hbc : eceBlock c seg = true := hblock.trans hb
      have hg : eceGuard c := by by_contra hng; exact hnc ⟨hbc, hng⟩
      have hg1 : self1.incarnation.send.una.val < self1.incarnation.ecn.reduced_until.val ∨
          self1.incarnation.send.max.val ≤ self1.incarnation.ecn.reduced_until.val := by
        change self1.send.una.val < self1.ecn.reduced_until.val ∨
          self1.send.max.val ≤ self1.ecn.reduced_until.val
        rw [e1una, e1max, e1ecn]; exact hg
      exact ((TcpLayerSackEcn.handle_ece_rfc iR iM eR eM self1 self2 h2).1 hg1).symm
    · exact ok_inj h2
  subst hs2eq
  have hwf1 : CongestionWf self1.congestion self1.cc.cubic := by rw [e1cong, e1cc]; exact hwfc
  obtain ⟨self3, h3, hgo⟩ := bind_ok_inv hgo
  have hadv3 : ((self1.incarnation.send.una < ack) && (ack <= self1.incarnation.send.max)) =
      true := by
    rw [show self1.incarnation.send.una = c.incarnation.send.una from e1una,
      show self1.incarnation.send.max = c.incarnation.send.max from e1max]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hadv, hle⟩
  simp only [hadv3, ↓reduceIte] at h3
  have hu2 : self1.incarnation.send.una.val = c.send.una.val := congrArg UScalar.val e1una
  have hpow : 4294967296 ≤ 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> omega
  obtain ⟨d1, _, d3⟩ := advance_una_inner_hold lwB lwE h3 e1cms
    (by rw [e1buf]; exact hsend_buf) e1runs
    (by rw [e1iss]; exact hiss_lo) (by rw [e1iss]; omega)
    (by rw [e1iss, e1una]; exact Nat.le_of_lt hiu) (by rw [e1una]; exact hadv)
    (by rw [e1max]; exact hle) (by rw [e1max]; omega) hwf1
    (by rw [e1cfg]; exact hvalid) (by rw [e1rtt]; exact hbound)
    (by omega)
  have advanceFrame := TcpLayerArrive.advance_una_inner_frame iR iM eR eM _ _ _ _ _ h3
  have hst3 : self3.state = .Established := advanceFrame.2.1.trans e1st
  obtain ⟨entered, entryRun, hgo⟩ := bind_ok_inv hgo
  have e9 : TailKeep self3 entered ∧ entered.state = self3.state := by
    split at entryRun
    · split at entryRun
      · split at entryRun
        · exact enter_sack_recovery_tk entryRun
        · rw [← ok_inj entryRun]; exact ⟨TailKeep.refl _, rfl⟩
      · rw [← ok_inj entryRun]; exact ⟨TailKeep.refl _, rfl⟩
    · rw [← ok_inj entryRun]; exact ⟨TailKeep.refl _, rfl⟩
  have hrest : TailKeep entered c2 := by
    have enteredState : entered.state = .Established := e9.2.trans hst3
    obtain ⟨self4, h4, hgo⟩ := bind_ok_inv hgo
    have s4 : self4.state = .Established := by
      split at h4
      · obtain ⟨_, _, h4⟩ := bind_ok_inv h4
        exact (TcpLayerArrive.take_window_frame iR iM eR eM _ _ _ _ _ _ h4).2.1.trans enteredState
      · rw [← ok_inj h4]; exact enteredState
    have e4 : TailKeep entered self4 := by
      split at h4
      · obtain ⟨_, _, h4⟩ := bind_ok_inv h4
        have k := take_window_tk h4
        exact ⟨k.1, k.2.1, k.2.2⟩
      · rw [← ok_inj h4]; exact TailKeep.refl _
    obtain ⟨self5, h5, hgo⟩ := bind_ok_inv hgo
    have e5 : TailKeep self4 self5 := by
      split at h5
      · exact zwp_acked_tk h5
      · rw [← ok_inj h5]; exact TailKeep.refl _
    obtain ⟨b4, -, hgo⟩ := bind_ok_inv hgo
    obtain ⟨self6, h6, hgo⟩ := bind_ok_inv hgo
    have e6 : TailKeep self5 self6 ∧ self6.state = self5.state := by
      split at h6
      · obtain ⟨_, _, hrun, -⟩ :=
          TcpLayerTopCloseArriveSpec.arm_idle_general_spec iR iM eR eM self5
        rw [hrun] at h6
        rw [← ok_inj h6]; exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
      · rw [← ok_inj h6]; exact ⟨TailKeep.refl _, rfl⟩
    have s5 : self5.state = .Established := by
      split at h5
      · exact (TcpLayerArrive.zwp_acked_frame iR iM eR eM _ _ h5).2.1.trans s4
      · rw [← ok_inj h5]; exact s4
    rw [TcpLayerTopDataGeneralGoAdvCong.after_ack_est hgo (by rw [e6.2]; exact s5)]
    exact (e4.trans e5).trans e6.1
  obtain ⟨k1, k2, k3⟩ := e9.1.trans hrest
  have hrto2 : TcpLayerTopCloseSpec.connRtoU64 c2 = TcpLayerTopCloseSpec.connRtoU64 self3 := by
    unfold TcpLayerTopCloseSpec.connRtoU64; rw [k3]
  refine ⟨k1.trans (d1.trans e1ecn), fun h => ?_⟩
  have hh1 : self1.ecn.timer_hold = true := by rw [e1ecn]; exact h
  obtain ⟨m1, m2, m3⟩ := d3 hh1
  rw [e1now] at m2 m3
  rw [e1tim] at m1
  rw [k2, hrto2]
  exact ⟨m1, m2, m3⟩

open TcpLayerTopDataGeneralGoSameAckFields (tailEcnCe_cwr) in
open TcpLayerTopDataGeneralGoAdvEcn (sat_ne_far) in
open TcpLayerTopDataGeneralGoAdvEcnRow (headEs_advQuiet adv_ecn_sync_row) in
/-- **Strengthened `adv_ecn_sync_slice_nocut`**: completely eliminates
`c.now.val + c.rtt.rto.val < seq.FAR.val` and narrows
`c.now.val + c'.rtt.rto.val < seq.FAR.val` to
`c.ecn.timer_hold = true → c.now.val + c'.rtt.rto.val < seq.FAR.val`. -/
theorem adv_ecn_sync_slice_nocut_of_hold_clock {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {ack : U64} {t : Nat} {optRtt optUrg : Option Nat}
    {cv : CongestionVars}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg x.seg)
    (hrst : x.seg.header.flags.rst = false) (hsyn : x.seg.header.flags.syn = false)
    (hack : x.seg.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry lwB lwE c sg)
    (hfin : x.seg.header.flags.fin = false) (hverd : rxVerd c x.seg = .accept)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hiu : c.send.iss.val < c.send.una.val)
    (hact : x.d.action = .process) (hcex : x.d.ceHonored = (ce && ecnOn c))
    (hxt : x.t = c.now.val)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val)
    (hoff : c.agreed.ecn = .Off → c.ecn.ece_owed = false)
    (hnc : ¬ eceCut c sg)
    (hclock' : c.ecn.timer_hold = true → c.now.val + c'.rtt.rto.val < seq.FAR.val)
    (hrto' : (rtoAfter tcpEndpointConfig.rto inc.agreed
      (entries inc.log ++ Entry.received x m :: (headEs t optRtt optUrg ++
        [Entry.congestion t cv]))).rto ≤ (c'.rtt.rto.val : Rat)) :
    Fld.ecn_sync.holds lwB lwE l' nm' c'
      (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++
        [Entry.congestion t cv]))) := by
  have hlog : (headEs t optRtt optUrg ++ [Entry.congestion t cv] ++
      optCwnd (decide (eceCut c sg)) t : List (Entry Msg)) =
      headEs t optRtt optUrg ++ [Entry.congestion t cv] := by
    rw [decide_eq_false hnc, TcpLayerTopDataProcBurst.optCwnd_false, List.append_nil]
  rw [← hlog]
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hestL : established inc.agreed inc.proto = true := by
    have hsynA : (sndState inc.agreed inc.proto).synAcked = true := by
      have hss := hm.snd_sync hft (by have := env.una_le_max; omega)
      rw [hss.2.2.2.1]; exact decide_eq_true hiu
    unfold established; rw [env.peer_syn, hsynA]; rfl
  obtain ⟨view, sameRtt, -, sameTimer, est2, -, -⟩ :=
    go_slice_ack_view_with_retransmit lwB lwE env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun hest hrfin hgeometry hfin hverd hbytes
  simp only [ackView, Prod.mk.injEq] at view
  obtain ⟨-, vsend, -, -, -, -, -, -, -, -, -, -, -, vst, -⟩ := view
  obtain ⟨tagr, tecn, -⟩ :=
    TcpLayerTopDataGeneralGoSameAckFields.go_slice_ecn_tail lwB lwE env hm hwf hruns hroom hle
      hedge hseg hrst hsyn hack hgo hrun hest hrfin hgeometry hfin hverd hbytes
  obtain ⟨tc1, tc2, tc3, tc4⟩ := tailEcnCe_cwr c2 sg ce
  rw [← tecn] at tc1 tc2 tc3 tc4
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> omega
  obtain ⟨ack', step, actual, selected, liftAck, outside, inside, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec
      iR iM eR eM lwB lwE c sg sack sack_len env.state env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded flight
  rw [hgo] at selected
  obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  subst sameStep sameRow
  rw [hlift] at liftAck
  obtain rfl := TcpLayerArrive.ok_inj liftAck
  have range : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn
    have h1 := (outside (by omega)).1
    cases h1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, una2, max2, -, -, -, -, -, agr2, -⟩ := inside range
  have una2' : c2.send.una = ack := by rw [una2]; simp [hadv]
  obtain ⟨wecn, w6⟩ :=
    adv_ecn_walk_nocut lwB lwE env.cold env.send_buf env.sacked env.iss_lo env.max_lim env.cong
      env.rtt_valid env.rtt_bounded env.flight_le hest hiu hgo hlift hadv range.2 hnc
  have hrto2 : TcpLayerTopCloseSpec.connRtoU64 c2 = TcpLayerTopCloseSpec.connRtoU64 c' := by
    unfold TcpLayerTopCloseSpec.connRtoU64; rw [sameRtt]
  have hfl : x.seg.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hcut_of : x.seg.header.flags.ece = true → c.agreed.ecn = .On →
      ¬ (c.send.una.val < c.ecn.reduced_until.val ∨ c.send.max.val ≤ c.ecn.reduced_until.val) →
      eceCut c sg := by
    intro hece hon hng
    refine ⟨?_, hng⟩
    unfold eceBlock ecnOn
    rw [hon, ece_bit, ← hfl]
    simp [hece]
  refine adv_ecn_sync_row hm hft (by rw [hest]; intro impossible; cases impossible)
    (Or.inl hestL) hact hsyn env.snd_una
    (by rw [vsend, una2']; exact huna') hxt (headEs_advQuiet t optRtt optUrg cv)
    (by rw [tagr, agr2]) (by rw [vsend, una2']; exact Nat.le_of_lt hadv)
    (by rw [vsend, una2']; have := env.flight_le; omega) (by rw [vsend, max2])
    ?_ hoff ?_ ?_ ?_ ?_ (by rw [hlog]; exact hrto') ?_
  · rw [tc4, hcex, hfl, wecn]
    have hon : ecnOn c2 = ecnOn c := by unfold ecnOn; rw [agr2]
    have hb : TcpLayerTopDataGeneralGo.ecnB c2.agreed.ecn = ecnOn c := by
      rw [agr2]; unfold TcpLayerTopDataGeneralGo.ecnB ecnOn; rfl
    rw [hon, hb]
  · left
    exact ⟨decide_eq_false hnc, by rw [tc1, wecn], by rw [tc2, wecn]⟩
  · intro h
    rw [tc3, wecn]; exact h
  · intro _ h hnf
    rw [sameTimer]
    exact (w6 h).1 hnf
  · intro _ h
    rw [tc3, wecn] at h
    have hc' := hclock' h
    rw [sameTimer]
    rcases (w6 h).2.2 with he | hne
    · rw [he]
      apply sat_ne_far
      rw [hrto2, TcpLayerTopDataGeneralGo.connRtoU64_val_far]
      have := Nat.min_le_left c'.rtt.rto.val seq.FAR.val
      omega
    · exact hne
  · intro _ hece hon hng _
    exact (hnc (hcut_of hece hon hng)).elim

private theorem adv_open_fields_local {P : Fld → Prop}
    (h1 : P .cong_sync) (h2 : P .ecn_sync) (h3 : P .owed_sync) (h4 : P .alive_sync)
    (h5 : P .tw_retransmit_clear) (h6 : P .settings_reads) (h7 : P .crossing_offers)
    (h8 : P .kept_fin_backed) (h9 : P .syn_recv_crossing_offer) :
    ∀ f : Fld, f ≠ .snd_sync → f ≠ .written_eq → f ≠ .send_buf_bytes →
      f ≠ .karn_sync → f ≠ .in_names → f ≠ .pair_eq → f ≠ .early_above_next →
      f ≠ .receive_mss_ok → f ≠ .listen_sync → f ≠ .syn_sent_syns → f ≠ .syn_recv_passive →
      f ≠ .syn_recv_reopened → f ≠ .syn_recv_not_resumed → f ≠ .syn_recv_listen_carried →
      f ≠ .fin_in_closing → f ≠ .syn_unacked_no_text → f ≠ .syn_ack_peer_sync →
      f ≠ .tw_una_max → f ≠ .unsent_syn_no_syns → f ≠ .ecn_setup_syn_ack →
      f ≠ .syn_probe_unanswered →
      f ≠ .sent_le_now → f ≠ .fin_sent_iff → f ≠ .no_abort_call → f ≠ .fin_called_iff →
      f ≠ .settings_sync → f ≠ .path_room → f ≠ .our_syns_ws → f ≠ .rx_ack_window_sync →
      f ≠ .not_ended → f ≠ .not_awaiting_rst → f ≠ .not_pending_abort → f ≠ .no_owed_rst →
      f ≠ .listening_eq → f ≠ .phase_eq →
      f ≠ .rcv_sync → f ≠ .recv_buf_bytes → f ≠ .recv_early_bytes → f ≠ .agreed_scaling_sync →
      f ≠ .rx_urgent_sync → f ≠ .rx_urgent_floor → f ≠ .state_sync →
      f ≠ .live_sync → f ≠ .agreed_sync → f ≠ .ts_sync → f ≠ .ack_timer_unacked →
      f ≠ .no_pending_obl → f ≠ .ack_allowance_sync → f ≠ .sent_before →
      f ≠ .rto_sync → f ≠ .retrans_timer_ge_lastSend → f ≠ .retrans_sync → f ≠ .urgent_sync →
      f ≠ .last_send_rto →
      P f := by
  intro f
  cases f <;> intros <;> first | assumption | contradiction

/-- **Strengthened `est_adv_procOut` requiring `hclock` ONLY when `c.ecn.timer_hold = true`**
(and completely eliminating `c.now.val + c.rtt.rto.val < seq.FAR.val`). -/
theorem est_adv_procOut_of_hold_clock {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {ack : U64} {tv : U32}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l) (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords (runsLaw laws) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hrecv : Received net bts (.accept arv.segment))
    (hdec : fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded))
    (hsg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hbts : bts = tcpOcts bytes.val)
    (hrep : TcpSegmentRfc.Rep decoded.options arv.segment.options)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hce : ce = true → arv.ce = true)
    (hce_back : arv.ce = true → c.agreed.ecn = .On → ce = true)
    (hnet : network inc.pair = some net)
    (hloc : m.localAddress = inc.pair.localSocket.address)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hingress : Lookup.discardsIngress arv = false)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true) (hfin : arv.segment.header.flags.fin = false)
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c) (hverd : rxVerd c arv.segment = .accept)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (htv : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv)
    (hno_ent : ¬ advEntered c c2 ack)
    (hncut : ¬ eceCut c sg)
    (hclk : s.clock.val ≤ s'.clock.val) (hnow' : c.now.val ≤ s'.clock.val)
    (hreact : ∀ q (optUrg : Option Nat),
      AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
        (openRx c c.now.val bts arv .process (ce && ecnOn c) q (sampOf c sg.stamps ack tv))
        m (rttOf c sg.stamps ack tv) optUrg
        (some ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩)
        false)
    (hclock : c.ecn.timer_hold = true → c.now.val + c'.rtt.rto.val < seq.FAR.val) :
    ∃ (c5 c6 : conn.Conn Bf Rn),
      let q := boardSeqs (boardOf ((runsLaw laws).view c6.early.rows) c6.early.len)
      let samp := sampOf c sg.stamps ack tv
      let optRtt := rttOf c sg.stamps ack tv
      let optUrg := TcpLayerTopDataGeneralGoTextUrg.urgentReport c5 c6 sg
      let cv : CongestionVars :=
        ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c) q samp
      let es := burstEs x.t optRtt optUrg (some cv) false
      let rest := advRest (slotRecordId at_ c) x.t optRtt optUrg (some cv) false []
      let inc' := procInc inc (Entry.received x m :: es)
      ProcOut mem laws config key s' cs l
        ((tcpHostForm config.receive_bytes key).clock l now)
        at_ c c' init inc x m rest inc' optUrg ∧
      RttSpec.Precision.ContainsEstimate (RttProofs.tcp c'.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto inc'.agreed (entries inc'.log)).estimate := by
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hwf := hRows.slot_wf at_ c hslot
  obtain ⟨-, -, hun_nx, -, -, -, -, -, -, -, -, -, hle, -, -, hedge, -, -, -, -, -, -,
    -, -, -, -, -, hroom, -⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  have hedge' : c.recv.edge.val < seq.LIMIT.val := Nat.lt_of_lt_of_le hedge (Nat.sub_le _ _)
  have hiu : c.send.iss.val < c.send.una.val := by
    have hne := (hRows.syn_una_iss_sync at_ c hslot hft).2
    by_contra hge
    have heq : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by have := env.iss_le_una; omega)
    rcases hne heq with h0 | h0 | h0 | h0 <;> rw [hest] at h0 <;> cases h0
  obtain ⟨hseg, hbytes, hdata, -⟩ :=
    segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep
  obtain ⟨ack', hlift', hlo, hhi⟩ := open_go_ack_lift env hgo
  rw [hlift] at hlift'
  obtain rfl := TcpLayerArrive.ok_inj hlift'
  obtain ⟨hsamp, _⟩ := open_rtt_inputs (config := config) (key := key)
    hRows hslot hmatch0 env hseg hrst hsyn hack hnet hdst hsrc hgo hlift htv
  have hrb := open_go_records_bundle (now := now) (bts := bts) (arv := arv) (m := m) (sg := sg)
    hrel hR hRows hslot (by simp [IsOpenDataState, hest]) hcs_nm hmatch0 hrec hnet hsyn
  have hmem : inc ∈ cs (slotRecordId at_ c) := by
    rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair arv (.tcb inc.pair) :=
    ⟨hingress, rfl, (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff hR hRows inc.pair).mpr
      ⟨at_, c, hslot, hft, hmatch0.pair_eq hft⟩⟩
  have hlocal : m.localAddress = net.localAddress :=
    hloc.trans (TcpLayerTopRecoverable.network_localAddress hnet).symm
  let samp := sampOf c sg.stamps ack tv
  let optRtt := rttOf c sg.stamps ack tv
  let cv : CongestionVars :=
    ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩
  have hnfr := no_further_reactions config.receive_bytes key net inc.agreed inc.start.isReopened
  have hhold := est_adv_rto_hold hRows hNB hslot hmatch0 env hseg hrst hsyn hack hgo hrun
    hest hrfin hnoKept hfin hverd hbytes hiu hlift hadv ⟨hlo, hhi⟩
  have hkarn := est_adv_karn_covered env hmatch0 hwf.1 hwf.2.2.2.2.2.2.2.1 hroom hle hedge'
    hseg hrst hsyn hack hgo hrun hest hrfin (Or.inl hnoKept) hfin hverd hbytes hiu hlift hadv hhi
  obtain ⟨c5, c6, _, _, hearly, hstep_adv⟩ :=
    TcpLayerTopDataGeneralGoAdvReact.goStep_adv (s' := s')
      hrel hR hRows hNB hDue hslot hcs_nm hmatch0 env hnow hrecv hdec hsg hbts hrep hdisc hce
      hrst hsyn hack hgo hrun hest hrfin hnoKept hfin hverd hlift hadv hce_back hnet m
      hlocal hret samp (fun q sample hs => hsamp bts (ce && ecnOn c) q sample hs)
      (fun q => connectionPortsOk_snoc_rx hR hmatch0.in_names hmem ⟨hdst, hsrc⟩)
      ⟨hdst, hsrc, hloc⟩ hdispatch hrb.old_deadlines optRtt (some cv) false hreact []
      (hnfr [] c.now.val).1 (fun _ _ => (hnfr _ 0).2.2) hhold hkarn (w_rtt_native_of hadv htv)
      (hnfr [] 0).2.1 hrb.w_rtt_contained hclk hnow'
  refine ⟨c5, c6, ?_⟩
  obtain ⟨_, hfinish⟩ := hstep_adv
  let q := boardSeqs (boardOf ((runsLaw laws).view c6.early.rows) c6.early.len)
  let optUrg := TcpLayerTopDataGeneralGoTextUrg.urgentReport c5 c6 sg
  let x := openRx c c.now.val bts arv .process (ce && ecnOn c) q samp
  let es := burstEs x.t optRtt optUrg (some cv) false
  have hes_eq : burstEs x.t optRtt optUrg (some cv) false ++ ([] : List (Entry Msg)) =
      headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv] := by
    simp [burstEs, headEs, optEntry, optCwnd, List.append_assoc]
  have hreact_es : ∀ e ∈ headEs x.t optRtt optUrg ++ [Entry.congestion (Message := Msg) x.t cv],
      ReactEntry e := by
    intro e he
    simp only [headEs, List.mem_append, List.mem_singleton] at he
    rcases he with (he | he) | rfl
    · cases hr : optRtt with
      | none => simp only [hr, optEntry] at he; cases he
      | some r =>
        simp only [hr, optEntry, List.mem_singleton] at he
        exact Or.inl ⟨x.t, r, he⟩
    · cases hu : optUrg with
      | none => simp only [hu, optEntry] at he; cases he
      | some n =>
        simp only [hu, optEntry, List.mem_singleton] at he
        exact Or.inr (Or.inl ⟨x.t, n, he⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨x.t, cv, rfl⟩))
  have hshift := TcpLayerTopDataGeneralEnvTrace.snd_shift_of_slot hR (Or.inl hest)
    (by rw [hcs_nm]; simp) hmatch0 hiu env.una_le_max
  obtain ⟨t_st, -⟩ :=
    est_tail_alive_fields (bufLaw laws) (runsLaw laws) env hmatch0 hwf.1
      hwf.2.2.2.2.2.2.2.1 hroom hle hedge' hseg hrst hsyn hack hgo hrun hest
      hrfin (Or.inl hnoKept) hfin hverd hbytes
  have hft' : HasFourTuple c'.state := by rw [t_st]; trivial
  obtain ⟨view, t_rtt, -, -, -, -, -⟩ :=
    go_slice_ack_view_with_retransmit (bufLaw laws) (runsLaw laws)
      env hmatch0 hwf.1 hwf.2.2.2.2.2.2.2.1 hroom hle hedge' hseg hrst hsyn hack hgo hrun hest
      hrfin (Or.inl hnoKept) hfin hverd hbytes
  obtain ⟨_, _, _, _, _, _, _, _, _, _, observation⟩ :=
    TcpLayerTopDataGeneralGoHost.advancing_ack_send_readback
      (bufLaw laws) (runsLaw laws) env hest hgo hlift hadv view
  have observed : TcpLayerTopCloseArriveAckSpec.AckRttObservation
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      c sg.stamps ack c'.rtt env.rtt_valid := by
    rw [t_rtt]; exact (observation hiu).2
  simp only [ackView, Prod.mk.injEq] at view
  have hfl : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨a0, st0, r0, hs0, hl0, _, hi0, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sack_len env.state env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hfl
  rw [hgo] at hs0; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hs0)
  rw [hlift] at hl0; obtain rfl := TcpLayerArrive.ok_inj hl0
  have iss2 : c2.send.iss = c.send.iss := (hi0 ⟨hlo, hhi⟩).2.2.2.2.2.2.2.2.2.1
  have una2 : c2.send.una = ack := by
    rw [(hi0 ⟨hlo, hhi⟩).2.2.2.2.2.2.2.2.2.2.1]; simp [hadv]
  have max2 : c2.send.max = c.send.max := (hi0 ⟨hlo, hhi⟩).2.2.2.2.2.2.2.2.2.2.2.1
  have hc'una : c'.send.una = ack := by rw [view.2.1]; exact una2
  have hc'im : c'.send.iss.val < c'.send.max.val := by
    rw [view.2.1, iss2, max2]; exact Nat.lt_of_lt_of_le hiu env.una_le_max
  have hsnd1 := TcpLayerTopDataGeneralGoAckSndRow.go_snd_sync (l := l) (nm := slotRecordId at_ c)
    (m := m) (x := x) (bufLaw laws) (runsLaw laws) env hmatch0 hest hiu hshift hseg hsyn hack
    rfl rfl hgo view.2.1 hft' hc'im
  have huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val := by
    have h1 := hsnd1.2.1
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc inc x m [],
      show proj ([] : List (Entry Msg)) = [] from rfl, List.append_nil, hc'una] at h1
    exact h1
  have hss0 := hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)
  have hestL : established inc.agreed inc.proto = true := by
    unfold established; rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
  have hestAfter : established inc.agreed (inc.proto ++ [.received x]) = true := by
    have hsa' : (sndState inc.agreed (inc.proto ++ [.received x])).synAcked = true := by
      have h1 := hsnd1.2.2.2.1
      rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc inc x m [],
        show proj ([] : List (Entry Msg)) = [] from rfl, List.append_nil, hc'una,
        view.2.1, iss2] at h1
      exact h1.trans (decide_eq_true (hiu.trans hadv))
    obtain ⟨hpeer, -⟩ := TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx inc.agreed inc.proto x
      hsyn
    unfold established; rw [hpeer, env.peer_syn, hsa']; rfl
  let suffix : List (Entry Msg) := optEntry optUrg (fun n => Entry.report x.t (.urgent n)) ++
    [Entry.congestion x.t cv]
  have hsuf_react : ∀ e ∈ suffix, ReactEntry e := by
    intro e he
    apply hreact_es e
    simp only [headEs, suffix, List.append_assoc] at he ⊢
    exact List.mem_append_right _ he
  have hsuf_nortt : ∀ e ∈ suffix, e.isRtt = false := by
    intro e he
    simp only [suffix, List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · cases hu : optUrg with
      | none => simp only [hu, optEntry] at he; cases he
      | some n =>
        simp only [hu, optEntry, List.mem_singleton] at he
        rw [he]; rfl
    · rfl
  have hrto_est := TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_rto_sync
    (l' := l) (nm' := slotRecordId at_ c') (x := x) (m := m) (t := x.t) (es2 := suffix)
    hmatch0 hft hestL hestAfter hsuf_react hsuf_nortt observed htv (w_rtt_native_of hadv htv tv htv)
    (hNB.rtt_min_floor at_ c hslot).2 hrb.w_rtt_contained
  have hrto' : (rtoAfter tcpEndpointConfig.rto inc.agreed
      (entries inc.log ++ Entry.received x m :: (headEs x.t optRtt optUrg ++
        [Entry.congestion x.t cv]))).rto ≤ (c'.rtt.rto.val : Rat) := by
    have h0 := (hrto_est.1 hft').1
    have hsp : optEntry optRtt (Entry.rtt x.t) ++ suffix =
        headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv] := by
      simp [headEs, suffix, List.append_assoc]
    rw [TcpLayerTopDataGeneralGoLog.procInc_entries, hsp] at h0
    exact h0
  obtain ⟨hst', hset_reads, htw_clear⟩ :=
    TcpLayerTopDataGeneralGoAdvTailFields.adv_tail_fields (l' := l ++ procEv (slotRecordId at_ c)
      inc.pair x m :: advRest (slotRecordId at_ c) x.t optRtt optUrg (some cv) false [])
      (nm' := slotRecordId at_ c') (x := x) (m := m)
      (es := headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv])
      (bufLaw laws) (runsLaw laws) env hmatch0 hwf.1 hwf.2.2.2.2.2.2.2.1 hroom hle hedge' hseg
      hrst hsyn hack hgo hrun hest hrfin hnoKept hfin hverd hbytes hreact_es
  have hcong := (est_adv_cong_sync_any
    (l' := l ++ procEv (slotRecordId at_ c) inc.pair x m ::
      advRest (slotRecordId at_ c) x.t optRtt optUrg (some cv) false [])
    (x := x) (m := m) (t := x.t) (optRtt := optRtt) (optUrg := optUrg) (reduced := false)
    hR hRows hslot hcs_nm hmatch0 env hseg hrst hsyn hack hgo hrun hest hrfin (Or.inl hnoKept) hfin
    hverd hbytes rfl hlift hadv huna'
    (fun hent => absurd hent hno_ent)).1 hno_ent
  have hecn := adv_ecn_sync_slice_nocut_of_hold_clock
    (l' := l ++ procEv (slotRecordId at_ c) inc.pair x m ::
      advRest (slotRecordId at_ c) x.t optRtt optUrg (some cv) false [])
    (nm' := slotRecordId at_ c') (x := x) (m := m) (t := x.t) (optRtt := optRtt) (optUrg := optUrg)
    (cv := cv) (bufLaw laws) (runsLaw laws) env hmatch0 hwf.1 hwf.2.2.2.2.2.2.2.1 hroom hle hedge'
    hseg hrst hsyn hack hgo hrun hest hrfin (Or.inl hnoKept) hfin hverd hbytes hiu rfl rfl rfl hlift hadv
    huna' hrb.ecn_off_quiet hncut hclock hrto'
  have howed := TcpLayerTopDataGeneralGoProcFields.adv_owed_sync
    (l' := l ++ procEv (slotRecordId at_ c) inc.pair x m ::
      advRest (slotRecordId at_ c) x.t optRtt optUrg (some cv) false [])
    (nm' := slotRecordId at_ c') (x := x) (m := m)
    (es := headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv])
    (bufLaw laws) (runsLaw laws) env hmatch0 hwf.1 hwf.2.2.2.2.2.2.2.1 hroom hle hedge'
    hseg hrst hsyn hack hgo hrun hest hrfin (Or.inl hnoKept) hfin hverd hbytes hiu hun_nx rfl hverd
    hreact_es
  have halive := est_proc_alive_sync
    (l' := l ++ procEv (slotRecordId at_ c) inc.pair x m ::
      advRest (slotRecordId at_ c) x.t optRtt optUrg (some cv) false [])
    (x := x) (m := m) (es := headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv])
    hR hRows hslot hcs_nm hmatch0 hrec.2.1 env hseg hrst hsyn hack hgo hrun hest hrfin (Or.inl hnoKept)
    hfin hverd hbytes rfl rfl rfl hreact_es
  have hkept := TcpLayerTopDataGeneralGoProcFields.adv_kept_fin_backed hRows hslot hmatch0 env
    hrecv hseg hdisc hce hrst hsyn hack hgo hrun hest hrfin hnoKept hfin hverd hce_back hbytes
    hdata samp (fun q0 sample hs => hsamp bts (ce && ecnOn c) q0 sample hs)
  have hco : Fld.crossing_offers.holds (bufLaw laws) (runsLaw laws)
      (l ++ procEv (slotRecordId at_ c) inc.pair x m ::
        advRest (slotRecordId at_ c) x.t optRtt optUrg (some cv) false [])
      (slotRecordId at_ c') c'
      (procInc inc (Entry.received x m :: (headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv]))) := by
    intro _ he
    have hestP : established inc.agreed
        (inc.proto ++ [.received x] ++
          proj (headEs x.t optRtt optUrg ++ [Entry.congestion (Message := Msg) x.t cv])) =
        established inc.agreed (inc.proto ++ [.received x]) := by
      unfold established
      have hcw := TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj hreact_es
      rw [TcpLayerTopDataGeneralGoAdvRow.peerSyn_cwnd _ _ hcw,
        TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ hcw]
    rw [show (procInc inc _).agreed = inc.agreed from rfl,
      TcpLayerTopDataGeneralGoAckObs.proto_procInc, hestP, hestAfter] at he
    cases he
  have hkept' : Fld.kept_fin_backed.holds (bufLaw laws) (runsLaw laws)
      (l ++ procEv (slotRecordId at_ c) inc.pair x m ::
        advRest (slotRecordId at_ c) x.t optRtt optUrg (some cv) false [])
      (slotRecordId at_ c') c'
      (procInc inc (Entry.received x m ::
        (headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv]))) :=
    hkept _ _ _
  have hres := hfinish (fun f => by
    rw [hes_eq]
    exact adv_open_fields_local hcong hecn howed halive htw_clear hset_reads hco hkept'
      (by simp [Fld.holds, hst']) f)
  dsimp only at hres ⊢
  rw [List.append_nil] at hres
  exact hres

/-- **B1**: the ESTABLISHED advancing ACK (no SACK entry, no ECE cut, URG clear)
whose in-order text stops before the retained FIN's backing run
(`CappedTextBeforeFinRun`): the processed receive with the retained FIN in
its queue (`goStep_adv_pending_fin`), its row observers from the receive-tail
lemmas on `TailGeometry`'s retained-FIN arm. -/
theorem est_adv_pending_fin_procOut {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {ack : U64} {tv : U32}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l) (hNB : NotBeforeInv mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords (runsLaw laws) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hrecv : Received net bts (.accept arv.segment))
    (hdec : fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded))
    (hsg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hbts : bts = tcpOcts bytes.val)
    (hrep : TcpSegmentRfc.Rep decoded.options arv.segment.options)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hce : ce = true → arv.ce = true)
    (hce_back : arv.ce = true → c.agreed.ecn = .On → ce = true)
    (hnet : network inc.pair = some net)
    (hloc : m.localAddress = inc.pair.localSocket.address)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hingress : Lookup.discardsIngress arv = false)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true) (hfin : arv.segment.header.flags.fin = false)
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (kept : TcpLayerArrive.KeptFin c) (hurgA : arv.segment.header.flags.urg = false)
    {position textPosition : U64}
    (liftedStart : seq.lift_seq c.recv.next sg.seq = ok position)
    (textStart : position + core.convert.num.FromU64Bool.from ((sg.flags &&& arrive.SYN) != 0#u8) =
      ok textPosition)
    (inOrder : textPosition.val ≤ c.recv.next.val)
    (newText : c.recv.next.val - textPosition.val < sg.text.val)
    (gap : TcpLayerTopCloseArriveTextSpec.CappedTextBeforeFinRun
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) (runsLaw laws) c sg textPosition)
    (hverd : rxVerd c arv.segment = .accept)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (htv : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv)
    (hno_ent : ¬ advEntered c c2 ack)
    (hncut : ¬ eceCut c sg)
    (hclk : s.clock.val ≤ s'.clock.val)
    (hreact : ∀ q (optUrg : Option Nat),
      AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
        (openRx c c.now.val bts arv .process (ce && ecnOn c) q (sampOf c sg.stamps ack tv))
        m (rttOf c sg.stamps ack tv) optUrg
        (some ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩)
        false)
    (hclock : c.ecn.timer_hold = true → c.now.val + c'.rtt.rto.val < seq.FAR.val) :
    let q := boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
      [UInt32.ofNat c.recv_cold.early_fin.val]
    let samp := sampOf c sg.stamps ack tv
    let optRtt := rttOf c sg.stamps ack tv
    let cv : CongestionVars :=
      ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩
    let x := openRx c c.now.val bts arv .process (ce && ecnOn c) q samp
    let es := burstEs x.t optRtt none (some cv) false ++ ([] : List (Entry Msg))
    let rest := advRest (slotRecordId at_ c) x.t optRtt none (some cv) false []
    let inc' := procInc inc (Entry.received x m :: es)
    ProcOut mem laws config key s' cs l
      ((tcpHostForm config.receive_bytes key).clock l now)
      at_ c c' init inc x m rest inc' none := by
  intro q samp optRtt cv x es rest inc'
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hwf := hRows.slot_wf at_ c hslot
  obtain ⟨-, -, hun_nx, -, -, -, -, -, -, -, -, -, hle, -, -, hedge, -, -, -, -, -, -,
    -, -, -, -, -, hroom, -⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  have hedge' : c.recv.edge.val < seq.LIMIT.val := Nat.lt_of_lt_of_le hedge (Nat.sub_le _ _)
  have hiu : c.send.iss.val < c.send.una.val := by
    have hne := (hRows.syn_una_iss_sync at_ c hslot hft).2
    by_contra hge
    have heq : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by have := env.iss_le_una; omega)
    rcases hne heq with h0 | h0 | h0 | h0 <;> rw [hest] at h0 <;> cases h0
  obtain ⟨hseg, hbytes, hdata, -⟩ :=
    segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep
  obtain ⟨ack', hlift', hlo, hhi⟩ := open_go_ack_lift env hgo
  rw [hlift] at hlift'
  obtain rfl := TcpLayerArrive.ok_inj hlift'
  obtain ⟨hsamp, _⟩ := open_rtt_inputs (config := config) (key := key)
    hRows hslot hmatch0 env hseg hrst hsyn hack hnet hdst hsrc hgo hlift htv
  have hrb := open_go_records_bundle (now := now) (bts := bts) (arv := arv) (m := m) (sg := sg)
    hrel hR hRows hslot (by simp [IsOpenDataState, hest]) hcs_nm hmatch0 hrec hnet hsyn
  have hmem : inc ∈ cs (slotRecordId at_ c) := by
    rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair arv (.tcb inc.pair) :=
    ⟨hingress, rfl, (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff hR hRows inc.pair).mpr
      ⟨at_, c, hslot, hft, hmatch0.pair_eq hft⟩⟩
  have hlocal : m.localAddress = net.localAddress :=
    hloc.trans (TcpLayerTopRecoverable.network_localAddress hnet).symm
  have hnfr := no_further_reactions config.receive_bytes key net inc.agreed inc.start.isReopened
  have noUrgBit : (sg.flags &&& arrive.URG) = 0#u8 :=
    TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_urg sg.flags)
      (hseg.flags ▸ hurgA)
  have geom : TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg :=
    Or.inr ⟨kept, noUrgBit, position, textPosition, liftedStart, textStart, inOrder, newText, gap⟩
  have hkarn := est_adv_karn_covered env hmatch0 hwf.1 hwf.2.2.2.2.2.2.2.1 hroom hle hedge'
    hseg hrst hsyn hack hgo hrun hest hrfin geom hfin hverd hbytes hiu hlift hadv hhi
  have hes_eq : burstEs x.t optRtt (none : Option Nat) (some cv) false ++ ([] : List (Entry Msg)) =
      headEs x.t optRtt (none : Option Nat) ++ [Entry.congestion x.t cv] := by
    simp [burstEs, headEs, optEntry, optCwnd, List.append_assoc]
  have hreact_es : ∀ e ∈ headEs x.t optRtt (none : Option Nat) ++ [Entry.congestion (Message := Msg) x.t cv],
      ReactEntry e := by
    intro e he
    simp only [headEs, List.mem_append, List.mem_singleton] at he
    rcases he with (he | he) | rfl
    · cases hr : optRtt with
      | none => simp only [hr, optEntry] at he; cases he
      | some r =>
        simp only [hr, optEntry, List.mem_singleton] at he
        exact Or.inl ⟨x.t, r, he⟩
    · simp [optEntry] at he
    · exact Or.inr (Or.inr (Or.inl ⟨x.t, cv, rfl⟩))
  have hshift := TcpLayerTopDataGeneralEnvTrace.snd_shift_of_slot hR (Or.inl hest)
    (by rw [hcs_nm]; simp) hmatch0 hiu env.una_le_max
  obtain ⟨t_st, -⟩ :=
    est_tail_alive_fields (bufLaw laws) (runsLaw laws) env hmatch0 hwf.1
      hwf.2.2.2.2.2.2.2.1 hroom hle hedge' hseg hrst hsyn hack hgo hrun hest
      hrfin geom hfin hverd hbytes
  have hft' : HasFourTuple c'.state := by rw [t_st]; trivial
  obtain ⟨view, t_rtt, -, -, -, -, -⟩ :=
    go_slice_ack_view_with_retransmit (bufLaw laws) (runsLaw laws)
      env hmatch0 hwf.1 hwf.2.2.2.2.2.2.2.1 hroom hle hedge' hseg hrst hsyn hack hgo hrun hest
      hrfin geom hfin hverd hbytes
  obtain ⟨_, _, _, _, _, _, _, _, _, _, observation⟩ :=
    TcpLayerTopDataGeneralGoHost.advancing_ack_send_readback
      (bufLaw laws) (runsLaw laws) env hest hgo hlift hadv view
  have observed : TcpLayerTopCloseArriveAckSpec.AckRttObservation
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      c sg.stamps ack c'.rtt env.rtt_valid := by
    rw [t_rtt]; exact (observation hiu).2
  simp only [ackView, Prod.mk.injEq] at view
  have hfl : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨a0, st0, r0, hs0, hl0, _, hi0, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sack_len env.state env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hfl
  rw [hgo] at hs0; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hs0)
  rw [hlift] at hl0; obtain rfl := TcpLayerArrive.ok_inj hl0
  have iss2 : c2.send.iss = c.send.iss := (hi0 ⟨hlo, hhi⟩).2.2.2.2.2.2.2.2.2.1
  have una2 : c2.send.una = ack := by
    rw [(hi0 ⟨hlo, hhi⟩).2.2.2.2.2.2.2.2.2.2.1]; simp [hadv]
  have max2 : c2.send.max = c.send.max := (hi0 ⟨hlo, hhi⟩).2.2.2.2.2.2.2.2.2.2.2.1
  have hc'una : c'.send.una = ack := by rw [view.2.1]; exact una2
  have hc'im : c'.send.iss.val < c'.send.max.val := by
    rw [view.2.1, iss2, max2]; exact Nat.lt_of_lt_of_le hiu env.una_le_max
  have hsnd1 := TcpLayerTopDataGeneralGoAckSndRow.go_snd_sync (l := l) (nm := slotRecordId at_ c)
    (m := m) (x := x) (bufLaw laws) (runsLaw laws) env hmatch0 hest hiu hshift hseg hsyn hack
    rfl rfl hgo view.2.1 hft' hc'im
  have huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val := by
    have h1 := hsnd1.2.1
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc inc x m [],
      show proj ([] : List (Entry Msg)) = [] from rfl, List.append_nil, hc'una] at h1
    exact h1
  have hss0 := hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)
  have hestL : established inc.agreed inc.proto = true := by
    unfold established; rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
  have hestAfter : established inc.agreed (inc.proto ++ [.received x]) = true := by
    have hsa' : (sndState inc.agreed (inc.proto ++ [.received x])).synAcked = true := by
      have h1 := hsnd1.2.2.2.1
      rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc inc x m [],
        show proj ([] : List (Entry Msg)) = [] from rfl, List.append_nil, hc'una,
        view.2.1, iss2] at h1
      exact h1.trans (decide_eq_true (hiu.trans hadv))
    obtain ⟨hpeer, -⟩ := TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx inc.agreed inc.proto x
      hsyn
    unfold established; rw [hpeer, env.peer_syn, hsa']; rfl
  let suffix : List (Entry Msg) := optEntry (none : Option Nat) (fun n => Entry.report x.t (.urgent n)) ++
    [Entry.congestion x.t cv]
  have hsuf_react : ∀ e ∈ suffix, ReactEntry e := by
    intro e he
    apply hreact_es e
    simp only [headEs, suffix, List.append_assoc] at he ⊢
    exact List.mem_append_right _ he
  have hsuf_nortt : ∀ e ∈ suffix, e.isRtt = false := by
    intro e he
    simp only [suffix, List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · simp [optEntry] at he
    · rfl
  have hrto_est := TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_rto_sync
    (l' := l) (nm' := slotRecordId at_ c') (x := x) (m := m) (t := x.t) (es2 := suffix)
    hmatch0 hft hestL hestAfter hsuf_react hsuf_nortt observed htv (w_rtt_native_of hadv htv tv htv)
    (hNB.rtt_min_floor at_ c hslot).2 hrb.w_rtt_contained
  have hrto' : (rtoAfter tcpEndpointConfig.rto inc.agreed
      (entries inc.log ++ Entry.received x m :: (headEs x.t optRtt (none : Option Nat) ++
        [Entry.congestion x.t cv]))).rto ≤ (c'.rtt.rto.val : Rat) := by
    have h0 := (hrto_est.1 hft').1
    have hsp : optEntry optRtt (Entry.rtt x.t) ++ suffix =
        headEs x.t optRtt (none : Option Nat) ++ [Entry.congestion x.t cv] := by
      simp [headEs, suffix, List.append_assoc]
    rw [TcpLayerTopDataGeneralGoLog.procInc_entries, hsp] at h0
    exact h0
  have hcong := (est_adv_cong_sync_any
    (l' := l ++ procEv (slotRecordId at_ c) inc.pair x m ::
      advRest (slotRecordId at_ c) x.t optRtt (none : Option Nat) (some cv) false [])
    (x := x) (m := m) (t := x.t) (optRtt := optRtt) ((none : Option Nat) := (none : Option Nat)) (reduced := false)
    hR hRows hslot hcs_nm hmatch0 env hseg hrst hsyn hack hgo hrun hest hrfin geom hfin
    hverd hbytes rfl hlift hadv huna'
    (fun hent => absurd hent hno_ent)).1 hno_ent
  have hecn := adv_ecn_sync_slice_nocut_of_hold_clock
    (l' := l ++ procEv (slotRecordId at_ c) inc.pair x m ::
      advRest (slotRecordId at_ c) x.t optRtt (none : Option Nat) (some cv) false [])
    (nm' := slotRecordId at_ c') (x := x) (m := m) (t := x.t) (optRtt := optRtt) ((none : Option Nat) := (none : Option Nat))
    (cv := cv) (bufLaw laws) (runsLaw laws) env hmatch0 hwf.1 hwf.2.2.2.2.2.2.2.1 hroom hle hedge'
    hseg hrst hsyn hack hgo hrun hest hrfin geom hfin hverd hbytes hiu rfl rfl rfl hlift hadv
    huna' hrb.ecn_off_quiet hncut hclock hrto'
  have howed := TcpLayerTopDataGeneralGoProcFields.adv_owed_sync
    (l' := l ++ procEv (slotRecordId at_ c) inc.pair x m ::
      advRest (slotRecordId at_ c) x.t optRtt (none : Option Nat) (some cv) false [])
    (nm' := slotRecordId at_ c') (x := x) (m := m)
    (es := headEs x.t optRtt (none : Option Nat) ++ [Entry.congestion x.t cv])
    (bufLaw laws) (runsLaw laws) env hmatch0 hwf.1 hwf.2.2.2.2.2.2.2.1 hroom hle hedge'
    hseg hrst hsyn hack hgo hrun hest hrfin geom hfin hverd hbytes hiu hun_nx rfl hverd
    hreact_es
  have halive := est_proc_alive_sync
    (l' := l ++ procEv (slotRecordId at_ c) inc.pair x m ::
      advRest (slotRecordId at_ c) x.t optRtt (none : Option Nat) (some cv) false [])
    (x := x) (m := m) (es := headEs x.t optRtt (none : Option Nat) ++ [Entry.congestion x.t cv])
    hR hRows hslot hcs_nm hmatch0 hrec.2.1 env hseg hrst hsyn hack hgo hrun hest hrfin geom
    hfin hverd hbytes rfl rfl rfl hreact_es
  have hcong' : Fld.cong_sync.holds (bufLaw laws) (runsLaw laws)
      (l ++ procEv (slotRecordId at_ c) inc.pair x m ::
        advRest (slotRecordId at_ c) x.t optRtt (none : Option Nat) (some cv) false [])
      (slotRecordId at_ c') c' (procInc inc (Entry.received x m ::
        (burstEs x.t optRtt (none : Option Nat) (some cv) false ++ ([] : List (Entry Msg))))) := by
    rw [hes_eq]; exact hcong
  have hecn' : Fld.ecn_sync.holds (bufLaw laws) (runsLaw laws)
      (l ++ procEv (slotRecordId at_ c) inc.pair x m ::
        advRest (slotRecordId at_ c) x.t optRtt (none : Option Nat) (some cv) false [])
      (slotRecordId at_ c') c' (procInc inc (Entry.received x m ::
        (burstEs x.t optRtt (none : Option Nat) (some cv) false ++ ([] : List (Entry Msg))))) := by
    rw [hes_eq]; exact hecn
  have howed' : Fld.owed_sync.holds (bufLaw laws) (runsLaw laws)
      (l ++ procEv (slotRecordId at_ c) inc.pair x m ::
        advRest (slotRecordId at_ c) x.t optRtt (none : Option Nat) (some cv) false [])
      (slotRecordId at_ c') c' (procInc inc (Entry.received x m ::
        (burstEs x.t optRtt (none : Option Nat) (some cv) false ++ ([] : List (Entry Msg))))) := by
    rw [hes_eq]; exact howed
  have halive' : Fld.alive_sync.holds (bufLaw laws) (runsLaw laws)
      (l ++ procEv (slotRecordId at_ c) inc.pair x m ::
        advRest (slotRecordId at_ c) x.t optRtt (none : Option Nat) (some cv) false [])
      (slotRecordId at_ c') c' (procInc inc (Entry.received x m ::
        (burstEs x.t optRtt (none : Option Nat) (some cv) false ++ ([] : List (Entry Msg))))) := by
    rw [hes_eq]; exact halive
  have hesR : ∀ e ∈ burstEs x.t optRtt (none : Option Nat) (some cv) false ++ ([] : List (Entry Msg)),
      ReactEntry e := by
    rw [hes_eq]; exact hreact_es
  have hts := TcpLayerTopDataGeneralGoAdvRow.ts_sync_react
    (l' := l ++ procEv (slotRecordId at_ c) inc.pair x m ::
      advRest (slotRecordId at_ c) x.t optRtt (none : Option Nat) (some cv) false [])
    (nm' := slotRecordId at_ c') hesR
    (TcpLayerTopDataGeneralGo.go_slice_ts_sync (bufLaw laws) (runsLaw laws) (l' := l)
      (nm' := slotRecordId at_ c) (bts := bts) env hmatch0 hwf.1 hwf.2.2.2.2.2.2.2.1 hroom hle hedge'
      hseg hrst hsyn hack hgo hrun hest hrfin geom hfin hverd hbytes (ce && ecnOn c) q samp m)
  obtain ⟨hstamp, hchecks⟩ := TcpLayerTopDataGeneralGo.accept_checks (bufLaw laws) (runsLaw laws)
    env hseg hrst hverd
  have big := TcpLayerTopDataGeneralGoAdvReact.goStep_adv_pending_fin (s' := s')
    hrel hR hRows hslot hcs_nm hmatch0 env hest hnow hseg hdata hrst hsyn hfin hurgA hack hverd
    hstamp hchecks hrun hgo hlift hadv hhi kept hrfin liftedStart textStart inOrder newText hbytes gap
    hrecv hdisc hce hce_back samp (fun q0 sample hs => hsamp bts (ce && ecnOn c) q0 sample hs) hnet
    (fun q0 => connectionPortsOk_snoc_rx hR hmatch0.in_names hmem ⟨hdst, hsrc⟩) hlocal hret
    ⟨hdst, hsrc, hloc⟩ hdispatch hrb.old_deadlines optRtt (some cv) false []
    (hnfr [] c.now.val).1 (hreact q none) ((hnfr _ 0).2.2)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, matchRow, procOut, -⟩ := big
  have hrow := matchRow ⟨hts, hcong', hecn', howed', halive'⟩
    (fun tv' htv' => by
      rw [htv] at htv'
      obtain rfl := TcpLayerArrive.ok_inj htv'
      show rttOf c sg.stamps ack tv = _
      simp only [rttOf, hadv, ↓reduceIte])
    (hnfr [] 0).2.1 hrb.w_rtt_contained (fun a b d => Or.inl (hkarn a b d))
  exact (procOut hclk hrow).2

#print axioms est_adv_pending_fin_procOut

/-! ### Universal `other_go` Discharges (`.outsideWindow`, `CloseWait`, `CrossingAckCompatible`, Host Fields) -/

/-- Any segment passing `rxVerd ≠ .rejectSendAck` and `rxVerd ≠ .dropMissingTs` has
`rxVerd = .accept ∨ rxVerd = .outsideWindow`. -/
theorem rxVerd_accept_or_outsideWindow {B E : Type} (c : conn.Conn B E) (seg : Segment)
    (hv1 : rxVerd c seg ≠ .rejectSendAck) (hv2 : rxVerd c seg ≠ .dropMissingTs) :
    rxVerd c seg = .accept ∨ rxVerd c seg = .outsideWindow := by
  cases h : rxVerd c seg with
  | accept => exact Or.inl rfl
  | outsideWindow => exact Or.inr rfl
  | rejectSendAck => exact (hv1 h).elim
  | dropMissingTs => exact (hv2 h).elim

/-- On the `.outsideWindow` (zero-window allowance) case of `other_go`, `ActionOk` forces
zero receive window (`rxRcvWnd c = 0`) and `SEG.SEQ ∈ {RCV.NXT, RCV.NXT + 1}`
(`TcpLayerTopCloseArriveClosingGoStep.zeroWindow_of_actionOk`). -/
theorem outsideWindow_zeroWindow_of_actionOk {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {c : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv lwB lwE c a p rs) (t : Nat) (bts : Bytes) (arv : Arrival)
    (ceHon : Bool) (q : List UInt32) (samp : Option UInt32)
    (hact : ActionOk (tcpLocalConfigOf config.receive_bytes key) a p
      (openRx c t bts arv .process ceHon q samp))
    (hout : rxVerd c arv.segment = .outsideWindow)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true) :
    rxRcvWnd c = 0 ∧
      ((arv.segment.header.seq = rxRcvNxt c ∧
          (arv.segment.header.flags.ack = true ∨ arv.segment.header.flags.urg = true)) ∨
       (arv.segment.header.seq = rxRcvNxt c + 1 ∧ arv.segment.header.flags.ack = true)) :=
  TcpLayerTopCloseArriveClosingGoStep.zeroWindow_of_actionOk config.receive_bytes key env t bts arv
    ceHon q samp hact hout hrst hsyn hack

open TcpLayerTopDataGeneralOpenBranch (pawsRejects missingStamp ChecksPass) in
/-- On any open-row `.Go` arrival passing `rxVerd ≠ .rejectSendAck`, `rxVerd ≠ .dropMissingTs`,
and `ActionOk` for `.process` with `RST = false`, `SYN = false`, `ACK = true`, both
`missingStamp c sg = false` and `ChecksPass iR iM eR eM c sg` hold automatically. -/
theorem open_go_missingStamp_and_checksPass {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {c : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    {bts : Bytes} {arv : Arrival} {sg : arrive.Seg}
    (env : OpenEnv lwB lwE c a p rs) (t : Nat)
    (ceHon : Bool) (q : List UInt32) (samp : Option UInt32)
    (hseg : SegRel sg arv.segment)
    (hv1 : rxVerd c arv.segment ≠ .rejectSendAck)
    (hv2 : rxVerd c arv.segment ≠ .dropMissingTs)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hact : ActionOk (tcpLocalConfigOf config.receive_bytes key) a p
      (openRx c t bts arv .process ceHon q samp)) :
    TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false ∧
      TcpLayerTopDataGeneralOpenBranch.ChecksPass iR iM eR eM c sg := by
  have hB2 : c.recv.next.val < 2 ^ 62 := by
    have := env.next_lim
    rw [show seq.LIMIT.val = 2 ^ 62 by unfold seq.LIMIT; decide] at this
    exact this
  have hv := rxVerd_accept_or_outsideWindow c arv.segment hv1 hv2
  have hmiss : rxMissing c arv.segment = false := by
    cases h0 : rxMissing c arv.segment
    · rfl
    · rcases hv with hv | hv <;> simp [rxVerd, h0] at hv
  have hrej : rxPawsRej c arv.segment = false := by
    cases h0 : rxPawsRej c arv.segment
    · rfl
    · rcases hv with hv | hv <;> simp [rxVerd, hmiss, h0] at hv
  have hm' : missingStamp c sg = false := by rw [missingStamp_eq c hseg hrst]; exact hmiss
  have hp' : pawsRejects c sg = false := by rw [pawsRejects_eq c hseg]; exact hrej
  refine ⟨hm', hp', fun L W isAcc ls hL hW hacc hls => ?_⟩
  obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
  rw [hW] at hW'
  obtain rfl := TcpLayerArrive.ok_inj hW'
  rcases hv with h0 | hout
  · have hin : rxInWin c arv.segment = true := by
      cases h1 : rxInWin c arv.segment
      · simp [rxVerd, hmiss, hrej, h1] at h0
      · rfl
    left
    rw [acceptable_eq c hseg env.next_lo hB2 env.wnd_le L W isAcc hL hWv hacc]
    exact hin
  · obtain ⟨hw0, hseq⟩ := outsideWindow_zeroWindow_of_actionOk (config := config) (key := key)
      env t bts arv ceHon q samp hact hout hrst hsyn hack
    right
    exact (zeroWindowAllow_iff c hseg env.next_lo hB2 W ls hWv hls).mpr ⟨hw0, hsyn, hseq⟩

/-- `ReceiveQueueOk` holds whenever `x.d.queued = []` (`receiveQueueOk_nil`) or the segment is
untaken (`x.taken = false ∧ x.d.queued = rs.queued`, `receiveQueueOk_untaken`). -/
theorem receiveQueueOk_of_untaken_or_nil
    (a : Agreed) (p : List Event) (x : Rx) (rs : ReceiveState)
    (hrs : receiveState a p = some rs)
    (h : x.d.queued = [] ∨ (x.taken = false ∧ x.d.queued = rs.queued)) :
    ReceiveQueueOk a p x := by
  rcases h with hnil | ⟨htk, hq⟩
  · exact TcpLayerTopCloseArrivePeerFinInputs.receiveQueueOk_nil a p x hnil
  · exact TcpLayerTopDataGeneralGoTextStay.receiveQueueOk_untaken a p x rs htk hrs hq

/-- On any `IsOpenDataState` row (`Established`, `FinWait1`, `FinWait2`, `CloseWait`),
`rs0.finDone = c.recv.fin` and `(peerFinSeq inc.agreed inc.proto).isSome = c.recv.fin`
(`RowMatchesInc.rcv_sync`). -/
theorem open_data_peerFinSeq_isSome_eq_recv_fin {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg} {rs0 : ReceiveState}
    (hst : IsOpenDataState c.state)
    (hmatch0 : RowMatchesInc lwB lwE l nm c inc)
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs0) :
    rs0.finDone = c.recv.fin ∧ (peerFinSeq inc.agreed inc.proto).isSome = c.recv.fin := by
  obtain ⟨rs, hrs, _, hfd, _, hpf, _⟩ :=
    hmatch0.rcv_sync (open_data_has_four_tuple hst) (open_data_state_ne hst).2.2.2.2
  rw [env.rcv] at hrs
  obtain rfl := Option.some.inj hrs
  exact ⟨hfd, hpf⟩

/-- On any `IsOpenDataState` row (`Established`, `FinWait1`, `FinWait2`, `CloseWait`),
`ourFinAcked inc.agreed inc.proto = (match c.state with | .FinWait2 => true | _ => false)`
(`RowMatchesInc.state_sync`). -/
theorem open_data_ourFinAcked_eq {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    (hst : IsOpenDataState c.state)
    (hmatch0 : RowMatchesInc lwB lwE l nm c inc) :
    ourFinAcked inc.agreed inc.proto =
      (match c.state with | .FinWait2 => true | _ => false) := by
  have h := (hmatch0.state_sync (open_data_has_four_tuple hst)).2.2.2
  cases h0 : c.state <;> rw [h0] at hst h <;> first | exact h | cases hst

/-- Unconditional `CrossingAckCompatible` on any `IsOpenDataState` row (`Established`,
`FinWait2`, `CloseWait`, or `FinWait1` with `c.send.iss.val < c.send.una.val`, and on initial
`FinWait1` with `SND.UNA = ISS` given `c.agreed.scaling = .Off → c.agreed.send_shift.val = 0`),
read directly from `RowMatchesInc.crossing_offers`. -/
theorem open_data_crossingAckCompatible {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs0 : ReceiveState} {x : Rx}
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (hst : IsOpenDataState c.state)
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hsendShiftOff : c.state = .FinWait1 → c.send.una = c.send.iss →
      c.agreed.scaling = .Off → c.agreed.send_shift.val = 0) :
    CrossingAckCompatible inc.agreed inc.proto x :=
  TcpLayerTopCloseArrivePeerFinInputs.peerFin_crossingAckCompatible
    (mem := mem) (laws := laws) (config := config) (key := key)
    hRows hslot hst hmatch0 env
    (hmatch0.crossing_offers (open_data_has_four_tuple hst)) hsendShiftOff

/-- **General `other_go` `ProcOut` producer from `ProcRowOk`**:
automatically discharges:
- all 7 host fields (`c'.generation`, `c'.ends`, `c'.state ≠ .Closed`, `c'.state ≠ .Listen`,
  `c'.now`, `COLD_DEFERRED`, `negative_advice_owed`) via `peerFin_go_host_fields_of_procRowOk`;
- `sampOf` / `rttOf` timestamp & `ReceiveRttWitness` obligations via `open_rtt_inputs`;
- `CrossingAckCompatible` via `open_data_crossingAckCompatible`;
- `old_ack_deadlines`, `RecvOk`, `ChallengeArrivalOk`, and `Lookup.Dispatch`. -/
theorem other_go_procOut_of_procRowOk
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {ack : U64} {tv : U32}
    (q : List UInt32) (optUrg : Option Nat) (optCong : Option CongestionVars)
    (emitCwndRed : Bool) (rs : List (Entry Msg))
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (hst : IsOpenDataState c.state)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hrecv : Received net bts (.accept arv.segment))
    (hdec : fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded))
    (hsg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hbts : bts = tcpOcts bytes.val)
    (hrep : TcpSegmentRfc.Rep decoded.options arv.segment.options)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hce : ce = true → arv.ce = true)
    (hce_back : arv.ce = true → c.agreed.ecn = .On → ce = true)
    (hnet : network inc.pair = some net)
    (hloc : m.localAddress = inc.pair.localSocket.address)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hrr : arv.returnRoute = none)
    (hv1 : rxVerd c arv.segment ≠ .rejectSendAck)
    (hv2 : rxVerd c arv.segment ≠ .dropMissingTs)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hingress : Lookup.discardsIngress arv = false)
    (hact : ∀ ceHon q0 samp0, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
      (openRx c c.now.val bts arv .process ceHon q0 samp0))
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (htv : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv)
    (hsendShiftOff : c.state = .FinWait1 → c.send.una = c.send.iss →
      c.agreed.scaling = .Off → c.agreed.send_shift.val = 0)
    (hrq : ReceiveQueueOk inc.agreed inc.proto
      (openRx c c.now.val bts arv .process (ce && ecnOn c) q (sampOf c sg.stamps ack tv)))
    (hurg_ok : ∀ n, optUrg = some n →
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c) q (sampOf c sg.stamps ack tv)
      established inc.agreed (inc.proto ++ [.received x]) = true ∧
      (peerFinSeq inc.agreed inc.proto).isNone = true ∧
      ∃ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff ∧
        (receivedStream (entries inc.log)).length < uOff ∧
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true ∧
        n = uOff - (receivedStream (entries inc.log)).length)
    (hurg_new :
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c) q (sampOf c sg.stamps ack tv)
      established inc.agreed (inc.proto ++ [.received x]) = true →
      (peerFinSeq inc.agreed inc.proto).isNone = true →
      ∀ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff →
        (receivedStream (entries inc.log)).length < uOff →
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true →
        ∃ n, optUrg = some n ∧ n = uOff - (receivedStream (entries inc.log)).length)
    (hreact :
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c) q (sampOf c sg.stamps ack tv)
      AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
        x m (rttOf c sg.stamps ack tv) optUrg optCong emitCwndRed)
    (hrs : ∀ e ∈ rs, Reaction e ∧ e.time = c.now.val)
    (hstep :
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c) q (sampOf c sg.stamps ack tv)
      ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
        (entries inc.log ++ Entry.received x m ::
          burstEs c.now.val (rttOf c sg.stamps ack tv) optUrg optCong emitCwndRed)
        rs)
    (hnone : optUrg = none →
      c'.reports.pending = c.reports.pending ∧ rowPendingReports c' = rowPendingReports c)
    (hsome : ∀ n, optUrg = some n → UrgentSet c c' n)
    (hok :
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c) q (sampOf c sg.stamps ack tv)
      let es := burstEs x.t (rttOf c sg.stamps ack tv) optUrg optCong emitCwndRed ++ rs
      let rest := advRest (slotRecordId at_ c) x.t (rttOf c sg.stamps ack tv) optUrg optCong emitCwndRed rs
      ProcRowOk mem laws config key s'
        (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
        at_ c' (procInc inc (Entry.received x m :: es)))
    (hfour' : HasFourTuple c'.state) :
    let samp := sampOf c sg.stamps ack tv
    let optRtt := rttOf c sg.stamps ack tv
    let x := openRx c c.now.val bts arv .process (ce && ecnOn c) q samp
    let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
    let rest := advRest (slotRecordId at_ c) x.t optRtt optUrg optCong emitCwndRed rs
    let inc' := procInc inc (Entry.received x m :: es)
    ProcOut mem laws config key s' cs l
      ((tcpHostForm config.receive_bytes key).clock l now) at_ c c' init inc x m rest inc' optUrg := by
  intro samp optRtt x es rest inc'
  have hft : HasFourTuple c.state := open_data_has_four_tuple hst
  have hcl : c.state ≠ .Closed := (open_data_state_ne hst).1
  obtain ⟨hseg, _, _, _⟩ := segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep
  obtain ⟨hsamp, _⟩ := open_rtt_inputs (config := config) (key := key)
    hRows hslot hmatch0 env hseg hrst hsyn hack hnet hdst hsrc hgo hlift htv
  have hfresh := old_ack_deadlines (now := now) hrel hR hRows hslot hcl hcs_nm hmatch0
  have hmem : inc ∈ cs (slotRecordId at_ c) := by
    rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have hrecvx : RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x :=
    TcpLayerTopDataGeneralGoTextRecv.recvOk_go config.receive_bytes key net env c.now.val bts arv
      hrecv rfl hdisc hv2 hrst hsyn hack ce hce hce_back
      (fun required => (hmatch0.ecn_sync hft).2.2.1 required env.peer_syn)
      q samp (hact _ _ _) hrq
      (fun sample hs => hsamp bts (ce && ecnOn c) q sample hs)
  have hla : lastAck inc.agreed inc.proto = true → ourFinAcked inc.agreed inc.proto = false := by
    intro hla_true
    have h0 := (hmatch0.state_sync hft).2.2.1
    cases hstEq : c.state with
    | Established | FinWait1 | FinWait2 | CloseWait =>
      rw [hstEq] at h0; rw [hla_true] at h0; cases h0
    | _ => simp [IsOpenDataState, hstEq] at hst
  have hcompat : CrossingAckCompatible inc.agreed inc.proto x :=
    open_data_crossingAckCompatible hRows hslot hst hmatch0 env hsendShiftOff
  have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ x.t := by
    intro ev hev te hte
    have h1 := hrel.clock_inv.host_time_le ev hev te hte
    have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes key).clock l now := by
      rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
    show te ≤ c.now.val
    rw [hnow]; omega
  have hchallenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig
      inc.agreed (entries inc.log) x := by
    constructor <;> intro impossible <;> cases impossible
  have hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair arv (.tcb inc.pair) :=
    ⟨hingress, rfl, (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff hR hRows inc.pair).mpr
      ⟨at_, c, hslot, hft, hmatch0.pair_eq hft⟩⟩
  have hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood := by
    rw [hrr]; intro h0; cases h0
  obtain ⟨hreads, -⟩ := go_slice_reads_open_compatible config.receive_bytes key net
    (bufLaw laws) (runsLaw laws) (optUrg := optUrg) (rs := rs) hR hcs_nm env hmatch0 hcompat hla
    hnet hrecvx rfl hsyn hchallenge hurg_ok hurg_new
    (connectionPortsOk_snoc_rx hR hmatch0.in_names hmem ⟨hdst, hsrc⟩) htimeH
    (hloc.trans (TcpLayerTopRecoverable.network_localAddress hnet).symm) hret ⟨hdst, hsrc, hloc⟩
    hdispatch hreact hrs hstep
  have hsg_rst : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false := by
    rw [← hseg.flags]; exact hrst
  have hsg_syn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false := by
    rw [← hseg.flags]; exact hsyn
  have hsg_ack : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true := by
    rw [← hseg.flags]; exact hack
  obtain ⟨hm_false, hpass⟩ :=
    open_go_missingStamp_and_checksPass (config := config) (key := key) env c.now.val
      (arv.ce && ecnOn c) q (sampOf c sg.stamps ack tv) hseg hv1 hv2 hrst hsyn hack (hact _ _ _)
  obtain ⟨gen, ends, hnc', hnl', clk, defbit, adv⟩ :=
    TcpLayerTopCloseArrivePeerFinInputs.peerFin_go_host_fields_of_procRowOk
      env hst hsg_rst hm_false hpass hsg_syn hsg_ack hgo hrun hok hfour'
  exact procOut_of_adv (x := x) (m := m) (optRtt := optRtt) (optUrg := optUrg) (optCong := optCong)
    (emitCwndRed := emitCwndRed) (rs := rs) hrel hR hRows hcs_nm hmatch0 hnow rfl hsyn hfresh hrs
    hreads gen ends hnc' hnl' clk defbit adv hnone hsome hok

end DischargedSubObligations

/-! ## Section 2: `DataQuietGoLeafResidual` and End-to-End Producers -/

/-- **Reduced leaf residual obligation structure for `DataQuietGoPlusStep`**:
- On `established_adv_accept`:
  - drops the redundant
    `(c.congestion.recovery = .Fast → ack.val ≤ c.congestion.recover.val → c2.send_cold.ep_seg_sent = c.send_cold.ep_seg_sent)`
    and `sg.at.val + sg.text.val ≤ bytes.length` hypotheses;
  - discharges `hreact` **100% automatically** on advancing ACKs outside fast recovery
    (`c.congestion.recovery ≠ .Fast`) whenever
    `(rttOf c sg.stamps ack tv).isSome = true ∨ (c.agreed.stamps = .Off ∧ (c.karn.active = false ∨ c.karn.seq.val ≤ ack.val))`
    and either `c.settings.algorithm = .Reno` (for ECN on or off and any `prev_loss_end`) or
    `c.settings.algorithm = .Cubic` with no `cwnd` growth or in slow start;
  - proves `owed_sync` for every segment (`adv_owed_sync`);
  - eliminates `c.now.val + c.rtt.rto.val < seq.FAR.val` completely and requires
    `c.now.val + c'.rtt.rto.val < seq.FAR.val` ONLY when `c.ecn.timer_hold = true`.
- On `established_same_quiet`:
  - discharges `hstep`, `hlatch`, and `hclock` **100% unconditionally** whenever `¬ eceCut c sg`
    (and eliminates `sg.at.val + sg.text.val ≤ bytes.length`);
  - proves `owed_sync` for every segment (`same_ack_owed_sync_slice`);
  - discharges `Fld.retrans_sync` (`hretrans`) and `hrtimer_armed` **100% unconditionally**.
- On `established_same_third`:
  - proves `hbudget` from `RowRecovery.flight_cover` (`same_ack_third_budget`,
    `flight_le_outstandingSegments`, `recovery_budget_le_of_segment_coverage`);
  - discharges `Fld.retrans_sync` (`hretrans`) and `hrtimer_armed` **100% unconditionally**;
  - narrows `hclock` to `eceCut c sg → c.now.val + c.rtt.rto.val < seq.FAR.val`.
- On `other_go`:
  - excludes the full `established_adv_accept` slice without the redundant `ep_seg_sent` condition. -/
structure DataQuietGoLeafResidual : Prop where
  /-- `Established` pre-FIN `.accept` advancing ACK without SACK entry (`¬ advEntered`) or
  `eceCut`. -/
  established_adv_accept :
    ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
      {config : memory.Config} {key : Std.Array U8 32#usize}
      {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
      {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
      {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
      {net : Network} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
      {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
      {ack : U64} {tv : U32},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
      SlotSome mem s at_ c →
      cs (slotRecordId at_ c) = init ++ [inc] →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc →
      RowRecords (runsLaw laws) c inc →
      OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0 →
      c.now.val = (tcpHostForm config.receive_bytes key).clock l now →
      SegRel sg arv.segment →
      network inc.pair = some net →
      arv.returnRoute = none →
      c.state = .Established → c.recv.fin = false →
        TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg →
      rxVerd c arv.segment = .accept →
      arv.segment.header.flags.rst = false → arv.segment.header.flags.syn = false →
      arv.segment.header.flags.ack = true → arv.segment.header.flags.fin = false →
      arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2) →
      arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
          ok (arrive.Reply.None, c') →
      seq.lift_seq c.send.una sg.ack = ok ack → c.send.una.val < ack.val →
      conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv →
      ¬ advEntered c c2 ack →
      ¬ eceCut c sg →
      (¬ (c.congestion.recovery ≠ .Fast ∧
          ((rttOf c sg.stamps ack tv).isSome = true ∨
            (c.agreed.stamps = .Off ∧ (c.karn.active = false ∨ c.karn.seq.val ≤ ack.val))) ∧
          (c.settings.algorithm = .Reno ∨
            (c.settings.algorithm = .Cubic ∧
              (c'.congestion.cwnd.val ≤ c.congestion.cwnd.val ∨
                (c.congestion.cwnd.val ≤ c.congestion.ssthresh.val ∧
                  c'.congestion.cwnd.val ≤ c.congestion.cwnd.val + c.congestion.mss.val))))) →
        ∀ q (optUrg : Option Nat),
          AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
            (openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c) q
              (sampOf c sg.stamps ack tv))
            m (rttOf c sg.stamps ack tv) optUrg
            (some ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩)
            false) ∧
      (c.ecn.timer_hold = true → c.now.val + c'.rtt.rto.val < seq.FAR.val)
  /-- `Established` pre-FIN `.accept` quiet same-ACK (`SEG.ACK = SND.UNA`, not 3rd dupACK):
  `hstep`, `hlatch`, and `hclock` are required ONLY when `eceCut c sg`; `owed_sync`,
  `Fld.retrans_sync` and `hrtimer_armed` are proved. -/
  established_same_quiet :
    ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
      {config : memory.Config} {key : Std.Array U8 32#usize}
      {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
      {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
      {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
      {net : Network} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
      {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
      SlotSome mem s at_ c →
      cs (slotRecordId at_ c) = init ++ [inc] →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc →
      RowRecords (runsLaw laws) c inc →
      OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0 →
      c.now.val = (tcpHostForm config.receive_bytes key).clock l now →
      SegRel sg arv.segment →
      network inc.pair = some net →
      arv.returnRoute = none →
      c.state = .Established → c.recv.fin = false → ¬ TcpLayerArrive.KeptFin c →
      rxVerd c arv.segment = .accept → arv.segment.header.flags.urg = false →
      arv.segment.header.flags.rst = false → arv.segment.header.flags.syn = false →
      arv.segment.header.flags.ack = true → arv.segment.header.flags.fin = false →
      arv.segment.header.ack = UInt32.ofNat c.send.una.val →
      arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2) →
      arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
          ok (arrive.Reply.None, c') →
      ¬ (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
        TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window) →
      c2.congestion.recovery = c.congestion.recovery →
      c2.send_cold.ep_seg_sent = c.send_cold.ep_seg_sent →
      let x := openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c)
        (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len)) none
      let rs := quietReaction c c' c.now.val (decide (eceCut c sg))
      (eceCut c sg →
        (∀ q (optUrg : Option Nat),
          ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
            (entries inc.log ++
              Entry.received (openRx c c.now.val (tcpOcts bytes.val) arv .process
                (ce && ecnOn c) q none) m ::
              optEntry optUrg (fun n => Entry.report c.now.val (.urgent n)))
            rs) ∧
        (rs ≠ [] →
          fastRetransmitRecord inc.agreed (entries inc.log ++ [Entry.received x m]) = true →
          c.congestion.recovery = .Fast) ∧
        c.now.val + c.rtt.rto.val < seq.FAR.val)
  /-- `Established` pre-FIN `.accept` third duplicate ACK (`ReactionStep`, `Fld.retrans_sync`,
  `hrtimer_armed` and `hbudget` all proved; `hclock` required only when `eceCut c sg`). -/
  established_same_third :
    ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
      {config : memory.Config} {key : Std.Array U8 32#usize}
      {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
      {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
      {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
      {net : Network} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
      {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
      SlotSome mem s at_ c →
      cs (slotRecordId at_ c) = init ++ [inc] →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc →
      RowRecords (runsLaw laws) c inc →
      OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0 →
      c.now.val = (tcpHostForm config.receive_bytes key).clock l now →
      SegRel sg arv.segment →
      network inc.pair = some net →
      arv.returnRoute = none →
      c.state = .Established → c.recv.fin = false → ¬ TcpLayerArrive.KeptFin c →
      rxVerd c arv.segment = .accept → arv.segment.header.flags.urg = false →
      arv.segment.header.flags.rst = false → arv.segment.header.flags.syn = false →
      arv.segment.header.flags.ack = true → arv.segment.header.flags.fin = false →
      arv.segment.header.ack = UInt32.ofNat c.send.una.val →
      arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2) →
      arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
          ok (arrive.Reply.None, c') →
      (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
        TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window) →
      (eceCut c sg → c.now.val + c.rtt.rto.val < seq.FAR.val)
  /-- Remaining open-data `.Go` sub-cases, excluding the full `established_adv_accept` slice
  without the redundant `ep_seg_sent` condition. -/
  other_go :
    ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
      {config : memory.Config} {key : Std.Array U8 32#usize}
      {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
      {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
      {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
      {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
      {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
      {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
      {ack : U64},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
      SlotSome mem s at_ c →
      IsOpenDataState c.state →
      cs (slotRecordId at_ c) = init ++ [inc] →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc →
      RowRecords (runsLaw laws) c inc →
      OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0 →
      c.now.val = (tcpHostForm config.receive_bytes key).clock l now →
      Received net bts (.accept arv.segment) →
      (hdec : fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded)) →
      arrive.seg_of decoded (Slice.len bytes) = ok sg →
      bts = tcpOcts bytes.val →
      arv.segment = takeSeg hdec →
      TcpSegmentRfc.Rep decoded.options arv.segment.options →
      (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false →
      (ce = true → arv.ce = true) →
      (arv.ce = true → c.agreed.ecn = .On → ce = true) →
      network inc.pair = some net →
      m.localAddress = inc.pair.localSocket.address →
      arv.segment.header.dstPort = inc.pair.localSocket.port →
      arv.segment.header.srcPort = inc.pair.remoteSocket.port →
      arv.returnRoute = none →
      rxVerd c arv.segment ≠ .rejectSendAck →
      rxVerd c arv.segment ≠ .dropMissingTs →
      arv.segment.header.flags.rst = false → arv.segment.header.flags.syn = false →
      arv.segment.header.flags.ack = true → arv.segment.header.flags.fin = false →
      Lookup.discardsIngress arv = false →
      (∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
        (openRx c c.now.val bts arv .process ceHon q samp)) →
      arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2) →
      arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
          ok (arrive.Reply.None, c') →
      seq.lift_seq c.send.una sg.ack = ok ack →
      -- Not one of the three discharged `Established` slices (an ESTABLISHED row has
      -- `recv.fin = false` by `RowsInv.est_recv_fin`):
      ¬ (c.state = .Established ∧ ¬ TcpLayerArrive.KeptFin c ∧
          rxVerd c arv.segment = .accept ∧
          ((c.send.una.val < ack.val ∧ ¬ advEntered c c2 ack ∧ ¬ eceCut c sg) ∨
           (arv.segment.header.flags.urg = false ∧
            arv.segment.header.ack = UInt32.ofNat c.send.una.val ∧
              ((sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
                  TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window) ∨
               (c2.congestion.recovery = c.congestion.recovery ∧
                  c2.send_cold.ep_seg_sent = c.send_cold.ep_seg_sent))))) →
      -- Not the discharged ESTABLISHED advancing ACK whose in-order text stops before a
      -- retained FIN's backing run (`est_adv_pending_fin_procOut`):
      ¬ (c.state = .Established ∧ TcpLayerArrive.KeptFin c ∧ rxVerd c arv.segment = .accept ∧
          arv.segment.header.flags.urg = false ∧
          c.send.una.val < ack.val ∧ ¬ advEntered c c2 ack ∧ ¬ eceCut c sg ∧
          ∃ position textPosition : U64,
            seq.lift_seq c.recv.next sg.seq = ok position ∧
            position + core.convert.num.FromU64Bool.from ((sg.flags &&& arrive.SYN) != 0#u8) =
              ok textPosition ∧
            textPosition.val ≤ c.recv.next.val ∧
            c.recv.next.val - textPosition.val < sg.text.val ∧
            TcpLayerTopCloseArriveTextSpec.CappedTextBeforeFinRun
              mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
              (bufLaw laws) (runsLaw laws) c sg textPosition) →
      s'.clock.val = (tcpHostForm config.receive_bytes key).clock l now →
      s'.owed = s.owed → s'.owed_start = s.owed_start → s'.owed_len = s.owed_len →
      s'.key = s.key → s'.turn = s.turn →
      s'.reports_owed = (s.reports_owed || c.reports.pending || c'.reports.pending) →
      s'.advice_owed = s.advice_owed →
      s'.deferred_mask = s.deferred_mask → s'.deferred_at = s.deferred_at →
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows →
      (∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) →
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some c') →
      ∃ ceHon q samp rest inc' urg,
        ProcOut mem laws config key s' cs l
          ((tcpHostForm config.receive_bytes key).clock l now) at_ c c' init inc
          (openRx c c.now.val bts arv .process ceHon q samp) m rest inc' urg

/-- **Assemble `DataQuietGoPlusStep` directly from `DataQuietGoLeafResidual`** and all discharged
sub-obligations in Section 1. -/
theorem dataQuietGoPlusStep_of_leaf (leaf : DataQuietGoLeafResidual) : DataQuietGoPlusStep := by
  intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m sg
    bytes netR decoded sack sack_len ce
    hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 hrec env hnow hrecv hdec hsg hbts harv hrep
    hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2 hrst hsyn hack hfin hingress hact hgo hrun
    (fun ⟨_, k, _⟩ => hnoKept k) hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
  obtain ⟨ack, hlift, _, _⟩ := open_go_ack_lift env hgo
  obtain ⟨tv, htv, -⟩ := TcpLayerTopCloseSpec.tx_tsval_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c
  obtain ⟨hseg, hbytes, _, _⟩ := segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep
  have hs_le : s.clock.val ≤ s'.clock.val := by
    rw [hclk, hrel.clock_inv.clock_eq]
    exact TcpLayerTopDataKept.latest_le_clock l now
  have hc_le : c.now.val ≤ s'.clock.val := by rw [hnow, hclk]
  have hret_imp : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood := by
    rw [hrr]; intro h0; cases h0
  by_cases hbase : c.state = .Established ∧ c.recv.fin = false ∧ ¬ TcpLayerArrive.KeptFin c ∧
      rxVerd c arv.segment = .accept
  · obtain ⟨hest, hrfin, hnoKept, hverd⟩ := hbase
    have hft : HasFourTuple c.state := by rw [hest]; trivial
    by_cases hadv_slice : c.send.una.val < ack.val ∧ ¬ advEntered c c2 ack ∧ ¬ eceCut c sg
    · obtain ⟨hadv, hno_ent, hncut⟩ := hadv_slice
      obtain ⟨hreact_leaf, hclock⟩ :=
        leaf.established_adv_accept hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hseg
          hnet hrr hest hrfin (Or.inl hnoKept) hverd hrst hsyn hack hfin hgo hrun hlift hadv htv
          hno_ent hncut
      have hreact : ∀ q (optUrg : Option Nat),
          AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
            (openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c) q
              (sampOf c sg.stamps ack tv))
            m (rttOf c sg.stamps ack tv) optUrg
            (some ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩)
            false := by
        by_cases hcc : c.congestion.recovery ≠ .Fast ∧
            ((rttOf c sg.stamps ack tv).isSome = true ∨
              (c.agreed.stamps = .Off ∧ (c.karn.active = false ∨ c.karn.seq.val ≤ ack.val))) ∧
            (c.settings.algorithm = .Reno ∨
              (c.settings.algorithm = .Cubic ∧
                (c'.congestion.cwnd.val ≤ c.congestion.cwnd.val ∨
                  (c.congestion.cwnd.val ≤ c.congestion.ssthresh.val ∧
                    c'.congestion.cwnd.val ≤ c.congestion.cwnd.val + c.congestion.mss.val))))
        · exact est_adv_cc_reaction_ok_of_karn_or_sample hrel hR hRows hslot hcs_nm hmatch0 hrec
            env hnow hseg hrst hsyn hack hnet hdst hsrc hrr hgo hrun hest hrfin (Or.inl hnoKept) hfin hverd
            hbytes hlift hadv htv hcc.1 hno_ent hncut hcc.2.1 hcc.2.2
        · exact hreact_leaf hcc
      subst hbts
      obtain ⟨c5, c6, hout, _⟩ := est_adv_procOut_of_hold_clock (s' := s')
        hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hdec hsg rfl hrep hdisc
        hce hce_back hnet hloc hdst hsrc hret_imp hingress hrst hsyn hack hfin hest hrfin
        hnoKept hverd hgo hrun hlift hadv htv hno_ent hncut hs_le hc_le hreact hclock
      exact ⟨ce && ecnOn c, _, _, _, _, _, hout⟩
    · by_cases hurg : arv.segment.header.flags.urg = false
      swap
      · exact leaf.other_go hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 hrec env hnow
          hrecv hdec hsg hbts harv hrep hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2
          hrst hsyn hack hfin hingress hact hgo hrun hlift
          (by
            rintro ⟨_, _, _, h1 | ⟨h2, _⟩⟩
            · exact hadv_slice h1
            · exact hurg h2)
          (fun ⟨_, k, _⟩ => hnoKept k) hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
      by_cases hak : arv.segment.header.ack = UInt32.ofNat c.send.una.val
      · by_cases hthird : sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
            TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window
        · have hclock :=
            leaf.established_same_third hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow
              hseg hnet hrr hest hrfin hnoKept hverd hurg hrst hsyn hack hfin hak hgo hrun hthird
          subst hbts
          obtain ⟨hout, _⟩ := est_same_ack_third_procOut_of_cut_clock (s' := s')
            hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hdec hsg harv hdisc
            hce hce_back hnet hloc hdst hsrc hret_imp hrr hingress hrst hsyn hack hfin hurg hest
            hrfin hnoKept hverd hak hgo hrun hthird hs_le hc_le hclock
          exact ⟨ce && ecnOn c, _, none, _, _, none, hout⟩
        · by_cases hsame_kept : c2.congestion.recovery = c.congestion.recovery ∧
              c2.send_cold.ep_seg_sent = c.send_cold.ep_seg_sent
          · have hstep_cut :=
              leaf.established_same_quiet hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env
                hnow hseg hnet hrr hest hrfin hnoKept hverd hurg hrst hsyn hack hfin hak hgo hrun
                hthird hsame_kept.1 hsame_kept.2
            have hretrans :
                let x := openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c)
                  (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len)) none
                let rs := quietReaction c c' c.now.val (decide (eceCut c sg))
                Fld.retrans_sync.holds (bufLaw laws) (runsLaw laws)
                  (l ++ procEv (slotRecordId at_ c) inc.pair x m ::
                    rs.map (reactCall (slotRecordId at_ c)))
                  (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: rs)) :=
              same_ack_retrans_sync_any hR hRows hslot hcs_nm hmatch0 env hseg hrst hsyn hack hgo
                hrun hest hrfin hnoKept hfin hverd hbytes hak rfl rfl rfl
                (quietReaction_quiet c c' c.now.val (decide (eceCut c sg)))
            by_cases hnc : ¬ eceCut c sg
            · subst hbts
              obtain ⟨hout, _⟩ := est_same_ack_quiet_no_eceCut_procOut (s' := s')
                hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hdec hsg harv hdisc
                hce hce_back hnet hloc hdst hsrc hret_imp hrr hingress hrst hsyn hack hfin hurg
                hest hrfin hnoKept hverd hak hgo hrun hthird hsame_kept.1 hsame_kept.2 hnc hs_le
                hc_le (fun _ => hretrans)
              exact ⟨ce && ecnOn c, _, none, _, _, none, hout⟩
            · have hcut : eceCut c sg := Classical.not_not.mp hnc
              obtain ⟨hstep_full, hlatch_full, hclock_cut⟩ := hstep_cut hcut
              have hiu : c.send.iss.val < c.send.una.val := by
                have states := (hRows.syn_una_iss_sync at_ c hslot hft).2
                by_contra notPast
                have same : c.send.una = c.send.iss :=
                  UScalar.eq_of_val_eq (by have := env.iss_le_una; omega)
                rcases states same with h0 | h0 | h0 | h0 <;> rw [hest] at h0 <;> cases h0
              have hrtimer_armed :=
                same_ack_rtimer_armed_of_clock hrel hR hcs_nm hmatch0 env hnow hest hiu hclock_cut
              subst hbts
              obtain ⟨hout, _⟩ := est_same_ack_quiet_procOut (s' := s')
                hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hdec hsg harv hdisc
                hce hce_back hnet hloc hdst hsrc hret_imp hingress hrst hsyn hack hfin hurg hest
                hrfin hnoKept hverd hak hgo hrun hthird hsame_kept.1 hsame_kept.2 hs_le hc_le
                hstep_full hlatch_full (fun _ => hclock_cut) hretrans hrtimer_armed
              exact ⟨ce && ecnOn c, _, none, _, _, none, hout⟩
          · exact leaf.other_go hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 hrec env hnow
              hrecv hdec hsg hbts harv hrep hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2
              hrst hsyn hack hfin hingress hact hgo hrun hlift
              (by
                rintro ⟨_, _, _, h1 | ⟨_, _, h2 | h3⟩⟩
                · exact hadv_slice h1
                · exact hthird h2
                · exact hsame_kept h3)
              (fun ⟨_, k, _⟩ => hnoKept k) hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
      · exact leaf.other_go hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 hrec env hnow
          hrecv hdec hsg hbts harv hrep hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2
          hrst hsyn hack hfin hingress hact hgo hrun hlift
          (by
            rintro ⟨_, _, _, h1 | ⟨_, h2, _⟩⟩
            · exact hadv_slice h1
            · exact hak h2)
          (fun ⟨_, k, _⟩ => hnoKept k) hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
  · by_cases hb1 : (c.state = .Established ∧ TcpLayerArrive.KeptFin c ∧ rxVerd c arv.segment = .accept ∧
          arv.segment.header.flags.urg = false ∧
          c.send.una.val < ack.val ∧ ¬ advEntered c c2 ack ∧ ¬ eceCut c sg ∧
          ∃ position textPosition : U64,
            seq.lift_seq c.recv.next sg.seq = ok position ∧
            position + core.convert.num.FromU64Bool.from ((sg.flags &&& arrive.SYN) != 0#u8) =
              ok textPosition ∧
            textPosition.val ≤ c.recv.next.val ∧
            c.recv.next.val - textPosition.val < sg.text.val ∧
            TcpLayerTopCloseArriveTextSpec.CappedTextBeforeFinRun
              mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
              (bufLaw laws) (runsLaw laws) c sg textPosition)
    · obtain ⟨hest, kept, hverd, hurgA, hadv, hno_ent, hncut, position, textPosition, liftedStart,
        textStart, inOrder, newText, gap⟩ := hb1
      have hrfin : c.recv.fin = false := hRows.est_recv_fin at_ c hslot hest
      have noUrgBit : (sg.flags &&& arrive.URG) = 0#u8 :=
        TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_urg sg.flags)
          (hseg.flags ▸ hurgA)
      have geom : TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg :=
        Or.inr ⟨kept, noUrgBit, position, textPosition, liftedStart, textStart, inOrder, newText, gap⟩
      obtain ⟨hreact_leaf, hclock⟩ :=
        leaf.established_adv_accept hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hseg
          hnet hrr hest hrfin geom hverd hrst hsyn hack hfin hgo hrun hlift hadv htv
          hno_ent hncut
      have hreact : ∀ q (optUrg : Option Nat),
          AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
            (openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c) q
              (sampOf c sg.stamps ack tv))
            m (rttOf c sg.stamps ack tv) optUrg
            (some ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩)
            false := by
        by_cases hcc : c.congestion.recovery ≠ .Fast ∧
            ((rttOf c sg.stamps ack tv).isSome = true ∨
              (c.agreed.stamps = .Off ∧ (c.karn.active = false ∨ c.karn.seq.val ≤ ack.val))) ∧
            (c.settings.algorithm = .Reno ∨
              (c.settings.algorithm = .Cubic ∧
                (c'.congestion.cwnd.val ≤ c.congestion.cwnd.val ∨
                  (c.congestion.cwnd.val ≤ c.congestion.ssthresh.val ∧
                    c'.congestion.cwnd.val ≤ c.congestion.cwnd.val + c.congestion.mss.val))))
        · exact est_adv_cc_reaction_ok_of_karn_or_sample hrel hR hRows hslot hcs_nm hmatch0 hrec
            env hnow hseg hrst hsyn hack hnet hdst hsrc hrr hgo hrun hest hrfin geom hfin hverd
            hbytes hlift hadv htv hcc.1 hno_ent hncut hcc.2.1 hcc.2.2
        · exact hreact_leaf hcc
      subst hbts
      exact ⟨ce && ecnOn c, _, _, _, _, _, est_adv_pending_fin_procOut (s' := s')
        hrel hR hRows hNB hslot hcs_nm hmatch0 hrec env hnow hrecv hdec hsg rfl hrep hdisc
        hce hce_back hnet hloc hdst hsrc hret_imp hingress hrst hsyn hack hfin hest hrfin
        kept hurgA liftedStart textStart inOrder newText gap hverd hgo hrun hlift hadv htv
        hno_ent hncut hs_le hreact hclock⟩
    · exact leaf.other_go hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 hrec env hnow
        hrecv hdec hsg hbts harv hrep hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2
        hrst hsyn hack hfin hingress hact hgo hrun hlift
        (fun ⟨h1, h3, h4, _⟩ => hbase ⟨h1, hRows.est_recv_fin at_ c hslot h1, h3, h4⟩)
        hb1 hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat

section Producers

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **Direct `TcpTopInvPlus` discharge of `dataQuietEst`** from `DataQuietGoLeafResidual`. -/
theorem dataQuietEst_plus_of_leaf (leaf : DataQuietGoLeafResidual) :
    ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopInvPlus mem laws config key s l h →
      ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
        src dst net bytes sy (ce : Bool) base effective at_ row,
        let r := tcpHostForm config.receive_bytes key
        let t := r.clock l now
        let prelude : List (CallsEv Msg) := if ce then [] else [.clockTick t]
        b = .Upward (.Transport proto dg) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
        network_of src dst = ok (some net) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
        DestinationUnicast b →
        syns_of dg = ok sy → ce_of net dg = ok ce →
        TcpTopInvPlus mem laws config key base (l ++ prelude) h →
        r.clock (l ++ prelude) effective = t →
        TargetsRow mem base b at_ row false → row.state = .Established →
        ¬ (row.timers.wake.val ≤ (effNow base effective).val ∧ row.timers.wake.val < seq.FAR.val) →
        ∃ i after es, Tcp.take_general mem base net bytes sy ce effective = ok (.Row i, after) ∧
          TcpTopRel mem laws config key after ((l ++ prelude) ++ es) (h ++ [.below b]) ∧
          r.At t es ∧ OnTime r (l ++ prelude) es t t := by
  intro _ l h now b _ proto dg src dst net bytes sy ce base effective at_ row _ _ _
    hb ha hn hd huni hsy hce relPlus hclk htarg hst hnotDue
  have hopen : IsOpenDataState row.state := by simp [IsOpenDataState, hst]
  exact dataQuiet_open_step_plus now effective b proto dg src dst net bytes sy ce at_ row
    hb ha hn hd huni hsy hce relPlus hclk htarg hopen hnotDue
    (dataQuietGoPlusStep_of_leaf leaf)

/-- **Direct `TcpTopInvPlus` discharge of `dataQuietOther`** (`FinWait1`, `FinWait2`,
`CloseWait`) from `DataQuietGoLeafResidual`. -/
theorem dataQuietOther_plus_of_leaf (leaf : DataQuietGoLeafResidual) :
    ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopInvPlus mem laws config key s l h →
      ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
        src dst net bytes sy (ce : Bool) base effective at_ row,
        let r := tcpHostForm config.receive_bytes key
        let t := r.clock l now
        let prelude : List (CallsEv Msg) := if ce then [] else [.clockTick t]
        b = .Upward (.Transport proto dg) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
        network_of src dst = ok (some net) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
        DestinationUnicast b →
        syns_of dg = ok sy → ce_of net dg = ok ce →
        TcpTopInvPlus mem laws config key base (l ++ prelude) h →
        r.clock (l ++ prelude) effective = t →
        TargetsRow mem base b at_ row false →
        (row.state = .FinWait1 ∨ row.state = .FinWait2 ∨ row.state = .CloseWait) →
        ¬ (row.timers.wake.val ≤ (effNow base effective).val ∧ row.timers.wake.val < seq.FAR.val) →
        ∃ i after es, Tcp.take_general mem base net bytes sy ce effective = ok (.Row i, after) ∧
          TcpTopRel mem laws config key after ((l ++ prelude) ++ es) (h ++ [.below b]) ∧
          r.At t es ∧ OnTime r (l ++ prelude) es t t := by
  intro _ l h now b _ proto dg src dst net bytes sy ce base effective at_ row _ _ _
    hb ha hn hd huni hsy hce relPlus hclk htarg hst hnotDue
  have hopen : IsOpenDataState row.state := by
    rcases hst with h0 | h0 | h0 <;> simp [IsOpenDataState, h0]
  exact dataQuiet_open_step_plus now effective b proto dg src dst net bytes sy ce at_ row
    hb ha hn hd huni hsy hce relPlus hclk htarg hopen hnotDue
    (dataQuietGoPlusStep_of_leaf leaf)

/-- **End-to-end `DataArrivePlus` producer over `TcpTopInvPlus`** from `dataDuePlus` and
`DataQuietGoLeafResidual`. -/
theorem dataArrive_plus_of_due_and_leaf
    (dataDuePlus : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopInvPlus mem laws config key s l h →
      ∀ at_ row, TargetsRow mem s b at_ row false → IsOpenDataState row.state →
      (row.timers.wake.val ≤ (effNow s now).val ∧ row.timers.wake.val < seq.FAR.val) →
      ArriveObl mem laws config key s l h now b)
    (leaf : DataQuietGoLeafResidual) :
    DataArrivePlus mem laws config key := by
  intro s l h now b relPlus phase
  obtain ⟨at_, row, htarg, hopen⟩ := phase
  by_cases hdue : row.timers.wake.val ≤ (effNow s now).val ∧ row.timers.wake.val < seq.FAR.val
  · exact dataDuePlus now b relPlus at_ row htarg hopen hdue
  · refine TcpLayerTopDataPhaseSelect.arrive_selected_of_general_step_unicast relPlus.toRel htarg ?_
    intro proto dg src dst net bytes sy ce base effective _ _ _ hb ha hn hd unicast
      hsy hce hroute _ hclk htarg'
    have huni : DestinationUnicast b := by
      intro p' dg' s' d' n' hb' ha' hn'
      have hdg : dg' = dg := by
        have heq := hb'.symm.trans hb
        cases heq
        rfl
      subst hdg
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (ha'.symm.trans ha))
      obtain rfl := Option.some.inj (Result.ok_injective (hn'.symm.trans hn))
      exact unicast
    have hnotDueB : ¬ (row.timers.wake.val ≤ (effNow base effective).val ∧
        row.timers.wake.val < seq.FAR.val) := by
      rw [effNow_route_eq mem s base now effective ce hroute]
      exact hdue
    have relPlusB : TcpTopInvPlus mem laws config key base
        (l ++ (if ce then [] else [.clockTick ((tcpHostForm config.receive_bytes key).clock l now)]))
        h := by
      cases ce with
      | true =>
        simp only [↓reduceIte, List.append_nil] at hroute ⊢
        rw [hroute.1]; exact relPlus
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hroute ⊢
        obtain ⟨relClk, _, _⟩ := tcpTopInvPlus_clock_step now relPlus
        exact tcpTopInvPlus_of_obsEq hroute.1 relClk
    exact dataQuiet_open_step_plus now effective b proto dg src dst net bytes sy ce at_ row
      hb ha hn hd huni hsy hce relPlusB hclk htarg' hopen hnotDueB
      (dataQuietGoPlusStep_of_leaf leaf)

end Producers

#print axioms retrans_timer_ge_lastSend_of_timer_eq
#print axioms same_ack_retrans_sync_of_no_flight
#print axioms third_budget_of_gt_one
#print axioms est_adv_honce_of_karn_or_sample
#print axioms not_fast2_of_not_fast_and_not_advEntered
#print axioms adv_ece_no_eceCut_congestion
#print axioms adv_cc_ack_of_no_eceCut
#print axioms est_adv_reno_reaction_ok_of_no_eceCut
#print axioms est_adv_reno_reaction_ok_of_karn_or_sample
#print axioms est_adv_reno_reaction_ok_of_full_ack_stamps_off
#print axioms ccAck_frame
#print axioms adv_record_ca_cubic
#print axioms record_repair_cubic
#print axioms adv_cubic_record
#print axioms est_adv_cubic_reaction_ok_of_no_eceCut
#print axioms est_adv_cubic_reaction_ok_of_slow_start_or_no_grow
#print axioms est_adv_cc_reaction_ok_of_karn_or_sample
#print axioms same_ack_no_eceCut_not_fast_cong_eq
#print axioms same_ack_no_eceCut_not_fast_quietReaction_nil
#print axioms est_same_ack_quiet_step_and_latch_of_no_eceCut
#print axioms same_ack_ecn_sync_slice_cut
#print axioms same_ack_ecn_sync_quiet_no_eceCut
#print axioms est_same_ack_quiet_no_eceCut_procOut
#print axioms same_ack_rtimer_armed_of_clock
#print axioms sndState_effWnd_le_wnd
#print axioms zeroWindowRegime_of_peerAckWindow_zero
#print axioms retrans_obs_append_quiet
#print axioms sameStall_append_quiet
#print axioms sameStall_snoc_received
#print axioms same_ack_retrans_walk
#print axioms same_ack_retrans_fields
#print axioms zeroWindowRegime_of_row_snd_sync
#print axioms same_ack_retrans_sync_any
#print axioms same_ack_ecn_sync_third_cut
#print axioms est_same_ack_third_procOut_of_cut_clock
#print axioms adv_ecn_walk_nocut
#print axioms adv_ecn_sync_slice_nocut_of_hold_clock
#print axioms est_adv_procOut_of_hold_clock
#print axioms rxVerd_accept_or_outsideWindow
#print axioms outsideWindow_zeroWindow_of_actionOk
#print axioms open_go_missingStamp_and_checksPass
#print axioms receiveQueueOk_of_untaken_or_nil
#print axioms open_data_peerFinSeq_isSome_eq_recv_fin
#print axioms open_data_ourFinAcked_eq
#print axioms open_data_crossingAckCompatible
#print axioms other_go_procOut_of_procRowOk
#print axioms dataQuietGoPlusStep_of_leaf
#print axioms dataQuietEst_plus_of_leaf
#print axioms dataQuietOther_plus_of_leaf
#print axioms dataArrive_plus_of_due_and_leaf

end TcpLayerTopDataArriveQuietResidual
