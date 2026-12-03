import TcpLayerTopOpenGoSettle
import TcpLayerStepClock
import TcpLayerTopTimersRtoRfc
import TcpLayerTopDataArriveQuietInputs
import TcpLayerTopDataGeneralGoTextStay
import TcpLayerTopCloseArriveClosingGoStep
import TcpLayerTopCloseArrivePeerFinInputs
import TcpLayerTopTimersIdleRestart
import TcpLayerTopDataProcTail
import TcpLayerTopHandshakeSynSentCrossingSync
import TcpLayerTopCubicSync
import TcpLayerTopDataGeneralGoHostAckRead
import TcpLayerTopDataGeneralGoHostSameAckFields
import TcpLayerTopHandshakeSynRecvGoCong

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
   - `accept_ack_ece_no_eceCut_congestion`, `adv_ece_no_eceCut_congestion` &
     `adv_cc_ack_of_no_eceCut`: proves that on an advancing ACK in any state but SYN-RECEIVED and
     TIME-WAIT (SND.UNA at ISS or past it), outside fast recovery with `¬ advEntered c c2 ack`
     and `¬ eceCut c sg`, given a receive tail that keeps the congestion state,
     `CcAck c.settings.algorithm c.congestion c'.congestion c.send.una.val c.send.max.val` (and
     `OpenAck` when `c.settings.algorithm = .Reno`) holds **unconditionally** — with **zero**
     `c.agreed.ecn = .Off` and **zero** `c.send_cold.prev_loss_end = 0#u64` premises.
   - `adv_post_una_any` and `adv_honce_any`: the RTT obligation of every advancing ACK, with or
     without an RTT sample (`TcpLayerTopDataGeneralGoRttInputs.honce_open`).
   - `adv_record_ca_cubic`, `repair_old_cubic`, `record_repair_cubic`, `adv_cubic_record`,
     `adv_cubic_cw_bound_any` (growth bounded through `RowMatchesInc.cubic_sync`,
     `est_adv_cubic_cw_bound`), `adv_open_reaction_ok_any` (cases on the controller) and
     `adv_fast_reaction_ok_any`: `AdvReactionOk` of an advancing ACK without SACK entry, outside
     and in fast recovery, on any open-data, CLOSING or LAST-ACK row past our SYN.

3. **Advancing-ACK `Fld.ecn_sync`** uses the shared readback for an ACK
   without an ECN cut.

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
   - `est_same_ack_quiet_no_eceCut_procOut` uses the shared same-ACK ECN proof.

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

6. **The arms of `dataQuietGoPlusStep_of_arms` and drop-in `TcpTopInvPlus` producers**:
   - `dataQuietGoPlusStep_of_arms`: `DataQuietGoPlusStep` from the proved arms (`other_go_unreachable`)
   - `dataQuietEst_plus_of_arms`, `dataQuietOther_plus_of_arms`,
     `dataArrive_plus_of_due_and_arms`.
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
open TcpLayerTopDataGeneralGoAdvCongCc (advEntered entryReaction adv_ece_no_eceCut_congestion)
open TcpLayerTopDataGeneralGoSameAckFields
  (eceBlock eceGuard eceCut SameAckFirst same_ack_ecn_row ece_bit open_fields
   quietReaction_time)
open TcpLayerTopDataGeneralGoSameAckCong (quietReaction)
open TcpLayerTopDataGeneralGoSameAckReact
  (QuietReact quietReact_reaction quietReact_react quietReaction_quiet lossSuffix_quiet
   react_kept react_frame procInc_cons_split reads_kept same_ack_procRowOk_react
   QuietEntry quietEntry_react urgent_quiet_entries)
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
open TcpLayerStepClock (effNow)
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

variable {M Bf Rn Rw Ow Ls : Type}
  {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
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

/-- **The data flight against the log's outstanding segments.** The flight from a
lower bound `u` (at or above the row's SND.UNA; the log's SND.UNA) up to SND.MAX,
without the SYN and FIN octets, against the outstanding segments of a log `tr`
that extends the record's log (the sends `FlightCover` names are in it). -/
theorem flight_le_outstandingSegments {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {tr : List (Entry Msg)} {u : U64}
    (h : TcpLayerTopRowRecovery.FlightCover row inc) (four : HasFourTuple row.state)
    (hlog : ∃ rest, tr = entries inc.log ++ rest)
    (hiss : (sndState inc.agreed (proj tr)).iss.isSome = true)
    (hU : (sndState inc.agreed (proj tr)).una = UInt32.ofNat u.val)
    (hN : (sndState inc.agreed (proj tr)).nxt = UInt32.ofNat row.send.max.val)
    (hlo : row.send.una.val ≤ u.val)
    (hspan : row.send.max.val - u.val < 4294967296)
    (hissle : row.send.iss.val ≤ u.val) :
    (row.send.max.val - u.val) -
        (TcpLayerTopCloseArriveCcSpec.recoverySynLen row u row.send.max +
          TcpLayerTopCloseArriveCcSpec.recoveryFinLen row u row.send.max) ≤
      outstandingSegments inc.agreed tr * row.send_cold.largest_flight_segment.val := by
  obtain ⟨rest, rfl⟩ := hlog
  have hS : (TcpLayerTopCloseArriveCcSpec.recoverySynLen row u row.send.max = 1 ∧
        u.val = row.send.iss.val ∧ u.val < row.send.max.val) ∨
      (TcpLayerTopCloseArriveCcSpec.recoverySynLen row u row.send.max = 0 ∧
        ¬ (u.val = row.send.iss.val ∧ u.val < row.send.max.val)) := by
    unfold TcpLayerTopCloseArriveCcSpec.recoverySynLen
    by_cases hc : u.val = row.incarnation.send.iss.val ∧ u.val < row.send.max.val
    · exact Or.inl ⟨by split <;> [rfl; contradiction], hc⟩
    · exact Or.inr ⟨by split <;> [contradiction; rfl], hc⟩
  have hF : ∀ p, (match row.incarnation.send.fin with
        | .Sent q => some q.val
        | _ => none) = some p →
      u.val ≤ p → p < row.send.max.val →
      1 ≤ TcpLayerTopCloseArriveCcSpec.recoveryFinLen row u row.send.max := by
    intro p hp h1 h2
    unfold TcpLayerTopCloseArriveCcSpec.recoveryFinLen
    cases hf : row.incarnation.send.fin with
    | None => rw [hf] at hp; simp at hp
    | Queued => rw [hf] at hp; simp at hp
    | Sent q =>
      rw [hf] at hp
      have hqp : q.val = p := Option.some.inj hp
      show 1 ≤ (if u.val ≤ q.val ∧ q.val < row.send.max.val then 1 else 0)
      split
      · exact Nat.le_refl 1
      · rename_i hn
        exact absurd ⟨by omega, by omega⟩ hn
  unfold outstandingSegments
  try dsimp only
  refine data_cover_count u.val row.send.max.val row.send.iss.val
    row.send_cold.largest_flight_segment.val _ _
    (match row.incarnation.send.fin with | .Sent q => some q.val | _ => none) _ hS hF hissle hspan
    (fun k h1 h2 hk hfk => ?_)
  obtain ⟨i, s, n, σ, hi, hs, hseq, c1, c2, c3⟩ := h four k (Nat.le_trans hlo h1) h2 hk
    (fun p hp hkp => by
      apply hfk
      subst hkp
      have hp' : row.incarnation.send.fin = .Sent p := hp
      rw [hp'])
  have hlt : i < (entries inc.log).length := (List.getElem?_eq_some_iff.mp hi).1
  have hi' : (entries inc.log ++ rest)[i]? = some (.sent s n) := by
    rw [List.getElem?_append_left hlt]; exact hi
  have hs' : streamSend inc.agreed (proj ((entries inc.log ++ rest).take i)) s.seg = true := by
    rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]; exact hs
  refine ⟨s.seg.header.seq, ?_, ?_⟩
  · rw [List.mem_eraseDups]
    refine List.mem_filterMap.mpr ⟨((entries inc.log ++ rest).take i, .sent s n),
      mem_prefixes_of_getElem hi', ?_⟩
    show (if streamSend inc.agreed (proj ((entries inc.log ++ rest).take i)) s.seg &&
        (List.range s.seg.segLen).any (fun j => outstanding (sndState inc.agreed
          (proj (entries inc.log ++ rest))) (s.seg.header.seq + UInt32.ofNat j))
      then some s.seg.header.seq else none) = some s.seg.header.seq
    have hcond : (streamSend inc.agreed (proj ((entries inc.log ++ rest).take i)) s.seg &&
        (List.range s.seg.segLen).any (fun j => outstanding (sndState inc.agreed
          (proj (entries inc.log ++ rest))) (s.seg.header.seq + UInt32.ofNat j))) = true := by
      rw [hs', Bool.true_and]
      exact List.any_eq_true.mpr ⟨k - σ, List.mem_range.mpr (by omega), by
        show outstanding (sndState inc.agreed (proj (entries inc.log ++ rest)))
          (s.seg.header.seq + UInt32.ofNat (k - σ)) = true
        rw [hseq, ← UInt32.ofNat_add, show σ + (k - σ) = k by omega]
        exact TcpLayerTopDataGeneralGoAdvRow.outstanding_of_nat _ _ _ _ hiss hU hN h1 h2 hspan⟩
    simp only [hcond, ↓reduceIte]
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
  have hu := TcpLayerTopDataGeneralGo.sndState_una_snoc_rx_at_una a (proj tr) x (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak)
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

/-- **The SACK entry's budget on an advancing ACK** (RFC 6675 section 5, RFC 5681
section 4.3): when the ACK to `ack` above SND.UNA takes the SACK entry (`advEntered`),
the new episode's segment budget the processed row `c'` carries (the ACK check's cold
send state, `hcold`) is at most half the outstanding segments of the record's log after
the arrival and any entries `rest` that leave the send stream alone (`hrest`), and at
least one. `init_recovery_budget` bounds it by the data flight SND.MAX - `ack` in
largest-flight-segment units (`adv_entry_row`; the ACK check keeps the largest flight
segment below SND.MAX, `arrive_ack_with_go_sender_kept`); every octet of that flight lies
in a send of the record's log within one largest flight segment of its start
(`FlightCover`, `flight_le_outstandingSegments` from the new SND.UNA), and those sends are
still outstanding after the arrival. -/
theorem adv_entry_budget {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    {rest : List (Entry Msg)}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hcover : TcpLayerTopRowRecovery.FlightCover c inc)
    (hft : HasFourTuple c.state)
    (notSynReceived : c.state ≠ .SynReceived) (notTimeWait : c.state ≠ .TimeWait)
    (hiu : c.send.iss.val < c.send.una.val)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (hsaved : c.congestion.recovery = .Fast → c.send_cold.loss_flight.val ≤ 1073741821)
    (huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val)
    (hrest : proj rest = [])
    (hcold : c'.send_cold = c2.send_cold)
    (hent : advEntered c c2 ack) :
    c'.send_cold.ep_seg_budget.val ≤
      max (outstandingSegments inc.agreed (entries inc.log ++ Entry.received x m :: rest) / 2) 1 := by
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  -- the ACK lies within the window: SND.UNA - MAX.SND.WND <= ack <= SND.MAX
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
  have hsum : c.congestion.recovery = .Fast →
      ack.val + max c.send_cold.loss_flight.val 1 < 2 ^ 64 := by
    intro hF
    have := env.max_lim
    have := hsaved hF
    have hLv : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
    have : max c.send_cold.loss_flight.val 1 ≤ 1073741821 := by omega
    omega
  -- the row the SACK entry leaves: the budget against the flight SND.MAX - `ack`
  obtain ⟨-, -, -, -, -, -, hlt, -, -, -, -, hrow, -⟩ :=
    TcpLayerTopDataGeneralGoAdvCongCc.adv_entry_row (iR := iR) (iM := iM) lwE env.sacked hlim
      env.cong notSynReceived notTimeWait hiu env.next_lim env.send_shift hgo hlift hadv range.2
      env.cold hsum hent
  obtain ⟨-, -, -, -, hkeep⟩ :=
    TcpLayerArrive.arrive_ack_with_go_sender_kept iR iM eR eM c c2 sg sack sack_len hgo
  have hL : c2.send_cold.largest_flight_segment = c.send_cold.largest_flight_segment :=
    hkeep ack hlift hlt
  -- the log after the arrival and `rest`
  set T : List (Entry Msg) := entries inc.log ++ Entry.received x m :: rest with hT
  have hprojT : proj T = inc.proto ++ [.received x] := by
    rw [hT, show entries inc.log ++ Entry.received x m :: rest =
        (entries inc.log ++ [Entry.received x m]) ++ rest by simp,
      TcpLayerTopDataRfc.proj_append, hrest, List.append_nil,
      TcpLayerTopRowRecovery.proj_snoc_received]
    rfl
  have hiss0 : (sndState inc.agreed inc.proto).iss.isSome = true := by
    rw [(hm.snd_sync hft (by have := env.una_le_max; omega)).1]; rfl
  have hissT : (sndState inc.agreed (proj T)).iss.isSome = true := by
    rw [hprojT, (TcpLayerTopDataGeneralGoHost.sndState_snoc_rx_iss_nxt _ _ _).1]
    exact hiss0
  have hunaT : (sndState inc.agreed (proj T)).una = UInt32.ofNat ack.val := by
    rw [hprojT]; exact huna'
  have hnxtT : (sndState inc.agreed (proj T)).nxt = UInt32.ofNat c.send.max.val := by
    rw [hprojT, (TcpLayerTopDataGeneralGoHost.sndState_snoc_rx_iss_nxt _ _ _).2]
    exact env.snd_nxt
  have hcov := flight_le_outstandingSegments (u := ack) hcover hft
    ⟨Entry.received x m :: rest, rfl⟩ hissT hunaT hnxtT (Nat.le_of_lt hadv)
    (by have := env.flight_le; omega) (by have := env.iss_le_una; omega)
  have hsyn0 : TcpLayerTopCloseArriveCcSpec.recoverySynLen c ack c.send.max = 0 := by
    unfold TcpLayerTopCloseArriveCcSpec.recoverySynLen
    rw [ite_eq_right_iff]
    rintro ⟨h1, -⟩
    have : c.send.iss.val = c.incarnation.send.iss.val := rfl
    omega
  rw [hsyn0, Nat.zero_add] at hcov
  refine third_budget_of_gt_one (fun hgt => ?_)
  rw [hcold] at hgt ⊢
  obtain ⟨hpos, hb⟩ := hrow hgt
  rw [hL] at hpos hb
  exact Nat.le_trans hb (TcpProtoSpec.recovery_budget_le_of_segment_coverage hpos hcov)

#print axioms adv_entry_budget

/-- **A row that takes text in fast recovery has its SYN acknowledged**: SND.UNA = ISS only in
SYN-SENT, SYN-RECEIVED, FIN-WAIT-1 and CLOSING (`RowsInv.syn_una_iss_sync`), and the FIN-WAIT-1 row
a CLOSE in SYN-RECEIVED left keeps SYN-RECEIVED's congestion state, outside fast recovery
(`RowReads.fw1_syn_cong`; RFC 5681 section 2: a duplicate ACK needs SND.UNA > ISS). -/
theorem takesText_iss_lt_una_of_fast {s : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c : conn.Conn Bf Rn} {inc : Inc Msg}
    {rs0 : ReceiveState}
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hrec : RowRecords (runsLaw laws) c inc)
    (ht : TcpLayerTopDataGeneralGoTakesText.TakesText c.state)
    (hfast : c.congestion.recovery = .Fast) :
    c.send.iss.val < c.send.una.val := by
  have hft : HasFourTuple c.state := ht.hasFourTuple
  by_contra hge
  have heq : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by have := env.iss_le_una; omega)
  have hfw1 : c.state = .FinWait1 := by
    rcases (hRows.syn_una_iss_sync at_ c hslot hft).2 heq with h0 | h0 | h0 | h0 <;>
      rcases ht with e | e | e <;> rw [e] at h0 <;> first | exact e | cases h0
  exact (hrec.2.1.fw1_syn_cong (Or.inl hfw1) heq).1.not_fast hfast

#print axioms takesText_iss_lt_una_of_fast

/-- **SND.UNA past ISS on a row whose ACK keeps its state** (`AdvKept`): on ESTABLISHED by
`RowsInv.syn_una_iss_sync` (`peerFin_iss_lt_una_of_not_finWait1`), on FIN-WAIT-1 by `TextAckKept`. -/
theorem advKept_iss_lt_una {s : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c : conn.Conn Bf Rn} {inc : Inc Msg}
    {rs0 : ReceiveState} {sg : arrive.Seg}
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hk : TcpLayerTopDataGeneralGoTakesText.AdvKept c sg)
    (hni : ¬ TcpLayerTopDataGeneralGoTakesText.IssAdv c sg) :
    c.send.iss.val < c.send.una.val := by
  have hkiss : TcpLayerTopDataGeneralGoTakesText.TextIss c := hk.textIss_of hni
  rcases hk.1 with hE | hF
  · exact TcpLayerTopCloseArrivePeerFinInputs.peerFin_iss_lt_una_of_not_finWait1 hRows hslot env
      (by simp [IsOpenDataState, hE]) (by rw [hE]; intro h0; cases h0)
  · exact hkiss (by rw [hF]; intro h0; cases h0)

/-- The receive tail of either `TailGeometry` keeps the congestion state and
the send side the ACK check left, and the row ESTABLISHED
(`go_slice_ack_view_with_retransmit`, `est_tail_alive_fields`): the tail
facts the advancing-ACK reaction lemmas below read. -/
theorem tail_ack_keep_of_geometry
    {s : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs0 : ReceiveState} {arv : Arrival} {sg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool}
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
    (hest : TcpLayerTopDataGeneralGoTakesText.AdvKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length) :
    c'.congestion = c2.congestion ∧ c'.send = c2.send ∧ HasFourTuple c'.state := by
  have hft : HasFourTuple c.state := hest.hasFourTuple
  have hwf := hRows.slot_wf at_ c hslot
  have hle := (hwf.connected hft).next_le_edge
  have hedge := (hwf.connected hft).edge_lt_limit
  have hroom := (hwf.connected hft).window_storage
  have hedge' : c.recv.edge.val < seq.LIMIT.val := Nat.lt_of_lt_of_le hedge (Nat.sub_le _ _)
  obtain ⟨view, -, -, -, -, -, -⟩ :=
    go_slice_ack_view_with_retransmit (bufLaw laws) (runsLaw laws)
      env hmatch0 hwf.recv_ring hwf.early_runs hroom hle hedge' hseg hrst hsyn hack hgo hrun hest.takesText hest.kept
      hrfin hgeometry hfin hverd hbytes
  simp only [ackView, Prod.mk.injEq] at view
  obtain ⟨t_st, -⟩ :=
    est_tail_alive_fields (bufLaw laws) (runsLaw laws) env hmatch0 hwf.recv_ring
      hwf.early_runs hroom hle hedge' hseg hrst hsyn hack hgo hrun hest.takesText hest.kept
      hrfin hgeometry hfin hverd hbytes
  exact ⟨view.2.2.2.2.1, view.2.1, by rw [t_st]; exact ((TcpLayerTopDataGeneralGoTakesText.ack_go_move (bufLaw laws) (runsLaw laws) env hest.takesText hgo).takesText hest.takesText).hasFourTuple⟩

/-- **SND.UNA after an advancing ACK's receive is the lifted ACK**, on any open-data, CLOSING or
LAST-ACK row past our SYN, for the decision `x` of any CE mark and queue: the spec's send state
after `.received x` has SND.UNA at `ack` (`TcpLayerTopDataGeneralGoAckSndRow.go_snd_sync_open` on
the processed row, whose SND.UNA is the ACK check's). -/
theorem adv_post_una_any
    {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ack : U64} {tv : U32}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hseg : SegRel sg arv.segment)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (htailSend : c'.send = c2.send)
    (hiu : c.send.iss.val < c.send.una.val)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val) :
    ∀ ceHon q, (sndState inc.agreed (inc.proto ++ [.received
      (openRx c c.now.val bts arv .process ceHon q (sampOf c sg.stamps ack tv))])).una =
        UInt32.ofNat ack.val := by
  have hshift := TcpLayerTopDataGeneralEnvTrace.snd_shift_of_slot hR env.state
    (by rw [hcs_nm]; simp) hmatch0 hiu env.una_le_max
  have hfl : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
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
  have una2 : c2.send.una = (if c.send.una.val < ack.val then ack else c.send.una) :=
    (hi0 hrng).2.2.2.2.2.2.2.2.2.2.1
  have hc'una : c'.send.una = ack := by rw [htailSend, una2]; simp [hadv]
  intro ceHon q
  let xq := openRx c c.now.val bts arv .process ceHon q (sampOf c sg.stamps ack tv)
  have hsndq := TcpLayerTopDataGeneralGoAckSndRow.go_snd_sync_open (l := l) (nm := slotRecordId at_ c)
    (m := m) (x := xq) (bufLaw laws) (runsLaw laws) env hmatch0 hiu hshift hseg hsyn hack
    rfl rfl hgo htailSend
  have h1 := hsndq.2.1
  rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc inc xq m [],
    show proj ([] : List (Entry Msg)) = [] from rfl, List.append_nil, hc'una] at h1
  exact h1

#print axioms adv_post_una_any

/-- **`honce` (`RttSamplingPossible`) for an advancing ACK on any open-data, CLOSING or LAST-ACK
row**, Timestamps on or off and Karn active or not, for the decision `x` of any CE mark and
queue whose receive moves SND.UNA to the ACK (`hunaq`, `adv_post_una_any`):
`TcpLayerTopDataGeneralGoRttInputs.honce_open` from the row's `RowRecovery` (its `karn_after`),
its log's trace (`HostReads`), the timestamp offset of the pair (`ts_offset_of_pair`) and the
arrival's ports (`connectionPortsOk_snoc_rx`). A non-SYN arrival leaves whether Timestamps are
in use. -/
theorem adv_honce_any {s : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ack : U64} {tv : U32} {ceHon : Bool} {q : List UInt32}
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
    (hsyn : arv.segment.header.flags.syn = false)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (htv : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv)
    (hunaq : (sndState inc.agreed (inc.proto ++ [.received
      (openRx c c.now.val bts arv .process ceHon q (sampOf c sg.stamps ack tv))])).una =
        UInt32.ofNat ack.val) :
    ∀ i s0 n,
      let xq := openRx c c.now.val bts arv .process ceHon q (sampOf c sg.stamps ack tv)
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
  have hft : HasFourTuple c.state := by
    rcases env.state with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hmem : inc ∈ cs (slotRecordId at_ c) := by
    rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
  obtain ⟨net', hnet', -, htr⟩ := (hR.1 _ hmatch0.in_names).2.2.2.2.2.2.2.2 inc hmem
  have htime : ∀ e ∈ entries inc.log, e.time ≤ c.now.val := by
    have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
      intro ev hev te hte
      have h1 := hrel.clock_inv.host_time_le ev hev te hte
      have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes key).clock l now := by
        rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
      rw [hnow]; omega
    exact TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc hmem
  obtain ⟨ack', hlift', _, hack_le⟩ := open_go_ack_lift env hgo
  rw [hlift] at hlift'
  obtain rfl := TcpLayerArrive.ok_inj hlift'
  let xq := openRx c c.now.val bts arv .process ceHon q (sampOf c sg.stamps ack tv)
  have hsynx : xq.seg.header.flags.syn = false := hsyn
  have hsyn' : xq.seg.isSyn = false := by simpa [Segment.isSyn] using hsynx
  have tsAfter : tsOkNow inc.agreed (inc.proto ++ [.received xq]) = tsOkNow inc.agreed inc.proto := by
    unfold tsOkNow handshakeSeen
    rw [TcpLayerTopCloseArriveTwRfc.peerSyn_snoc_tw (Or.inl hsyn'),
      TcpLayerTopCloseArriveTwRfc.peerSyns_snoc_tw (Or.inl hsyn')
        (TcpLayerTopCloseArriveClosingGo.crossingSynAck_false_of_no_syn _ _ hsynx),
      TcpLayerTopDataRfcRx.ourSyns_snoc_received]
  have hports := connectionPortsOk_snoc_rx (x := xq) hR hmatch0.in_names hmem ⟨hdst, hsrc⟩
  unfold ConnectionPortsOk at hports
  dsimp only at hports
  exact TcpLayerTopDataGeneralGoRttInputs.honce_open (x := xq) (m := m) hmatch0 hrec.1 hft htr
    env.ts_now tsAfter env.snd_una env.snd_nxt env.una_le_max (by have := env.flight_le; omega)
    hadv hack_le hunaq htime hseg rfl
    (TcpLayerTopDataGeneralGoRttInputs.ts_offset_of_pair hRows hslot hft (hmatch0.pair_eq hft)
      hnet' hdst hsrc)
    (fun y hy => hports y (by rw [List.filterMap_append]; exact List.mem_append_left _ hy) _
      (by
        rw [List.filterMap_append]
        exact List.mem_append_right _
          (List.mem_filterMap.mpr ⟨.received xq, List.mem_singleton_self _, rfl⟩)))
    htv

#print axioms adv_honce_any

/-- **The facts every advancing ACK's `AdvReactionOk` reads**, on any open-data, CLOSING or
LAST-ACK row past our SYN (`OpenEnv`), for the decision `x` of any CE mark and queue: the log is
past establishment, the ACK at most SND.MAX (`open_go_ack_lift`), SND.UNA after the receive at
the ACK (`adv_post_una_any`), so the receive acknowledges new data; the RTT witness
(`open_rtt_inputs`), the SMSS cap for every urgent report (`open_go_records_bundle`) and `honce`
(`adv_honce_any`). -/
theorem adv_base_any {s : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ack : U64} {tv : U32} (ceHon : Bool) (q : List UInt32)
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
    (htailSend : c'.send = c2.send)
    (hiu : c.send.iss.val < c.send.una.val)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (htv : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv) :
    let x := openRx c c.now.val bts arv .process ceHon q (sampOf c sg.stamps ack tv)
    established inc.agreed inc.proto = true ∧ ack.val ≤ c.send.max.val ∧
    (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val ∧
    acksNew inc.agreed inc.proto x = true ∧
    (∀ r, rttOf c sg.stamps ack tv = some r → ReceiveRttWitness inc.agreed (entries inc.log) x r) ∧
    (∀ optUrg, c.congestion.mss.val ≤ smssCap (tcpLocalConfigOf config.receive_bytes key) net
      inc.agreed (entries inc.log ++ Entry.received x m ::
        headEs x.t (rttOf c sg.stamps ack tv) optUrg)) ∧
    (∀ i s0 n, i < (entries inc.log).length → (entries inc.log)[i]? = some (.sent s0 n) →
      streamSend inc.agreed (proj ((entries inc.log).take i)) s0.seg = true →
      sentOnce inc.agreed (entries inc.log) i s0 →
      (∃ y, occupies s0.seg y = true ∧
        outstanding (sndState inc.agreed (proj (entries inc.log))) y = true ∧
        lt32 y (sndState inc.agreed (proj (entries inc.log) ++ [Event.received x])).una = true) →
      RttSamplingPossible inc.agreed (entries inc.log ++ [.received x m]) i
        (entries inc.log).length →
      (∃ k t r, i < k ∧ k < (entries inc.log).length ∧ (entries inc.log)[k]? = some (.rtt t r)) ∨
        ∃ r, rttOf c sg.stamps ack tv = some r) := by
  intro x
  have hft : HasFourTuple c.state := by
    rcases env.state with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hss0 := hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)
  have hestL : established inc.agreed inc.proto = true := by
    unfold established
    rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
  obtain ⟨ack', hlift', _, hack_le⟩ := open_go_ack_lift env hgo
  rw [hlift] at hlift'
  obtain rfl := TcpLayerArrive.ok_inj hlift'
  have hunaq := adv_post_una_any (bts := bts) (m := m) (tv := tv) hR hcs_nm hmatch0 env hseg hsyn
    hack hgo htailSend hiu hlift hadv ceHon q
  have hnew : acksNew inc.agreed inc.proto x = true := by
    unfold acksNew
    rw [env.snd_una, hunaq, ← TcpProtoSpec.SerialEquivalence.lt32_eq]
    simp only [TcpProtoSpec.Before.lt32,
      TcpLayerTopDataProcPos.ofNat32_sub_toNat (Nat.le_of_lt hadv)
        (by have := env.flight_le; omega),
      Bool.and_eq_true, decide_eq_true_eq]
    have := env.flight_le
    constructor <;> omega
  obtain ⟨-, hrtt⟩ := TcpLayerTopDataGeneralGoRttInputs.open_rtt_inputs (config := config)
    (key := key) hRows hslot hmatch0 env hseg hrst hsyn hack hnet hdst hsrc hgo hlift htv
  have hst3 : IsOpenDataState c.state ∨ c.state = .Closing ∨ c.state = .LastAck := by
    rcases env.state with h0 | h0 | h0 | h0 | h0 | h0
    · exact Or.inl (by rw [h0]; trivial)
    · exact Or.inl (by rw [h0]; trivial)
    · exact Or.inl (by rw [h0]; trivial)
    · exact Or.inl (by rw [h0]; trivial)
    · exact Or.inr (Or.inl h0)
    · exact Or.inr (Or.inr h0)
  have hrb := open_go_records_bundle (now := c.now) (bts := bts) (arv := arv) (m := m) (sg := sg)
    hrel hR hRows hslot hst3 hcs_nm hmatch0 hrec hnet hsyn
  exact ⟨hestL, hack_le, hunaq, hnew, fun r hr => hrtt bts ceHon q r hr,
    fun optUrg => hrb.smss_cap hestL hrr ceHon (sampOf c sg.stamps ack tv)
      (rttOf c sg.stamps ack tv) optUrg q,
    adv_honce_any hrel hR hRows hslot hcs_nm hmatch0 hrec env hnow hseg hsyn hdst hsrc hgo hlift
      hadv htv hunaq⟩

#print axioms adv_base_any

/-- Outside fast recovery (`c.congestion.recovery ≠ .Fast`), `¬ advEntered c c2 ack`
immediately implies `c2.congestion.recovery ≠ .Fast`. -/
theorem not_fast2_of_not_fast_and_not_advEntered {B E : Type}
    {c c2 : conn.Conn B E} {ack : U64}
    (hnf : c.congestion.recovery ≠ .Fast) (hno_ent : ¬ advEntered c c2 ack) :
    c2.congestion.recovery ≠ .Fast :=
  fun h2 => hno_ent ⟨h2, fun ⟨h1, _⟩ => hnf h1⟩

open TcpLayerTopDataGeneralGoAdvCongCc (CcAck CubicShape adv_open_congestion_cc cc_ack_of) in
/-- **Universal `CcAck` and Reno `OpenAck` on an advancing ACK outside fast recovery**, in every
state but SYN-RECEIVED and TIME-WAIT, whether or not the SYN was acknowledged earlier, for ECN
on or off and any `prev_loss_end`. The receive tail after the ACK check enters only as
`hkeep` (it keeps the congestion state: `go_slice_ack_view_with_retransmit` for an
ESTABLISHED row). -/
theorem adv_cc_ack_of_no_eceCut
    {c c2 c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs0 : ReceiveState} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ack : U64}
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (notSynReceived : c.state ≠ .SynReceived) (notTimeWait : c.state ≠ .TimeWait)
    (hkeep : c'.congestion = c2.congestion)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hno_ent : ¬ advEntered c c2 ack)
    (hncut : ¬ eceCut c sg) :
    CcAck c.settings.algorithm c.congestion c'.congestion c.send.una.val c.send.max.val ∧
      (c.settings.algorithm = .Reno →
        OpenAck c.congestion c'.congestion c.send.una.val c.send.max.val) := by
  obtain ⟨ack', hlift', _, hack_le⟩ := open_go_ack_lift env hgo
  rw [hlift] at hlift'
  obtain rfl := TcpLayerArrive.ok_inj hlift'
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  have hquiet : c2.congestion.recovery ≠ .Fast :=
    not_fast2_of_not_fast_and_not_advEntered hnf hno_ent
  have hcc : CcAck c.settings.algorithm c.congestion c'.congestion c.send.una.val c.send.max.val := by
    by_cases hece_on : c.agreed.ecn = .On ∧ (TcpProtoSpec.Flags.ofNat sg.flags.val).ece = true
    · have hc2 := adv_ece_no_eceCut_congestion
        (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
        (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst)
        (runsLaw laws) env.sacked hlim env.cong notSynReceived notTimeWait env.next_lim
        env.send_shift hgo hlift hadv hack_le hnf hece_on.1 hece_on.2 hncut hquiet
      left
      rw [hkeep, hc2.1]
      exact ⟨rfl, Nat.min_le_left _ _, Nat.le_add_right _ _, Or.inl ⟨rfl, fun _ => rfl⟩⟩
    · have hnoece : c.agreed.ecn = .Off ∨ (TcpProtoSpec.Flags.ofNat sg.flags.val).ece = false := by
        cases h1 : c.agreed.ecn
        · exact Or.inl rfl
        · cases h2 : (TcpProtoSpec.Flags.ofNat sg.flags.val).ece
          · exact Or.inr rfl
          · exact (hece_on ⟨h1, h2⟩).elim
      obtain ⟨_, cg, hcg, hc2, -, -, _⟩ := adv_open_congestion_cc
        (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
        (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst)
        (runsLaw laws) env.sacked hlim env.cong.1 notSynReceived notTimeWait env.next_lim
        env.send_shift hgo hlift hadv hack_le hnf hnoece env.cold hquiet
      rw [hkeep, hc2]
      exact cc_ack_of hcg
  refine ⟨hcc, fun hreno => ?_⟩
  rcases hcc with hopen | ⟨halg, _⟩
  · exact hopen
  · rw [hreno] at halg; cases halg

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
  · exact ⟨by rw [hshape.1], by rw [hshape.1], Or.inl (by rw [hshape.1])⟩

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
    (hcw : cubicOn (entries inc.log) = true ∨ nw.cwnd.val ≤ c.congestion.cwnd.val)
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
  obtain ⟨y, hocc, hstay3, -⟩ := hy
  have hstay : ∀ k, i < k → k ≤ tr.length →
      outstanding (sndState inc.agreed (proj (tr.take k))) y = true := fun k hk1 hk2 => by
    have h := hstay3 k hk1 hk2
    rwa [htr3, List.take_append_of_le_length hk2] at h
  have hout := hstay tr.length hi (Nat.le_refl _)
  rw [List.take_of_length_le (Nat.le_refl _)] at hout
  obtain ⟨yN, h1, h2, rfl⟩ := TcpLayerTopDataGeneralGoAckSeq.outstanding_nat _ _ _ y hU hN hle
    hspan hout
  obtain ⟨⟨pc, hpc, hpcw, -, -⟩, -, -, -, -, -, -, -, -, -, -, -, avoid, -⟩ :=
    hm.cong_sync hft hestL
  have hA := adv_avoid_quiet c inc nw x m x.t optRtt optUrg pc hpc hpcw (hcw.imp_right Or.inl) hre avoid
    hi hget hss h1 h2 hocc hstay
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
    (hcw : cubicOn (entries inc.log) = true ∨ nw.cwnd.val ≤ c.congestion.cwnd.val)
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
  obtain ⟨y, hocc, hstay3, -⟩ := hy
  have hstay : ∀ k, i' < k → k ≤ tr.length →
      outstanding (sndState inc.agreed (proj (tr.take k))) y = true := fun k hk1 hk2 => by
    have h := hstay3 k hk1 hk2
    rwa [htr3, List.take_append_of_le_length hk2] at h
  have hout := hstay tr.length hi'L (Nat.le_refl _)
  rw [List.take_of_length_le (Nat.le_refl _)] at hout
  obtain ⟨yN, h1, h2, rfl⟩ := TcpLayerTopDataGeneralGoAckSeq.outstanding_nat _ _ _ y hU hN hle
    hspan hout
  obtain ⟨⟨pc, hpc, hpcw, -, -⟩, -, -, -, -, -, -, -, -, -, -, -, -, rep⟩ :=
    hm.cong_sync hft hestL
  unfold rowRepairHistory at rep
  dsimp only at rep
  obtain ⟨-, hsum⟩ := rep i x0 m0 hiL hgetr hrep' hprem'
  have old := hsum i' s n hii' hi'L hget' hss' yN h1 h2 hocc hstay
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
      rcases hcw with hcub | hlow
      · simp only [hgetL, htakeL, hnow0, hcub0, hcub, Bool.true_eq_false, ↓reduceIte]
      · simp only [hgetL, htakeL, hnow0]
        split_ifs
        · show nw.cwnd.val - pc.cwnd = 0
          omega
        · rfl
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
    (hcub : c.congestion.cwnd.val < nw.cwnd.val → cubicOn (entries inc.log) = true)
    (hms : nw.mss = c.congestion.mss)
    (hss : nw.ssthresh.val ≤ c.congestion.ssthresh.val)
    (hcap : c.congestion.mss.val ≤ smssCap lcfg net inc.agreed
      (entries inc.log ++ Entry.received x m :: headEs x.t optRtt optUrg))
    (hcw_bound : c.congestion.cwnd.val < nw.cwnd.val →
      (nw.cwnd.val ≤ c.congestion.cwnd.val + c.congestion.mss.val ∨
        (c.congestion.ssthresh.val < c.congestion.cwnd.val ∧
          nw.cwnd.val ≤ (cubicCaBounds inc.agreed
            (entries inc.log ++ Entry.received x m :: headEs x.t optRtt optUrg)).2)) ∧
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
      rw [hpss]; exact hss
    · show nw.cwnd.val ≤ pc.cwnd + nw.mss.val ∨ (cubicOn (entries inc.log) = true ∧
        pc.ssthresh < pc.cwnd ∧ nw.cwnd.val ≤ (cubicCaBounds inc.agreed tr3).2)
      rw [hpcw, hms, hpss]
      by_cases hlt : c.congestion.cwnd.val < nw.cwnd.val
      · rcases (hcw_bound hlt).1 with hle | ⟨hss_lt, hle⟩
        · exact Or.inl hle
        · exact Or.inr ⟨hcub hlt, hss_lt, hle⟩
      · exact Or.inl (by omega)
    · intro hcubOn hss_lt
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
            hlt_trig hdrop (by rw [htake]; exact hcubOn) (by rw [htake]; exact hnew)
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

open TcpLayerTopDataGeneralGoAdvCongCc (CcAck cubicOn_head) in
open TcpLayerTopDataGeneralGoAdvCong (adv_ca_acked adv_repair_acked) in
/-- **`AdvReactionOk` for a CUBIC advancing ACK outside fast recovery, in any state with a
four-tuple past ISS**, from the run's facts: the ACK check's congestion step (`hcc`), the new
acknowledgment (`hnew`), the SMSS cap, the RTT witness, the window bound (`hcw_bound`) and
`honce`. The decision `x` is any receive (its CE mark and queue are free). -/
theorem adv_cubic_reaction_ok_frame
    {l : List (CallsEv Msg)} {nm : Nat} {c c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {rs0 : ReceiveState} {net : Network} {x : Rx} {m : RecvMore} {optRtt optUrg : Option Nat}
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hft : HasFourTuple c.state) (hiu : c.send.iss.val < c.send.una.val)
    (hestL : established inc.agreed inc.proto = true)
    (hcub_alg : c.settings.algorithm = .Cubic)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hms : c'.congestion.mss = c.congestion.mss)
    (hss : c'.congestion.ssthresh.val ≤ c.congestion.ssthresh.val)
    (hre : c'.congestion.round_end = c.congestion.round_end ∨ c'.congestion.round_end = c.send.max)
    (hnew : acksNew inc.agreed inc.proto x = true)
    (hcap : c.congestion.mss.val ≤ smssCap (tcpLocalConfigOf config.receive_bytes key) net
      inc.agreed (entries inc.log ++ Entry.received x m :: headEs x.t optRtt optUrg))
    (hrtt : ∀ r, optRtt = some r → ReceiveRttWitness inc.agreed (entries inc.log) x r)
    (hcw_bound : c.congestion.cwnd.val < c'.congestion.cwnd.val →
      (c'.congestion.cwnd.val ≤ c.congestion.cwnd.val + c.congestion.mss.val ∨
        (c.congestion.ssthresh.val < c.congestion.cwnd.val ∧
          c'.congestion.cwnd.val ≤ (cubicCaBounds inc.agreed
            (entries inc.log ++ Entry.received x m :: headEs x.t optRtt optUrg)).2)) ∧
      (c.congestion.ssthresh.val < c.congestion.cwnd.val →
        c'.congestion.cwnd.val ≤ (cubicCaBounds inc.agreed
          (entries inc.log ++ Entry.received x m :: headEs x.t optRtt optUrg)).1))
    (honce : ∀ i s0 n, i < (entries inc.log).length → (entries inc.log)[i]? = some (.sent s0 n) →
      streamSend inc.agreed (proj ((entries inc.log).take i)) s0.seg = true →
      sentOnce inc.agreed (entries inc.log) i s0 →
      (∃ y, occupies s0.seg y = true ∧
        outstanding (sndState inc.agreed (proj (entries inc.log))) y = true ∧
        lt32 y (sndState inc.agreed (proj (entries inc.log) ++ [Event.received x])).una = true) →
      RttSamplingPossible inc.agreed (entries inc.log ++ [.received x m]) i
        (entries inc.log).length →
      (∃ k t r, i < k ∧ k < (entries inc.log).length ∧ (entries inc.log)[k]? = some (.rtt t r)) ∨
        ∃ r, optRtt = some r) :
    AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
      x m optRtt optUrg
      (some ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩)
      false := by
  have hcub : cubicOn (entries inc.log) = true := by
    have h := hmatch0.settings_sync.2.1
    rw [hcub_alg] at h
    exact h
  have hss0 := hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)
  have hspan : c.send.max.val - c.send.una.val < 4294967296 := by have := env.flight_le; omega
  obtain ⟨record, -, hep⟩ := adv_cubic_record (m := m) (optRtt := optRtt)
    (optUrg := optUrg) (nw := c'.congestion) (x := x)
    (tcpLocalConfigOf config.receive_bytes key) net hmatch0 hft hestL hnf hnew (fun _ => hcub) hms hss hcap
    hcw_bound
  refine ⟨adv_ca_acked hmatch0 hft hestL hss0.2.1 hss0.2.2.1 env.una_le_max hspan,
    adv_repair_acked hmatch0 hft hestL hss0.2.1 hss0.2.2.1 env.una_le_max hspan,
    hrtt, fun cv hc => ?_, fun h => absurd h (by simp), fun h => ?_, honce⟩
  · obtain rfl := (Option.some.inj hc).symm
    refine ⟨record,
      adv_record_ca_cubic (x := x) (m := m) (optRtt := optRtt)
        (optUrg := optUrg) (nw := c'.congestion) hmatch0 hft hestL (Or.inl hcub) hre hss0.2.1 hss0.2.2.1
        env.una_le_max hspan,
      fun _ _ _ _ _ _ _ hcub_false => ?_,
      record_repair_cubic (x := x) (m := m) (optRtt := optRtt)
        (optUrg := optUrg) (nw := c'.congestion) hmatch0 hft hestL (Or.inl hcub) hre hss0.2.1 hss0.2.2.1
        env.una_le_max hspan⟩
    exfalso
    have hcub3 : cubicOn (entries inc.log ++ Entry.received x m ::
        headEs x.t optRtt optUrg) = cubicOn (entries inc.log) :=
      cubicOn_head (entries inc.log) x m x.t _ _
    change cubicOn (entries inc.log ++ Entry.received x m ::
        headEs x.t optRtt optUrg) = false at hcub_false
    rw [hcub3, hcub] at hcub_false
    cases hcub_false
  · unfold repairs at h
    rw [hep] at h
    cases h

#print axioms adv_cubic_reaction_ok_frame

open TcpLayerTopDataGeneralGoAdvCongCc (CcAck) in
/-- `adv_cubic_reaction_ok_frame` from the ACK check's congestion step `hcc` (`ccAck_frame`). -/
theorem adv_cubic_reaction_ok_core
    {l : List (CallsEv Msg)} {nm : Nat} {c c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {rs0 : ReceiveState} {net : Network} {x : Rx} {m : RecvMore} {optRtt optUrg : Option Nat}
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hft : HasFourTuple c.state) (hiu : c.send.iss.val < c.send.una.val)
    (hestL : established inc.agreed inc.proto = true)
    (hcub_alg : c.settings.algorithm = .Cubic)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hcc : CcAck c.settings.algorithm c.congestion c'.congestion c.send.una.val c.send.max.val)
    (hnew : acksNew inc.agreed inc.proto x = true)
    (hcap : c.congestion.mss.val ≤ smssCap (tcpLocalConfigOf config.receive_bytes key) net
      inc.agreed (entries inc.log ++ Entry.received x m :: headEs x.t optRtt optUrg))
    (hrtt : ∀ r, optRtt = some r → ReceiveRttWitness inc.agreed (entries inc.log) x r)
    (hcw_bound : c.congestion.cwnd.val < c'.congestion.cwnd.val →
      (c'.congestion.cwnd.val ≤ c.congestion.cwnd.val + c.congestion.mss.val ∨
        (c.congestion.ssthresh.val < c.congestion.cwnd.val ∧
          c'.congestion.cwnd.val ≤ (cubicCaBounds inc.agreed
            (entries inc.log ++ Entry.received x m :: headEs x.t optRtt optUrg)).2)) ∧
      (c.congestion.ssthresh.val < c.congestion.cwnd.val →
        c'.congestion.cwnd.val ≤ (cubicCaBounds inc.agreed
          (entries inc.log ++ Entry.received x m :: headEs x.t optRtt optUrg)).1))
    (honce : ∀ i s0 n, i < (entries inc.log).length → (entries inc.log)[i]? = some (.sent s0 n) →
      streamSend inc.agreed (proj ((entries inc.log).take i)) s0.seg = true →
      sentOnce inc.agreed (entries inc.log) i s0 →
      (∃ y, occupies s0.seg y = true ∧
        outstanding (sndState inc.agreed (proj (entries inc.log))) y = true ∧
        lt32 y (sndState inc.agreed (proj (entries inc.log) ++ [Event.received x])).una = true) →
      RttSamplingPossible inc.agreed (entries inc.log ++ [.received x m]) i
        (entries inc.log).length →
      (∃ k t r, i < k ∧ k < (entries inc.log).length ∧ (entries inc.log)[k]? = some (.rtt t r)) ∨
        ∃ r, optRtt = some r) :
    AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
      x m optRtt optUrg
      (some ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩)
      false := by
  obtain ⟨hms, hss, hre⟩ := ccAck_frame hcc
  exact adv_cubic_reaction_ok_frame hmatch0 env hft hiu hestL hcub_alg hnf hms
    (Nat.le_of_eq (congrArg UScalar.val hss)) hre hnew hcap hrtt hcw_bound honce

#print axioms adv_cubic_reaction_ok_core

open TcpLayerTopDataGeneralGoAdvCongCc (adv_open_epoch) in
/-- **The CUBIC call of an advancing ACK outside fast recovery** (`arrive.rs`
`advance_una_cubic`): the ACK check either keeps cwnd (an ECN-Echo it does not cut on)
or leaves the congestion and CUBIC state `congestion::cubic_new_ack` gives of the row's,
for a native ACKed count at most `ack - SND.UNA` (`ackedText_le`). -/
theorem adv_open_cubic_call
    {c c2 : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (notSynReceived : c.state ≠ .SynReceived) (notTimeWait : c.state ≠ .TimeWait)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (hcub_alg : c.settings.algorithm = .Cubic)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hno_ent : ¬ advEntered c c2 ack)
    (hncut : ¬ eceCut c sg) :
    (c2.congestion.cwnd = c.congestion.cwnd ∧ c2.cc.cubic = c.cc.cubic) ∨
    ∃ (acked ack' rtt_ms now' : U64) (app : Bool),
      congestion.cubic_new_ack c.congestion c.cc.cubic acked ack' rtt_ms now' app =
        ok (c2.congestion, c2.cc.cubic) ∧ acked.val ≤ ack.val - c.send.una.val := by
  obtain ⟨ack', hlift', _, hack_le⟩ := open_go_ack_lift env hgo
  rw [hlift] at hlift'
  obtain rfl := TcpLayerArrive.ok_inj hlift'
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  have hquiet : c2.congestion.recovery ≠ .Fast :=
    not_fast2_of_not_fast_and_not_advEntered hnf hno_ent
  rcases adv_open_epoch (runsLaw laws) env.sacked hlim env.cong notSynReceived notTimeWait
      env.next_lim env.send_shift hgo hlift hadv hack_le hnf hquiet env.cold hncut with
    ⟨epoch, window⟩ | ⟨reno, _⟩ | ⟨acked, _, bytes, ack', rtt, now', app, run⟩
  · exact Or.inl ⟨window, epoch⟩
  · rw [hcub_alg] at reno
    cases reno
  · exact Or.inr ⟨acked, ack', rtt, now', app, run, bytes⟩

/-- **The cwnd bound of a CUBIC advancing ACK outside fast recovery** (`CongestionStepOk`'s
CUBIC branch, RFC 9438 section 4): when the ACK grows cwnd, the new cwnd is at most one SMSS
above the old one or, in congestion avoidance, within the log's `W_est` bound; in congestion
avoidance it is also within the log's concave/convex bound. From the native call
(`adv_open_cubic_call`) and the row's CUBIC state against the log (`rowCubicSync`, through
`TcpLayerTopCubicSync.cubic_hcw_bound`). -/
theorem est_adv_cubic_cw_bound
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {rs0 : ReceiveState} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    {x : Rx} {m : RecvMore} {t : Nat} {optRtt optUrg : Option Nat}
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc)
    (hsync : rowCubicSync c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hft : HasFourTuple c.state) (notSynReceived : c.state ≠ .SynReceived)
    (notTimeWait : c.state ≠ .TimeWait) (htailCong : c'.congestion = c2.congestion)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (hcub_alg : c.settings.algorithm = .Cubic)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hno_ent : ¬ advEntered c c2 ack)
    (hncut : ¬ eceCut c sg)
    (hestL : established inc.agreed inc.proto = true)
    (hnew : acksNew inc.agreed inc.proto x = true)
    (hAeq : ((sndState inc.agreed (inc.proto ++ [.received x])).una -
      (sndState inc.agreed inc.proto).una).toNat = ack.val - c.send.una.val) :
    c.congestion.cwnd.val < c'.congestion.cwnd.val →
      (c'.congestion.cwnd.val ≤ c.congestion.cwnd.val + c.congestion.mss.val ∨
        (c.congestion.ssthresh.val < c.congestion.cwnd.val ∧
          c'.congestion.cwnd.val ≤ (cubicCaBounds inc.agreed
            (entries inc.log ++ Entry.received x m :: headEs t optRtt optUrg)).2)) ∧
      (c.congestion.ssthresh.val < c.congestion.cwnd.val →
        c'.congestion.cwnd.val ≤ (cubicCaBounds inc.agreed
          (entries inc.log ++ Entry.received x m :: headEs t optRtt optUrg)).1) := by
  have hcub : cubicOn (entries inc.log) = true := by
    have h := hmatch0.settings_sync.2.1
    rw [hcub_alg] at h
    exact h
  obtain ⟨⟨pc, hpc, hpcw, hpss, hpsm⟩, -, -, -, -, hfastIff, -⟩ := hmatch0.cong_sync hft hestL
  have hno := fun h => hnf (hfastIff.mpr h)
  have hnorec : inRecovery inc.agreed (entries inc.log) = false := by
    cases hr : inRecovery inc.agreed (entries inc.log) with
    | false => rfl
    | true => exact absurd (Or.inl hr) hno
  have hnoep : (lossEpisode inc.agreed (entries inc.log)).1 = none := by
    cases hr : (lossEpisode inc.agreed (entries inc.log)).1 with
    | none => rfl
    | some ep => exact absurd (Or.inr (by rw [hr]; rfl)) hno
  have hes : ∀ e ∈ (headEs t optRtt optUrg : List (Entry Msg)),
      (∀ x m, e ≠ .received x m) ∧ (∀ k c, e ≠ .congestion k c) ∧
        (∀ t, e ≠ .timerExpired t) := by
    intro e he
    simp only [headEs, List.mem_append] at he
    rcases he with he | he
    · cases optRtt with
      | none => simp [optEntry] at he
      | some r => simp only [optEntry, List.mem_singleton] at he; subst he; simp
    · cases optUrg with
      | none => simp [optEntry] at he
      | some n => simp only [optEntry, List.mem_singleton] at he; subst he; simp
  rcases adv_open_cubic_call env hgo notSynReceived notTimeWait hlift hadv hcub_alg hnf hno_ent hncut with
    hkeepw | ⟨acked, ack', rtt', now', app, hrun', hacked⟩
  · intro hlt
    rw [htailCong, hkeepw.1] at hlt
    exact absurd hlt (Nat.lt_irrefl _)
  · rw [htailCong]
    exact TcpLayerTopCubicSync.cubic_hcw_bound hsync hft notTimeWait hnf hpc
      hpcw hpss hpsm hcub hnew hnorec hnoep hes hrun' (hacked.trans_eq hAeq.symm)

/-- **The CUBIC window bound of an advancing ACK outside fast recovery, with no SACK entry and no
ECN-Echo cut, on any open-data, CLOSING or LAST-ACK row past our SYN** (`hcw_bound` of
`adv_cubic_reaction_ok_core`): in slow start
(`cwnd ≤ ssthresh`) at most one SMSS of growth (`adv_cc_ack_of_no_eceCut`: Reno's `OpenAck`,
CUBIC's `CubicShape` slow-start bound, `TcpLayerCubic.cubic_new_ack_slow_start_le`); in
congestion avoidance the ACK check's CUBIC call against the row's CUBIC state
(`RowMatchesInc.cubic_sync`) bounds the new window
(`est_adv_cubic_cw_bound`). The receive tail keeps the ACK
check's congestion state (`htailCong`); the receive of `x` moves SND.UNA to the ACK (`hunaq`). -/
theorem adv_cubic_cw_bound_any {nm : Nat} {x : Rx} {optRtt optUrg : Option Nat}
    {l : List (CallsEv Msg)} {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg} {rs : ReceiveState}
    {m : RecvMore} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (htailCong : c'.congestion = c2.congestion)
    (hiu : c.send.iss.val < c.send.una.val)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hno_ent : ¬ TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack)
    (hncut : ¬ eceCut c sg)
    (hunaq : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val)
    (hcub : c.settings.algorithm = .Cubic) :
    c.congestion.cwnd.val < c'.congestion.cwnd.val →
      (c'.congestion.cwnd.val ≤ c.congestion.cwnd.val + c.congestion.mss.val ∨
        (c.congestion.ssthresh.val < c.congestion.cwnd.val ∧
          c'.congestion.cwnd.val ≤ (cubicCaBounds inc.agreed
          (entries inc.log ++ Entry.received x m ::
            TcpLayerTopDataGeneralGoAdvCong.headEs x.t optRtt optUrg)).2)) ∧
      (c.congestion.ssthresh.val < c.congestion.cwnd.val →
        c'.congestion.cwnd.val ≤ (cubicCaBounds inc.agreed
          (entries inc.log ++ Entry.received x m ::
            TcpLayerTopDataGeneralGoAdvCong.headEs x.t optRtt optUrg)).1) := by
  intro hgrow
  have hft : HasFourTuple c.state := by
    rcases env.state with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hnsr : c.state ≠ .SynReceived := by
    rcases env.state with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hntw : c.state ≠ .TimeWait := by
    rcases env.state with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  by_cases hle : c.congestion.cwnd.val ≤ c.congestion.ssthresh.val
  · have hss : c'.congestion.cwnd.val ≤ c.congestion.cwnd.val + c.congestion.mss.val := by
      rcases (adv_cc_ack_of_no_eceCut env hgo hnsr hntw htailCong
        hlift hadv hnf hno_ent hncut).1 with hopen | ⟨-, hshape⟩
      · exact hopen.2.2.1
      · exact hshape.2 hle
    exact ⟨Or.inl hss, fun hgt => absurd hle (by omega)⟩
  · have hss0 := hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)
    have hestL : established inc.agreed inc.proto = true := by
      unfold established
      rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
    have hack_le : ack.val ≤ c.send.max.val := by
      obtain ⟨ack', hlift', _, hle'⟩ := TcpLayerTopDataArriveQuietInputs.open_go_ack_lift env hgo
      rw [hlift] at hlift'
      obtain rfl := TcpLayerArrive.ok_inj hlift'
      exact hle'
    have hnew : acksNew inc.agreed inc.proto x = true := by
      unfold acksNew
      rw [env.snd_una, hunaq, ← TcpProtoSpec.SerialEquivalence.lt32_eq]
      simp only [TcpProtoSpec.Before.lt32,
        TcpLayerTopDataProcPos.ofNat32_sub_toNat (Nat.le_of_lt hadv)
          (by have := env.flight_le; omega),
        Bool.and_eq_true, decide_eq_true_eq]
      have := env.flight_le
      constructor <;> omega
    have hAeq : ((sndState inc.agreed (inc.proto ++ [.received x])).una -
        (sndState inc.agreed inc.proto).una).toNat = ack.val - c.send.una.val := by
      rw [hunaq, env.snd_una]
      exact TcpLayerTopDataProcPos.ofNat32_sub_toNat (Nat.le_of_lt hadv)
        (by have := env.flight_le; omega)
    exact est_adv_cubic_cw_bound (x := x) (m := m)
      (t := x.t) (optRtt := optRtt) (optUrg := optUrg)
      hmatch0 hmatch0.cubic_sync env hgo hft hnsr hntw htailCong hlift hadv hcub hnf hno_ent hncut
      hestL hnew hAeq hgrow

#print axioms adv_cubic_cw_bound_any

/-- **`AdvReactionOk` of an advancing ACK outside fast recovery, with no SACK entry and no
ECN-Echo cut, on any open-data, CLOSING or LAST-ACK row past our SYN**, for the decision of any CE
mark and queue and every urgent report: the congestion record the ACK check leaves, no window
cut. Reno: `adv_cc_ack_of_no_eceCut` (any state but SYN-RECEIVED and TIME-WAIT) with
`adv_reaction_ok_open_all`; CUBIC: `adv_cubic_reaction_ok_core` with `adv_cubic_cw_bound_any`.
The facts every advancing ACK reads are `adv_base_any`'s; the receive tail keeps the ACK check's
send and congestion state (`htailSend`, `htailCong`). -/
theorem adv_open_reaction_ok_any {ceHon : Bool} {q : List UInt32} (optUrg : Option Nat)
    {s : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {ack : U64} {tv : U32}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : TcpLayerTopRowsInvPlus.RowRecords (runsLaw laws) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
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
    (htailCong : c'.congestion = c2.congestion) (htailSend : c'.send = c2.send)
    (hiu : c.send.iss.val < c.send.una.val)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (htv : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hno_ent : ¬ TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack)
    (hncut : ¬ eceCut c sg) :
    AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
      (openRx c c.now.val bts arv .process ceHon q (sampOf c sg.stamps ack tv)) m
      (rttOf c sg.stamps ack tv) optUrg (some ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩) false := by
  have hft : HasFourTuple c.state := by
    rcases env.state with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hnsr : c.state ≠ .SynReceived := by
    rcases env.state with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hntw : c.state ≠ .TimeWait := by
    rcases env.state with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  obtain ⟨hestL, -, hunaq, hnew, hrtt, hcap, honce⟩ :=
    adv_base_any (net := net) (m := m) ceHon q hrel hR hRows
      hslot hcs_nm hmatch0 hrec env hnow hseg hrst hsyn hack hnet hdst hsrc hrr hgo htailSend hiu
      hlift hadv htv
  have hss0 := hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)
  have hspan : c.send.max.val - c.send.una.val < 4294967296 := by have := env.flight_le; omega
  have hcc := adv_cc_ack_of_no_eceCut env hgo hnsr hntw
    htailCong hlift hadv hnf hno_ent hncut
  cases halg : c.settings.algorithm with
  | Reno =>
    have hopen := hcc.2 halg
    have hcub : cubicOn (entries inc.log) = false := by
      rw [hmatch0.settings_sync.2.1, halg]
    exact TcpLayerTopDataGeneralGoReactInputs.adv_reaction_ok_open_all
      (tcpLocalConfigOf config.receive_bytes key) net
      (xOf := fun _ => openRx c c.now.val bts arv .process ceHon q (sampOf c sg.stamps ack tv))
      hmatch0 hft hestL hnf (fun _ => hnew) hcub hopen (fun _ optUrg => hcap optUrg) hss0.2.1
      hss0.2.2.1 env.una_le_max hspan
      (fun _ _ => TcpLayerTopDataGeneralGoReactInputs.adv_reaction_rest_open hmatch0 hft hestL hntw
        hcub hopen hss0.2.1 hss0.2.2.1 env.una_le_max hspan hrtt honce)
      q optUrg
  | Cubic =>
    exact adv_cubic_reaction_ok_core hmatch0 env hft hiu hestL
      halg hnf hcc.1 hnew (hcap optUrg) hrtt
      (adv_cubic_cw_bound_any hmatch0 env hgo htailCong hiu hlift hadv hnf hno_ent hncut hunaq halg)
      honce

#print axioms adv_open_reaction_ok_any

/-- **`AdvReactionOk` of an advancing ACK in fast recovery that takes no SACK entry, on any
open-data, CLOSING or LAST-ACK row past our SYN**, for the decision of any CE mark and queue: the
record of `adv_fast_congestion` (a partial ACK, RFC 6582 section 3.2 step 4, or a full ACK that
deflates the window, step 3), from `adv_reaction_ok_fast`. The facts every advancing ACK reads
are `adv_base_any`'s; the receive tail keeps the ACK check's send and congestion state. -/
theorem adv_fast_reaction_ok_any {ceHon : Bool} {q : List UInt32} {optUrg : Option Nat}
    {s : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {ack : U64} {tv : U32}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : TcpLayerTopRowsInvPlus.RowRecords (runsLaw laws) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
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
    (htailCong : c'.congestion = c2.congestion) (htailSend : c'.send = c2.send)
    (hiu : c.send.iss.val < c.send.una.val)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (htv : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv)
    (hf : c.congestion.recovery = .Fast)
    (hno_ent : ¬ TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack) :
    AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
      (openRx c c.now.val bts arv .process ceHon q (sampOf c sg.stamps ack tv)) m
      (rttOf c sg.stamps ack tv) optUrg (some ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩) false := by
  have hft : HasFourTuple c.state := by
    rcases env.state with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hnsr : c.state ≠ .SynReceived := by
    rcases env.state with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hntw : c.state ≠ .TimeWait := by
    rcases env.state with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hnss : c.state ≠ .SynSent := by
    rcases env.state with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  obtain ⟨hestL, hack_le, hunaq, hnew, hrtt, hcap, honce⟩ :=
    adv_base_any (net := net) (m := m) ceHon q hrel hR hRows
      hslot hcs_nm hmatch0 hrec env hnow hseg hrst hsyn hack hnet hdst hsrc hrr hgo htailSend hiu
      hlift hadv htv
  have hss0 := hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)
  have hmem : inc ∈ cs (slotRecordId at_ c) := by
    rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have hfinPos := ((hRows.slot_wf at_ c hslot).connected hft).fin_sent
  have hsaved : c.send_cold.loss_flight.val ≤ 1073741821 :=
    TcpLayerTopTimersTickRtoOk.saved_flight_from_log hmatch0
      ((hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc hmem) hft hestL hf
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  have hLv : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
  have hsum : ack.val + max c.send_cold.loss_flight.val 1 < 2 ^ 64 := by
    have := env.max_lim
    have : max c.send_cold.loss_flight.val 1 ≤ 1073741821 := by omega
    omega
  have hquiet : c2.congestion.recovery = .Fast → ack.val ≤ c.congestion.recover.val := by
    intro hF2
    by_contra hgt
    exact hno_ent ⟨hF2, fun h0 => hgt h0.2⟩
  obtain ⟨part, full, -⟩ := TcpLayerTopDataGeneralGoAdvCongCc.adv_fast_congestion
    (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
    (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) env.sacked hlim env.cong
    hnsr hntw hiu hgo hlift hadv hack_le hf env.cold hsum hquiet
  -- `recover` is below SND.MAX, so a partial ACK is too
  have hrecmax : c.congestion.recover.val + 1 ≤ c.send.max.val := by
    obtain ⟨-, -, -, -, -, o6, o7, o8, -⟩ := hmatch0.cong_sync hft hestL
    have hepS : (lossEpisode inc.agreed (entries inc.log)).1.isSome = true := by
      rcases o6.mp hf with h0 | h0
      · exact o7 h0
      · exact h0
    obtain ⟨ep, hep⟩ := Option.isSome_iff_exists.mp hepS
    exact (o8 ep hep).2.2.2.1
  have hmaxFar : c.send.max.val ≤ seq.FAR.val := by
    have := env.max_lim
    have hF : seq.FAR.val = 18446744073709551615 := by unfold seq.FAR; rfl
    omega
  have hms : c'.congestion.mss = c.congestion.mss := by
    rw [htailCong]
    by_cases hp : ack.val ≤ c.congestion.recover.val
    · exact (part hp).2.2.1
    · exact (full (by omega)).2.2.1
  have hssle : c'.congestion.ssthresh.val ≤ c.congestion.ssthresh.val := by
    rw [htailCong]
    by_cases hp : ack.val ≤ c.congestion.recover.val
    · exact (part hp).2.2.2.2.2.1
    · exact (full (by omega)).2.2.2.2.2.2.1
  have hfull : c.congestion.recover.val < ack.val → c'.congestion.cwnd = c'.congestion.ssthresh := by
    intro hgt
    rw [htailCong]
    exact (full hgt).2.2.2.2.2.1
  have hpart : ack.val ≤ c.congestion.recover.val →
      c'.congestion.cwnd.val ≤ c.congestion.cwnd.val + c.congestion.mss.val ∧
      (c.congestion.repair = .Partial →
        c'.congestion.cwnd.val ≤ c.congestion.cwnd.val - (ack.val - c.send.una.val) +
          (if c.congestion.mss.val ≤ ack.val - c.send.una.val then c.congestion.mss.val else 0)) := by
    intro hp
    have pa := part hp
    have hcount : min ack.val (TcpLayerTopDataGeneralGoAckBuf.finAt c) - textStart c =
        ack.val - c.send.una.val :=
      TcpLayerTopDataGeneralGoAckBuf.ackedText_eq_before_max hiu hadv (by omega) hmaxFar
        (hRows.send_max_le_buf at_ c hslot hft) hfinPos
    rw [hcount] at pa
    rw [htailCong]
    exact ⟨pa.2.2.2.2.2.2.2.2.1, pa.2.2.2.2.2.2.2.2.2.1⟩
  exact TcpLayerTopDataGeneralGoAdvCongCc.adv_reaction_ok_fast
    (tcpLocalConfigOf config.receive_bytes key) net hmatch0 hft hnss hntw hestL hf hnew
    (hcap optUrg) hss0.2.1 hss0.2.2.1 env.una_le_max (by have := env.flight_le; omega) hunaq hadv
    hack_le hms hssle hfull hpart hrtt honce

#print axioms adv_fast_reaction_ok_any

open TcpLayerArrive (bind_ok_inv ok_inj) in
/-- On an ESTABLISHED, FIN-WAIT-1, FIN-WAIT-2, CLOSE-WAIT, CLOSING or LAST-ACK `.Go` step
whose SEG.ACK does not pass SND.UNA, without `eceCut`, without `SameAckFirst` (for a segment
with no `<FIN>`, the only one `duplicate` handles),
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
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val)
    (hwf : TcpLayerTopInv.CongestionWf c.congestion c.cc.cubic)
    (hopen : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, c2))
    {position : U64} (hlift : seq.lift_seq c.send.una seg.ack = ok position)
    (unadvanced : position.val ≤ c.send.una.val)
    (hncut : ¬ eceCut c seg)
    (hquiet : position = c.send.una → ((seg.flags &&& arrive.FIN) != 0#u8) = false →
      ¬ SameAckFirst c seg)
    (hkept : c2.congestion.recovery = c.congestion.recovery)
    (hnf : c.congestion.recovery ≠ .Fast) :
    c2.congestion.cwnd = c.congestion.cwnd ∧ c2.congestion.ssthresh = c.congestion.ssthresh := by
  have notAdvanced : ¬ c.incarnation.send.una < position := fun advanced =>
    Nat.not_lt.mpr unadvanced (show c.send.una.val < position.val from advanced)
  have hopen' : c.incarnation.state = .Established ∨ c.incarnation.state = .FinWait1 ∨
      c.incarnation.state = .FinWait2 ∨ c.incarnation.state = .CloseWait ∨
      c.incarnation.state = .Closing ∨ c.incarnation.state = .LastAck := hopen
  -- one run of the proof per state; each reduces the state matches the same way
  rcases hopen' with h | h | h | h | h | h
  all_goals
    unfold arrive.Conn.arrive_ack_with at hgo
    rw [hlift, bind_ok] at hgo
    obtain ⟨low, -, hgo⟩ := bind_ok_inv hgo
    split at hgo
    · cases (Prod.mk.inj (ok_inj hgo)).1
    rw [h] at hgo
    simp only [bind_ok, uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      Bool.false_or, notAdvanced, decide_false, Bool.and_false] at hgo
    rw [← h] at hgo
    have hc : ({ c with incarnation.state := c.incarnation.state } : conn.Conn B E) = c := rfl
    rw [hc] at hgo
    unfold arrive.Conn.accept_ack at hgo
    obtain ⟨i, -, hgo⟩ := bind_ok_inv hgo
    obtain ⟨offered, -, hgo⟩ := bind_ok_inv hgo
    obtain ⟨mw, -, hgo⟩ := bind_ok_inv hgo
    rw [h] at hgo
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hgo
    rw [← h] at hgo
    obtain ⟨⟨s1, b1⟩, hs1, hgo⟩ := bind_ok_inv hgo
    have hs1e : s1 = c.agreed.sack := by
      cases hk : c.agreed.sack <;> rw [hk] at hs1 <;> exact (Prod.mk.inj (ok_inj hs1)).1.symm
    subst hs1e
    obtain ⟨⟨self1, newSack⟩, h1, hgo⟩ := bind_ok_inv hgo
    simp only [uncurry_apply_pair] at hgo
    have hself1 : self1.ecn = c.ecn ∧ self1.congestion = c.congestion ∧
        self1.send.una = c.send.una ∧ self1.send.max = c.send.max ∧ self1.send.fin = c.send.fin ∧
        self1.agreed.ecn = c.agreed.ecn ∧ self1.state = c.state ∧
        self1.has_rx_ack_window = c.has_rx_ack_window ∧
        self1.last_rx_ack_window = c.last_rx_ack_window ∧ self1.send.iss = c.send.iss := by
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
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h1)
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨e1ecn, e1cong, e1una, e1max, finKept, ecnKept, e1st, e1has, e1last, e1iss⟩ := hself1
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
          have := hee2.mpr (by rw [ecnKept, hc'])
          rw [hk] at this; cases this
      · have := hee2.mp hk
        rw [ecnKept] at this
        simp [ecnOn, this]
    obtain ⟨self2, h2, hgo⟩ := bind_ok_inv hgo
    rw [hs1eta] at h2
    have hs2eq : self1 = self2 := by
      split at h2
      · rename_i hb
        have hbc : eceBlock c seg = true := hece.trans hb
        have hg : eceGuard c := by
          by_contra hng; exact hncut ⟨hbc, hng⟩
        have hg1 : self1.incarnation.send.una.val = self1.incarnation.send.iss.val ∨
            self1.incarnation.send.una.val < self1.incarnation.ecn.reduced_until.val ∨
            (TcpLayerTier1.eceDataEnd self1.incarnation.send).val ≤ self1.incarnation.ecn.reduced_until.val := by
          change self1.send.una.val = self1.send.iss.val ∨ self1.send.una.val < self1.ecn.reduced_until.val ∨
            (TcpLayerTier1.eceDataEnd self1.send).val ≤ self1.ecn.reduced_until.val
          rw [e1una, e1iss, e1ecn, TcpLayerTier1.eceDataEnd_congr finKept e1max]
          exact hg
        obtain ⟨rg, -, rsame⟩ := TcpLayerSackEcn.handle_ece_rfc iR iM eR eM self1 self2 h2
        exact (hg1.elim (fun e => rsame (UScalar.eq_of_val_eq e)) rg).symm
      · exact ok_inj h2
    subst hs2eq
    obtain ⟨self3, h3, hgo⟩ := bind_ok_inv hgo
    have hnoadv : ((self1.send.una < position) && (position <= self1.send.max)) = false := by
      rw [e1una]
      have noAdvance : ¬ c.send.una < position := notAdvanced
      simp [noAdvance]
    rw [hnoadv] at h3
    simp only [Bool.false_eq_true, ↓reduceIte, TcpLayerTopCloseArriveSpec.arrive_has_spec,
      bind_ok] at h3
    have hmss1 : self1.congestion.mss.val ≤ 65535 := by rw [e1cong]; exact hwf.1
    have h3facts : self3.state = c.state ∧
        self3.congestion.cwnd = c.congestion.cwnd ∧
        self3.congestion.ssthresh = c.congestion.ssthresh ∧
        self3.congestion.recovery = c.congestion.recovery ∧
        self3.congestion.mss = c.congestion.mss := by
      split at h3
      · rename_i hd
        have hst3 : self3.state = c.state :=
          (TcpLayerArrive.duplicate_frame iR iM eR eM _ _ _ _ _ h3).2.1.trans e1st
        have hdv := hd
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hdv
        have htxt : seg.text = 0#usize := hdv.1.1.1.2
        have hfl : c.send.una.val < c.send.max.val := by
          have := hdv.1.2; rw [e1max, e1una] at this; exact this
        obtain ⟨hw_moved, hw_same⟩ := TcpLayerTopDataGeneralGoReactCong.duplicate_quiet hmss1 h3
        have hfin0 : ((seg.flags &&& arrive.FIN) != 0#u8) = false := by
          cases hx : ((seg.flags &&& arrive.FIN) != 0#u8)
          · rfl
          · simp [hx] at hd
        by_cases hw : self1.has_rx_ack_window = true ∧ self1.last_rx_ack_window = seg.window
        · have hng : ¬ TcpLayerTopCloseArriveCcSpec.DupFirstGuard self1.congestion self1.send.una := by
            intro hg
            apply hquiet (hdv.1.1.1.1.trans e1una) hfin0
            refine ⟨htxt, hfl, ⟨e1has.symm.trans hw.1, e1last.symm.trans hw.2, ?_⟩, ?_⟩
            · unfold TcpLayerTopCloseArriveCcSpec.DupFirstGuard at hg
              rw [e1cong, e1una] at hg; exact hg
            · have issued := hdv.2
              rw [e1iss, e1una] at issued
              exact ⟨issued, hfin0⟩
          obtain ⟨hq, -, -⟩ := hw_same hw.1 hw.2 hng
          have hcw : self3.congestion.cwnd = c.congestion.cwnd := by
            rw [hq.2.2.2.1 (by rw [e1cong]; exact hnf), e1cong]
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
    obtain ⟨-, hcw3, hss3, hrec3, hms3⟩ := h3facts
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
        TcpLayerTopDataGeneralGoReactCong.after_ack_cong hgo
      exact a1.trans (e7.1.trans (e6.trans e5))
    rcases hentry.2 with rfl | hsec
    · rw [hrest]; exact ⟨hcw3, hss3⟩
    · exfalso
      obtain ⟨enone, -, -, -, efast, -⟩ := hsec
      rw [hrec3] at enone
      rw [← hrest, hkept, enone] at efast
      cases efast

/-- `same_ack_no_eceCut_not_fast_quietReaction_nil` for any receive tail that keeps the send
state, the congestion state, the agreement and the retransmission timer of the row `c2` the
ACK check left and takes the tail's ECN steps. -/
theorem same_ack_no_eceCut_not_fast_quietReaction_nil_tail {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    (t : Nat)
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hseg : SegRel sg x.seg)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) x.seg.header.ack = false)
    (vsend : c'.send = c2.send) (vcong : c'.congestion = c2.congestion)
    (tagr : c'.agreed = c2.agreed) (tecn : c'.ecn = TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe c2 sg ce)
    (sameTimer : c'.timers.retransmit = c2.timers.retransmit) (est2 : c2.state = c.state)
    (hncut : ¬ eceCut c sg)
    (hquiet : x.seg.header.ack = UInt32.ofNat c.send.una.val → ¬ SameAckFirst c sg)
    (hkept : c2.congestion.recovery = c.congestion.recovery)
    (hnf : c.congestion.recovery ≠ .Fast) :
    quietReaction c c' t (decide (eceCut c sg)) = [] := by
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  obtain ⟨_, hlift, unadvanced, same⟩ :=
    TcpLayerTopDataGeneralGoReact.same_ack_lift lwB lwE env hseg hnoadv
  obtain ⟨hcw2, hss2⟩ := same_ack_no_eceCut_not_fast_cong_eq lwE env.sacked hlim env.cong
    (TcpLayerTopDataGeneralGoTakesText.TakesText.openEnvState hest) hgo hlift unadvanced hncut (fun ack _ => hquiet (same.mpr ack)) hkept hnf
  have hc'cong : c'.congestion = c2.congestion := vcong
  obtain ⟨-, -, -, -, -, -, -, r4, -⟩ :=
    TcpLayerTopDataGeneralGoSameAckFields.same_ack_ecn_row_tail (x := x) lwB lwE env hseg hgo hest hkf1 hnoadv vsend tagr tecn sameTimer est2
  have hru : c'.ecn.reduced_until = c.ecn.reduced_until :=
    (r4 hncut (fun first => hquiet first.1 first.2) hkept).2
  have hu : c'.congestion.cwnd = c.congestion.cwnd ∧
      c'.congestion.ssthresh = c.congestion.ssthresh ∧
      c'.ecn.reduced_until = c.ecn.reduced_until := by
    rw [hc'cong]; exact ⟨hcw2, hss2, hru⟩
  unfold quietReaction
  exact ite_eq_left_of_eq_true _ _ (eq_true hu)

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
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry lwB lwE c sg)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' x.seg) (hverd : rxVerd c x.seg = .accept)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) x.seg.header.ack = false)
    (hncut : ¬ eceCut c sg)
    (hquiet : x.seg.header.ack = UInt32.ofNat c.send.una.val → ¬ SameAckFirst c sg)
    (hkept : c2.congestion.recovery = c.congestion.recovery)
    (hnf : c.congestion.recovery ≠ .Fast) :
    quietReaction c c' t (decide (eceCut c sg)) = [] := by
  obtain ⟨view, -, -, sameTimer, est2, -, -⟩ :=
    go_slice_ack_view_with_retransmit lwB lwE env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin hgeometry hfin (Or.inl hverd) hbytes
  simp only [ackView, Prod.mk.injEq] at view
  obtain ⟨-, vsend, -, -, vcong, -⟩ := view
  obtain ⟨tagr, tecn, -⟩ :=
    TcpLayerTopDataGeneralGoSameAckFields.go_slice_ecn_tail lwB lwE env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin hgeometry hfin (Or.inl hverd) hbytes
  exact same_ack_no_eceCut_not_fast_quietReaction_nil_tail (x := x) lwB lwE t env hseg hgo (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hnoadv vsend vcong tagr tecn sameTimer
    (est2.eq_of_ne (by rw [hest]; intro e; cases e)) hncut hquiet hkept hnf

/-- `est_same_ack_quiet_step_and_latch_of_no_eceCut` for any receive tail that keeps the send
state, the congestion state, the agreement and the retransmission timer of the row `c2` the
ACK check left and takes the tail's ECN steps. -/
theorem est_same_ack_quiet_step_and_latch_of_no_eceCut_tail
    {s : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)}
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
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) arv.segment.header.ack = false)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (vsend : c'.send = c2.send) (vcong : c'.congestion = c2.congestion)
    (tagr : c'.agreed = c2.agreed)
    (tecn : c'.ecn = TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe c2 sg ce)
    (sameTimer : c'.timers.retransmit = c2.timers.retransmit) (est2 : c2.state = c.state)
    (hquietc : arv.segment.header.ack = UInt32.ofNat c.send.una.val →
      c.send.iss.val < c.send.una.val →
      ¬ (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
        TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window ∧
        ((sg.flags &&& arrive.FIN) != 0#u8) = false))
    (hrecKept : c2.congestion.recovery = c.congestion.recovery)
    (hncut : ¬ eceCut c sg) :
    let rs := quietReaction c c' c.now.val (decide (eceCut c sg))
    (∀ q (optUrg : Option Nat),
      ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
        (entries inc.log ++
          Entry.received (openRx c c.now.val (tcpOcts bytes.val) arv .process
            (ce && ecnOn c) q none) m ::
          optEntry optUrg (fun n => Entry.report c.now.val (.urgent n)))
        rs) ∧
    (∀ q, rs ≠ [] →
      fastRetransmitRecord inc.agreed (entries inc.log ++
        [Entry.received (openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c) q none)
          m]) = true →
      c.congestion.recovery = .Fast) := by
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  let x := openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c)
    (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len)) none
  by_cases hfast : c.congestion.recovery = .Fast
  · refine ⟨fun q optUrg => ?_, fun _ _ _ => hfast⟩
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
      have hc'cong : c'.congestion = c2.congestion := vcong
      rw [hc'cong]
      have hiu : c.send.iss.val < c.send.una.val :=
        takesText_iss_lt_una_of_fast hRows hslot env hrec hest hfast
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
        (m := m) (sg := sg) hrel hR hRows hslot (Or.inl (by rcases hest with e | e | e <;> simp [IsOpenDataState, e])) hcs_nm hmatch0
        hrec hnet hsyn
      have hsmssCap : c.congestion.mss.val ≤
          smssCap (tcpLocalConfigOf config.receive_bytes key) net inc.agreed
            (entries inc.log ++
              [Entry.received (openRx c c.now.val (tcpOcts bytes.val) arv .process
                (ce && ecnOn c) q none) m]) := by
        simpa [headEs, optEntry] using hrb.smss_cap hestL hrr (ce && ecnOn c) none none none q
      exact TcpLayerTopDataGeneralGoReactCong.same_ack_record_step config.receive_bytes key net
        (bufLaw laws) (runsLaw laws) env hmatch0 hiu hgo hseg rfl hack hsyn
        hnoadv (fun h hf ⟨a, b, g⟩ =>
          hquietc h hiu ⟨a, b, g, TcpLayerTopDataGeneralGoReact.fin_bne_false hseg hf⟩) hrecKept htime
        (fun _ _ _ hinRec hnoEp => by
          exfalso
          rcases (hmatch0.cong_sync hft hestL).2.2.2.2.2.1.mp hfast with h1 | h2
          · rw [hinRec] at h1; cases h1
          · rw [hnoEp] at h2; cases h2)
        (fun h0 => by cases h0)
        hsmssCap
  · have hnil : quietReaction c c' c.now.val (decide (eceCut c sg)) = [] :=
      same_ack_no_eceCut_not_fast_quietReaction_nil_tail (x := x) (bufLaw laws) (runsLaw laws)
        c.now.val env hseg hgo hest hkf1 hnoadv vsend vcong tagr tecn sameTimer est2 hncut
        (fun ack h => hquietc ack h.2.2.2.1 ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩) hrecKept hfast
    refine ⟨fun q optUrg => ?_, fun _ hne => (hne hnil).elim⟩
    show ReactionStep _ _ _ _ _ _ (quietReaction c c' c.now.val (decide (eceCut c sg)))
    rw [hnil]
    exact TcpLayerTopDataGeneralGoReact.reactionStep_nil _ _ _ _ _ _

/-- **Unconditional `ReactionStep` (`hstep`) and `fastRetransmitRecord` latch (`hlatch`)**
on `established_same_quiet` whenever `¬ eceCut c sg`:
- when `c.congestion.recovery ≠ .Fast`, `quietReaction = []`, so `reactionStep_nil` discharges
  `hstep` and `hlatch` is vacuous;
- when `c.congestion.recovery = .Fast`, `hlatch` holds immediately (`fun _ _ => hfast`) and
  `same_ack_record_step` with `reduced := false` discharges `hstep` (with `hthird` vacuous
  since `inRecovery = true ∨ (lossEpisode _).1.isSome = true` from `RowMatchesInc.cong_sync`). -/
theorem est_same_ack_quiet_step_and_latch_of_no_eceCut
    {s : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)}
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
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg)
    (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true) (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) arv.segment.header.ack = false)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hquietc : arv.segment.header.ack = UInt32.ofNat c.send.una.val →
      c.send.iss.val < c.send.una.val →
      ¬ (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
        TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window ∧
        ((sg.flags &&& arrive.FIN) != 0#u8) = false))
    (hrecKept : c2.congestion.recovery = c.congestion.recovery)
    (hncut : ¬ eceCut c sg) :
    let rs := quietReaction c c' c.now.val (decide (eceCut c sg))
    (∀ q (optUrg : Option Nat),
      ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
        (entries inc.log ++
          Entry.received (openRx c c.now.val (tcpOcts bytes.val) arv .process
            (ce && ecnOn c) q none) m ::
          optEntry optUrg (fun n => Entry.report c.now.val (.urgent n)))
        rs) ∧
    (∀ q, rs ≠ [] →
      fastRetransmitRecord inc.agreed (entries inc.log ++
        [Entry.received (openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c) q none)
          m]) = true →
      c.congestion.recovery = .Fast) := by
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have timerWf := hRows.slot_wf at_ c hslot
  have recvLe := (timerWf.connected hft).next_le_edge
  have recvLimit := (timerWf.connected hft).edge_lt_limit
  have recvRoom := (timerWf.connected hft).window_storage
  have hedge' : c.recv.edge.val < seq.LIMIT.val := Nat.lt_of_lt_of_le recvLimit (Nat.sub_le _ _)
  obtain ⟨view, -, -, sameTimer, -, -, -⟩ :=
    go_slice_ack_view_with_retransmit (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring
      timerWf.early_runs recvRoom recvLe hedge' hseg hrst hsyn hack hgo hrun hest hkf1
      hrfin hgeometry hfin hverd hbytes
  simp only [ackView, Prod.mk.injEq] at view
  obtain ⟨-, vsend, -, -, vcong, -⟩ := view
  obtain ⟨tagr, tecn, -⟩ :=
    TcpLayerTopDataGeneralGoSameAckFields.go_slice_ecn_tail (bufLaw laws) (runsLaw laws) env hmatch0
      timerWf.recv_ring timerWf.early_runs recvRoom recvLe hedge' hseg hrst hsyn hack hgo hrun hest hkf1
      hrfin hgeometry hfin hverd hbytes
  obtain ⟨pos, posLift, posUnadv, -⟩ :=
    TcpLayerTopDataGeneralGoReact.same_ack_lift (bufLaw laws) (runsLaw laws) env hseg hnoadv
  have est2' : c2.state = c.state :=
    (TcpLayerTopDataGeneralGoTakesText.ack_go_state (bufLaw laws) (runsLaw laws) env hest hgo
      posLift).trans (hkf1.state_same posLift (Nat.not_lt.mpr posUnadv))
  exact est_same_ack_quiet_step_and_latch_of_no_eceCut_tail (m := m) (bytes := bytes) hrel hR hRows hslot hcs_nm hmatch0 hrec env hnow hseg hnet hrr hest hkf1
    hsyn hack hnoadv hgo vsend vcong tagr tecn sameTimer est2' hquietc hrecKept hncut

/-- **An ACK of nothing new on the row a CLOSE in SYN-RECEIVED left** (SND.UNA = ISS on a row
that takes text): the row is FIN-WAIT-1 (`syn_una_iss_sync`; RFC 9293 section 3.10.4), our SYN is
in flight (ISS < SND.MAX <= ISS + 2: `iss_lt_max_of_slot`, `fw1_iss_max_le`), the row is outside
fast recovery (`takesText_iss_lt_una_of_fast`), and `arrive_ack_with` runs `accept_ack` alone,
counting no duplicate: it keeps the recovery state and starts no CUBIC epoch
(`fw1_iss_dup_cong`). -/
theorem fw1_iss_quiet_ack {s : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c c2 : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {sg : arrive.Seg} {seg : Segment}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords (runsLaw laws) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state)
    (hui : c.send.una = c.send.iss)
    (hseg : SegRel sg seg)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) seg.header.ack = false)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2)) :
    c.state = .FinWait1 ∧ c.send.iss.val < c.send.max.val ∧
      c.send.max.val ≤ c.send.iss.val + 2 ∧ c.congestion.recovery ≠ .Fast ∧
      c2.congestion.recovery = c.congestion.recovery ∧
      (c2.cc.cubic.epoch_active = true → c.cc.cubic.epoch_active = true) := by
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have huiv : c.send.una.val = c.send.iss.val := congrArg UScalar.val hui
  have hfw1 : c.state = .FinWait1 := by
    rcases (hRows.syn_una_iss_sync at_ c hslot hft).2 hui with e | e | e | e <;>
      rcases hest with h0 | h0 | h0 <;> rw [h0] at e <;> first | exact h0 | cases e
  have hst6 : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := Or.inr (Or.inl hfw1)
  have hissMax : c.send.iss.val < c.send.max.val :=
    TcpLayerTopDataGeneralEnvTrace.iss_lt_max_of_slot hRows hR hslot hst6
      (by rw [hcs_nm]; simp) hmatch0
  have hmax2 := TcpLayerTopHandshakeSynRecvGoCong.fw1_iss_max_le hRows hslot hmatch0 hfw1 hui
  have hnf : c.congestion.recovery ≠ .Fast := fun hfast => by
    have := takesText_iss_lt_una_of_fast hRows hslot env hrec hest hfast
    omega
  obtain ⟨ack, lifted, unadvanced, -⟩ :=
    TcpLayerTopDataGeneralGoReact.same_ack_lift (bufLaw laws) (runsLaw laws) env hseg hnoadv
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack0, step', c2', hstep', hl0, hout, -, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sack_len env.state env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  rw [lifted] at hl0
  obtain rfl := TcpLayerArrive.ok_inj hl0
  have hlo : c.send.una.val - c.send.max_window.val ≤ ack.val := by
    by_contra hn; cases (hout (by omega)).1
  obtain ⟨-, d_rec, -, -, -, -, d_ep⟩ :=
    TcpLayerTopHandshakeSynRecvGoCong.fw1_iss_dup_cong (runsLaw laws) hgo (Or.inl hfw1) hui
      env.sacked env.cong env.max_lim env.una_le_max hmax2 lifted hlo unadvanced
  exact ⟨hfw1, hissMax, hmax2, hnf, d_rec, d_ep.1⟩

/-- **Discharged quiet same-ACK `ProcOut` + `ContainsEstimate` producer when `¬ eceCut c sg`**,
with or without URG: discharges `hstep`, `hlatch`, `hclock`, and `hrtimer_armed`, leaving
only `hretrans` (when `c.send.una.val < c.send.max.val`). The record's new last log is the
arrival, its optional urgent report `u` (none without URG) and `quietReaction`. Past our SYN
(ISS < SND.UNA) or at SND.UNA = ISS on the FIN-WAIT-1 row a CLOSE in SYN-RECEIVED left, whose
log stays unestablished and whose ACK check counts no duplicate (`fw1_iss_quiet_ack`; `hquietc`
is needed only past ISS). -/
theorem est_same_ack_quiet_no_eceCut_procOut {s s' : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {traceNet : Network}
    {tolPpm : Nat}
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
    (hce_back : arv.ce = true → rxVerd c arv.segment = .accept → c.agreed.ecn = .On → ce = true)
    (hnet : network inc.pair = some net)
    (hloc : m.localAddress = inc.pair.localSocket.address)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hrr_none : arv.returnRoute = none)
    (hingress : Lookup.discardsIngress arv = false)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true) (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment)
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg)
    (history : TcpLayerArrive.KeptFin c →
      ValidTraceUntimed cfgOf secret traceNet tolPpm inc.agreed inc.proto)
    (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) arv.segment.header.ack = false)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hquietc : arv.segment.header.ack = UInt32.ofNat c.send.una.val →
      c.send.iss.val < c.send.una.val →
      ¬ (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
        TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window ∧
        ((sg.flags &&& arrive.FIN) != 0#u8) = false))
    (hrecKept : c2.congestion.recovery = c.congestion.recovery)
    (hsentKept : TcpLayerTopDataGeneralGoReactCong.SackRoundRead c c2)
    (hncut : ¬ eceCut c sg)
    (hclk : s.clock.val ≤ s'.clock.val) (hnow' : c.now.val ≤ s'.clock.val)
    (hretrans : ∀ u : Option Nat,
      let x := openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c)
        (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
          (keptPeerFin c').toList) none
      let rs := quietReaction c c' c.now.val (decide (eceCut c sg))
      c.send.una.val < c.send.max.val →
        Fld.retrans_sync.holds (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m ::
            ((match u with
              | none => []
              | some n => [.queueReport (slotRecordId at_ c) x.t (.urgent n)] : List (CallsEv Msg)) ++
              rs.map (reactCall (slotRecordId at_ c))))
          (slotRecordId at_ c') c'
          (procInc inc (Entry.received x m :: (optEntry u (fun n => Entry.report x.t (.urgent n)) ++ rs)))) :
    let x := openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c)
      (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
          (keptPeerFin c').toList) none
    let rs := quietReaction c c' c.now.val (decide (eceCut c sg))
    ∃ u : Option Nat, (arv.segment.header.flags.urg = false → u = none) ∧
      ProcOut mem laws config key s' cs l
        ((tcpHostForm config.receive_bytes key).clock l now)
        at_ c c' init inc x m
        ((match u with
          | none => []
          | some n => [.queueReport (slotRecordId at_ c) x.t (.urgent n)] : List (CallsEv Msg)) ++
          rs.map (reactCall (slotRecordId at_ c)))
        (procInc inc (Entry.received x m :: (optEntry u (fun n => Entry.report x.t (.urgent n)) ++ rs)))
        u ∧
      RttSpec.Precision.ContainsEstimate (RttProofs.tcp c'.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto
          (procInc inc (Entry.received x m ::
            (optEntry u (fun n => Entry.report x.t (.urgent n)) ++ rs))).agreed
          (entries (procInc inc (Entry.received x m ::
            (optEntry u (fun n => Entry.report x.t (.urgent n)) ++ rs))).log)).estimate := by
  intro x rs
  obtain ⟨hrecv0, hrep0⟩ := takeSeg_spec hdec
  rw [← harv] at hrecv0 hrep0
  obtain ⟨hseg, hbytes, hdata, -⟩ := segRel_of_take hdec hsg hrecv0 hrep0
  have hdisc0 : (discardsSyn arv ||
      (arv.segment.header.flags.syn && (TcpSegmentRfc.netOf netR).localGroup)) = false := by
    rw [hsyn] at hdisc ⊢; simpa using hdisc
  obtain ⟨-, -, t_agr, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, sameIss,
      sameUna, sameMax, -, -, sameSettings, -, -, -, -, t_est'⟩ :=
    TcpLayerTopDataGeneralGoHost.go_slice_tail_owes (config := config) (key := key)
      hRows hslot hmatch0 env hrecv0 hseg hdisc0 hce hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry history
      hfin hverd hnoadv hce_back hbytes hdata none (fun _ _ hs => nomatch hs)
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have hrb := open_go_records_bundle (now := now) (bts := tcpOcts bytes.val) (arv := arv)
    (m := m) (sg := sg) hrel hR hRows hslot (Or.inl (by rcases hest with e | e | e <;> simp [IsOpenDataState, e])) hcs_nm hmatch0 hrec
    hnet hsyn
  have timerWf := hRows.slot_wf at_ c hslot
  have recvLe := (timerWf.connected hft).next_le_edge
  have recvLimit := (timerWf.connected hft).edge_lt_limit
  have recvRoom := (timerWf.connected hft).window_storage
  -- SND.UNA past ISS, or SND.UNA = ISS on the FIN-WAIT-1 row a CLOSE in SYN-RECEIVED left
  -- (RFC 9293 section 3.10.4), whose log is not established (`una_iss_not_established`)
  have hiss_or : c.send.iss.val < c.send.una.val ∨ c.send.una = c.send.iss := by
    rcases Nat.lt_or_ge c.send.iss.val c.send.una.val with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (UScalar.eq_of_val_eq (by have := env.iss_le_una; omega))
  have estOld : c.send.iss.val < c.send.una.val → established inc.agreed inc.proto = true := by
    intro oldSynAcked
    unfold established
    rw [env.peer_syn, (hmatch0.snd_sync hft (Nat.lt_of_lt_of_le oldSynAcked env.una_le_max)).2.2.2.1,
      decide_eq_true oldSynAcked]
    rfl
  have hnoadvP : lt32 (sndState inc.agreed inc.proto).una x.seg.header.ack = false := by
    change lt32 (sndState inc.agreed inc.proto).una arv.segment.header.ack = false
    rw [env.snd_una]; exact hnoadv
  have hestEq : established inc.agreed (inc.proto ++ [.received x]) =
      established inc.agreed inc.proto :=
    TcpLayerTopDataProcRetransObs.established_snoc_rx_noadv _ _ x hsyn hnoadvP
  have unestIss : c.send.una = c.send.iss → established inc.agreed inc.proto = false :=
    TcpLayerTopDataGeneralGoHost.una_iss_not_established hmatch0 env hft
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hret_no_cut, -⟩ :=
    same_ack_ecn_row (x := x) (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring
      timerWf.early_runs recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun hest hkf1 hrfin
      hgeometry hfin hverd hbytes hnoadv
  have hunack := TcpLayerTopDataGeneralGoSameAck.go_slice_unack
    (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe
    (by omega) hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
  have hrtimer1 : Fld.retrans_timer_ge_lastSend.holds (bufLaw laws) (runsLaw laws)
      (l ++ [procEv (slotRecordId at_ c) inc.pair x m]) (slotRecordId at_ c') c'
      (procInc inc [Entry.received x m]) :=
    retrans_timer_ge_lastSend_of_timer_eq hmatch0 hft
      (TcpLayerTopDataGeneralGoLog.procInc_entries inc _) rfl sameUna sameMax (hret_no_cut hncut)
      (by
        rcases hiss_or with oldSynAcked | hui
        · exact synRtoReinit_false_of_established _ (estOld oldSynAcked)
        · refine synRtoReinit_false_of_unestablished ?_
          rw [TcpLayerTopHandshakePreEstRxTrace.proj_snoc_rx]
          change established inc.agreed (inc.proto ++ [.received x]) = false
          rw [hestEq]
          exact unestIss hui)
  have hallow1 : Fld.ack_allowance_sync.holds (bufLaw laws) (runsLaw laws)
      (l ++ [procEv (slotRecordId at_ c) inc.pair x m]) (slotRecordId at_ c') c'
      (procInc inc [Entry.received x m]) :=
    TcpLayerTopDataGeneralGoSameAck.same_ack_ack_allowance_sync (x := x) hmatch0 hft
      (by rcases hest with e | e | e <;> rw [e] <;> intro h0 <;> cases h0)
      (by rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc]; simp [proj]) rfl rfl hunack
  obtain ⟨hstep, hlatch⟩ := est_same_ack_quiet_step_and_latch_of_no_eceCut (m := m)
    hrel hR hRows hslot hcs_nm hmatch0 hrec env hnow hseg hnet hrr_none hest hkf1 hrfin hgeometry hverd
    hrst hsyn hack hfin hnoadv hgo hrun hbytes hquietc hrecKept hncut
  -- At SND.UNA = ISS: FIN-WAIT-1, no fast recovery, the ACK check runs `accept_ack` alone
  -- (`fw1_iss_quiet_ack`), so the quiet reaction is empty (no duplicate is counted; SameAckFirst
  -- needs ISS < SND.UNA).
  have issAck := fun hui : c.send.una = c.send.iss =>
    fw1_iss_quiet_ack hR hRows hslot hcs_nm hmatch0 hrec env hest hui hseg hnoadv hgo
  obtain ⟨view, -, -, sameTimer, -, -, -⟩ :=
    go_slice_ack_view_with_retransmit (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring
      timerWf.early_runs recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun hest hkf1
      hrfin hgeometry hfin hverd hbytes
  simp only [ackView, Prod.mk.injEq] at view
  obtain ⟨-, vsend, -, -, vcong, -, -, -, -, -, -, -, -, vstate, -⟩ := view
  obtain ⟨tagr, tecn, -⟩ :=
    TcpLayerTopDataGeneralGoSameAckFields.go_slice_ecn_tail (bufLaw laws) (runsLaw laws) env
      hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe (by omega) hseg hrst hsyn hack hgo
      hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
  obtain ⟨pos, posLift, posUnadv, -⟩ :=
    TcpLayerTopDataGeneralGoReact.same_ack_lift (bufLaw laws) (runsLaw laws) env hseg hnoadv
  have est2' : c2.state = c.state :=
    (TcpLayerTopDataGeneralGoTakesText.ack_go_state (bufLaw laws) (runsLaw laws) env hest hgo
      posLift).trans (hkf1.state_same posLift (Nat.not_lt.mpr posUnadv))
  have hnilIss : c.send.una = c.send.iss → rs = [] := by
    intro hui
    obtain ⟨-, -, -, hnf, -, -⟩ := issAck hui
    have huiv := congrArg UScalar.val hui
    exact same_ack_no_eceCut_not_fast_quietReaction_nil_tail (x := x) (bufLaw laws)
      (runsLaw laws) c.now.val env hseg hgo hest hkf1 hnoadv vsend vcong tagr tecn sameTimer
      est2' hncut (fun _ h => by have := h.2.2.2.1; omega) hrecKept hnf
  obtain ⟨u, hu, hout, hcont⟩ := est_same_ack_procOut_react (s' := s') (hreads := hrec.2.1)
    (hloss := fun t y h => False.elim
      (TcpLayerTopDataGeneralGoSameAckCong.quietReaction_no_loss c c' _ _ t y h))
    (hsettle := fun _ cleared act => by
      have hka := TcpLayerTopDataGeneralGoReact.same_ack_karn_active_quiet (bufLaw laws)
        (runsLaw laws) env hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes hnoadv hquietc
      rw [hka, act] at cleared
      cases cleared) (contained := hrec.1.rto_est_sync) (x := x) (rs := rs)
    hrel hR hRows hNB hDue hslot hcs_nm hmatch0 env hnow hrecv hdec hsg harv hdisc hce hce_back
    hnet hloc hdst hsrc hret hingress hrst hsyn hack hfin hest hkf1 hrfin hgeometry
    history hverd hnoadv hgo
    hrun hrb.old_deadlines (quietReaction_quiet c c' c.now.val (decide (eceCut c sg)))
    (quietReaction_time c c' c.now.val (decide (eceCut c sg))) hstep rfl hclk hnow'
    (fun u _ => by
      -- the open fields for the log with the optional urgent report `u`
      generalize hesdef : optEntry u (fun n => Entry.report x.t (.urgent n)) ++ rs = es
      generalize hrestdef : ((match (generalizing := false) u with
          | none => []
          | some n => [.queueReport (slotRecordId at_ c) x.t (.urgent n)] : List (CallsEv Msg)) ++
          rs.map (reactCall (slotRecordId at_ c))) = rest
      have hesQ : ∀ e ∈ es, QuietEntry e := by
        rw [← hesdef]
        exact urgent_quiet_entries x.t u rs (quietReaction_quiet c c' c.now.val (decide (eceCut c sg)))
      have hkept := react_kept (slotRecordId at_ c') (l ++ [procEv (slotRecordId at_ c) inc.pair x m])
        (procInc inc [Entry.received x m]) rest es hesQ
      have hsplit : procInc inc (Entry.received x m :: es) =
          TcpLayerTopFrame.Inc.appendOwn (procInc inc [Entry.received x m]) (es.map Ev.entry) :=
        procInc_cons_split inc _ _
      have hl1 : l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest =
          (l ++ [procEv (slotRecordId at_ c) inc.pair x m]) ++ rest := by simp
      have hrtimer : Fld.retrans_timer_ge_lastSend.holds (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
          (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: es)) := by
        rw [hsplit, hl1]
        exact react_frame .retrans_timer_ge_lastSend (by decide)
          (fun o ho => hkept o (by simp only [Fld.logReads, List.mem_singleton] at ho; subst ho; decide))
          hrtimer1
      have hallow : Fld.ack_allowance_sync.holds (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
          (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: es)) := by
        rw [hsplit, hl1]
        exact react_frame .ack_allowance_sync (by decide)
          (fun o ho => hkept o (by
            simp only [Fld.logReads, List.mem_cons, List.mem_nil_iff, or_false] at ho
            rcases ho with rfl | rfl <;> decide))
          hallow1
      have hcong : Fld.cong_sync.holds (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
          (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: es)) := by
        rcases hiss_or with oldSynAcked | hui
        · rw [← hesdef]
          exact TcpLayerTopDataGeneralGoSameAckCong.same_ack_cong_sync_slice (u := u) (bufLaw laws)
            (runsLaw laws) env hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe (by omega) hseg
            hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes oldSynAcked rfl hnoadv
            (fun h => hquietc h oldSynAcked)
            hrecKept hsentKept (decide (eceCut c sg)) (fun hne => hlatch _ hne)
        · -- SND.UNA = ISS: the log after the arrival is not established (the quiet entries are
          -- `cwndReduced` at most), so `cong_sync` holds vacuously
          dsimp only [Fld.holds]
          intro _ hest'
          exfalso
          rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc] at hest'
          have hws := TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj
            (fun e he => quietEntry_react (hesQ e he))
          have h2 : established inc.agreed (inc.proto ++ [.received x]) = false := by
            rw [hestEq]; exact unestIss hui
          have hnew : established inc.agreed (inc.proto ++ [.received x] ++ proj es) =
              established inc.agreed (inc.proto ++ [.received x]) := by
            unfold established peerSyn
            rw [TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ hws,
              TcpLayerTopDataGeneralGoAckObs.rxs_cwnd _ _ hws]
          have hag : (procInc inc (Entry.received x m :: es)).agreed = inc.agreed := rfl
          rw [hag, hnew, h2] at hest'
          cases hest'
      have hkarn : Fld.karn_sync.holds (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
          (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: es)) := by
        rw [← hesdef]
        exact TcpLayerTopDataGeneralGoReact.same_ack_karn_quiet (optUrg := u) (bufLaw laws)
          (runsLaw laws) env hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe (by omega) hseg
          hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes hnoadv hquietc ⟨sameUna, sameMax⟩
          (by rw [t_agr])
          (fun e he => quietReact_reaction (quietReaction_quiet c c' c.now.val (decide (eceCut c sg)) e he))
      have hecn : Fld.ecn_sync.holds (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
          (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: es)) := by
        rcases hiss_or with oldSynAcked | hui
        swap
        · rw [← hesdef, hnilIss hui, List.append_nil]
          obtain ⟨ragr, runa, rmax, rfin, -, rece, -, r4, -, -, r7, -, -, -, r11, -, -⟩ :=
            TcpLayerTopDataGeneralGoSameAckFields.same_ack_ecn_row_tail (x := x) (bufLaw laws)
              (runsLaw laws) env hseg hgo hest hkf1 hnoadv vsend tagr tecn sameTimer est2'
          obtain ⟨-, hissMax, -, -, -, -⟩ := issAck hui
          have huiv := congrArg UScalar.val hui
          have hmem : inc ∈ cs (slotRecordId at_ c) := by rw [hcs_nm]; simp
          obtain ⟨net', -, -, htr⟩ := (hR.1 _ hmatch0.in_names).2.2.2.2.2.2.2.2 inc hmem
          have hunest := unestIss hui
          have hnoCong : congestionNow (entries inc.log) = none := by
            have h0 := TcpLayerTopHandshakeTickTrace.congestionNow_none_of_not_established
              htr.congestion_records hunest (entries inc.log).length
            rwa [List.take_length] at h0
          refine TcpLayerTopDataGeneralGoSameAckFields.same_ack_ecn_sync_open (x := x) hmatch0 hft
            (by rcases hest with e | e | e <;> rw [e] <;> intro h0 <;> cases h0)
            (fun _ => hnoCong) (fun h0 => by rw [hunest] at h0; cases h0) rfl hsyn ?_ rfl ?_ ragr
            runa rmax rfin hissMax ?_ (hrec.2.1.ecn_off_quiet hft) ?_ r7 r11 ?_ sameIss ?_ ?_ ?_ ?_ ?_
          · exact TcpLayerTopDataGeneralGo.sndState_una_snoc_rx_at_una inc.agreed inc.proto x hnoadvP
          · intro e he
            cases u with
            | none => cases he
            | some n =>
              simp only [TcpLayerTopDataProcBurst.optEntry_some, List.mem_singleton] at he
              exact Or.inr ⟨_, _, he⟩
          · -- ECN-Echo owed
            have hfl : x.seg.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := hseg.flags
            have hb : TcpLayerTopDataGeneralGo.ecnB c.agreed.ecn = ecnOn c := by
              unfold TcpLayerTopDataGeneralGo.ecnB ecnOn; rfl
            rw [rece, show x.d.ceHonored = (ce && ecnOn c) from rfl, hfl, hb]
          · left
            refine ⟨TcpLayerTopDataGeneralGoReact.urgent_proj _ _, ?_⟩
            exact r4 hncut (fun h0 => by have := h0.2.2.2.2; omega) hrecKept
          · -- SND.UNA = ISS: `handle_ece`'s guard holds (RFC 3168 section 6.1.1)
            intro _ _ _ hng _
            exact absurd (Or.inl huiv) hng
          · rw [vstate, est2']
            exact TcpLayerTopDataGeneralGoTakesText.TakesText.ne_synSent hest
          · intro rs0 t h0
            exfalso
            have hl := congrArg List.getLast? h0
            cases u <;> simp [TcpLayerTopDataProcBurst.optEntry] at hl
          · intro _ _ _ hne
            exact absurd huiv hne
          · intro _ t cv h0
            cases u <;> simp [TcpLayerTopDataProcBurst.optEntry] at h0
          · intro _ _
            refine ⟨fun t y h0 => by cases u <;> simp [TcpLayerTopDataProcBurst.optEntry] at h0,
              fun i t cv pc h0 => ?_⟩
            exfalso
            cases u with
            | none => simp [TcpLayerTopDataProcBurst.optEntry] at h0
            | some n => cases i <;> simp [TcpLayerTopDataProcBurst.optEntry] at h0
        rw [← hesdef]
        exact TcpLayerTopDataGeneralGoSameAckFields.same_ack_ecn_sync_quiet (hsfin := hrec.2.1.fin_past_iss (TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest)) (u := u) (bufLaw laws)
          (runsLaw laws) env hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe (by omega) hseg
          hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes hnoadv oldSynAcked rfl rfl rfl
          (by rw [hestEq]; exact estOld oldSynAcked)
          hrb.ecn_off_quiet (fun ack h => hquietc ack oldSynAcked ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩)
          (fun cut => (hncut cut).elim)
          hrecKept (hrec.2.1.cwnd_le_largest hft).1
      have howed : Fld.owed_sync.holds (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
          (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: es)) :=
        TcpLayerTopDataGeneralGoSameAckFields.same_ack_owed_sync_slice (bufLaw laws) (runsLaw laws)
          env hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe (by omega) hseg hrst hsyn hack
          hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes hnoadv rfl rfl rfl
          (fun e he => quietEntry_react (hesQ e he))
      have halive : Fld.alive_sync.holds (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
          (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: es)) :=
        est_proc_alive_sync (x := x) (m := m) (es := es) hR hRows hslot hcs_nm hmatch0
          hrec.2.1 env hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
          rfl rfl rfl (fun e he => quietEntry_react (hesQ e he))
      have hretrans_full : Fld.retrans_sync.holds (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
          (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: es)) := by
        by_cases hfl : c.send.una.val < c.send.max.val
        · rw [← hesdef, ← hrestdef]
          exact hretrans u hfl
        · exact same_ack_retrans_sync_of_no_flight sameUna sameMax hfl
      have hcubic : Fld.cubic_sync.holds (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
                (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: es)) := by
          rw [← hesdef]
          obtain ⟨epochView, _, _, _, _, _, _⟩ :=
            go_slice_ack_view_with_retransmit (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring
              timerWf.early_runs recvRoom recvLe (by omega)
              hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
          simp only [ackView, Prod.mk.injEq] at epochView
          rcases hiss_or with oldSynAcked | hui
          · exact TcpLayerTopDataGeneralGoSameAckFields.same_ack_cubic_sync_quiet (u := u)
              env hmatch0 (TcpLayerTopDataGeneralGoTakesText.TakesText.openEnvState hest) oldSynAcked hseg hnoadv hgo epochView.2.2.2.2.1
              epochView.2.2.2.2.2.1 sameSettings sameIss sameUna (by rw [hestEq]; exact estOld oldSynAcked)
          · -- SND.UNA = ISS: the old row has no CUBIC epoch (`cubic_sync` needs ISS + 1 < SND.UNA)
            -- and the ACK check starts none (`fw1_iss_quiet_ack`)
            obtain ⟨-, -, -, -, -, d_ep⟩ := issAck hui
            have huiv := congrArg UScalar.val hui
            apply TcpLayerTopCubicSync.rowCubicSync_of_epoch_false
            cases hep : c'.cc.cubic.epoch_active
            · rfl
            · exfalso
              rw [epochView.2.2.2.2.2.1] at hep
              have sync := hmatch0.cubic_sync hft
                (by rcases hest with e | e | e <;> rw [e] <;> intro h0 <;> cases h0) (d_ep hep)
              have := sync.2.2.2.1
              omega
      have haor : Fld.ack_owed_read.holds (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
          (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: es)) := by
        rw [hsplit, hl1]
        exact react_frame .ack_owed_read (by decide)
          (fun o ho => hkept o (by
            simp only [Fld.logReads, List.mem_cons, List.mem_nil_iff, or_false] at ho
            rcases ho with rfl | rfl | rfl <;> decide))
          (TcpLayerTopFrame.ackOwedRead_of_received (p := inc.proto) (x := x) (by rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc]; simp [proj]))
      have hsc : Fld.stream_closed.holds (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
          (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: es)) := by
        have hne : c.state ≠ .TimeWait := fun h0 => by
          rcases hest with e | e | e <;> rw [e] at h0 <;> cases h0
        show StreamClosed (network inc.pair) inc.agreed
          (entries (procInc inc (Entry.received x m :: es)).log)
        rw [procInc_entries, ← hesdef]
        rcases hiss_or with oldSynAcked | hui
        · exact TcpLayerTopStreamClosedRxCut.sc_same_ack_quiet (t1 := x.t) env hmatch0 hft hne
            (by rcases hest with e | e | e <;> rw [e] <;> intro h0 <;> cases h0)
            (estOld oldSynAcked) oldSynAcked (hrec.2.1.cwnd_le_largest hft).1 hseg hnoadv hgo vcong
            hrecKept (fun hak ht hf hl hg => hquietc hak oldSynAcked ⟨ht, hl, hg, hf⟩)
            (fun hc => absurd hc hncut) u
        · -- SND.UNA = ISS: no congestion state in the old log, the quiet reaction is empty
          rw [hnilIss hui, List.append_nil]
          have hmem : inc ∈ cs (slotRecordId at_ c) := by rw [hcs_nm]; simp
          obtain ⟨net0, -, -, htr0⟩ :=
            (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc hmem
          have hnone := TcpLayerTopHandshakeTickTrace.congestionNow_none_of_not_established
            htr0.congestion_records (unestIss hui)
          refine StreamClosed.noCong_rx hnone
            (TcpLayerTopStreamClosedRx.twLive_false_of_row hmatch0 hft hne) (unestIss hui) ?_ ?_
          · intro e he
            cases u <;> simp [optEntry] at he
            subst he
            exact Or.inr ⟨trivial, by simp⟩
          · intro i t cv hi
            cases u <;> rcases i with _ | i <;> simp [optEntry] at hi
      exact open_fields (hsc := hsc) haor hcong hecn howed halive hallow hretrans_full hkarn hrtimer hcubic (by
        rcases hiss_or with oldSynAcked | hui
        · intro _ hu _ _ _ _
          exfalso
          have h1 := congrArg UScalar.val hu
          have h2 := congrArg UScalar.val sameUna
          have h3 := congrArg UScalar.val sameIss
          omega
        · have hproto_eq : (procInc inc (Entry.received x m :: es)).proto = inc.proto ++ [.received x] := by
            rw [← hesdef, hnilIss hui, List.append_nil, TcpLayerTopDataGeneralGoAckObs.proto_procInc]
            cases u <;> simp [optEntry, proj, Entry.event?]
          have hsynx : x.seg.header.flags.syn = false := hsyn
          have hsyn' : x.seg.isSyn = false := by simpa [Segment.isSyn] using hsynx
          exact TcpLayerTopInv.syn_ack_ts_offer_of_append' hmatch0 (fun _ => hft)
            (fun _ => TcpLayerTopDataGeneralGoTakesText.TakesText.ne_synSent hest)
            (by rw [t_agr]) sameUna sameIss
            (by rw [hproto_eq, TcpLayerTopDataRfcRx.ourSyns_snoc_received])
            (TcpLayerTopInv.peerInitialSyn_of_peerSyns_eq (by
              rw [hproto_eq, TcpLayerTopCloseArriveTwRfc.peerSyns_snoc_tw (Or.inl hsyn')
                (TcpLayerTopCloseArriveClosingGo.crossingSynAck_false_of_no_syn _ _ hsynx)]))
            ⟨Entry.received x m :: es, TcpLayerTopDataGeneralGoLog.procInc_entries inc _⟩))
  exact ⟨u, hu, hout, hcont hrb.w_rtt_contained⟩

/-- The finite retransmission deadline after a same ACK covers the last send. -/
theorem same_ack_rtimer_armed_of_finite {s : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {at_ : Usize} {c : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state)
    (hiu : c.send.iss.val < c.send.una.val) :
    core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c) ≠ seq.FAR →
    c.timers.retransmit = seq.FAR → c.send.una.val < c.send.max.val →
      ∀ t0 r0, lastSend tcpEndpointConfig.rto inc.agreed (entries inc.log)
          (UInt32.ofNat c.send.una.val) = some (t0, r0) →
        (t0 : Rat) + r0 ≤
          ((core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c)).val : Rat) := by
  intro finite _ hfl t0 r0 hls
  have deadlineLt : (core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c)).val <
      seq.FAR.val :=
    lt_of_le_of_ne (TcpLayerTopTimersTickRow.u64_val_le_far _)
      (fun equal => finite (UScalar.eq_of_val_eq equal))
  rw [TcpLayerTopHandshakeConnSpecs.sat_add_u64_val_far,
    TcpLayerTopDataGeneralGo.connRtoU64_val_far] at deadlineLt
  have hclock : c.now.val + c.rtt.rto.val < seq.FAR.val := by omega
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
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
      have := TcpLayerTopTimersRtoRfc.sndState_effWnd_le_wnd a p w hw
      omega
    unfold zeroWindowRegime adoptedZero effectiveWindow
    dsimp only
    rw [hsa, hw]
    simp [heff]

private theorem react_nonTxRx {e : Entry Msg} (he : ReactEntry e) :
    TcpLayerTopTimersUserTimeout.IsNonWireTxRx e := by
  rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;>
    exact ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h),
      (fun _ h => nomatch h), fun _ h => nomatch h⟩

/-- Appending reaction entries (an RTT sample, an urgent report, congestion
records, `cwndReduced`, loss detections) preserves the stall and probe
observers of an outstanding position. -/
theorem retrans_obs_append_quiet (a : Agreed) (tr es : List (Entry Msg)) (y : UInt32)
    (hes : ∀ e ∈ es, ReactEntry e)
    (hout : outstanding (sndState a (proj tr)) y = true) :
    stalledSince a (tr ++ es) y = stalledSince a tr y ∧
    rtoProbeSince a (tr ++ es) y = rtoProbeSince a tr y := by
  have hquiet : ∀ e ∈ es, TcpLayerTopTimersTickRtoRmiLog.StallQuiet e := by
    intro e he
    have h := hes e he
    refine ⟨react_nonTxRx h, fun _ _ eq => ?_, fun _ _ eq => ?_, fun _ _ _ eq => ?_⟩
    all_goals
      rcases h with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> cases eq
  obtain ⟨_, hstall, _, _⟩ :=
    TcpLayerTopTimersTickRtoRmiLog.stall_append tcpEndpointConfig a y 0 es tr hquiet hout
  exact ⟨hstall, TcpLayerTopTimersTickRtoRmiLog.rtoProbeSince_append_quiet a y es tr hquiet hout⟩

/-- Appending reaction entries preserves the same stall through the end of the log. -/
theorem sameStall_append_quiet (a : Agreed) (tr es : List (Entry Msg))
    (k : Nat) (y : UInt32) (hes : ∀ e ∈ es, ReactEntry e)
    (h : sameStall a tr y k tr.length) : sameStall a (tr ++ es) y k (tr ++ es).length :=
  TcpLayerTopTimersTickRtoRmiLog.sameStall_append a tr es y k
    (fun e he => react_nonTxRx (hes e he)) h

/-- Appending a same-ACK `.received` entry outside zero-window regime preserves `sameStall`. -/
theorem sameStall_snoc_received (a : Agreed) (tr : List (Entry Msg)) (x : Rx) (m : RecvMore)
    (k : Nat) (y : UInt32)
    (h : sameStall a tr y k tr.length)
    (huna : (sndState a (proj tr)).una = y)
    (huna' : (sndState a (proj tr ++ [.received x])).una = y)
    (hout' : outstanding (sndState a (proj tr ++ [.received x])) y = true)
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
      exact ⟨hzw, hzw'⟩

private def RetKeep {B E : Type} (x d : conn.Conn B E) : Prop :=
  d.retrans = x.retrans ∧ d.outstanding_since = x.outstanding_since ∧
  d.now = x.now ∧ d.state = x.state ∧ d.send.una = x.send.una ∧
  d.send.max = x.send.max ∧ d.send.window = x.send.window ∧ d.recv.next = x.recv.next ∧
  d.send.iss = x.send.iss

private theorem RetKeep.refl {B E : Type} (x : conn.Conn B E) : RetKeep x x :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem RetKeep.trans {B E : Type} {x y z : conn.Conn B E}
    (h1 : RetKeep x y) (h2 : RetKeep y z) : RetKeep x z :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
    h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.1.trans h1.2.2.2.2.1,
    h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1, h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1,
    h2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.1,
    h2.2.2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2.2.2⟩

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
  rw [TcpLayerTier1.eceDataEnd_read, bind_ok] at h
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
    · obtain ⟨_, _, _, rfl, -⟩ := TcpLayerArrive.sack_recovery_changes iR iM eR eM _ d h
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
    · obtain ⟨_, _, _, rfl, -⟩ := TcpLayerArrive.sack_recovery_changes iR iM eR eM _ d h
      exact thirdFrame
    · rw [← ok_inj h]; exact thirdFrame

open TcpLayerArrive (bind_ok_inv ok_inj) in
private theorem enter_sack_recovery_rk {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x d : conn.Conn B E} {ece : Bool}
    {ended : Bool} (h : arrive.Conn.enter_sack_recovery iR iM eR eM x ece ended = ok d) : RetKeep x d := by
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
    replace h := (TcpLayerArrive.sack_entry_refresh iR iM eR eM s4 x.incarnation.send.max x.incarnation.send.una).symm.trans h
    have k5 := refresh_cold_mask_rk h
    exact k1.trans (k2.trans (k3.trans (k4.trans k5)))
  · rw [← ok_inj h]; exact RetKeep.refl _

open TcpLayerArrive (bind_ok_inv ok_inj) in
private theorem take_window_rk {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x d : conn.Conn B E} {p u a w : U64}
    (h : arrive.Conn.take_window iR iM eR eM x p u a w = ok d) :
    d.now = x.now ∧ d.send.iss = x.send.iss ∧ d.send.una = x.send.una ∧
    (d.send.window ≠ 0#u64 →
      d.retrans = x.retrans ∧ d.outstanding_since = x.outstanding_since) ∧
    (x.send.una.val ≤ x.send.iss.val →
      { d.retrans with probe_since := seq.FAR } = { x.retrans with probe_since := seq.FAR } ∧
      d.outstanding_since = x.outstanding_since) := by
  unfold arrive.Conn.take_window at h
  obtain ⟨y, hy, h⟩ := bind_ok_inv h
  have kept : y.now = x.now ∧ y.send.iss = x.send.iss ∧ y.send.una = x.send.una ∧
      y.retrans = x.retrans ∧ y.outstanding_since = x.outstanding_since := by
    unfold arrive.Conn.update_window_scaled at hy
    iterate 4 (obtain ⟨_, _, hy⟩ := bind_ok_inv hy)
    split at hy <;> (rw [← ok_inj hy]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
  obtain ⟨clock, iss, una, retrans, outstanding⟩ := kept
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨w0, _, h⟩ := bind_ok_inv h
    split at h
    · rename_i zero
      obtain ⟨_, run, fields, -⟩ := TcpLayerTopCloseArriveSyncSpec.zwp_acked_frame_spec iR iM eR eM
        { y with incarnation.send := { y.send with window := w0 } }
      have result := ok_inj (h.symm.trans run)
      refine ⟨by rw [result, fields]; exact clock, by rw [result, fields]; exact iss,
        by rw [result, fields]; exact una, fun nonzero => ?_, fun unacked => ?_⟩
      · exact (nonzero (by rw [result, fields]; exact zero)).elim
      · obtain ⟨_, beforeSyn, -⟩ :=
          TcpLayerTopCloseArriveSyncSpec.zwp_acked_before_syn_ack iR iM eR eM
            { y with incarnation.send := { y.send with window := w0 } }
            (by change y.send.una.val ≤ y.send.iss.val; rw [una, iss]; exact unacked)
        rw [beforeSyn] at h
        rw [← ok_inj h]
        exact ⟨by
          change { y.retrans with probe_since := seq.FAR } = { x.retrans with probe_since := seq.FAR }
          rw [retrans], outstanding⟩
    · rw [← ok_inj h]
      exact ⟨clock, iss, una, fun _ => ⟨retrans, outstanding⟩,
        fun _ => ⟨by rw [retrans], outstanding⟩⟩
  · rw [← ok_inj h]
    exact ⟨clock, iss, una, fun _ => ⟨retrans, outstanding⟩,
        fun _ => ⟨by rw [retrans], outstanding⟩⟩

open TcpLayerArrive (bind_ok_inv ok_inj) in
/-- `after_ack` returning `.Go` keeps the retransmission state, the outstanding
time and the send record: only the LAST-ACK close (`.Drop`) rewrites them. -/
private theorem after_ack_go_rk {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x d : conn.Conn B E}
    (run : arrive.Conn.after_ack iR iM eR eM x = ok (.Go, d)) :
    d.retrans = x.retrans ∧ d.outstanding_since = x.outstanding_since ∧ d.send = x.send := by
  obtain ⟨nextStep, out, eqRun, noFin, fin⟩ := TcpLayerTopCloseArriveSpec.after_ack_spec iR iM eR eM x
  rw [run] at eqRun
  obtain ⟨hstep, rfl⟩ := Prod.mk.inj (ok_inj eqRun)
  by_cases acked : (match x.send.fin with | .Sent at' => x.send.una.val > at'.val | _ => false)
  · obtain ⟨finWait, closing, lastAck, other⟩ := fin acked
    by_cases isFinWait : x.state = .FinWait1
    · obtain ⟨_, off, on⟩ := finWait isFinWait
      cases idle : x.incarnation.idle with
      | Off => rw [off idle]; exact ⟨rfl, rfl, rfl⟩
      | On =>
        obtain ⟨_, _, rfl, _, _⟩ := on idle
        exact ⟨rfl, rfl, rfl⟩
    · by_cases isClosing : x.state = .Closing
      · obtain ⟨_, _, rfl, _⟩ := closing isClosing
        exact ⟨rfl, rfl, rfl⟩
      · by_cases isLastAck : x.state = .LastAck
        · have hdrop := (lastAck isLastAck).1
          rw [← hstep] at hdrop
          cases hdrop
        · rw [(other isFinWait isClosing isLastAck).2]
          exact ⟨rfl, rfl, rfl⟩
  · rw [(noFin acked).2]
    exact ⟨rfl, rfl, rfl⟩

open TcpLayerArrive (bind_ok_inv ok_inj) in
/-- Native readback of `c2.retrans` and `c2.outstanding_since` across `arrive_ack_with` on a
`.Go` step of an ESTABLISHED, FIN-WAIT-1, FIN-WAIT-2, CLOSE-WAIT, CLOSING or LAST-ACK row whose
SEG.ACK (lifted to `a`) does not pass SND.UNA: the same ACK or an old one
(`hlift : seq.lift_seq c.send.una seg.ack = ok a`, `a ≤ SND.UNA`):
- if `c.send.window = 0#u64 ∨ c2.send.window = 0#u64`, Step 5 runs `zwp_acked`, so
  `c2.retrans.una_since = c.now`, `c2.retrans.probe_since = seq.FAR`,
  `c2.retrans.r1_advised = false`, and `c2.outstanding_since = c.now`;
- if `c.send.window ≠ 0#u64 ∧ c2.send.window ≠ 0#u64`, neither Step 4 nor Step 5 runs `zwp_acked`,
  so `c2.retrans = c.retrans` and `c2.outstanding_since = c.outstanding_since`.
`after_ack` keeps both on every `.Go` (`after_ack_go_rk`). -/
theorem same_ack_retrans_walk {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val)
    (hopen : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, c2))
    {a : U64} (hlift : seq.lift_seq c.send.una seg.ack = ok a)
    (hle : a.val ≤ c.send.una.val) :
    (c.send.iss.val < c.send.una.val →
      (c.send.window = 0#u64 ∨ c2.send.window = 0#u64) →
      c2.retrans.una_since = c.now ∧ c2.retrans.probe_since = seq.FAR ∧
      c2.retrans.r1_advised = false ∧ c2.outstanding_since = c.now) ∧
    (c.send.window ≠ 0#u64 → c2.send.window ≠ 0#u64 →
      c2.retrans = c.retrans ∧ c2.outstanding_since = c.outstanding_since) ∧
    (c.send.una.val ≤ c.send.iss.val →
      c2.retrans.una_since = c.retrans.una_since ∧
      c2.retrans.r1_advised = c.retrans.r1_advised ∧
      c2.outstanding_since = c.outstanding_since ∧
      (c2.send.window = 0#u64 → c2.retrans.probe_since = seq.FAR)) := by
  have hopen' : c.incarnation.state = .Established ∨ c.incarnation.state = .FinWait1 ∨
      c.incarnation.state = .FinWait2 ∨ c.incarnation.state = .CloseWait ∨
      c.incarnation.state = .Closing ∨ c.incarnation.state = .LastAck := hopen
  -- SEG.ACK does not pass SND.UNA
  have hna : ¬ (c.incarnation.send.una < a) := fun h =>
    absurd (show c.send.una.val < a.val from h) (Nat.not_lt.mpr hle)
  -- one run of the proof per state; each reduces the state matches the same way
  rcases hopen' with h | h | h | h | h | h
  all_goals
    unfold arrive.Conn.arrive_ack_with at hgo
    rw [hlift, bind_ok] at hgo
    obtain ⟨low, -, hgo⟩ := bind_ok_inv hgo
    split at hgo
    · cases (Prod.mk.inj (ok_inj hgo)).1
    -- the state match: not SYN-RECEIVED, so the row keeps its own state
    rw [h] at hgo
    simp only [bind_ok, uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      Bool.false_or, hna, decide_false, Bool.and_false] at hgo
    rw [← h] at hgo
    have hc : ({ c with incarnation.state := c.incarnation.state } : conn.Conn B E) = c := rfl
    rw [hc] at hgo
    unfold arrive.Conn.accept_ack at hgo
    obtain ⟨i, -, hgo⟩ := bind_ok_inv hgo
    obtain ⟨offered, -, hgo⟩ := bind_ok_inv hgo
    obtain ⟨mw, -, hgo⟩ := bind_ok_inv hgo
    -- the TIME-WAIT match: not TIME-WAIT
    rw [h] at hgo
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hgo
    rw [← h] at hgo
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
                incarnation.state := c.incarnation.state,
                incarnation.agreed := { c.agreed with sack := c.agreed.sack },
                incarnation.send := { c.send with max_window := mw }, recovery_exit := none } : conn.Conn B E)
            sack sack_len _ hsacked hlim
        rw [hrun] at hing
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hing)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h1)
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h1)
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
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
    have hnoadv : ((self2.send.una < a) && (a <= self2.send.max)) = false := by
      have hna2 : ¬ (c.send.una < a) := hna
      rw [rk2.2.2.2.2.1]
      simp only [hna2, decide_false, Bool.false_and]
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
    have h5_keep : self5.now = c.now ∧ self5.send.iss = c.send.iss ∧ self5.send.una = c.send.una ∧
        (self5.send.window ≠ 0#u64 → self5.retrans = c.retrans ∧
          self5.outstanding_since = c.outstanding_since) ∧
        (c.send.una.val ≤ c.send.iss.val →
          { self5.retrans with probe_since := seq.FAR } = { c.retrans with probe_since := seq.FAR } ∧
          self5.outstanding_since = c.outstanding_since) := by
      split at h5
      · obtain ⟨_, _, h5⟩ := bind_ok_inv h5
        obtain ⟨clock, iss, una, kept, beforeSyn⟩ := take_window_rk h5
        have oldIss := rk4.2.2.2.2.2.2.2.2
        have oldUna := rk4.2.2.2.2.1
        refine ⟨clock.trans rk4.2.2.1, iss.trans oldIss, una.trans oldUna, ?_, ?_⟩
        · intro nonzero
          obtain ⟨r, o⟩ := kept nonzero
          exact ⟨r.trans rk4.1, o.trans rk4.2.1⟩
        · intro unacked
          obtain ⟨r, o⟩ := beforeSyn (by rw [oldUna, oldIss]; exact unacked)
          rw [rk4.1] at r
          exact ⟨r, o.trans rk4.2.1⟩
      · rw [← ok_inj h5]
        exact ⟨rk4.2.2.1, rk4.2.2.2.2.2.2.2.2, rk4.2.2.2.2.1, fun _ => ⟨rk4.1, rk4.2.1⟩,
          fun _ => ⟨by rw [rk4.1], rk4.2.1⟩⟩
    obtain ⟨clock, iss, una, kept, beforeSyn⟩ := h5_keep
    obtain ⟨self6, h6, tail⟩ := bind_ok_inv hgo
    have e6 : self6.send = self5.send ∧
        (c.send.iss.val < c.send.una.val →
          (c.send.window = 0#u64 ∨ self6.send.window = 0#u64) →
          self6.retrans.una_since = c.now ∧ self6.retrans.probe_since = seq.FAR ∧
          self6.retrans.r1_advised = false ∧ self6.outstanding_since = c.now) ∧
        (c.send.window ≠ 0#u64 → self6.send.window ≠ 0#u64 →
          self6.retrans = c.retrans ∧ self6.outstanding_since = c.outstanding_since) ∧
        (c.send.una.val ≤ c.send.iss.val →
          self6.retrans.una_since = c.retrans.una_since ∧
          self6.retrans.r1_advised = c.retrans.r1_advised ∧
          self6.outstanding_since = c.outstanding_since ∧
          (self6.send.window = 0#u64 → self6.retrans.probe_since = seq.FAR)) := by
      rw [rk4.2.2.2.2.2.2.1] at h6
      split at h6
      · rename_i zero
        have zw : c.send.window = 0#u64 ∨ self5.send.window = 0#u64 := by
          simpa only [Bool.or_eq_true, decide_eq_true_eq] using zero
        by_cases acked : c.send.iss.val < c.send.una.val
        · obtain ⟨_, run, -⟩ := TcpLayerTopCloseArriveSyncSpec.zwp_acked_spec iR iM eR eM self5
            (by rw [iss, una]; exact acked)
          rw [run] at h6
          rw [← ok_inj h6]
          exact ⟨rfl, fun _ _ => ⟨clock, rfl, rfl, clock⟩,
            fun old new => (zw.elim old new).elim, fun early => (Nat.not_le_of_gt acked early).elim⟩
        · have unacked := Nat.le_of_not_gt acked
          obtain ⟨_, run, -⟩ := TcpLayerTopCloseArriveSyncSpec.zwp_acked_before_syn_ack iR iM eR eM self5
            (by rw [iss, una]; exact unacked)
          rw [run] at h6
          rw [← ok_inj h6]
          obtain ⟨r, o⟩ := beforeSyn unacked
          have hr_una := congrArg conn.RetransLimits.una_since r
          have hr_r1 := congrArg conn.RetransLimits.r1_advised r
          exact ⟨rfl, fun early => (acked early).elim, fun old new => (zw.elim old new).elim,
            fun _ => ⟨hr_una, hr_r1, o, fun _ => rfl⟩⟩
      · rename_i nonzero
        rw [← ok_inj h6]
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at nonzero
        obtain ⟨r, o⟩ := kept nonzero.2
        exact ⟨rfl, fun _ hz => (hz.elim nonzero.1 nonzero.2).elim, fun _ _ => ⟨r, o⟩,
          fun _ => ⟨congrArg conn.RetransLimits.una_since r, congrArg conn.RetransLimits.r1_advised r,
            o, fun zero => (nonzero.2 zero).elim⟩⟩
    obtain ⟨b4, -, tail⟩ := bind_ok_inv tail
    obtain ⟨self7, h7, after⟩ := bind_ok_inv tail
    have e7 : self7.retrans = self6.retrans ∧ self7.outstanding_since = self6.outstanding_since ∧
        self7.send = self6.send := by
      split at h7
      · obtain ⟨idl, w, run, -⟩ :=
          TcpLayerTopCloseArriveSpec.arm_idle_general_spec iR iM eR eM self6
        rw [run] at h7
        rw [← ok_inj h7]; exact ⟨rfl, rfl, rfl⟩
      · rw [← ok_inj h7]; exact ⟨rfl, rfl, rfl⟩
    obtain ⟨a_ret, a_os, a_send⟩ := after_ack_go_rk after
    rw [a_ret, a_os, a_send, e7.1, e7.2.1, e7.2.2]
    exact e6.2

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
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (synAcked : c.send.iss.val < c.send.una.val)
    (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry lwB lwE c sg)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) arv.segment.header.ack = false) :
    c'.send = c2.send ∧ c'.send.una = c.send.una ∧ c'.send.max = c.send.max ∧
    c'.state = c.state ∧ c'.idle = c.idle ∧ c'.send.iss = c.send.iss ∧
    ((c.send.window = 0#u64 ∨ c'.send.window = 0#u64) →
      c'.retrans.una_since = c.now ∧ c'.retrans.probe_since = seq.FAR ∧
      c'.retrans.r1_advised = false ∧ c'.outstanding_since = c.now) ∧
    (c.send.window ≠ 0#u64 → c'.send.window ≠ 0#u64 →
      c'.retrans = c.retrans ∧ c'.outstanding_since = c.outstanding_since) := by
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  obtain ⟨_, hlift, unadvanced, _⟩ :=
    TcpLayerTopDataGeneralGoReact.same_ack_lift lwB lwE env hseg hnoadv
  obtain ⟨hwalk_zero, hwalk_nz, _⟩ :=
    same_ack_retrans_walk lwE env.sacked hlim (TcpLayerTopDataGeneralGoTakesText.TakesText.openEnvState hest) hgo hlift unadvanced
  obtain ⟨-, -, -, -, t_send, -, t_st, -, -, t_retrans, t_os, -, t_idle, -⟩ :=
    TcpLayerTopDataGeneralGoAdvTail.go_tail_keep lwB lwE env hm hwf hruns hroom hle hedge hseg
      hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
  let x0 := openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c) [] none
  obtain ⟨-, sameUna, sameMax, -⟩ :=
    same_ack_ecn_row (x := x0) lwB lwE env hm hwf hruns hroom hle hedge hseg hrst hsyn hack hgo hrun
      hest hkf1 hrfin hgeometry hfin hverd hbytes hnoadv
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
  have a_idle : c2.idle = c.idle :=
    TcpLayerTopCloseArriveAckSyncSpec.AckInRange.idle_eq _ _ _ _ (hin2 hrange)
  have a_iss : c2.send.iss = c.send.iss :=
    TcpLayerTopCloseArriveAckSyncSpec.AckInRange.iss_eq _ _ _ _ (hin2 hrange)
  rw [t_retrans, t_os]
  have t_st' : c'.state = c.state := t_st.trans
    ((TcpLayerTopDataGeneralGoTakesText.ack_go_state lwB lwE env hest hgo hlift).trans
      (hkf1.state_same hlift (Nat.not_lt.mpr unadvanced)))
  exact ⟨t_send, sameUna, sameMax, t_st', t_idle.trans a_idle, by rw [t_send, a_iss],
    fun hz => hwalk_zero synAcked (by rwa [t_send] at hz),
    fun h0 h1 => hwalk_nz h0 (by rwa [t_send] at h1)⟩

/-- For any non-`TimeWait` row satisfying `Fld.snd_sync` with SYN acknowledged (`ISS < SND.UNA ≤ SND.MAX`),
`zeroWindowRegime inc.agreed inc.proto` agrees with `decide (c.send.window = 0#u64)`. -/
theorem zeroWindowRegime_of_row_snd_sync {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {c : conn.Conn B E} {l : List (CallsEv Msg)} {nm : Nat}
    {inc : Inc Msg}
    (hsnd : Fld.snd_sync.holds lwB lwE l nm c inc)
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
    obtain ⟨_, _, hw_eq⟩ := hss.2.2.2.2.2.1 hnot_tw w.1 w.2.1 w.2.2 hw
    unfold zeroWindowRegime adoptedZero effectiveWindow
    dsimp only
    rw [hsa, hw]
    simp only [Bool.true_and, Option.map_some, Option.any_some, hw_eq]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    exact ⟨fun hv => UScalar.eq_of_val_eq hv, fun hv => congrArg UScalar.val hv⟩

/-- A processed ACK that leaves SND.UNA unchanged preserves the stall
before SYN acknowledgment. After SYN acknowledgment, it restarts the stall
when either send window is zero, as RFC 9293 section 3.8.6.1 requires.
Before SYN acknowledgment the receive clears the inactive probe clock when
the resulting send window is zero. -/
theorem same_ack_retrans_sync_row {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c' : conn.Conn B E} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {rs : List (Entry Msg)}
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hft : HasFourTuple c.state) (hntw : c.state ≠ .TimeWait)
    (hiu : c.send.iss.val ≤ c.send.una.val) (hum : c.send.una.val ≤ c.send.max.val)
    (hflight : c.send.max.val - c.send.una.val ≤ 1073741826)
    (huna : c'.send.una = c.send.una) (hmax : c'.send.max = c.send.max)
    (hidle : c'.idle = c.idle)
    (hsa1 : (sndState inc.agreed (inc.proto ++ [.received x])).synAcked =
      decide (c.send.iss.val < c.send.una.val))
    (huna1 : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      UInt32.ofNat c.send.una.val)
    (hzw1 : zeroWindowRegime inc.agreed (inc.proto ++ [.received x]) =
      (decide (c.send.iss.val < c.send.una.val) && decide (c'.send.window = 0#u64)))
    (hack_x : x.seg.header.flags.ack = true) (hsyn_x : x.seg.header.flags.syn = false)
    (hact_x : x.d.action = .process) (hxt : x.t = c.now.val)
    (hrs : ∀ e ∈ rs, ReactEntry e)
    (hzero : c.send.iss.val < c.send.una.val →
      (c.send.window = 0#u64 ∨ c'.send.window = 0#u64) →
      c'.retrans.una_since = c.now ∧ c'.retrans.probe_since = seq.FAR ∧
      c'.retrans.r1_advised = false ∧ c'.outstanding_since = c.now)
    (hnz : c.send.window ≠ 0#u64 → c'.send.window ≠ 0#u64 →
      c'.retrans = c.retrans ∧ c'.outstanding_since = c.outstanding_since)
    (hpreSyn : c.send.una.val ≤ c.send.iss.val →
      c'.retrans.una_since = c.retrans.una_since ∧
      c'.retrans.r1_advised = c.retrans.r1_advised ∧
      c'.outstanding_since = c.outstanding_since ∧
      (c'.send.window = 0#u64 → c'.retrans.probe_since = seq.FAR)) :
    Fld.retrans_sync.holds lwB lwE l' nm' c' (procInc inc (Entry.received x m :: rs)) := by
  dsimp only [Fld.holds]
  intro _ hfl'
  have hfl : c.send.una.val < c.send.max.val := by rwa [huna, hmax] at hfl'
  let y := UInt32.ofNat c.send.una.val
  have hy' : UInt32.ofNat c'.send.una.val = y := by rw [huna]
  have hss0 := hm.snd_sync hft (Nat.lt_of_le_of_lt hiu hfl)
  have hsa0 : (sndState inc.agreed (proj (entries inc.log))).synAcked =
      decide (c.send.iss.val < c.send.una.val) := hss0.2.2.2.1
  have hbaseUna : (sndState inc.agreed (proj (entries inc.log))).una = y := hss0.2.1
  have hout0 : outstanding (sndState inc.agreed (proj (entries inc.log))) y = true := by
    change outstanding (sndState inc.agreed inc.proto) y = true
    exact TcpLayerTopFrame.outstanding_una_of _ _ _ (by rw [hss0.1]; rfl)
      hss0.2.1 hss0.2.2.1 hfl hflight
  have huna1' : (sndState inc.agreed (proj (entries inc.log) ++ [.received x])).una = y := huna1
  obtain ⟨hiss1, hnxt1⟩ :=
    TcpLayerTopDataGeneralGoHost.sndState_snoc_rx_iss_nxt inc.agreed (proj (entries inc.log)) x
  have hout1 : outstanding (sndState inc.agreed (proj (entries inc.log) ++ [.received x])) y = true := by
    unfold outstanding at hout0 ⊢
    rw [hiss1, hnxt1, huna1']
    rw [hbaseUna] at hout0
    exact hout0
  have hzw0_eq : zeroWindowRegime inc.agreed (proj (entries inc.log)) =
      (decide (c.send.iss.val < c.send.una.val) && decide (c.send.window = 0#u64)) := by
    by_cases acked : c.send.iss.val < c.send.una.val
    · have hzw :=
        zeroWindowRegime_of_row_snd_sync (lwB := lwB) (lwE := lwE) (l := l) (nm := nm)
          hm.snd_sync hft hntw acked hum
      change zeroWindowRegime inc.agreed (proj (entries inc.log)) = _ at hzw
      simpa only [decide_eq_true acked, Bool.true_and] using hzw
    · unfold zeroWindowRegime
      simp only [hsa0, decide_eq_false acked, Bool.false_and]
  have hzw1_eq : zeroWindowRegime inc.agreed (proj (entries inc.log ++ [Entry.received x m])) =
      (decide (c.send.iss.val < c.send.una.val) && decide (c'.send.window = 0#u64)) := by
    rw [TcpLayerTopHandshakePreEstRxTrace.proj_snoc_rx]
    exact hzw1
  have hentries : entries (procInc inc (Entry.received x m :: rs)).log =
      (entries inc.log ++ [Entry.received x m]) ++ rs := by
    rw [TcpLayerTopDataGeneralGoLog.procInc_entries]; simp
  have hagreed : (procInc inc (Entry.received x m :: rs)).agreed = inc.agreed := rfl
  have hout1' : outstanding (sndState inc.agreed (proj (entries inc.log ++ [Entry.received x m]))) y = true := by
    rwa [TcpLayerTopHandshakePreEstRxTrace.proj_snoc_rx]
  obtain ⟨hstall_rs, hprobe_rs⟩ :=
    retrans_obs_append_quiet inc.agreed (entries inc.log ++ [Entry.received x m]) rs y hrs hout1'
  obtain ⟨_, hstall_rx, _, _, _⟩ :=
    TcpLayerTopDataProcRetransObs.retrans_obs_snoc_received inc.agreed (entries inc.log) x m
  rw [hagreed, hentries, hy']
  by_cases hz : c.send.iss.val < c.send.una.val ∧
      (c.send.window = 0#u64 ∨ c'.send.window = 0#u64)
  · obtain ⟨huna_s, hprobe_s, hr1_s, hos_s⟩ := hzero hz.1 hz.2
    have hzeroNow : (zeroWindowRegime inc.agreed (proj (entries inc.log)) ||
        zeroWindowRegime inc.agreed (proj (entries inc.log ++ [Entry.received x m]))) = true := by
      rw [hzw0_eq, hzw1_eq]
      rcases hz.2 with h0 | h1
      · simp [hz.1, h0]
      · simp [hz.1, h1]
    have hzw : (x.seg.header.flags.ack && x.d.action == .process &&
        (zeroWindowRegime inc.agreed (proj (entries inc.log)) ||
          zeroWindowRegime inc.agreed (proj (entries inc.log ++ [Entry.received x m])))) = true := by
      rw [hack_x, hact_x, hzeroNow]; rfl
    rw [hstall_rs, hprobe_rs, hstall_rx y,
      TcpLayerTopInv.rtoProbeSince_snoc_received_zw inc.agreed (entries inc.log) x m y hzw]
    rw [TcpLayerTopHandshakePreEstRxTrace.proj_snoc_rx] at hzeroNow
    simp only [hout1, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      hack_x, hact_x, beq_self_eq_true, Bool.true_and, hzeroNow, Bool.or_true]
    refine ⟨by rw [huna_s, hxt], fun _ => by rw [hos_s, huna_s], fun _ => by rw [hprobe_s]; simp,
      fun hr1 => by rw [hr1_s] at hr1; cases hr1⟩
  · have hzeroNow : (zeroWindowRegime inc.agreed (proj (entries inc.log)) ||
        zeroWindowRegime inc.agreed (proj (entries inc.log ++ [Entry.received x m]))) = false := by
      rw [hzw0_eq, hzw1_eq]
      by_cases acked : c.send.iss.val < c.send.una.val
      · have noZero : ¬ (c.send.window = 0#u64 ∨ c'.send.window = 0#u64) :=
          fun zero => hz ⟨acked, zero⟩
        simp only [not_or] at noZero
        simp [acked, noZero.1, noZero.2]
      · simp [acked]
    have kept : c'.retrans.una_since = c.retrans.una_since ∧
        c'.retrans.r1_advised = c.retrans.r1_advised ∧
        c'.outstanding_since = c.outstanding_since ∧
        (c'.send.window = 0#u64 →
          rtoProbeSince inc.agreed ((entries inc.log ++ [Entry.received x m]) ++ rs) y =
            (if c'.retrans.probe_since = seq.FAR then none else some c'.retrans.probe_since.val)) := by
      by_cases acked : c.send.iss.val < c.send.una.val
      · have hw0 : c.send.window ≠ 0#u64 := fun zero => hz ⟨acked, Or.inl zero⟩
        have hw1 : c'.send.window ≠ 0#u64 := fun zero => hz ⟨acked, Or.inr zero⟩
        obtain ⟨same, outstanding⟩ := hnz hw0 hw1
        exact ⟨congrArg conn.RetransLimits.una_since same, congrArg conn.RetransLimits.r1_advised same,
          outstanding, fun zero => (hw1 zero).elim⟩
      · obtain ⟨stall, advice, outstanding, probe⟩ := hpreSyn (Nat.le_of_not_gt acked)
        refine ⟨stall, advice, outstanding, fun zero => ?_⟩
        rw [probe zero]
        simp only [↓reduceIte]
        apply TcpLayerTopHandshakeSynSentCrossingSync.rtoProbeSince_none_syn_unacked
        rw [TcpLayerTopDataRfc.proj_append, TcpLayerTopHandshakePreEstRxTrace.proj_snoc_rx,
          TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _
            (TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj hrs)]
        exact hsa1.trans (decide_eq_false acked)
    obtain ⟨stall, advice, outstanding, probe⟩ := kept
    have huna_ne_false : ((sndState inc.agreed (proj (entries inc.log))).una !=
        (sndState inc.agreed (proj (entries inc.log) ++ [.received x])).una) = false := by
      rw [huna1', hbaseUna]; exact bne_self_eq_false _
    have hret0 := hm.retrans_sync hft hfl
    rw [hstall_rs, hstall_rx y]
    rw [TcpLayerTopHandshakePreEstRxTrace.proj_snoc_rx] at hzeroNow
    simp only [hout1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hack_x, hact_x,
      beq_self_eq_true, Bool.true_and, hzeroNow, huna_ne_false, Bool.false_or]
    refine ⟨by rw [stall]; exact hret0.1,
      fun hon => by rw [outstanding, stall]; exact hret0.2.1 (hidle.symm.trans hon),
      probe, fun hr1 hrep' => ?_⟩
    rw [advice] at hr1
    have hrep1 := (TcpLayerTopDataProcSnd.settings_observers_snoc_process_open inc.agreed
      tcpEndpointConfig (entries inc.log) x m hact_x hsyn_x hm.not_ended).2.2.2.2.2.1
    have hrep2 : reportsOn tcpEndpointConfig ((entries inc.log ++ [Entry.received x m]) ++ rs) =
        reportsOn tcpEndpointConfig (entries inc.log ++ [Entry.received x m]) := by
      unfold reportsOn settingsNow
      rw [Settings.read_append]
      apply congrArg Settings.reports
      apply Settings.read_of_noSettings
      intro e he
      rcases hrs e he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
    rw [hrep2, hrep1] at hrep'
    obtain ⟨k, t, hstall, hreach, hget⟩ := hret0.2.2.2 hr1 hrep'
    have hk0 : k < (entries inc.log).length := hstall.elim (·.1) (·.1)
    have hk_lt1 : k < (entries inc.log ++ [Entry.received x m]).length :=
      Nat.lt_trans hk0 (by simp)
    have zw0 := (Bool.or_eq_false_iff.mp hzeroNow).1
    have zw1 := (Bool.or_eq_false_iff.mp hzeroNow).2
    have heo : earliestOutstanding inc.agreed (proj (entries inc.log ++ [Entry.received x m])) =
        earliestOutstanding inc.agreed (proj (entries inc.log)) := by
      rw [TcpLayerTopHandshakePreEstRxTrace.proj_snoc_rx]
      unfold earliestOutstanding
      dsimp only
      rw [hiss1, hnxt1, huna1', hbaseUna]
    have horigin : deferredRtoOrigin inc.agreed (entries inc.log ++ [Entry.received x m]) =
        deferredRtoOrigin inc.agreed (entries inc.log) :=
      TcpLayerTopInv.deferredRtoOrigin_snoc_received_keep _ _ x m heo (by
        rw [TcpLayerTopHandshakePreEstRxTrace.proj_snoc_rx, zw0, zw1]; simp)
    have hstalled : stalledSince inc.agreed (entries inc.log ++ [Entry.received x m]) y =
        stalledSince inc.agreed (entries inc.log) y := by
      rw [hstall_rx y]
      simp only [hout1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hack_x, hact_x,
        beq_self_eq_true, Bool.true_and, hzeroNow, huna_ne_false, Bool.false_or]
    have one := TcpLayerTopRowRecovery.sameR1Stall_snoc_win (e := Entry.received x m)
      (fun _ => by rw [TcpLayerTopHandshakePreEstRxTrace.proj_snoc_rx, huna1', hbaseUna])
      (fun _ => by rw [TcpLayerTopHandshakePreEstRxTrace.proj_snoc_rx]; exact hout1)
      (fun _ _ _ _ _ => by rw [TcpLayerTopHandshakePreEstRxTrace.proj_snoc_rx]; exact ⟨zw0, zw1⟩)
      (fun pos => by
        refine ⟨?_, ?_⟩
        · unfold earliestRtoPosition at pos ⊢
          rw [heo, horigin]; exact pos
        · unfold ordinaryRtoStallSince
          rw [horigin, hstalled])
      hstall
    refine ⟨k, t, ?_, ?_, ?_⟩
    · exact TcpLayerTopTimersTickRtoRmiLog.sameR1Stall_append_stallQuiet inc.agreed _ rs y k
        (fun e he => by
          refine ⟨?_, fun _ _ h => ?_, fun _ _ h => ?_, fun _ _ _ h => ?_⟩
          · exact react_nonTxRx (hrs e he)
          all_goals
            rcases hrs e he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;>
              cases h)
        hout1' one
    · rw [List.take_append_of_le_length (Nat.le_of_lt hk_lt1),
        List.take_append_of_le_length (Nat.le_of_lt hk0)]
      exact hreach
    · rw [List.getElem?_append_left hk_lt1, List.getElem?_append_left hk0]
      exact hget

/-- **Unconditional `Fld.retrans_sync` on `Established` pre-FIN `.accept` same-ACK `.Go` slices**
(both `established_same_quiet` and `established_same_third`, for any reaction entries `rs`,
the optional urgent report among them), through `same_ack_retrans_sync_row`. -/
theorem same_ack_retrans_sync_any {s : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)}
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
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) arv.segment.header.ack = false)
    (harr_x : x.arrival = arv) (hact_x : x.d.action = .process) (hxt : x.t = c.now.val)
    (hrs : ∀ e ∈ rs, ReactEntry e)
    (hkiss : TcpLayerTopDataGeneralGoTakesText.TextIss c := by assumption) :
    Fld.retrans_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c'
      (procInc inc (Entry.received x m :: rs)) := by
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have hwf := hRows.slot_wf at_ c hslot
  have hle := (hwf.connected hft).next_le_edge
  have hedge := (hwf.connected hft).edge_lt_limit
  have hroom := (hwf.connected hft).window_storage
  have hedge' : c.recv.edge.val < seq.LIMIT.val := Nat.lt_of_lt_of_le hedge (Nat.sub_le _ _)
  have hiu : c.send.iss.val < c.send.una.val := by
    have hne := (hRows.syn_una_iss_sync at_ c hslot hft).2
    by_contra hge
    have heq : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by have := env.iss_le_una; omega)
    by_cases hE : c.state = .Established
    · rcases hne heq with h0 | h0 | h0 | h0 <;> rw [hE] at h0 <;> cases h0
    · have hlt := hkiss hE
      rw [heq] at hlt
      exact Nat.lt_irrefl _ hlt
  obtain ⟨t_send, huna_eq, hmax_eq, t_st, t_idle, hiss', hzero_case, hnz_case⟩ :=
    same_ack_retrans_fields (bufLaw laws) (runsLaw laws) env hmatch0 hwf.recv_ring
      hwf.early_runs hroom hle hedge' hseg hrst hsyn hack hgo hrun hest hkf1 hiu hrfin hgeometry
      hfin hverd hbytes hnoadv
  have hft' : HasFourTuple c'.state := by rw [t_st]; trivial
  have hshift := TcpLayerTopDataGeneralEnvTrace.snd_shift_of_slot hR (TcpLayerTopDataGeneralGoTakesText.TakesText.openEnvState hest)
    (by rw [hcs_nm]; simp) hmatch0 hiu env.una_le_max
  have hsnd1 : Fld.snd_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c'
      (procInc inc [Entry.received x m]) :=
    TcpLayerTopDataGeneralGoAckSndRow.go_snd_sync (m := m) (x := x)
      (bufLaw laws) (runsLaw laws) env hmatch0 hest hiu hshift hseg hsyn hack harr_x hact_x
      hgo t_send
  have hiu' : c'.send.iss.val < c'.send.una.val := by rwa [hiss', huna_eq]
  have hum' : c'.send.una.val ≤ c'.send.max.val := by
    rw [huna_eq, hmax_eq]; exact env.una_le_max
  have hss1 := hsnd1 hft' (Nat.lt_of_lt_of_le hiu' hum')
  have hp1 : (procInc inc [Entry.received x m]).proto = inc.proto ++ [.received x] := by
    rw [TcpLayerTopDataGeneralGoProcAlive.proto_procInc inc x m []]; exact List.append_nil _
  have hsa1 : (sndState inc.agreed (inc.proto ++ [.received x])).synAcked = true := by
    have h1 := hss1.2.2.2.1
    rw [hp1, show (procInc inc [Entry.received x m]).agreed = inc.agreed from rfl] at h1
    rw [h1, decide_eq_true hiu']
  have hack_x : x.seg.header.flags.ack = true := by
    show x.arrival.segment.header.flags.ack = true; rw [harr_x]; exact hack
  have hsyn_x : x.seg.header.flags.syn = false := by
    show x.arrival.segment.header.flags.syn = false; rw [harr_x]; exact hsyn
  have nonadvancing : lt32 (sndState inc.agreed inc.proto).una x.seg.header.ack = false := by
    change lt32 (sndState inc.agreed inc.proto).una x.arrival.segment.header.ack = false
    rw [harr_x, env.snd_una]
    exact hnoadv
  have huna1 : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      UInt32.ofNat c.send.una.val := by
    rw [TcpLayerTopDataGeneralGo.sndState_una_snoc_rx_at_una inc.agreed inc.proto x nonadvancing,
      env.snd_una]
  have hzw1 : zeroWindowRegime inc.agreed (inc.proto ++ [.received x]) =
      decide (c'.send.window = 0#u64) := by
    have hadz := adoptedZero_of_snd_sync (l1 := l') (nm' := slotRecordId at_ c')
      (inc := inc) (x := x) (m := m) hsnd1 hft'
        (by rw [t_st]; rcases hest with e | e | e <;> rw [e] <;> intro h <;> cases h) hiu' hum'
    unfold zeroWindowRegime
    rw [hsa1, Bool.true_and]
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact hadz
  exact same_ack_retrans_sync_row hmatch0 hft (by rcases hest with e | e | e <;> rw [e] <;> intro h <;> cases h) env.iss_le_una
    env.una_le_max env.flight_le huna_eq hmax_eq t_idle
    (hsa1.trans (decide_eq_true hiu).symm) huna1
    (by simpa only [decide_eq_true hiu, Bool.true_and] using hzw1)
    hack_x hsyn_x hact_x hxt hrs
    (fun _ => hzero_case) hnz_case (fun early => (Nat.not_le_of_gt hiu early).elim)

/-- `same_ack_retrans_sync_any` on the row a CLOSE in SYN-RECEIVED left (SND.UNA = ISS, RFC 9293
section 3.10.4): the log stays unestablished (`una_iss_not_established`,
`established_snoc_rx_noadv`), so the stall clock reads the same-ACK walk's pre-SYN clause
(`same_ack_retrans_walk`) through `same_ack_retrans_sync_row`. -/
theorem same_ack_retrans_sync_iss {s : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)}
    {l l' : List (CallsEv Msg)} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs0 : ReceiveState}
    {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {x : Rx} {m : RecvMore} {rs : List (Entry Msg)}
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
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) arv.segment.header.ack = false)
    (harr_x : x.arrival = arv) (hact_x : x.d.action = .process) (hxt : x.t = c.now.val)
    (hrs : ∀ e ∈ rs, ReactEntry e)
    (hui : c.send.una = c.send.iss) :
    Fld.retrans_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c'
      (procInc inc (Entry.received x m :: rs)) := by
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have huiv : c.send.una.val = c.send.iss.val := congrArg UScalar.val hui
  have hwf := hRows.slot_wf at_ c hslot
  have hle := (hwf.connected hft).next_le_edge
  have hedge := (hwf.connected hft).edge_lt_limit
  have hroom := (hwf.connected hft).window_storage
  have hedge' : c.recv.edge.val < seq.LIMIT.val := Nat.lt_of_lt_of_le hedge (Nat.sub_le _ _)
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  obtain ⟨_, hlift, unadvanced, _⟩ :=
    TcpLayerTopDataGeneralGoReact.same_ack_lift (bufLaw laws) (runsLaw laws) env hseg hnoadv
  obtain ⟨-, hwalk_nz, hwalk_pre⟩ :=
    same_ack_retrans_walk (runsLaw laws) env.sacked hlim
      (TcpLayerTopDataGeneralGoTakesText.TakesText.openEnvState hest) hgo hlift unadvanced
  obtain ⟨-, -, -, -, t_send, -, -, -, -, t_retrans, t_os, -, t_idle, -⟩ :=
    TcpLayerTopDataGeneralGoAdvTail.go_tail_keep (bufLaw laws) (runsLaw laws) env hmatch0 hwf.recv_ring
      hwf.early_runs hroom hle hedge' hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry
      hfin hverd hbytes
  let x0 := openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c) [] none
  obtain ⟨-, sameUna, sameMax, -⟩ :=
    same_ack_ecn_row (x := x0) (bufLaw laws) (runsLaw laws) env hmatch0 hwf.recv_ring
      hwf.early_runs hroom hle hedge' hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry
      hfin hverd hbytes hnoadv
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', -, hout, hin2, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sack_len env.state env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn; cases (hout (by omega)).1
  have a_idle : c2.idle = c.idle :=
    TcpLayerTopCloseArriveAckSyncSpec.AckInRange.idle_eq _ _ _ _ (hin2 hrange)
  have hack_x : x.seg.header.flags.ack = true := by
    show x.arrival.segment.header.flags.ack = true; rw [harr_x]; exact hack
  have hsyn_x : x.seg.header.flags.syn = false := by
    show x.arrival.segment.header.flags.syn = false; rw [harr_x]; exact hsyn
  have nonadvancing : lt32 (sndState inc.agreed inc.proto).una x.seg.header.ack = false := by
    change lt32 (sndState inc.agreed inc.proto).una x.arrival.segment.header.ack = false
    rw [harr_x, env.snd_una]
    exact hnoadv
  have huna1 : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      UInt32.ofNat c.send.una.val := by
    rw [TcpLayerTopDataGeneralGo.sndState_una_snoc_rx_at_una inc.agreed inc.proto x nonadvancing,
      env.snd_una]
  -- the log stays unestablished, with the peer's SYN taken: our SYN is unacknowledged
  have hunest : established inc.agreed (inc.proto ++ [.received x]) = false := by
    rw [TcpLayerTopDataProcRetransObs.established_snoc_rx_noadv _ _ x hsyn_x nonadvancing]
    exact TcpLayerTopDataGeneralGoHost.una_iss_not_established hmatch0 env hft hui
  have hsa1 : (sndState inc.agreed (inc.proto ++ [.received x])).synAcked = false := by
    unfold established at hunest
    rw [TcpLayerTopDataGeneralGoSameAckFields.peerSyn_snoc_nonsyn _ _ hsyn_x, env.peer_syn,
      Bool.true_and] at hunest
    exact hunest
  have hnotAcked : ¬ c.send.iss.val < c.send.una.val := by omega
  exact same_ack_retrans_sync_row hmatch0 hft
    (by rcases hest with e | e | e <;> rw [e] <;> intro h <;> cases h) env.iss_le_una
    env.una_le_max env.flight_le sameUna sameMax (t_idle.trans a_idle)
    (by rw [hsa1, decide_eq_false hnotAcked]) huna1
    (by unfold zeroWindowRegime; rw [hsa1, decide_eq_false hnotAcked]; rfl)
    hack_x hsyn_x hact_x hxt hrs (fun h => absurd h hnotAcked)
    (fun h0 h1 => by
      rw [t_retrans, t_os]
      exact hwalk_nz h0 (by rwa [t_send] at h1))
    (fun pre => by
      rw [t_retrans, t_os, t_send]
      exact hwalk_pre pre)

#print axioms same_ack_retrans_sync_iss

/-- The third duplicate ACK reads the timer bounds from the receive and reaction, for
the log with the receive's optional urgent report `u` before `lossSuffix` (`u = none`
when the segment has no URG). -/
theorem est_same_ack_third_procOut_from_row {s s' : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {traceNet : Network}
    {tolPpm : Nat}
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
    (hce_back : arv.ce = true → rxVerd c arv.segment = .accept → c.agreed.ecn = .On → ce = true)
    (hnet : network inc.pair = some net)
    (hloc : m.localAddress = inc.pair.localSocket.address)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hrr_none : arv.returnRoute = none)
    (hingress : Lookup.discardsIngress arv = false)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true) (hfin0 : arv.segment.header.flags.fin = false)
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg)
    (history : TcpLayerArrive.KeptFin c →
      ValidTraceUntimed cfgOf secret traceNet tolPpm inc.agreed inc.proto)
    (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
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
    (hkiss : TcpLayerTopDataGeneralGoTakesText.TextIss c := by assumption)
    :
    let x := openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c)
      (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
        (keptPeerFin c').toList) none
    let rs := lossSuffix c c' c.now.val (ecnOn c)
    ∃ u : Option Nat, (arv.segment.header.flags.urg = false → u = none) ∧
      ProcOut mem laws config key s' cs l
        ((tcpHostForm config.receive_bytes key).clock l now)
        at_ c c' init inc x m
        ((match u with
          | none => []
          | some n => [.queueReport (slotRecordId at_ c) x.t (.urgent n)] : List (CallsEv Msg)) ++
          rs.map (reactCall (slotRecordId at_ c)))
        (procInc inc (Entry.received x m :: (optEntry u (fun n => Entry.report x.t (.urgent n)) ++ rs)))
        u ∧
      RttSpec.Precision.ContainsEstimate (RttProofs.tcp c'.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto
          (procInc inc (Entry.received x m ::
            (optEntry u (fun n => Entry.report x.t (.urgent n)) ++ rs))).agreed
          (entries (procInc inc (Entry.received x m ::
            (optEntry u (fun n => Entry.report x.t (.urgent n)) ++ rs))).log)).estimate := by
  have hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment :=
    TcpLayerTopDataGeneralGoTakesText.FinUntaken.of_false hfin0
  intro x rs
  obtain ⟨hrecv0, hrep0⟩ := takeSeg_spec hdec
  rw [← harv] at hrecv0 hrep0
  obtain ⟨hseg, hbytes, hdata, -⟩ := segRel_of_take hdec hsg hrecv0 hrep0
  have hdisc0 : (discardsSyn arv ||
      (arv.segment.header.flags.syn && (TcpSegmentRfc.netOf netR).localGroup)) = false := by
    rw [hsyn] at hdisc ⊢; simpa using hdisc
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, sameIss,
      sameUna, sameMax, -, -, -, -, -, -, -, t_est'⟩ :=
    TcpLayerTopDataGeneralGoHost.go_slice_tail_owes (config := config) (key := key)
      hRows hslot hmatch0 env hrecv0 hseg hdisc0 hce hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry history
      hfin hverd (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak) hce_back hbytes hdata none (fun _ _ hs => nomatch hs)
  have t_est := t_est' hkiss
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have hrb := open_go_records_bundle (now := now) (bts := tcpOcts bytes.val) (arv := arv)
    (m := m) (sg := sg) hrel hR hRows hslot (Or.inl (by rcases hest with e | e | e <;> simp [IsOpenDataState, e])) hcs_nm hmatch0 hrec
    hnet hsyn
  have timerWf := hRows.slot_wf at_ c hslot
  have recvLe := (timerWf.connected hft).next_le_edge
  have recvLimit := (timerWf.connected hft).edge_lt_limit
  have recvRoom := (timerWf.connected hft).window_storage
  have oldSynAcked : c.send.iss.val < c.send.una.val := by
    have states := (hRows.syn_una_iss_sync at_ c hslot hft).2
    by_contra notPast
    have same : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by have := env.iss_le_una; omega)
    by_cases hE : c.state = .Established
    · rcases states same with h0 | h0 | h0 | h0 <;> rw [hE] at h0 <;> cases h0
    · have hlt := hkiss hE
      rw [same] at hlt
      exact Nat.lt_irrefl _ hlt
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
      env hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe (by omega) hseg hrst hsyn hack
      hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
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
      net (bufLaw laws) (runsLaw laws) env hmatch0 hest hkf1 oldSynAcked hrfin
      timerWf.early_runs hgo hseg rfl (acceptOrZeroWindow_verd hverd) hack hsyn hfin0 hak hthird.1 hthird.2.1
      hthird.2.2 htime (ecnOn c) optUrg hnewreno hlimited (hsmssCap q0)
  have timer := TcpLayerTopDataGeneralGoSameAck.same_ack_retransmit
    (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe
    (by omega) hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes sameUna
  have hunack := TcpLayerTopDataGeneralGoSameAck.go_slice_unack
    (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe
    (by omega) hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
  have hrtimer1 : Fld.retrans_timer_ge_lastSend.holds (bufLaw laws) (runsLaw laws)
      (l ++ [procEv (slotRecordId at_ c) inc.pair x m]) (slotRecordId at_ c') c'
      (procInc inc [Entry.received x m]) :=
    TcpLayerTopDataGeneralGoSameAck.same_ack_retrans_timer_ge_lastSend hmatch0 hft
      (TcpLayerTopDataGeneralGoLog.procInc_entries inc _) rfl sameUna sameMax timer
      (same_ack_rtimer_armed_of_finite hrel hR hcs_nm hmatch0 env hnow hest oldSynAcked)
      (synRtoReinit_false_of_established _ (show established inc.agreed inc.proto = true by
        unfold established
        rw [env.peer_syn, (hmatch0.snd_sync hft (Nat.lt_of_lt_of_le oldSynAcked env.una_le_max)).2.2.2.1,
          decide_eq_true oldSynAcked]
        rfl))
  have hallow1 : Fld.ack_allowance_sync.holds (bufLaw laws) (runsLaw laws)
      (l ++ [procEv (slotRecordId at_ c) inc.pair x m]) (slotRecordId at_ c') c'
      (procInc inc [Entry.received x m]) :=
    TcpLayerTopDataGeneralGoSameAck.same_ack_ack_allowance_sync (x := x) hmatch0 hft
      (by rcases hest with e | e | e <;> rw [e] <;> intro h0 <;> cases h0)
      (by rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc]; simp [proj]) rfl rfl hunack
  have hest1 : established (procInc inc [Entry.received x m]).agreed
      (procInc inc [Entry.received x m]).proto = true := by
    show established inc.agreed _ = true
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc,
      show proj ([] : List (Entry Msg)) = [] from rfl, List.append_nil]
    exact t_est
  have hbudget : c'.send_cold.ep_seg_budget.val ≤
      max (outstandingSegments inc.agreed (entries inc.log ++ [Entry.received x m]) / 2) 1 := by
    refine third_budget_of_gt_one (fun hgt => ?_)
    obtain ⟨hpos, hb⟩ := (TcpLayerTopDataGeneralGoSameAckCong.same_ack_third_budget (x := x)
      (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe
      (by omega) hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin0 hverd hbytes hak oldSynAcked hthird).2 hgt
    have hissSome : (sndState inc.agreed (proj (entries inc.log))).iss.isSome = true := by
      change (sndState inc.agreed inc.proto).iss.isSome = true
      simp only [(TcpLayerTopDataGeneralGoAckSeq.snd_una_nxt hmatch0 hft
        (Nat.lt_of_lt_of_le oldSynAcked env.una_le_max)).1, Option.isSome_some]
    have hcov := flight_le_outstandingSegments (tr := entries inc.log) (u := c.send.una)
      hrec.1.flight_cover hft ⟨[], (List.append_nil _).symm⟩ hissSome env.snd_una
      env.snd_nxt le_rfl (by have := env.flight_le; omega) env.iss_le_una
    rw [outstandingSegments_snoc_received_at_una inc.agreed (entries inc.log) x m
      (hak.trans env.snd_una.symm)]
    exact Nat.le_trans hb (TcpProtoSpec.recovery_budget_le_of_segment_coverage hpos hcov)
  obtain ⟨u, hu, hout, hcont⟩ := est_same_ack_procOut_react (s' := s') (hreads := hrec.2.1)
    (hloss := fun _ _ h => by
      rw [sameUna]
      exact TcpLayerTopDataGeneralGoReact.lossSuffix_loss_una c c' _ _ h)
    (hsettle := fun _ _ _ => ⟨Entry.lossDetected c.now.val (UInt32.ofNat c.send.una.val),
      by show Entry.lossDetected _ _ ∈ TcpLayerTopDataGeneralGoReact.lossSuffix c c' c.now.val (ecnOn c)
         simp [TcpLayerTopDataGeneralGoReact.lossSuffix], Or.inr ⟨_, _, rfl⟩⟩) (contained := hrec.1.rto_est_sync) (x := x) (rs := rs)
    hrel hR hRows hNB hDue hslot hcs_nm hmatch0 env hnow hrecv hdec hsg harv hdisc hce hce_back
    hnet hloc hdst hsrc hret hingress hrst hsyn hack hfin hest hkf1 hrfin hgeometry
    history hverd (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak) hgo
    hrun hrb.old_deadlines (lossSuffix_quiet c c' c.now.val (ecnOn c))
    (fun e he => ((TcpLayerTopDataGeneralGoReact.lossSuffix_reaction c c' c.now.val (ecnOn c)) e he).2)
    hstep rfl hclk hnow'
    (fun u _ => by
      -- the open fields for the log with the optional urgent report `u`
      generalize hesdef : optEntry u (fun n => Entry.report x.t (.urgent n)) ++ rs = es
      generalize ((match (generalizing := false) u with
          | none => []
          | some n => [.queueReport (slotRecordId at_ c) x.t (.urgent n)] : List (CallsEv Msg)) ++
          rs.map (reactCall (slotRecordId at_ c))) = rest
      have hesQ : ∀ e ∈ es, QuietEntry e := by
        rw [← hesdef]
        exact urgent_quiet_entries x.t u rs (lossSuffix_quiet c c' c.now.val (ecnOn c))
      have hkept := react_kept (slotRecordId at_ c') (l ++ [procEv (slotRecordId at_ c) inc.pair x m])
        (procInc inc [Entry.received x m]) rest es hesQ
      have hsplit : procInc inc (Entry.received x m :: es) =
          TcpLayerTopFrame.Inc.appendOwn (procInc inc [Entry.received x m]) (es.map Ev.entry) :=
        procInc_cons_split inc _ _
      have hl1 : l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest =
          (l ++ [procEv (slotRecordId at_ c) inc.pair x m]) ++ rest := by simp
      have hrtimer : Fld.retrans_timer_ge_lastSend.holds (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
          (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: es)) := by
        rw [hsplit, hl1]
        exact react_frame .retrans_timer_ge_lastSend (by decide)
          (fun o ho => hkept o (by simp only [Fld.logReads, List.mem_singleton] at ho; subst ho; decide))
          hrtimer1
      have hallow : Fld.ack_allowance_sync.holds (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
          (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: es)) := by
        rw [hsplit, hl1]
        exact react_frame .ack_allowance_sync (by decide)
          (fun o ho => hkept o (by
            simp only [Fld.logReads, List.mem_cons, List.mem_nil_iff, or_false] at ho
            rcases ho with rfl | rfl <;> decide))
          hallow1
      have hcong : Fld.cong_sync.holds (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
          (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: es)) := by
        rw [← hesdef]
        exact TcpLayerTopDataGeneralGoSameAckCong.same_ack_cong_sync_slice_third (u := u)
          (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe
          (by omega) hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin0 hverd hbytes oldSynAcked rfl
          hak hthird (ecnOn c) hbudget
      have hkarn : Fld.karn_sync.holds (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
          (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: es)) := by
        rw [← hesdef]
        show Fld.karn_sync.holds _ _ _ _ _ (procInc inc (Entry.received x m ::
          (optEntry u (fun n => Entry.report x.t (.urgent n)) ++ lossSuffix c c' c.now.val (ecnOn c))))
        rw [← hc2]
        exact TcpLayerTopDataGeneralGoReact.same_ack_karn_third (optUrg := u) (reduced := ecnOn c)
          (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe
          (by omega) hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin0 hverd hbytes hak oldSynAcked
          hthird.1 hthird.2.1 hthird.2.2
      have hecn : Fld.ecn_sync.holds (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
          (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: es)) := by
        rw [← hesdef]
        exact TcpLayerTopDataGeneralGoSameAckFields.same_ack_ecn_sync_loss (hsfin := hrec.2.1.fin_past_iss (TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest)) (u := u) (bufLaw laws)
          (runsLaw laws) env hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe (by omega) hseg
          hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes hak oldSynAcked rfl rfl rfl t_est
          hrb.ecn_off_quiet (Or.inl ⟨hthird.1, hthird.2.1, hthird.2.2, oldSynAcked,
        (by rw [TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_fin sg.flags)
          (by rw [← hseg.flags]; exact hfin0)]; rfl)⟩)
      have howed : Fld.owed_sync.holds (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
          (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: es)) :=
        TcpLayerTopDataGeneralGoSameAckFields.same_ack_owed_sync_slice (bufLaw laws) (runsLaw laws)
          env hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe (by omega) hseg hrst hsyn hack
          hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak) rfl rfl rfl
          (fun e he => quietEntry_react (hesQ e he))
      have halive : Fld.alive_sync.holds (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
          (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: es)) :=
        est_proc_alive_sync (x := x) (m := m) (es := es) hR hRows hslot hcs_nm hmatch0
          hrec.2.1 env hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
          rfl rfl rfl (fun e he => quietEntry_react (hesQ e he))
      have hretrans : Fld.retrans_sync.holds (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
          (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: es)) :=
        same_ack_retrans_sync_any (hkiss := hkiss) (x := x) (m := m) (rs := es) hR hRows hslot hcs_nm hmatch0
          env hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak) rfl rfl rfl
          (fun e he => quietEntry_react (hesQ e he))
      have hcubic : Fld.cubic_sync.holds (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
                (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: es)) := by
          have fast := (TcpLayerTopDataGeneralGoSameAckCong.same_ack_third_budget (x := x)
            (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring timerWf.early_runs
            recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin0
            hverd hbytes hak oldSynAcked hthird).1
          exact TcpLayerTopDataGeneralGoSameAckFields.same_ack_cubic_sync_loss (x := x)
            env hmatch0 (TcpLayerTopDataGeneralGoTakesText.TakesText.openEnvState hest) oldSynAcked hseg (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak) hgo view.2.2.2.2.2.1 fast
      have haor : Fld.ack_owed_read.holds (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
          (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: es)) := by
        rw [hsplit, hl1]
        exact react_frame .ack_owed_read (by decide)
          (fun o ho => hkept o (by
            simp only [Fld.logReads, List.mem_cons, List.mem_nil_iff, or_false] at ho
            rcases ho with rfl | rfl | rfl <;> decide))
          (TcpLayerTopFrame.ackOwedRead_of_received (p := inc.proto) (x := x) (by rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc]; simp [proj]))
      have hsc : Fld.stream_closed.holds (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
          (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: es)) := by
        show StreamClosed (network inc.pair) inc.agreed
          (entries (procInc inc (Entry.received x m :: es)).log)
        rw [procInc_entries, ← hesdef]
        have hne : c.state ≠ .TimeWait := fun h => by rcases hest with e | e | e <;> rw [e] at h <;> cases h
        by_cases hcut : eceCut c sg
        · exact TcpLayerTopStreamClosedRxCut.sc_same_ack_cut env hmatch0 hft hne hestL hseg
            (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak) hgo view.2.2.2.2.1 hcut u
        · exact TcpLayerTopStreamClosedRx.sc_rx_lossSuffix hmatch0 hft hne rfl u
            (TcpLayerTopStreamClosedRx.rxClosed_noCut hmatch0 hft hestL rfl rfl rfl hseg oldSynAcked
              hcut rfl _)
      exact open_fields (hsc := hsc) haor hcong hecn howed halive hallow hretrans hkarn hrtimer hcubic (by
        intro _ hu _ _ _ _
        exfalso
        have h1 := congrArg UScalar.val hu
        have h2 := congrArg UScalar.val sameUna
        have h3 := congrArg UScalar.val sameIss
        omega))
  exact ⟨u, hu, hout, hcont hrb.w_rtt_contained⟩

/-- **`ProcOut` of an ESTABLISHED advancing ACK**, for any reactions of the receive: the burst
after the arrival carries `optCong` and `cwndReduced` when `emit`, then the further reactions
`rs` (`goStep_adv`). The fields that read those reactions (`cong_sync`, `ecn_sync`,
`cubic_sync`) are premises (`hfields`), given SND.UNA and the established log after the receive
and the processed `rto_sync`; `est_adv_procOut_no_cut` (no SACK entry, no ECN-Echo cut), the cut
(`TcpLayerTopDataArriveOtherGoEceCut`) and the SACK entry (`TcpLayerTopDataArriveOtherGoEntry`)
supply them. -/
theorem est_adv_procOut_gen {s s' : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {ack : U64} {tv : U32}
    {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {traceNet : Network}
    {tolPpm : Nat}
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
    (hce_back : arv.ce = true → rxVerd c arv.segment = .accept → c.agreed.ecn = .On → ce = true)
    (hnet : network inc.pair = some net)
    (hloc : m.localAddress = inc.pair.localSocket.address)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hingress : Lookup.discardsIngress arv = false)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true) (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment)
    (hest : TcpLayerTopDataGeneralGoTakesText.AdvKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg)
    (history : TcpLayerArrive.KeptFin c →
      ValidTraceUntimed cfgOf secret traceNet tolPpm inc.agreed inc.proto)
    (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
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
    (hclk : s.clock.val ≤ s'.clock.val) (hnow' : c.now.val ≤ s'.clock.val)
    (optCong : Option CongestionVars) (emit : Bool) (rs : List (Entry Msg))
    (hreact : ∀ q (optUrg : Option Nat),
      AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
        (openRx c c.now.val bts arv .process (ce && ecnOn c) q (sampOf c sg.stamps ack tv))
        m (rttOf c sg.stamps ack tv) optUrg optCong emit)
    (hrs : ∀ e ∈ rs, Reaction e ∧ e.time = c.now.val) (hrs_rtt : ∀ e ∈ rs, e.isRtt = false)
    (hloss : ∀ t y, Entry.lossDetected t y ∈ rs → y = UInt32.ofNat c'.send.una.val)
    (hstep : ∀ q (optUrg : Option Nat),
      ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
        (entries inc.log ++
          Entry.received (openRx c c.now.val bts arv .process (ce && ecnOn c) q
            (sampOf c sg.stamps ack tv)) m ::
          burstEs c.now.val (rttOf c sg.stamps ack tv) optUrg optCong emit)
        rs)
    -- the fields whose proof depends on the reactions: `cong_sync`, `ecn_sync` and `cubic_sync`,
    -- given SND.UNA and the established log after the receive and the processed `rto_sync`
    (hfields : ∀ q (optUrg : Option Nat),
      (sndState inc.agreed (inc.proto ++ [.received (openRx c c.now.val bts arv .process
          (ce && ecnOn c) q (sampOf c sg.stamps ack tv))])).una = UInt32.ofNat ack.val →
      established inc.agreed (inc.proto ++ [.received (openRx c c.now.val bts arv .process
          (ce && ecnOn c) q (sampOf c sg.stamps ack tv))]) = true →
      Fld.rto_sync.holds (bufLaw laws) (runsLaw laws)
        (l ++ procEv (slotRecordId at_ c) inc.pair (openRx c c.now.val bts arv .process
          (ce && ecnOn c) q (sampOf c sg.stamps ack tv)) m ::
          advRest (slotRecordId at_ c) c.now.val (rttOf c sg.stamps ack tv) optUrg optCong emit rs)
        (slotRecordId at_ c') c'
        (procInc inc (Entry.received (openRx c c.now.val bts arv .process (ce && ecnOn c) q
          (sampOf c sg.stamps ack tv)) m ::
          (burstEs c.now.val (rttOf c sg.stamps ack tv) optUrg optCong emit ++ rs))) →
      Fld.cong_sync.holds (bufLaw laws) (runsLaw laws)
        (l ++ procEv (slotRecordId at_ c) inc.pair (openRx c c.now.val bts arv .process
          (ce && ecnOn c) q (sampOf c sg.stamps ack tv)) m ::
          advRest (slotRecordId at_ c) c.now.val (rttOf c sg.stamps ack tv) optUrg optCong emit rs)
        (slotRecordId at_ c') c'
        (procInc inc (Entry.received (openRx c c.now.val bts arv .process (ce && ecnOn c) q
          (sampOf c sg.stamps ack tv)) m ::
          (burstEs c.now.val (rttOf c sg.stamps ack tv) optUrg optCong emit ++ rs))) ∧
      Fld.ecn_sync.holds (bufLaw laws) (runsLaw laws)
        (l ++ procEv (slotRecordId at_ c) inc.pair (openRx c c.now.val bts arv .process
          (ce && ecnOn c) q (sampOf c sg.stamps ack tv)) m ::
          advRest (slotRecordId at_ c) c.now.val (rttOf c sg.stamps ack tv) optUrg optCong emit rs)
        (slotRecordId at_ c') c'
        (procInc inc (Entry.received (openRx c c.now.val bts arv .process (ce && ecnOn c) q
          (sampOf c sg.stamps ack tv)) m ::
          (burstEs c.now.val (rttOf c sg.stamps ack tv) optUrg optCong emit ++ rs))) ∧
      Fld.cubic_sync.holds (bufLaw laws) (runsLaw laws)
        (l ++ procEv (slotRecordId at_ c) inc.pair (openRx c c.now.val bts arv .process
          (ce && ecnOn c) q (sampOf c sg.stamps ack tv)) m ::
          advRest (slotRecordId at_ c) c.now.val (rttOf c sg.stamps ack tv) optUrg optCong emit rs)
        (slotRecordId at_ c') c'
        (procInc inc (Entry.received (openRx c c.now.val bts arv .process (ce && ecnOn c) q
          (sampOf c sg.stamps ack tv)) m ::
          (burstEs c.now.val (rttOf c sg.stamps ack tv) optUrg optCong emit ++ rs))))
    -- `StreamClosed` after the receive and its reactions (the arrival's own closures and the
    -- records' `cwndCong`), which reads the reactions
    (hsc_of : ∀ q (optUrg : Option Nat),
      StreamClosed (network inc.pair) inc.agreed (entries inc.log ++
        Entry.received (openRx c c.now.val bts arv .process (ce && ecnOn c) q
          (sampOf c sg.stamps ack tv)) m ::
        (burstEs c.now.val (rttOf c sg.stamps ack tv) optUrg optCong emit ++ rs)))
    -- at SND.UNA = ISS (`IssAdv`), what the ACK of our SYN reads off the log it establishes:
    -- the RFC 3168 hold and the Karn coverage of the run, and per receive the processed row's
    -- `IssAdvRow`, SND.UNA after the receive and `alive_sync`
    (hissGen : TcpLayerTopDataGeneralGoTakesText.IssAdv c sg →
      (ack = c.send.max → c.ecn.timer_hold = true →
        c2.timers.retransmit = c.timers.retransmit → c2.timers.retransmit ≠ seq.FAR →
        ∃ t_arm, t_arm ≤ c.now.val ∧
          min (t_arm + max 1000 c2.rtt.rto.val) seq.FAR.val ≤ c2.timers.retransmit.val) ∧
      (c'.agreed.stamps = .Off → c'.karn.active = false → c.karn.active = true →
        c.karn.seq.val ≤ ack.val) ∧
      ∀ q (optUrg : Option Nat),
        TcpLayerTopDataGeneralGoAdvRow.IssAdvRow (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair (openRx c c.now.val bts arv .process (ce && ecnOn c) q (sampOf c sg.stamps ack tv)) m ::
            advRest (slotRecordId at_ c) c.now.val (rttOf c sg.stamps ack tv) optUrg optCong emit rs)
          (slotRecordId at_ c') c c' inc
          (procInc inc (Entry.received (openRx c c.now.val bts arv .process (ce && ecnOn c) q (sampOf c sg.stamps ack tv)) m ::
            (burstEs c.now.val (rttOf c sg.stamps ack tv) optUrg optCong emit ++ rs)))
          (openRx c c.now.val bts arv .process (ce && ecnOn c) q (sampOf c sg.stamps ack tv)) ∧
        (sndState inc.agreed (inc.proto ++ [.received (openRx c c.now.val bts arv .process (ce && ecnOn c) q (sampOf c sg.stamps ack tv))])).una = UInt32.ofNat ack.val ∧
        Fld.alive_sync.holds (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair (openRx c c.now.val bts arv .process (ce && ecnOn c) q (sampOf c sg.stamps ack tv)) m ::
            advRest (slotRecordId at_ c) c.now.val (rttOf c sg.stamps ack tv) optUrg optCong emit rs)
          (slotRecordId at_ c') c'
          (procInc inc (Entry.received (openRx c c.now.val bts arv .process (ce && ecnOn c) q (sampOf c sg.stamps ack tv)) m ::
            (burstEs c.now.val (rttOf c sg.stamps ack tv) optUrg optCong emit ++ rs)))) :
    ∃ (c5 c6 : conn.Conn Bf Rn),
      let q := boardSeqs (boardOf ((runsLaw laws).view c6.early.rows) c6.early.len) ++
        (keptPeerFin c6).toList
      let samp := sampOf c sg.stamps ack tv
      let optRtt := rttOf c sg.stamps ack tv
      let optUrg := TcpLayerTopDataGeneralGoTextUrg.urgentReport c5 c6 sg
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c) q samp
      let es := burstEs x.t optRtt optUrg optCong emit ++ rs
      let rest := advRest (slotRecordId at_ c) x.t optRtt optUrg optCong emit rs
      let inc' := procInc inc (Entry.received x m :: es)
      ProcOut mem laws config key s' cs l
        ((tcpHostForm config.receive_bytes key).clock l now)
        at_ c c' init inc x m rest inc' optUrg ∧
      RttSpec.Precision.ContainsEstimate (RttProofs.tcp c'.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto inc'.agreed (entries inc'.log)).estimate := by
  have hft : HasFourTuple c.state := hest.hasFourTuple
  have hwf := hRows.slot_wf at_ c hslot
  have hun_nx := (hwf.connected hft).una_le_next
  have hle := (hwf.connected hft).next_le_edge
  have hedge := (hwf.connected hft).edge_lt_limit
  have hroom := (hwf.connected hft).window_storage
  have hedge' : c.recv.edge.val < seq.LIMIT.val := Nat.lt_of_lt_of_le hedge (Nat.sub_le _ _)
  have hiu_of : ¬ TcpLayerTopDataGeneralGoTakesText.IssAdv c sg → c.send.iss.val < c.send.una.val := by
    intro hia
    have hkiss := hest.textIss_of hia
    have hne := (hRows.syn_una_iss_sync at_ c hslot hft).2
    by_contra hge
    have heq : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by have := env.iss_le_una; omega)
    exact (hkiss.not_una_iss (fun he => by rcases hne heq with h0 | h0 | h0 | h0 <;> rw [he] at h0 <;> cases h0) heq).elim
  obtain ⟨hseg, hbytes, hdata, -⟩ :=
    segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep
  obtain ⟨ack', hlift', hlo, hhi⟩ := open_go_ack_lift env hgo
  rw [hlift] at hlift'
  obtain rfl := TcpLayerArrive.ok_inj hlift'
  obtain ⟨hsamp, _⟩ := open_rtt_inputs (config := config) (key := key)
    hRows hslot hmatch0 env hseg hrst hsyn hack hnet hdst hsrc hgo hlift htv
  have hrb := open_go_records_bundle (now := now) (bts := bts) (arv := arv) (m := m) (sg := sg)
    hrel hR hRows hslot (Or.inl (by rcases hest.1 with he | he <;> simp [IsOpenDataState, he])) hcs_nm hmatch0 hrec hnet hsyn
  have hmem : inc ∈ cs (slotRecordId at_ c) := by
    rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair arv (.tcb inc.pair) :=
    ⟨hingress, rfl, (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff hR hRows inc.pair).mpr
      ⟨at_, c, hslot, hft, hmatch0.pair_eq hft⟩⟩
  have hlocal : m.localAddress = net.localAddress :=
    hloc.trans (TcpLayerTopRecoverable.network_localAddress hnet).symm
  let samp := sampOf c sg.stamps ack tv
  let optRtt := rttOf c sg.stamps ack tv
  have hhold : ack = c.send.max → c.ecn.timer_hold = true →
      c2.timers.retransmit = c.timers.retransmit → c2.timers.retransmit ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ c.now.val ∧
        min (t_arm + max 1000 c2.rtt.rto.val) seq.FAR.val ≤ c2.timers.retransmit.val := by
    by_cases hia : TcpLayerTopDataGeneralGoTakesText.IssAdv c sg
    · exact (hissGen hia).1
    exact est_adv_rto_hold hRows hNB hslot hmatch0 env hseg hrst hsyn hack hgo hrun
      hest hrfin hgeometry hfin hverd hbytes (hiu_of hia) hlift hadv ⟨hlo, hhi⟩
  have hkarn : c'.agreed.stamps = .Off → c'.karn.active = false → c.karn.active = true →
      c.karn.seq.val ≤ ack.val := by
    by_cases hia : TcpLayerTopDataGeneralGoTakesText.IssAdv c sg
    · exact (hissGen hia).2.1
    exact est_adv_karn_covered env hmatch0 hwf.recv_ring hwf.early_runs hroom hle hedge'
      hseg hrst hsyn hack hgo hrun hest hrfin hgeometry hfin hverd hbytes (hiu_of hia) hlift hadv hhi
  obtain ⟨c5, c6, _, _, hearly, -, hstep_adv⟩ :=
    TcpLayerTopDataGeneralGoAdvReact.goStep_adv (s' := s')
      hrel hR hRows hNB hDue hslot hcs_nm hmatch0 env hnow hrecv hdec hsg hbts hrep hdisc hce
      hrst hsyn hack hgo hrun hest hrfin hgeometry history hfin hverd hlift hadv hce_back hnet m
      hlocal hret samp (fun q sample hs => hsamp bts (ce && ecnOn c) q sample hs)
      (fun q => connectionPortsOk_snoc_rx hR hmatch0.in_names hmem ⟨hdst, hsrc⟩)
      ⟨hdst, hsrc, hloc⟩ hdispatch hrb.old_deadlines optRtt optCong emit hreact rs hrs hstep hhold
      hkarn (w_rtt_native_of hadv htv) hrs_rtt hrb.w_rtt_contained hclk hnow' hrec.2.1.shift_off hloss
  refine ⟨c5, c6, ?_⟩
  obtain ⟨_, hfinish0⟩ := hstep_adv
  let q := boardSeqs (boardOf ((runsLaw laws).view c6.early.rows) c6.early.len) ++
        (keptPeerFin c6).toList
  let optUrg := TcpLayerTopDataGeneralGoTextUrg.urgentReport c5 c6 sg
  let x := openRx c c.now.val bts arv .process (ce && ecnOn c) q samp
  let es := burstEs x.t optRtt optUrg optCong emit ++ rs
  have hfinish := fun hf => hfinish0 hf (fun hia => ((hissGen hia).2.2 q optUrg).1)
  have hreact_es : ∀ e ∈ es, ReactEntry e :=
    TcpLayerTopDataGeneralGoAdvReact.burstEs_reactEntry x.t optRtt optUrg optCong emit
      (fun e he => (hrs e he).1)
  obtain ⟨t_st, -⟩ :=
    est_tail_alive_fields (bufLaw laws) (runsLaw laws) env hmatch0 hwf.recv_ring
      hwf.early_runs hroom hle hedge' hseg hrst hsyn hack hgo hrun hest.takesText hest.kept
      hrfin hgeometry hfin hverd hbytes
  have hft' : HasFourTuple c'.state := by rw [t_st]; exact ((TcpLayerTopDataGeneralGoTakesText.ack_go_move (bufLaw laws) (runsLaw laws) env hest.takesText hgo).takesText hest.takesText).hasFourTuple
  obtain ⟨view, t_rtt, -, -, -, -, -⟩ :=
    go_slice_ack_view_with_retransmit (bufLaw laws) (runsLaw laws)
      env hmatch0 hwf.recv_ring hwf.early_runs hroom hle hedge' hseg hrst hsyn hack hgo hrun hest.takesText hest.kept
      hrfin hgeometry hfin hverd hbytes
  obtain ⟨_, _, _, _, _, _, _, _, _, _, observation⟩ :=
    TcpLayerTopDataGeneralGoHost.advancing_ack_send_readback
      (bufLaw laws) (runsLaw laws) env hest hgo hlift hadv view
  have observed_of := fun (hia : ¬ TcpLayerTopDataGeneralGoTakesText.IssAdv c sg) => show TcpLayerTopCloseArriveAckSpec.AckRttObservation
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      c sg.stamps ack c'.rtt env.rtt_valid by
    rw [t_rtt]; exact (observation (hiu_of hia)).2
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
    rw [view.2.1, iss2, max2]; have := env.iss_le_una; omega
  obtain ⟨huna', hestAfter⟩ :
      (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val ∧
      established inc.agreed (inc.proto ++ [.received x]) = true := by
    by_cases hia : TcpLayerTopDataGeneralGoTakesText.IssAdv c sg
    · exact ⟨((hissGen hia).2.2 q optUrg).2.1, ((hissGen hia).2.2 q optUrg).1.est_after⟩
    have hiu := hiu_of hia
    have hshift := TcpLayerTopDataGeneralEnvTrace.snd_shift_of_slot hR
      (TcpLayerTopDataGeneralGoTakesText.TakesText.openEnvState hest.takesText)
      (by rw [hcs_nm]; simp) hmatch0 hiu env.una_le_max
    have hsnd1 := TcpLayerTopDataGeneralGoAckSndRow.go_snd_sync (l := l) (nm := slotRecordId at_ c)
      (m := m) (x := x) (bufLaw laws) (runsLaw laws) env hmatch0 hest.takesText hiu hshift hseg hsyn hack
      rfl rfl hgo view.2.1 hft' hc'im
    refine ⟨?_, ?_⟩
    · have h1 := hsnd1.2.1
      rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc inc x m [],
        show proj ([] : List (Entry Msg)) = [] from rfl, List.append_nil, hc'una] at h1
      exact h1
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
    (optEntry optCong (Entry.congestion x.t) ++ (optCwnd emit x.t ++ rs))
  have hsp : optEntry optRtt (Entry.rtt x.t) ++ suffix = es := by
    simp [es, suffix, burstEs, List.append_assoc]
  have hsuf_react : ∀ e ∈ suffix, ReactEntry e := by
    intro e he
    apply hreact_es e
    rw [← hsp]
    exact List.mem_append_right _ he
  have hsuf_nortt : ∀ e ∈ suffix, e.isRtt = false := by
    intro e he
    simp only [suffix, List.mem_append] at he
    rcases he with he | he | he | he
    · cases hu : optUrg with
      | none => simp only [hu, optEntry] at he; cases he
      | some n =>
        simp only [hu, optEntry, List.mem_singleton] at he
        rw [he]; rfl
    · cases hu : optCong with
      | none => simp only [hu, optEntry] at he; cases he
      | some n =>
        simp only [hu, optEntry, List.mem_singleton] at he
        rw [he]; rfl
    · cases emit with
      | false => simp [optCwnd] at he
      | true =>
        simp only [optCwnd, ↓reduceIte, List.mem_singleton] at he
        rw [he]; rfl
    · exact hrs_rtt e he
  let L' := l ++ procEv (slotRecordId at_ c) inc.pair x m ::
    advRest (slotRecordId at_ c) x.t optRtt optUrg optCong emit rs
  have hrto_est : Fld.rto_sync.holds (bufLaw laws) (runsLaw laws) L' (slotRecordId at_ c') c'
      (procInc inc (Entry.received x m :: es)) := by
    by_cases hia : TcpLayerTopDataGeneralGoTakesText.IssAdv c sg
    · exact ((hissGen hia).2.2 q optUrg).1.rto
    have hiu := hiu_of hia
    have hss0 := hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)
    have hestL : established inc.agreed inc.proto = true := by
      unfold established; rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
    have h := TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_rto_sync
      (l' := L') (nm' := slotRecordId at_ c') (x := x) (m := m) (t := x.t) (es2 := suffix)
      hmatch0 hft hestL hestAfter hsuf_react hsuf_nortt (observed_of hia) htv
      (w_rtt_native_of hadv htv tv htv) (hNB.rtt_min_floor at_ c hslot).2 hrb.w_rtt_contained
    rw [hsp] at h
    exact h.1
  obtain ⟨hst', hset_reads, htw_clear, hAlgorithm⟩ :=
    TcpLayerTopDataGeneralGoAdvTailFields.adv_tail_fields (l' := L')
      (nm' := slotRecordId at_ c') (x := x) (m := m) (es := es)
      (bufLaw laws) (runsLaw laws) env hmatch0 hwf.recv_ring hwf.early_runs hroom hle hedge' hseg
      hrst hsyn hack hgo hrun hest hrfin hgeometry hfin hverd hbytes hreact_es
  obtain ⟨hcong, hecn, hcubic⟩ := hfields q optUrg huna' hestAfter hrto_est
  have howed := TcpLayerTopDataGeneralGoProcFields.adv_owed_sync
    (l' := L') (nm' := slotRecordId at_ c') (x := x) (m := m) (es := es)
    (bufLaw laws) (runsLaw laws) env hmatch0 hwf.recv_ring hwf.early_runs hroom hle hedge'
    hseg hrst hsyn hack hgo hrun hest hrfin hgeometry hfin hverd hbytes hun_nx
      (hrec.2.1.synack_head hft (by intro h0; rcases hest.1 with h1 | h1 <;> rw [h1] at h0 <;> cases h0))
      (by have := env.iss_le_una; omega) rfl rfl rfl
    hreact_es
  have halive := est_proc_alive_sync
    (l' := L') (x := x) (m := m) (es := es)
    hR hRows hslot hcs_nm hmatch0 hrec.2.1 env hseg hrst hsyn hack hgo hrun hest.takesText hest.kept hrfin hgeometry
    hfin hverd hbytes rfl rfl rfl hreact_es
  have hkept := TcpLayerTopDataGeneralGoProcFields.adv_kept_fin_backed hRows hslot hmatch0 env
    hrecv hseg hdisc hce hrst hsyn hack hgo hrun hest hrfin hgeometry history hfin hverd hce_back hbytes
    hdata samp (fun q0 sample hs => hsamp bts (ce && ecnOn c) q0 sample hs)
  have hefin := TcpLayerTopDataGeneralGoProcFields.adv_early_fin_below_edge hRows hslot hmatch0 env
    hrecv hseg hdisc hce hrst hsyn hack hgo hrun hest hrfin hgeometry history hfin hverd hce_back hbytes
    hdata samp (fun q0 sample hs => hsamp bts (ce && ecnOn c) q0 sample hs)
  have hco : Fld.crossing_offers.holds (bufLaw laws) (runsLaw laws) L' (slotRecordId at_ c') c'
      (procInc inc (Entry.received x m :: es)) := by
    intro _ he
    have hestP : established inc.agreed (inc.proto ++ [.received x] ++ proj es) =
        established inc.agreed (inc.proto ++ [.received x]) := by
      unfold established
      have hcw := TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj hreact_es
      rw [TcpLayerTopDataGeneralGoAdvRow.peerSyn_cwnd _ _ hcw,
        TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ hcw]
    rw [show (procInc inc _).agreed = inc.agreed from rfl,
      TcpLayerTopDataGeneralGoAckObs.proto_procInc, hestP, hestAfter] at he
    cases he
  have hkept' : Fld.kept_fin_backed.holds (bufLaw laws) (runsLaw laws) L' (slotRecordId at_ c') c'
      (procInc inc (Entry.received x m :: es)) :=
    hkept _ _ _
  have hefin' : Fld.early_fin_below_edge.holds (bufLaw laws) (runsLaw laws) L' (slotRecordId at_ c') c'
      (procInc inc (Entry.received x m :: es)) :=
    hefin _ _ _
  have hres := hfinish (fun f =>
    adv_open_fields (hsc := by
        show StreamClosed (network inc.pair) inc.agreed (entries (procInc inc _).log)
        rw [procInc_entries]
        exact hsc_of q optUrg)
      (haor := TcpLayerTopDataGeneralGoAckObs.ackOwedRead_procInc _ _ _ _ hreact_es) (hsato := by
        intro _ hu _ _ _ _
        exfalso
        have h1 := congrArg UScalar.val hu
        have h2 : c'.send.iss.val = c.send.iss.val := by rw [view.2.1, iss2]
        have h4 := congrArg UScalar.val hc'una
        have h5 := env.iss_le_una
        omega) hcong hecn howed halive htw_clear hset_reads hco hkept'
      (by
        rcases (TcpLayerTopDataGeneralGoTakesText.ack_go_move (bufLaw laws) (runsLaw laws) env
          hest.takesText hgo).takesText hest.takesText with e | e | e <;>
          simp [Fld.holds, hst', e]) hcubic hefin' f)
  exact hres

#print axioms est_adv_procOut_gen

/-- An advancing ACK without a new ECN cut preserves any previous pacing deadline. -/
theorem est_adv_procOut_no_cut {s s' : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {ack : U64} {tv : U32}
    {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {traceNet : Network}
    {tolPpm : Nat}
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
    (hce_back : arv.ce = true → rxVerd c arv.segment = .accept → c.agreed.ecn = .On → ce = true)
    (hnet : network inc.pair = some net)
    (hloc : m.localAddress = inc.pair.localSocket.address)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hingress : Lookup.discardsIngress arv = false)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true) (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment)
    (hest : TcpLayerTopDataGeneralGoTakesText.AdvKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg)
    (history : TcpLayerArrive.KeptFin c →
      ValidTraceUntimed cfgOf secret traceNet tolPpm inc.agreed inc.proto)
    (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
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
    (hni : ¬ TcpLayerTopDataGeneralGoTakesText.IssAdv c sg := by assumption) :
    ∃ (c5 c6 : conn.Conn Bf Rn),
      let q := boardSeqs (boardOf ((runsLaw laws).view c6.early.rows) c6.early.len) ++
        (keptPeerFin c6).toList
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
  have hkiss : TcpLayerTopDataGeneralGoTakesText.TextIss c := hest.textIss_of hni
  have hft : HasFourTuple c.state := hest.hasFourTuple
  have hwf := hRows.slot_wf at_ c hslot
  have hun_nx := (hwf.connected hft).una_le_next
  have hle := (hwf.connected hft).next_le_edge
  have hedge := (hwf.connected hft).edge_lt_limit
  have hroom := (hwf.connected hft).window_storage
  have hedge' : c.recv.edge.val < seq.LIMIT.val := Nat.lt_of_lt_of_le hedge (Nat.sub_le _ _)
  have hiu : c.send.iss.val < c.send.una.val := by
    have hne := (hRows.syn_una_iss_sync at_ c hslot hft).2
    by_contra hge
    have heq : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by have := env.iss_le_una; omega)
    exact (hkiss.not_una_iss (fun he => by rcases hne heq with h0 | h0 | h0 | h0 <;> rw [he] at h0 <;> cases h0) heq).elim
  obtain ⟨hseg, hbytes, hdata, -⟩ :=
    segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep
  obtain ⟨ack', hlift', hlo, hhi⟩ := open_go_ack_lift env hgo
  rw [hlift] at hlift'
  obtain rfl := TcpLayerArrive.ok_inj hlift'
  obtain ⟨hsamp, _⟩ := open_rtt_inputs (config := config) (key := key)
    hRows hslot hmatch0 env hseg hrst hsyn hack hnet hdst hsrc hgo hlift htv
  have hrb := open_go_records_bundle (now := now) (bts := bts) (arv := arv) (m := m) (sg := sg)
    hrel hR hRows hslot (Or.inl (by rcases hest.1 with he | he <;> simp [IsOpenDataState, he])) hcs_nm hmatch0 hrec hnet hsyn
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
    hest hrfin hgeometry hfin hverd hbytes hiu hlift hadv ⟨hlo, hhi⟩
  have hkarn := est_adv_karn_covered env hmatch0 hwf.recv_ring hwf.early_runs hroom hle hedge'
    hseg hrst hsyn hack hgo hrun hest hrfin hgeometry hfin hverd hbytes hiu hlift hadv hhi
  obtain ⟨c5, c6, _, _, hearly, -, hstep_adv⟩ :=
    TcpLayerTopDataGeneralGoAdvReact.goStep_adv (s' := s')
      hrel hR hRows hNB hDue hslot hcs_nm hmatch0 env hnow hrecv hdec hsg hbts hrep hdisc hce
      hrst hsyn hack hgo hrun hest hrfin hgeometry history hfin hverd hlift hadv hce_back hnet m
      hlocal hret samp (fun q sample hs => hsamp bts (ce && ecnOn c) q sample hs)
      (fun q => connectionPortsOk_snoc_rx hR hmatch0.in_names hmem ⟨hdst, hsrc⟩)
      ⟨hdst, hsrc, hloc⟩ hdispatch hrb.old_deadlines optRtt (some cv) false hreact []
      (hnfr [] c.now.val).1 (fun _ _ => (hnfr _ 0).2.2) hhold hkarn (w_rtt_native_of hadv htv)
      (hnfr [] 0).2.1 hrb.w_rtt_contained hclk hnow' hrec.2.1.shift_off (fun _ _ h => nomatch h)
  refine ⟨c5, c6, ?_⟩
  obtain ⟨_, hfinish0⟩ := hstep_adv
  have hfinish := fun hf => hfinish0 hf (fun hia' => absurd hia' hni)
  let q := boardSeqs (boardOf ((runsLaw laws).view c6.early.rows) c6.early.len) ++
        (keptPeerFin c6).toList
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
  have hshift := TcpLayerTopDataGeneralEnvTrace.snd_shift_of_slot hR (TcpLayerTopDataGeneralGoTakesText.TakesText.openEnvState hest.takesText)
    (by rw [hcs_nm]; simp) hmatch0 hiu env.una_le_max
  obtain ⟨t_st, -⟩ :=
    est_tail_alive_fields (bufLaw laws) (runsLaw laws) env hmatch0 hwf.recv_ring
      hwf.early_runs hroom hle hedge' hseg hrst hsyn hack hgo hrun hest.takesText hest.kept
      hrfin hgeometry hfin hverd hbytes
  have hft' : HasFourTuple c'.state := by rw [t_st]; exact ((TcpLayerTopDataGeneralGoTakesText.ack_go_move (bufLaw laws) (runsLaw laws) env hest.takesText hgo).takesText hest.takesText).hasFourTuple
  obtain ⟨view, t_rtt, -, -, -, -, -⟩ :=
    go_slice_ack_view_with_retransmit (bufLaw laws) (runsLaw laws)
      env hmatch0 hwf.recv_ring hwf.early_runs hroom hle hedge' hseg hrst hsyn hack hgo hrun hest.takesText hest.kept
      hrfin hgeometry hfin hverd hbytes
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
    (m := m) (x := x) (bufLaw laws) (runsLaw laws) env hmatch0 hest.takesText hiu hshift hseg hsyn hack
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
  obtain ⟨hst', hset_reads, htw_clear, hAlgorithm⟩ :=
    TcpLayerTopDataGeneralGoAdvTailFields.adv_tail_fields (l' := l ++ procEv (slotRecordId at_ c)
      inc.pair x m :: advRest (slotRecordId at_ c) x.t optRtt optUrg (some cv) false [])
      (nm' := slotRecordId at_ c') (x := x) (m := m)
      (es := headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv])
      (bufLaw laws) (runsLaw laws) env hmatch0 hwf.recv_ring hwf.early_runs hroom hle hedge' hseg
      hrst hsyn hack hgo hrun hest hrfin hgeometry hfin hverd hbytes hreact_es
  have hcong := (est_adv_cong_sync_any
    (l' := l ++ procEv (slotRecordId at_ c) inc.pair x m ::
      advRest (slotRecordId at_ c) x.t optRtt optUrg (some cv) false [])
    (x := x) (m := m) (t := x.t) (optRtt := optRtt) (optUrg := optUrg) (reduced := false)
    hR hRows hslot hcs_nm hmatch0 env hseg hrst hsyn hack hgo hrun hest hrfin hgeometry hfin
    hverd hbytes rfl hlift hadv huna'
    (fun hent => absurd hent hno_ent)).1 hno_ent
  have hecn := TcpLayerTopDataGeneralGoAdvEcn.adv_ecn_sync_slice_nocut
    (l' := l ++ procEv (slotRecordId at_ c) inc.pair x m ::
      advRest (slotRecordId at_ c) x.t optRtt optUrg (some cv) false [])
    (nm' := slotRecordId at_ c') (x := x) (m := m) (t := x.t) (optRtt := optRtt) (optUrg := optUrg)
    (cv := cv) (bufLaw laws) (runsLaw laws) env hmatch0 hwf.recv_ring hwf.early_runs hroom hle hedge'
    hseg hrst hsyn hack hgo hrun hest hrfin hgeometry hfin hverd hbytes hiu rfl rfl rfl hlift hadv
    huna' hrb.ecn_off_quiet hncut hrto' hno_ent rfl
  have howed := TcpLayerTopDataGeneralGoProcFields.adv_owed_sync
    (l' := l ++ procEv (slotRecordId at_ c) inc.pair x m ::
      advRest (slotRecordId at_ c) x.t optRtt optUrg (some cv) false [])
    (nm' := slotRecordId at_ c') (x := x) (m := m)
    (es := headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv])
    (bufLaw laws) (runsLaw laws) env hmatch0 hwf.recv_ring hwf.early_runs hroom hle hedge'
    hseg hrst hsyn hack hgo hrun hest hrfin hgeometry hfin hverd hbytes hun_nx
      (hrec.2.1.synack_head hft (by intro h0; rcases hest.1 with h1 | h1 <;> rw [h1] at h0 <;> cases h0))
      (by have := env.iss_le_una; omega) rfl rfl rfl
    hreact_es
  have halive := est_proc_alive_sync
    (l' := l ++ procEv (slotRecordId at_ c) inc.pair x m ::
      advRest (slotRecordId at_ c) x.t optRtt optUrg (some cv) false [])
    (x := x) (m := m) (es := headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv])
    hR hRows hslot hcs_nm hmatch0 hrec.2.1 env hseg hrst hsyn hack hgo hrun hest.takesText hest.kept hrfin hgeometry
    hfin hverd hbytes rfl rfl rfl hreact_es
  have hkept := TcpLayerTopDataGeneralGoProcFields.adv_kept_fin_backed hRows hslot hmatch0 env
    hrecv hseg hdisc hce hrst hsyn hack hgo hrun hest hrfin hgeometry history hfin hverd hce_back hbytes
    hdata samp (fun q0 sample hs => hsamp bts (ce && ecnOn c) q0 sample hs)
  have hefin := TcpLayerTopDataGeneralGoProcFields.adv_early_fin_below_edge hRows hslot hmatch0 env
    hrecv hseg hdisc hce hrst hsyn hack hgo hrun hest hrfin hgeometry history hfin hverd hce_back hbytes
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
  have hefin' : Fld.early_fin_below_edge.holds (bufLaw laws) (runsLaw laws)
      (l ++ procEv (slotRecordId at_ c) inc.pair x m ::
        advRest (slotRecordId at_ c) x.t optRtt optUrg (some cv) false [])
      (slotRecordId at_ c') c'
      (procInc inc (Entry.received x m ::
        (headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv]))) :=
    hefin _ _ _
  have hcubic : Fld.cubic_sync.holds (bufLaw laws) (runsLaw laws)
      (l ++ procEv (slotRecordId at_ c) inc.pair x m ::
        advRest (slotRecordId at_ c) x.t optRtt optUrg (some cv) false [])
      (slotRecordId at_ c') c'
      (procInc inc (Entry.received x m :: (headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv]))) :=
    est_adv_cubic_sync hR hcs_nm hmatch0 env hest hiu hestL hestAfter hgo hlift hadv hhi hno_ent hncut
      view.2.2.2.2.1 view.2.2.2.2.2.1 hAlgorithm (by rw [view.2.1, iss2]) hc'una huna'
  have hres := hfinish (fun f => by
    rw [hes_eq]
    have hnew : acksNew inc.agreed inc.proto x = true := by
      unfold acksNew
      rw [env.snd_una, huna', ← TcpProtoSpec.SerialEquivalence.lt32_eq]
      simp only [TcpProtoSpec.Before.lt32,
        TcpLayerTopDataProcPos.ofNat32_sub_toNat (Nat.le_of_lt hadv)
          (by have := env.flight_le; omega),
        Bool.and_eq_true, decide_eq_true_eq]
      have := env.flight_le
      constructor <;> omega
    have hsc : Fld.stream_closed.holds (bufLaw laws) (runsLaw laws)
        (l ++ procEv (slotRecordId at_ c) inc.pair x m ::
          advRest (slotRecordId at_ c) x.t optRtt optUrg (some cv) false [])
        (slotRecordId at_ c') c'
        (procInc inc (Entry.received x m :: (headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv]))) := by
      show StreamClosed (network inc.pair) inc.agreed
        (entries (procInc inc (Entry.received x m ::
          (headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv]))).log)
      rw [procInc_entries, show headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv] =
        burstEs x.t optRtt optUrg (some cv) false by simpa using hes_eq.symm]
      have hne : c.state ≠ .TimeWait := fun h => by
        rcases hest.takesText with e | e | e <;> rw [e] at h <;> cases h
      have hnsr : c.state ≠ .SynReceived := fun h => by
        rcases hest.takesText with e | e | e <;> rw [e] at h <;> cases h
      refine TcpLayerTopStreamClosedRx.sc_rx_burst hmatch0 hft hne
        (TcpLayerTopStreamClosedRx.rxClosed_noCut hmatch0 hft hestL rfl rfl rfl hseg hiu hncut rfl _)
        (Or.inr ?_)
      obtain ⟨⟨pc0, hpc0, hpcw, -, -⟩, -, -, -, -, hfast, -⟩ := hmatch0.cong_sync hft hestL
      by_cases hf : c.congestion.recovery = .Fast
      · right
        exact TcpLayerTopStreamClosedRx.deflation_of_recovery
          (TcpLayerTopStreamClosedRx.headEs_noCong _ _ _) hnew (hfast.mp hf)
      · left
        intro pc hpc
        rw [hpc0] at hpc
        cases hpc
        rw [hpcw]
        show c.congestion.cwnd.val ≤ c'.congestion.cwnd.val
        rw [view.2.2.2.2.1]
        exact TcpLayerTopStreamClosedRx.adv_noCut_cwnd_ge (runsLaw laws) env.sacked
          (Nat.lt_of_le_of_lt env.una_le_max env.max_lim) env.cong hnsr hne env.next_lim
          env.send_shift hgo hlift hadv hhi hf (fun h2 => hno_ent ⟨h2, fun h => hf h.1⟩) env.cold
          hncut (hrec.2.1.cwnd_le_largest hft).1
    exact adv_open_fields (hsc := hsc) (haor := TcpLayerTopDataGeneralGoAckObs.ackOwedRead_procInc _ _ _ _ hreact_es) (hsato := by
        intro _ hu _ _ _ _
        exfalso
        have h1 := congrArg UScalar.val hu
        have h2 : c'.send.iss.val = c.send.iss.val := by rw [view.2.1, iss2]
        have h4 := congrArg UScalar.val hc'una
        have h5 := env.iss_le_una
        omega) hcong hecn howed halive htw_clear hset_reads hco hkept'
      (by
        rcases (TcpLayerTopDataGeneralGoTakesText.ack_go_move (bufLaw laws) (runsLaw laws) env
          hest.takesText hgo).takesText hest.takesText with e | e | e <;>
          simp [Fld.holds, hst', e]) hcubic hefin' f)
  dsimp only at hres ⊢
  rw [List.append_nil] at hres
  exact hres

/-! ### Universal `other_go` Discharges (`.outsideWindow`, `CloseWait`, `CrossingAckCompatible`, Host Fields) -/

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
theorem open_data_crossingAckCompatible {s : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)}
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
    {s s' : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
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
      phase inc.agreed (inc.proto ++ [.received x]) = .synchronized ∧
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
      phase inc.agreed (inc.proto ++ [.received x]) = .synchronized →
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
    (hloss : ∀ t y, Entry.lossDetected t y ∈ rs → y = UInt32.ofNat c'.send.una.val)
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
    (hfour' : HasFourTuple c'.state)
    (est :
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c) q (sampOf c sg.stamps ack tv)
      let es := burstEs x.t (rttOf c sg.stamps ack tv) optUrg optCong emitCwndRed ++ rs
      TcpLayerTopRowRecovery.RtoEst c' (procInc inc (Entry.received x m :: es))) :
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
      hrecv rfl hdisc hv2 hrst hsyn hack ce hce (fun h0 _ => hce_back h0)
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
  obtain ⟨s_agr, s_una⟩ := TcpLayerTopOpenGoSettle.open_go_una_agreed (bufLaw laws) (runsLaw laws)
    env hst hsg_rst hm_false hpass hsg_syn hsg_ack hgo hrun hnc'
  have hsettle := TcpLayerTopDataGeneralGoRttInputs.settle_of_rttOf hmatch0 hft
    (TcpLayerTopDataGeneralGoRttInputs.entries_time_le_now hrel hR hmatch0 hcs_nm hnow)
    (by rw [s_agr]) (s_una ack hlift)
    (rfl : rttOf c sg.stamps ack tv = rttOf c sg.stamps ack tv)
  exact procOut_of_adv (hloss := hloss) (hsettle := fun off cl act a cov => Or.inl (hsettle off cl act a cov)) (x := x) (m := m) (optRtt := optRtt) (optUrg := optUrg) (optCong := optCong)
    (emitCwndRed := emitCwndRed) (rs := rs) hrel hR hRows hcs_nm hmatch0 hnow rfl hsyn hfresh hrs
    hreads gen ends hnc' hnl' clk defbit adv hnone hsome hok est

/-- The quiet ACK classes without the third duplicate ACK give them without its FIN-free form (a
FIN|ACK is never a duplicate ACK). -/
theorem whichAck_weak {c : conn.Conn Bf Rn} {arv : Arrival} {sg : arrive.Seg} {ack : U64}
    (h : ack.val < c.send.una.val ∨
      (arv.segment.header.ack = UInt32.ofNat c.send.una.val ∧
        ¬ (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
          TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window))) :
    ack.val < c.send.una.val ∨
      (arv.segment.header.ack = UInt32.ofNat c.send.una.val ∧
        ¬ (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
          TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window ∧
          ((sg.flags &&& arrive.FIN) != 0#u8) = false)) :=
  h.imp id fun h' => ⟨h'.1, fun ⟨a, b, g, _⟩ => h'.2 ⟨a, b, g⟩⟩

/-- The quiet same-ACK slice of `other_go`'s dispatcher (an ACK below SND.UNA, or SEG.ACK = SND.UNA
that is not the third duplicate ACK): the ACK advances nothing, and an ACK at SND.UNA is not the
third duplicate ACK. -/
theorem quiet_slice_noadv_guard {c : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState}
    {arv : Arrival} {sg : arrive.Seg} {ack : U64}
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hseg : SegRel sg arv.segment) (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (whichAck : ack.val < c.send.una.val ∨
      (arv.segment.header.ack = UInt32.ofNat c.send.una.val ∧
        ¬ (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
          TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window ∧
          ((sg.flags &&& arrive.FIN) != 0#u8) = false))) :
    lt32 (UInt32.ofNat c.send.una.val) arv.segment.header.ack = false ∧
      (arv.segment.header.ack = UInt32.ofNat c.send.una.val →
        ¬ (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
          TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window ∧
          ((sg.flags &&& arrive.FIN) != 0#u8) = false)) := by
  have nonAdvancingOld (old : ack.val < c.send.una.val) :
      lt32 (UInt32.ofNat c.send.una.val) arv.segment.header.ack = false := by
    have limit : c.send.una.val < 2 ^ 62 := by
      rw [← show seq.LIMIT.val = 2 ^ 62 by unfold seq.LIMIT; decide]
      exact Nat.lt_of_le_of_lt env.una_le_max env.max_lim
    obtain ⟨lifted, run, value⟩ := TcpLayerAcceptable.ok_of_spec
      (TcpLayerAcceptable.lift_seq_spec c.send.una sg.ack limit)
    rw [hlift] at run
    obtain rfl := TcpLayerArrive.ok_inj run
    rw [value] at old
    rw [hseg.ack, TcpLayerArrive.lt32_nat, decide_eq_false_iff_not]
    simp only [TcpLayerArrive.ofNat32]
    unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist at old
    split at old <;> omega
  have hnoadv := whichAck.elim nonAdvancingOld
    (fun same => TcpLayerTopDataGeneralGo.not_lt32_of_eq same.1)
  refine ⟨hnoadv, ?_⟩
  intro same
  rcases whichAck with old | ⟨_, quiet⟩
  · obtain ⟨lifted, run, _, exactAck⟩ :=
      TcpLayerTopDataGeneralGoReact.same_ack_lift (bufLaw laws) (runsLaw laws) env hseg hnoadv
    rw [hlift] at run
    have positionEq : ack = c.send.una :=
      (TcpLayerArrive.ok_inj run).trans (exactAck.mp same)
    exact ((Nat.ne_of_lt old) (congrArg UScalar.val positionEq)).elim
  · exact quiet

end DischargedSubObligations

/-! ## Section 2: the arms of `dataQuietGoPlusStep_of_arms` and End-to-End Producers -/

/-- The ESTABLISHED advancing ACK (with or without the SACK entry, URG clear, with or without an
ECN-Echo cut) on a row
with a retained FIN (`KeptFin`) whose in-order text reaches the FIN's backing
run: the text stage takes the FIN (RFC 9293 section 3.10.7.4, eighth check)
and the row moves to CLOSE-WAIT (`TcpLayerTopDataGeneralGo.go_text_stage_joins_retained_fin`). -/
abbrev KeptJoinSlice {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    (laws : TcpStorageLaws mem) (c _c2 _c' : conn.Conn Bf Rn) (arv : Arrival) (sg : arrive.Seg)
    (ack : U64) : Prop :=
  c.state = .Established ∧ TcpLayerArrive.KeptFin c ∧ rxVerd c arv.segment = .accept ∧
    arv.segment.header.flags.urg = false ∧
    c.send.una.val < ack.val ∧
    ∃ position textPosition : U64,
      seq.lift_seq c.recv.next sg.seq = ok position ∧
      position + core.convert.num.FromU64Bool.from ((sg.flags &&& arrive.SYN) != 0#u8) =
        ok textPosition ∧
      textPosition.val ≤ c.recv.next.val ∧
      c.recv.next.val - textPosition.val < sg.text.val ∧
      ∃ held ∈ TcpLayerSackInv.boardOf ((runsLaw laws).view c.early.rows) c.early.len,
        held.2 = c.recv_cold.early_fin.val ∧
        held.1 ≤ c.recv.next.val + min
          (min (min (sg.text.val - (c.recv.next.val - textPosition.val))
            (c.recv.edge.val - c.recv.next.val))
            (((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val))
          (c.recv_cold.early_fin.val - c.recv.next.val)

/-- The ESTABLISHED quiet ACK (SEG.ACK at or below SND.UNA: the same ACK or an
old one; RFC 9293 section 3.10.7.4, fifth check) on a row with a retained FIN
(`KeptFin`) whose in-order text reaches the FIN's backing run, with or without the
SACK entry (RFC 6675 section 5) and an ECN-Echo cut, URG clear. The text carries octets, so it is never the third duplicate ACK (arms
B2b and B2c of `dataQuietGoPlusStep_of_arms`). -/
abbrev KeptJoinQuietSlice {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    (laws : TcpStorageLaws mem) (c _c2 _c' : conn.Conn Bf Rn) (arv : Arrival) (sg : arrive.Seg)
    (ack : U64) : Prop :=
  c.state = .Established ∧ TcpLayerArrive.KeptFin c ∧ rxVerd c arv.segment = .accept ∧
    arv.segment.header.flags.urg = false ∧
    ack.val ≤ c.send.una.val ∧
    ∃ position textPosition : U64,
      seq.lift_seq c.recv.next sg.seq = ok position ∧
      position + core.convert.num.FromU64Bool.from ((sg.flags &&& arrive.SYN) != 0#u8) =
        ok textPosition ∧
      textPosition.val ≤ c.recv.next.val ∧
      c.recv.next.val - textPosition.val < sg.text.val ∧
      ∃ held ∈ TcpLayerSackInv.boardOf ((runsLaw laws).view c.early.rows) c.early.len,
        held.2 = c.recv_cold.early_fin.val ∧
        held.1 ≤ c.recv.next.val + min
          (min (min (sg.text.val - (c.recv.next.val - textPosition.val))
            (c.recv.edge.val - c.recv.next.val))
            (((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val))
          (c.recv_cold.early_fin.val - c.recv.next.val)

/-- `KeptJoinSlice` and `KeptJoinQuietSlice` with URG set (RFC 9293 section
3.10.7.4, sixth check, then the eighth): the in-order text that reaches the
retained FIN carries an urgent pointer; on an advancing ACK, or on a quiet ACK with or without
the SACK entry; with or without an ECN-Echo cut. -/
abbrev KeptJoinUrgSlice {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    (laws : TcpStorageLaws mem) (c _c2 _c' : conn.Conn Bf Rn) (arv : Arrival) (sg : arrive.Seg)
    (ack : U64) : Prop :=
  c.state = .Established ∧ TcpLayerArrive.KeptFin c ∧ rxVerd c arv.segment = .accept ∧
    arv.segment.header.flags.urg = true ∧
    (c.send.una.val < ack.val ∨
      ack.val ≤ c.send.una.val) ∧
    ∃ position textPosition : U64,
      seq.lift_seq c.recv.next sg.seq = ok position ∧
      position + core.convert.num.FromU64Bool.from ((sg.flags &&& arrive.SYN) != 0#u8) =
        ok textPosition ∧
      textPosition.val ≤ c.recv.next.val ∧
      c.recv.next.val - textPosition.val < sg.text.val ∧
      ∃ held ∈ TcpLayerSackInv.boardOf ((runsLaw laws).view c.early.rows) c.early.len,
        held.2 = c.recv_cold.early_fin.val ∧
        held.1 ≤ c.recv.next.val + min
          (min (min (sg.text.val - (c.recv.next.val - textPosition.val))
            (c.recv.edge.val - c.recv.next.val))
            (((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val))
          (c.recv_cold.early_fin.val - c.recv.next.val)

/-- The arms of `dataQuietGoPlusStep_of_arms` where the in-order text
reaches a retained FIN (`KeptJoinSlice`, `KeptJoinQuietSlice`,
`KeptJoinUrgSlice`). -/
abbrev KeptJoinCase {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    (laws : TcpStorageLaws mem) (c c2 c' : conn.Conn Bf Rn) (arv : Arrival) (sg : arrive.Seg)
    (ack : U64) : Prop :=
  KeptJoinSlice laws c c2 c' arv sg ack ∨ KeptJoinQuietSlice laws c c2 c' arv sg ack ∨
    KeptJoinUrgSlice laws c c2 c' arv sg ack

/-- The FIN the slices of `other_go` take: none, or a peer `<FIN>` the run leaves untaken
(`TcpLayerTopCloseArrivePeerFinInputs.PeerFinUntakenCase`). -/
def FinOk {B E : Type} (c c' : conn.Conn B E) (sg : arrive.Seg) (arv : Arrival) : Prop :=
  arv.segment.header.flags.fin = false ∨
    TcpLayerTopCloseArrivePeerFinInputs.PeerFinUntakenCase c c' sg arv

theorem FinOk.of_false {B E : Type} {c c' : conn.Conn B E} {sg : arrive.Seg} {arv : Arrival}
    (h : arv.segment.header.flags.fin = false) : FinOk c c' sg arv := Or.inl h

theorem FinOk.untaken {B E : Type} {c c' : conn.Conn B E} {sg : arrive.Seg} {arv : Arrival}
    (h : FinOk c c' sg arv) :
    TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment :=
  h.imp id (fun u => ⟨u.1, u.2⟩)

/-- The `ProcOut` of a step in the arm `slice` of
`dataQuietGoPlusStep_of_arms`, with its premises. -/
def OtherGoKeptStepOf
    (slice : (M Bf Rn Rw Ow Ls : Type) → (mem : memory.Memory M Bf Rn Rw Ow Ls) → TcpStorageLaws mem →
      conn.Conn Bf Rn → conn.Conn Bf Rn → conn.Conn Bf Rn → Arrival → arrive.Seg → U64 → Prop)
    (finOk : (Bf Rn : Type) → conn.Conn Bf Rn → conn.Conn Bf Rn → arrive.Seg → Arrival → Prop :=
      fun _ _ => FinOk) :
    Prop :=
    ∀ {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
      {config : memory.Config} {key : Std.Array U8 32#usize}
      {s s' : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
      {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
      {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
      {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
      {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
      {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
      {ack : U64},
      slice M Bf Rn Rw Ow Ls mem laws c c2 c' arv sg ack →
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
      arv.segment.header.flags.ack = true → finOk Bf Rn c c' sg arv →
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
      -- the SACK blocks the run hands the ACK check: the decoded options' blocks, or none when
      -- SACK is off or the segment carries none (`TcpLayerTopCloseArriveClosingGo.runSack_arg`)
      ((sack = decoded.options.sack ∧ sack_len = decoded.options.sack_len) ∨
        (sack_len = 0#u8 ∧ (c.agreed.sack = conn.Sack.Off ∨ decoded.options.sack_len = 0#u8))) →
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

/-- The FIN a kept-join step takes: none, one the run leaves untaken, or one past the FIN the
row keeps (`TcpLayerTopDataGeneralGoTakesText.KeptFinOk`). -/
def KeptFinStepOk {B E : Type} (c c' : conn.Conn B E) (sg : arrive.Seg) (arv : Arrival) : Prop :=
  TcpLayerTopDataGeneralGoTakesText.KeptFinOk c c' sg arv.segment

theorem FinOk.keptStep {B E : Type} {c c' : conn.Conn B E} {sg : arrive.Seg} {arv : Arrival}
    (h : FinOk c c' sg arv) : KeptFinStepOk c c' sg arv :=
  TcpLayerTopDataGeneralGoTakesText.KeptFinOk.of_untaken h.untaken

/-- A step proved for the wider FIN premise `KeptFinStepOk` holds for `FinOk`. -/
theorem OtherGoKeptStepOf.of_keptStep
    {S : (M Bf Rn Rw Ow Ls : Type) → (mem : memory.Memory M Bf Rn Rw Ow Ls) → TcpStorageLaws mem →
      conn.Conn Bf Rn → conn.Conn Bf Rn → conn.Conn Bf Rn → Arrival → arrive.Seg → U64 → Prop}
    (h : OtherGoKeptStepOf S (fun _ _ => KeptFinStepOk)) : OtherGoKeptStepOf S := by
  intro M Bf Rn Rw Ow Ls mem laws config key s s' cs l hh now at_ c c2 c' init inc rs0 net bts arv m
    sg bytes netR decoded sack sack_len ce ack hS
  intros
  apply h hS <;> first | assumption | exact FinOk.keptStep ‹_›

/-- The `ProcOut` of a `KeptJoinCase` step, with the premises of
`dataQuietGoPlusStep_of_arms` (proved in
`TcpLayerTopDataArriveOtherGoKeptQuiet.otherGoKeptJoinStep_holds`; passed to
the dispatcher `dataQuietGoPlusStep_of_arms`, which this module cannot import). -/
def OtherGoKeptJoinStep : Prop := OtherGoKeptStepOf @KeptJoinCase

/-- ESTABLISHED accepted SYN-free text outside `TailGeometry`, on a row that keeps no FIN of its
own, is a `KeptJoinCase`: it reaches the retained FIN (proved in
`TcpLayerTopDataArriveOtherGoKeptGeom.estJoinGeomCase_holds`; passed to the dispatcher
`dataQuietGoPlusStep_of_arms`, which this module cannot import). -/
def EstJoinGeomCase : Prop :=
  ∀ {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {l : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg} {rs0 : ReceiveState}
    {c c2 c' : conn.Conn Bf Rn} {arv : Arrival} {sg : arrive.Seg} {ack : U64},
    RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc →
    OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0 →
    SegRel sg arv.segment → arv.segment.header.flags.syn = false →
    c.state = .Established → rxVerd c arv.segment = .accept → c.recv.fin = false →
    ¬ TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg →
    KeptJoinCase laws c c2 c' arv sg ack

/-- The CLOSE-WAIT arm of `dataQuietGoPlusStep_of_arms`: every ACK class, proved on
CLOSE-WAIT, CLOSING and LAST-ACK (`TcpLayerTopCloseArriveClosingGoInputs.closeWait_procOut_all`). -/
abbrev CloseWaitClassSlice {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    (_laws : TcpStorageLaws mem) (c _c2 _c' : conn.Conn Bf Rn) (_arv : Arrival) (_sg : arrive.Seg)
    (_ack : U64) : Prop :=
  c.state = .CloseWait

/-- The `ProcOut` of a `CloseWaitClassSlice` step, with the premises of
`dataQuietGoPlusStep_of_arms` (proved in
`TcpLayerTopDataArriveOtherGoCloseWait.otherGoCloseWaitStep_holds`; passed to the dispatcher
`dataQuietGoPlusStep_of_arms`, which this module cannot import). -/
def OtherGoCloseWaitStep : Prop := OtherGoKeptStepOf @CloseWaitClassSlice

/-- The ESTABLISHED arms of `dataQuietGoPlusStep_of_arms` at a SACK entry on an ACK of
nothing new (RFC 6675 section 5): SEG.ACK = SND.UNA, not the third duplicate ACK, and the ACK
check changed the recovery state; any text stops before a retained FIN's run, lies off RCV.NXT or is absent
(`TailGeometry`). -/
abbrev EstSackEntrySlice {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    (laws : TcpStorageLaws mem) (c c2 _c' : conn.Conn Bf Rn) (arv : Arrival) (sg : arrive.Seg)
    (_ack : U64) : Prop :=
  c.state = .Established ∧ rxVerd c arv.segment = .accept ∧
    TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg ∧
    arv.segment.header.ack = UInt32.ofNat c.send.una.val ∧
    ¬ (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
      TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window) ∧
    c2.congestion.recovery ≠ c.congestion.recovery

/-- The `ProcOut` of an `EstSackEntrySlice` step, with the premises of
`dataQuietGoPlusStep_of_arms` (proved in
`TcpLayerTopDataArriveOtherGoSackEntry.otherGoEstSackEntryStep_holds`; passed to the dispatcher
`dataQuietGoPlusStep_of_arms`, which this module cannot import). -/
def OtherGoEstSackEntryStep : Prop := OtherGoKeptStepOf @EstSackEntrySlice

/-- ESTABLISHED arrivals outside the receive window that RFC 9293 section 3.10.7.4's zero-window
allowance lets through (`.outsideWindow`; `ActionOk` forces RCV.WND = 0), with the run taken with
`ce = false` (`TcpLayerTopDataGeneralGo.aogw_ce_untaken`), on every ACK except an advancing ACK
that enters fast recovery (RFC 6675 section 5 SACK entry). -/
abbrev EstZeroWindowSlice {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    (_laws : TcpStorageLaws mem) (c c2 _c' : conn.Conn Bf Rn) (arv : Arrival) (_sg : arrive.Seg)
    (ack : U64) : Prop :=
  c.state = .Established ∧ rxVerd c arv.segment = .outsideWindow ∧
    ¬ (c.send.una.val < ack.val ∧ advEntered c c2 ack)

/-- The `ProcOut` of an `EstZeroWindowSlice` step, with the premises of
`dataQuietGoPlusStep_of_arms` (proved in
`TcpLayerTopDataArriveOtherGoZeroWindow.otherGoEstZeroWindowStep_holds`). -/
def OtherGoEstZeroWindowStep : Prop := OtherGoKeptStepOf @EstZeroWindowSlice
/-- The FIN-WAIT-1 and FIN-WAIT-2 arms of `dataQuietGoPlusStep_of_arms` at an accepted ACK
of nothing new (ISS < SND.UNA, SEG.ACK not past SND.UNA; RFC 9293 section 3.10.7.4, FIN-WAIT-1
and FIN-WAIT-2 STATE: the ACK leaves our FIN as it is, so the state is kept), any text stops
before a retained FIN's run, lies off RCV.NXT or is absent (`TailGeometry`): a duplicate ACK at SND.UNA (RFC 5681
section 3.2, `DuplicateFirstGuard`), or an old ACK or a non-duplicate ACK at SND.UNA whose ACK
check keeps the recovery state, without an ECN-Echo cut, or a SACK entry at SND.UNA (RFC 6675
section 5: the ACK check changed the recovery state). -/
abbrev FinWaitSameSlice {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    (laws : TcpStorageLaws mem) (c c2 _c' : conn.Conn Bf Rn) (arv : Arrival) (sg : arrive.Seg)
    (ack : U64) : Prop :=
  (c.state = .FinWait1 ∨ c.state = .FinWait2) ∧ rxVerd c arv.segment = .accept ∧
    TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg ∧
    c.send.iss.val < c.send.una.val ∧ ¬ c.send.una.val < ack.val ∧
    ((arv.segment.header.ack = UInt32.ofNat c.send.una.val ∧
        (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
          TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false)) ∨
      ((ack.val < c.send.una.val ∨
          (arv.segment.header.ack = UInt32.ofNat c.send.una.val ∧
            ¬ (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
              TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false))) ∧
        c2.congestion.recovery = c.congestion.recovery ∧ ¬ eceCut c sg) ∨
      (arv.segment.header.ack = UInt32.ofNat c.send.una.val ∧
        ¬ (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
          TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false) ∧
        c2.congestion.recovery ≠ c.congestion.recovery))

/-- The `ProcOut` of a `FinWaitSameSlice` step, with the premises of
`dataQuietGoPlusStep_of_arms` (proved in
`TcpLayerTopDataArriveOtherGoFinWait.otherGoFinWaitSameStep_holds`; passed to the dispatcher
`dataQuietGoPlusStep_of_arms`, which this module cannot import). -/
def OtherGoFinWaitSameStep : Prop := OtherGoKeptStepOf @FinWaitSameSlice

/-- The arms of `dataQuietGoPlusStep_of_arms` at an advancing ACK with an ECN-Echo cut and
no SACK entry (RFC 3168 section 6.1.2) on a row the ACK keeps in its state (`AdvKept`:
ESTABLISHED, or FIN-WAIT-1 when the ACK leaves our FIN unacknowledged; RFC 9293 section
3.10.7.4, FIN-WAIT-1 STATE: "In addition to the processing for the ESTABLISHED state"); any text
stops before a retained FIN's run, lies off RCV.NXT or is absent (`TailGeometry`); accepted, or outside the window
under RFC 9293 section 3.10.7.4's zero-window allowance (the run with `ce = false`). -/
abbrev EstAdvCutSlice {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    (laws : TcpStorageLaws mem) (c c2 _c' : conn.Conn Bf Rn) (arv : Arrival) (sg : arrive.Seg)
    (ack : U64) : Prop :=
  TcpLayerTopDataGeneralGoTakesText.AdvKept c sg ∧ TcpLayerTopDataGeneralGoTakesText.FinKept c sg ∧
    ((rxVerd c arv.segment = .accept ∧
        TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg) ∨
      rxVerd c arv.segment = .outsideWindow) ∧
    c.send.una.val < ack.val ∧ ¬ advEntered c c2 ack ∧ eceCut c sg

/-- The `ProcOut` of an `EstAdvCutSlice` step, with the premises of
`dataQuietGoPlusStep_of_arms` (proved in
`TcpLayerTopDataArriveOtherGoEceCut.otherGoEstAdvCutStep_holds`; passed to the dispatcher
`dataQuietGoPlusStep_of_arms`, which this module cannot import). -/
def OtherGoEstAdvCutStep : Prop := OtherGoKeptStepOf @EstAdvCutSlice

/-- The ESTABLISHED arms of `dataQuietGoPlusStep_of_arms` at a quiet ACK with an ECN-Echo cut
(RFC 3168 section 6.1.2): SEG.ACK below SND.UNA, or at it, not the third duplicate ACK and the
ACK check keeping the recovery state (no SACK entry); any URG; any text stops before a retained FIN's run, lies off RCV.NXT or is
absent (`TailGeometry`). -/
abbrev EstQuietCutSlice {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    (laws : TcpStorageLaws mem) (c c2 _c' : conn.Conn Bf Rn) (arv : Arrival) (sg : arrive.Seg)
    (ack : U64) : Prop :=
  c.state = .Established ∧ rxVerd c arv.segment = .accept ∧
    TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg ∧
    (ack.val < c.send.una.val ∨
      (arv.segment.header.ack = UInt32.ofNat c.send.una.val ∧
        ¬ (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
          TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window) ∧
        c2.congestion.recovery = c.congestion.recovery)) ∧ eceCut c sg

/-- The `ProcOut` of an `EstQuietCutSlice` step, with the premises of
`dataQuietGoPlusStep_of_arms` (proved in
`TcpLayerTopDataArriveOtherGoEceCut.otherGoEstQuietCutStep_holds`; passed to the dispatcher
`dataQuietGoPlusStep_of_arms`, which this module cannot import). -/
def OtherGoEstQuietCutStep : Prop := OtherGoKeptStepOf @EstQuietCutSlice

/-- The arms of `dataQuietGoPlusStep_of_arms` at an ACK of nothing new (SEG.ACK at most
SND.UNA; on FIN-WAIT-2 every ACK is one, SND.UNA = SND.MAX) on a row that takes text (ESTABLISHED, FIN-WAIT-1, FIN-WAIT-2) past our SYN (ISS <
SND.UNA): accepted with any text stopping before a retained FIN's run, lying off RCV.NXT or absent
(`TailGeometry`), or outside the window under RFC 9293 section 3.10.7.4's zero-window allowance;
any recovery state, URG and ECN-Echo. -/
abbrev TakesTextQuietSlice {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    (laws : TcpStorageLaws mem) (c _c2 _c' : conn.Conn Bf Rn) (arv : Arrival) (sg : arrive.Seg)
    (ack : U64) : Prop :=
  TcpLayerTopDataGeneralGoTakesText.TakesText c.state ∧ c.send.iss.val < c.send.una.val ∧
    (¬ c.send.una.val < ack.val ∨ c.state = .FinWait2) ∧
    ((rxVerd c arv.segment = .accept ∧
        TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg) ∨
      rxVerd c arv.segment = .outsideWindow)

/-- The `ProcOut` of a `TakesTextQuietSlice` step, with the premises of
`dataQuietGoPlusStep_of_arms` (proved in
`TcpLayerTopDataArriveOtherGoZeroWindow.otherGoTakesTextQuietStep_holds`). -/
def OtherGoTakesTextQuietStep : Prop := OtherGoKeptStepOf @TakesTextQuietSlice

/-- The arms of `dataQuietGoPlusStep_of_arms` at an advancing ACK that takes the SACK entry
(`advEntered`: from outside fast recovery, or after a full ACK in it; RFC 6675 section 5, RFC
6582 section 3.2) on a row the ACK keeps in its state (`AdvKept`: ESTABLISHED, or FIN-WAIT-1 when
the ACK leaves our FIN unacknowledged), with or without an ECN-Echo, any URG; any text stops before a
retained FIN's run, lies off RCV.NXT or is absent (`TailGeometry`); accepted, or outside the window under RFC 9293
section 3.10.7.4's zero-window allowance (the run with `ce = false`). -/
abbrev EstAdvEntrySlice {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    (laws : TcpStorageLaws mem) (c c2 _c' : conn.Conn Bf Rn) (arv : Arrival) (sg : arrive.Seg)
    (ack : U64) : Prop :=
  TcpLayerTopDataGeneralGoTakesText.AdvKept c sg ∧ TcpLayerTopDataGeneralGoTakesText.FinKept c sg ∧
    ((rxVerd c arv.segment = .accept ∧
        TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg) ∨
      rxVerd c arv.segment = .outsideWindow) ∧
    c.send.una.val < ack.val ∧ advEntered c c2 ack

/-- The `ProcOut` of an `EstAdvEntrySlice` step, with the premises of
`dataQuietGoPlusStep_of_arms` (proved in
`TcpLayerTopDataArriveOtherGoEntry.otherGoEstAdvEntryStep_holds`; passed to the dispatcher
`dataQuietGoPlusStep_of_arms`, which this module cannot import). -/
def OtherGoEstAdvEntryStep : Prop := OtherGoKeptStepOf @EstAdvEntrySlice

/-- The FIN-WAIT-1 arms of `dataQuietGoPlusStep_of_arms` at an advancing ACK (RFC 9293
section 3.10.7.4, FIN-WAIT-1 STATE: "In addition to the processing for the ESTABLISHED state, if
the FIN segment is now acknowledged, then enter FIN-WAIT-2"): ISS < SND.UNA < SEG.ACK, our FIN
acknowledged or not, no SACK loss entry (`advEntered`) and no ECN-Echo cut; any text stops before
a retained FIN's run, lies off RCV.NXT or is absent (`TailGeometry`); accepted, or outside the window under RFC 9293
section 3.10.7.4's zero-window allowance (the run with `ce = false`). -/
abbrev FinWait1AdvSlice {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    (laws : TcpStorageLaws mem) (c c2 _c' : conn.Conn Bf Rn) (arv : Arrival) (sg : arrive.Seg)
    (ack : U64) : Prop :=
  c.state = .FinWait1 ∧
    ((rxVerd c arv.segment = .accept ∧
        TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg) ∨
      rxVerd c arv.segment = .outsideWindow) ∧
    c.send.iss.val < c.send.una.val ∧ c.send.una.val < ack.val ∧
    ¬ advEntered c c2 ack ∧ ¬ eceCut c sg

/-- The `ProcOut` of a `FinWait1AdvSlice` step, with the premises of
`dataQuietGoPlusStep_of_arms` (proved in
`TcpLayerTopDataArriveOtherGoFinWait.otherGoFinWait1AdvStep_holds`; passed to the dispatcher
`dataQuietGoPlusStep_of_arms`, which this module cannot import). -/
def OtherGoFinWait1AdvStep : Prop := OtherGoKeptStepOf @FinWait1AdvSlice

/-- The FIN-WAIT-1 arms of `dataQuietGoPlusStep_of_arms` on the row a CLOSE in SYN-RECEIVED
left (SND.UNA = ISS; RFC 9293 section 3.10.4: our SYN and FIN are in flight) at an ACK of nothing
new (SEG.ACK at most ISS: the row stays unsynchronized on our side, RFC 9293 section 3.10.7.4);
accepted with any text stopping before a retained FIN's run or absent (`TailGeometry`), or outside
the window under RFC 9293 section 3.10.7.4's zero-window allowance. -/
abbrev Fw1IssQuietSlice {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    (laws : TcpStorageLaws mem) (c _c2 _c' : conn.Conn Bf Rn) (arv : Arrival) (sg : arrive.Seg)
    (ack : U64) : Prop :=
  c.state = .FinWait1 ∧ c.send.una = c.send.iss ∧ ¬ c.send.una.val < ack.val ∧
    ((rxVerd c arv.segment = .accept ∧
        TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg) ∨
      rxVerd c arv.segment = .outsideWindow)

/-- The `ProcOut` of an `Fw1IssQuietSlice` step, with the premises of
`dataQuietGoPlusStep_of_arms`. -/
def OtherGoFw1IssQuietStep : Prop := OtherGoKeptStepOf @Fw1IssQuietSlice

/-- The FIN-WAIT-1 arms of `dataQuietGoPlusStep_of_arms` on the row a CLOSE in SYN-RECEIVED
left (SND.UNA = ISS; RFC 9293 section 3.10.4) at an ACK of our SYN (SEG.ACK = ISS + 1, the row
stays in FIN-WAIT-1) or of our SYN and FIN (SEG.ACK = ISS + 2: RFC 9293 section 3.10.7.4,
FIN-WAIT-1 STATE, "if the FIN segment is now acknowledged, then enter FIN-WAIT-2"); accepted with
any text stopping before a retained FIN's run or absent (`TailGeometry`), or outside the window
under RFC 9293 section 3.10.7.4's zero-window allowance. -/
abbrev Fw1IssAdvSlice {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    (laws : TcpStorageLaws mem) (c _c2 _c' : conn.Conn Bf Rn) (arv : Arrival) (sg : arrive.Seg)
    (ack : U64) : Prop :=
  c.state = .FinWait1 ∧ c.send.una = c.send.iss ∧ c.send.una.val < ack.val ∧
    ((rxVerd c arv.segment = .accept ∧
        TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg) ∨
      rxVerd c arv.segment = .outsideWindow)

/-- The `ProcOut` of an `Fw1IssAdvSlice` step, with the premises of
`dataQuietGoPlusStep_of_arms`. -/
def OtherGoFw1IssAdvStep : Prop := OtherGoKeptStepOf @Fw1IssAdvSlice

/-- The FIN-WAIT-1 arms of `dataQuietGoPlusStep_of_arms` at an advancing ACK past our SYN
(ISS < SND.UNA < SEG.ACK) that covers our FIN (`finAckedBy`: RFC 9293 section 3.10.7.4, FIN-WAIT-1
STATE, the row enters FIN-WAIT-2) and takes the SACK entry (`advEntered`, RFC 6675 section 5) or
an ECN-Echo cut (RFC 3168 section 6.1.2); accepted with any text stopping before a retained FIN's
run or absent (`TailGeometry`), or outside the window under RFC 9293 section 3.10.7.4's
zero-window allowance. -/
abbrev Fw1FinAckedMarkSlice {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    (laws : TcpStorageLaws mem) (c c2 _c' : conn.Conn Bf Rn) (arv : Arrival) (sg : arrive.Seg)
    (ack : U64) : Prop :=
  c.state = .FinWait1 ∧ c.send.iss.val < c.send.una.val ∧ c.send.una.val < ack.val ∧
    TcpLayerTopDataGeneralGoTakesText.finAckedBy c ack = true ∧
    (advEntered c c2 ack ∨ eceCut c sg) ∧
    ((rxVerd c arv.segment = .accept ∧
        TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg) ∨
      rxVerd c arv.segment = .outsideWindow)

/-- The `ProcOut` of an `Fw1FinAckedMarkSlice` step, with the premises of
`dataQuietGoPlusStep_of_arms`. -/
def OtherGoFw1FinAckedMarkStep : Prop := OtherGoKeptStepOf @Fw1FinAckedMarkSlice

/-- A FIN-WAIT-1 ACK past our SYN, quiet (SEG.ACK at or below SND.UNA) or advancing, on a row with
a retained FIN (`KeptFin`) whose in-order text reaches the FIN's backing run, with or without the
SACK entry (RFC 6675 section 5), fast recovery and an ECN-Echo cut, URG set or clear: the text
stage takes the FIN (RFC 9293 section 3.10.7.4, eighth check, FIN-WAIT-1 STATE) and the row moves
to CLOSING, or to TIME-WAIT when the ACK acknowledged our FIN (FIN-WAIT-2 after the ACK check). -/
abbrev KeptJoinFw1QuietSlice {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    (laws : TcpStorageLaws mem) (c _c2 _c' : conn.Conn Bf Rn) (arv : Arrival) (sg : arrive.Seg)
    (_ack : U64) : Prop :=
  c.state = .FinWait1 ∧
    c.send.iss.val < c.send.una.val ∧
    ((c.state = .FinWait1 ∨ c.state = .FinWait2) ∧ TcpLayerArrive.KeptFin c ∧
      rxVerd c arv.segment = .accept ∧
      ∃ position textPosition : U64,
        seq.lift_seq c.recv.next sg.seq = ok position ∧
        position + core.convert.num.FromU64Bool.from ((sg.flags &&& arrive.SYN) != 0#u8) =
          ok textPosition ∧
        textPosition.val ≤ c.recv.next.val ∧
        c.recv.next.val - textPosition.val < sg.text.val ∧
        ∃ held ∈ TcpLayerSackInv.boardOf ((runsLaw laws).view c.early.rows) c.early.len,
          held.2 = c.recv_cold.early_fin.val ∧
          held.1 ≤ c.recv.next.val + min
            (min (min (sg.text.val - (c.recv.next.val - textPosition.val))
              (c.recv.edge.val - c.recv.next.val))
              (((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val))
            (c.recv_cold.early_fin.val - c.recv.next.val))

/-- The `ProcOut` of a `KeptJoinFw1QuietSlice` step, with the premises of
`dataQuietGoPlusStep_of_arms` (proved in
`TcpLayerTopDataArriveOtherGoKeptFinWaitQuiet.otherGoKeptJoinFw1Quiet`; passed to the dispatcher
`dataQuietGoPlusStep_of_arms`, which this module cannot import). -/
def OtherGoKeptJoinFw1QuietStep : Prop := OtherGoKeptStepOf @KeptJoinFw1QuietSlice

/-- The FIN-WAIT-2 step whose in-order text reaches a retained FIN (`KeptFin`): any ACK (on
FIN-WAIT-2 SND.UNA = SND.MAX, so none advances), any ECN-Echo, URG set or clear. The text stage
takes the FIN and the row moves to TIME-WAIT (RFC 9293 section 3.10.7.4, eighth check,
FIN-WAIT-2 STATE: "Enter the TIME-WAIT state. Start the time-wait timer, turn off the other
timers"). -/
abbrev KeptJoinFw2Slice {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    (laws : TcpStorageLaws mem) (c _c2 _c' : conn.Conn Bf Rn) (arv : Arrival) (sg : arrive.Seg)
    (_ack : U64) : Prop :=
  c.state = .FinWait2 ∧
    ((c.state = .FinWait1 ∨ c.state = .FinWait2) ∧ TcpLayerArrive.KeptFin c ∧
      rxVerd c arv.segment = .accept ∧
      ∃ position textPosition : U64,
        seq.lift_seq c.recv.next sg.seq = ok position ∧
        position + core.convert.num.FromU64Bool.from ((sg.flags &&& arrive.SYN) != 0#u8) =
          ok textPosition ∧
        textPosition.val ≤ c.recv.next.val ∧
        c.recv.next.val - textPosition.val < sg.text.val ∧
        ∃ held ∈ TcpLayerSackInv.boardOf ((runsLaw laws).view c.early.rows) c.early.len,
          held.2 = c.recv_cold.early_fin.val ∧
          held.1 ≤ c.recv.next.val + min
            (min (min (sg.text.val - (c.recv.next.val - textPosition.val))
              (c.recv.edge.val - c.recv.next.val))
              (((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val))
            (c.recv_cold.early_fin.val - c.recv.next.val))

/-- The `ProcOut` of a `KeptJoinFw2Slice` step, with the premises of
`dataQuietGoPlusStep_of_arms` (proved in
`TcpLayerTopDataArriveOtherGoKeptFinWait2.otherGoKeptJoinFw2`; passed to the dispatcher
`dataQuietGoPlusStep_of_arms`, which this module cannot import). -/
def OtherGoKeptJoinFw2Step : Prop := OtherGoKeptStepOf @KeptJoinFw2Slice

/-- The FIN-WAIT-1 step on the row a CLOSE in SYN-RECEIVED left (SND.UNA = ISS, RFC 9293 section
3.10.4) whose in-order text reaches a retained FIN (`KeptFin`), any ACK, any ECN-Echo, URG set or
clear: the text stage takes the FIN (RFC 9293 section 3.10.7.4, eighth check, FIN-WAIT-1 STATE)
and the row moves to CLOSING, or to TIME-WAIT when the ACK acknowledged our SYN and FIN
(FIN-WAIT-2 after the ACK check). -/
abbrev KeptJoinFw1IssSlice {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    (laws : TcpStorageLaws mem) (c _c2 _c' : conn.Conn Bf Rn) (arv : Arrival) (sg : arrive.Seg)
    (_ack : U64) : Prop :=
  c.state = .FinWait1 ∧ c.send.una = c.send.iss ∧
    ((c.state = .FinWait1 ∨ c.state = .FinWait2) ∧ TcpLayerArrive.KeptFin c ∧
      rxVerd c arv.segment = .accept ∧
      ∃ position textPosition : U64,
        seq.lift_seq c.recv.next sg.seq = ok position ∧
        position + core.convert.num.FromU64Bool.from ((sg.flags &&& arrive.SYN) != 0#u8) =
          ok textPosition ∧
        textPosition.val ≤ c.recv.next.val ∧
        c.recv.next.val - textPosition.val < sg.text.val ∧
        ∃ held ∈ TcpLayerSackInv.boardOf ((runsLaw laws).view c.early.rows) c.early.len,
          held.2 = c.recv_cold.early_fin.val ∧
          held.1 ≤ c.recv.next.val + min
            (min (min (sg.text.val - (c.recv.next.val - textPosition.val))
              (c.recv.edge.val - c.recv.next.val))
              (((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val))
            (c.recv_cold.early_fin.val - c.recv.next.val))

/-- The `ProcOut` of a `KeptJoinFw1IssSlice` step, with the premises of
`dataQuietGoPlusStep_of_arms` (proved in
`TcpLayerTopDataArriveOtherGoKeptFinWaitIssStep.otherGoKeptJoinFw1Iss`; passed to the dispatcher
`dataQuietGoPlusStep_of_arms`, which this module cannot import). -/
def OtherGoKeptJoinFw1IssStep : Prop := OtherGoKeptStepOf @KeptJoinFw1IssSlice

/-- FIN-WAIT-1 at SND.UNA = ISS, accepted SYN-free text outside `TailGeometry` on a row that keeps
no FIN of its own is a `KeptJoinFw1IssSlice`: it reaches the retained FIN (proved in
`TcpLayerTopDataArriveOtherGoKeptGeom.fw1IssJoinGeomCase_holds`; passed to the dispatcher
`dataQuietGoPlusStep_of_arms`, which this module cannot import). -/
def Fw1IssJoinGeomCase : Prop :=
  ∀ {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {l : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg} {rs0 : ReceiveState}
    {c c2 c' : conn.Conn Bf Rn} {arv : Arrival} {sg : arrive.Seg} {ack : U64},
    RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc →
    OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0 →
    SegRel sg arv.segment → arv.segment.header.flags.syn = false →
    c.state = .FinWait1 → c.send.una = c.send.iss →
    rxVerd c arv.segment = .accept → c.recv.fin = false →
    ¬ TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg →
    KeptJoinFw1IssSlice laws c c2 c' arv sg ack

/-- FIN-WAIT-2 accepted SYN-free text outside `TailGeometry` on a row that keeps no FIN of its own
is a `KeptJoinFw2Slice`: it reaches the retained FIN (proved in
`TcpLayerTopDataArriveOtherGoKeptGeom.fw2JoinGeomCase_holds`; passed to the dispatcher
`dataQuietGoPlusStep_of_arms`, which this module cannot import). -/
def Fw2JoinGeomCase : Prop :=
  ∀ {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {l : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg} {rs0 : ReceiveState}
    {c c2 c' : conn.Conn Bf Rn} {arv : Arrival} {sg : arrive.Seg} {ack : U64},
    RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc →
    OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0 →
    SegRel sg arv.segment → arv.segment.header.flags.syn = false →
    c.state = .FinWait2 → rxVerd c arv.segment = .accept →
    ¬ TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg →
    KeptJoinFw2Slice laws c c2 c' arv sg ack

/-- FIN-WAIT-1 past our SYN, accepted SYN-free text outside `TailGeometry` on a row that keeps no
FIN of its own is a `KeptJoinFw1QuietSlice`: it reaches the retained FIN (proved in
`TcpLayerTopDataArriveOtherGoKeptGeom.fw1JoinGeomCase_holds`; passed to the dispatcher
`dataQuietGoPlusStep_of_arms`, which this module cannot import). -/
def Fw1JoinGeomCase : Prop :=
  ∀ {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {l : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg} {rs0 : ReceiveState}
    {c c2 c' : conn.Conn Bf Rn} {arv : Arrival} {sg : arrive.Seg} {ack : U64},
    RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc →
    OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0 →
    SegRel sg arv.segment → arv.segment.header.flags.syn = false →
    c.state = .FinWait1 → c.send.iss.val < c.send.una.val →
    rxVerd c arv.segment = .accept → c.recv.fin = false →
    ¬ TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg →
    KeptJoinFw1QuietSlice laws c c2 c' arv sg ack

/-- **The arms of `other_go` cover every open-data `.Go` step** with the verdict accepted or of
the zero-window allowance (the other two verdicts are excluded): by state, verdict and ACK
position. CLOSE-WAIT: `CloseWaitClassSlice`. An ACK of nothing new (on FIN-WAIT-2 every ACK) past
our SYN, accepted with `TailGeometry` or outside the window: `TakesTextQuietSlice`. An advancing
ACK on a row the ACK keeps in its state (`AdvKept`): the SACK entry `EstAdvEntrySlice`, the
ECN-Echo cut `EstAdvCutSlice`, otherwise on FIN-WAIT-1 `FinWait1AdvSlice`, on ESTABLISHED the
dispatcher's advancing producers (`hestAdv`, `hb1`); outside the window on ESTABLISHED
`EstZeroWindowSlice`. Accepted text reaching a retained FIN on ESTABLISHED: `KeptJoinCase`. -/
theorem other_go_unreachable {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState}
    {arv : Arrival} {sg : arrive.Seg} {ack : U64} {nm : Nat}
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hst : IsOpenDataState c.state)
    (geom : EstJoinGeomCase) (geomFw1 : Fw1JoinGeomCase) (geomFw2 : Fw2JoinGeomCase)
    (geomFw1Iss : Fw1IssJoinGeomCase) (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc)
    (hfw1fin : c.state = .FinWait1 → c.recv.fin = false)
    (hseg : SegRel sg arv.segment) (hsyn : arv.segment.header.flags.syn = false)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (hv1 : rxVerd c arv.segment ≠ .rejectSendAck) (hv2 : rxVerd c arv.segment ≠ .dropMissingTs)
    (hestAdv : c.state = .Established → rxVerd c arv.segment = .accept →
      ¬ TcpLayerArrive.KeptFin c → c.send.una.val < ack.val → ¬ advEntered c c2 ack →
      ¬ eceCut c sg → False)
    (hb1 : ¬ (c.state = .Established ∧ TcpLayerArrive.KeptFin c ∧ rxVerd c arv.segment = .accept ∧
      TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg ∧
      c.send.una.val < ack.val ∧ ¬ advEntered c c2 ack ∧ ¬ eceCut c sg))
    (hb2 : ¬ KeptJoinCase laws c c2 c' arv sg ack)
    (hb3 : ¬ CloseWaitClassSlice laws c c2 c' arv sg ack)
    (hzw : ¬ EstZeroWindowSlice laws c c2 c' arv sg ack)
    (hcs : ¬ EstAdvCutSlice laws c c2 c' arv sg ack)
    (htq : ¬ TakesTextQuietSlice laws c c2 c' arv sg ack)
    (hce' : ¬ EstAdvEntrySlice laws c c2 c' arv sg ack)
    (hfa : ¬ FinWait1AdvSlice laws c c2 c' arv sg ack)
    (hq5 : ¬ Fw1IssQuietSlice laws c c2 c' arv sg ack)
    (ha5 : ¬ Fw1IssAdvSlice laws c c2 c' arv sg ack)
    (hmk : ¬ Fw1FinAckedMarkSlice laws c c2 c' arv sg ack)
    (hfwk : ¬ KeptJoinFw1QuietSlice laws c c2 c' arv sg ack)
    (hfw2k : ¬ KeptJoinFw2Slice laws c c2 c' arv sg ack)
    (hfwi : ¬ KeptJoinFw1IssSlice laws c c2 c' arv sg ack) : False := by
  have hverd : rxVerd c arv.segment = .accept ∨ rxVerd c arv.segment = .outsideWindow := by
    cases h0 : rxVerd c arv.segment
    · exact absurd h0 hv1
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact absurd h0 hv2
  have h4 : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait := by
    cases hs : c.state <;> rw [hs] at hst <;>
      first
        | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl))
        | exact Or.inr (Or.inr (Or.inr rfl)) | exact absurd hst (by simp [IsOpenDataState])
  have hiu_nf1 : c.state ≠ .FinWait1 → c.send.iss.val < c.send.una.val := fun hn =>
    TcpLayerTopCloseArrivePeerFinInputs.peerFin_iss_lt_una_of_not_finWait1 hRows hslot env hst hn
  rcases h4 with hE | hF1 | hF2 | hCW
  · -- ESTABLISHED
    have hiu := hiu_nf1 (by rw [hE]; intro h0; cases h0)
    have hk : TcpLayerTopDataGeneralGoTakesText.AdvKept c sg :=
      TcpLayerTopDataGeneralGoTakesText.AdvKept.of_established hE
    have hfk : TcpLayerTopDataGeneralGoTakesText.FinKept c sg :=
      TcpLayerTopDataGeneralGoTakesText.FinKept.of_established hE
    rcases hverd with hacc | hout
    · by_cases tg : TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg
      · by_cases hadv : c.send.una.val < ack.val
        · by_cases hent : advEntered c c2 ack
          · exact hce' ⟨hk, hfk, Or.inl ⟨hacc, tg⟩, hadv, hent⟩
          by_cases hcut : eceCut c sg
          · exact hcs ⟨hk, hfk, Or.inl ⟨hacc, tg⟩, hadv, hent, hcut⟩
          by_cases kf : TcpLayerArrive.KeptFin c
          · exact hb1 ⟨hE, kf, hacc, tg, hadv, hent, hcut⟩
          · exact hestAdv hE hacc kf hadv hent hcut
        · exact htq ⟨Or.inl hE, hiu, Or.inl hadv, Or.inl ⟨hacc, tg⟩⟩
      · by_cases hj : KeptJoinCase laws c c2 c' arv sg ack
        · exact hb2 hj
        · exact absurd (geom hm env hseg hsyn hE hacc (hRows.est_recv_fin at_ c hslot hE) tg) hj
    · by_cases hae : c.send.una.val < ack.val ∧ advEntered c c2 ack
      · exact hce' ⟨hk, hfk, Or.inr hout, hae.1, hae.2⟩
      · exact hzw ⟨hE, hout, hae⟩
  · -- FIN-WAIT-1
    by_cases hbad : rxVerd c arv.segment = .accept ∧
        ¬ TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg
    · by_cases hiu0 : c.send.iss.val < c.send.una.val
      · exact hfwk (geomFw1 hm env hseg hsyn hF1 hiu0 hbad.1 (hfw1fin hF1) hbad.2)
      · exact hfwi (geomFw1Iss hm env hseg hsyn hF1
          (UScalar.eq_of_val_eq (by have := env.iss_le_una; omega)) hbad.1 (hfw1fin hF1) hbad.2)
    have hvc' : (rxVerd c arv.segment = .accept ∧
          TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg) ∨
        rxVerd c arv.segment = .outsideWindow := by
      rcases hverd with hacc | hout
      · exact Or.inl ⟨hacc, Classical.not_not.mp (fun ntg => hbad ⟨hacc, ntg⟩)⟩
      · exact Or.inr hout
    by_cases hiu : c.send.iss.val < c.send.una.val
    · by_cases hadv : c.send.una.val < ack.val
      · by_cases hent : advEntered c c2 ack
        · cases hnacked : TcpLayerTopDataGeneralGoTakesText.finAckedBy c ack
          · have hk : TcpLayerTopDataGeneralGoTakesText.AdvKept c sg := by
              refine ⟨Or.inr hF1, fun _ => fun a ha => ⟨fun _ hna => ?_, fun h2 => ?_⟩,
                Or.inl fun _ => hiu⟩
              · rw [hlift] at ha
                obtain rfl := TcpLayerArrive.ok_inj ha
                exact absurd hadv hna
              · rw [hF1] at h2; cases h2
            have hfk : TcpLayerTopDataGeneralGoTakesText.FinKept c sg := fun a ha _ => by
              rw [hlift] at ha
              obtain rfl := TcpLayerArrive.ok_inj ha
              exact hnacked
            exact hce' ⟨hk, hfk, hvc', hadv, hent⟩
          · exact hmk ⟨hF1, hiu, hadv, hnacked, Or.inl hent, hvc'⟩
        by_cases hcut : eceCut c sg
        · cases hnacked : TcpLayerTopDataGeneralGoTakesText.finAckedBy c ack
          · have hk : TcpLayerTopDataGeneralGoTakesText.AdvKept c sg := by
              refine ⟨Or.inr hF1, fun _ => fun a ha => ⟨fun _ hna => ?_, fun h2 => ?_⟩,
                Or.inl fun _ => hiu⟩
              · rw [hlift] at ha
                obtain rfl := TcpLayerArrive.ok_inj ha
                exact absurd hadv hna
              · rw [hF1] at h2; cases h2
            have hfk : TcpLayerTopDataGeneralGoTakesText.FinKept c sg := fun a ha _ => by
              rw [hlift] at ha
              obtain rfl := TcpLayerArrive.ok_inj ha
              exact hnacked
            exact hcs ⟨hk, hfk, hvc', hadv, hent, hcut⟩
          · exact hmk ⟨hF1, hiu, hadv, hnacked, Or.inr hcut, hvc'⟩
        · exact hfa ⟨hF1, hvc', hiu, hadv, hent, hcut⟩
      · exact htq ⟨Or.inr (Or.inl hF1), hiu, Or.inl hadv, hvc'⟩
    · have hui : c.send.una = c.send.iss :=
        UScalar.eq_of_val_eq (by have := env.iss_le_una; omega)
      by_cases hadv : c.send.una.val < ack.val
      · exact ha5 ⟨hF1, hui, hadv, hvc'⟩
      · exact hq5 ⟨hF1, hui, hadv, hvc'⟩
  · -- FIN-WAIT-2
    have hiu := hiu_nf1 (by rw [hF2]; intro h0; cases h0)
    rcases hverd with hacc | hout
    · by_cases tg : TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg
      · exact htq ⟨Or.inr (Or.inr hF2), hiu, Or.inr hF2, Or.inl ⟨hacc, tg⟩⟩
      · exact hfw2k (geomFw2 hm env hseg hsyn hF2 hacc tg)
    · exact htq ⟨Or.inr (Or.inr hF2), hiu, Or.inr hF2, Or.inr hout⟩
  · exact hb3 hCW


/-- Three arms of `other_go` proved one by one give their union. -/
theorem otherGoKeptStepOf_or3
    {P Q R : (M Bf Rn Rw Ow Ls : Type) → (mem : memory.Memory M Bf Rn Rw Ow Ls) → TcpStorageLaws mem →
      conn.Conn Bf Rn → conn.Conn Bf Rn → conn.Conn Bf Rn → Arrival → arrive.Seg → U64 → Prop}
    {F : (Bf Rn : Type) → conn.Conn Bf Rn → conn.Conn Bf Rn → arrive.Seg → Arrival → Prop}
    (hp : OtherGoKeptStepOf P F) (hq : OtherGoKeptStepOf Q F) (hr : OtherGoKeptStepOf R F) :
    OtherGoKeptStepOf (fun M Bf Rn Rw Ow Ls mem laws c c2 c' arv sg ack =>
      P M Bf Rn Rw Ow Ls mem laws c c2 c' arv sg ack ∨ Q M Bf Rn Rw Ow Ls mem laws c c2 c' arv sg ack ∨
        R M Bf Rn Rw Ow Ls mem laws c c2 c' arv sg ack) F := by
  intro M Bf Rn Rw Ow Ls mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m sg
    bytes netR decoded sack sack_len ce ack hcase
  rcases hcase with hc | hc | hc
  · exact hp hc
  · exact hq hc
  · exact hr hc

/-- **Assemble `DataQuietGoPlusStep`** from the arms proved in the modules this one cannot import
(the `OtherGo*Step` premises) and the sub-obligations of Section 1; no step is left over
(`other_go_unreachable`). -/
theorem dataQuietGoPlusStep_of_arms (keptJoin : OtherGoKeptJoinStep) (closeWait : OtherGoCloseWaitStep)
    (sackEntry : OtherGoEstSackEntryStep) (zeroWindow : OtherGoEstZeroWindowStep)
    (finWaitSame : OtherGoFinWaitSameStep)
    (estCut : OtherGoEstAdvCutStep) (quietCut : OtherGoEstQuietCutStep)
    (takesTextQuiet : OtherGoTakesTextQuietStep)
    (estEntry : OtherGoEstAdvEntryStep)
    (finWait1Adv : OtherGoFinWait1AdvStep)
    (fw1IssQuiet : OtherGoFw1IssQuietStep) (fw1IssAdv : OtherGoFw1IssAdvStep)
    (fw1FinAckedMark : OtherGoFw1FinAckedMarkStep)
    (finWaitKept : OtherGoKeptJoinFw1QuietStep)
    (finWait2Kept : OtherGoKeptJoinFw2Step) (finWaitIss : OtherGoKeptJoinFw1IssStep)
    (estJoinGeom : EstJoinGeomCase) (fw1JoinGeom : Fw1JoinGeomCase) (fw2JoinGeom : Fw2JoinGeomCase)
    (fw1IssJoinGeom : Fw1IssJoinGeomCase) : DataQuietGoPlusStep := by
  intro M Bf Rn Rw Ow Ls mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m sg
    bytes netR decoded sack sack_len ce
    hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 hrec env hnow hrecv hdec hsg hbts harv hrep
    hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2 hrst hsyn hack hfin hingress hact hgo hrun
    hsackArg hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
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
  by_cases hzw : EstZeroWindowSlice laws c c2 c' arv sg ack
  · -- An ESTABLISHED arrival of the zero-window allowance: `OtherGoEstZeroWindowStep`.
    exact zeroWindow hzw hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 hrec env hnow
      hrecv hdec hsg hbts harv hrep hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2
      hrst hsyn hack (FinOk.of_false hfin) hingress hact hgo hrun hlift hsackArg
      hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
  by_cases hbs : EstSackEntrySlice laws c c2 c' arv sg ack
  · -- An ESTABLISHED SACK entry on an ACK of nothing new: `OtherGoEstSackEntryStep`.
    exact sackEntry hbs hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 hrec env hnow
      hrecv hdec hsg hbts harv hrep hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2
      hrst hsyn hack (FinOk.of_false hfin) hingress hact hgo hrun hlift hsackArg
      hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
  by_cases hfw : FinWaitSameSlice laws c c2 c' arv sg ack
  · -- A FIN-WAIT-1 / FIN-WAIT-2 ACK of nothing new: `OtherGoFinWaitSameStep`.
    exact finWaitSame hfw hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 hrec env hnow
      hrecv hdec hsg hbts harv hrep hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2
      hrst hsyn hack (FinOk.of_false hfin) hingress hact hgo hrun hlift hsackArg
      hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
  by_cases hcs : EstAdvCutSlice laws c c2 c' arv sg ack
  · -- An ESTABLISHED advancing ACK with an ECN-Echo cut: `OtherGoEstAdvCutStep`.
    exact estCut hcs hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 hrec env hnow
      hrecv hdec hsg hbts harv hrep hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2
      hrst hsyn hack (FinOk.of_false hfin) hingress hact hgo hrun hlift hsackArg
      hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
  by_cases hcq : EstQuietCutSlice laws c c2 c' arv sg ack
  · -- An ESTABLISHED quiet ACK with an ECN-Echo cut: `OtherGoEstQuietCutStep`.
    exact quietCut hcq hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 hrec env hnow
      hrecv hdec hsg hbts harv hrep hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2
      hrst hsyn hack (FinOk.of_false hfin) hingress hact hgo hrun hlift hsackArg
      hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
  by_cases htq : TakesTextQuietSlice laws c c2 c' arv sg ack
  · -- An ACK of nothing new on a row that takes text: `OtherGoTakesTextQuietStep`.
    exact takesTextQuiet htq hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 hrec env hnow
      hrecv hdec hsg hbts harv hrep hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2
      hrst hsyn hack (FinOk.of_false hfin) hingress hact hgo hrun hlift hsackArg
      hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
  by_cases hce' : EstAdvEntrySlice laws c c2 c' arv sg ack
  · -- An ESTABLISHED advancing ACK that takes the SACK entry: `OtherGoEstAdvEntryStep`.
    exact estEntry hce' hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 hrec env hnow
      hrecv hdec hsg hbts harv hrep hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2
      hrst hsyn hack (FinOk.of_false hfin) hingress hact hgo hrun hlift hsackArg
      hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
  by_cases hfa : FinWait1AdvSlice laws c c2 c' arv sg ack
  · -- A FIN-WAIT-1 advancing ACK short of our FIN: `OtherGoFinWait1AdvStep`.
    exact finWait1Adv hfa hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 hrec env hnow
      hrecv hdec hsg hbts harv hrep hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2
      hrst hsyn hack (FinOk.of_false hfin) hingress hact hgo hrun hlift hsackArg
      hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
  by_cases hfwk : KeptJoinFw1QuietSlice laws c c2 c' arv sg ack
  · -- A FIN-WAIT-1 ACK whose text reaches a retained FIN: `OtherGoKeptJoinFw1QuietStep`.
    exact finWaitKept hfwk hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 hrec env hnow
      hrecv hdec hsg hbts harv hrep hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2
      hrst hsyn hack (FinOk.of_false hfin) hingress hact hgo hrun hlift hsackArg
      hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
  by_cases hfw2k : KeptJoinFw2Slice laws c c2 c' arv sg ack
  · -- A FIN-WAIT-2 step whose text reaches a retained FIN: `OtherGoKeptJoinFw2Step`.
    exact finWait2Kept hfw2k hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 hrec env hnow
      hrecv hdec hsg hbts harv hrep hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2
      hrst hsyn hack (FinOk.of_false hfin) hingress hact hgo hrun hlift hsackArg
      hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
  by_cases hfwi : KeptJoinFw1IssSlice laws c c2 c' arv sg ack
  · -- FIN-WAIT-1 at SND.UNA = ISS whose text reaches a retained FIN: `OtherGoKeptJoinFw1IssStep`.
    exact finWaitIss hfwi hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 hrec env hnow
      hrecv hdec hsg hbts harv hrep hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2
      hrst hsyn hack (FinOk.of_false hfin) hingress hact hgo hrun hlift hsackArg
      hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
  by_cases hq5 : Fw1IssQuietSlice laws c c2 c' arv sg ack
  · -- FIN-WAIT-1 at SND.UNA = ISS, an ACK of nothing new: `OtherGoFw1IssQuietStep`.
    exact fw1IssQuiet hq5 hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 hrec env hnow
      hrecv hdec hsg hbts harv hrep hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2
      hrst hsyn hack (FinOk.of_false hfin) hingress hact hgo hrun hlift hsackArg
      hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
  by_cases ha5 : Fw1IssAdvSlice laws c c2 c' arv sg ack
  · -- FIN-WAIT-1 at SND.UNA = ISS, an ACK of our SYN (and FIN): `OtherGoFw1IssAdvStep`.
    exact fw1IssAdv ha5 hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 hrec env hnow
      hrecv hdec hsg hbts harv hrep hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2
      hrst hsyn hack (FinOk.of_false hfin) hingress hact hgo hrun hlift hsackArg
      hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
  by_cases hmk : Fw1FinAckedMarkSlice laws c c2 c' arv sg ack
  · -- FIN-WAIT-1, the ACK covers our FIN with a SACK entry or an ECN-Echo cut:
    -- `OtherGoFw1FinAckedMarkStep`.
    exact fw1FinAckedMark hmk hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 hrec env hnow
      hrecv hdec hsg hbts harv hrep hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2
      hrst hsyn hack (FinOk.of_false hfin) hingress hact hgo hrun hlift hsackArg
      hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
  by_cases hbase : c.state = .Established ∧ c.recv.fin = false ∧ ¬ TcpLayerArrive.KeptFin c ∧
      rxVerd c arv.segment = .accept
  · obtain ⟨hest, hrfin, hnoKept, hverd⟩ := hbase
    have hkiss : TcpLayerTopDataGeneralGoTakesText.TextIss c := fun hn => absurd hest hn
    have hft : HasFourTuple c.state := by rw [hest]; trivial
    by_cases hadv_slice : c.send.una.val < ack.val ∧ ¬ advEntered c c2 ack ∧ ¬ eceCut c sg
    · obtain ⟨hadv, hno_ent, hncut⟩ := hadv_slice
      have hreact : ∀ q (optUrg : Option Nat),
          AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
            (openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c) q
              (sampOf c sg.stamps ack tv))
            m (rttOf c sg.stamps ack tv) optUrg
            (some ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩)
            false := by
        by_cases hfast : c.congestion.recovery = .Fast
        · obtain ⟨tailCong, tailSend, tailFour⟩ := tail_ack_keep_of_geometry hRows hslot hmatch0 env
            hseg hrst hsyn hack hgo hrun (TcpLayerTopDataGeneralGoTakesText.AdvKept.of_established hest) hrfin (Or.inl hnoKept) (TcpLayerTopDataGeneralGoTakesText.FinUntaken.of_false hfin) (Or.inl hverd) hbytes
          exact fun q optUrg => TcpLayerTopDataArriveQuietResidual.adv_fast_reaction_ok_any hrel hR hRows hslot hcs_nm hmatch0 hrec env hnow hseg hrst hsyn hack hnet hdst hsrc hrr hgo tailCong tailSend (TcpLayerTopCloseArrivePeerFinInputs.peerFin_iss_lt_una_of_not_finWait1 hRows hslot env (by simp [IsOpenDataState, hest]) (by rw [hest]; intro h0; cases h0)) hlift hadv htv hfast hno_ent
        obtain ⟨tailCong, tailSend, tailFour⟩ := tail_ack_keep_of_geometry hRows hslot hmatch0 env
          hseg hrst hsyn hack hgo hrun (TcpLayerTopDataGeneralGoTakesText.AdvKept.of_established hest) hrfin (Or.inl hnoKept) (TcpLayerTopDataGeneralGoTakesText.FinUntaken.of_false hfin) (Or.inl hverd) hbytes
        exact fun q optUrg => TcpLayerTopDataArriveQuietResidual.adv_open_reaction_ok_any optUrg hrel hR hRows hslot hcs_nm hmatch0 hrec env hnow hseg hrst hsyn hack hnet hdst hsrc hrr hgo tailCong tailSend (TcpLayerTopCloseArrivePeerFinInputs.peerFin_iss_lt_una_of_not_finWait1 hRows hslot env (by simp [IsOpenDataState, hest]) (by rw [hest]; intro h0; cases h0)) hlift hadv htv hfast hno_ent hncut
      subst hbts
      have hni : ¬ TcpLayerTopDataGeneralGoTakesText.IssAdv c sg := TcpLayerTopDataGeneralGoTakesText.IssAdv.not_of_established hest
      obtain ⟨c5, c6, hout, _⟩ := est_adv_procOut_no_cut (s' := s')
        hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hdec hsg rfl hrep hdisc
        hce (fun h _ => hce_back h) hnet hloc hdst hsrc hret_imp hingress hrst hsyn hack (TcpLayerTopDataGeneralGoTakesText.FinUntaken.of_false hfin) (TcpLayerTopDataGeneralGoTakesText.AdvKept.of_established hest) hrfin
        (Or.inl hnoKept) (TcpLayerTopDataGeneralGo.noKeptHistory (tcpLocalConfigOf config.receive_bytes key) hnoKept)
        (Or.inl hverd) hgo hrun hlift hadv htv hno_ent hncut hs_le hc_le hreact
      exact ⟨ce && ecnOn c, _, _, _, _, _, hout⟩
    · by_cases quietSlice : (ack.val < c.send.una.val ∨
          (arv.segment.header.ack = UInt32.ofNat c.send.una.val ∧
            ¬ (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
              TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window))) ∧
          c2.congestion.recovery = c.congestion.recovery ∧
          c2.send_cold.ep_seg_sent = c.send_cold.ep_seg_sent ∧ ¬ eceCut c sg
      · obtain ⟨whichAck, hrecKept, hsentKept, hncut⟩ := quietSlice
        obtain ⟨hnoadv, guard⟩ := quiet_slice_noadv_guard env hseg hlift (whichAck_weak whichAck)
        have hretrans : ∀ u : Option Nat,
            let x := openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c)
              (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len)) none
            let rs := quietReaction c c' c.now.val (decide (eceCut c sg))
            c.send.una.val < c.send.max.val →
              Fld.retrans_sync.holds (bufLaw laws) (runsLaw laws)
                (l ++ procEv (slotRecordId at_ c) inc.pair x m ::
                  ((match u with
                    | none => []
                    | some n => [.queueReport (slotRecordId at_ c) x.t (.urgent n)] :
                        List (CallsEv Msg)) ++
                    rs.map (reactCall (slotRecordId at_ c))))
                (slotRecordId at_ c') c'
                (procInc inc (Entry.received x m ::
                  (optEntry u (fun n => Entry.report x.t (.urgent n)) ++ rs))) :=
          fun u _ =>
            same_ack_retrans_sync_any (hkiss := hkiss) hR hRows hslot hcs_nm hmatch0 env hseg hrst hsyn hack hgo
              hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) (TcpLayerTopDataGeneralGoTakesText.FinUntaken.of_false hfin) (Or.inl hverd) hbytes hnoadv rfl rfl rfl
              (fun e he => quietEntry_react (urgent_quiet_entries _ u _
                (quietReaction_quiet c c' c.now.val (decide (eceCut c sg))) e he))
        subst hbts
        obtain ⟨u, _, hout, _⟩ := est_same_ack_quiet_no_eceCut_procOut (s' := s')
          hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hdec hsg harv hdisc
          hce (fun h _ => hce_back h) hnet hloc hdst hsrc hret_imp hrr hingress hrst hsyn hack (TcpLayerTopDataGeneralGoTakesText.FinUntaken.of_false hfin)
          (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept)
          (TcpLayerTopDataGeneralGo.noKeptHistory (tcpLocalConfigOf config.receive_bytes key) hnoKept)
          (Or.inl hverd) hnoadv hgo hrun (fun h _ => guard h) hrecKept (Or.inl hsentKept) hncut hs_le
          hc_le (by
            simp only [TcpLayerTopDataGeneralGoHost.slot_keeps_no_fin hRows hslot hmatch0 env hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin hfin (Or.inl hverd) hbytes hnoKept, Option.toList, List.append_nil]
            exact hretrans)
        exact ⟨ce && ecnOn c, _, none, _, _, u, hout⟩
      · by_cases hak : arv.segment.header.ack = UInt32.ofNat c.send.una.val
        · by_cases hthird : sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
              TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window
          · -- the third duplicate ACK, with or without URG
            subst hbts
            obtain ⟨u, _, hout, _⟩ := est_same_ack_third_procOut_from_row (hkiss := hkiss) (s' := s')
              hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hdec hsg harv hdisc
              hce (fun h _ => hce_back h) hnet hloc hdst hsrc hret_imp hrr hingress hrst hsyn hack hfin (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest)
              hrfin (Or.inl hnoKept)
              (TcpLayerTopDataGeneralGo.noKeptHistory (tcpLocalConfigOf config.receive_bytes key) hnoKept)
              (Or.inl hverd) hak hgo hrun hthird hs_le hc_le
            exact ⟨ce && ecnOn c, _, none, _, _, u, hout⟩
          · by_cases hsame_kept : c2.congestion.recovery = c.congestion.recovery ∧
                c2.send_cold.ep_seg_sent = c.send_cold.ep_seg_sent
            · have hnc : ¬ ¬ eceCut c sg := fun noCut =>
                quietSlice ⟨Or.inr ⟨hak, hthird⟩, hsame_kept.1, hsame_kept.2, noCut⟩
              exact absurd ⟨hest, hverd, Or.inl hnoKept, Or.inr ⟨hak, hthird, hsame_kept.1⟩,
                Classical.not_not.mp hnc⟩ hcq
            · by_cases hround : c2.congestion.recovery = c.congestion.recovery ∧ ¬ eceCut c sg
              · -- SEG.ACK = SND.UNA, not the third duplicate ACK, the recovery state kept, no
                -- ECN-Echo cut, the round's send count changed: in fast recovery the duplicate
                -- stage ends the round only on time, under SACK repair (`same_ack_congestion`'s
                -- last conjunct), and SACK repair means SACK agreed; the quiet same-ACK producer
                obtain ⟨hrecKept, hncut⟩ := hround
                obtain ⟨hnoadv, guard⟩ := quiet_slice_noadv_guard env hseg hlift (whichAck_weak (Or.inr ⟨hak, hthird⟩))
                have hackEq : ack = c.send.una := by
                  obtain ⟨lifted, run, _, exactAck⟩ :=
                    TcpLayerTopDataGeneralGoReact.same_ack_lift (bufLaw laws) (runsLaw laws) env hseg
                      hnoadv
                  rw [hlift] at run
                  exact (TcpLayerArrive.ok_inj run).trans (exactAck.mp hak)
                have hlim : c.send.una.val < seq.LIMIT.val :=
                  Nat.lt_of_le_of_lt env.una_le_max env.max_lim
                obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, sameRound, _⟩ :=
                  TcpLayerTopDataGeneralGoReactCong.same_ack_congestion
                    (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
                    (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) env.sacked hlim
                    env.cong env.cold (Nat.le_trans env.iss_lo env.iss_le_una)
                    (Nat.le_of_lt env.max_lim) (Or.inl hest) hgo hlift
                    (Nat.le_of_eq (congrArg UScalar.val hackEq))
                have hsent := sameRound hackEq hrecKept (hmatch0.repair_sack_sync hft)
                have hretrans : ∀ u : Option Nat,
                    let x := openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c)
                      (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len)) none
                    let rs := quietReaction c c' c.now.val (decide (eceCut c sg))
                    c.send.una.val < c.send.max.val →
                      Fld.retrans_sync.holds (bufLaw laws) (runsLaw laws)
                        (l ++ procEv (slotRecordId at_ c) inc.pair x m ::
                          ((match u with
                            | none => []
                            | some n => [.queueReport (slotRecordId at_ c) x.t (.urgent n)] :
                                List (CallsEv Msg)) ++
                            rs.map (reactCall (slotRecordId at_ c))))
                        (slotRecordId at_ c') c'
                        (procInc inc (Entry.received x m ::
                          (optEntry u (fun n => Entry.report x.t (.urgent n)) ++ rs))) :=
                  fun u _ =>
                    same_ack_retrans_sync_any (hkiss := hkiss) hR hRows hslot hcs_nm hmatch0 env hseg hrst hsyn hack hgo
                      hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) (TcpLayerTopDataGeneralGoTakesText.FinUntaken.of_false hfin) (Or.inl hverd) hbytes hnoadv rfl rfl rfl
                      (fun e he => quietEntry_react (urgent_quiet_entries _ u _
                        (quietReaction_quiet c c' c.now.val (decide (eceCut c sg))) e he))
                subst hbts
                obtain ⟨u, _, hout, _⟩ := est_same_ack_quiet_no_eceCut_procOut (s' := s')
                  hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hdec hsg harv hdisc
                  hce (fun h _ => hce_back h) hnet hloc hdst hsrc hret_imp hrr hingress hrst hsyn hack (TcpLayerTopDataGeneralGoTakesText.FinUntaken.of_false hfin)
                  (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept)
                  (TcpLayerTopDataGeneralGo.noKeptHistory (tcpLocalConfigOf config.receive_bytes key)
                    hnoKept)
                  (Or.inl hverd) hnoadv hgo hrun (fun h _ => guard h) hrecKept hsent hncut hs_le
                  hc_le (by
                    simp only [TcpLayerTopDataGeneralGoHost.slot_keeps_no_fin hRows hslot hmatch0 env hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin hfin (Or.inl hverd) hbytes hnoKept, Option.toList,
                      List.append_nil]
                    exact hretrans)
                exact ⟨ce && ecnOn c, _, none, _, _, u, hout⟩
              · exact (other_go_unreachable hRows hslot env hst estJoinGeom fw1JoinGeom fw2JoinGeom fw1IssJoinGeom hmatch0 hrec.2.1.recv_fin_state.2 hseg hsyn hlift hv1 hv2
                  (fun _ _ _ ha hn hc => hadv_slice ⟨ha, hn, hc⟩) (fun ⟨_, k, _⟩ => hnoKept k)
                  (fun hk => by rcases hk with ⟨_, k, _⟩ | ⟨_, k, _⟩ | ⟨_, k, _⟩ <;> exact hnoKept k)
                  (fun hcw => absurd (hest.symm.trans hcw) (by intro h0; cases h0))
                  hzw hcs htq hce' hfa hq5 ha5 hmk hfwk hfw2k hfwi).elim
        · exact (other_go_unreachable hRows hslot env hst estJoinGeom fw1JoinGeom fw2JoinGeom fw1IssJoinGeom hmatch0 hrec.2.1.recv_fin_state.2 hseg hsyn hlift hv1 hv2
            (fun _ _ _ ha hn hc => hadv_slice ⟨ha, hn, hc⟩) (fun ⟨_, k, _⟩ => hnoKept k)
            (fun hk => by rcases hk with ⟨_, k, _⟩ | ⟨_, k, _⟩ | ⟨_, k, _⟩ <;> exact hnoKept k)
            (fun hcw => absurd (hest.symm.trans hcw) (by intro h0; cases h0))
            hzw hcs htq hce' hfa hq5 ha5 hmk hfwk hfw2k hfwi).elim
  · by_cases hbq : c.state = .Established ∧ TcpLayerArrive.KeptFin c ∧ rxVerd c arv.segment = .accept ∧
          TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg ∧
          (ack.val < c.send.una.val ∨
            (arv.segment.header.ack = UInt32.ofNat c.send.una.val ∧
              ¬ (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
                TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window))) ∧
          c2.congestion.recovery = c.congestion.recovery ∧
          (c2.send_cold.ep_seg_sent = c.send_cold.ep_seg_sent ∨ ack.val = c.send.una.val) ∧
          ¬ eceCut c sg
    · -- A retained FIN, a quiet ACK of nothing new without an ECN-Echo cut, and text that stops
      -- before the FIN's run or no text (`TailGeometry`): the quiet same-ACK producer. The
      -- round's send count is kept, or SEG.ACK = SND.UNA with recovery kept: then
      -- The same-ACK frame reads the round (`SackRoundRead`).
      obtain ⟨hest, kept, hverd, geom, whichAck, hrecKept, hsentOr, hncut⟩ := hbq
      have hkiss : TcpLayerTopDataGeneralGoTakesText.TextIss c := fun hn => absurd hest hn
      have hrfin : c.recv.fin = false := hRows.est_recv_fin at_ c hslot hest
      have hft : HasFourTuple c.state := by rw [hest]; trivial
      have hsent : TcpLayerTopDataGeneralGoReactCong.SackRoundRead c c2 := by
        rcases hsentOr with hsentKept | hav
        · exact Or.inl hsentKept
        · have hackEq : ack = c.send.una := UScalar.eq_of_val_eq hav
          have hlim : c.send.una.val < seq.LIMIT.val :=
            Nat.lt_of_le_of_lt env.una_le_max env.max_lim
          obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, sameRound, _⟩ :=
            TcpLayerTopDataGeneralGoReactCong.same_ack_congestion
              (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
              (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) env.sacked hlim
              env.cong env.cold (Nat.le_trans env.iss_lo env.iss_le_una)
              (Nat.le_of_lt env.max_lim) (Or.inl hest) hgo hlift
              (Nat.le_of_eq (congrArg UScalar.val hackEq))
          exact sameRound hackEq hrecKept (hmatch0.repair_sack_sync hft)
      obtain ⟨hnoadv, guard⟩ := quiet_slice_noadv_guard env hseg hlift (whichAck_weak whichAck)
      obtain ⟨net0, -, -, het0⟩ := (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc
        (by rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _))
      subst hbts
      obtain ⟨u, _, hout, _⟩ := est_same_ack_quiet_no_eceCut_procOut (s' := s')
        hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hdec hsg harv hdisc
        hce (fun h _ => hce_back h) hnet hloc hdst hsrc hret_imp hrr hingress hrst hsyn hack (TcpLayerTopDataGeneralGoTakesText.FinUntaken.of_false hfin)
        (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin geom (fun _ => het0.2.2.2.2.1) (Or.inl hverd) hnoadv hgo hrun (fun h _ => guard h) hrecKept hsent
        hncut hs_le hc_le
        (fun u _ =>
          same_ack_retrans_sync_any (hkiss := hkiss) hR hRows hslot hcs_nm hmatch0 env hseg hrst hsyn hack hgo
            hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin geom (TcpLayerTopDataGeneralGoTakesText.FinUntaken.of_false hfin) (Or.inl hverd) hbytes hnoadv rfl rfl rfl
            (fun e he => quietEntry_react (urgent_quiet_entries _ u _
              (quietReaction_quiet c c' c.now.val (decide (eceCut c sg))) e he)))
      exact ⟨ce && ecnOn c, _, none, _, _, u, hout⟩
    · by_cases hbt : c.state = .Established ∧ TcpLayerArrive.KeptFin c ∧ rxVerd c arv.segment = .accept ∧
            TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg ∧
            arv.segment.header.ack = UInt32.ofNat c.send.una.val ∧
            sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
            TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window
      · -- A retained FIN and the third duplicate ACK (no text at RCV.NXT, URG clear):
        -- the third-duplicate producer.
        obtain ⟨hest, -, hverd, geom, hak, hthird⟩ := hbt
        have hkiss : TcpLayerTopDataGeneralGoTakesText.TextIss c := fun hn => absurd hest hn
        have hrfin : c.recv.fin = false := hRows.est_recv_fin at_ c hslot hest
        obtain ⟨net0, -, -, het0⟩ := (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc
          (by rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _))
        subst hbts
        obtain ⟨u, _, hout, _⟩ := est_same_ack_third_procOut_from_row (hkiss := hkiss) (s' := s')
          hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hdec hsg harv hdisc
          hce (fun h _ => hce_back h) hnet hloc hdst hsrc hret_imp hrr hingress hrst hsyn hack hfin
          (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest)
          hrfin geom (fun _ => het0.2.2.2.2.1) (Or.inl hverd) hak hgo hrun hthird hs_le hc_le
        exact ⟨ce && ecnOn c, _, none, _, _, u, hout⟩
      · by_cases hb1 : (c.state = .Established ∧ TcpLayerArrive.KeptFin c ∧ rxVerd c arv.segment = .accept ∧
              TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg ∧
              c.send.una.val < ack.val ∧ ¬ advEntered c c2 ack ∧ ¬ eceCut c sg)
        · -- A retained FIN and an advancing ACK without SACK entry or ECN-Echo cut, the text
          -- stopping before the FIN's run, lying off RCV.NXT or empty (`TailGeometry`), URG set or clear: the
          -- advancing producer.
          obtain ⟨hest, -, hverd, geom, hadv, hno_ent, hncut⟩ := hb1
          have hkiss : TcpLayerTopDataGeneralGoTakesText.TextIss c := fun hn => absurd hest hn
          have hrfin : c.recv.fin = false := hRows.est_recv_fin at_ c hslot hest
          obtain ⟨net0, -, -, het0⟩ := (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc
            (by rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _))
          have hreact : ∀ q (optUrg : Option Nat),
              AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
                (openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c) q
                  (sampOf c sg.stamps ack tv))
                m (rttOf c sg.stamps ack tv) optUrg
                (some ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩)
                false := by
            by_cases hfast : c.congestion.recovery = .Fast
            · obtain ⟨tailCong, tailSend, tailFour⟩ := tail_ack_keep_of_geometry hRows hslot hmatch0 env
                hseg hrst hsyn hack hgo hrun (TcpLayerTopDataGeneralGoTakesText.AdvKept.of_established hest) hrfin geom (TcpLayerTopDataGeneralGoTakesText.FinUntaken.of_false hfin) (Or.inl hverd) hbytes
              exact fun q optUrg => TcpLayerTopDataArriveQuietResidual.adv_fast_reaction_ok_any hrel hR hRows hslot hcs_nm hmatch0 hrec env hnow hseg hrst hsyn hack hnet hdst hsrc hrr hgo tailCong tailSend (TcpLayerTopCloseArrivePeerFinInputs.peerFin_iss_lt_una_of_not_finWait1 hRows hslot env (by simp [IsOpenDataState, hest]) (by rw [hest]; intro h0; cases h0)) hlift hadv htv hfast hno_ent
            obtain ⟨tailCong, tailSend, tailFour⟩ := tail_ack_keep_of_geometry hRows hslot hmatch0 env
              hseg hrst hsyn hack hgo hrun (TcpLayerTopDataGeneralGoTakesText.AdvKept.of_established hest) hrfin geom (TcpLayerTopDataGeneralGoTakesText.FinUntaken.of_false hfin) (Or.inl hverd) hbytes
            exact fun q optUrg => TcpLayerTopDataArriveQuietResidual.adv_open_reaction_ok_any optUrg hrel hR hRows hslot hcs_nm hmatch0 hrec env hnow hseg hrst hsyn hack hnet hdst hsrc hrr hgo tailCong tailSend (TcpLayerTopCloseArrivePeerFinInputs.peerFin_iss_lt_una_of_not_finWait1 hRows hslot env (by simp [IsOpenDataState, hest]) (by rw [hest]; intro h0; cases h0)) hlift hadv htv hfast hno_ent hncut
          subst hbts
          have hni : ¬ TcpLayerTopDataGeneralGoTakesText.IssAdv c sg := TcpLayerTopDataGeneralGoTakesText.IssAdv.not_of_established hest
          obtain ⟨c5, c6, hout, _⟩ := est_adv_procOut_no_cut (s' := s')
            hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hdec hsg rfl hrep hdisc
            hce (fun h _ => hce_back h) hnet hloc hdst hsrc hret_imp hingress hrst hsyn hack (TcpLayerTopDataGeneralGoTakesText.FinUntaken.of_false hfin) (TcpLayerTopDataGeneralGoTakesText.AdvKept.of_established hest) hrfin
            geom (fun _ => het0.2.2.2.2.1) (Or.inl hverd) hgo hrun hlift hadv htv hno_ent hncut hs_le hc_le
            hreact
          exact ⟨ce && ecnOn c, _, _, _, _, _, hout⟩
        · by_cases hb2 : KeptJoinCase laws c c2 c' arv sg ack
          · exact keptJoin hb2 hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 hrec env hnow
              hrecv hdec hsg hbts harv hrep hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2
              hrst hsyn hack (FinOk.of_false hfin) hingress hact hgo hrun hlift hsackArg
              hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
          · by_cases hb3 : CloseWaitClassSlice laws c c2 c' arv sg ack
            · exact closeWait hb3 hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 hrec env hnow
                hrecv hdec hsg hbts harv hrep hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2
                hrst hsyn hack (FinOk.of_false hfin) hingress hact hgo hrun hlift hsackArg
                hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
            · exact (other_go_unreachable hRows hslot env hst estJoinGeom fw1JoinGeom fw2JoinGeom fw1IssJoinGeom hmatch0 hrec.2.1.recv_fin_state.2 hseg hsyn hlift hv1 hv2
                (fun hE hacc nk _ _ _ => hbase ⟨hE, hRows.est_recv_fin at_ c hslot hE, nk, hacc⟩)
                hb1 hb2 hb3 hzw hcs htq hce' hfa hq5 ha5 hmk hfwk hfw2k hfwi).elim

section Producers

variable {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **Direct `TcpTopInvPlus` discharge of `dataQuietEst`** from the proved arms. -/
theorem dataQuietEst_plus_of_arms (keptJoin : OtherGoKeptJoinStep) (closeWait : OtherGoCloseWaitStep)
    (sackEntry : OtherGoEstSackEntryStep) (zeroWindow : OtherGoEstZeroWindowStep)
    (finWaitSame : OtherGoFinWaitSameStep)
    (estCut : OtherGoEstAdvCutStep) (quietCut : OtherGoEstQuietCutStep)
    (takesTextQuiet : OtherGoTakesTextQuietStep)
    (estEntry : OtherGoEstAdvEntryStep)
    (finWait1Adv : OtherGoFinWait1AdvStep)
    (fw1IssQuiet : OtherGoFw1IssQuietStep) (fw1IssAdv : OtherGoFw1IssAdvStep)
    (fw1FinAckedMark : OtherGoFw1FinAckedMarkStep)
    (finWaitKept : OtherGoKeptJoinFw1QuietStep)
    (finWait2Kept : OtherGoKeptJoinFw2Step) (finWaitIss : OtherGoKeptJoinFw1IssStep)
    (estJoinGeom : EstJoinGeomCase) (fw1JoinGeom : Fw1JoinGeomCase) (fw2JoinGeom : Fw2JoinGeomCase)
    (fw1IssJoinGeom : Fw1IssJoinGeomCase) :
    ∀ {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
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
    (dataQuietGoPlusStep_of_arms keptJoin closeWait sackEntry zeroWindow finWaitSame estCut quietCut
      takesTextQuiet estEntry finWait1Adv fw1IssQuiet fw1IssAdv fw1FinAckedMark finWaitKept finWait2Kept finWaitIss estJoinGeom fw1JoinGeom fw2JoinGeom fw1IssJoinGeom)

/-- **Direct `TcpTopInvPlus` discharge of `dataQuietOther`** (`FinWait1`, `FinWait2`,
`CloseWait`) from the proved arms. -/
theorem dataQuietOther_plus_of_arms (keptJoin : OtherGoKeptJoinStep) (closeWait : OtherGoCloseWaitStep)
    (sackEntry : OtherGoEstSackEntryStep) (zeroWindow : OtherGoEstZeroWindowStep)
    (finWaitSame : OtherGoFinWaitSameStep)
    (estCut : OtherGoEstAdvCutStep) (quietCut : OtherGoEstQuietCutStep)
    (takesTextQuiet : OtherGoTakesTextQuietStep)
    (estEntry : OtherGoEstAdvEntryStep)
    (finWait1Adv : OtherGoFinWait1AdvStep)
    (fw1IssQuiet : OtherGoFw1IssQuietStep) (fw1IssAdv : OtherGoFw1IssAdvStep)
    (fw1FinAckedMark : OtherGoFw1FinAckedMarkStep)
    (finWaitKept : OtherGoKeptJoinFw1QuietStep)
    (finWait2Kept : OtherGoKeptJoinFw2Step) (finWaitIss : OtherGoKeptJoinFw1IssStep)
    (estJoinGeom : EstJoinGeomCase) (fw1JoinGeom : Fw1JoinGeomCase) (fw2JoinGeom : Fw2JoinGeomCase)
    (fw1IssJoinGeom : Fw1IssJoinGeomCase) :
    ∀ {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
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
    (dataQuietGoPlusStep_of_arms keptJoin closeWait sackEntry zeroWindow finWaitSame estCut quietCut
      takesTextQuiet estEntry finWait1Adv fw1IssQuiet fw1IssAdv fw1FinAckedMark finWaitKept finWait2Kept finWaitIss estJoinGeom fw1JoinGeom fw2JoinGeom fw1IssJoinGeom)

/-- **End-to-end `DataArrivePlus` producer over `TcpTopInvPlus`** from `dataDuePlus` and
the proved arms. -/
theorem dataArrive_plus_of_due_and_arms
    (dataDuePlus : ∀ {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopInvPlus mem laws config key s l h →
      ∀ at_ row, TargetsRow mem s b at_ row false → IsOpenDataState row.state →
      (row.timers.wake.val ≤ (effNow s now).val ∧ row.timers.wake.val < seq.FAR.val) →
      ArriveObl mem laws config key s l h now b)
    (keptJoin : OtherGoKeptJoinStep)
    (closeWait : OtherGoCloseWaitStep) (sackEntry : OtherGoEstSackEntryStep)
    (zeroWindow : OtherGoEstZeroWindowStep)
    (finWaitSame : OtherGoFinWaitSameStep)
    (estCut : OtherGoEstAdvCutStep) (quietCut : OtherGoEstQuietCutStep)
    (takesTextQuiet : OtherGoTakesTextQuietStep)
    (estEntry : OtherGoEstAdvEntryStep)
    (finWait1Adv : OtherGoFinWait1AdvStep)
    (fw1IssQuiet : OtherGoFw1IssQuietStep) (fw1IssAdv : OtherGoFw1IssAdvStep)
    (fw1FinAckedMark : OtherGoFw1FinAckedMarkStep)
    (finWaitKept : OtherGoKeptJoinFw1QuietStep)
    (finWait2Kept : OtherGoKeptJoinFw2Step) (finWaitIss : OtherGoKeptJoinFw1IssStep)
    (estJoinGeom : EstJoinGeomCase) (fw1JoinGeom : Fw1JoinGeomCase) (fw2JoinGeom : Fw2JoinGeomCase)
    (fw1IssJoinGeom : Fw1IssJoinGeomCase) :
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
      (dataQuietGoPlusStep_of_arms keptJoin closeWait sackEntry zeroWindow finWaitSame estCut quietCut
      takesTextQuiet estEntry finWait1Adv fw1IssQuiet fw1IssAdv fw1FinAckedMark finWaitKept finWait2Kept finWaitIss estJoinGeom fw1JoinGeom fw2JoinGeom fw1IssJoinGeom)

end Producers

#print axioms retrans_timer_ge_lastSend_of_timer_eq
#print axioms same_ack_retrans_sync_of_no_flight
#print axioms third_budget_of_gt_one
#print axioms not_fast2_of_not_fast_and_not_advEntered
#print axioms adv_cc_ack_of_no_eceCut
#print axioms ccAck_frame
#print axioms adv_record_ca_cubic
#print axioms record_repair_cubic
#print axioms adv_cubic_record
#print axioms same_ack_no_eceCut_not_fast_cong_eq
#print axioms same_ack_no_eceCut_not_fast_quietReaction_nil
#print axioms est_same_ack_quiet_step_and_latch_of_no_eceCut
#print axioms est_same_ack_quiet_no_eceCut_procOut
#print axioms same_ack_rtimer_armed_of_finite
#print axioms zeroWindowRegime_of_peerAckWindow_zero
#print axioms retrans_obs_append_quiet
#print axioms sameStall_append_quiet
#print axioms sameStall_snoc_received
#print axioms same_ack_retrans_walk
#print axioms same_ack_retrans_fields
#print axioms zeroWindowRegime_of_row_snd_sync
#print axioms same_ack_retrans_sync_any
#print axioms est_same_ack_third_procOut_from_row
#print axioms est_adv_procOut_no_cut
#print axioms rxVerd_accept_or_outsideWindow
#print axioms outsideWindow_zeroWindow_of_actionOk
#print axioms open_go_missingStamp_and_checksPass
#print axioms receiveQueueOk_of_untaken_or_nil
#print axioms open_data_peerFinSeq_isSome_eq_recv_fin
#print axioms open_data_ourFinAcked_eq
#print axioms open_data_crossingAckCompatible
#print axioms other_go_procOut_of_procRowOk
#print axioms dataQuietGoPlusStep_of_arms
#print axioms dataQuietEst_plus_of_arms
#print axioms dataQuietOther_plus_of_arms
#print axioms dataArrive_plus_of_due_and_arms

section RunVerdict

variable {M Bf Rn Rw Ow Ls : Type}
  {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-- The run of an arrival outside the receive window is the run with `ce = false`
(`aogw_ce_untaken`): the receive test does not accept it. -/
theorem run_ce_false {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {c c2 : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv lwB lwE c a p rs) {sg : arrive.Seg} {seg : Segment} (hseg : SegRel sg seg)
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {ce : Bool} {reply : arrive.Reply} {c' : conn.Conn B E}
    (hrst : seg.header.flags.rst = false) (hsyn : seg.header.flags.syn = false)
    (hack : seg.header.flags.ack = true)
    (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c seg false) (hout : TcpLayerTopDataGeneralRx.rxInWin c seg = false)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c')) :
    arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len false =
      ok (reply, c') := by
  obtain ⟨hm', hpass, hAcc⟩ := TcpLayerTopDataGeneralGo.go_checks_any lwB lwE env hseg hrst hsyn hverd
  have hfl : seg.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  obtain ⟨L, W, isAcc, -, -, -, -, hL, hW, hacc, -⟩ :=
    TcpLayerTopDataGeneralGo.aogw_go_tail_shape iR iM eR eM c sg bytes sack sack_len ce
      reply c' c2 hrun hr' hm' hpass hsyn' hack' hgo
  have hA : isAcc = false := (hAcc L W isAcc hL hW hacc).trans hout
  subst hA
  rw [← TcpLayerTopDataGeneralGo.aogw_ce_untaken iR iM eR eM c sg bytes sack sack_len ce hL
    hW hacc]
  exact hrun

#print axioms run_ce_false

/-- **The run and verdict of an accepted arrival with `TailGeometry`, or of one outside the window
under the zero-window allowance**: accepted, the run itself; outside the window, `ActionOk` forces
RCV.WND = 0 (`outsideWindow_zeroWindow_of_actionOk`), so no FIN is retained and the run is the one
with `ce = false` (`run_ce_false`, RFC 3168 section 6.1.5: the CE mark of an unacceptable segment
is not taken). -/
theorem run_of_verdict_case
    {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState}
    {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hce : ce = true → arv.ce = true)
    (hce_back : arv.ce = true → c.agreed.ecn = .On → ce = true)
    (hact : ∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
      (openRx c c.now.val bts arv .process ceHon q samp))
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hverdCase : (rxVerd c arv.segment = .accept ∧
        TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg) ∨
      rxVerd c arv.segment = .outsideWindow) :
    ∃ ce0 : Bool,
      arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce0 =
          ok (arrive.Reply.None, c') ∧
      (ce0 = true → arv.ce = true) ∧
      (arv.ce = true → rxVerd c arv.segment = .accept → c.agreed.ecn = .On → ce0 = true) ∧
      TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce0 ∧
      TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg := by
  rcases hverdCase with ⟨hacc, geom⟩ | hout
  · exact ⟨ce, hrun, hce, fun h0 _ => hce_back h0, Or.inl hacc, geom⟩
  · obtain ⟨hw0, hseqz⟩ := outsideWindow_zeroWindow_of_actionOk (config := config) (key := key)
      env c.now.val bts arv false [] none (hact false [] none) hout hrst hsyn hack
    have hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment false :=
      Or.inr ⟨hout, rfl, hw0, hseqz⟩
    have hnoKept : ¬ TcpLayerArrive.KeptFin c := by
      have hw := hw0
      unfold TcpLayerTopDataGeneralRx.rxRcvWnd at hw
      change ¬ (c.recv.next.val ≤ c.recv_cold.early_fin.val ∧
        c.recv_cold.early_fin.val < c.recv.edge.val)
      omega
    exact ⟨false, run_ce_false env hseg hrst hsyn hack hverd
        (TcpLayerTopDataGeneralRx.rxInWin_of_outside hout) hgo hrun,
      (fun h0 => by cases h0), (fun _ hv => by rw [hout] at hv; cases hv), hverd, Or.inl hnoKept⟩

#print axioms run_of_verdict_case

end RunVerdict

end TcpLayerTopDataArriveQuietResidual
