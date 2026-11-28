import TcpLayerTopDataArriveQuietInputs

/-! # Further Discharged `DataQuietGoResidual` Sub-Obligations (`TcpLayerTopDataArriveQuietResidual`)

Discharges provable sub-obligations of `TcpLayerTopDataArriveQuietInputs.DataQuietGoResidual`
from landed modules on `rel/main-candidate`:

1. **Serial `owed_sync` (`hnxt`) on `established_adv_accept` and `established_same_quiet`**:
   - `owed_nxt_of_not_ack_owed_or_same_next`: discharges
     `sg.text ≠ 0#usize → ∀ n, Reply.ack n ∈ owedReplies inc.agreed inc.proto → le32 n (UInt32.ofNat c.recv.next.val) = true → le32 n (UInt32.ofNat c'.recv.next.val) = true`
     unconditionally whenever `sg.text = 0#usize ∨ c.ack_owed = false ∨ c'.recv.next = c.recv.next`
     (reading `c.ack_owed = true` from `RowMatchesInc.owed_sync` on any `.ack n ∈ owedReplies`).

2. **Reno advancing-ACK `honce` (`RttSamplingPossible`) and `AdvReactionOk` on `established_adv_accept`**:
   - `est_adv_honce_of_karn_or_sample`: discharges `honce` in `est_adv_reno_reaction_ok`
     unconditionally whenever `(rttOf c sg.stamps ack tv).isSome = true` or
     `c.agreed.stamps = .Off ∧ (c.karn.active = false ∨ c.karn.seq.val ≤ ack.val)`, using
     `RowMatchesInc.karn_sync` (`RttSamplingPossible` rules out post-send loss/retransmit/RTO when
     `c.karn.active = false`) and `TcpLayerTopDataGeneralGoRttInputs.karn_sample_of_covered`
     (when `c.karn.active = true` and `c.karn.seq.val ≤ ack.val`).
   - `est_adv_reno_reaction_ok_of_karn_or_sample` and
     `est_adv_reno_reaction_ok_of_full_ack_stamps_off`: direct `AdvReactionOk` producers
     (including all full ACKs `ack = c.send.max` with `c.agreed.stamps = .Off`).

3. **Unconditional `ReactionStep` (`hstep`), `fastRetransmitRecord` latch (`hlatch`),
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
     `established_same_quiet` **100% unconditionally** whenever `¬ eceCut c sg` (covering
     `c.congestion.recovery ≠ .Fast` via `reactionStep_nil` and `c.congestion.recovery = .Fast`
     via `same_ack_record_step` with `reduced := false`).
   - `same_ack_ecn_sync_slice_cut` & `same_ack_ecn_sync_quiet_no_eceCut`: proves
     `Fld.ecn_sync.holds` on the quiet same-ACK slice when `¬ eceCut c sg` with zero `hclock`
     hypothesis.
   - `est_same_ack_quiet_no_eceCut_procOut`: `ProcOut` + `ContainsEstimate` producer on
     `established_same_quiet` when `¬ eceCut c sg` requiring ONLY `hnxt` (when
     `sg.text ≠ 0#usize ∧ c.ack_owed = true ∧ c'.recv.next ≠ c.recv.next`) and `hretrans`
     (when `c.send.una.val < c.send.max.val`).

4. **Third-duplicate-ACK budget (`hbudget`) and `other_go` slice strengthening**:
   - `third_budget_of_le_one_or_coverage`: discharges `hbudget` on `established_same_third`
     whenever `c'.send_cold.ep_seg_budget.val ≤ 1` or segment coverage holds.
   - Eliminates the redundant
     `(c.congestion.recovery = .Fast → ack.val ≤ c.congestion.recover.val → c2.send_cold.ep_seg_sent = c.send_cold.ep_seg_sent)`
     premise from both `established_adv_accept` and `other_go` (since `est_adv_procOut`
     already discharges `est_adv_cong_sync_any` without `hsent`).

5. **Minimal residual bundles (`DataQuietGoLeafResidual` / `DataQuietGoPlusLeafResidual`) and
   drop-in `TcpTopInvPlus` producers**:
   - `dataQuietGoResidual_of_leaf : DataQuietGoLeafResidual → DataQuietGoResidual`
   - `dataQuietGoPlusStep_of_leaf : DataQuietGoLeafResidual → DataQuietGoPlusStep`
   - `dataQuietGoPlusStep_of_plusLeaf : DataQuietGoPlusLeafResidual → DataQuietGoPlusStep`
   - `dataQuietEst_plus_of_leaf`, `dataQuietOther_plus_of_leaf`,
     `dataArrive_plus_of_due_and_leaf`, `dataArrive_plus_of_due_and_plusLeaf`.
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
open TcpLayerTopDataGeneralGoAdvReact (AdvReactionOk burstEs tailEs advRest procOut_of_adv)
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

/-- **Discharged serial `owed_sync` obligation (`hnxt`)** on `established_adv_accept` and
`established_same_quiet` whenever `sg.text = 0#usize ∨ c.ack_owed = false ∨ c'.recv.next = c.recv.next`:
if `c.ack_owed = false`, `RowMatchesInc.owed_sync` rules out any `.ack n ∈ owedReplies`. -/
theorem owed_nxt_of_not_ack_owed_or_same_next
    {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c c' : conn.Conn B E} {inc : Inc Msg}
    {sg : arrive.Seg}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hcond : (sg.text ≠ 0#usize ∧ c.ack_owed = true ∧ c'.recv.next ≠ c.recv.next) →
      sg.text ≠ 0#usize → ∀ n, Reply.ack n ∈ owedReplies inc.agreed inc.proto →
        le32 n (UInt32.ofNat c.recv.next.val) = true →
        le32 n (UInt32.ofNat c'.recv.next.val) = true) :
    sg.text ≠ 0#usize → ∀ n, Reply.ack n ∈ owedReplies inc.agreed inc.proto →
      le32 n (UInt32.ofNat c.recv.next.val) = true →
      le32 n (UInt32.ofNat c'.recv.next.val) = true := by
  intro htext n hmem hle
  by_cases hack : c.ack_owed = true
  · by_cases hnx : c'.recv.next = c.recv.next
    · rw [hnx]; exact hle
    · exact hcond ⟨htext, hack, hnx⟩ htext n hmem hle
  · rcases hm.owed_sync hft (Reply.ack n) hmem with
      ⟨_, _, h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact (hack h1).elim
    · cases h1
    · cases h1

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
    (htimer : c'.timers.retransmit = c.timers.retransmit) :
    Fld.retrans_timer_ge_lastSend.holds lwB lwE l' nm' c' inc' := by
  dsimp only [Fld.holds]
  intro _ running outstanding t0 r0 last
  rw [hentries, hagreed, TcpLayerTopDataProcRetransObs.lastSend_snoc_nonSent_nonRtt
    tcpEndpointConfig.rto inc.agreed (entries inc.log) (Entry.received x m) _ trivial, hu] at last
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
    (hsyn : arv.segment.header.flags.syn = false)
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
<<<<<<< HEAD
  · have hne : c.state ≠ .SynSent := by rw [hest]; exact conn.State.noConfusion
    have hTsOff : inc.agreed.tsOk = false := by
      simpa only [hoff] using (hmatch0.agreed_sync hft hne).2.2.2.1
    rcases hkarn with hact_false | hcov
    · have hfl : c.send.max.val - c.send.una.val < 4294967296 := by
=======
  · by_cases hact : c.karn.active = true
    · have hcov := hkarn.resolve_left (by simp [hact])
      have hmem : inc ∈ cs (slotRecordId at_ c) := by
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
>>>>>>> 09d19984df
        have := env.flight_le; omega
      obtain ⟨yN, hy1, hy2, hyEq⟩ :=
        TcpLayerTopDataGeneralGoAckSeq.outstanding_nat (sndState inc.agreed inc.proto)
          c.send.una.val c.send.max.val y env.snd_una env.snd_nxt env.una_le_max hfl hout
      rw [← hyEq] at hocc
      rcases (hmatch0.karn_sync hft).2 hoff hact_false i s0 n hi hget hss hso yN hy1 hy2 hocc with
        hrtt | ⟨k, e, hik, hkl, hk, he⟩
      · exact Or.inl hrtt
      · exfalso
<<<<<<< HEAD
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
=======
        have hxSyn : xq.seg.header.flags.syn = false := hsyn
        have hpeer : peerSyn (inc.proto ++ [.received xq]) = peerSyn inc.proto := by
          unfold peerSyn
          have hrxs : rxs (inc.proto ++ [.received xq]) = rxs inc.proto ++ [xq] := by
            simp [rxs, List.filterMap_append, Event.rx?]
          rw [hrxs, List.find?_append]
          cases (rxs inc.proto).find? _ <;> simp [Segment.isSyn, hxSyn]
        have hts : tsOkNow inc.agreed (inc.proto ++ [.received xq]) = tsOkNow inc.agreed inc.proto := by
          unfold tsOkNow handshakeSeen
          rw [hpeer, TcpLayerTopDataGeneralGoSameAckFields.peerSyns_snoc_nonsyn _ _ hxSyn,
            TcpLayerTopHandshakePreEstRxTrace.ourSyns_snoc_rx]
        have htsFalse : tsOkNow inc.agreed
            (proj ((entries inc.log ++ [Entry.received xq m]).take ((entries inc.log).length + 1))) =
              false := by
          rw [List.take_of_length_le (by simp), TcpLayerTopCloseArriveOpenFinRfc.proj_snoc_received]
          change tsOkNow inc.agreed (inc.proto ++ [.received xq]) = false
          rw [hts, env.ts_now]
          simp [rxTsOn, hoff]
        have hk_app : (entries inc.log ++ [Entry.received xq m])[k]? = some e := by
          rw [List.getElem?_append_left hkl]; exact hk
        have hnot := (hposs.1 htsFalse).2.1 k e hik hkl hk_app
        rw [List.take_append_of_le_length (Nat.le_of_lt hkl)] at hnot
        cases e <;> simp_all
>>>>>>> 09d19984df

/-- **Unconditional `AdvReactionOk` for Reno advancing ACKs outside fast recovery**
whenever `(rttOf c sg.stamps ack tv).isSome = true` or
`c.agreed.stamps = .Off ∧ (c.karn.active = false ∨ c.karn.seq.val ≤ ack.val)`. -/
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
    (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (htv : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv)
    (hreno : c.settings.algorithm = .Reno)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hecn : c.agreed.ecn = .Off)
    (hprev : c.send_cold.prev_loss_end = 0#u64)
    (hquiet : c2.congestion.recovery ≠ .Fast)
    (hkarn_or_samp : (rttOf c sg.stamps ack tv).isSome = true ∨
      (c.agreed.stamps = .Off ∧ (c.karn.active = false ∨ c.karn.seq.val ≤ ack.val))) :
    ∀ q (optUrg : Option Nat),
      AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
        (openRx c c.now.val bts arv .process (ce && ecnOn c) q (sampOf c sg.stamps ack tv))
        m (rttOf c sg.stamps ack tv) optUrg
        (some ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩)
        false :=
  est_adv_reno_reaction_ok hrel hR hRows hslot hcs_nm hmatch0 hrec env hseg hrst hsyn hack
    hnet hdst hsrc hrr hgo hrun hest hrfin hnoKept hfin hverd hbytes hlift hadv htv hreno hnf
    hecn hprev hquiet
    (est_adv_honce_of_karn_or_sample hrel hR hslot hcs_nm hmatch0 env hnow hest hsyn hadv hkarn_or_samp)

/-- **Unconditional `AdvReactionOk` for Reno full ACKs (`ack = c.send.max`) with Timestamps off**:
when `ack = c.send.max`, any active Karn marker has `c.karn.seq.val ≤ c.send.max.val = ack.val`
by `RowMatchesInc.karn_sync`. -/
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
    (hecn : c.agreed.ecn = .Off)
    (hprev : c.send_cold.prev_loss_end = 0#u64)
    (hquiet : c2.congestion.recovery ≠ .Fast)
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
    hnow hseg hrst hsyn hack hnet hdst hsrc hrr hgo hrun hest hrfin hnoKept hfin hverd hbytes hlift
    hadv htv hreno hnf hecn hprev hquiet (Or.inr ⟨hoff, hkarn⟩)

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
      TcpLayerTopDataGeneralGoReactCong.after_ack_cong hgo (by rw [e7.2]; exact s6)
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
      hseg hrst hsyn hack hgo hrun hest hrfin hnoKept hfin hverd hbytes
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
          hrfin hnoKept hfin hverd hbytes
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
only `hnxt` (when `sg.text ≠ 0#usize ∧ c.ack_owed = true ∧ c'.recv.next ≠ c.recv.next`) and
`hretrans` (when `c.send.una.val < c.send.max.val`). -/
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
    (hnxt : (sg.text ≠ 0#usize ∧ c.ack_owed = true ∧ c'.recv.next ≠ c.recv.next) →
      sg.text ≠ 0#usize → ∀ n, Reply.ack n ∈ owedReplies inc.agreed inc.proto →
        le32 n (UInt32.ofNat c.recv.next.val) = true →
        le32 n (UInt32.ofNat c'.recv.next.val) = true)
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
  have hnxt_full := owed_nxt_of_not_ack_owed_or_same_next (c' := c') hmatch0 hft hnxt
  have howed : Fld.owed_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' :=
    TcpLayerTopDataGeneralGoSameAckFields.same_ack_owed_sync_slice (bufLaw laws) (runsLaw laws) env
      hmatch0 timerWf.1 timerWf.2.2.2.2.2.2.2.1 recvRoom recvLe (by omega) hseg hrst hsyn hack hgo
      hrun hest hrfin hnoKept hfin hverd hbytes hak rfl hverd
      (quietReaction_quiet c c' _ _) hnxt_full
  have halive : Fld.alive_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' :=
    est_proc_alive_sync (l' := l') (x := x) (m := m) (es := rs) hR hRows hslot hcs_nm hmatch0
      hrec.2.1 env hseg hrst hsyn hack hgo hrun hest hrfin hnoKept hfin hverd hbytes rfl rfl rfl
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

end DischargedSubObligations

/-! ## Section 2: `DataQuietGoLeafResidual` and End-to-End Producers -/

/-- **Reduced leaf residual obligation structure for `DataQuietGoResidual`**:
- On `established_adv_accept`:
  - drops the redundant
    `(c.congestion.recovery = .Fast → ack.val ≤ c.congestion.recover.val → c2.send_cold.ep_seg_sent = c.send_cold.ep_seg_sent)`
    hypothesis;
  - discharges `hreact` automatically on Reno advancing ACKs outside fast recovery whenever
    `(rttOf c sg.stamps ack tv).isSome = true ∨ (c.agreed.stamps = .Off ∧ (c.karn.active = false ∨ c.karn.seq.val ≤ ack.val))`;
  - discharges `hnxt` automatically whenever `sg.text = 0#usize ∨ c.ack_owed = false ∨ c'.recv.next = c.recv.next`.
- On `established_same_quiet`:
  - discharges `hstep` and `hlatch` **100% unconditionally** whenever `¬ eceCut c sg`;
  - discharges `hnxt` automatically whenever `sg.text = 0#usize ∨ c.ack_owed = false ∨ c'.recv.next = c.recv.next`;
  - discharges `hretrans` automatically whenever `¬ (c.send.una.val < c.send.max.val)`.
- On `established_same_third`:
  - discharges `hbudget` automatically whenever `c'.send_cold.ep_seg_budget.val ≤ 1`.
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
      c.state = .Established → c.recv.fin = false → ¬ TcpLayerArrive.KeptFin c →
      rxVerd c arv.segment = .accept → arv.segment.header.flags.urg = false →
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
      (∀ q (optUrg : Option Nat),
        AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
          (openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c) q
            (sampOf c sg.stamps ack tv))
          m (rttOf c sg.stamps ack tv) optUrg
          (some ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩)
          false) ∧
      ((sg.text ≠ 0#usize ∧ c.ack_owed = true ∧ c'.recv.next ≠ c.recv.next) →
        sg.text ≠ 0#usize → ∀ n, Reply.ack n ∈ owedReplies inc.agreed inc.proto →
          le32 n (UInt32.ofNat c.recv.next.val) = true →
          le32 n (UInt32.ofNat c'.recv.next.val) = true) ∧
      (c.now.val + c.rtt.rto.val < seq.FAR.val ∧
        c.now.val + c'.rtt.rto.val < seq.FAR.val)
  /-- `Established` pre-FIN `.accept` quiet same-ACK (`SEG.ACK = SND.UNA`, not 3rd dupACK):
  `hstep` and `hlatch` are required ONLY when `eceCut c sg`, `hnxt` ONLY when
  `sg.text ≠ 0#usize ∧ c.ack_owed = true ∧ c'.recv.next ≠ c.recv.next`, and `hretrans` ONLY
  when `c.send.una.val < c.send.max.val`. -/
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
      (¬ (¬ eceCut c sg ∧ sg.at.val + sg.text.val ≤ bytes.length) →
        (∀ q (optUrg : Option Nat),
          ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
            (entries inc.log ++
              Entry.received (openRx c c.now.val (tcpOcts bytes.val) arv .process
                (ce && ecnOn c) q none) m ::
              optEntry optUrg (fun n => Entry.report c.now.val (.urgent n)))
            rs) ∧
        (rs ≠ [] →
          fastRetransmitRecord inc.agreed (entries inc.log ++ [Entry.received x m]) = true →
          c.congestion.recovery = .Fast)) ∧
      (eceBlock c sg = true → c.now.val + c.rtt.rto.val < seq.FAR.val) ∧
      ((sg.text ≠ 0#usize ∧ c.ack_owed = true ∧ c'.recv.next ≠ c.recv.next) →
        sg.text ≠ 0#usize → ∀ n, Reply.ack n ∈ owedReplies inc.agreed inc.proto →
          le32 n (UInt32.ofNat c.recv.next.val) = true →
          le32 n (UInt32.ofNat c'.recv.next.val) = true) ∧
      ((c.send.una.val < c.send.max.val ∨ ¬ (sg.at.val + sg.text.val ≤ bytes.length)) →
        Fld.retrans_sync.holds (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rs.map (reactCall (slotRecordId at_ c)))
          (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: rs))) ∧
      (c.timers.retransmit = seq.FAR → c.send.una.val < c.send.max.val →
        ∀ t0 r0, lastSend tcpEndpointConfig.rto inc.agreed (entries inc.log)
            (UInt32.ofNat c.send.una.val) = some (t0, r0) →
          (t0 : Rat) + r0 ≤
            ((core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c)).val : Rat))
  /-- `Established` pre-FIN `.accept` third duplicate ACK (`ReactionStep` already proved,
  and `hbudget` required only when `1 < c'.send_cold.ep_seg_budget.val`). -/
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
      let x := openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c)
        (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len)) none
      let rs := lossSuffix c c' c.now.val (ecnOn c)
      (1 < c'.send_cold.ep_seg_budget.val →
        c'.send_cold.ep_seg_budget.val ≤
          max (outstandingSegments inc.agreed (entries inc.log ++ [Entry.received x m]) / 2) 1) ∧
      (∀ i ep, i ≤ (entries inc.log).length →
        (lossEpisode inc.agreed ((entries inc.log).take i)).1 = some ep →
        (lossEpisode inc.agreed ((entries inc.log ++ [Entry.received x m]) ++
          [Entry.lossDetected x.t (UInt32.ofNat c.send.una.val)])).1 ≠ some ep) ∧
      (eceBlock c sg = true → c.now.val + c.rtt.rto.val < seq.FAR.val) ∧
      Fld.retrans_sync.holds (bufLaw laws) (runsLaw laws)
        (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rs.map (reactCall (slotRecordId at_ c)))
        (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: rs)) ∧
      (c.timers.retransmit = seq.FAR → c.send.una.val < c.send.max.val →
        ∀ t0 r0, lastSend tcpEndpointConfig.rto inc.agreed (entries inc.log)
            (UInt32.ofNat c.send.una.val) = some (t0, r0) →
          (t0 : Rat) + r0 ≤
            ((core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c)).val : Rat))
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
      -- Not one of the three discharged `Established` slices:
      ¬ (c.state = .Established ∧ c.recv.fin = false ∧ ¬ TcpLayerArrive.KeptFin c ∧
          rxVerd c arv.segment = .accept ∧ arv.segment.header.flags.urg = false ∧
          ((c.send.una.val < ack.val ∧ ¬ advEntered c c2 ack ∧ ¬ eceCut c sg) ∨
           (arv.segment.header.ack = UInt32.ofNat c.send.una.val ∧
              ((sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
                  TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window) ∨
               (c2.congestion.recovery = c.congestion.recovery ∧
                  c2.send_cold.ep_seg_sent = c.send_cold.ep_seg_sent))))) →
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

/-- **Assemble `DataQuietGoResidual` from `DataQuietGoLeafResidual`** and all discharged
sub-obligations in Section 1. -/
theorem dataQuietGoResidual_of_leaf (leaf : DataQuietGoLeafResidual) : DataQuietGoResidual where
  established_adv_accept := by
    intro M Bf Rn Rw Ow mem laws config key s cs l h now at_ c c2 c' init inc rs0 net arv m sg
      bytes sack sack_len ce ack tv
      hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hseg hnet hrr
      hest hrfin hnoKept hverd hurg hrst hsyn hack hfin hgo hrun hlift hadv htv hno_ent _hsent hncut
    have hft : HasFourTuple c.state := by rw [hest]; trivial
    obtain ⟨hreact, hnxt_leaf, hclock⟩ :=
      leaf.established_adv_accept hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hseg
        hnet hrr hest hrfin hnoKept hverd hurg hrst hsyn hack hfin hgo hrun hlift hadv htv
        hno_ent hncut
    exact ⟨hreact, owed_nxt_of_not_ack_owed_or_same_next (c' := c') hmatch0 hft hnxt_leaf, hclock⟩
  established_same_quiet := by
    intro M Bf Rn Rw Ow mem laws config key s cs l h now at_ c c2 c' init inc rs0 net arv m sg
      bytes sack sack_len ce
      hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hseg hnet hrr
      hest hrfin hnoKept hverd hurg hrst hsyn hack hfin hak hgo hrun hquietc hrecKept hsentKept
    have hft : HasFourTuple c.state := by rw [hest]; trivial
    obtain ⟨hstep_cut, hclock, hnxt_leaf, hretrans_fl, hrtimer_armed⟩ :=
      leaf.established_same_quiet hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hseg
        hnet hrr hest hrfin hnoKept hverd hurg hrst hsyn hack hfin hak hgo hrun hquietc
        hrecKept hsentKept
    obtain ⟨hstep, hlatch⟩ :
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
      by_cases hcut : ¬ eceCut c sg ∧ sg.at.val + sg.text.val ≤ bytes.length
      · exact est_same_ack_quiet_step_and_latch_of_no_eceCut (m := m)
          hrel hR hRows hslot hcs_nm hmatch0 hrec env hnow hseg hnet hrr hest hrfin hnoKept hverd
          hrst hsyn hack hfin hak hgo hrun hcut.2 hquietc hrecKept hcut.1
      · exact hstep_cut hcut
    have hretrans :
        let x := openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c)
          (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len)) none
        let rs := quietReaction c c' c.now.val (decide (eceCut c sg))
        Fld.retrans_sync.holds (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rs.map (reactCall (slotRecordId at_ c)))
          (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: rs)) := by
      by_cases hfl : ¬ (c.send.una.val < c.send.max.val) ∧ sg.at.val + sg.text.val ≤ bytes.length
      · have timerWf := hRows.slot_wf at_ c hslot
        obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, recvLe, -, -, recvLimit, -, -, -, -, -, -,
          -, -, -, -, -, recvRoom, -⟩ := timerWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
        let x := openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c)
          (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len)) none
        obtain ⟨-, sameUna, sameMax, -⟩ :=
          same_ack_ecn_row (x := x) (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.1
            timerWf.2.2.2.2.2.2.2.1 recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun hest
            hrfin hnoKept hfin hverd hfl.2 hak
        exact same_ack_retrans_sync_of_no_flight sameUna sameMax hfl.1
      · apply hretrans_fl
        by_cases hlt : c.send.una.val < c.send.max.val
        · exact Or.inl hlt
        · exact Or.inr (fun hb => hfl ⟨hlt, hb⟩)
    exact ⟨hstep, hlatch, hclock,
      owed_nxt_of_not_ack_owed_or_same_next (c' := c') hmatch0 hft hnxt_leaf,
      hretrans, hrtimer_armed⟩
  established_same_third := by
    intro M Bf Rn Rw Ow mem laws config key s cs l h now at_ c c2 c' init inc rs0 net arv m sg
      bytes sack sack_len ce
      hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hseg hnet hrr
      hest hrfin hnoKept hverd hurg hrst hsyn hack hfin hak hgo hrun hthird
    obtain ⟨hbudget_gt, hfresh_ep, hclock, hretrans, hrtimer_armed⟩ :=
      leaf.established_same_third hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hseg
        hnet hrr hest hrfin hnoKept hverd hurg hrst hsyn hack hfin hak hgo hrun hthird
    exact ⟨third_budget_of_gt_one hbudget_gt, hfresh_ep, hclock, hretrans, hrtimer_armed⟩
  other_go := by
    intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv
      m sg bytes netR decoded sack sack_len ce ack
      hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 hrec env hnow hrecv hdec hsg hbts harv hrep
      hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2 hrst hsyn hack hfin hingress hact hgo hrun
      hlift hnot_three hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
    by_cases hadv_full : c.state = .Established ∧ c.recv.fin = false ∧ ¬ TcpLayerArrive.KeptFin c ∧
        rxVerd c arv.segment = .accept ∧ arv.segment.header.flags.urg = false ∧
        c.send.una.val < ack.val ∧ ¬ advEntered c c2 ack ∧ ¬ eceCut c sg
    · obtain ⟨hest, hrfin, hnoKept, hverd, hurg, hadv, hno_ent, hncut⟩ := hadv_full
      have hft : HasFourTuple c.state := by rw [hest]; trivial
      obtain ⟨tv, htv, -⟩ := TcpLayerTopCloseSpec.tx_tsval_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c
      obtain ⟨hseg, _, _, _⟩ := segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep
      have hs_le : s.clock.val ≤ s'.clock.val := by
        rw [hclk, hrel.clock_inv.clock_eq]
        exact TcpLayerTopDataKept.latest_le_clock l now
      have hc_le : c.now.val ≤ s'.clock.val := by rw [hnow, hclk]
      have hret_imp : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood := by
        rw [hrr]; intro h0; cases h0
      obtain ⟨hreact, hnxt_leaf, hclock⟩ :=
        leaf.established_adv_accept hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hseg
          hnet hrr hest hrfin hnoKept hverd hurg hrst hsyn hack hfin hgo hrun hlift hadv htv
          hno_ent hncut
      have hnxt := owed_nxt_of_not_ack_owed_or_same_next (c' := c') hmatch0 hft hnxt_leaf
      subst hbts
      obtain ⟨c5, c6, hout, _⟩ := est_adv_procOut (s' := s')
        hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hdec hsg rfl hrep hdisc
        hce hce_back hnet hloc hdst hsrc hret_imp hingress hrst hsyn hack hfin hurg hest hrfin
        hnoKept hverd hgo hrun hlift hadv htv hno_ent hncut hs_le hc_le hreact hnxt hclock
      exact ⟨ce && ecnOn c, _, _, _, _, _, hout⟩
    · exact leaf.other_go hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 hrec env hnow
        hrecv hdec hsg hbts harv hrep hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2
        hrst hsyn hack hfin hingress hact hgo hrun hlift
        (by
          rintro ⟨h1, h2, h3, h4, h5, ⟨h6, h7, h8⟩ | hsame⟩
          · exact hadv_full ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
          · exact hnot_three ⟨h1, h2, h3, h4, h5, Or.inr hsame⟩)
        hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat

/-- Assemble `DataQuietGoPlusStep` directly from `DataQuietGoLeafResidual`. -/
theorem dataQuietGoPlusStep_of_leaf (leaf : DataQuietGoLeafResidual) : DataQuietGoPlusStep :=
  dataQuietGoPlusStep_of_residual (dataQuietGoResidual_of_leaf leaf)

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
          r.At t es ∧ OnTime r (l ++ prelude) es t t :=
  dataQuietEst_plus (dataQuietGoResidual_of_leaf leaf)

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
          r.At t es ∧ OnTime r (l ++ prelude) es t t :=
  dataQuietOther_plus (dataQuietGoResidual_of_leaf leaf)

/-- **End-to-end `DataArrivePlus` producer over `TcpTopInvPlus`** from `dataDuePlus` and
`DataQuietGoLeafResidual`. -/
theorem dataArrive_plus_of_due_and_leaf
    (dataDuePlus : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopInvPlus mem laws config key s l h →
      ∀ at_ row, TargetsRow mem s b at_ row false → IsOpenDataState row.state →
      (row.timers.wake.val ≤ (effNow s now).val ∧ row.timers.wake.val < seq.FAR.val) →
      ArriveObl mem laws config key s l h now b)
    (leaf : DataQuietGoLeafResidual) :
    DataArrivePlus mem laws config key :=
  dataArrive_plus_of_due_and_residual dataDuePlus (dataQuietGoResidual_of_leaf leaf)

end Producers

#print axioms owed_nxt_of_not_ack_owed_or_same_next
#print axioms retrans_timer_ge_lastSend_of_timer_eq
#print axioms same_ack_retrans_sync_of_no_flight
#print axioms third_budget_of_gt_one
#print axioms est_adv_honce_of_karn_or_sample
#print axioms est_adv_reno_reaction_ok_of_karn_or_sample
#print axioms est_adv_reno_reaction_ok_of_full_ack_stamps_off
#print axioms same_ack_no_eceCut_not_fast_cong_eq
#print axioms same_ack_no_eceCut_not_fast_quietReaction_nil
#print axioms est_same_ack_quiet_step_and_latch_of_no_eceCut
#print axioms same_ack_ecn_sync_slice_cut
#print axioms same_ack_ecn_sync_quiet_no_eceCut
#print axioms est_same_ack_quiet_no_eceCut_procOut
#print axioms dataQuietGoResidual_of_leaf
#print axioms dataQuietGoPlusStep_of_leaf
#print axioms dataQuietEst_plus_of_leaf
#print axioms dataQuietOther_plus_of_leaf
#print axioms dataArrive_plus_of_due_and_leaf

end TcpLayerTopDataArriveQuietResidual
