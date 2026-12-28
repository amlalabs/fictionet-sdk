import FictionetLayerTcp
import RfcFormTcpCalls
import RfcFormTcpCalls.Bridge
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult

/-! # The host queue across a segment a row takes without output

`hostQueueInv_snoc_received_slot`: the host logs one received segment for the record of slot
`at_` and writes that slot. The reset ring, the deferred mask and the report and advice flags
stay, and the new row keeps its state, generation, owed reset, reports, retransmission record,
timers and deferred bit, so `HostQueueInv` holds for the grown log. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataArriveRfcCore
open TcpLayerArrive (ok_inj)

variable {M Bf Rn Rw Ow : Type}

theorem hostQueueInv_snoc_received_slot
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {at_ : Usize} {row row' : conn.Conn Bf Rn} {pair : Lookup.Pair Address} {x : Rx} {m : RecvMore}
    (hq_inv : HostQueueInv mem laws s l)
    (hslot : SlotSome mem s at_ row)
    (hs'_owed : s'.owed = s.owed)
    (hs'_start : s'.owed_start = s.owed_start)
    (hs'_len : s'.owed_len = s.owed_len)
    (hs'_rep : s'.reports_owed = s.reports_owed)
    (hs'_adv : s'.advice_owed = s.advice_owed)
    (hs'_dm : s'.deferred_mask = s.deferred_mask)
    (hs'_da : s'.deferred_at = s.deferred_at)
    (hs'_cnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hs'_other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hs'_at : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some row'))
    (hstate : row'.state = row.state)
    (hgen : row'.generation = row.generation)
    (hreset : row'.reset = row.reset)
    (hreports : row'.reports = row.reports)
    (hretrans : row'.retrans = row.retrans)
    (htw : row'.timers.time_wait = row.timers.time_wait)
    (htw_at_far : row'.tw_at_far = row.tw_at_far)
    (hret : row'.timers.retransmit = row.timers.retransmit)
    (hs_una : row'.send.una = row.send.una) (hs_max : row'.send.max = row.send.max)
    (hprobe : (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 →
      TcpLayerTopInv.ProbePast s.deferred_at row → TcpLayerTopInv.ProbePast s.deferred_at row')
    (hdef' : (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val)) :
    HostQueueInv mem laws s'
      (l ++ [.host (.conn (slotRecordId at_ row) ⟨some pair, none, .entry (.received x m)⟩)]) := by
  let nm := slotRecordId at_ row
  let ev : CallsEv Msg := .host (.conn nm ⟨some pair, none, .entry (.received x m)⟩)
  show HostQueueInv mem laws s' (l ++ [ev])
  have hslot_at' : SlotSome mem s' at_ row' := by
    obtain ⟨n, hn, hlt, _⟩ := hslot; exact ⟨n, by rw [hs'_cnt]; exact hn, hlt, hs'_at⟩
  have hslot_rel : ∀ i r0, SlotSome mem s' i r0 → (i = at_ ∧ r0 = row') ∨ (i ≠ at_ ∧ SlotSome mem s i r0) := by
    intro i r0 ⟨n, hn, hlt, hr⟩
    by_cases hi : i = at_
    · subst hi; rw [hs'_at] at hr; exact Or.inl ⟨rfl, (Option.some.inj (ok_inj hr)).symm⟩
    · rw [hs'_other i hi] at hr; exact Or.inr ⟨hi, n, by rw [← hs'_cnt]; exact hn, hlt, hr⟩
  have hslot_fwd : ∀ i r0, SlotSome mem s i r0 → (i = at_ ∧ r0 = row) ∨ (i ≠ at_ ∧ SlotSome mem s' i r0) := by
    intro i r0 ⟨n, hn, hlt, hr⟩
    by_cases hi : i = at_
    · subst hi; obtain ⟨_, _, _, hr0⟩ := hslot; rw [hr0] at hr
      exact Or.inl ⟨rfl, (Option.some.inj (ok_inj hr)).symm⟩
    · exact Or.inr ⟨hi, n, by rw [hs'_cnt]; exact hn, hlt, by rw [hs'_other i hi]; exact hr⟩
  have hrec_id' : slotRecordId at_ row' = nm := by
    simp only [nm, slotRecordId, hgen]
  have howed_l' : owedState (l ++ [ev]) = owedState l := by
    unfold owedState; rw [owedFrom_append]
    obtain ⟨ost, host, -⟩ := hq_inv.owed_match
    rw [show owedFrom OwedState.empty l = some ost from host]
    simp [owedFrom, HostCalls.owedStep, ev, noDeferredReply]
  have hprs_l' : pendingReports (l ++ [ev]) = pendingReports l := by
    unfold pendingReports; rw [pendingReportsFrom_append]
    obtain ⟨prs, hprs, -⟩ := hq_inv.pending_reports_match
    rw [show pendingReportsFrom [] l = some prs from hprs]
    simp [pendingReportsFrom, reportsStep, ev]
  have hq' : HostQueueInv mem laws s' (l ++ [ev]) := by
    obtain ⟨ost, host, hlen_ost, hrep_ost, hnodup_ab, hab_fwd, hab_bwd⟩ := hq_inv.owed_match
    obtain ⟨prs, hprs, hnodup_prs, hpend_iff, hprs_iff⟩ := hq_inv.pending_reports_match
    refine ⟨⟨ost, by rw [howed_l']; exact host, by rw [hs'_len]; exact hlen_ost,
        fun k hk => by rw [hs'_owed, hs'_start]; exact hrep_ost k (by rw [← hs'_len]; exact hk),
        hnodup_ab, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro nm0 entry hmem
      obtain ⟨i, r0, ends0, seq0, tos0, hop0, tsp0, tsv0, tse0, hsi, hrid, hrst, hom⟩ := hab_fwd nm0 entry hmem
      rcases hslot_fwd i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi'⟩
      · subst i; subst r0
        exact ⟨at_, row', ends0, seq0, tos0, hop0, tsp0, tsv0, tse0, hslot_at', by rw [hrec_id']; exact hrid, by rw [hreset]; exact hrst, hom⟩
      · exact ⟨i, r0, ends0, seq0, tos0, hop0, tsp0, tsv0, tse0, hsi', hrid, hrst, hom⟩
    · intro i r0 ends0 seq0 tos0 hop0 tsp0 tsv0 tse0 hsi hrst
      rcases hslot_rel i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
      · subst i; subst r0
        rw [hrec_id']; exact hab_bwd at_ row ends0 seq0 tos0 hop0 tsp0 tsv0 tse0 hslot (by rw [← hreset]; exact hrst)
      · exact hab_bwd i r0 ends0 seq0 tos0 hop0 tsp0 tsv0 tse0 hsi0 hrst
    · rintro ⟨i, r0, hsi, hne0, hdef0⟩
      rw [hs'_dm]
      rcases hslot_rel i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
      · subst i; subst r0
        exact hq_inv.deferred_rows_sync ⟨at_, row, hslot, by rw [← hstate]; exact hne0, by rw [← hdef']; exact hdef0⟩
      · exact hq_inv.deferred_rows_sync ⟨i, r0, hsi0, hne0, hdef0⟩
    · intro i r0 hsi hne0 hdef0
      rw [hs'_da]
      rcases hslot_rel i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
      · subst i; subst r0
        rw [hrec_id']
        exact List.mem_append_left _ (hq_inv.deferred_row_logged at_ row hslot
          (by rw [← hstate]; exact hne0) (by rw [← hdef']; exact hdef0))
      · exact List.mem_append_left _ (hq_inv.deferred_row_logged i r0 hsi0 hne0 hdef0)
    · intro i r0 hsi hne0 hdef0
      rw [hs'_da]
      rcases hslot_rel i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
      · subst i; subst r0
        exact TcpLayerTopInv.TimersPast.frame (hq_inv.deferred_timers at_ row hslot
          (by rw [← hstate]; exact hne0) (by rw [← hdef']; exact hdef0)) hstate
          htw htw_at_far hret (by rw [hs_una, hs_max, hretrans]; exact id) (hprobe (by rw [← hdef']; exact hdef0))
      · exact hq_inv.deferred_timers i r0 hsi0 hne0 hdef0
    · intro hdo; rw [hs'_len, hs'_da]; exact hq_inv.deferred_owed_imp (by rw [← hs'_dm]; exact hdo)
    · rw [hs'_dm]; exact hq_inv.deferred_mask_bits
    · intro hdm0; rw [hs'_da]; exact hq_inv.deferred_at_far (by rw [← hs'_dm]; exact hdm0)
    · intro hro i r0 hsi
      rcases hslot_rel i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
      · subst i; subst r0
        rw [hreports]; exact hq_inv.reports_owed_sound (by rw [← hs'_rep]; exact hro) at_ row hslot
      · exact hq_inv.reports_owed_sound (by rw [← hs'_rep]; exact hro) i r0 hsi0
    · intro hadv i r0 hsi
      have hadv0 : s.advice_owed = false := by rw [← hs'_adv]; exact hadv
      rcases hslot_rel i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
      · subst i; subst r0
        rw [hretrans]; exact hq_inv.advice_owed_sound hadv0 at_ row hslot
      · exact hq_inv.advice_owed_sound hadv0 i r0 hsi0
    · refine ⟨prs, by rw [hprs_l']; exact hprs, hnodup_prs, fun i r0 hsi => ?_, fun nm0 rp => ?_⟩
      · rcases hslot_rel i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
        · subst i; subst r0
          unfold rowPendingReports; rw [hreports]; exact hpend_iff at_ row hslot
        · exact hpend_iff i r0 hsi0
      · rw [hprs_iff nm0 rp]
        constructor
        · rintro ⟨i, r0, hsi, hrid, hrp⟩
          rcases hslot_fwd i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi'⟩
          · subst i; subst r0
            exact ⟨at_, row', hslot_at', by rw [hrec_id']; exact hrid, by unfold rowPendingReports; rw [hreports]; exact hrp⟩
          · exact ⟨i, r0, hsi', hrid, hrp⟩
        · rintro ⟨i, r0, hsi, hrid, hrp⟩
          rcases hslot_rel i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
          · subst i; subst r0
            exact ⟨at_, row, hslot, by rw [hrec_id'] at hrid; exact hrid, by unfold rowPendingReports at hrp; rw [hreports] at hrp; exact hrp⟩
          · exact ⟨i, r0, hsi0, hrid, hrp⟩
  exact hq'

end TcpLayerTopDataArriveRfcCore
