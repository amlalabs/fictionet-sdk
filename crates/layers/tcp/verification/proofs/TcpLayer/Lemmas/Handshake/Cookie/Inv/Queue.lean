import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Data.General.Proc.Host.ActiveRowIncOld
import TcpLayer.Lemmas.Handshake.Cookie.Inv.Events
import TcpLayer.Lemmas.Handshake.Cookie.Inv.Slots

/-!
# `HostQueueInv` after a seated cookie confirmation

One `take_general` seats a cookie connection on the LISTEN row `row` in slot
`at_` and takes its confirming <ACK> (RFC 4987 §3.6), leaving the final row
`c'` there. It owes no reply: the owed ring, its start and length, the
deferred mark and the negative-advice flag are as they were, and the host's
report flag gains the new row's (`reports_owed := c'.reports.pending ||
...`). The new events leave the owed-reply state as it was
(`owedState_append_open`) and change the pending reports only by the
<ACK>'s urgent report, if it queued one (`urg`).

The new row owes no reset (`c'.reset = .None`: a live row's, `ProcRowOk.live_no_reset`),
is not deferred (`open_cookie_listener` starts the connection with
`start_sending`, which clears `COLD_DEFERRED`), and owes negative advice only
where the host's flag is set. Its reports are the listener's, with the urgent
report set when the <ACK> queued one (`UrgentSet`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopDataGeneralProcEvs TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralProcHost
open TcpLayerCookieShape

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerCookieInv

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- **`HostQueueInv` after a seated cookie confirmation.** The host `s` with
log `l` holds the listener `row` in slot `at_`; the host `s'` the take leaves
holds `c'` there and every other slot as it was, with the owed ring, the
deferred mark and the advice flag kept and the report flag joined with the
rows'; the log grows by the rebuilt <SYN> `r`, the rebuilt <SYN,ACK> `sx`, the
<ACK> `y` and its reaction events `rest` of record `nm`. -/
theorem seated_hostQueueInv
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {row c' : conn.Conn Bf Rn}
    {nm : Nat} {p : Pair Address} {r : Rx} {rm : RecvMore} {sx : Tx} {sm : SendMore}
    {y : Rx} {ym : RecvMore} {rest : List (CallsEv Msg)} {urg : Option Nat}
    (hq : HostQueueInv mem laws s l)
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hslot : SlotSome mem s at_ row) (hlis : row.state = .Listen)
    (hnm : slotRecordId at_ row = nm)
    -- the events
    (hrest : ∀ e ∈ rest, IsInternalConnEv nm y.t e)
    (hno_rep : urg = none → ∀ e ∈ rest, ∀ r, e ≠ .queueReport nm y.t r)
    (hurgent_events : ∀ n, urg = some n →
      (rest.filter fun e => match e with | .queueReport .. => true | _ => false) =
        [.queueReport nm y.t (.urgent n)])
    -- the host the take leaves
    (hs'_owed : s'.owed = s.owed)
    (hs'_start : s'.owed_start = s.owed_start)
    (hs'_len : s'.owed_len = s.owed_len)
    (hs'_rep : s'.reports_owed = (s.reports_owed || row.reports.pending || c'.reports.pending))
    (hs'_adv : s'.advice_owed = s.advice_owed)
    (hs'_dm : s'.deferred_mask = s.deferred_mask)
    (hs'_da : s'.deferred_at = s.deferred_at)
    (hs'_cnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hs'_other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hs'_at : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some c'))
    -- the final row
    (hgen : c'.generation = row.generation)
    (hreset' : c'.reset = conn.Reset.None)
    (hdef0 : (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (hadv' : s'.advice_owed = false → c'.retrans.negative_advice_owed = false)
    (hrep_row : urg = none → c'.reports.pending = row.reports.pending ∧
      rowPendingReports c' = rowPendingReports row)
    (hurgent_row : ∀ n, urg = some n → TcpLayerTopDataGeneralGo.UrgentSet row.reports c'.reports n) :
    HostQueueInv mem laws s' (l ++ (openEvs nm p r rm sx sm y ym ++ rest)) := by
  have hback := slot_back hs'_cnt hs'_other hs'_at
  have hfwd := slot_fwd hslot hs'_cnt hs'_other
  have hslot' := slot_at hslot hs'_cnt hs'_at
  have hrec_id' : slotRecordId at_ c' = nm := (recordId_eq hgen).trans hnm
  have hother_id_ne : ∀ i (r0 : conn.Conn Bf Rn), i ≠ at_ → slotRecordId i r0 ≠ nm :=
    fun i r0 hi => hnm ▸ other_id_ne (row := row) i r0 hi
  have hrow_live : row.reset = conn.Reset.None :=
    hRows.live_no_reset at_ row hslot (by rw [hlis]; intro h0; cases h0)
  obtain ⟨ost, host, hlen_ost, hrep_ost, hnodup_ab, hab_fwd, hab_bwd⟩ := hq.owed_match
  obtain ⟨prs, hprs, hnodup_prs, hpend_iff, hprs_iff⟩ := hq.pending_reports_match
  refine ⟨⟨ost, by rw [owedState_append_open hrest]; exact host, by rw [hs'_len]; exact hlen_ost,
      fun k hk => by rw [hs'_owed, hs'_start]; exact hrep_ost k (by rw [← hs'_len]; exact hk),
      hnodup_ab, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro nm0 entry hmem
    obtain ⟨i, r0, ends0, seq0, tos0, hop0, p0, v0, e0, hsi, hrid, hrst, hom⟩ := hab_fwd nm0 entry hmem
    rcases hfwd i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi'⟩
    · subst i; subst r0
      rw [hrow_live] at hrst; cases hrst
    · exact ⟨i, r0, ends0, seq0, tos0, hop0, p0, v0, e0, hsi', hrid, hrst, hom⟩
  · intro i r0 ends0 seq0 tos0 hop0 p0 v0 e0 hsi hrst
    rcases hback i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
    · subst i; subst r0
      rw [hreset'] at hrst; cases hrst
    · exact hab_bwd i r0 ends0 seq0 tos0 hop0 p0 v0 e0 hsi0 hrst
  · rintro ⟨i, r0, hsi, hne0, hdef⟩
    rw [hs'_dm]
    rcases hback i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
    · subst i; subst r0
      exact absurd hdef0 hdef
    · exact hq.deferred_rows_sync ⟨i, r0, hsi0, hne0, hdef⟩
  · intro i r0 hsi hne0 hdef
    rw [hs'_da]
    rcases hback i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
    · subst i; subst r0
      exact absurd hdef0 hdef
    · exact List.mem_append_left _ (hq.deferred_row_logged i r0 hsi0 hne0 hdef)
  · intro i r0 hsi hne0 hdef
    rw [hs'_da]
    rcases hback i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
    · subst i; subst r0
      exact absurd hdef0 hdef
    · exact hq.deferred_timers i r0 hsi0 hne0 hdef
  · intro hdo; rw [hs'_len, hs'_da]; exact hq.deferred_owed_imp (by rw [← hs'_dm]; exact hdo)
  · rw [hs'_dm]; exact hq.deferred_mask_bits
  · intro hdm0; rw [hs'_da]; exact hq.deferred_at_far (by rw [← hs'_dm]; exact hdm0)
  · intro hro i r0 hsi
    have hflags : s.reports_owed = false ∧ row.reports.pending = false ∧ c'.reports.pending = false := by
      simpa only [Bool.or_eq_false_iff, and_assoc] using hs'_rep.symm.trans hro
    rcases hback i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
    · subst i; subst r0
      exact hflags.2.2
    · exact hq.reports_owed_sound hflags.1 i r0 hsi0
  · intro hao i r0 hsi
    rcases hback i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
    · subst i; subst r0
      exact hadv' hao
    · exact hq.advice_owed_sound (by rw [← hs'_adv]; exact hao) i r0 hsi0
  · cases urg with
    | none =>
      obtain ⟨hrow_pending, hrow_reports⟩ := hrep_row rfl
      refine ⟨prs, pendingReports_append_open hrest (hno_rep rfl) hprs, hnodup_prs,
        fun i r0 hsi => ?_, fun nm0 rp => ?_⟩
      · rcases hback i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
        · subst i; subst r0
          rw [hrow_pending, hrow_reports]; exact hpend_iff at_ row hslot
        · exact hpend_iff i r0 hsi0
      · rw [hprs_iff nm0 rp]
        constructor
        · rintro ⟨i, r0, hsi, hrid, hrp⟩
          rcases hfwd i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi'⟩
          · subst i; subst r0
            exact ⟨at_, c', hslot', (recordId_eq hgen).trans hrid, by rwa [hrow_reports]⟩
          · exact ⟨i, r0, hsi', hrid, hrp⟩
        · rintro ⟨i, r0, hsi, hrid, hrp⟩
          rcases hback i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
          · subst i; subst r0
            exact ⟨at_, row, hslot, (recordId_eq hgen).symm.trans hrid, by rwa [hrow_reports] at hrp⟩
          · exact ⟨i, r0, hsi0, hrid, hrp⟩
    | some n =>
      have urgent := hurgent_row n rfl
      have hrow_reports := row_pending_urgent_membership urgent.close_kept urgent.icmp_kept
        urgent.r1_kept urgent.abandoned_kept urgent.urgent urgent.remaining
      obtain ⟨hnd, hmem⟩ := matched_reports_after_urgent hslot hslot' hnm hrec_id'
        hother_id_ne hfwd hback hnodup_prs hprs_iff hrow_reports
      refine ⟨upsertReport prs nm (.urgent n), ?_, hnd, fun i r0 hsi => ?_, hmem⟩
      · rw [pendingReports_append_open_reports hrest hprs]
        exact congrArg (pendingReportsFrom prs) (hurgent_events n rfl)
      · rcases hback i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
        · subst i; subst r0
          rw [urgent.pending]
          refine ⟨fun _ hnil => ?_, fun _ => rfl⟩
          have hh := (hrow_reports (.urgent n)).mpr (Or.inl rfl)
          rw [hnil] at hh
          cases hh
        · exact hpend_iff i r0 hsi0

end TcpLayerCookieInv
