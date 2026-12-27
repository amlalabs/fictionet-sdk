import TcpLayer.Lemmas.NoHangs.MssLeft
import TcpLayer.Lemmas.NoHangs.Deferred.PrepareChosen
import TcpLayer.Lemmas.Timers.Progress.ProgressClause3
import TcpLayer.Lemmas.NoHangs.Unsent.ResetMove
import TcpLayer.Lemmas.Timers.Row.Emit.EmitRowWireSpec
import TcpLayer.Lemmas.Timers.Row.Emit.PreparedSentPostPathMss
import TcpLayer.Effect.Icmp.LimitSegmentKept
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Effect.Tcp.LayerUnsent
import TcpLayer.Effect.Tcp.LayerUnsentNotRow
import TcpLayer.Effect.Tcp.PutsOff
import TcpLayer.Lemmas.NoHangs.Mss.Deferred
import TcpLayer.Effect.Icmp.LimitSegmentFrame

/-! # `unsent` does not raise `mssLeft`

`unsent_mssLeft_le`: `Tcp::unsent_chosen` (lib.rs) on a chosen reset keeps
the rows (`unsent_chosen_reset_fields`); on a chosen row it writes back that
row as `sent` and `refused_after_sent` leave it: its send MSS kept
(`SentCorePreserved.agreed_eq`), its state kept or moved on to one with its
four-tuple (`state_step`). A size refusal (`Tcp::too_large_chosen`) runs
`limit_segment` on the row first, which writes the send MSS only through
`lower_send_mss` and keeps the state (`limit_segment_frame`); when the send
MSS falls the row is written back as it left it; when it is kept,
`limit_segment` wrote only the path MSS (`limit_segment_kept`) and the
refusal is `unsent_chosen` on that row. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopTimersBurst TcpLayerTopTimersBurstHost
open TcpLayerTopRowsInvPlus (TcpTopInvPlus)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- `unsent` keeps every connected row's send MSS, or lowers it, and connects no row. -/
theorem unsent_mssLeft_le {s s₁ s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)}
    {h : List LayerEv} (now : U64)
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {f : fictionet_interface_datagrams.SendRefusal}
    (rel : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s₁))
    (nextRel : TcpTopInvPlus mem laws config key cookieKey deviceMtu s₁ (l ++ es) h)
    (hmove : (tcpTakes mem).LayerInst.unsent s₁ now f = ok s') :
    mssLeft mem s' ≤ mssLeft mem s₁ := by
  by_cases waits : TcpEffect.PutsOff s₁ f
  · exact deferred_mssLeft_le now rel hprep ((TcpEffect.Tcp.layer_unsent_puts_off waits).symm.trans hmove)
  obtain ⟨len, hcl⟩ := prepare_choose_len hprep
  obtain ⟨_, _, hRows, _, _⟩ := rel.toRel.witness
  obtain ⟨count, hcnt, _⟩ := hRows.count_ok
  obtain ⟨_, _, chosen, _⟩ := TcpLayerTopTimersProgress.choose_len_facts mem laws.rows s s₁ now
    (some len) count hcnt rel.clock_inv.clock_lt_far hcl
  rw [mssLeft_eq, mssLeft_eq]
  rcases chosen len rfl with hreset | ⟨at_, _, selected, _⟩
  · have run : Tcp.unsent_chosen mem s₁ now = ok s' :=
      (TcpEffect.Tcp.layer_unsent_not_row mem s₁ now f
        (fun r hr => by rw [hreset] at hr; cases hr)).symm.trans hmove
    obtain ⟨hrows, -⟩ := unsent_chosen_reset_fields mem s₁ s' now hreset run
    unfold mssBudget
    rw [hrows]
  · obtain ⟨c, slotC, ready, _⟩ :=
      TcpLayerTopTimersRowEmit.prepare_row_origin_spec now hd at_ rel.toRel hprep selected
        nextRel.toRel
    obtain ⟨n, hcnt1, hlt, hrow⟩ := slotC
    by_cases large : ∃ limit, f = .TooLarge limit
    · obtain ⟨limit, rfl⟩ := large
      have refused : Tcp.too_large_chosen mem s₁ now (.Segment limit) = ok s' := by
        change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent mem s₁ now
          (.TooLarge limit) = ok s' at hmove
        rw [TcpEffect.Tcp.layer_unsent_eq] at hmove
        exact hmove
      obtain ⟨found, back, rowRead, mutRead⟩ := laws.rows.1 s₁.rows at_
      obtain rfl : found = some c := ok_inj (rowRead.symm.trans hrow)
      obtain ⟨checked, limited, _, taken⟩ := too_large_chosen_row_readback selected mutRead refused
      obtain ⟨newCount, newRead⟩ := laws.rows.2.1 s₁.rows at_ c back mutRead checked
      by_cases lower : checked.incarnation.agreed.send_mss < c.incarnation.agreed.send_mss
      · simp only [lower, ↓reduceIte] at taken
        have run : TcpLayerStepClock.stepped
            { s₁ with rows := back (some checked), prepared := .Nothing } now = s' :=
          ok_inj (by simpa only [TcpLayerStepClock.step_clock_eq, bind_ok,
            Aeneas.Std.uncurry_apply_pair] using taken)
        have hrows : s'.rows = back (some checked) := by
          rw [← run, TcpLayerStepClock.stepped_eq]
        obtain ⟨_, _, _, _, frame⟩ := TcpEffect.limit_segment_frame limited
        have mss : rowMssBudget checked ≤ rowMssBudget c :=
          (rowMssBudget_live_lt ready.live (by rw [frame]) lower).le
        have upd := mssBudget_update mem (s := s₁) (s' := s') (before := c) (after := checked) hcnt1
          (by rw [hrows]; exact newCount.trans hcnt1) hlt hrow
          (by rw [hrows, newRead at_]; simp) (fun j hj => by rw [hrows, newRead j]; simp [hj])
        omega
      · -- The send MSS is kept, so `limit_segment` wrote only the path MSS
        -- (`limit_segment_kept`, the SMSS being at most the send MSS): the refusal is
        -- `unsent_chosen` on the row with that path MSS, and `sent` keeps its send MSS
        -- (`prepared_sent_post_of_run_resolution_fields`).
        simp only [lower, ↓reduceIte] at taken
        obtain ⟨_, _, rows', _⟩ := nextRel.toRel.witness
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, _, _, matched, _⟩ := (rows'.slot_wf at_ c ⟨n, hcnt1, hlt, hrow⟩).connected ready.live
        obtain ⟨pathMss, rfl⟩ := TcpEffect.limit_segment_kept limited lower
          (matched.smss_le_send_mss ready.live)
        let s₂ : Tcp M Bf Rn Rw Ow :=
          { s₁ with rows := back (some { c with incarnation.send_cold.path_mss := pathMss }) }
        have read₂ : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s₂.rows at_ =
            ok (some { c with incarnation.send_cold.path_mss := pathMss }) := by
          show mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some _)) at_ = _
          rw [newRead at_]; simp
        have others₂ : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s₂.rows j = mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s₁.rows j := by
          intro j other
          show mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some _)) j = _
          rw [newRead j]; simp [other]
        obtain ⟨back', c1, hmut', hsent, _, hrows', _, _, _⟩ :=
          unsent_chosen_row_spec mem laws.rows s₂ s' now at_ _ selected read₂ taken
        obtain ⟨core, _⟩ := TcpLayerTopTimersRowEmit.prepared_sent_post_of_run_resolution_fields now hd
          rel.toRel hprep nextRel.toRel selected ⟨n, hcnt1, hlt, hrow⟩
          (rows'.slot_wf at_ c ⟨n, hcnt1, hlt, hrow⟩).planning.bounds pathMss c.incarnation.wait_v6
          c.incarnation.soft_error c.changed c.reports hsent
        let r := unsentAfterSent (planOccupies s₂.built.plan) c1
        have mss : rowMssBudget r ≤ rowMssBudget c :=
          rowMssBudget_le_of_step (after := r) (before := c)
            (congrArg conn.Agreed.send_mss core.agreed_eq) core.state_step
        obtain ⟨hcntBack, hread⟩ := laws.rows.2.1 s₂.rows at_ _ back' hmut' r
        have upd := mssBudget_update mem (s := s₁) (s' := s') (before := c) (after := r) hcnt1
          (by rw [hrows']; exact hcntBack.trans (newCount.trans hcnt1)) hlt hrow
          (by rw [hrows', hread at_]; simp)
          (fun j hj => by rw [hrows', hread j]; simp only [hj, ↓reduceIte]; exact others₂ j hj)
        omega
    · by_cases unreachable : f = .AddressUnreachable6
      · subst f
        obtain ⟨entry, put, read, edit⟩ := laws.rows.1 s₁.rows at_
        obtain rfl : entry = some c := ok_inj (read.symm.trans hrow)
        let failed := TcpEffect.failedResolutionRow c
        let marked : Tcp M Bf Rn Rw Ow :=
          { s₁ with
            rows := put (some failed)
            reports_owed := s₁.reports_owed || failed.reports.pending }
        have refused : Tcp.unsent_chosen mem marked now = ok s' :=
          (TcpEffect.Tcp.layer_unsent_unreachable_row mem s₁ now selected edit).symm.trans hmove
        obtain ⟨countMarked, readMarked⟩ := laws.rows.2.1 s₁.rows at_ c put edit failed
        have atRow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row marked.rows at_ =
            ok (some failed) := by
          change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (put (some failed)) at_ = _
          rw [readMarked at_]; simp
        obtain ⟨back, c1, hmut, hsent, _, hrows', _, _, _⟩ :=
          unsent_chosen_row_spec mem laws.rows marked s' now at_ failed selected atRow refused
        obtain ⟨_, _, rowsPlus, _, _⟩ := nextRel.witness
        obtain ⟨core, _⟩ := TcpLayerTopTimersRowEmit.prepared_sent_post_of_run_resolution_fields
          now hd rel.toRel hprep nextRel.toRel selected ⟨n, hcnt1, hlt, hrow⟩
          (rowsPlus.1.slot_wf at_ c ⟨n, hcnt1, hlt, hrow⟩).planning.bounds
          c.incarnation.send_cold.path_mss failed.incarnation.wait_v6 failed.incarnation.soft_error
          failed.changed failed.reports hsent
        let r := unsentAfterSent (planOccupies s₁.built.plan) c1
        have mss : rowMssBudget r ≤ rowMssBudget c :=
          rowMssBudget_le_of_step (after := r) (before := c)
            (congrArg conn.Agreed.send_mss core.agreed_eq) core.state_step
        obtain ⟨hcntBack, hread⟩ := laws.rows.2.1 marked.rows at_ failed back hmut r
        have upd := mssBudget_update mem (s := s₁) (s' := s') (before := c) (after := r) hcnt1
          (by rw [hrows']; exact hcntBack.trans (countMarked.trans hcnt1)) hlt hrow
          (by rw [hrows', hread at_]; simp)
          (fun j other => by
            rw [hrows', hread j]
            change (if j = at_ then ok (some r) else
              mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (put (some failed)) j) = _
            rw [ite_eq_right other, readMarked j]; simp [other])
        omega
      · have hunsent : Tcp.unsent_chosen mem s₁ now = ok s' := by
          change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent mem s₁ now
            f = ok s' at hmove
          rw [TcpEffect.Tcp.layer_unsent_eq] at hmove
          cases f with
          | TooLarge limit => exact absurd ⟨limit, rfl⟩ large
          | AddressUnreachable6 => exact absurd rfl unreachable
          | Arguments | NoRoute => exact (waits ⟨⟨at_, selected⟩, by simp⟩).elim
          | LocalNetwork => exact hmove
        obtain ⟨back, c1, hmut, hsent, _, hrows', _, _, _⟩ :=
          unsent_chosen_row_spec mem laws.rows s₁ s' now at_ c selected hrow hunsent
        obtain ⟨_, _, rowsPlus, _, _⟩ := nextRel.witness
        have flightWf : RowFlightWf (runsLaw laws) c :=
          (rowsPlus.1.slot_wf at_ c ⟨n, hcnt1, hlt, hrow⟩).planning.bounds
        obtain ⟨core, _⟩ := TcpLayerTopTimersRowEmit.prepared_sent_post_of_run_resolution_fields now hd rel.toRel
          hprep nextRel.toRel selected ⟨n, hcnt1, hlt, hrow⟩ flightWf
          c.incarnation.send_cold.path_mss c.incarnation.wait_v6 c.incarnation.soft_error c.changed c.reports hsent
        let r := unsentAfterSent (planOccupies s₁.built.plan) c1
        have mss : rowMssBudget r ≤ rowMssBudget c :=
          rowMssBudget_le_of_step (after := r) (before := c)
            (congrArg conn.Agreed.send_mss core.agreed_eq) core.state_step
        obtain ⟨hcntBack, hread⟩ := laws.rows.2.1 s₁.rows at_ c back hmut r
        have upd := mssBudget_update mem (s := s₁) (s' := s') (before := c) (after := r) hcnt1
          (by rw [hrows']; exact hcntBack.trans hcnt1) hlt hrow
          (by rw [hrows', hread at_]; simp) (fun j hj => by rw [hrows', hread j]; simp [hj])
        omega

end TcpLayerNoHangs
