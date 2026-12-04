import TcpLayer.Lemmas.RowsInvPlus
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Lemmas.RowsInvPlus.Kit
import TcpLayer.Lemmas.RowsInvPlus.Steps
import TcpLayer.Lemmas.RowsInvPlus.Timers
import TcpLayer.Lemmas.RowsInvPlus.Returns
import TcpLayer.Lemmas.RowsInvPlus.Syn.Emit
import TcpLayer.Lemmas.RowsInvPlus.Syn.Rto
import TcpLayer.Lemmas.Row.Path.Native
import TcpLayer.Lemmas.Timers.Deferred
import TcpLayer.Lemmas.Timers.Chosen
import TcpLayer.Lemmas.Timers.Reset
import TcpLayer.Lemmas.Timers.Progress.Wrap
import TcpLayer.Lemmas.Timers.ColdReset
import TcpLayer.Lemmas.Timers.Row.Deferred
import TcpLayer.Lemmas.Timers.OfferRow
import TcpLayer.Lemmas.Timers.OfferRow.Inputs
import TcpLayer.Lemmas.Timers.IdleRestart
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok
import TcpLayer.Lemmas.Timers.Tick.RecordInputs
import TcpLayer.Lemmas.Timers.Tick.Residual
import TcpLayer.Lemmas.Timers.Tick.HeldFuture
import TcpLayer.Lemmas.Timers.Row.Emit
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs
import TcpLayer.Lemmas.Timers.Emit.Sent
import TcpLayer.Step.Timers.PrepareCompose
import TcpLayer.Lemmas.Timers.Finished
import TcpLayer.Top.Phases
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.MinimalDefs
import TcpLayer.Lemmas.RowsInvPlus.Prepare.StepClock
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Reset.Write
/-! # TcpLayerTopRowsInvPlusPrepare: the queued and pending reset lifecycle: deferred, emit, unsent, prepare -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowRecovery (RowRecovery KarnUnsampled RtoEst LastSendLe)
open TcpLayerTopRowReads (RowReads SynSentFresh CrossingTaken CrossingAwaited
  OurSynIss PeerSynIrs UnsentWnd UnsentCrossing AwaitedSyns ReopenedSettled FinAckOwed
  AwaitedFresh SynRecvMaxLe)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopTimersChosen (deferRow canArmDeferredFirst firstDeferredEvent)
open TcpLayerStepClock (effNow effNow_val stepped stepped_clock step_clock_eq)
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec add_ok)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowsInvPlusPrepare

section ResetLifecycle
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Unconditional `Layer.deferred` on `Prepared.Reset` over `TcpTopInvPlus`. -/
theorem deferred_reset_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64)
    (H : TcpTopInvPlus mem laws config key s l h)
    (hp : s.prepared = Prepared.Reset)
    (howed_pos : 0 < s.owed_len.val)
    (hdef_at : s.deferred_mask ≠ 0#u8 → s.deferred_at = effNow s now) :
    ∃ s'' es, (tcpTakes mem).LayerInst.deferred s now = ok s'' ∧
      TcpTopInvPlus mem laws config key s'' (l ++ es) h ∧
      (tcpHostForm config.receive_bytes key).At
        ((tcpHostForm config.receive_bytes key).clock l now) es ∧
      OnTime (tcpHostForm config.receive_bytes key) l es
        ((tcpHostForm config.receive_bytes key).clock l now)
        ((tcpHostForm config.receive_bytes key).clock l now) := by
  obtain ⟨cs, hR, hRows, hnb, hdue⟩ := H.witness
  obtain ⟨_, hs1_rows, hs1_clk, _, _, hR1, hRows1, hnb1, hdue1, hAt, hOn⟩ :=
    step_clock_rel_with_reads_plus now H.toRel hR hRows hnb hdue
  set es : List (CallsEv Msg) := if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else []
  let s1 := stepped s now
  let s'' : Tcp M Bf Rn Rw Ow :=
    { s1 with
      prepared := Prepared.Nothing,
      deferred_mask := s.deferred_mask ||| DEFERRED_OWED,
      deferred_at := effNow s now }
  have hdef_eq : (tcpTakes mem).LayerInst.deferred s now = ok s'' :=
    TcpLayerTopTimersChosen.deferred_chosen_reset mem s now hp
  obtain ⟨s''_0, es_0, hdef0, hRel0, _, _⟩ :=
    TcpLayerTopTimersReset.deferred_reset_rel now H.toRel hp howed_pos hdef_at
  obtain rfl := ok_inj (hdef0.symm.trans hdef_eq)
  -- `s''` shares `rows`, `clock`, and `reports_owed` with `s1 = stepped s now`, and `es` is `step_clock`'s log.
  obtain ⟨hRows'', hnb'', hdue''⟩ :=
    tcpWitness_congr (a := s1) (b := s'') rfl rfl rfl hRows1 hnb1 hdue1
  -- Build `ClockInv` and `HostQueueInv` on `s''` and `l ++ es`.
  have hPlus1 := (step_clock_plus now H).1
  have hci1 := hPlus1.clock_inv
  have hq1 := hPlus1.host_queue
  have hs1_dm : s1.deferred_mask = s.deferred_mask := by unfold s1 stepped; split <;> rfl
  have hs1_da : s1.deferred_at = s.deferred_at := by unfold s1 stepped; split <;> rfl
  have hs1_ol : s1.owed_len = s.owed_len := by unfold s1 stepped; split <;> rfl
  have hor_owed_ne : (s.deferred_mask ||| DEFERRED_OWED) ≠ 0#u8 := by
    intro h0
    have hv : (s.deferred_mask ||| DEFERRED_OWED).val = 0 := congrArg UScalar.val h0
    rw [UScalar.val_or, show DEFERRED_OWED.val = 2 by unfold DEFERRED_OWED; rfl] at hv
    have hb : (s.deferred_mask.val ||| 2).testBit 1 = (0 : Nat).testBit 1 := congrArg (·.testBit 1) hv
    rw [Nat.testBit_or, show (2 : Nat).testBit 1 = true from rfl, Bool.or_true] at hb
    cases hb
  have hor_owed_bits :
      ((s.deferred_mask ||| DEFERRED_OWED) &&& ~~~(DEFERRED_ROWS ||| DEFERRED_OWED)) = 0#u8 := by
    have hm : (s.deferred_mask &&& ~~~(DEFERRED_ROWS ||| DEFERRED_OWED)).bv = 0#8 := by
      rw [H.host_queue.deferred_mask_bits]; rfl
    apply UScalar.eq_of_val_eq
    have hbv : ((s.deferred_mask ||| DEFERRED_OWED) &&& ~~~(DEFERRED_ROWS ||| DEFERRED_OWED)).bv = 0#8 := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      have hmi := congrArg (fun x : BitVec 8 => x[i]) hm
      simp only [UScalar.bv_and, UScalar.bv_not, UScalar.bv_or,
        BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_or, BitVec.getElem_zero] at hmi ⊢
      cases hm1 : s.deferred_mask.bv[i] <;> cases hr1 : DEFERRED_ROWS.bv[i] <;>
        cases ho1 : DEFERRED_OWED.bv[i] <;> simp [hm1, hr1, ho1] at hmi ⊢
    exact congrArg BitVec.toNat hbv
  have hor_owed_rows :
      (s.deferred_mask &&& DEFERRED_ROWS) ≠ 0#u8 →
      ((s.deferred_mask ||| DEFERRED_OWED) &&& DEFERRED_ROWS) ≠ 0#u8 := by
    intro hne h0
    apply hne
    apply UScalar.eq_of_val_eq
    have hbv0 : ((s.deferred_mask ||| DEFERRED_OWED) &&& DEFERRED_ROWS).bv = 0#8 := by rw [h0]; rfl
    have hbv : (s.deferred_mask &&& DEFERRED_ROWS).bv = 0#8 := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      have hmi := congrArg (fun x : BitVec 8 => x[i]) hbv0
      simp only [UScalar.bv_and, UScalar.bv_or, BitVec.getElem_and, BitVec.getElem_or,
        BitVec.getElem_zero] at hmi ⊢
      cases hm1 : s.deferred_mask.bv[i] <;> cases hr1 : DEFERRED_ROWS.bv[i] <;>
        cases ho1 : DEFERRED_OWED.bv[i] <;> simp [hm1, hr1, ho1] at hmi ⊢
    exact congrArg BitVec.toNat hbv
  have hClk'' : ClockInv mem laws config.receive_bytes key s'' (l ++ es) :=
    { hci1 with
      deferred_clock := fun _ => by change (effNow s now).val ≤ s1.clock.val; rw [hs1_clk] }
  have hQ'' : HostQueueInv mem laws s'' (l ++ es) :=
    { owed_match := hq1.owed_match
      deferred_rows_sync := fun ⟨i, r, hs, hst, hbit⟩ => by
        have h1 := hq1.deferred_rows_sync ⟨i, r, hs, hst, hbit⟩
        rw [hs1_dm] at h1
        exact hor_owed_rows h1
      deferred_row_logged := fun i r hs hst hbit => by
        have h1 := hq1.deferred_rows_sync ⟨i, r, hs, hst, hbit⟩
        rw [hs1_dm] at h1
        have hdm_ne : s.deferred_mask ≠ 0#u8 := fun h0 => by
          apply h1; rw [h0]; apply UScalar.eq_of_val_eq; rw [UScalar.val_and]; simp
        have hlog := hq1.deferred_row_logged i r hs hst hbit
        rw [hs1_da, hdef_at hdm_ne] at hlog
        exact hlog
      deferred_tw_live := fun i r hs hst hbit => by
        have h1 := hq1.deferred_rows_sync ⟨i, r, hs, hst, hbit⟩
        rw [hs1_dm] at h1
        have hdm_ne : s.deferred_mask ≠ 0#u8 := fun h0 => by
          apply h1; rw [h0]; apply UScalar.eq_of_val_eq; rw [UScalar.val_and]; simp
        have hlog := hq1.deferred_tw_live i r hs hst hbit
        rw [hs1_da, hdef_at hdm_ne] at hlog
        exact hlog
      deferred_owed_imp := fun _ => by change 0 < s1.owed_len.val; rw [hs1_ol]; exact howed_pos
      deferred_mask_bits := hor_owed_bits
      deferred_at_far := fun h0 => absurd h0 hor_owed_ne
      reports_owed_sound := hq1.reports_owed_sound
      advice_owed_sound := hq1.advice_owed_sound
      pending_reports_match := hq1.pending_reports_match }
  exact ⟨s'', es, hdef_eq,
    ⟨hPlus1.kept, hClk'', hQ'', ⟨cs, hR1, hRows'', hnb'', hdue''⟩,
      hPlus1.no_wire_close, hPlus1.no_rtt_cleared, hPlus1.open_first⟩,
    hAt, hOn⟩

/-- Unconditional `Layer.emit` on `Prepared.Reset` over `TcpTopInvPlus`. -/
theorem emit_reset_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (rq : fictionet_interface_datagrams.IpSend U32 Unit) (out : Slice U8)
    (H : TcpTopInvPlus mem laws config key s l h)
    (hp : s.prepared = Prepared.Reset)
    (hpos : 0 < s.owed_len.val)
    (hrq : send_of_owed (((owedLaw laws).view s.owed).val[s.owed_start.val]'H.clock_inv.owed_start_lt)
      (if (((owedLaw laws).view s.owed).val[s.owed_start.val]'H.clock_inv.owed_start_lt).ts_present
       then 32#usize else fictionet_proto_tcp.segment.FIXED_LEN) = ok rq)
    (hout : out.length =
      if (((owedLaw laws).view s.owed).val[s.owed_start.val]'H.clock_inv.owed_start_lt).ts_present
      then 32 else 20) :
    ∃ s'' out' es, (tcpTakes mem).LayerInst.emit s now out = ok (s'', out') ∧
      out'.length = (if (((owedLaw laws).view s.owed).val[s.owed_start.val]'H.clock_inv.owed_start_lt).ts_present
        then 32 else 20) ∧
      TcpTopInvPlus mem laws config key s'' (l ++ es) (h ++ [.down (.unit rq out'.val)]) ∧
      (tcpHostForm config.receive_bytes key).At
        ((tcpHostForm config.receive_bytes key).clock l now) es ∧
      OnTime (tcpHostForm config.receive_bytes key) l es
        ((tcpHostForm config.receive_bytes key).clock l now)
        ((tcpHostForm config.receive_bytes key).clock l now) := by
  obtain ⟨s'', out', _, hemit, hlen', _, _, _⟩ :=
    TcpLayerTopTimersReset.emit_reset_rel now rq out H.toRel hp hpos hrq hout
  obtain ⟨cs, hR, ⟨hRows, hRec⟩, hnb, hdue⟩ := H.witness
  have hci := H.clock_inv
  have hq := H.host_queue
  -- Read back `write_chosen` on `s` (`prepared = .Reset`)
  have hwc : Tcp.write_chosen mem s now out = ok (s'', out') := hemit
  unfold Tcp.write_chosen at hwc
  rw [step_clock_eq, bind_ok] at hwc
  let s1 := stepped s now
  have hs1_prep : s1.prepared = Prepared.Reset := by unfold s1 stepped; split <;> exact hp
  have hs1_rows : s1.rows = s.rows := by unfold s1 stepped; split <;> rfl
  have hs1_clk : s1.clock = effNow s now := stepped_clock s now
  have hs1_key : s1.key = s.key := by unfold s1 stepped; split <;> rfl
  have hs1_ow : s1.owed = s.owed := by unfold s1 stepped; split <;> rfl
  have hs1_os : s1.owed_start = s.owed_start := by unfold s1 stepped; split <;> rfl
  have hs1_ol : s1.owed_len = s.owed_len := by unfold s1 stepped; split <;> rfl
  have hs1_ro : s1.reports_owed = s.reports_owed := by unfold s1 stepped; split <;> rfl
  have hs1_ao : s1.advice_owed = s.advice_owed := by unfold s1 stepped; split <;> rfl
  have hs1_turn : s1.turn = s.turn := by unfold s1 stepped; split <;> rfl
  have hs1_dm : s1.deferred_mask = s.deferred_mask := by unfold s1 stepped; split <;> rfl
  have hs1_da : s1.deferred_at = s.deferred_at := by unfold s1 stepped; split <;> rfl
  simp only [uncurry_apply_pair, show (stepped s now).prepared = .Reset from hs1_prep] at hwc
  obtain ⟨⟨s_wr, out_wr⟩, hwr, hwc⟩ := bind_ok_inv hwc
  simp only [uncurry_apply_pair] at hwc
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hwc)
  have hstart1 : s1.owed_start.val < ((owedLaw laws).view s1.owed).length := by
    rw [hs1_ow, hs1_os]; exact hci.owed_start_lt
  have hlen1 : s1.owed_len.val ≤ ((owedLaw laws).view s1.owed).length := by
    rw [hs1_ow, hs1_ol]; exact hci.owed_len_le
  have hpos1 : 0 < s1.owed_len.val := by rw [hs1_ol]; exact hpos
  have ho_eq : ((owedLaw laws).view s1.owed).val[s1.owed_start.val]'hstart1 =
      ((owedLaw laws).view s.owed).val[s.owed_start.val]'hci.owed_start_lt := by
    simp only [hs1_ow, hs1_os]
  obtain ⟨r, henc_eq, hsp, hdp, hsq, hak, hfl, hwn, hur, hop, hdt⟩ :=
    write_reset_encodes_owed (laws := laws) s1 out hstart1 (by rw [ho_eq]; exact hout) hwr
  rw [ho_eq] at henc_eq hsp hdp hsq hak hfl hop
  -- Extract `take_owed` inside `hwr` for `s_wr`'s fields
  have hs_wr_fields :
      s_wr.rows = s.rows ∧ s_wr.clock = effNow s now ∧ s_wr.key = s.key ∧ s_wr.owed = s.owed ∧
      s_wr.reports_owed = s.reports_owed ∧ s_wr.advice_owed = s.advice_owed ∧ s_wr.turn = s.turn ∧
      s_wr.deferred_mask = s.deferred_mask &&& ~~~DEFERRED_OWED ∧
      s_wr.deferred_at = (if (s.deferred_mask &&& ~~~DEFERRED_OWED) != 0#u8 then s.deferred_at else seq.FAR) ∧
      s_wr.owed_start.val = (s.owed_start.val + 1) % ((owedLaw laws).view s.owed).length ∧
      s_wr.owed_len.val = s.owed_len.val - 1 ∧
      s_wr.owed_start.val < ((owedLaw laws).view s.owed).length := by
    unfold Tcp.write_reset at hwr
    obtain ⟨⟨_, s_tk⟩, htk, hwr⟩ := bind_ok_inv hwr
    simp only [uncurry_apply_pair] at hwr
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩ :=
      take_owed_fields_readback (laws := laws) s1 hstart1 hlen1 hpos1 htk
    rw [hs1_rows] at f1; rw [hs1_clk] at f2; rw [hs1_key] at f3; rw [hs1_ow] at f4 f10 f12
    rw [hs1_ro] at f5; rw [hs1_ao] at f6; rw [hs1_turn] at f7; rw [hs1_dm] at f8 f9
    rw [hs1_da] at f9; rw [hs1_os] at f10; rw [hs1_ol] at f11
    obtain ⟨_, _, hwr⟩ := bind_ok_inv hwr
    split at hwr
    · obtain ⟨_, _, hwr⟩ := bind_ok_inv hwr
      simp only [lift, bind_ok] at hwr
      obtain ⟨_, _, hwr⟩ := bind_ok_inv hwr
      obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hwr)
      exact ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩
    · simp only [lift, bind_ok] at hwr
      obtain ⟨_, _, hwr⟩ := bind_ok_inv hwr
      obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hwr)
      exact ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩ := hs_wr_fields
  set o := ((owedLaw laws).view s.owed).val[s.owed_start.val]'hci.owed_start_lt
  obtain ⟨ost, host_eq, host_len, host_rep, -⟩ := hq.owed_match
  have hrep_ne : ost.replies ≠ [] := by intro h0; rw [h0] at host_len; simp at host_len; omega
  rcases List.exists_cons_of_ne_nil hrep_ne with ⟨entry, rest, hrep_eq⟩
  obtain ⟨item0, ent0, hitem0, hent0, hmatch⟩ := host_rep 0 hpos
  have hidx0 : (s.owed_start.val + 0) % ((owedLaw laws).view s.owed).length = s.owed_start.val := by
    rw [Nat.add_zero, Nat.mod_eq_of_lt hci.owed_start_lt]
  rw [hidx0, List.getElem?_eq_getElem hci.owed_start_lt] at hitem0
  obtain rfl := Option.some.inj hitem0
  rw [hrep_eq] at hent0
  obtain rfl := Option.some.inj hent0
  have hlen_u_le : (if o.ts_present then 32#usize else fictionet_proto_tcp.segment.FIXED_LEN).val ≤ 4294967295 := by
    cases o.ts_present <;> simp [fictionet_proto_tcp.segment.FIXED_LEN]
  obtain ⟨hrq_src, hrq_dst, hrq_proto, hrq_tos, hrq_hop, hrq_df, hrq_pay⟩ :=
    TcpLayerTopTimersReset.send_of_owed_fields o _ hlen_u_le rq hrq
  have hrq_pay' : rq.payload.val = if o.ts_present then 32 else 20 := by
    rw [hrq_pay]; cases o.ts_present <;> simp [fictionet_proto_tcp.segment.FIXED_LEN]
  have hclk_le : s.clock.val ≤ (effNow s now).val := by rw [effNow_val]; exact Nat.le_max_right _ _
  obtain ⟨prs, hprs, -⟩ := hq.pending_reports_match
  cases entry with
  | reply arr seg bs =>
    obtain ⟨ha_dst, ha_src, _, _, hseg_sp, hseg_dp, hseg_sq, hseg_ak, hseg_fl,
      hseg_wn, hseg_ur, hseg_dt, hseg_op, hbs_eq, _⟩ := hmatch
    let ev : CallsEv Msg := .sendReply (effNow s now).val arr seg bs
    have hocts_eq : tcpOcts out_wr.val = bs := by
      rw [henc_eq, hbs_eq]
      exact encode_eq_of_fields_local _ r seg (hsp.trans hseg_sp.symm) (hdp.trans hseg_dp.symm)
        (hsq.trans hseg_sq.symm) (hak.trans hseg_ak.symm) (hfl.trans hseg_fl.symm)
        (hwn.trans hseg_wn.symm) (hur.trans hseg_ur.symm) (hop.trans hseg_op.symm) (hdt.trans hseg_dt.symm)
    have hstep : HostCalls.owedStep ost ev = some { ost with replies := rest } := by
      simp [HostCalls.owedStep, ev, hrep_eq]
    have hnd : NonDecreasing (l ++ [ev]) :=
      TcpLayerTopTimersReset.nonDecreasing_append_singleton hci.non_decreasing
        (fun e he ta hta => le_trans (TcpLayerTopTimersReset.calls_time_le_clock hci e he ta hta) hclk_le) rfl
    have hKept' : Kept (tcpHostForm config.receive_bytes key) tcpReading (l ++ [ev])
        (h ++ [.down (.unit rq out_wr.val)]) :=
      TcpLayerTopTimersReset.kept_append_down_unit H.kept (by simp [toHostLog, ev]) rfl rfl rfl rfl
        (by
          simp only [tcpReading]
          exact ⟨hrq_src.trans ha_dst.symm, hrq_dst.trans ha_src.symm, hrq_proto,
            by rw [hrq_pay', ← hlen'], hocts_eq⟩)
        ⟨{ ost with replies := rest }, by unfold owedState at host_eq ⊢; rw [owedFrom_append, host_eq]; simp [owedFrom, hstep]⟩
        ⟨prs, by unfold pendingReports at hprs ⊢; rw [pendingReportsFrom_append, hprs]; rfl⟩
        hnd
    obtain ⟨hClk', hQ'⟩ := pop_owed_host_queue_and_clock (s'' := { s_wr with prepared := .Nothing })
      now ev ost (.reply arr seg bs) rest
      H.toRel f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 host_eq hrep_eq hstep rfl
      (by simp [toHostLog, ev]) (fun _ => rfl)
    have hsame : toHostLog (l ++ [ev]) = toHostLog l := by simp [toHostLog_append, toHostLog, ev]
    have hStep := recordsStep_same_host_same_rows (s' := { s_wr with prepared := .Nothing })
      hR hRows hnb hdue f1 (by change s.clock.val ≤ s_wr.clock.val; rw [f2]; exact hclk_le)
      f5 hsame
      (TcpLayerTopTimersReset.recoverable_back_of_own ⟨rfl, rfl⟩ rfl
        (by rw [← hci.clock_eq]; exact hclk_le))
    have ⟨cs', hR', hRows', hnb', hdue', _⟩ := hStep
    have hRel' : TcpTopRel mem laws config key { s_wr with prepared := .Nothing } (l ++ [ev])
        (h ++ [.down (.unit rq out_wr.val)]) :=
      ⟨hKept', hClk', hQ', ⟨cs', hR', hRows', hnb', hdue'⟩,
        hsame.symm ▸ H.no_wire_close, hsame.symm ▸ H.no_rtt_cleared, hsame.symm ▸ H.open_first⟩
    have hAt : (tcpHostForm config.receive_bytes key).At
        ((tcpHostForm config.receive_bytes key).clock l now) [ev] := by
      intro e he t' ht'
      simp only [List.mem_singleton] at he; subst he
      rw [← TcpLayerTopTimersReset.effNow_eq_clock now hci]; exact (Option.some.inj ht').symm
    have hRows_cs : RowsInv mem laws config key { s_wr with prepared := .Nothing } cs (l ++ [ev]) := by
      have hslot_iff : ∀ i row, SlotSome mem { s_wr with prepared := .Nothing } i row ↔ SlotSome mem s i row :=
        fun i row => by unfold SlotSome; exact f1 ▸ Iff.rfl
      exact
        { count_ok := by dsimp only; rw [f1]; exact hRows.count_ok
          gen_mono := fun i row g hs hg => by
            rw [hslot_iff] at hs; rw [hsame] at hg; exact hRows.gen_mono i row g hs hg
          cold_mask_sound := fun i row hs => hRows.cold_mask_sound i row ((hslot_iff i row).1 hs)
          live_no_reset := fun i row hs => hRows.live_no_reset i row ((hslot_iff i row).1 hs)
          live_no_close_report := fun i row hs => hRows.live_no_close_report i row ((hslot_iff i row).1 hs)
          est_fin_none := fun i row hs => hRows.est_fin_none i row ((hslot_iff i row).1 hs)
          est_recv_fin := fun i row hs => hRows.est_recv_fin i row ((hslot_iff i row).1 hs)
          rx_shift_eq := fun i row hs => hRows.rx_shift_eq i row ((hslot_iff i row).1 hs)
          retrans_limits_wf := fun i row hs => hRows.retrans_limits_wf i row ((hslot_iff i row).1 hs)
          syn_una_iss_sync := fun i row hs => hRows.syn_una_iss_sync i row ((hslot_iff i row).1 hs)
          ts_offset_sync := fun i row hs => hRows.ts_offset_sync i row ((hslot_iff i row).1 hs)
          receive_shift_sync := fun i row hs => hRows.receive_shift_sync i row ((hslot_iff i row).1 hs)
          pre_sync_clean := fun i row hs => hRows.pre_sync_clean i row ((hslot_iff i row).1 hs)
          send_max_le_buf := fun i row hs => hRows.send_max_le_buf i row ((hslot_iff i row).1 hs)
          reopen_no_syn_data := fun nm hnm => by rw [hsame] at hnm; exact hRows.reopen_no_syn_data nm hnm
          listen_start_clean := fun nm hnm => by rw [hsame] at hnm; exact hRows.listen_start_clean nm hnm
          all_syns_ws := fun nm hnm => by rw [hsame] at hnm; exact hRows.all_syns_ws nm hnm
          slot_wf := fun i row hs => by
            have hli := (hRows.slot_wf i row ((hslot_iff i row).1 hs)).listener
            have hft := (hRows.slot_wf i row ((hslot_iff i row).1 hs)).connected
            refine { (hRows.slot_wf i row ((hslot_iff i row).1 hs)) with
                listener := fun hl => ?_
                connected := fun hf => ?_ }
            · obtain ⟨a, inc, b, hm, c⟩ := hli hl; exact ⟨a, inc, b, rmi_same_host_local _ _ hsame hm, c⟩
            · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
                a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, inc, b, hm, c⟩ := hft hf
              exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
                a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, inc, b, rmi_same_host_local _ _ hsame hm, c⟩
          closed_inc_ended := fun nm hnm inc hinc hno => by
            rw [hsame] at hnm
            obtain ⟨he1, he2, he3⟩ := hRows.closed_inc_ended nm hnm inc hinc (fun ⟨i, row, hs, hst, hid, hm⟩ =>
              hno ⟨i, row, (hslot_iff i row).2 hs, hst, hid, rmi_same_host_local _ _ hsame hm⟩)
            exact ⟨he1, he2, fun hrec' =>
              let ⟨ha, hf⟩ := he3 (TcpLayerTopTimersReset.recoverable_back_of_own ⟨rfl, rfl⟩ rfl
                (by rw [← hci.clock_eq]; exact hclk_le) hrec')
              ⟨TcpLayerTopRecoverable.ackDeadlinesOkCalls_append_right ha,
               TcpLayerTopRecoverable.finishedAckOkCalls_append_right hf⟩⟩
          unique_tcb := fun i j r1 r2 hij hs1 hs2 =>
            hRows.unique_tcb i j r1 r2 hij ((hslot_iff i r1).1 hs1) ((hslot_iff j r2).1 hs2)
          unique_listen := fun i j r1 r2 hij hs1 hs2 =>
            hRows.unique_listen i j r1 r2 hij ((hslot_iff i r1).1 hs1) ((hslot_iff j r2).1 hs2)
          reopen_saved_sync := fun i row inc ha htw =>
            hRows.reopen_saved_sync i row inc
              ⟨(hslot_iff i row).1 ha.1, ha.2.1, ha.2.2.1, rmi_same_host_local _ _ hsame.symm ha.2.2.2⟩ htw }
    have hOn : OnTime (tcpHostForm config.receive_bytes key) l [ev]
        ((tcpHostForm config.receive_bytes key).clock l now)
        ((tcpHostForm config.receive_bytes key).clock l now) := by
      rw [← TcpLayerTopTimersReset.effNow_eq_clock now hci]
      exact TcpLayerTopRecoverable.onTime_of_rel_same_host hci hClk' hQ' hR hRows hRows_cs hsame
        hclk_le (by change s_wr.clock.val ≤ (effNow s now).val; rw [f2]) hKept'.allowed.2.2.2.2.1
    exact ⟨{ s_wr with prepared := .Nothing }, out_wr, [ev], hemit, hlen',
      TcpTopInvPlus.of_step hRel' hStep hRec, hAt, hOn⟩
  | conn src' dst' tx more =>
    obtain ⟨hsrc', hdst', hds, htl, hseg_sp, hseg_dp, hseg_sq, hseg_ak, hseg_fl,
      hseg_wn, hseg_ur, hseg_dt, hseg_op, hbs_eq, hdf, hect, _⟩ := hmatch
    let ev : CallsEv Msg := .sendConnReply (effNow s now).val src' dst' tx more
    have hocts_eq : tcpOcts out_wr.val = tx.bytes := by
      rw [henc_eq, hbs_eq]
      exact encode_eq_of_fields_local _ r tx.seg (hsp.trans hseg_sp.symm) (hdp.trans hseg_dp.symm)
        (hsq.trans hseg_sq.symm) (hak.trans hseg_ak.symm) (hfl.trans hseg_fl.symm)
        (hwn.trans hseg_wn.symm) (hur.trans hseg_ur.symm) (hop.trans hseg_op.symm) (hdt.trans hseg_dt.symm)
    have hstep : HostCalls.owedStep ost ev = some { ost with replies := rest } := by
      simp [HostCalls.owedStep, ev, hrep_eq]
    have hnd : NonDecreasing (l ++ [ev]) :=
      TcpLayerTopTimersReset.nonDecreasing_append_singleton hci.non_decreasing
        (fun e he ta hta => le_trans (TcpLayerTopTimersReset.calls_time_le_clock hci e he ta hta) hclk_le) rfl
    have hKept' : Kept (tcpHostForm config.receive_bytes key) tcpReading (l ++ [ev])
        (h ++ [.down (.unit rq out_wr.val)]) :=
      TcpLayerTopTimersReset.kept_append_down_unit H.kept (by simp [toHostLog, ev]) rfl rfl rfl rfl
        (by
          simp only [tcpReading]
          exact ⟨hrq_src.trans hsrc'.symm, hrq_dst.trans hdst'.symm, hrq_proto,
            hrq_df.trans hdf.symm, by rw [hrq_tos]; exact hds,
            fun v hv => htl v (by rw [← hrq_hop]; exact hv),
            by rw [hrq_tos]; exact hect.symm, by rw [hrq_pay', ← hlen'], hocts_eq⟩)
        ⟨{ ost with replies := rest }, by unfold owedState at host_eq ⊢; rw [owedFrom_append, host_eq]; simp [owedFrom, hstep]⟩
        ⟨prs, by unfold pendingReports at hprs ⊢; rw [pendingReportsFrom_append, hprs]; rfl⟩
        hnd
    obtain ⟨hClk', hQ'⟩ := pop_owed_host_queue_and_clock (s'' := { s_wr with prepared := .Nothing })
      now ev ost (.conn src' dst' tx more) rest
      H.toRel f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 host_eq hrep_eq hstep rfl
      (by simp [toHostLog, ev]) (fun _ => rfl)
    have hsame : toHostLog (l ++ [ev]) = toHostLog l := by simp [toHostLog_append, toHostLog, ev]
    have hrec_bk := TcpLayerTopTimersReset.recoverable_back_of_own (l := l) (ev := ev)
      ⟨rfl, rfl⟩ rfl (by rw [← hci.clock_eq]; exact hclk_le)
    have hStep := recordsStep_same_host_same_rows (s' := { s_wr with prepared := .Nothing })
      hR hRows hnb hdue f1 (by change s.clock.val ≤ s_wr.clock.val; rw [f2]; exact hclk_le)
      f5 hsame hrec_bk
    have ⟨cs', hR', hRows', hnb', hdue', _⟩ := hStep
    have hRel' : TcpTopRel mem laws config key { s_wr with prepared := .Nothing } (l ++ [ev])
        (h ++ [.down (.unit rq out_wr.val)]) :=
      ⟨hKept', hClk', hQ', ⟨cs', hR', hRows', hnb', hdue'⟩,
        hsame.symm ▸ H.no_wire_close, hsame.symm ▸ H.no_rtt_cleared, hsame.symm ▸ H.open_first⟩
    have hAt : (tcpHostForm config.receive_bytes key).At
        ((tcpHostForm config.receive_bytes key).clock l now) [ev] := by
      intro e he t' ht'
      simp only [List.mem_singleton] at he; subst he
      rw [← TcpLayerTopTimersReset.effNow_eq_clock now hci]; exact (Option.some.inj ht').symm
    have hRows_cs : RowsInv mem laws config key { s_wr with prepared := .Nothing } cs (l ++ [ev]) := by
      have hslot_iff : ∀ i row, SlotSome mem { s_wr with prepared := .Nothing } i row ↔ SlotSome mem s i row :=
        fun i row => by unfold SlotSome; exact f1 ▸ Iff.rfl
      exact
        { count_ok := by dsimp only; rw [f1]; exact hRows.count_ok
          gen_mono := fun i row g hs hg => by
            rw [hslot_iff] at hs; rw [hsame] at hg; exact hRows.gen_mono i row g hs hg
          cold_mask_sound := fun i row hs => hRows.cold_mask_sound i row ((hslot_iff i row).1 hs)
          live_no_reset := fun i row hs => hRows.live_no_reset i row ((hslot_iff i row).1 hs)
          live_no_close_report := fun i row hs => hRows.live_no_close_report i row ((hslot_iff i row).1 hs)
          est_fin_none := fun i row hs => hRows.est_fin_none i row ((hslot_iff i row).1 hs)
          est_recv_fin := fun i row hs => hRows.est_recv_fin i row ((hslot_iff i row).1 hs)
          rx_shift_eq := fun i row hs => hRows.rx_shift_eq i row ((hslot_iff i row).1 hs)
          retrans_limits_wf := fun i row hs => hRows.retrans_limits_wf i row ((hslot_iff i row).1 hs)
          syn_una_iss_sync := fun i row hs => hRows.syn_una_iss_sync i row ((hslot_iff i row).1 hs)
          ts_offset_sync := fun i row hs => hRows.ts_offset_sync i row ((hslot_iff i row).1 hs)
          receive_shift_sync := fun i row hs => hRows.receive_shift_sync i row ((hslot_iff i row).1 hs)
          pre_sync_clean := fun i row hs => hRows.pre_sync_clean i row ((hslot_iff i row).1 hs)
          send_max_le_buf := fun i row hs => hRows.send_max_le_buf i row ((hslot_iff i row).1 hs)
          reopen_no_syn_data := fun nm hnm => by rw [hsame] at hnm; exact hRows.reopen_no_syn_data nm hnm
          listen_start_clean := fun nm hnm => by rw [hsame] at hnm; exact hRows.listen_start_clean nm hnm
          all_syns_ws := fun nm hnm => by rw [hsame] at hnm; exact hRows.all_syns_ws nm hnm
          slot_wf := fun i row hs => by
            have hli := (hRows.slot_wf i row ((hslot_iff i row).1 hs)).listener
            have hft := (hRows.slot_wf i row ((hslot_iff i row).1 hs)).connected
            refine { (hRows.slot_wf i row ((hslot_iff i row).1 hs)) with
                listener := fun hl => ?_
                connected := fun hf => ?_ }
            · obtain ⟨a, inc, b, hm, c⟩ := hli hl; exact ⟨a, inc, b, rmi_same_host_local _ _ hsame hm, c⟩
            · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
                a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, inc, b, hm, c⟩ := hft hf
              exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
                a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, inc, b, rmi_same_host_local _ _ hsame hm, c⟩
          closed_inc_ended := fun nm hnm inc hinc hno => by
            rw [hsame] at hnm
            obtain ⟨he1, he2, he3⟩ := hRows.closed_inc_ended nm hnm inc hinc (fun ⟨i, row, hs, hst, hid, hm⟩ =>
              hno ⟨i, row, (hslot_iff i row).2 hs, hst, hid, rmi_same_host_local _ _ hsame hm⟩)
            exact ⟨he1, he2, fun hrec' =>
              let ⟨ha, hf⟩ := he3 (hrec_bk hrec')
              ⟨TcpLayerTopRecoverable.ackDeadlinesOkCalls_append_right ha,
               TcpLayerTopRecoverable.finishedAckOkCalls_append_right hf⟩⟩
          unique_tcb := fun i j r1 r2 hij hs1 hs2 =>
            hRows.unique_tcb i j r1 r2 hij ((hslot_iff i r1).1 hs1) ((hslot_iff j r2).1 hs2)
          unique_listen := fun i j r1 r2 hij hs1 hs2 =>
            hRows.unique_listen i j r1 r2 hij ((hslot_iff i r1).1 hs1) ((hslot_iff j r2).1 hs2)
          reopen_saved_sync := fun i row inc ha htw =>
            hRows.reopen_saved_sync i row inc
              ⟨(hslot_iff i row).1 ha.1, ha.2.1, ha.2.2.1, rmi_same_host_local _ _ hsame.symm ha.2.2.2⟩ htw }
    have hOn : OnTime (tcpHostForm config.receive_bytes key) l [ev]
        ((tcpHostForm config.receive_bytes key).clock l now)
        ((tcpHostForm config.receive_bytes key).clock l now) := by
      rw [← TcpLayerTopTimersReset.effNow_eq_clock now hci]
      exact TcpLayerTopRecoverable.onTime_of_rel_same_host hci hClk' hQ' hR hRows hRows_cs hsame
        hclk_le (by change s_wr.clock.val ≤ (effNow s now).val; rw [f2]) hKept'.allowed.2.2.2.2.1
    exact ⟨{ s_wr with prepared := .Nothing }, out_wr, [ev], hemit, hlen',
      TcpTopInvPlus.of_step hRel' hStep hRec, hAt, hOn⟩

/-- Unconditional `Layer.unsent` on `Prepared.Reset` over `TcpTopInvPlus`. -/
theorem unsent_reset_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (rq : fictionet_interface_datagrams.IpSend U32 Unit) (f : Nr)
    (H : TcpTopInvPlus mem laws config key s l h)
    (hp : s.prepared = Prepared.Reset)
    (hpos : 0 < s.owed_len.val)
    (hrq : send_of_owed (((owedLaw laws).view s.owed).val[s.owed_start.val]'H.clock_inv.owed_start_lt)
      (if (((owedLaw laws).view s.owed).val[s.owed_start.val]'H.clock_inv.owed_start_lt).ts_present
       then 32#usize else fictionet_proto_tcp.segment.FIXED_LEN) = ok rq) :
    ∃ s'' es, (tcpTakes mem).LayerInst.unsent s now f = ok s'' ∧
      TcpTopInvPlus mem laws config key s'' (l ++ es) (h ++ [.down (.request rq), .unsent f]) ∧
      (tcpHostForm config.receive_bytes key).At
        ((tcpHostForm config.receive_bytes key).clock l now) es ∧
      OnTime (tcpHostForm config.receive_bytes key) l es
        ((tcpHostForm config.receive_bytes key).clock l now)
        ((tcpHostForm config.receive_bytes key).clock l now) := by
  obtain ⟨s'', _, hunsent, _, _, _⟩ :=
    TcpLayerTopTimersReset.unsent_reset_rel now rq f H.toRel hp hpos hrq
  obtain ⟨cs, hR, ⟨hRows, hRec⟩, hnb, hdue⟩ := H.witness
  have hci := H.clock_inv
  have hq := H.host_queue
  have hrc : Tcp.refused_chosen mem s now = ok s'' := hunsent
  unfold Tcp.refused_chosen at hrc
  rw [hp] at hrc
  unfold Tcp.unsent_chosen at hrc
  rw [step_clock_eq, bind_ok] at hrc
  let s1 := stepped s now
  have hs1_prep : s1.prepared = Prepared.Reset := by unfold s1 stepped; split <;> exact hp
  have hs1_rows : s1.rows = s.rows := by unfold s1 stepped; split <;> rfl
  have hs1_clk : s1.clock = effNow s now := stepped_clock s now
  have hs1_key : s1.key = s.key := by unfold s1 stepped; split <;> rfl
  have hs1_ow : s1.owed = s.owed := by unfold s1 stepped; split <;> rfl
  have hs1_os : s1.owed_start = s.owed_start := by unfold s1 stepped; split <;> rfl
  have hs1_ol : s1.owed_len = s.owed_len := by unfold s1 stepped; split <;> rfl
  have hs1_ro : s1.reports_owed = s.reports_owed := by unfold s1 stepped; split <;> rfl
  have hs1_ao : s1.advice_owed = s.advice_owed := by unfold s1 stepped; split <;> rfl
  have hs1_turn : s1.turn = s.turn := by unfold s1 stepped; split <;> rfl
  have hs1_dm : s1.deferred_mask = s.deferred_mask := by unfold s1 stepped; split <;> rfl
  have hs1_da : s1.deferred_at = s.deferred_at := by unfold s1 stepped; split <;> rfl
  simp only [uncurry_apply_pair, show (stepped s now).prepared = .Reset from hs1_prep] at hrc
  obtain ⟨⟨_, s_tk⟩, htk, hrc⟩ := bind_ok_inv hrc
  simp only [uncurry_apply_pair] at hrc
  obtain rfl := ok_inj hrc
  have hstart1 : s1.owed_start.val < ((owedLaw laws).view s1.owed).length := by
    rw [hs1_ow, hs1_os]; exact hci.owed_start_lt
  have hlen1 : s1.owed_len.val ≤ ((owedLaw laws).view s1.owed).length := by
    rw [hs1_ow, hs1_ol]; exact hci.owed_len_le
  have hpos1 : 0 < s1.owed_len.val := by rw [hs1_ol]; exact hpos
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩ :=
    take_owed_fields_readback (laws := laws) s1 hstart1 hlen1 hpos1 htk
  rw [hs1_rows] at f1; rw [hs1_clk] at f2; rw [hs1_key] at f3; rw [hs1_ow] at f4 f10 f12
  rw [hs1_ro] at f5; rw [hs1_ao] at f6; rw [hs1_turn] at f7; rw [hs1_dm] at f8 f9
  rw [hs1_da] at f9; rw [hs1_os] at f10; rw [hs1_ol] at f11
  set o := ((owedLaw laws).view s.owed).val[s.owed_start.val]'hci.owed_start_lt
  obtain ⟨ost, host_eq, host_len, host_rep, -⟩ := hq.owed_match
  have hrep_ne : ost.replies ≠ [] := by intro h0; rw [h0] at host_len; simp at host_len; omega
  rcases List.exists_cons_of_ne_nil hrep_ne with ⟨entry, rest, hrep_eq⟩
  obtain ⟨item0, ent0, hitem0, hent0, hmatch⟩ := host_rep 0 hpos
  have hidx0 : (s.owed_start.val + 0) % ((owedLaw laws).view s.owed).length = s.owed_start.val := by
    rw [Nat.add_zero, Nat.mod_eq_of_lt hci.owed_start_lt]
  rw [hidx0, List.getElem?_eq_getElem hci.owed_start_lt] at hitem0
  obtain rfl := Option.some.inj hitem0
  rw [hrep_eq] at hent0
  obtain rfl := Option.some.inj hent0
  have hlen_u_le : (if o.ts_present then 32#usize else fictionet_proto_tcp.segment.FIXED_LEN).val ≤ 4294967295 := by
    cases o.ts_present <;> simp [fictionet_proto_tcp.segment.FIXED_LEN]
  obtain ⟨hrq_src, hrq_dst, hrq_proto, hrq_tos, hrq_hop, hrq_df, hrq_pay⟩ :=
    TcpLayerTopTimersReset.send_of_owed_fields o _ hlen_u_le rq hrq
  have hrq_pay' : rq.payload.val = if o.ts_present then 32 else 20 := by
    rw [hrq_pay]; cases o.ts_present <;> simp [fictionet_proto_tcp.segment.FIXED_LEN]
  have hclk_le : s.clock.val ≤ (effNow s now).val := by rw [effNow_val]; exact Nat.le_max_right _ _
  obtain ⟨prs, hprs, -⟩ := hq.pending_reports_match
  cases entry with
  | reply arr seg bs =>
    obtain ⟨ha_dst, ha_src, _, _, _, _, _, _, _, _, _, hseg_dt, hseg_op, hbs_eq, _⟩ := hmatch
    have hbs_len : bs.length = if o.ts_present then 32 else 20 := by
      rw [hbs_eq]
      change seg.options = if o.ts_present then
        [TcpProtoSpec.TcpOption.timestamps (UInt32.ofNat o.ts_val.val) (UInt32.ofNat o.ts_ecr.val)]
        else [] at hseg_op
      cases hts : o.ts_present <;>
        simp [TcpProtoSpec.WireRoundTrip.encode, TcpProtoSpec.WireRoundTrip.frame,
          TcpProtoSpec.WireRoundTrip.headerBytes, TcpProtoSpec.WireRoundTrip.optionAreaOf,
          TcpProtoSpec.WireRoundTrip.optionBytes, TcpProtoSpec.WireRoundTrip.encodeOption,
          TcpProtoSpec.WireRoundTrip.be4, hseg_op, hseg_dt, hts]
    let ev : CallsEv Msg := .unsentReply (effNow s now).val arr seg bs (tcpIpRefusalOf f)
    have hstep : HostCalls.owedStep ost ev = some { ost with replies := rest } := by
      simp [HostCalls.owedStep, ev, hrep_eq]
    have hnd : NonDecreasing (l ++ [ev]) :=
      TcpLayerTopTimersReset.nonDecreasing_append_singleton hci.non_decreasing
        (fun e he ta hta => le_trans (TcpLayerTopTimersReset.calls_time_le_clock hci e he ta hta) hclk_le) rfl
    have hKept' : Kept (tcpHostForm config.receive_bytes key) tcpReading (l ++ [ev])
        (h ++ [.down (.request rq), .unsent f]) :=
      TcpLayerTopTimersReset.kept_append_down_unsent H.kept (by simp [toHostLog, ev]) rfl rfl rfl rfl
        (by
          simp only [tcpReading]
          exact ⟨hrq_src.trans ha_dst.symm, hrq_dst.trans ha_src.symm, hrq_proto,
            hrq_pay'.trans hbs_len.symm⟩)
        ⟨{ ost with replies := rest }, by unfold owedState at host_eq ⊢; rw [owedFrom_append, host_eq]; simp [owedFrom, hstep]⟩
        ⟨prs, by unfold pendingReports at hprs ⊢; rw [pendingReportsFrom_append, hprs]; rfl⟩
        hnd
    obtain ⟨hClk', hQ'⟩ := pop_owed_host_queue_and_clock (s'' := { s_tk with prepared := .Nothing })
      now ev ost (.reply arr seg bs) rest
      H.toRel f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 host_eq hrep_eq hstep rfl
      (by simp [toHostLog, ev]) (fun _ => rfl)
    have hsame : toHostLog (l ++ [ev]) = toHostLog l := by simp [toHostLog_append, toHostLog, ev]
    have hrec_bk := TcpLayerTopTimersReset.recoverable_back_of_equiv_own
      (l := l) (ev := ev) (ev' := .sendReply (effNow s now).val arr seg bs)
      ⟨rfl, rfl⟩ rfl rfl (by rw [← hci.clock_eq]; exact hclk_le) rfl
      (fun st => by cases st.replies with | nil => rfl | cons x _ => cases x <;> rfl)
      (fun _ => rfl) (fun _ _ => ⟨(by intro h0; dsimp [ev] at h0; cases h0), (by intro h0; cases h0)⟩)
    have hStep := recordsStep_same_host_same_rows (s' := { s_tk with prepared := .Nothing })
      hR hRows hnb hdue f1 (by change s.clock.val ≤ s_tk.clock.val; rw [f2]; exact hclk_le)
      f5 hsame hrec_bk
    have ⟨cs', hR', hRows', hnb', hdue', _⟩ := hStep
    have hRel' : TcpTopRel mem laws config key { s_tk with prepared := .Nothing } (l ++ [ev])
        (h ++ [.down (.request rq), .unsent f]) :=
      ⟨hKept', hClk', hQ', ⟨cs', hR', hRows', hnb', hdue'⟩,
        hsame.symm ▸ H.no_wire_close, hsame.symm ▸ H.no_rtt_cleared, hsame.symm ▸ H.open_first⟩
    have hAt : (tcpHostForm config.receive_bytes key).At
        ((tcpHostForm config.receive_bytes key).clock l now) [ev] := by
      intro e he t' ht'
      simp only [List.mem_singleton] at he; subst he
      rw [← TcpLayerTopTimersReset.effNow_eq_clock now hci]; exact (Option.some.inj ht').symm
    have hRows_cs : RowsInv mem laws config key { s_tk with prepared := .Nothing } cs (l ++ [ev]) := by
      have hslot_iff : ∀ i row, SlotSome mem { s_tk with prepared := .Nothing } i row ↔ SlotSome mem s i row :=
        fun i row => by unfold SlotSome; exact f1 ▸ Iff.rfl
      exact
        { count_ok := by dsimp only; rw [f1]; exact hRows.count_ok
          gen_mono := fun i row g hs hg => by
            rw [hslot_iff] at hs; rw [hsame] at hg; exact hRows.gen_mono i row g hs hg
          cold_mask_sound := fun i row hs => hRows.cold_mask_sound i row ((hslot_iff i row).1 hs)
          live_no_reset := fun i row hs => hRows.live_no_reset i row ((hslot_iff i row).1 hs)
          live_no_close_report := fun i row hs => hRows.live_no_close_report i row ((hslot_iff i row).1 hs)
          est_fin_none := fun i row hs => hRows.est_fin_none i row ((hslot_iff i row).1 hs)
          est_recv_fin := fun i row hs => hRows.est_recv_fin i row ((hslot_iff i row).1 hs)
          rx_shift_eq := fun i row hs => hRows.rx_shift_eq i row ((hslot_iff i row).1 hs)
          retrans_limits_wf := fun i row hs => hRows.retrans_limits_wf i row ((hslot_iff i row).1 hs)
          syn_una_iss_sync := fun i row hs => hRows.syn_una_iss_sync i row ((hslot_iff i row).1 hs)
          ts_offset_sync := fun i row hs => hRows.ts_offset_sync i row ((hslot_iff i row).1 hs)
          receive_shift_sync := fun i row hs => hRows.receive_shift_sync i row ((hslot_iff i row).1 hs)
          pre_sync_clean := fun i row hs => hRows.pre_sync_clean i row ((hslot_iff i row).1 hs)
          send_max_le_buf := fun i row hs => hRows.send_max_le_buf i row ((hslot_iff i row).1 hs)
          reopen_no_syn_data := fun nm hnm => by rw [hsame] at hnm; exact hRows.reopen_no_syn_data nm hnm
          listen_start_clean := fun nm hnm => by rw [hsame] at hnm; exact hRows.listen_start_clean nm hnm
          all_syns_ws := fun nm hnm => by rw [hsame] at hnm; exact hRows.all_syns_ws nm hnm
          slot_wf := fun i row hs => by
            have hli := (hRows.slot_wf i row ((hslot_iff i row).1 hs)).listener
            have hft := (hRows.slot_wf i row ((hslot_iff i row).1 hs)).connected
            refine { (hRows.slot_wf i row ((hslot_iff i row).1 hs)) with
                listener := fun hl => ?_
                connected := fun hf => ?_ }
            · obtain ⟨a, inc, b, hm, c⟩ := hli hl; exact ⟨a, inc, b, rmi_same_host_local _ _ hsame hm, c⟩
            · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
                a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, inc, b, hm, c⟩ := hft hf
              exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
                a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, inc, b, rmi_same_host_local _ _ hsame hm, c⟩
          closed_inc_ended := fun nm hnm inc hinc hno => by
            rw [hsame] at hnm
            obtain ⟨he1, he2, he3⟩ := hRows.closed_inc_ended nm hnm inc hinc (fun ⟨i, row, hs, hst, hid, hm⟩ =>
              hno ⟨i, row, (hslot_iff i row).2 hs, hst, hid, rmi_same_host_local _ _ hsame hm⟩)
            exact ⟨he1, he2, fun hrec' =>
              let ⟨ha, hf⟩ := he3 (hrec_bk hrec')
              ⟨TcpLayerTopRecoverable.ackDeadlinesOkCalls_append_right ha,
               TcpLayerTopRecoverable.finishedAckOkCalls_append_right hf⟩⟩
          unique_tcb := fun i j r1 r2 hij hs1 hs2 =>
            hRows.unique_tcb i j r1 r2 hij ((hslot_iff i r1).1 hs1) ((hslot_iff j r2).1 hs2)
          unique_listen := fun i j r1 r2 hij hs1 hs2 =>
            hRows.unique_listen i j r1 r2 hij ((hslot_iff i r1).1 hs1) ((hslot_iff j r2).1 hs2)
          reopen_saved_sync := fun i row inc ha htw =>
            hRows.reopen_saved_sync i row inc
              ⟨(hslot_iff i row).1 ha.1, ha.2.1, ha.2.2.1, rmi_same_host_local _ _ hsame.symm ha.2.2.2⟩ htw }
    have hOn : OnTime (tcpHostForm config.receive_bytes key) l [ev]
        ((tcpHostForm config.receive_bytes key).clock l now)
        ((tcpHostForm config.receive_bytes key).clock l now) := by
      rw [← TcpLayerTopTimersReset.effNow_eq_clock now hci]
      exact TcpLayerTopRecoverable.onTime_of_rel_same_host hci hClk' hQ' hR hRows hRows_cs hsame
        hclk_le (by change s_tk.clock.val ≤ (effNow s now).val; rw [f2]) hKept'.allowed.2.2.2.2.1
    exact ⟨{ s_tk with prepared := .Nothing }, [ev], hunsent,
      TcpTopInvPlus.of_step hRel' hStep hRec, hAt, hOn⟩
  | conn src' dst' tx more =>
    obtain ⟨hsrc', hdst', hds, htl, _, _, _, _, _, _, _, hseg_dt, hseg_op, hbs_eq, hdf, hect, _⟩ := hmatch
    have hbs_len : tx.bytes.length = if o.ts_present then 32 else 20 := by
      rw [hbs_eq]
      change tx.seg.options = if o.ts_present then
        [TcpProtoSpec.TcpOption.timestamps (UInt32.ofNat o.ts_val.val) (UInt32.ofNat o.ts_ecr.val)]
        else [] at hseg_op
      cases hts : o.ts_present <;>
        simp [TcpProtoSpec.WireRoundTrip.encode, TcpProtoSpec.WireRoundTrip.frame,
          TcpProtoSpec.WireRoundTrip.headerBytes, TcpProtoSpec.WireRoundTrip.optionAreaOf,
          TcpProtoSpec.WireRoundTrip.optionBytes, TcpProtoSpec.WireRoundTrip.encodeOption,
          TcpProtoSpec.WireRoundTrip.be4, hseg_op, hseg_dt, hts]
    let ev : CallsEv Msg := .unsentConnReply (effNow s now).val src' dst' tx more (tcpIpRefusalOf f)
    have hstep : HostCalls.owedStep ost ev = some { ost with replies := rest } := by
      simp [HostCalls.owedStep, ev, hrep_eq]
    have hnd : NonDecreasing (l ++ [ev]) :=
      TcpLayerTopTimersReset.nonDecreasing_append_singleton hci.non_decreasing
        (fun e he ta hta => le_trans (TcpLayerTopTimersReset.calls_time_le_clock hci e he ta hta) hclk_le) rfl
    have hKept' : Kept (tcpHostForm config.receive_bytes key) tcpReading (l ++ [ev])
        (h ++ [.down (.request rq), .unsent f]) :=
      TcpLayerTopTimersReset.kept_append_down_unsent H.kept (by simp [toHostLog, ev]) rfl rfl rfl rfl
        (by
          simp only [tcpReading]
          exact ⟨hrq_src.trans hsrc'.symm, hrq_dst.trans hdst'.symm, hrq_proto,
            hrq_df.trans hdf.symm, by rw [hrq_tos]; exact hds,
            fun v hv => htl v (by rw [← hrq_hop]; exact hv),
            by rw [hrq_tos]; exact hect.symm, hrq_pay'.trans hbs_len.symm⟩)
        ⟨{ ost with replies := rest }, by unfold owedState at host_eq ⊢; rw [owedFrom_append, host_eq]; simp [owedFrom, hstep]⟩
        ⟨prs, by unfold pendingReports at hprs ⊢; rw [pendingReportsFrom_append, hprs]; rfl⟩
        hnd
    obtain ⟨hClk', hQ'⟩ := pop_owed_host_queue_and_clock (s'' := { s_tk with prepared := .Nothing })
      now ev ost (.conn src' dst' tx more) rest
      H.toRel f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 host_eq hrep_eq hstep rfl
      (by simp [toHostLog, ev]) (fun _ => rfl)
    have hsame : toHostLog (l ++ [ev]) = toHostLog l := by simp [toHostLog_append, toHostLog, ev]
    have hrec_bk := TcpLayerTopTimersReset.recoverable_back_of_equiv_own
      (l := l) (ev := ev) (ev' := .sendConnReply (effNow s now).val src' dst' tx more)
      ⟨rfl, rfl⟩ rfl rfl (by rw [← hci.clock_eq]; exact hclk_le) rfl
      (fun st => by cases st.replies with | nil => rfl | cons x _ => cases x <;> rfl)
      (fun _ => rfl) (fun _ _ => ⟨(by intro h0; dsimp [ev] at h0; cases h0), (by intro h0; cases h0)⟩)
    have hStep := recordsStep_same_host_same_rows (s' := { s_tk with prepared := .Nothing })
      hR hRows hnb hdue f1 (by change s.clock.val ≤ s_tk.clock.val; rw [f2]; exact hclk_le)
      f5 hsame hrec_bk
    have ⟨cs', hR', hRows', hnb', hdue', _⟩ := hStep
    have hRel' : TcpTopRel mem laws config key { s_tk with prepared := .Nothing } (l ++ [ev])
        (h ++ [.down (.request rq), .unsent f]) :=
      ⟨hKept', hClk', hQ', ⟨cs', hR', hRows', hnb', hdue'⟩,
        hsame.symm ▸ H.no_wire_close, hsame.symm ▸ H.no_rtt_cleared, hsame.symm ▸ H.open_first⟩
    have hAt : (tcpHostForm config.receive_bytes key).At
        ((tcpHostForm config.receive_bytes key).clock l now) [ev] := by
      intro e he t' ht'
      simp only [List.mem_singleton] at he; subst he
      rw [← TcpLayerTopTimersReset.effNow_eq_clock now hci]; exact (Option.some.inj ht').symm
    have hRows_cs : RowsInv mem laws config key { s_tk with prepared := .Nothing } cs (l ++ [ev]) := by
      have hslot_iff : ∀ i row, SlotSome mem { s_tk with prepared := .Nothing } i row ↔ SlotSome mem s i row :=
        fun i row => by unfold SlotSome; exact f1 ▸ Iff.rfl
      exact
        { count_ok := by dsimp only; rw [f1]; exact hRows.count_ok
          gen_mono := fun i row g hs hg => by
            rw [hslot_iff] at hs; rw [hsame] at hg; exact hRows.gen_mono i row g hs hg
          cold_mask_sound := fun i row hs => hRows.cold_mask_sound i row ((hslot_iff i row).1 hs)
          live_no_reset := fun i row hs => hRows.live_no_reset i row ((hslot_iff i row).1 hs)
          live_no_close_report := fun i row hs => hRows.live_no_close_report i row ((hslot_iff i row).1 hs)
          est_fin_none := fun i row hs => hRows.est_fin_none i row ((hslot_iff i row).1 hs)
          est_recv_fin := fun i row hs => hRows.est_recv_fin i row ((hslot_iff i row).1 hs)
          rx_shift_eq := fun i row hs => hRows.rx_shift_eq i row ((hslot_iff i row).1 hs)
          retrans_limits_wf := fun i row hs => hRows.retrans_limits_wf i row ((hslot_iff i row).1 hs)
          syn_una_iss_sync := fun i row hs => hRows.syn_una_iss_sync i row ((hslot_iff i row).1 hs)
          ts_offset_sync := fun i row hs => hRows.ts_offset_sync i row ((hslot_iff i row).1 hs)
          receive_shift_sync := fun i row hs => hRows.receive_shift_sync i row ((hslot_iff i row).1 hs)
          pre_sync_clean := fun i row hs => hRows.pre_sync_clean i row ((hslot_iff i row).1 hs)
          send_max_le_buf := fun i row hs => hRows.send_max_le_buf i row ((hslot_iff i row).1 hs)
          reopen_no_syn_data := fun nm hnm => by rw [hsame] at hnm; exact hRows.reopen_no_syn_data nm hnm
          listen_start_clean := fun nm hnm => by rw [hsame] at hnm; exact hRows.listen_start_clean nm hnm
          all_syns_ws := fun nm hnm => by rw [hsame] at hnm; exact hRows.all_syns_ws nm hnm
          slot_wf := fun i row hs => by
            have hli := (hRows.slot_wf i row ((hslot_iff i row).1 hs)).listener
            have hft := (hRows.slot_wf i row ((hslot_iff i row).1 hs)).connected
            refine { (hRows.slot_wf i row ((hslot_iff i row).1 hs)) with
                listener := fun hl => ?_
                connected := fun hf => ?_ }
            · obtain ⟨a, inc, b, hm, c⟩ := hli hl; exact ⟨a, inc, b, rmi_same_host_local _ _ hsame hm, c⟩
            · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
                a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, inc, b, hm, c⟩ := hft hf
              exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
                a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, inc, b, rmi_same_host_local _ _ hsame hm, c⟩
          closed_inc_ended := fun nm hnm inc hinc hno => by
            rw [hsame] at hnm
            obtain ⟨he1, he2, he3⟩ := hRows.closed_inc_ended nm hnm inc hinc (fun ⟨i, row, hs, hst, hid, hm⟩ =>
              hno ⟨i, row, (hslot_iff i row).2 hs, hst, hid, rmi_same_host_local _ _ hsame hm⟩)
            exact ⟨he1, he2, fun hrec' =>
              let ⟨ha, hf⟩ := he3 (hrec_bk hrec')
              ⟨TcpLayerTopRecoverable.ackDeadlinesOkCalls_append_right ha,
               TcpLayerTopRecoverable.finishedAckOkCalls_append_right hf⟩⟩
          unique_tcb := fun i j r1 r2 hij hs1 hs2 =>
            hRows.unique_tcb i j r1 r2 hij ((hslot_iff i r1).1 hs1) ((hslot_iff j r2).1 hs2)
          unique_listen := fun i j r1 r2 hij hs1 hs2 =>
            hRows.unique_listen i j r1 r2 hij ((hslot_iff i r1).1 hs1) ((hslot_iff j r2).1 hs2)
          reopen_saved_sync := fun i row inc ha htw =>
            hRows.reopen_saved_sync i row inc
              ⟨(hslot_iff i row).1 ha.1, ha.2.1, ha.2.2.1, rmi_same_host_local _ _ hsame.symm ha.2.2.2⟩ htw }
    have hOn : OnTime (tcpHostForm config.receive_bytes key) l [ev]
        ((tcpHostForm config.receive_bytes key).clock l now)
        ((tcpHostForm config.receive_bytes key).clock l now) := by
      rw [← TcpLayerTopTimersReset.effNow_eq_clock now hci]
      exact TcpLayerTopRecoverable.onTime_of_rel_same_host hci hClk' hQ' hR hRows hRows_cs hsame
        hclk_le (by change s_tk.clock.val ≤ (effNow s now).val; rw [f2]) hKept'.allowed.2.2.2.2.1
    exact ⟨{ s_tk with prepared := .Nothing }, [ev], hunsent,
      TcpTopInvPlus.of_step hRel' hStep hRec, hAt, hOn⟩

/-- All three `Prepared.Reset` continuations (`emit`, `unsent`, `deferred`) over `TcpTopInvPlus`. -/
theorem prepare_selected_reset_plus
    {s after : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (len : Usize)
    (selected : Tcp.choose_len mem s now = ok (some len, after))
    (afterPlus : TcpTopInvPlus mem laws config key after l h)
    (prepared : after.prepared = .Reset) (positive : 0 < after.owed_len.val)
    (deferral : after.deferred_mask ≠ 0#u8 → after.deferred_at = effNow after now)
    (head : Owed)
    (headAt : Slice.index_usize ((owedLaw laws).view after.owed) after.owed_start = ok head)
    (lenEq : len = TcpLayerTopTimersReset.owedHdrLen head) :
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes key
    let Rel := TcpTopInvPlus mem laws config key
    ∃ hd, m.LayerInst.prepare s now = ok (some hd, after) ∧
      hd.len.val ≤ TcpProtoSpec.maxIpPayload ∧
      (∀ out : Slice U8, out.length = hd.len.val →
        ∃ after' out' es', m.LayerInst.emit after now out = ok (after', out') ∧
          out'.length = hd.len.val ∧
          Rel after' (l ++ es') (h ++ [.down (.unit hd.requested out'.val)]) ∧
          r.At (r.clock l now) es' ∧
          OnTime r l es' (r.clock l now) (r.clock l now)) ∧
      (∀ f : Nr, ∃ after' es', m.LayerInst.unsent after now f = ok after' ∧
        Rel after' (l ++ es') (h ++ [.down (.request hd.requested), .unsent f]) ∧
        r.At (r.clock l now) es' ∧
        OnTime r l es' (r.clock l now) (r.clock l now)) ∧
      (∃ after' es', m.LayerInst.deferred after now = ok after' ∧
        Rel after' (l ++ es') h ∧
        r.At (r.clock l now) es' ∧
        OnTime r l es' (r.clock l now) (r.clock l now)) := by
  intro m r Rel
  obtain ⟨request, send⟩ := TcpLayerHost.send_of_owed_ok head len
  have run : m.LayerInst.prepare s now =
      ok (some { len := len, requested := request, least := 0#usize }, after) := by
    show Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now = _
    unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
    rw [selected, bind_ok]
    simp only [uncurry_apply_pair, prepared, (owedLaw laws).as_ref, bind_ok, headAt, send]
  obtain ⟨readHead, actualRead, indexed⟩ := ok_of_spec
    (Slice.index_usize_spec ((owedLaw laws).view after.owed) after.owed_start
      afterPlus.clock_inv.owed_start_lt)
  rw [headAt] at actualRead
  have headEq :
      ((owedLaw laws).view after.owed).val[after.owed_start.val]'afterPlus.clock_inv.owed_start_lt =
        head :=
    indexed.symm.trans (ok_inj actualRead).symm
  have hlim : len.val ≤ TcpProtoSpec.maxIpPayload := by
    rw [lenEq]; unfold TcpLayerTopTimersReset.owedHdrLen
    cases head.ts_present <;> simp [fictionet_proto_tcp.segment.FIXED_LEN, TcpProtoSpec.maxIpPayload]
  have hlen_val : len.val = (if head.ts_present then 32 else 20) := by
    rw [lenEq]; unfold TcpLayerTopTimersReset.owedHdrLen
    cases head.ts_present <;> simp [fictionet_proto_tcp.segment.FIXED_LEN]
  have send_matched :
      send_of_owed
        (((owedLaw laws).view after.owed).val[after.owed_start.val]'afterPlus.clock_inv.owed_start_lt)
        (if (((owedLaw laws).view after.owed).val[after.owed_start.val]'afterPlus.clock_inv.owed_start_lt).ts_present
         then 32#usize else fictionet_proto_tcp.segment.FIXED_LEN) = ok request := by
    rw [headEq]
    have hlen_u : len = (if head.ts_present then 32#usize else fictionet_proto_tcp.segment.FIXED_LEN) := by
      rw [lenEq]; rfl
    rwa [← hlen_u]
  refine ⟨{ len := len, requested := request, least := 0#usize }, run, hlim, ?_, ?_, ?_⟩
  · intro out hout
    dsimp only at hout ⊢
    obtain ⟨after', out', es', hemit, hout', hPlus', hAt, hOn⟩ :=
      emit_reset_plus now request out afterPlus prepared positive send_matched
        (by rw [headEq, ← hlen_val]; exact hout)
    rw [headEq, ← hlen_val] at hout'
    exact ⟨after', out', es', hemit, hout', hPlus', hAt, hOn⟩
  · intro f
    exact unsent_reset_plus now request f afterPlus prepared positive send_matched
  · exact deferred_reset_plus now afterPlus prepared positive deferral

/-- Unconditional immediate owed-reset `prepare` step over `TcpTopInvPlus`
(`TcpLayerTopTimersProgressWrap.prepare_owed_reset_step`). -/
theorem prepare_owed_reset_step_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (H : TcpTopInvPlus mem laws config key s l h)
    (hpos : 0 < s.owed_len.val)
    (himm : (s.deferred_mask &&& DEFERRED_OWED) = 0#u8 ∨ s.deferred_at ≠ effNow s now) :
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes key
    let Rel := TcpTopInvPlus mem laws config key
    ∃ o s' es, m.LayerInst.prepare s now = ok (o, s') ∧
      o.isSome = true ∧
      Rel s' (l ++ es) h ∧ r.At (r.clock l now) es ∧
      (∀ hd, o = some hd → hd.len.val ≤ TcpProtoSpec.maxIpPayload ∧ True ∧
        OnTime r l es (r.clock l now) (r.clock l now) ∧
        (∀ out : Slice U8, out.length = hd.len.val →
          ∃ s'' out' es', m.LayerInst.emit s' now out = ok (s'', out') ∧ out'.length = hd.len.val ∧
            Rel s'' (l ++ es ++ es') (h ++ [.down (.unit hd.requested out'.val)]) ∧
            r.At (r.clock (l ++ es) now) es' ∧
            OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
        (∀ f : Nr, ∃ s'' es', m.LayerInst.unsent s' now f = ok s'' ∧
          Rel s'' (l ++ es ++ es') (h ++ [.down (.request hd.requested), .unsent f]) ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
        (∃ s'' es', m.LayerInst.deferred s' now = ok s'' ∧
          Rel s'' (l ++ es ++ es') h ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now))) ∧
      (o = none → OnTime r l es (r.clock l now + 1) (r.clock l now) ∧
        ((∃ s'', m.pull s' now = ok (.Nothing, s'')) →
          (∀ w : U64, m.LayerInst.wake s' = ok w → r.clock l now < w.val →
            ¬ r.Due (l ++ es) (r.clock l now)) ∧
          ∀ w : U64, m.LayerInst.wake s' = ok w → w.val = U64.max →
            r.Recoverable (l ++ es) (r.latest (l ++ es)) → r.Finished (l ++ es))) := by
  intro m r Rel
  obtain ⟨s2, o, req, hs2_or, hs2_ow, hs2_os, hs2_ol, hs2_clk, hs2_def, ho_eq, hsend, hprep⟩ :=
    TcpLayerTopTimersProgressWrap.prepare_owed_reset_spec mem now H.toRel hpos himm
  obtain ⟨cs, hR, hRows, hnb, hdue⟩ := H.witness
  obtain ⟨_, _, _, _, hPlus1, _, _, _, _, hAt, hOn⟩ :=
    step_clock_rel_with_reads_plus now H.toRel hR hRows hnb hdue
  set es : List (CallsEv Msg) := if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else []
  have hs2_plus : TcpTopInvPlus mem laws config key s2 (l ++ es) h := by
    rcases hs2_or with rfl | hcd
    · exact hPlus1
    · obtain ⟨_, hcd0, hPlus_cd⟩ := clear_deferred_keeps_plus hPlus1
      obtain rfl := ok_inj (hcd0.symm.trans hcd)
      exact hPlus_cd
  let s' : Tcp M Bf Rn Rw Ow := { s2 with prepared := .Reset }
  have hs'_plus : TcpTopInvPlus mem laws config key s' (l ++ es) h := by
    obtain ⟨cs2, hR2, hRows2, hnb2, hdue2⟩ := hs2_plus.witness
    obtain ⟨hRows2', hnb2', hdue2'⟩ := tcpWitness_congr (a := s2) (b := s') rfl rfl rfl hRows2 hnb2 hdue2
    exact ⟨hs2_plus.kept, { hs2_plus.clock_inv with }, { hs2_plus.host_queue with },
      ⟨cs2, hR2, hRows2', hnb2', hdue2'⟩, hs2_plus.no_wire_close, hs2_plus.no_rtt_cleared, hs2_plus.open_first⟩
  let len : Usize := if o.ts_present then 32#usize else fictionet_proto_tcp.segment.FIXED_LEN
  let hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit) :=
    { len := len, requested := req, least := 0#usize }
  have hlim : hd.len.val ≤ TcpProtoSpec.maxIpPayload := by
    dsimp only [hd, len]
    cases o.ts_present <;> simp [fictionet_proto_tcp.segment.FIXED_LEN, TcpProtoSpec.maxIpPayload]
  have hs'_pos : 0 < s'.owed_len.val := by
    change 0 < s2.owed_len.val; rw [hs2_ol]; exact hpos
  have heff_s' : effNow s' now = effNow s now := by
    have hge : Machines.callTime now ≤ s2.clock.val := by
      rw [hs2_clk, effNow_val]; exact Nat.le_max_left _ _
    exact (TcpLayerStepClock.effNow_of_le s2 now hge).trans hs2_clk
  have hs'_def : s'.deferred_mask ≠ 0#u8 → s'.deferred_at = effNow s' now := by
    intro hne; rw [heff_s']; exact hs2_def hne
  have ho_s' : (((owedLaw laws).view s'.owed).val[s'.owed_start.val]'hs'_plus.clock_inv.owed_start_lt) = o := by
    rw [ho_eq]
    have hvw : ((owedLaw laws).view s'.owed).val = ((owedLaw laws).view s.owed).val := by
      change ((owedLaw laws).view s2.owed).val = _; rw [hs2_ow]
    have hos : s'.owed_start.val = s.owed_start.val := congrArg UScalar.val hs2_os
    have hget : ((owedLaw laws).view s'.owed).val[s'.owed_start.val]? =
        ((owedLaw laws).view s.owed).val[s.owed_start.val]? := by
      rw [hvw, hos]
    rw [List.getElem?_eq_getElem hs'_plus.clock_inv.owed_start_lt,
        List.getElem?_eq_getElem H.clock_inv.owed_start_lt] at hget
    exact Option.some.inj hget
  have hsend_s' : send_of_owed
      (((owedLaw laws).view s'.owed).val[s'.owed_start.val]'hs'_plus.clock_inv.owed_start_lt)
      (if (((owedLaw laws).view s'.owed).val[s'.owed_start.val]'hs'_plus.clock_inv.owed_start_lt).ts_present
       then 32#usize else fictionet_proto_tcp.segment.FIXED_LEN) = ok req := by
    rw [ho_s']; exact hsend
  have hlen_val : hd.len.val =
      (if (((owedLaw laws).view s'.owed).val[s'.owed_start.val]'hs'_plus.clock_inv.owed_start_lt).ts_present
       then 32 else 20) := by
    rw [ho_s']; dsimp only [hd, len]
    cases o.ts_present <;> simp [fictionet_proto_tcp.segment.FIXED_LEN]
  refine ⟨some hd, s', es, hprep, rfl, hs'_plus, hAt, ?_, fun hnone => nomatch hnone⟩
  intro hd0 hhd0
  obtain rfl := Option.some.inj hhd0
  refine ⟨hlim, trivial, hOn, ?_, ?_, ?_⟩
  · intro out hout
    obtain ⟨s'', out', es', he, hl, hP'', ha, ho'⟩ :=
      emit_reset_plus now req out hs'_plus rfl hs'_pos hsend_s' (hlen_val ▸ hout)
    exact ⟨s'', out', es', he, hlen_val.symm ▸ hl, hP'', ha, ho'⟩
  · intro f
    exact unsent_reset_plus now req f hs'_plus rfl hs'_pos hsend_s'
  · exact deferred_reset_plus now hs'_plus rfl hs'_pos hs'_def

/-- Unconditional `.Reset` fallback continuations over `TcpTopInvPlus`
(`TcpLayerTopTimersColdReset.timerResetColdFallback_live`). -/
theorem timerResetColdFallback_plus
    {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64)
    (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (H : TcpTopInvPlus mem laws config key s l h)
    (_hrem : s.owed_len = 0#usize ∨
      ((s.deferred_mask &&& DEFERRED_OWED) ≠ 0#u8 ∧ s.deferred_at = effNow s now))
    (run : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (hreset : s'.prepared = .Reset)
    (kept : TcpTopInvPlus mem laws config key s' (l ++ es) h) :
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes key
    let Rel := TcpTopInvPlus mem laws config key
    hd.len.val ≤ TcpProtoSpec.maxIpPayload ∧
    (∀ out : Slice U8, out.length = hd.len.val →
      ∃ s'' out' es', m.LayerInst.emit s' now out = ok (s'', out') ∧ out'.length = hd.len.val ∧
        Rel s'' (l ++ es ++ es') (h ++ [.down (.unit hd.requested out'.val)]) ∧
        r.At (r.clock (l ++ es) now) es' ∧
        OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
    (∀ f : Nr, ∃ s'' es', m.LayerInst.unsent s' now f = ok s'' ∧
      Rel s'' (l ++ es ++ es') (h ++ [.down (.request hd.requested), .unsent f]) ∧
      r.At (r.clock (l ++ es) now) es' ∧
      OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
    (∃ s'' es', m.LayerInst.deferred s' now = ok s'' ∧
      Rel s'' (l ++ es ++ es') h ∧
      r.At (r.clock (l ++ es) now) es' ∧
      OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) := by
  intro m r Rel
  obtain ⟨_, _, rows, _, _⟩ := H.toRel.witness
  obtain ⟨count, counted, _⟩ := rows.count_ok
  have hprep :
      Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now =
        ok (some hd, s') := run
  unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare at hprep
  obtain ⟨⟨o, s1⟩, hcl, hprep⟩ := bind_ok_inv hprep
  simp only [uncurry_apply_pair] at hprep
  cases o with
  | none => cases (Prod.mk.inj (ok_inj hprep)).1
  | some len =>
    cases hp : s1.prepared with
    | Nothing => simp only [hp] at hprep; cases (Prod.mk.inj (ok_inj hprep)).1
    | Row at_ =>
      simp only [hp] at hprep
      obtain ⟨o_row, _, hprep⟩ := bind_ok_inv hprep
      cases o_row with
      | none => cases (Prod.mk.inj (ok_inj hprep)).1
      | some _ =>
        simp only [lift, bind_ok] at hprep
        obtain ⟨⟨_, _⟩, _, hprep⟩ := bind_ok_inv hprep
        simp only [uncurry_apply_pair] at hprep
        obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
        obtain ⟨_, hs'⟩ := Prod.mk.inj (ok_inj hprep)
        rw [← hs'] at hreset; cases hreset
    | Reset =>
      simp only [hp] at hprep
      obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
      obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
      obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
      obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hprep)
      obtain ⟨hpos, hdef, head, headAt, lenEq⟩ :=
        TcpLayerTopTimersColdReset.choose_len_reset_facts mem laws s s1 now len count counted
          H.toRel.clock_inv.clock_lt_far hcl hreset
      obtain ⟨hd', run', limit, emit, unsent, deferred⟩ :=
        prepare_selected_reset_plus now len hcl kept hreset hpos hdef head headAt lenEq
      obtain ⟨hhd, _⟩ := Prod.mk.inj (ok_inj (run.symm.trans run'))
      obtain rfl := Option.some.inj hhd
      exact ⟨limit, emit, unsent, deferred⟩

end ResetLifecycle

#print axioms deferred_reset_plus

#print axioms emit_reset_plus

#print axioms unsent_reset_plus

#print axioms prepare_selected_reset_plus

#print axioms prepare_owed_reset_step_plus

#print axioms timerResetColdFallback_plus

end TcpLayerTopRowsInvPlusPrepare
