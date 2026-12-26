import FictionetLayerTcp
import TcpLayer.Effect.Tcp.LayerUnsentNotRow
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Recoverable.EndpointFinish.ValidTraceUntimedSnocClosed
import TcpLayer.Lemmas.Recoverable.OnTime.OnTimeOfRelSameHost
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Reset.Write
import TcpLayer.Lemmas.RowsInvPlus.Prepare.StepClock.ClearDeferredKeepsWithReads
import TcpLayer.Lemmas.RowsInvPlus.Prepare.StepClock.StepClockPlus
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Chosen
import TcpLayer.Lemmas.Timers.Reset.OweWithResetExact
import TcpLayer.Lemmas.Timers.Reset.PopOwedRelCore
import TcpLayer.Lemmas.Timers.RowUnsent.LossesDue
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Deferred.Steps
import TcpLayer.Lemmas.Timers.Reset.UnsentResetRel
import TcpLayer.Lemmas.Timers.Reset.DroppedResetRel
import TcpLayer.Lemmas.RowsInvPlus.Host.Common
import TcpLayer.Lemmas.Generation.Emit
import TcpLayer.Inv.TopInv.RowsInvKeep
import TcpLayer.Lemmas.Frame.Rows.Same
import TcpLayer.Effect.Tcp.Constants
import TcpLayer.Effect.Tcp.UnsentChosen
import TcpLayer.Lemmas.Queue.QueuedBytes
import TcpLayer.Lemmas.Cookie.Tag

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
open TcpLayerTopTimersRowUnsentCond (LossDue LossesDue)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowsInvPlusPrepare

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section ResetLifecycle

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-! # TcpLayerTopRowsInvPlusPrepare: the queued and pending reset lifecycle: deferred, emit, unsent, prepare -/

/-- Unconditional `Layer.deferred` on `Prepared.Reset` over `TcpTopInvPlus`. -/
theorem deferred_reset_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (hp : s.prepared = Prepared.Reset)
    (howed_pos : 0 < s.owed_len.val)
    (reached : s.clock = effNow s now)
    (hdef_at : s.deferred_mask ≠ 0#u8 → s.deferred_at = effNow s now) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    ∃ s'', (tcpTakes mem).LayerInst.deferred s now = ok s'' ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu s'' (l ++ deferredSteps mem s now) h ∧
      r.At (r.clock l now) (deferredSteps mem s now) ∧
      OnTime r l (deferredSteps mem s now) (r.clock l now) (r.clock l now) := by
  intro r
  by_cases hbelow : (effNow s now).val < seq.FAR.val - 1
  swap
  · rw [deferredSteps_dropped hp hbelow]
    obtain ⟨s'', hdef, hRel'', hAt, hOn, hrows, hgen, hclk, hsame, hback⟩ :=
      TcpLayerTopTimersReset.dropped_reset_rel now H.toRel hp howed_pos (by omega)
    refine ⟨s'', hdef, ?_, hAt, hOn⟩
    exact TcpLayerTopRowsInvPlusHost.tcpTopInvPlus_of_same_rows_same_hostLog H hRel'' (by rw [hrows])
      (TcpLayerTopRowsInvPlusHost.slotSome_iff_of_rows (by rw [hrows]) (fun _ => by rw [hrows]))
      hsame (by rw [hclk, effNow_val]; exact Nat.le_max_right _ _)
      (fun _ _ hx => List.mem_append_left _ hx) hback hgen
  obtain ⟨cs, hR, hRows, hnb, hdue⟩ := H.witness
  obtain ⟨_, hs1_rows, hs1_clk, _, _, hR1, hRows1, hnb1, hdue1, hAt, hOn⟩ :=
    step_clock_rel_with_reads_plus now H.toRel hR hRows hnb hdue
  set es : List (CallsEv Msg) := if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else []
  have quiet : es = [] := ite_eq_right (by
    show ¬ s.clock.val < (TcpLayerStepClock.clockAt now).val
    rw [TcpLayerStepClock.clockAt_val, reached, effNow_val]
    exact Nat.not_lt_of_ge (Nat.le_max_left _ _))
  rw [(deferredSteps_waits hp hbelow).trans quiet.symm]
  let s1 := stepped s now
  let s'' : Tcp M Bf Rn Rw Ow :=
    { s1 with
      prepared := Prepared.Nothing,
      deferred_mask := s.deferred_mask ||| DEFERRED_OWED,
      deferred_at := effNow s now }
  have hdef_eq : (tcpTakes mem).LayerInst.deferred s now = ok s'' :=
    TcpLayerTopTimersChosen.deferred_chosen_reset mem s now hp hbelow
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
    rw [UScalar.val_or, show DEFERRED_OWED.val = 2 by rewrite [DEFERRED_OWED_eq]; rfl] at hv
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
  have hClk'' : ClockInv mem laws config key cookieKey deviceMtu s'' (l ++ es) :=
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
      deferred_timers := fun i r hs hst hbit => by
        have h1 := hq1.deferred_rows_sync ⟨i, r, hs, hst, hbit⟩
        rw [hs1_dm] at h1
        have hdm_ne : s.deferred_mask ≠ 0#u8 := fun h0 => by
          apply h1; rw [h0]; apply UScalar.eq_of_val_eq; rw [UScalar.val_and]; simp
        have hlog := hq1.deferred_timers i r hs hst hbit
        rw [hs1_da, hdef_at hdm_ne] at hlog
        exact hlog
      deferred_owed_imp := fun _ => by change 0 < s1.owed_len.val; rw [hs1_ol]; exact howed_pos
      deferred_mask_bits := hor_owed_bits
      deferred_at_far := fun h0 => absurd h0 hor_owed_ne
      reports_owed_sound := hq1.reports_owed_sound
      advice_owed_sound := hq1.advice_owed_sound
      pending_reports_match := hq1.pending_reports_match }
  exact ⟨s'', hdef_eq,
    ⟨hPlus1.kept, hClk'', hQ'', ⟨cs, hR1, hRows'', hnb'', hdue''⟩,
      hPlus1.only_logged, hPlus1.opened⟩,
    hAt, hOn⟩

/-- Unconditional `Layer.unsent` on `Prepared.Reset` over `TcpTopInvPlus`. No segment of a connection is lost by it. -/
theorem unsent_reset_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (rq : fictionet_interface_datagrams.IpSend U32 Unit) (f : Nr)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (hp : s.prepared = Prepared.Reset)
    (hpos : 0 < s.owed_len.val)
    (hrq : send_of_owed (((owedLaw laws).view s.owed).val[s.owed_start.val]'H.clock_inv.owed_start_lt)
      (TcpEffect.wireLen (((owedLaw laws).view s.owed).val[s.owed_start.val]'H.clock_inv.owed_start_lt)) = ok rq) :
    ∃ s'' es, (tcpTakes mem).LayerInst.unsent s now f = ok s'' ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu s'' (l ++ es) (h ++ [.down (.request rq), .unsent f]) ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) es ∧
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) ∧ LossesDue es := by
  obtain ⟨s'', _, hunsent, _, _, _⟩ :=
    TcpLayerTopTimersReset.unsent_reset_rel now rq f H.toRel hp hpos hrq
  obtain ⟨cs, hR, ⟨hRows, hRec⟩, hnb, hdue⟩ := H.witness
  have hci := H.clock_inv
  have hq := H.host_queue
  have hrc : Tcp.unsent_chosen mem s now = ok s'' := by
    rw [← TcpEffect.Tcp.layer_unsent_not_row mem s now f (fun r hr => by rw [hp] at hr; cases hr)]
    exact hunsent
  simp only [TcpEffect.Tcp.unsent_chosen_eq] at hrc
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
  have hs_tk_gen : s_tk.generation = s.generation :=
    (TcpLayerGeneration.take_owed_generation htk).trans (TcpLayerStepClock.stepped_generation s now)
  have hs_tk_ck : s_tk.cookies = s.cookies :=
    (TcpLayerGeneration.take_owed_cookies htk).trans
      (by show (stepped s now).cookies = s.cookies; unfold stepped; split <;> rfl)
  have hs_tk_am : s_tk.cookie_ack_mtu = s.cookie_ack_mtu :=
    (TcpLayerGeneration.take_owed_cookie_ack_mtu htk).trans
      (by show (stepped s now).cookie_ack_mtu = s.cookie_ack_mtu; unfold stepped; split <;> rfl)
  have hs_tk_dev : s_tk.device_mtu = s.device_mtu :=
    (TcpLayerGeneration.take_owed_device_mtu htk).trans
      (by show (stepped s now).device_mtu = s.device_mtu; unfold stepped; split <;> rfl)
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
  have hlen_u_le : (TcpEffect.wireLen o).val ≤ 4294967295 :=
    Nat.le_trans (wireLen_le o) (by decide)
  obtain ⟨hrq_src, hrq_dst, hrq_proto, hrq_tos, hrq_hop, hrq_df, hrq_pay⟩ :=
    TcpLayerTopTimersReset.send_of_owed_fields o _ hlen_u_le rq hrq
  have hrq_pay' : rq.payload.val = (TcpEffect.wireLen o).val := hrq_pay
  have hclk_le : s.clock.val ≤ (effNow s now).val := by rw [effNow_val]; exact Nat.le_max_right _ _
  obtain ⟨prs, hprs, -⟩ := hq.pending_reports_match
  cases entry with
  | reply arr seg bs =>
    have ha_dst := hmatch.destination
    have ha_src := hmatch.source
    have hseg_dt := hmatch.payload
    have hseg_op := hmatch.options
    have hbs_eq := hmatch.bytes
    have hbs_len : bs.length = (TcpEffect.wireLen o).val := hmatch.reply_bytes_length
    let ev : CallsEv Msg := .unsentReply (effNow s now).val arr seg bs (tcpRefusalOf f)
    have hstep : HostCalls.owedStep ost ev = some { ost with replies := rest } := by
      simp [HostCalls.owedStep, ev, hrep_eq]
    have hnd : NonDecreasing (l ++ [ev]) :=
      TcpLayerTopTimersReset.nonDecreasing_append_singleton hci.non_decreasing
        (fun e he ta hta => le_trans (TcpLayerTopTimersReset.calls_time_le_clock hci e he ta hta) hclk_le) rfl
    have hKept' : Kept (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading (l ++ [ev])
        (h ++ [.down (.request rq), .unsent f]) :=
      TcpLayerTopTimersReset.kept_append_down_unsent H.kept (by simp [toHostLog, ev]) rfl rfl rfl rfl
        (by
          simp only [tcpReading]
          exact ⟨hrq_src.trans ha_dst.symm, hrq_dst.trans ha_src.symm, hrq_proto,
            hrq_pay'.trans hbs_len.symm⟩)
        ⟨{ ost with replies := rest }, by unfold owedState at host_eq ⊢; rw [owedFrom_append, host_eq]; simp [owedFrom, hstep]⟩
        ⟨prs, by unfold pendingReports at hprs ⊢; rw [pendingReportsFrom_append, hprs]; rfl⟩
        hnd fun _ _ => sizeRefusalOk_of_quiet rfl
    obtain ⟨hClk', hQ'⟩ := pop_owed_host_queue_and_clock (s'' := { s_tk with prepared := .Nothing })
      now ev ost (.reply arr seg bs) rest
      H.toRel f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 host_eq hrep_eq hstep rfl
      (by simp [toHostLog, ev]) (fun _ => rfl)
    have hsame : toHostLog (l ++ [ev]) = toHostLog l := by simp [toHostLog_append, toHostLog, ev]
    have hrec_bk := TcpLayerTopTimersReset.recoverable_back_of_equiv_own
      (l := l) (ev := ev) (ev' := .sendReply (effNow s now).val arr seg bs)
      ⟨rfl, rfl⟩ rfl rfl (by rw [← hci.clock_eq]; exact hclk_le) rfl
      (fun st _ => by cases st.replies with | nil => rfl | cons x _ => cases x <;> rfl)
      (fun _ => rfl) (fun _ _ => ⟨(by intro h0; dsimp [ev] at h0; cases h0), (by intro h0; cases h0)⟩)
    have hStep := recordsStep_same_host_same_rows (s' := { s_tk with prepared := .Nothing })
      hR hRows hnb hdue f1 (by change s.clock.val ≤ s_tk.clock.val; rw [f2]; exact hclk_le)
      f5 hsame hrec_bk
    have ⟨cs', hR', hRows', hnb', hdue', _⟩ := hStep
    have hRel' : TcpTopRel mem laws config key cookieKey deviceMtu { s_tk with prepared := .Nothing } (l ++ [ev])
        (h ++ [.down (.request rq), .unsent f]) :=
      ⟨hKept', hClk', hQ', ⟨cs', hR', hRows', hnb', hdue'⟩,
        hsame.symm ▸ H.only_logged, hsame.symm ▸ H.opened⟩
    have hAt : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) [ev] := by
      intro e he t' ht'
      simp only [List.mem_singleton] at he; subst he
      rw [← TcpLayerTopTimersReset.effNow_eq_clock now hci]; exact (Option.some.inj ht').symm
    have hRows_cs : RowsInv mem laws config key cookieKey deviceMtu { s_tk with prepared := .Nothing } cs (l ++ [ev]) := by
      have hslot_iff : ∀ i row, SlotSome mem { s_tk with prepared := .Nothing } i row ↔ SlotSome mem s i row :=
        fun i row => by unfold SlotSome; exact f1 ▸ Iff.rfl
      exact
        TcpLayerTopFrameRows.rowsInv_same_slots hRows (by dsimp only; rw [f1]) (fun i r hs => (hslot_iff i r).1 hs)
          (fun nm h => by rw [hsame] at h; exact h) (fun _ _ _ hm => rmi_same_host_local _ _ hsame hm)
          (fun i row inc ha => ⟨(hslot_iff i row).1 ha.1, ha.2.1, ha.2.2.1, rmi_same_host_local _ _ hsame.symm ha.2.2.2⟩)
          (fun nm inc ⟨i, row, hs, hst, hid, hm⟩ => ⟨i, row, (hslot_iff i row).2 hs, hst, hid, rmi_same_host_local _ _ hsame hm⟩)
          (fun _ _ _ _ _ he3 hrec' =>
            let ⟨ha, hf⟩ := he3 (hrec_bk hrec')
            ⟨TcpLayerTopRecoverable.ackDeadlinesOkCalls_append_right ha,
              TcpLayerTopRecoverable.finishedAckOkCalls_append_right hf⟩)
    have hOn : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l [ev]
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) := by
      rw [← TcpLayerTopTimersReset.effNow_eq_clock now hci]
      exact TcpLayerTopRecoverable.onTime_of_rel_same_host hci hClk' hQ' hR hRows hRows_cs hsame
        hclk_le (by change s_tk.clock.val ≤ (effNow s now).val; rw [f2]) hKept'.allowed.2.2.2.2.1
    exact ⟨{ s_tk with prepared := .Nothing }, [ev], hunsent,
      TcpTopInvPlus.of_step hRel' hStep hRec, hAt, hOn, by simp [LossesDue, LossDue, ev]⟩
  | conn src' dst' tx more =>
    have hsrc' := hmatch.source
    have hdst' := hmatch.destination
    have hds := hmatch.diffserv
    have htl := hmatch.ttl
    have hseg_dt := hmatch.payload
    have hseg_op := hmatch.options
    have hbs_eq := hmatch.bytes
    have hdf := hmatch.dont_fragment
    have hect := hmatch.ect
    have hbs_len : tx.bytes.length = (TcpEffect.wireLen o).val := hmatch.conn_bytes_length
    let ev : CallsEv Msg := .unsentConnReply (effNow s now).val src' dst' tx more (tcpRefusalOf f)
    have hstep : HostCalls.owedStep ost ev = some { ost with replies := rest } := by
      simp [HostCalls.owedStep, ev, hrep_eq]
    have hnd : NonDecreasing (l ++ [ev]) :=
      TcpLayerTopTimersReset.nonDecreasing_append_singleton hci.non_decreasing
        (fun e he ta hta => le_trans (TcpLayerTopTimersReset.calls_time_le_clock hci e he ta hta) hclk_le) rfl
    have hKept' : Kept (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading (l ++ [ev])
        (h ++ [.down (.request rq), .unsent f]) :=
      TcpLayerTopTimersReset.kept_append_down_unsent H.kept (by simp [toHostLog, ev]) rfl rfl rfl rfl
        (by
          simp only [tcpReading]
          exact ⟨hrq_src.trans hsrc'.symm, hrq_dst.trans hdst'.symm, hrq_proto,
            by simpa [hdf] using hrq_df, by rw [hrq_tos]; exact hds,
            fun v hv => htl v (by rw [← hrq_hop]; exact hv),
            by rw [hrq_tos]; exact hect.symm, hrq_pay'.trans hbs_len.symm⟩)
        ⟨{ ost with replies := rest }, by unfold owedState at host_eq ⊢; rw [owedFrom_append, host_eq]; simp [owedFrom, hstep]⟩
        ⟨prs, by unfold pendingReports at hprs ⊢; rw [pendingReportsFrom_append, hprs]; rfl⟩
        hnd fun _ _ => sizeRefusalOk_of_quiet rfl
    obtain ⟨hClk', hQ'⟩ := pop_owed_host_queue_and_clock (s'' := { s_tk with prepared := .Nothing })
      now ev ost (.conn src' dst' tx more) rest
      H.toRel f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 host_eq hrep_eq hstep rfl
      (by simp [toHostLog, ev]) (fun _ => rfl)
    have hsame : toHostLog (l ++ [ev]) = toHostLog l := by simp [toHostLog_append, toHostLog, ev]
    have hrec_bk := TcpLayerTopTimersReset.recoverable_back_of_equiv_own
      (l := l) (ev := ev) (ev' := .sendConnReply (effNow s now).val src' dst' tx more)
      ⟨rfl, rfl⟩ rfl rfl (by rw [← hci.clock_eq]; exact hclk_le) rfl
      (fun st _ => by cases st.replies with | nil => rfl | cons x _ => cases x <;> rfl)
      (fun _ => rfl) (fun _ _ => ⟨(by intro h0; dsimp [ev] at h0; cases h0), (by intro h0; cases h0)⟩)
    have hStep := recordsStep_same_host_same_rows (s' := { s_tk with prepared := .Nothing })
      hR hRows hnb hdue f1 (by change s.clock.val ≤ s_tk.clock.val; rw [f2]; exact hclk_le)
      f5 hsame hrec_bk
    have ⟨cs', hR', hRows', hnb', hdue', _⟩ := hStep
    have hRel' : TcpTopRel mem laws config key cookieKey deviceMtu { s_tk with prepared := .Nothing } (l ++ [ev])
        (h ++ [.down (.request rq), .unsent f]) :=
      ⟨hKept', hClk', hQ', ⟨cs', hR', hRows', hnb', hdue'⟩,
        hsame.symm ▸ H.only_logged, hsame.symm ▸ H.opened⟩
    have hAt : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) [ev] := by
      intro e he t' ht'
      simp only [List.mem_singleton] at he; subst he
      rw [← TcpLayerTopTimersReset.effNow_eq_clock now hci]; exact (Option.some.inj ht').symm
    have hRows_cs : RowsInv mem laws config key cookieKey deviceMtu { s_tk with prepared := .Nothing } cs (l ++ [ev]) := by
      have hslot_iff : ∀ i row, SlotSome mem { s_tk with prepared := .Nothing } i row ↔ SlotSome mem s i row :=
        fun i row => by unfold SlotSome; exact f1 ▸ Iff.rfl
      exact
        TcpLayerTopFrameRows.rowsInv_same_slots hRows (by dsimp only; rw [f1]) (fun i r hs => (hslot_iff i r).1 hs)
          (fun nm h => by rw [hsame] at h; exact h) (fun _ _ _ hm => rmi_same_host_local _ _ hsame hm)
          (fun i row inc ha => ⟨(hslot_iff i row).1 ha.1, ha.2.1, ha.2.2.1, rmi_same_host_local _ _ hsame.symm ha.2.2.2⟩)
          (fun nm inc ⟨i, row, hs, hst, hid, hm⟩ => ⟨i, row, (hslot_iff i row).2 hs, hst, hid, rmi_same_host_local _ _ hsame hm⟩)
          (fun _ _ _ _ _ he3 hrec' =>
            let ⟨ha, hf⟩ := he3 (hrec_bk hrec')
            ⟨TcpLayerTopRecoverable.ackDeadlinesOkCalls_append_right ha,
              TcpLayerTopRecoverable.finishedAckOkCalls_append_right hf⟩)
    have hOn : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l [ev]
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) := by
      rw [← TcpLayerTopTimersReset.effNow_eq_clock now hci]
      exact TcpLayerTopRecoverable.onTime_of_rel_same_host hci hClk' hQ' hR hRows hRows_cs hsame
        hclk_le (by change s_tk.clock.val ≤ (effNow s now).val; rw [f2]) hKept'.allowed.2.2.2.2.1
    exact ⟨{ s_tk with prepared := .Nothing }, [ev], hunsent,
      TcpTopInvPlus.of_step hRel' hStep hRec, hAt, hOn, by simp [LossesDue, LossDue, ev]⟩

end ResetLifecycle

#print axioms deferred_reset_plus

#print axioms unsent_reset_plus

end TcpLayerTopRowsInvPlusPrepare
