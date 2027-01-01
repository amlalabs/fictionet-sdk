import FictionetLayerTcp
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
import TcpLayer.Inv.TopInv.RowDefs.WindowWaitsHost
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.ActiveOfOpen
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Close.Helpers.OnTimeOfCloseAbortStep
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Frame.Host.Due
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Handshake.Tick.Trace.CongestionNowNoneOfNotEstablished
import TcpLayer.Lemmas.Row.DeferredOrigin.Native
import TcpLayer.Lemmas.Row.Iw.Count
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.Row.Reads.Frame.Frame
import TcpLayer.Lemmas.Row.Reads.Frame.OfStates
import TcpLayer.Lemmas.Row.Reads.Log
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Reads.SynUnseenOfSame
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.FastGate
import TcpLayer.Lemmas.Row.Recovery.FastGate.Frames.OfSameOrNo
import TcpLayer.Lemmas.Row.Recovery.R1
import TcpLayer.Lemmas.Row.Recovery.R1.Rx
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Recovery.RetransOriginSyncSame
import TcpLayer.Lemmas.Row.Recovery.Round
import TcpLayer.Lemmas.Row.Recovery.RtoSyncReceived
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Row.Sack.First
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Begun
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Deferred.Row.DeferRowSlot
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Deferred.Row.DeferredRowRun
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Deferred.Row.PutOffStep
import TcpLayer.Lemmas.Timers.Reset.DeferRowDue
import TcpLayer.Lemmas.Late.AnsweredKept
import TcpLayer.Lemmas.RowsInvPlus.Prepare.LowerDeferred
import TcpLayer.Lemmas.RowsInvPlus.Prepare.SameFields
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Deferred.Steps
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Fin.PlanResendFinSpan
import TcpLayer.Lemmas.Timers.Tick.Close.Row
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Chosen
import TcpLayer.Lemmas.Timers.DeferRow
import TcpLayer.Lemmas.Timers.Emit.Row.HoldSpecWithTimestampWake
import TcpLayer.Lemmas.Timers.Reset.OweWithResetExact
import TcpLayer.Lemmas.Timers.Row.Deferred.ChooseRowsColdLoopRowDeferredFacts
import TcpLayer.Lemmas.Timers.Row.Deferred.PrepareRowDeferredFacts
import TcpLayer.Lemmas.Timers.Row.Emit.PrepareRowOrigin
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Bits
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Row.Flags
import TcpLayer.Lemmas.Timers.Row.TwLive.PrepareRowTwLive
import TcpLayer.Lemmas.Timers.Tick.Reads
import TcpLayer.Lemmas.Timers.Tick.Reads.Lists
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskEval
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Inv.PathRetry.Kept
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopRowsInvPlusPrepare: the unconditional Layer.deferred on Prepared.Row -/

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
open TcpLayerTopTimersChosen (deferRow firstDeferredEvent)
open TcpLayerStepClock (effNow effNow_val stepped stepped_clock step_clock_eq)
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec add_ok)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowsInvPlusPrepare

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section RowDeferredPlus

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

private theorem steps_cases {at_ : Usize} {row : conn.Conn Bf Rn} {plan : output.Plan} {tick : U64} {e : CallsEv Msg}
    (member : e ∈ deferredRowSteps at_ row plan tick) :
    e = .deferred tick.val (slotRecordId at_ row) ∨ e = TcpLayerTopTimersChosen.firstDeferredEvent at_ row tick := by
  unfold deferredRowSteps at member
  split at member
  · simpa using member
  · exact .inl (List.mem_singleton.mp member)

/-- `Layer::deferred` for the row whose segment `prepare` chose: the invariant holds after it, on time. -/
theorem deferred_row_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (at_ : Usize) (row : conn.Conn Bf Rn)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (selected : s.prepared = Prepared.Row at_)
    (slot : SlotSome mem s at_ row)
    (live : row.state ≠ .Closed)
    (prepared : (effNow s now).val ≤ row.now.val)
    (deferredAt : s.deferred_mask ≠ 0#u8 → s.deferred_at = effNow s now)
    (past : TcpLayerTopInv.TimersPast (effNow s now) row)
    (seated : row.isn = .Due → (row.state = .SynSent ∨ row.state = .SynReceived) →
      row.send.max ≠ row.send.iss)
    (flags : TcpLayerTopTimersRowEmitResidual.PlanFlagFacts row s.built.plan)
    (span : TcpLayerSegmentFin.PlanTextSpan row s.built.plan)
    (finOk : TcpLayerSegmentFin.FinOk row s.built.plan) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let steps := deferredRowSteps at_ row s.built.plan (effNow s now)
    ∃ s'', (tcpTakes mem).LayerInst.deferred s now = ok s'' ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu s'' (l ++ steps) h ∧
      r.At (r.clock l now) steps ∧
      OnTime r l steps (r.clock l now) (r.clock l now) := by
  intro r steps
  obtain ⟨cs, reads, ⟨rows, records⟩, timers, due⟩ := H.witness
  obtain ⟨inc, active, -⟩ := active_of_open rows slot live
  obtain ⟨pre, last⟩ := List.getLast?_eq_some_iff.mp active.2.2.1
  have syn (half : row.state = .SynSent ∨ row.state = .SynReceived) : row.send.una = row.send.iss :=
    (rows.syn_una_iss_sync at_ row slot (by rcases half with is | is <;> rw [is] <;> trivial)).1 half
  obtain ⟨s'', armed, put, clock, queue⟩ :=
    deferred_row_run now at_ row H.clock_inv H.host_queue rows selected slot live prepared deferredAt past
  obtain ⟨cs', inc', es, said⟩ : ∃ cs' inc' es, PutOffLog laws config key cookieKey deviceMtu cs cs' l steps h
      (slotRecordId at_ row) (effNow s now) row (deferRow armed) pre inc inc' es := by
    have ran := put.arm
    rw [TcpEffect.arm_deferred_first_eq] at ran
    obtain rfl := ok_inj ran
    split
    · next ready =>
      exact ⟨_, _, _, putOffLog_first H.toRel reads rows active last ((records.records at_ row slot).last inc active.2.2.1)
        (TcpEffect.armDeferredEligible_iff.mp ready) flags span finOk seated⟩
    · next keeps =>
      exact ⟨_, _, _, putOffLog_same H.toRel reads active.2.2.2 last syn (Bool.not_eq_true _ ▸ keeps)⟩
  obtain ⟨start, pair, carried, agreed, proto⟩ := said.same
  have effClock : (effNow s now).val = r.clock l now := TcpLayerTopTimersReset.effNow_eq_clock now H.clock_inv
  have later := put.clock_le
  have entry (e : Entry Msg) (member : e ∈ es) := said.entry member
  have step := said.step put slot active.2.2.2 last
  have reopen : (deferRow armed).reopen = row.reopen := by
    rcases TcpEffect.arm_deferred_first_shape _ _ _ _ put.arm with rfl | ⟨-, rfl⟩ <;> rfl
  have ends : (deferRow armed).ends = row.ends := by
    rcases TcpEffect.arm_deferred_first_shape _ _ _ _ put.arm with rfl | ⟨-, rfl⟩ <;> rfl
  have state : (deferRow armed).state = row.state := by
    rcases TcpEffect.arm_deferred_first_shape _ _ _ _ put.arm with rfl | ⟨-, rfl⟩ <;> rfl
  have noReceipt : (toHostLog steps).flatMap hostEvents = [] := by
    rw [said.events]
    rcases said.added with rfl | ⟨-, rfl⟩ <;> rfl
  have rows' : RowsInv mem laws config key cookieKey deviceMtu s'' cs' (l ++ steps) :=
    TcpLayerTopFrameHostRows.rowsInv_after
      (way := .inl (by rw [noReceipt]; rfl))
      (grows := (·.append (none_ := fun _ _ _ _ _ member => by rcases steps_cases member with is | is <;> cases is)))
      step reads rows said.reads clock
      (changedRows_deferRow step rows live put.arm prepared said.matched proto)
      (TcpLayerTopFrameHost.changedPairs_of_same step rows ends state) live (fun _ => reopen)
      fun n x t present => by
        rw [said.events] at present
        obtain ⟨e, inside, same⟩ := List.mem_map.mp present
        obtain ⟨-, rfl⟩ := HostEv.conn.inj same
        rw [entry e inside]
        exact nofun
  have waits := said.windowWaits put H.clock_inv reads rows due slot prepared active
  have changedDue := TcpLayerTopTimersReset.changedDue_deferRow step reads H.clock_inv.host_time_le due live
    (rows.live_no_reset at_ row slot live) put.arm (by rw [put.clock]; exact List.mem_cons_self) proto agreed waits
    (TcpLayerLetGo.answered_kept said.log (fun t member => nomatch entry _ member) fun y out => by
      rwa [agreed, proto] at out)
  have onTime : OnTime r l steps (effNow s now).val (effNow s now).val :=
    TcpLayerTopCloseHelpers.onTime_of_close_abort_step
      (sized := sized_of_quiet fun _ member => by rcases steps_cases member with rfl | rfl <;> rfl)
      (quiet := fun _ member => by rcases steps_cases member with rfl | rfl <;> rfl)
      H.clock_inv reads rows clock queue said.reads rows' (put.clock ▸ later) (put.clock ▸ le_rfl) active last said.last
      said.other (fun n => (TcpLayerTopFrameHost.names_after step n).mp) agreed
      (fun j r' c was => (TcpLayerTopFrameHost.active_after step rows j r' c was).imp
        (fun ⟨here, is, log⟩ => ⟨here, log, ⟨[], proto.trans (List.append_nil _).symm, List.forall_mem_nil _⟩, by
          rw [here, is, TcpLayerTopFrameHost.recordId_eq step]⟩)
        fun ⟨away, was⟩ => ⟨away, TcpLayerTopFrameHost.other_id_ne j r' away, was⟩)
      (.inl ⟨⟨[], proto.trans (List.append_nil _).symm, List.forall_mem_nil _, List.forall_mem_nil _⟩, at_, _,
        TcpLayerTopFrameHost.slot_at step, state ▸ live, TcpLayerTopFrameHost.recordId_eq step, said.matched⟩)
      fun _ member => by rcases steps_cases member with rfl | rfl <;> exact nofun
  rw [← effClock]
  exact ⟨s'', put.run,
    ⟨said.kept, clock, queue,
      ⟨cs', said.reads,
        ⟨rows', recordsInv_step records put.count put.other said.other slot put.at_row
          (by rw [TcpLayerTopFrameHost.recordId_eq step, last, said.last]; exact said.records)
          (by rw [TcpLayerTopFrameHost.recordId_eq step, last, said.last]; exact said.ends)⟩,
        TcpLayerTopFrameHostDue.notBefore_after step rows timers
          (changedNotBefore_deferRow step rows timers live put.arm prepared proto agreed),
        TcpLayerTopFrameHostDue.due_after step rows due changedDue⟩,
      said.logged, said.opened⟩,
    fun _ member _ at_ => by rcases steps_cases member with rfl | rfl <;> exact (Option.some.inj at_).symm, onTime⟩

/-- The row's segment that `prepare` chose is put off. The proof that `prepare` kept the invariant
(`H'`) supplies the facts on the plan; the log and the history that grow may be others (`ready`). -/
theorem timerRowDeferred_plus {priorConfig : TcpHostConfig}
    {s s' : Tcp M Bf Rn Rw Ow} {l es after : List (CallsEv Msg)} {h crossed : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading))
    (at_ : Usize)
    (H : TcpTopInvPlus mem laws priorConfig key cookieKey deviceMtu s l h)
    (prep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (selected : s'.prepared = .Row at_)
    (H' : TcpTopInvPlus mem laws priorConfig key cookieKey deviceMtu s' (l ++ es) h)
    (ready : TcpTopInvPlus mem laws config key cookieKey deviceMtu s' after crossed) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    ∃ s'', (tcpTakes mem).LayerInst.deferred s' now = ok s'' ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu s'' (after ++ deferredSteps mem s' now) crossed ∧
      r.At (r.clock after now) (deferredSteps mem s' now) ∧
      OnTime r after (deferredSteps mem s' now) (r.clock after now) (r.clock after now) := by
  intro r
  obtain ⟨hdef_at, row, hslot, hlive, hclk_le, hseat, -⟩ :=
    TcpLayerTopTimersRowDeferred.prepare_row_deferred_facts H.toRel prep selected
  -- The stored plan is the planner's for this row, as at emit (`prepare_row_origin_spec`).
  have planFlags := TcpLayerTopTimersRowEmitResidual.prepare_row_flag_facts laws now hd at_ row
    prep selected hslot
  obtain ⟨row1, hslot1, -, finOk, hspan1, -⟩ :=
    TcpLayerTopTimersRowEmit.prepare_row_origin_spec now hd at_ H.toRel prep selected H'.toRel
  have hrow : row1 = row := by
    obtain ⟨_, _, _, h1⟩ := hslot1
    obtain ⟨_, _, _, h2⟩ := hslot
    exact Option.some.inj (ok_inj (h1.symm.trans h2))
  rw [hrow] at hspan1 finOk
  obtain ⟨heffc, htw⟩ := TcpLayerTopTimersRowTwLive.prepare_row_tw_live H.toRel prep selected
  rw [deferredSteps_row selected hslot.choose_spec.2.2]
  exact deferred_row_plus now at_ row ready selected hslot hlive hclk_le hdef_at
    (by rw [heffc]; exact htw row hslot) hseat planFlags hspan1 finOk

end RowDeferredPlus

end TcpLayerTopRowsInvPlusPrepare
