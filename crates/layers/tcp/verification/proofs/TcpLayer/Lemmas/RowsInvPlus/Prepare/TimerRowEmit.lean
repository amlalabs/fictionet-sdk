import TcpLayer.Lemmas.Sack.SendCursorEmit
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.RtoFields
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
import TcpLayer.Lemmas.Frame.Host.Ordinary
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Close.Helpers.OnTimeOfCloseAbortStep
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Frame.Host.Due
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.RowBoundsOfRowsInv
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Recoverable.Tags
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Row.Sack.First.Emit
import TcpLayer.Lemmas.RowsInvPlus.Prepare.EmitDefs
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Sent
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Fin.PlanResendFinSpan
import TcpLayer.Lemmas.Timers.Tick.Close.Row
import TcpLayer.Lemmas.Timers.AuxRfc.ValidTraceUntimedSnocCwndReduced
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.Facts
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Facts.SentCursorTimeout
import TcpLayer.Lemmas.Timers.Emit.Row.HoldSpecWithTimestampWake
import TcpLayer.Lemmas.Timers.Reset.OweWithResetExact
import TcpLayer.Lemmas.Timers.Row.Emit.EcnHoldClock
import TcpLayer.Lemmas.Timers.Row.Emit.SentTimersPast
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.EmitRowWireSpec
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.EmitObsKeptBase
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowEmitStepResidual
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowMatchesIncAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowSackCongAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.PairMemStateOfTcbsOfFourTuple
import TcpLayer.Lemmas.Timers.Row.Emit.SentColdCore
import TcpLayer.Lemmas.Timers.Row.TwLive.PrepareRowTwLive
import TcpLayer.Lemmas.Timers.Send.Endpoint.EndpointTraceUntimedAndNoPendingSnocSent
import TcpLayer.Lemmas.Timers.Tick.Reads
import TcpLayer.Lemmas.Timers.Tick.Reads.Lists
import TcpLayer.Lemmas.Timers.Tick.Shared.EvTimeLeOfRecReads
import TcpLayer.Lemmas.Generation.Emit
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.PathRetry.EmitRow
import TcpLayer.Lemmas.Emit.Send.WireLen
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Row.Flags
import TcpLayer.Lemmas.Timers.RowUnsent.Told
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.SegmentKept
import TcpLayer.Lemmas.Flight.GrownCalls
import TcpLayer.Effect.Tcp.LayerThenGrows

/-! # TcpLayerTopRowsInvPlusPrepare: Layer.emit and Layer.unsent on a prepared row -/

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
open TcpLayerStepClock (effNow effNow_val stepped stepped_clock step_clock_eq)
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec add_ok)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowsInvPlusPrepare

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section RowEmitAndUnsentPlus

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- The segment of `Prepared.Row at_` written keeps `TcpTopInvPlus`, and the log has the segment as sent. -/
theorem timer_row_written_told
    (res : RowEmitPlusResidual mem laws config key cookieKey deviceMtu)
    {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading))
    (at_ : Usize)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (selected : s'.prepared = .Row at_)
    (H' : TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ es) h)
    (out : Slice U8) (hout : out.length = hd.len.val) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    ∃ s'' out' es', Tcp.write_chosen mem s' now out = ok (s'', out') ∧ out'.length = hd.len.val ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu s'' (l ++ es ++ es')
        (h ++ [.down (.unit hd.requested out'.val)]) ∧
      r.At (r.clock (l ++ es) now) es' ∧
      OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now) ∧
      TcpLayerTopTimersRowUnsentCond.SegmentTold mem at_ s' s'' es' ∧
      SegmentKept mem s' config key cookieKey deviceMtu (l ++ es) es' := by
  have rel := H.toRel
  have rel' := H'.toRel
  obtain ⟨row0, hslot0, ready0, hfinOk0, hspan0, _, heff_eq, hrow_now0, _⟩ :=
    TcpLayerTopTimersRowEmit.prepare_row_origin_spec now hd at_ rel prep selected rel'
  obtain ⟨s'', out', row, row', hemit, hout'_len, hslot, hslot'', hcnt_eq, hother_eq,
    hwr, hsent, hcore, hs''_clk, hs''_key, hs''_owed, hs''_os, hs''_ol, hs''_dm, hs''_da,
    hs''_ro, hs''_ao, _, hs''_ck, hs''_dev, hs''_turn⟩ :=
    TcpLayerTopTimersRowEmit.emit_row_exec_spec now hd at_ out rel prep selected rel' hout
  have ⟨_, _, _, hr0_at⟩ := hslot0
  have ⟨_, _, _, hr_at⟩ := hslot
  have ⟨_, _, _, hr''_at⟩ := hslot''
  have hrow0_eq : row0 = row := Option.some.inj (ok_inj (hr0_at.symm.trans hr_at))
  subst row0
  obtain ⟨cs, hR, hRowsP, hNB, hDue⟩ := H'.witness
  have hRows := hRowsP.1
  set nm := slotRecordId at_ row
  have hwf_ft0 := (hRows.slot_wf at_ row hslot).connected
  have hwf_ft := hwf_ft0 ready0.live
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, inc, hlast_inc, hrm0, _⟩ := hwf_ft
  obtain ⟨init, hcs_nm⟩ := List.getLast?_eq_some_iff.mp hlast_inc
  have hpair_eq : endsToPair row.ends = inc.pair := hrm0.pair_eq ready0.live
  obtain ⟨seg, hencs, _, hseq, hack, hdlen, hsyn, hfin, hrd_down⟩ :=
    TcpLayerTopTimersRowEmit.emit_row_wire_spec now hd at_ row inc.pair out out' rel prep selected
      rel' hslot hpair_eq hout'_len hwr
  have past := (TcpLayerTopTimersRowTwLive.prepare_row_tw_live rel prep selected).2
  have planned := TcpLayerTopTimersRowEmitResidual.PreparedRowPlan.of_prepare now hd at_ row hRows prep selected hslot
  have hstepP := res.step hR hRowsP hNB hDue hslot hslot'' hcnt_eq hother_eq hs''_clk
    hs''_ro hs''_ao ready0 hfinOk0 hspan0 hrow_now0 hwr hsent hcore hcs_nm hrm0
    hencs hseq hack hdlen hsyn hfin ⟨_, rel'⟩
    planned selected past
  have hbuf : ∃ st, mem.coreconvertAsRefSelf_BufferSliceU8Inst.as_ref
      row.send_buffer.storage = ok st :=
    ⟨_, (bufLaw laws).as_ref row.send_buffer.storage⟩
  obtain ⟨hsrcPort, hdstPort, hrst_bit, _⟩ :=
    TcpLayerTopTimersRowEmitInputs.emit_ports_from_pair
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row s'.built hd.len out out' seg inc.pair ready0 hspan0 hbuf hpair_eq hwr hencs
  have hno_rst : seg.header.flags.rst = false := hrst_bit.trans hstepP.no_rst_bit
  set t := s'.clock.val
  set more := TcpLayerTopTimersRowEmit.rowSendMore row inc.pair
  let loc := TcpLayerTopTimersRowEmitInputs.emitSendLocal inc.agreed inc.proto row s'.built.plan.seq seg
  let tx : Tx :=
    { t := t
      seg := seg
      bytes := tcpOcts out'.val
      ect := ((hd.requested.tos.val % 4 == 2) || (hd.requested.tos.val % 4 == 1))
      dontFragment := true
      loc := loc
      isnChosenAt := TcpLayerTopTimersRowEmit.emitIsnChosenAt row seg }
  let aux : List TcpLayerTopTimersAuxRfc.TimerAuxEntry := []
  have haux_kinds : ∀ k ∈ aux, (∃ c, k = .congestion c) ∨ k = .cwndReduced :=
    fun _ hk => False.elim (List.not_mem_nil hk)
  set evs := TcpLayerTopTimersRowEmit.emitCallsEvs nm inc.pair t tx more aux
  set sfx : List (Ev Msg) := [.entry (.sent tx more)]
  set inc2 := TcpLayerTopFrame.Inc.appendOwn inc sfx
  set cs' := TcpLayerTopTimersTickReads.csAppend cs nm init inc sfx
  have hevs_eq : evs = [CallsEv.host (.conn nm (TcpLayerTopTimersRowEmit.emitSentTag inc.pair tx more))] := rfl
  have htoHost_evs : toHostLog evs =
      (TcpLayerTopTimersRowEmit.emitTags inc.pair t tx more aux).map (HostEv.conn nm) := rfl
  have hrm' : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) ((l ++ es) ++ evs) nm row' inc2 :=
    TcpLayerTopFrame.rowMatchesInc_frame hrm0 (TcpLayerTopFrame.rowBounds_of_rowsInv hRows hslot)
      TcpLayerTopTimersRowEmit.emitChangedParts hcore.same_untouched
      TcpLayerTopTimersRowEmitInputs.emitBaseKeptObs
      (TcpLayerTopTimersRowEmitInputs.emit_obs_kept_base nm (l ++ es) inc t tx more)
      hstepP.touched_holds
  obtain ⟨hC_rows, hC_nb, hC_due⟩ := hstepP.post_slot hrm'
  have hci := rel'.clock_inv
  have hq := rel'.host_queue
  have hinc_mem : inc ∈ cs nm := by rw [hcs_nm]; simp
  obtain ⟨net0, hnet0, hown0, htr0⟩ := (hR.1 nm hrm0.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
  have hnet_eq : net0 = TcpLayerTopTimersRowEmit.rowNet row.ends.network := by
    rw [← hpair_eq] at hnet0
    cases hn : row.ends.network <;>
      simp [endsToPair, tcpToAddr, network, TcpLayerTopTimersRowEmit.rowNet, hn] at hnet0 ⊢ <;>
      exact hnet0.symm
  subst net0
  have hent_time : ∀ y ∈ entries inc.log, y.time ≤ t :=
    TcpLayerTopRecoverable.entries_time_le_of_hostReads hR hci.host_time_le hrm0.in_names inc hinc_mem
  obtain ⟨htr_sent, _⟩ := TcpLayerTopTimersSendEndpoint.endpointTraceUntimed_and_noPending_snoc_sent
    (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key (TcpLayerTopTimersRowEmit.rowNet row.ends.network)
    0 tcpEndpointConfig inc.agreed (entries inc.log) inc.start.isReopened tx more
    htr0 hrm0.no_pending_obl hent_time
    (fun hr => by rw [hno_rst] at hr; cases hr) hrm0.not_ended hrm0.no_abort_call
    hstepP.valid_sent hstepP.sent_obl
    (fun hsyn hno => hstepP.syn_ack_ts hsyn (by
      change (ourSyns (proj (entries inc.log))).any (·.isInitialSyn) = false
      simpa using hno))
    (by
      have read := hR.1 nm hrm0.in_names
      rw [hcs_nm] at read
      exact TcpLayerTopTimersRowEmit.openedActively_of_initial_send hrm0 ready0.live read
        (show (init ++ [inc])[init.length]? = some inc by simp) hstepP.valid_sent)
  have hinc2_ok : inc2.Ok (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key 0 tcpEndpointConfig
      (hostStaleOffer (toHostLog (l ++ es)) cs nm inc)
      (hostHandedOff (toHostLog (l ++ es)) cs nm inc) := by
    refine ⟨TcpLayerTopTimersRowEmit.rowNet row.ends.network, hnet0, fun ev0 hev0 => ?_, ?_⟩
    · have hown_eq : inc2.own = inc.own ++ sfx := by cases inc; rfl
      rw [hown_eq, List.mem_append] at hev0
      rcases hev0 with h1 | h2
      · exact hown0 ev0 h1
      · obtain rfl := List.mem_singleton.mp h2; trivial
    · have hent2 : entries inc2.log = entries inc.log ++ [Entry.sent tx more] := by
        rw [TcpLayerTopFrame.appendOwn_entries]; rfl
      change EndpointTraceUntimed _ _ _ _ _ inc.agreed (entries inc2.log) inc.start.isReopened _ _ _
      rw [hent2]
      have hown2 : inc2.own = inc.own ++ sfx := by cases inc; rfl
      refine htr_sent.cookie_eq ?_
      rw [hown2]
      exact (TcpLayerCookie.any_isRebuilt_snoc_entry _ _).symm
  have hsfx_map : (TcpLayerTopTimersRowEmit.emitTags inc.pair t tx more aux).map (·.ev) = sfx := rfl
  let ext : List Event := [Event.sent tx]
  have hproto_ext : inc2.proto = inc.proto ++ ext := by
    show proj (entries inc2.log) = proj (entries inc.log) ++ ext
    have hent2 : entries inc2.log = entries inc.log ++ [.sent tx more] := by
      rw [TcpLayerTopFrame.appendOwn_entries]; rfl
    rw [hent2, TcpLayerTopDataRfc.proj_append]
    rfl
  have ordinaryTags : ∀ x ∈ TcpLayerTopTimersRowEmit.emitTags inc.pair t tx more aux, ∀ u,
      x.ev ≠ .entry (.wire (.closed u .handOff)) := by
    intro x hx u
    rcases List.mem_cons.mp hx with rfl | hm
    · intro h; cases h
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm
      rcases haux_kinds k hk with ⟨c, rfl⟩ | rfl <;> intro h <;> cases h
  have ordinary : ∀ n x u, HostEv.conn n x ∈ toHostLog evs →
      x.ev ≠ .entry (.wire (.closed u .handOff)) := by
    rw [htoHost_evs]
    intro n x u member
    obtain ⟨tag, ht, eq⟩ := List.mem_map.mp member
    obtain ⟨_, rfl⟩ := HostEv.conn.inj eq
    exact ordinaryTags tag ht u
  have updated : cs' nm = init ++ [inc2] := by
    simp [cs', TcpLayerTopTimersTickReads.csAppend, inc2]
    cases inc; rfl
  have currentFrame (i n : Nat) :
      (current (cs' n) (subLog n ((toHostLog (l ++ es)).take i)).length).map TcpLayerTopRecoverable.key =
      (current (cs n) (subLog n ((toHostLog (l ++ es)).take i)).length).map TcpLayerTopRecoverable.key := by
    by_cases named : n = nm
    · subst n
      rw [updated, hcs_nm]
      have ht := congrArg List.length (hR.1 nm hrm0.in_names).ownEvents
      rw [hcs_nm] at ht
      have tot : (subLog nm (toHostLog (l ++ es))).length =
          TcpLayerTopRecoverable.total init + inc.own.length := by
        simpa [TcpLayerTopRecoverable.total] using ht
      apply TcpLayerTopTimersTickReads.current_key_extendMany inc sfx init
      rw [← tot]
      exact TcpLayerTopRecoverable.subLog_take_length_le nm _ i
    · simp [cs', TcpLayerTopTimersTickReads.csAppend, named]
  have contextual : inc2.Ok (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key 0 tcpEndpointConfig
      (hostStaleOffer (toHostLog (l ++ es) ++ toHostLog evs) cs' nm inc2)
      (hostHandedOff (toHostLog (l ++ es) ++ toHostLog evs) cs' nm inc2) := by
    refine TcpLayerTopRecoverable.incOk_extendOwn_no_receive (evs := sfx) hcs_nm updated
      (hR.1 nm hrm0.in_names) rfl rfl rfl rfl (by cases inc; rfl) ?_
      hRows.handOffs_complete ?_ currentFrame hinc2_ok
    · intro r m
      simp [sfx, entries]
    · intro j donor x time y outside atIndex closes next
      rw [List.getElem?_append_right outside] at atIndex
      exact (ordinary donor x time (List.mem_of_getElem? atIndex) closes).elim
  have liveBefore : row.state ≠ .Closed := by
    intro closed
    have h : HasFourTuple row.state := ready0.live
    rw [closed] at h
    exact h
  have issChange : TcpLayerTopRecoverable.HandoffIssChange (toHostLog (l ++ es)) cs nm inc inc2 := by
    intro i donor x time previous previousLog y close closed before paired selected iss after different
    have oldMissing : (sndState inc.agreed inc.proto).iss = none := by
      cases oldIssued : (sndState inc.agreed inc.proto).iss with
      | none => rfl
      | some oldIss =>
        exfalso
        have stable (more : List Event) : (sndState inc.agreed (inc.proto ++ more)).iss = some oldIss := by
          induction more using List.reverseRecOn with
          | nil => simpa using oldIssued
          | append_singleton rest event ih =>
            rw [← List.append_assoc]
            exact TcpProtoSpec.SendStream.iss_stays _ _ ih
        rw [show inc2.agreed = inc.agreed from rfl, hproto_ext, stable ext] at after
        exact different (oldIssued.trans after)
    have active : ActiveRowInc deviceMtu mem laws s' cs (l ++ es) at_ row inc :=
      ⟨hslot, liveBefore, by rw [hcs_nm]; simp, hrm0⟩
    obtain ⟨oldDonor, oldLog, donorRead, fromTw, _, floorEq⟩ :=
      hRows.handoff_isn_floor i donor x time at_ row inc y active close closed
        (List.getElem?_eq_some_iff.mp paired).1 paired selected oldMissing
    rw [before] at donorRead
    obtain ⟨rfl, rfl⟩ := Option.some.inj donorRead
    obtain ⟨state, _, seat⟩ := hRows.reopen_saved_sync at_ row inc active fromTw
    have above : lt32 (UInt32.ofNat ((row.reopen.prev_max.val - 1) % 4294967296))
        (UInt32.ofNat row.send.iss.val) = true := by
      rcases seat with ⟨due, max⟩ | lt
      · exact (ready0.syn_seated ⟨due, Or.inr state, max⟩).elim
      · exact lt
    have newFour := hcore.hasFourTuple_iff.mpr ready0.live
    have bounds := hC_rows.slot_wf.connected newFour
    have outstanding : row'.send.iss.val < row'.send.max.val := by
      by_contra! no
      have equal : row'.send.max.val = row'.send.iss.val := by
        have a := bounds.iss_le_una
        have b := bounds.una_le_next
        have c := bounds.next_le_max
        omega
      have nil := (hrm'.unsent_syn_no_syns newFour equal).1
      have none := TcpProtoSpec.SendStream.iss_none_of_ourSyns_nil (a := inc2.agreed) _ nil
      rw [after] at none; cases none
    have newIss := (hrm'.snd_sync newFour outstanding).1
    rw [after, show row'.send.iss = row.send.iss from hcore.send_iss_eq] at newIss
    unfold ReopenIsnOk
    rw [← floorEq, Option.some.inj newIss]
    exact above
  have hR' : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog ((l ++ es) ++ evs)) cs' (tcpCookieTags cookieKey) := by
    rw [toHostLog_append, htoHost_evs]
    have hext_eq : TcpLayerTopTimersTickReads.extendMany inc
        ((TcpLayerTopTimersRowEmit.emitTags inc.pair t tx more aux).map (·.ev)) = inc2 := by
      cases inc; rfl
    have hnot_ended2 : ended inc2.toConn.proto = false := hrm'.not_ended
    have hhr := TcpLayerTopTimersTickReads.hostReads_append_entries hR hrm0.in_names hcs_nm
      (notRebuilt := fun x hx en h => by
        obtain rfl := List.mem_singleton.mp hx
        simp [TcpLayerTopTimersRowEmit.emitSentTag] at h)
      (TcpLayerTopTimersRowEmit.emitTags inc.pair t tx more aux) hci.host_time_le
      (fun x hx => by obtain rfl := List.mem_singleton.mp hx; rfl)
      (fun x hx => by
        obtain rfl := List.mem_singleton.mp hx
        unfold TagOk Fits
        refine ⟨fun q hq => Option.some.inj hq.symm, fun _ => rfl, fun lp rp la h0 => ?_,
          by simp [TcpLayerTopTimersRowEmit.emitSentTag, Ev.openCall, OpensOk]⟩
        simp only [TcpLayerTopTimersRowEmit.emitSentTag, Ev.ends, Option.some.injEq, Prod.mk.injEq] at h0
        obtain ⟨rfl, rfl, rfl⟩ := h0
        exact ⟨hsrcPort, hdstPort, rfl⟩)
      (fun x hx => by obtain rfl := List.mem_singleton.mp hx; rfl)
      (fun x hx _ _ => by obtain rfl := List.mem_singleton.mp hx; simp [EvOk, TcpLayerTopTimersRowEmit.emitSentTag])
      (fun hend => by rw [hext_eq, hnot_ended2] at hend; cases hend)
      (by
        intro ys _ _ p hp
        have hlen_ys : TcpLayerTopRecoverable.total init + inc.own.length + ys.length =
            TcpLayerTopRecoverable.total init +
              (TcpLayerTopTimersTickReads.extendMany inc (ys.map (·.ev))).own.length := by
          rw [TcpLayerTopTimersTickReads.extendMany_own_length, List.length_map, Nat.add_assoc]
        rw [hlen_ys] at hp
        have hp_eq : p = inc.pair :=
          mem_stateOf_tcbs_eq_pair_emit_local init
            (TcpLayerTopTimersTickReads.extendMany inc (ys.map (·.ev))) _ hp
        subst p
        exact pair_mem_stateOf_tcbs_of_fourTuple_emit_local init _ hrm0 ready0.live)
      hRows.handOffs_complete ordinaryTags
      (by rw [hext_eq]; exact issChange)
      (by rw [hext_eq, hsfx_map, ← htoHost_evs]; exact contextual)
      (by rw [hext_eq]; exact hstepP.reopens_ok)
    simpa only [hsfx_map] using hhr
  have hevs_time : ∀ e ∈ evs, e.time = some t := fun e he => by
    rw [hevs_eq, List.mem_singleton] at he; subst he; rfl
  have hevs_owed : ∀ st, ∀ e ∈ evs, owedStep st e = some st := fun st e he => by
    rw [hevs_eq, List.mem_singleton] at he; subst he; rfl
  have hevs_prs : ∀ prs, ∀ e ∈ evs, reportsStep prs e = some prs := fun prs e he => by
    rw [hevs_eq, List.mem_singleton] at he; subst he; rfl
  have hevs_logged : OnlyLogged (toHostLog evs) := by
    rw [hevs_eq]
    exact OnlyLogged.entry rfl
  have hevs_nao : NoOpenOrTimer (toHostLog evs) := by
    rw [hevs_eq]
    exact NoOpenOrTimer.conn (fun _ _ _ _ hc => by cases hc)
  have hquiet : ∀ h0 ∈ toHostLog evs, TcpLayerTopDataGeneralProcEvs.QuietOf nm t h0 := by
    rw [htoHost_evs]
    intro h0 hh0
    obtain ⟨tg, htg, rfl⟩ := List.mem_map.mp hh0
    obtain rfl := List.mem_singleton.mp htg
    exact ⟨TcpLayerTopTimersRowEmit.emitSentTag inc.pair tx more, rfl, rfl, rfl⟩
  have hStep : TcpLayerTopFrameHost.SlotStep deviceMtu mem laws s' s'' cs cs' (l ++ es) evs t at_ row row' init inc inc2 :=
    { slot := hslot
      at_row := hr''_at
      count := hcnt_eq
      other := hother_eq
      generation_eq := hcore.generation_eq
      places := hcore.places
      host_generation := TcpLayerGeneration.write_chosen_generation hemit
      cs_nm := hcs_nm
      cs'_nm := by simp [cs', nm, TcpLayerTopTimersTickReads.csAppend, inc2]; cases inc; rfl
      cs'_other := fun n hn => by simp [cs', nm, TcpLayerTopTimersTickReads.csAppend, hn]
      start_eq := rfl
      pair_eq := rfl
      carried_eq := rfl
      match0 := hrm0
      quiet := hquiet
      clk_le := by rw [hs''_clk]
      reports_owed := fun hr => by rw [hs''_ro]; exact hr }
  have hnd' : NonDecreasing ((l ++ es) ++ evs) :=
    TcpLayerTopTimersTickShared.nonDecreasing_append_list hci.non_decreasing
      (TcpLayerTopTimersReset.calls_time_le_clock hci) hevs_time
  have hlat' : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest ((l ++ es) ++ evs) = t :=
    TcpLayerTopTimersTickShared.latest_append_const _ hci.clock_eq.symm hevs_time
  have hClk'' : ClockInv mem laws config key cookieKey deviceMtu s'' ((l ++ es) ++ evs) := by
    refine hci.frame [.log, .clock, .turn, .count, .rows, .cookieSentAt] ?_ ?_
    · clock_same
      case clockLe => rw [hs''_clk]
    · clock_rest
      case clock_lt_far => rw [hs''_clk]; exact hci.clock_lt_far
      case non_decreasing => exact hnd'
      case clock_eq => rw [hs''_clk, hlat']
      case host_time_le =>
        intro e he ta hta
        rw [hs''_clk]
        rw [toHostLog_append, htoHost_evs, List.mem_append] at he
        rcases he with he | he
        · exact hci.host_time_le e he ta hta
        · obtain ⟨tg, htg, rfl⟩ := List.mem_map.mp he
          obtain rfl := List.mem_singleton.mp htg
          change (TcpLayerTopTimersRowEmit.emitSentTag inc.pair tx more).ev.time = some ta at hta
          have ht_eq : (TcpLayerTopTimersRowEmit.emitSentTag inc.pair tx more).ev.time = some t := rfl
          rw [ht_eq] at hta; obtain rfl := Option.some.inj hta; exact le_refl _
      case turn_bound => exact hs''_turn
      case row_now_le =>
        intro j r0 hs0
        rw [hs''_clk]
        rcases TcpLayerTopFrameHost.slot_after hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_old⟩
        · subst j; subst r0; rw [hcore.now_eq]; exact hci.row_now_le at_ row hslot
        · exact hci.row_now_le j r0 hs_old
      case row_ecn_hold_clock =>
        intro j r0 hs0
        rw [hs''_clk]
        rcases TcpLayerTopFrameHost.slot_after hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, previous⟩
        · subst j; subst r0
          have bounds := (hRows.slot_wf at_ row hslot).connected ready0.live
          exact hcore.ecnHoldClock hsent ready0.rto_ge bounds.rto_max
            (hci.row_ecn_hold_clock at_ row hslot) (Nat.le_refl _) (Nat.le_refl _)
        · exact hci.row_ecn_hold_clock j r0 previous
      case row_fresh_isn =>
        intro j r0 hs0
        rw [hs''_clk]
        rcases TcpLayerTopFrameHost.slot_after hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, previous⟩
        · subst j; subst r0
          obtain ⟨_, cursor⟩ := TcpLayerTopTimersBurstSent.sent_cursor _ _ _ _ s'.clock row row'
            s'.built hsent
          have issMax : row.incarnation.send.iss.val ≤ row.incarnation.send.max.val := by
            have a := ((hRows.slot_wf at_ row hslot).connected ready0.live).iss_le_una
            have b := ((hRows.slot_wf at_ row hslot).connected ready0.live).una_le_next
            have c := ((hRows.slot_wf at_ row hslot).connected ready0.live).next_le_max
            change row.incarnation.send.iss.val ≤ row.incarnation.send.una.val at a
            change row.incarnation.send.una.val ≤ row.incarnation.send.next.val at b
            change row.incarnation.send.next.val ≤ row.incarnation.send.max.val at c
            omega
          exact TcpLayerTopTimersRowEmit.SentCorePreserved.freshIsnClock hcore
            (by rw [cursor.max_val]; exact Nat.le_max_right _ _) issMax
            (hci.row_fresh_isn at_ row hslot) (Nat.le_refl _)
        · exact hci.row_fresh_isn j r0 previous
  have hPairs : TcpLayerTopFrameHost.ChangedPairs mem s'' at_ row' :=
    TcpLayerTopTimersRowEmit.changedPairs_of_fourTuple hStep hRows hcore ready0.live
  have retainedReopen : row'.state ≠ .Closed → row'.reopen.from_tw = true →
      row'.reopen.from_tw = row.reopen.from_tw := by
    intro live fromTw
    have active : ActiveRowInc deviceMtu mem laws s'' cs' ((l ++ es) ++ evs) at_ row' inc2 :=
      ⟨hslot'', live, by rw [TcpLayerTopFrameHost.recordId_eq hStep, updated]; simp,
        by rw [TcpLayerTopFrameHost.recordId_eq hStep]; exact hrm'⟩
    exact hcore.fresh_back (Or.inr (hC_rows.reopen_saved_sync active fromTw).1)
  have missingIssReopen : row'.state ≠ .Closed → (sndState inc2.agreed inc2.proto).iss = none →
      row'.reopen = row.reopen := by
    intro live missing
    obtain ⟨_, _, _, trace⟩ := hinc2_ok
    have absent : TcpProtoSpec.SendStream.NoIss inc2.agreed inc2.proto :=
      TcpProtoSpec.SendStream.noIss_inv _ trace.events_ok missing
    have phaseNot : phase inc2.agreed inc2.proto ≠ .synchronized := by
      intro sync
      unfold phase established at sync
      simp only [absent.synAcked, absent.fin, absent.syns, Option.isSome_none,
        Bool.and_false, Bool.false_or, Bool.or_false, List.isEmpty_nil] at sync
      split at sync <;> simp_all
      split at sync <;> contradiction
    have four : HasFourTuple row'.state := hcore.hasFourTuple_iff.mpr ready0.live
    have fresh : row'.state = .SynSent ∨ row'.state = .SynReceived := by
      rw [hrm'.phase_eq] at phaseNot
      cases st : row'.state <;> simp [rowPhase, st, HasFourTuple] at phaseNot four ⊢
    have flagEq : row'.reopen.from_tw = row.reopen.from_tw := hcore.fresh_back fresh
    have floorEq : row'.reopen.prev_max = row.reopen.prev_max := hcore.reopen_prev_max_eq
    cases a : row'.reopen
    cases b : row.reopen
    rw [a, b] at flagEq floorEq
    cases flagEq
    cases floorEq
    rfl
  have hRows'' : RowsInv mem laws config key cookieKey deviceMtu s'' cs' ((l ++ es) ++ evs) :=
    TcpLayerTopFrameHostRows.rowsInv_after_handoff
      (way := TcpLayerTopFrameHost.oneWay_of_proto_append hStep hR hR' hproto_ext)
      (grows := (·.append (none_ := fun _ _ _ _ _ => by simp [evs, TcpLayerTopTimersRowEmit.emitCallsEvs])))
      hStep hR hRows hR' hClk'' hC_rows hPairs
      liveBefore retainedReopen missingIssReopen ordinary
  have hNB'' : NotBeforeInv deviceMtu mem laws s'' cs' ((l ++ es) ++ evs) :=
    TcpLayerTopFrameHostDue.notBefore_after hStep hRows hNB hC_nb
  have hDue'' : DueInv deviceMtu mem laws s'' cs' ((l ++ es) ++ evs) :=
    TcpLayerTopFrameHostDue.due_after hStep hRows hDue hC_due
  -- The emitted row carries the new recovery and read records.
  obtain ⟨hpm_eq, hcm_eq, _⟩ := sent_preserves_path_and_cmss
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row row' s'.built s'.clock (hRows.cold_mask_sound at_ row hslot) hsent
  have hRec'' : RecordsInv deviceMtu laws s'' cs' := by
    have hlast : (cs (slotRecordId at_ row)).getLast? = some inc := by
      rw [hStep.cs_nm]; simp
    obtain ⟨recovery, reads, path, sack⟩ := (hRowsP.2.records at_ row hStep.slot).last inc hlast
    exact TcpLayerTopRowsInvPlus.recordsInv_after hStep hRowsP.2
      (ends := fun _ => .of_four (hcore.hasFourTuple_iff.mpr ready0.live))
      ⟨hstepP.recovery_after recovery, hstepP.reads_after reads,
        TcpLayerTopTimersRowEmitInputs.rowPathCong_after_emit path hcore hpm_eq hcm_eq,
        TcpLayerTopTimersRowEmitInputs.rowSackCong_after_emit sack hcore (by
          obtain ⟨_, cur⟩ := TcpLayerTopTimersBurstSent.sent_cursor _ _ _ _ _ _ _ _ hsent
          show row.incarnation.send.max.val ≤ row'.incarnation.send.max.val
          rw [cur.max_val]
          exact Nat.le_max_right _ _)
          (TcpLayerTopRowSackFirstEmit.sent_first_facts _ _ _ _ s'.clock row row' s'.built seg
            inc.agreed _ hsent ready0.plan_facts.seq_le_max hcm_eq hdlen hsyn hfin)
          (fun old => old.after_emit (hRows.slot_wf at_ row hslot).sack_board
            (TcpLayerTopTimersRowEmitResidual.prepare_row_plan_facts laws now hd at_ row prep selected hslot).1 hcore
            (have bounds := hwf_ft0 ready0.live;
              bounds.iss_le_una.trans (bounds.una_le_next.trans bounds.next_le_max)) hsent)⟩
      (TcpLayerTopTimersTickCloseRow.orphanDeadlineStep_snoc_match hrm'
        (TcpLayerTopFrame.appendOwn_entries inc sfx) rfl rfl hcore.closing_state.1.mp
        hcore.orphaned_eq hcore.time_wait_eq hcore.tw_at_far_eq)
      (expiry := fun expiry => TcpLayerTopTimersRowEmitResidual.expiry_after_sent expiry
        ready0.live htr0.1 hrm0.phase_eq
        (fun state => (hRows.syn_una_iss_sync at_ row hslot ready0.live).1 (.inl state))
        (fun state => (reads.syn_sent state).hold_clear)
        (TcpLayerTopTimersRowEmitResidual.prepare_row_plan_facts laws now hd at_ row prep selected hslot).1
        hsent ready0.rto_ge ((hwf_ft0 ready0.live).una_le_next.trans (hwf_ft0 ready0.live).next_le_max)
        (hrm0.rto_sync ready0.live).1 hsyn rfl)
      (retry := fun old =>
        have newFour := hcore.hasFourTuple_iff.mpr ready0.live
        have bounds := hC_rows.slot_wf.connected newFour
        TcpLayerPathRetry.RowRetry.after_emit_row hRows hslot hrm0 reads
          (TcpLayerTopTimersRowEmitResidual.prepare_row_plan_facts laws now hd at_ row prep selected
            hslot).1
          ready0 hfinOk0 hspan0 hsent
          hrm' newFour bounds.iss_le_una (TcpLayerTopInv.span_of_room bounds.send_room)
          rfl hno_rst hseq hdlen hsyn hfin
          (TcpLayerTopEmitSendWireLen.emit_len_eq _ _ _ _ (bufLaw laws) row s'.built hd.len out out'
            ready0 (TcpLayerTopTimersRowEmit.ring_of_text hR hRows hNB hslot hspan0) hspan0 hwr)
          old)
  -- Prove `HostQueueInv`.
  obtain ⟨ost, host0, hq1, hq2, hq3, hq4, hq5⟩ := hq.owed_match
  have host' : owedState ((l ++ es) ++ evs) = some ost := by
    unfold owedState at host0 ⊢
    rw [owedFrom_append, host0]
    exact TcpLayerTopTimersTickShared.owedFrom_append_unchanged (hevs_owed ost)
  obtain ⟨prs, hprs0, hprs_nd, hp2, hp3⟩ := hq.pending_reports_match
  have hprs' : pendingReports ((l ++ es) ++ evs) = some prs := by
    unfold pendingReports at hprs0 ⊢
    rw [pendingReportsFrom_append, hprs0]
    exact TcpLayerTopTimersTickShared.pendingReportsFrom_append_unchanged (hevs_prs prs)
  have hlive' : row'.state ≠ .Closed := (hcore.ne_closed_listen ready0.live).1
  have hlive0 : row.state ≠ .Closed := by
    intro hc; have hf : HasFourTuple row.state := ready0.live; rw [hc] at hf; exact hf
  have hQ'' : HostQueueInv mem laws s'' ((l ++ es) ++ evs) :=
    { owed_match := by
        refine ⟨ost, host', by rw [hs''_ol]; exact hq1,
          fun k hk => by rw [hs''_ol] at hk; rw [hs''_owed, hs''_os]; exact hq2 k hk,
          hq3, ?_, ?_⟩
        · intro n entry hmem
          obtain ⟨j, r0, ends, sq, tos0, hop0, tp, tv, te, hs0, hidr, hrs, hm⟩ := hq4 n entry hmem
          rcases TcpLayerTopFrameHost.slot_before hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_new⟩
          · subst j; subst r0
            exact ⟨at_, row', ends, sq, tos0, hop0, tp, tv, te, hslot'',
              (TcpLayerTopFrameHost.recordId_eq hStep).trans hidr, hcore.reset_eq.trans hrs, hm⟩
          · exact ⟨j, r0, ends, sq, tos0, hop0, tp, tv, te, hs_new, hidr, hrs, hm⟩
        · intro j r0 ends sq tos0 hop0 tp tv te hs0 hrs
          rcases TcpLayerTopFrameHost.slot_after hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_old⟩
          · subst j; subst r0
            rw [TcpLayerTopFrameHost.recordId_eq hStep]
            exact hq5 at_ row ends sq tos0 hop0 tp tv te hslot (hcore.reset_eq.symm.trans hrs)
          · exact hq5 j r0 ends sq tos0 hop0 tp tv te hs_old hrs
      deferred_rows_sync := fun ⟨j, r0, hs0, hst0, hbit⟩ => by
        rw [hs''_dm]
        rcases TcpLayerTopFrameHost.slot_after hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_old⟩
        · subst j; subst r0
          rw [show (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
              (row.cold_mask.val &&& conn.COLD_DEFERRED.val) from hcore.deferred_bit_eq] at hbit
          exact hq.deferred_rows_sync ⟨at_, row, hslot, hlive0, hbit⟩
        · exact hq.deferred_rows_sync ⟨j, r0, hs_old, hst0, hbit⟩
      deferred_row_logged := fun j r0 hs0 hst0 hbit => by
        rw [hs''_da]
        rcases TcpLayerTopFrameHost.slot_after hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_old⟩
        · subst j; subst r0
          rw [TcpLayerTopFrameHost.recordId_eq hStep]
          rw [show (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
              (row.cold_mask.val &&& conn.COLD_DEFERRED.val) from hcore.deferred_bit_eq] at hbit
          exact List.mem_append_left _ (hq.deferred_row_logged at_ row hslot hlive0 hbit)
        · exact List.mem_append_left _ (hq.deferred_row_logged j r0 hs_old hst0 hbit)
      deferred_timers := fun j r0 hs0 hst0 hbit => by
        rw [hs''_da]
        rcases TcpLayerTopFrameHost.slot_after hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_old⟩
        · subst j; subst r0
          rw [show (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
              (row.cold_mask.val &&& conn.COLD_DEFERRED.val) from hcore.deferred_bit_eq] at hbit
          have starts := (TcpLayerTopTimersRowEmitResidual.prepare_row_plan_facts laws now hd at_ row prep selected hslot).2.2.1 (runsLaw laws) ready0.iss_una
            ((hRows.slot_wf at_ row hslot).connected ready0.live).una_le_next ready0.next_max
          have wf := (hRows.slot_wf at_ row hslot).connected ready0.live
          exact (hcore.timersPast hsent ready0 starts
            (fun cap is => wf.rto_max.trans (wf.config_valid.2.2.2 cap is).1) hci.clock_lt_far (past row hslot)).mono
            (hq.put_off_le hci hslot hlive0 hbit)
        · deferred_tw (hq.deferred_timers j r0 hs_old hst0 hbit)
      deferred_owed_imp := fun hm => by
        rw [hs''_dm] at hm; rw [hs''_ol, hs''_da]; exact hq.deferred_owed_imp hm
      deferred_mask_bits := by rw [hs''_dm]; exact hq.deferred_mask_bits
      deferred_at_far := fun hm => by
        rw [hs''_dm] at hm; rw [hs''_da]; exact hq.deferred_at_far hm
      reports_owed_sound := fun hro0 j r0 hs0 => by
        rw [hs''_ro] at hro0
        rcases TcpLayerTopFrameHost.slot_after hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_old⟩
        · subst j; subst r0
          rw [hcore.reports_eq]; exact hq.reports_owed_sound hro0 at_ row hslot
        · exact hq.reports_owed_sound hro0 j r0 hs_old
      advice_owed_sound := fun hao0 j r0 hs0 => by
        rw [hs''_ao] at hao0
        rcases TcpLayerTopFrameHost.slot_after hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_old⟩
        · subst j; subst r0
          rw [hcore.neg_advice_eq]
          exact hq.advice_owed_sound hao0 at_ row hslot
        · exact hq.advice_owed_sound hao0 j r0 hs_old
      pending_reports_match := by
        refine ⟨prs, hprs', hprs_nd, fun j r0 hs0 => ?_, fun n rp => ?_⟩
        · rcases TcpLayerTopFrameHost.slot_after hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_old⟩
          · subst j; subst r0
            unfold rowPendingReports; rw [hcore.reports_eq]
            exact hp2 at_ row hslot
          · exact hp2 j r0 hs_old
        · rw [hp3 n rp]
          constructor
          · rintro ⟨j, r0, hs0, hidr, hr⟩
            rcases TcpLayerTopFrameHost.slot_before hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_new⟩
            · subst j; subst r0
              exact ⟨at_, row', hslot'', (TcpLayerTopFrameHost.recordId_eq hStep).trans hidr,
                by unfold rowPendingReports at hr ⊢; rw [hcore.reports_eq]; exact hr⟩
            · exact ⟨j, r0, hs_new, hidr, hr⟩
          · rintro ⟨j, r0, hs0, hidr, hr⟩
            rcases TcpLayerTopFrameHost.slot_after hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_old⟩
            · subst j; subst r0
              exact ⟨at_, row, hslot, (TcpLayerTopFrameHost.recordId_eq hStep).symm.trans hidr,
                by unfold rowPendingReports at hr ⊢; rw [← hcore.reports_eq]; exact hr⟩
            · exact ⟨j, r0, hs_old, hidr, hr⟩ }
  -- Prove `Kept`, `TcpTopInvPlus`, `r.At`, and `OnTime`.
  have hKept'' : Kept (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading
      ((l ++ es) ++ evs) (h ++ [.down (.unit hd.requested out'.val)]) :=
    TcpLayerTopTimersRowEmit.kept_append_emit_burst rel'.kept haux_kinds rfl hR' hRows''.timers_kept hrd_down
      ⟨ost, host'⟩ ⟨prs, hprs'⟩ hnd'
  have hPlus'' : TcpTopInvPlus mem laws config key cookieKey deviceMtu s'' ((l ++ es) ++ evs)
      (h ++ [.down (.unit hd.requested out'.val)]) :=
    ⟨hKept'', hClk'', hQ'', ⟨cs', hR', ⟨hRows'', hRec''⟩, hNB'', hDue''⟩,
      rel'.only_logged.appendCalls hevs_logged, rel'.opened.appendCalls hevs_nao⟩
  have hclk_form : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock (l ++ es) now = t := by
    rw [← TcpLayerTopTimersReset.effNow_eq_clock now hci, heff_eq]
  have hAt : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock (l ++ es) now) evs := by
    rw [hclk_form]
    exact TcpLayerTopTimersTickShared.at_of_time_list _ hevs_time
  have hext_props : (∀ e ∈ ext, ∀ rx, e ≠ Event.received rx) ∧ (∀ e ∈ ext, e.time = t) :=
    ⟨fun e he _ => by obtain rfl := List.mem_singleton.mp he; nofun,
     fun e he => by obtain rfl := List.mem_singleton.mp he; rfl⟩
  have howned : ActiveRowOwns deviceMtu mem laws s'' ((l ++ es) ++ evs) nm inc2 :=
    ⟨at_, row', hslot'', hlive', TcpLayerTopFrameHost.recordId_eq hStep, hrm'⟩
  have hno_unm : ∀ e ∈ evs, ∀ t0 fb, e ≠ .unmatchedIcmp t0 fb := by
    intro e he _ _ heq
    rw [heq] at he
    unfold evs TcpLayerTopTimersRowEmit.emitCallsEvs at he
    obtain ⟨_, _, hc⟩ := List.mem_map.mp he
    cases hc
  have hOnTime : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) (l ++ es) evs
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock (l ++ es) now)
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock (l ++ es) now) := by
    rw [hclk_form]
    apply TcpLayerTopCloseHelpers.onTime_of_close_abort_step hci hR hRows hClk'' hQ'' hR' hRows''
      (le_refl t) (by rw [hs''_clk]) (TcpLayerTopFrameHost.active_before hStep hlive0)
      hStep.cs_nm hStep.cs'_nm hStep.cs'_other
      (fun n named => (TcpLayerTopFrameHost.names_after hStep n).mp named) rfl ?_
      (Or.inl ⟨⟨ext, hproto_ext, hext_props.1, hext_props.2⟩, howned⟩) hno_unm
      (quiet := fun e member => by rw [List.mem_singleton.mp member]; rfl)
    intro j r0 cur hact
    rcases TcpLayerTopFrameHost.active_after hStep hRows j r0 cur hact with
      ⟨hj, hr0, hcur⟩ | ⟨hne_j, hprev⟩
    · subst j; subst r0; subst cur
      exact Or.inl ⟨rfl, rfl, ⟨ext, hproto_ext, hext_props.1⟩, TcpLayerTopFrameHost.recordId_eq hStep⟩
    · exact Or.inr ⟨hne_j, TcpLayerTopFrameHost.other_id_ne j r0 hne_j, hprev⟩
  refine ⟨s'', out', evs, hemit, hout'_len,
    by simpa only [List.append_assoc] using hPlus'', hAt, hOnTime,
    ⟨row, hslot, .inr ⟨_, tx, more, List.mem_cons_self .., rfl⟩⟩,
    .of_slot hStep hR hR' hRows'' fun old => sackedSkipOk_sent old (hstepP.skips tx rfl), fun free =>
      .one (free.synLeads hq hslot ready0.live hpair_eq),
    fun waits opening => .one (waits.passes opening hR hq selected hslot ready0.live hpair_eq fun syn => ?_)⟩
  -- The plan has a SYN only while SND.UNA is ISS, which it is not in TIME-WAIT.
  have bounds := hwf_ft0 ready0.live
  have sync := hRows.syn_una_iss_sync at_ row hslot ready0.live
  have unanswered : ¬ TcpEffect.SynAnswered row := fun answered => by
    rcases planned.flags.syn_only_at_unacked (hsyn.symm.trans syn) with sent | next
    · exact answered.ne' (congrArg UScalar.val (sync.1 (.inl sent)))
    · exact (answered.trans_le bounds.una_le_next).ne' (congrArg UScalar.val next)
  refine ⟨unanswered, fun ended => ?_⟩
  have states := sync.2 (UScalar.eq_of_val_eq (le_antisymm (Nat.not_lt.mp unanswered) bounds.iss_le_una))
  rw [ended] at states
  simp at states

/-- `Layer.emit` on `Prepared.Row at_` keeps `TcpTopInvPlus`, and the log has the segment as sent. -/
theorem timer_row_emit_told
    (res : RowEmitPlusResidual mem laws config key cookieKey deviceMtu)
    {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading))
    (at_ : Usize)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (selected : s'.prepared = .Row at_)
    (H' : TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ es) h)
    (out : Slice U8) (hout : out.length = hd.len.val) :
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    ∃ s'' out' es', m.LayerInst.emit s' now out = ok (s'', out') ∧ out'.length = hd.len.val ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu s'' (l ++ es ++ es')
        (h ++ [.down (.unit hd.requested out'.val)]) ∧
      r.At (r.clock (l ++ es) now) es' ∧
      OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now) ∧
      TcpLayerTopTimersRowUnsentCond.SegmentTold mem at_ s' s'' es' ∧
      SegmentKept mem s' config key cookieKey deviceMtu (l ++ es) es' := by
  intro m r
  obtain ⟨_, out', es', write, len, kept, atTime, onTime, told, skips⟩ :=
    timer_row_written_told res now hd at_ H prep selected H' out hout
  obtain ⟨after, grow, grown, kept⟩ := TcpLayerFlight.grow_sent_keeps_plus kept s'.prepared
  exact ⟨after, out', es', TcpEffect.Tcp.layer_emit_ok.mpr ⟨_, write, grow⟩, len, kept, atTime, onTime,
    told.grown grown, skips⟩

/-- `TcpTopInvPlus` obligation for `Layer.unsent` on `Prepared.Row at_`. -/
def TimerRowUnsentPlus (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : TcpHostConfig) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) : Prop :=
  ∀ {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading))
    (at_ : Usize),
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h →
    m.LayerInst.prepare s now = ok (some hd, s') →
    s'.prepared = .Row at_ →
    TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ es) h →
    ∀ f : Nr, ∃ s'' es', m.LayerInst.unsent s' now f = ok s'' ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu s'' (l ++ es ++ es')
        (h ++ [.down (.request hd.requested), .unsent f]) ∧
      r.At (r.clock (l ++ es) now) es' ∧
      OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)

end RowEmitAndUnsentPlus

#print axioms timer_row_emit_told

end TcpLayerTopRowsInvPlusPrepare
