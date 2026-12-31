import TcpLayer.Inv.PathRetry.Kept
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.NothingLeft.FinSent
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Lost.MatchLog
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Begun
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Deferred.Row.DeferRowColdMaskSoundLocal
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Deferred.Row.DeferredRowLog
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Deferred.Row.RecordsPutOff
import TcpLayer.Lemmas.RowsInvPlus.Prepare.LowerDeferred
import TcpLayer.Lemmas.RowsInvPlus.Prepare.SameFields
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Row.ArmsWaits
import TcpLayer.Lemmas.Timers.Tick.Row.WindowWaitsOfProbing

/-! # The log and the records of a row put off

`deferred` logs that the segment was put off, and the start of its timer or of its count when there is one. In both
cases the row matches its log and its records stand (`PutOffLog`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus
open TcpLayerTopRowRecovery (putOffEntry)
open TcpLayerTopTimersChosen (deferRow)
open TcpLayerStepClock (effNow)

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusPrepare

variable {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : TcpHostConfig}
  {key : Std.Array U8 32#usize} {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
  {cs : Nat → List (Inc Msg)} {at_ : Usize} {row : conn.Conn Bf Rn} {plan : output.Plan} {pre : List (Inc Msg)}
  {inc : Inc Msg} {now : U64}

/-- The log after the steps of `deferred` for the row, which is `marked` then. -/
structure PutOffLog (laws : TcpStorageLaws mem) (config : TcpHostConfig) (key : Std.Array U8 32#usize)
    (cookieKey : Option TcpCookieKey) (deviceMtu : U32) (cs cs' : Nat → List (Inc Msg)) (l steps : List (CallsEv Msg))
    (h : List LayerEv) (nm : Nat) (tick : U64) (row marked : conn.Conn Bf Rn) (pre : List (Inc Msg)) (inc inc' : Inc Msg)
    (es : List (Entry Msg)) : Prop where
  kept : Kept (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading (l ++ steps) h
  reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog (l ++ steps)) cs'
    (tcpCookieTags cookieKey)
  logged : OnlyLogged (toHostLog (l ++ steps))
  opened : OpenedLog (toHostLog (l ++ steps))
  last : cs' nm = pre ++ [inc']
  other : ∀ n, n ≠ nm → cs' n = cs n
  same : inc'.start = inc.start ∧ inc'.pair = inc.pair ∧ inc'.carried = inc.carried ∧ inc'.agreed = inc.agreed ∧
    inc'.proto = inc.proto
  events : toHostLog steps = es.map fun e => .conn nm ⟨some inc.pair, none, .entry e⟩
  log : entries inc'.log = entries inc.log ++ es
  added : es = [] ∨ HasFourTuple row.state ∧ es = [putOffEntry row tick]
  matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ steps) nm marked inc'
  records : LastRecords deviceMtu (runsLaw laws) row (pre ++ [inc]) →
    LastRecords deviceMtu (runsLaw laws) marked (pre ++ [inc'])
  ends : RowEnd (bufLaw laws) row (pre ++ [inc]) → RowEnd (bufLaw laws) marked (pre ++ [inc'])

private theorem records_deferRow (old : RowRecords deviceMtu (runsLaw laws) row inc)
    (syn : row.state = .SynSent ∨ row.state = .SynReceived → row.send.una = row.send.iss) :
    RowRecords deviceMtu (runsLaw laws) (deferRow row) inc :=
  rowRecords_of_same_fields old rfl le_rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (fun half => (old.2.1.syn_sent half).ack_far) (fun half => (old.2.1.syn_sent half).hold_clear) rfl rfl
    (fun owed => TcpLayerTopRowReads.finAckOwed_of_same owed rfl rfl rfl id) rfl rfl rfl
    (fun origin => origin.append_quiet (es := []) rfl rfl rfl rfl rfl rfl rfl (by simp) (by simp))
    (fun since => since.of_same id rfl rfl rfl rfl rfl) id rfl rfl
    (fun armed => TcpLayerTopRowReads.rtoArmed_of_same armed rfl rfl rfl rfl rfl rfl le_rfl)
    (hiw := TcpLayerTopTimersChosen.deferRow_iw _)
    (hsynTimers := fun quiet half =>
      ⟨(quiet half).1, (TcpLayerTopTimersChosen.deferRow_syn (syn half)).trans (quiet half).2.1, (quiet half).2.2⟩)
    (hlim := fun limited none_ => limited ((TcpLayerTopTimersChosen.deferRow_lim _).symm.trans none_))

private theorem log_same : toHostLog (l ++ [CallsEv.deferred now.val (slotRecordId at_ row)]) = toHostLog l := by
  rw [toHostLog_append]
  exact List.append_nil _

/-- Neither the timer nor the count starts: the log of the connection stays. -/
theorem putOffLog_same (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
      (tcpCookieTags cookieKey))
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (last : cs (slotRecordId at_ row) = pre ++ [inc])
    (syn : row.state = .SynSent ∨ row.state = .SynReceived → row.send.una = row.send.iss)
    (keeps : TcpEffect.armDeferredEligible row plan = false) :
    PutOffLog laws config key cookieKey deviceMtu cs cs l (deferredRowSteps at_ row plan (effNow s now)) h
      (slotRecordId at_ row) (effNow s now) row (deferRow row) pre inc inc [] := by
  have steps : deferredRowSteps at_ row plan (effNow s now) =
      [.deferred (effNow s now).val (slotRecordId at_ row)] := by
    simp [deferredRowSteps, keeps]
  rw [steps]
  exact
    { kept := deferred_kept now _ rel
      reads := by rwa [log_same]
      logged := by rw [log_same]; exact rel.only_logged
      opened := by rw [log_same]; exact rel.opened
      last := last
      other := fun _ _ => rfl
      same := ⟨rfl, rfl, rfl, rfl, rfl⟩
      events := rfl
      log := (List.append_nil _).symm
      added := .inl rfl
      matched := rmi_deferRow_local (TcpLayerSizeRefusal.RowMatchesInc.of_hostLog matched log_same)
      records := fun old => old.of_kept fun _ _ last => records_deferRow last syn
      ends := by row_end_kept }

/-- The timer or the count starts, on the row and in the log. -/
theorem putOffLog_first (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
      (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (active : ActiveRowInc deviceMtu mem laws s cs l at_ row inc)
    (last : cs (slotRecordId at_ row) = pre ++ [inc]) (records : RowRecords deviceMtu (runsLaw laws) row inc)
    (why : TcpEffect.ArmsDeferred row plan) (flags : TcpLayerTopTimersRowEmitResidual.PlanFlagFacts row plan)
    (span : TcpLayerSegmentFin.PlanTextSpan row plan) (finOk : TcpLayerSegmentFin.FinOk row plan)
    (seated : row.isn = .Due → (row.state = .SynSent ∨ row.state = .SynReceived) → row.send.max ≠ row.send.iss) :
    PutOffLog laws config key cookieKey deviceMtu cs
      (TcpLayerTopTimersTickReads.csAppend cs (slotRecordId at_ row) pre inc [.entry (putOffEntry row (effNow s now))]) l
      (deferredRowSteps at_ row plan (effNow s now)) h (slotRecordId at_ row) (effNow s now) row
      (deferRow (TcpEffect.armDeferredRow row (effNow s now))) pre inc
      (TcpLayerTopFrame.Inc.appendOwn inc [.entry (putOffEntry row (effNow s now))])
      [putOffEntry row (effNow s now)] := by
  obtain ⟨slot, -, lastSelected, matched⟩ := active
  have four : HasFourTuple row.state := four_of_live why.live.1 why.live.2.1
  have wf := (rows.slot_wf at_ row slot).connected four
  have idle : row.send.una = row.send.max := why.empty.symm
  obtain ⟨_, _, _, trace⟩ := (reads.1 _ matched.in_names).2.2.2.2.2.2.2.2 inc (List.mem_of_getLast? lastSelected)
  have said := putOffReads matched four wf.iss_le_una why trace
  have early : effNow s now ≠ seq.FAR := fun far =>
    (TcpLayerStepClock.effNow_lt_far s now rel.clock_inv.clock_lt_far).ne (congrArg UScalar.val far)
  have start (half : row.state = .SynSent ∨ row.state = .SynReceived) : row.send.una = row.send.iss :=
    (rows.syn_una_iss_sync at_ row slot four).1 half
  have waits (acked : row.send.una ≠ row.send.iss) :=
    TcpLayerTopTimersRowEmitResidual.waits_of_arms why flags span finOk wf.una_le_next wf.next_le_max acked
  have finUnacked : row.state ≠ .FinWait2 := fun acked =>
    have ⟨_, empty, _, sent, below⟩ :=
      TcpLayerTopDataGeneralGoTakesText.finWait2_una_eq_max reads rows slot last matched acked
    (waits (TcpLayerTopDataGeneralGoTakesText.takesText_una_ne_iss rows slot (.inr (.inr acked)) (by simp [acked]))).elim
      (fun text => absurd (congrArg UScalar.val empty) (by have : (0#usize).val = 0 := rfl; omega))
      fun fin => Bool.noConfusion ((TcpLayerTopTimersWaits.finUnsent_acked sent below wf.una_le_next).symm.trans fin)
  have asks (shut : Shut inc.agreed (entries inc.log)) :
      TcpEffect.probing row = true ∧ windowWaits inc.agreed (entries inc.log) = true := by
    have probing := TcpLayerTopTimersRowEmitResidual.probing_of_arms why flags span finOk wf.iss_le_una wf.una_le_next
      wf.next_le_max (said.shut.symm.trans shut.1)
    exact ⟨probing, TcpLayerTopTimersTickRow.windowWaits_true_of_probing matched four why.live.2.2
      ⟨wf.una_le_next, wf.next_le_max⟩ probing (TcpEffect.fin_not_sent_of_probing probing
        (TcpLayerNothingLeft.fin_sent_lt_max reads rows slot four) (fun at' sent => (wf.fin_sent at' sent).2) wf.una_le_next)⟩
  have steps : deferredRowSteps at_ row plan (effNow s now) = [.deferred (effNow s now).val (slotRecordId at_ row),
      TcpLayerTopTimersChosen.firstDeferredEvent at_ row (effNow s now)] := by
    simp [deferredRowSteps, TcpEffect.armDeferredEligible_iff.mpr why]
  have event : TcpLayerTopTimersChosen.firstDeferredEvent at_ row (effNow s now) =
      .host (.conn (slotRecordId at_ row) ⟨some inc.pair, none, .entry (putOffEntry row (effNow s now))⟩) := by
    unfold TcpLayerTopTimersChosen.firstDeferredEvent
    rw [← matched.pair_eq four]
  have events : toHostLog (deferredRowSteps at_ row plan (effNow s now)) =
      [.conn (slotRecordId at_ row) ⟨some inc.pair, none, .entry (putOffEntry row (effNow s now))⟩] := by
    rw [steps, event]
    rfl
  obtain ⟨kept, readsAfter, pending⟩ := first_deferred_kept now rel reads rows ⟨slot, why.live.1, lastSelected, matched⟩ four last
  have log : entries (TcpLayerTopFrame.Inc.appendOwn inc [.entry (putOffEntry row (effNow s now))]).log =
      entries inc.log ++ [putOffEntry row (effNow s now)] := by
    rw [TcpLayerTopFrame.appendOwn_entries]
    rfl
  have firstMatch := rowMatches_put_off (effNow s now) (UInt32.ofNat row.send.una.val) (decide (row.send.una = row.send.iss))
    (TcpLayerSizeRefusal.RowMatchesInc.of_hostLog matched (log_same (at_ := at_) (row := row) (now := effNow s now))) why
    early asks four wf.iss_le_una pending
  exact
    { kept := by rwa [steps]
      reads := by rwa [steps]
      logged := by
        rw [toHostLog_append, events]
        exact .append rel.only_logged (.entry rfl)
      opened := rel.opened.record (going := True) (nm := slotRecordId at_ row)
        (xs := [⟨some inc.pair, none, .entry (putOffEntry row (effNow s now))⟩]) events
        (fun x member => by rw [List.mem_singleton.mp member]; rfl)
        (went := row.send.una ≠ row.send.iss) ⟨rfl, fun _ => trivial, fun puts same => by
          simp [putOffEntry, Uniq.putsText, same] at puts⟩
        (fun _ => begun_of_matched reads (rows.listen_start_clean _ matched.in_names) rel.opened lastSelected matched.in_names
          matched four)
        fun acked => synWent_of_acked reads (rows.listen_start_clean _ matched.in_names) lastSelected matched.in_names
          matched.not_ended (Bool.not_eq_false _ ▸ mt said.synAcked.mp acked)
      last := ite_eq_left rfl
      other := fun _ away => ite_eq_right away
      same := ⟨rfl, rfl, rfl, rfl, by
        change proj (entries (TcpLayerTopFrame.Inc.appendOwn inc _).log) = proj (entries inc.log)
        rw [log, proj_snoc_lowerDeferred]⟩
      events := events
      log := log
      added := .inr ⟨four, rfl⟩
      matched := rmi_deferRow_local (by
        rw [steps, event]
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using firstMatch)
      records := fun old => old.of_snoc
        (fun last => records_deferRow
          (rowRecords_put_off last matched said why early finUnacked (start ∘ .inl) seated) start)
        (.of_state finUnacked)
        (TcpLayerPathRetry.RowRetry.of_send_silent · rfl rfl rfl rfl rfl log fun e member => by
          rw [List.mem_singleton.mp member]; rfl)
        (synExpiry_put_off · matched records.1 said why)
      ends := fun _ => .of_four four }

end TcpLayerTopRowsInvPlusPrepare
