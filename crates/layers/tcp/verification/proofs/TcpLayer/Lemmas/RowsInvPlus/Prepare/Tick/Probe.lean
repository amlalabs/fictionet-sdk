import TcpLayer.Lemmas.Row.Recovery.ProbeTimer
import TcpLayer.Lemmas.RowsInvPlus.Prepare.PersistRecords
import TcpLayer.Lemmas.RowsInvPlus.Steps
import TcpLayer.Lemmas.Timers.Tick.Probe.ExpiredRecords
import TcpLayer.Lemmas.Timers.Tick.Probe.Host
import TcpLayer.Lemmas.Timers.Tick.RecordInputs
import TcpLayer.Lemmas.Timers.Tick.Rel.Out

/-! # A tick's probe step keeps the row records

`probe_after_main_plus`: `probe_after_main` with `RowsInvPlus` in place of `RowsInv`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus
open TcpLayerTopTimersTickFrame
open TcpLayerTopTimersTickHost
open TcpLayerTopTimersTickProbe

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusPrepare

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- A probing row has had its SYN acknowledged. -/
theorem synchronized_of_probing {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {main : conn.Conn Bf Rn}
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (slot : SlotSome mem s at_ main)
    (four : HasFourTuple main.state) (probing : TcpEffect.probing main = true) :
    ¬ (main.state = .SynSent ∨ main.state = .SynReceived) := fun syn =>
  Nat.ne_of_gt (TcpEffect.probing_iff.mp probing).2.2.1
    (congrArg UScalar.val ((rows.syn_una_iss_sync at_ main slot four).1 syn))

/-- What a probing row's records say of its log, for the entries the timeout adds. -/
theorem lastRecords_probed_of_rows {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {main : conn.Conn Bf Rn} {now wake : U64}
    {pre : List (Inc Msg)} {inc : Inc Msg}
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (slot : SlotSome mem s at_ main)
    (last : cs (slotRecordId at_ main) = pre ++ [inc]) (ready : ProbeReady main now)
    (probing : TcpEffect.probing main = true)
    (old : LastRecords deviceMtu (runsLaw laws) main (pre ++ [inc])) :
    LastRecords deviceMtu (runsLaw laws) (probedRow main now wake)
      (pre ++ [TcpLayerTopFrame.Inc.appendOwn inc ((rowProbeEntries main now).map Ev.entry)]) := by
  have wf := (rows.slot_wf at_ main slot).connected ready.four
  obtain ⟨found, latest, matched, -⟩ := wf.matched
  have same : inc = found := Option.some.inj (by simpa [last] using latest)
  subst same
  have fields := TcpEffect.probing_iff.mp probing
  have past : main.send.iss.val < main.send.una.val := fields.2.2.1
  have unsynced := synchronized_of_probing rows slot ready.four probing
  exact lastRecords_probed old matched ready.four
    ⟨fun sent => unsynced (Or.inl sent), fun received => unsynced (Or.inr received)⟩ fields.2.1.symm
    (Nat.lt_of_lt_of_le past (wf.una_le_next.trans wf.next_le_max))

/-- **The probe step after a branch's main step, with the row records.** Before the tick the user timeout is ahead
(`ahead`), and the main step logs entries of timers only (`logged`). -/
theorem probe_after_main_plus {s : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row main after : conn.Conn Bf Rn} {now : U64} {due : Prop}
    {back : Option (conn.Conn Bf Rn) → Rw} {cs₀ cs : Nat → List (Inc Msg)}
    (oldReads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs₀
      (tcpCookieTags cookieKey))
    (oldRows : RowsInvPlus mem laws config key cookieKey deviceMtu s cs₀ l)
    (ahead : due → TcpLayerTopTimersTickRow.TimeoutAhead row now)
    (logged : TimersLogged (cs₀ (slotRecordId at_ row)) (cs (slotRecordId at_ row)))
    (gen : main.generation = row.generation) (state : main.state = row.state)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ =
      ok (some row, back))
    (slot : SlotSome mem s at_ row) (clock : s.clock = now)
    (atNow : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At now.val es)
    (own : ∀ e ∈ es, TimerMade (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) e)
    (timed : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey))
      l es now.val now.val)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu (written s back main) (l ++ es) h)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ es)) cs (tcpCookieTags cookieKey))
    (rows : RowsInvPlus mem laws config key cookieKey deviceMtu (written s back main) cs (l ++ es))
    (notBefore : NotBeforeInv deviceMtu mem laws (written s back main) cs (l ++ es))
    (dueInv : DueInv deviceMtu mem laws (written s back main) cs (l ++ es))
    (step : ProbeStep mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst due main now after)
    (ready : TcpEffect.probing main = true → due → ProbeReady main now) :
    ∃ probes cs',
      TcpTopRel mem laws config key cookieKey deviceMtu (written s back after)
        (l ++ (es ++ probes)) h ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At now.val
        (es ++ probes) ∧
      (∀ e ∈ es ++ probes, TimerMade (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) e) ∧
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey))
        l (es ++ probes) now.val now.val ∧
      HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog (l ++ (es ++ probes))) cs' (tcpCookieTags cookieKey) ∧
      RowsInvPlus mem laws config key cookieKey deviceMtu (written s back after) cs'
        (l ++ (es ++ probes)) ∧
      NotBeforeInv deviceMtu mem laws (written s back after) cs' (l ++ (es ++ probes)) ∧
      DueInv deviceMtu mem laws (written s back after) cs' (l ++ (es ++ probes)) ∧
      (∀ n, n ≠ slotRecordId at_ main → cs' n = cs n) ∧
      ProbeRecord laws (written s back after) main now after at_ cs cs' probes := by
  have first := slotUpdate_raise (laws := laws) (row1 := main) read
  have present := (slot_cases first slot at_ main).2 (Or.inl ⟨rfl, rfl⟩)
  have timer : TcpEffect.probing main = true → due → ∀ inc, (cs (slotRecordId at_ main)).getLast? = some inc →
      ProbeTimer main inc.agreed (entries inc.log) := fun probing reached inc last =>
    have ready := ready probing reached
    have waits := TcpLayerTopTimersTickRecordInputs.waitsAgree_of_rowsInvPlus reads rows present ready.four last
    (rows.recovery present last).probe_timer
      (TcpLayerTopTimersTickRecordInputs.rowMatchesInc_of_last rows.1 present ready.four last).2.2.2.window_probe_sync
      ready.four ready.notTw probing ((waits.window ready.notTw).trans probing)
  have unexpired : TcpEffect.probing main = true → due → Unexpired (cs (slotRecordId at_ main)) now := by
    intro probing reached
    have ready := ready probing reached
    have synchronized := synchronized_of_probing rows.1 present ready.four probing
    have four : HasFourTuple row.state := state ▸ ready.four
    rw [TcpLayerTopRowsInvPlusSteps.recordId_of_generation gen]
    exact unexpired_of_ahead
      (fun _ last => (TcpLayerTopTimersTickRecordInputs.rowMatchesInc_of_last oldRows.1 slot four last).2.2.2) four
      (state ▸ ready.notTw) (state ▸ fun received => synchronized (.inr received)) (ahead reached)
      (fun _ last => TcpLayerTopTimersTickRecordInputs.waitsAgree_of_rowsInvPlus oldReads oldRows slot four last) logged
  obtain ⟨probes, cs', rel', atNow', own', timed', reads', rows', notBefore', due', off, record⟩ :=
    probe_after_main read slot clock atNow (own_of_timerMade own) timed rel reads rows.1 notBefore dueInv step ready timer unexpired
  have second := slotUpdate_raise (laws := laws) (row1 := after) read
  have again := slotUpdate_again first second
  have present' := (slot_cases second slot at_ after).2 (Or.inl ⟨rfl, rfl⟩)
  have frame := TcpLayerTopTimersTickRelOut.tickFrame_of_slotUpdate again rfl rfl
  have records : RecordsInv deviceMtu laws (written s back after) cs' := by
    cases record with
    | none same kept _ =>
      subst same kept
      exact rows.2
    | early ready probing same kept _ =>
      subst same kept
      refine TcpLayerTopRowsInvPlusSteps.recordsInv_of_tickFrame rows.2 frame present present'
        off (fun old => old.of_kept fun _ _ records => rowRecords_persist_moved records
          (fun syn => absurd syn (synchronized_of_probing rows.1 present ready.four probing)) le_rfl
          (.inr (TcpEffect.probing_iff.mp probing).2.2.1)) (fun _ => .of_four ready.four)
    | owed pre inc ready probing same last kept _ =>
      subst same kept
      refine TcpLayerTopRowsInvPlusSteps.recordsInv_of_tickFrame rows.2 frame present present'
        off (fun old => ?_) (fun _ => .of_four ready.four)
      rw [TcpLayerTopRowsInvPlusSteps.recordId_of_generation (row := main) rfl]
      rw [last] at old
      have here : TcpLayerTopTimersTickReads.csAppend cs (slotRecordId at_ main) pre inc
          ((rowProbeEntries main now).map Ev.entry) (slotRecordId at_ main) =
          pre ++ [TcpLayerTopFrame.Inc.appendOwn inc ((rowProbeEntries main now).map Ev.entry)] := by
        simp [TcpLayerTopTimersTickReads.csAppend]
        rfl
      exact (congrArg (LastRecords deviceMtu (runsLaw laws) _) here).mpr
        (lastRecords_probed_of_rows rows.1 present last ready probing old)
    | closed same _ kept =>
      subst same
      exact TcpLayerTopRowsInvPlusSteps.recordsInv_of_tickFrame rows.2 frame present present'
        off (fun _ => .of_closed rfl) (fun _ => kept.ends _ present')
  have made : ∀ e ∈ es ++ probes, TimerMade (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) e := fun e member =>
    (List.mem_append.mp member).elim (own e)
      (record.timerMade (fun e member => own' e (List.mem_append_right _ member)) e)
  exact ⟨probes, cs', rel', atNow', made, timed', reads', ⟨rows', records⟩, notBefore', due', off,
    record⟩

#print axioms probe_after_main_plus

end TcpLayerTopRowsInvPlusPrepare
