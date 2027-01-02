import TcpLayer.Inv.TopInv.RowDefs.WindowProbeSync
import TcpLayer.Effect.Output.ProbingFinNotSent
import TcpLayer.Lemmas.Emit.Send.Ctx
import TcpLayer.Lemmas.Row.Recovery.Ack.AdvEnterSyncs
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.PersistDue
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Probing
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Tail
import TcpLayer.Lemmas.Timers.Row.Emit.Active.SentBeforeSnocSentIff
import TcpLayer.Lemmas.Timers.SentEmpty
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec

/-! # The probes of a closed window after a segment went

A probe is recorded (`WindowProbeSync.probed`). Any other segment without text, SYN and FIN leaves the probes as they
were. Text, a SYN or a FIN is in flight afterwards, and that ends them. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopEmitSendCtx
open TcpLayerTopTimersWaits (EmptySent IntoClosed WaitsFlat sent_empty)

set_option autoImplicit false

namespace TcpLayerTopEmitWindowProbes

/-- With something in flight after a send no probe is counted or owed. -/
private theorem sent_ends_probes {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row sent : conn.Conn B E} {built : output.Built} {now : U64}
    (run : output.Conn.sent iR iM eR eM row built now = ok sent)
    (flight : sent.incarnation.send.max ≠ sent.incarnation.send.una) : ¬ Probes sent := by
  apply TcpLayerTopTimersBurstSent.sent_walk_prefix iR iM eR eM now row sent built run
  intro _ _ _ _ _ _ self7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tailRun _
  have send := congrArg (·.incarnation.send) (TcpLayerTopTimersBurstSent.sent_tail_frame tailRun)
  obtain ⟨_, _, kept⟩ := TcpLayerTopTimersBurstSent.sent_tail_kept tailRun
  rw [TcpEffect.sentPersist_of_flight (send ▸ flight)] at kept
  rw [kept.frame]
  simp [Probes, TcpEffect.probesEnded]

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
  {out out' : Slice U8} {seg : Segment} {end1 : U64} {more : SendMore}

/-- `snd_sync` of the row after the send. -/
abbrev SendSync (row : conn.Conn Bf Rn) (a : Agreed) (p : List TcpProtoSpec.Event) : Prop :=
  row.send.iss.val < row.send.max.val →
    (sndState a p).iss = some (UInt32.ofNat row.send.iss.val) ∧ (sndState a p).una = UInt32.ofNat row.send.una.val ∧
      (sndState a p).nxt = UInt32.ofNat row.send.max.val ∧
      (sndState a p).synAcked = decide (row.send.iss.val < row.send.una.val)

private theorem reports_kept (log : List (Entry Msg)) (x : Tx) :
    reportsOn tcpEndpointConfig (log ++ [.sent x more]) = reportsOn tcpEndpointConfig log := by
  unfold reportsOn
  rw [settingsNow_append_noSettings log [.sent x more] fun e found => by rw [List.mem_singleton.mp found]; rfl]

/-- A segment without SYN and FIN leaves the window closed only where it was closed. -/
private theorem shut_before
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1)
    (send : row'.send = row.send) (syn : seg.isSyn = false)
    (after : SendSync row' inc.agreed (inc.proto ++ [.sent (emitTx s' row inc hd out' seg)]))
    (shut : Shut inc.agreed (entries inc.log ++ [.sent (emitTx s' row inc hd out' seg) more])) :
    Shut inc.agreed (entries inc.log) := by
  have log : proj (entries inc.log ++ [.sent (emitTx s' row inc hd out' seg) more]) =
      inc.proto ++ [.sent (emitTx s' row inc hd out' seg)] := SendStream.proj_append _ _
  rw [Shut, log, zeroWindowRegime, TcpLayerTopTimersRowEmitActive.adoptedZero_snoc_sent] at shut
  by_cases sent : row.send.iss.val < row.send.max.val
  · obtain ⟨iss, una, nxt, acked, -⟩ := C.hrm0.snd_sync C.hft sent
    rw [SendSync, send] at after
    obtain ⟨iss', una', nxt', acked'⟩ := after sent
    rw [earliestOutstanding, iss', una', nxt', acked'] at shut
    rw [Shut, zeroWindowRegime, earliestOutstanding, show proj (entries inc.log) = inc.proto from rfl, iss, una, nxt, acked]
    exact shut
  · have wf := (C.hRows.slot_wf at_ row C.hslot).connected C.hft
    have := wf.iss_le_una; have := wf.una_le_next; have := wf.next_le_max
    have none_ := (C.hrm0.unsent_syn_no_syns C.hft (by omega)).1
    rw [sndState_synAcked_false_of_ourSyns_nil _ _ ((ourSyns_snoc_sent_keep _ _ syn).trans none_)] at shut
    cases shut.1

/-- The clause of the closed window's probes after a send. `probe` and `past` say what the segment is
(`isWindowProbe_iff`, `keepAliveForm_iff_plan`). -/
theorem windowProbeSync_of_ctx
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1)
    (past : s'.built.plan.seq < row.send.una → row.send.iss.val < row.send.una.val)
    (probe : isWindowProbe inc.agreed (entries inc.log) seg = true ↔
      (s'.built.plan.seq < row.send.una ∧ s'.built.plan.text = 0#u64 ∧ s'.built.plan.flags &&& arrive.FIN = 0#u8) ∧
        TcpEffect.probing row = true)
    (span : end1.val - row.send.una.val ≤ 1073741826)
    (after : SendSync row' inc.agreed (inc.proto ++ [.sent (emitTx s' row inc hd out' seg)])) :
    WindowProbeSync row' inc.agreed (entries inc.log ++ [.sent (emitTx s' row inc hd out' seg) more]) := by
  by_cases timeWait : row.state = .TimeWait
  · refine .of_timeWait (C.hpost.state_eq.trans ?_)
    rw [show row.incarnation.state = .TimeWait from timeWait]
    split <;> rfl
  have old := C.hrm0.window_probe_sync
  have wf := (C.hRows.slot_wf at_ row C.hslot).connected C.hft
  have iss_una := wf.iss_le_una; have una_next := wf.una_le_next; have next_max := wf.next_le_max
  by_cases used : 0 < s'.built.plan.text.val ∨ (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8
  · have start := C.hplan.2.2.1 (runsLaw laws) C.ready.iss_una una_next next_max used
    have ends : end1.val ≠ s'.built.plan.seq.val := fun same => C.hcur.end_ne.mpr used (UScalar.eq_of_val_eq same)
    have end_val := C.hcur.end_val
    have max_val := C.hcur.max_val
    have una : row'.send.una = row.send.una := C.hcur.una
    have start : row.send.una.val ≤ s'.built.plan.seq.val := start
    have max_val : row'.send.max.val = max end1.val row.send.max.val := max_val
    have iss : row'.send.iss = row.send.iss := C.hcore.send_iss_eq
    have flight : row'.send.una.val < row'.send.max.val := by
      rw [una]
      omega
    have ended := sent_ends_probes C.hsent fun same => flight.ne (congrArg UScalar.val same).symm
    refine ⟨fun _ _ => ⟨(absurd · ended), fun counts => absurd (.inl counts) ended⟩,
      fun _ _ counts => absurd (.inl counts) ended, fun _ _ => ?_, fun four _ shut => ?_,
      fun _ _ next => absurd (.inr (by rw [next]; exact nofun)) ended⟩
    · exact (old.told C.hft timeWait).snoc (fun _ _ same => nomatch same)
        fun _ timeout => by simp [expiry_iff, Expiry] at timeout
    · obtain ⟨iss', una', nxt', -⟩ := after (by rw [iss]; rw [una] at flight; omega)
      have room := wf.send_room.1
      have differ := TcpLayerTopRowRecoveryAck.ofNat_ne_of_lt flight (by rw [una]; omega)
      have none_ := shut.2
      rw [SendStream.proj_append, earliestOutstanding] at none_
      simp [show proj [Entry.sent (emitTx s' row inc hd out' seg) more] = [.sent (emitTx s' row inc hd out' seg)] from rfl,
        show proj (entries inc.log) = inc.proto from rfl, iss', una', nxt', differ] at none_
  obtain ⟨text, flags⟩ := not_or.mp used
  have text : s'.built.plan.text = 0#u64 := UScalar.eq_of_val_eq (Nat.eq_zero_of_not_pos text)
  have flags := not_not.mp flags
  have noFin := TcpLayerTopTimersRowEmitResidual.and_fin_of_no_syn_fin flags
  obtain ⟨sent, send, -⟩ := sent_empty C.hsent text flags C.ready.plan_facts.seq_le_max
  have asks : TcpEffect.probing row' = TcpEffect.probing row :=
    TcpLayerTopTimersBurstSent.sent_probing C.hsent used C.ready.plan_facts.seq_le_max
  have quiet (none_ : isWindowProbe inc.agreed (entries inc.log) seg = false) (fields : probeFields row' = probeFields row)
      (advised : row'.retrans.r1_advised = row.retrans.r1_advised) :
      WindowProbeSync row' inc.agreed (entries inc.log ++ [.sent (emitTx s' row inc hd out' seg) more]) :=
    old.quiet none_ (shut_before C send (by simp [Segment.isSyn, C.hsyn, TcpLayerTopTimersRowEmitResidual.syn_bit_of_no_syn_fin flags]) after) (fun _ on => reports_kept (more := more) _ _ ▸ on)
      (fun _ _ => ⟨C.hft, timeWait⟩) (fun _ on => asks.trans on) fields advised.symm.trans
  cases sent with
  | probe waits closed retrans =>
    have on := TcpEffect.probing_iff_waits.mpr ⟨closed.1, waits.2, past closed.2, waits.1⟩
    refine old.probed (now := s'.clock) (probe.mpr ⟨⟨closed.2, text, noFin⟩, on⟩) rfl
      (fun far => C.hclock_far.ne (congrArg UScalar.val far)) (asks.trans on) (reports_kept _ _) (fun none_ => ?_) ?_
      (congrArg (fun r => (r.probe_ms, r.probe_since, r.retransmissions, r.first_handoff, r.probe_owed)) retrans)
      (congrArg (·.r1_advised = true) retrans).mp
    · exact (TcpLayerTopTimersBurstSent.sentProbeMs_pos C.ready.rto_ge fun cap is =>
        wf.rto_max.trans (wf.config_valid.2.2.2 cap is).1).ne' (congrArg UScalar.val none_)
    · refine C.hpost.state_eq.trans (ite_eq_right ?_)
      simp [flags]
  | kept _ other retrans =>
    have none_ : isWindowProbe inc.agreed (entries inc.log) seg = false := Bool.eq_false_iff.mpr fun went =>
      have ⟨is, on⟩ := probe.mp went
      other ⟨(TcpEffect.probing_iff_waits.mp on).1, is.1⟩
    have syn := TcpLayerTopTimersRowEmitResidual.syn_bit_of_no_syn_fin flags
    refine WindowProbeSync.goes_next (before := row) ?_ ⟨_, _, List.mem_append_right _ (.head _), C.hsyn.trans syn, C.hno_rst⟩
      ?_ asks (by simp only [probeFields, conn.Conn.retrans, retrans]) (congrArg (·.r1_advised) retrans)
    · exact old.quiet none_ (shut_before C send (by simp [Segment.isSyn, C.hsyn, syn]) after)
        (fun _ on => (reports_kept _ _).symm.trans on) (fun four up => ⟨four, up⟩) fun _ on => on
    · refine C.hpost.state_eq.trans (ite_eq_right ?_)
      simp [flags]
  | over rests _ retrans =>
    have still : TcpEffect.probing row ≠ true := fun on =>
      have ⟨_, flat, _, waits⟩ := TcpEffect.probing_iff_waits.mp on
      rests ⟨waits, flat⟩
    have ⟨ms, owed⟩ := no_probe (still ∘ (old.asks C.hft timeWait).probing)
    refine quiet (Bool.eq_false_iff.mpr fun went => still (probe.mp went).2) ?_ (congrArg (·.r1_advised) retrans)
    simp only [probeFields, conn.Conn.retrans, retrans, TcpEffect.probesEnded, owed,
      show row.incarnation.retrans.probe_ms = 0#u64 from ms]

end TcpLayerTopEmitWindowProbes
