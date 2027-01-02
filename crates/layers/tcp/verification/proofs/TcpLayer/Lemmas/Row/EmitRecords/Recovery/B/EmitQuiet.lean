import TcpLayer.Lemmas.Row.EmitRecords.Ctx.EmitRecCtx
import TcpLayer.Lemmas.Timers.SentEmpty

/-! # A row emit that leaves nothing outstanding

It sent no text, SYN or FIN (`emit_quiet`). Either it is a probe of a closed window, which ends a first handoff that
waits, or it keeps the retry record but for the wait and the debt of the probes (`emit_quiet_retrans`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersRowEmit (rowSendMore)

set_option autoImplicit false

namespace TcpLayerTopRowEmitRecords

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {tx : Tx} {more : SendMore} {end1 : U64}

/-- A row emit that leaves nothing outstanding sent no text, SYN or FIN, at SND.UNA = SND.MAX. -/
theorem emit_quiet (C : EmitRecCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : row'.send.una = row'.send.max) :
    row.send.una = row.send.max ∧ s'.built.plan.text = 0#u64 ∧
      (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8 ∧ end1 = s'.built.plan.seq ∧
      row'.send.max = row.send.max := by
  have hu : row'.incarnation.send.una = row.incarnation.send.una := C.hcur.una
  have hm := C.hcur.max_val
  have hv : row'.incarnation.send.una.val = row'.incarnation.send.max.val := congrArg (·.val) h
  have una_max : row.incarnation.send.una.val ≤ row.incarnation.send.max.val := C.ready.una_max
  have seq_le : s'.built.plan.seq.val ≤ row.incarnation.send.max.val := C.ready.plan_facts.seq_le_max
  have nocc : ¬ (0 < s'.built.plan.text.val ∨
      (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) := by
    intro occ
    have hne := C.hcur.end_ne.mpr occ
    have hend := C.hcur.end_val
    have hge : s'.built.plan.seq.val ≤ end1.val := by
      rw [hend]; split <;> split <;> omega
    have hne' : end1.val ≠ s'.built.plan.seq.val := fun e => hne (UScalar.eq_of_val_eq e)
    have una_next := ((C.hRowsP.1.slot_wf at_ row C.hslot).connected C.hfour).una_le_next
    have next_max := ((C.hRowsP.1.slot_wf at_ row C.hslot).connected C.hfour).next_le_max
    have hseq := C.hplan.2.2.1 (runsLaw laws) C.ready.iss_una una_next next_max occ
    rw [hu] at hv
    omega
  have hend1 : end1 = s'.built.plan.seq := by
    by_contra hne; exact nocc (C.hcur.end_ne.mp hne)
  have hmax' : row'.incarnation.send.max.val = row.incarnation.send.max.val := by
    rw [hm, hend1]; omega
  refine ⟨?_, ?_, ?_, hend1, UScalar.eq_of_val_eq hmax'⟩
  · apply UScalar.eq_of_val_eq
    change row.incarnation.send.una.val = row.incarnation.send.max.val
    rw [hu] at hv; omega
  · apply UScalar.eq_of_val_eq
    have z : (0#u64 : U64).val = 0 := rfl
    rw [z]; omega
  · by_contra hf; exact nocc (Or.inr hf)

/-- The retry record and the retransmission timer after such an emit. The first probe of a closed window stops the timer
unless the ECN hold is on. -/
theorem emit_quiet_retrans (C : EmitRecCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : row'.send.una = row'.send.max) :
    (isWindowProbe inc.agreed (entries inc.log) tx.seg = true ∧ row'.retrans.first_handoff = .None ∧
      row'.timers.retransmit =
        if row.retrans.probe_ms = 0#u64 ∧ row.ecn.timer_hold = false then seq.FAR else row.timers.retransmit) ∨
    (isWindowProbe inc.agreed (entries inc.log) tx.seg = false ∧
      row'.retrans = { row.retrans with probe_ms := row'.retrans.probe_ms, probe_owed := row'.retrans.probe_owed } ∧
      row'.timers.retransmit = row.timers.retransmit) := by
  obtain ⟨idle, text, flags, -⟩ := emit_quiet C h
  have noFin := TcpLayerTopTimersRowEmitResidual.and_fin_of_no_syn_fin flags
  have probe := C.hbase.window_probe
  rw [show seg = tx.seg by rw [C.htx]] at probe
  obtain ⟨sent, -⟩ := TcpLayerTopTimersWaits.sent_empty C.hsent text flags C.ready.plan_facts.seq_le_max
  cases sent with
  | probe waits closed retrans _ timer =>
    have open_ := (C.ready.plan_facts.asks (Nat.lt_of_lt_of_le closed.2
      ((C.hRowsP.1.slot_wf at_ row C.hslot).connected C.hfour).una_le_next) closed.2 text noFin).2
    have asks := C.hrm0.window_probe_sync.asks C.hfour open_
    have ended : row'.retrans.first_handoff = if row.retrans.probe_ms = 0#u64 then .None else row.retrans.first_handoff :=
      congrArg (·.first_handoff) retrans
    refine .inl ⟨probe.mpr ⟨⟨closed.2, text, noFin⟩, closed.1, waits.1⟩, ?_, timer.trans ?_⟩
    · rw [ended]
      split
      · rfl
      · next probed => exact asks.handoff probed
    · unfold TcpEffect.sentProbeTimers
      simp only [Bool.not_eq_true, conn.Conn.retrans, conn.Conn.ecn, conn.Conn.timers]
      split <;> rfl
  | kept _ other retrans _ timer =>
    refine .inr ⟨Bool.eq_false_iff.mpr fun went => ?_, ?_, timer⟩
    · obtain ⟨⟨below, -⟩, shut, -⟩ := probe.mp went
      exact other ⟨shut, below⟩
    · rw [show row'.retrans = (TcpEffect.probeNext row).retrans from retrans]
  | over rests _ retrans timer =>
    refine .inr ⟨Bool.eq_false_iff.mpr fun went => rests ⟨(probe.mp went).2.2, idle.symm⟩, ?_, timer⟩
    rw [show row'.retrans = (TcpEffect.probesEnded row).retrans from retrans]
    rfl

end TcpLayerTopRowEmitRecords
