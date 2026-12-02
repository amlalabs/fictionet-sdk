import TcpLayerTopRowEmitRecordsRecoveryOrigin
import TcpLayerTopRowEmitRecordsRecoveryC
import TcpLayerTopRowEmitRecordsFastGate
import TcpLayerTopStreamGoBack
set_option warningAsError false -- HOLES: remove when this file has no sorry

/-! # TcpLayerTopRowEmitRecordsRecovery: `RowRecovery` of the changed row across a row emit

Every clause of `RowRecovery` after `Layer.emit`, from the old row's clauses and the facts of the
emit (`EmitRecCtx`): the `emit_*` theorems of `RecoveryA`, `RecoveryB`, `RecoveryB2`,
`RecoveryC` and `RecoveryOrigin`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Inc.appendOwn)
open TcpLayerTopRowRecovery (RowRecovery)
set_option autoImplicit false

namespace TcpLayerTopRowEmitRecords

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {tx : Tx} {more : SendMore} {end1 : U64}

/-- `RowRecovery.rxt_high` across the emit. -/
theorem emit_rxt_high (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc) :
    TcpLayerTopRowRecovery.RxtHigh row' (Inc.appendOwn inc [.entry (.sent tx more)]) := by
  sorry

/-- `RowRecovery.lost_owed` across the emit. -/
theorem emit_lost_owed (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc) : TcpLayerTopRowRecovery.LostFast row' := by
  intro _ lt l
  change row'.incarnation.resend = .Lost at l
  have hcur := C.hcur
  obtain ⟨hres, hcase⟩ := hcur.resend_kept (by rw [l]; intro c; cases c)
  change row'.incarnation.congestion.recovery = .Fast
  rw [hcur.recovery]
  have l0 : row.incarnation.resend = .Lost := by rw [← hres, l]
  refine h.lost_owed C.hfour ?_ l0
  have una := congrArg UScalar.val hcur.una
  have mx := hcur.max_val
  have ev := hcur.end_val
  have seqLe : s'.built.plan.seq.val ≤ row.incarnation.send.max.val := C.ready.plan_facts.seq_le_max
  change row'.incarnation.send.una.val < row'.incarnation.send.max.val at lt
  change row.incarnation.send.una.val < row.incarnation.send.max.val
  rcases hcase with ⟨hfl, ht⟩ | ⟨-, -, hlt, ht⟩
  · -- an empty ACK occupies nothing: SND.MAX kept
    rw [hfl, ht] at ev
    have z : end1.val = s'.built.plan.seq.val := by
      rw [ev]; unfold arrive.ACK arrive.SYN arrive.FIN; simp
    omega
  · -- a lost segment resent: from at or past SND.UNA, below SND.MAX
    have tpos : 0 < s'.built.plan.text.val := by
      rcases Nat.eq_zero_or_pos s'.built.plan.text.val with z | p
      · exact absurd (UScalar.eq_of_val_eq (by rw [z]; rfl)) ht
      · exact p
    have := (C.hspan tpos).1
    omega

/-- **`RowRecovery` across the emit.** -/
theorem emit_recovery (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc) :
    RowRecovery row' (Inc.appendOwn inc [.entry (.sent tx more)]) where
  newreno_sync := emit_newreno_sync C h
  limited_sync := emit_limited_sync C h
  retrans_origin_sync := emit_retrans_origin_sync C h
  rto_sync := emit_rto_sync C h
  handoff_sync := emit_handoff_sync C h
  syn_resent_timeout := emit_syn_resent_timeout C h
  karn_unsampled := emit_karn_unsampled C h
  rto_est_sync := emit_rto_est_sync C h
  last_send_sync := emit_last_send_sync C h
  deferred_origin := emit_deferred_origin C h
  una_since_far := emit_una_since_far C h
  flight_cover := emit_flight_cover C h
  resent_sync := emit_resent_sync C h
  fast_gate := emit_fast_gate C h
  go_back := TcpLayerTopStreamGoBack.emit_go_back C h
  go_back_pending := TcpLayerTopStreamGoBack.emit_go_back_pending C h
  dup_idle := emit_dup_idle C h
  rxt_high := emit_rxt_high C h
  lost_owed := emit_lost_owed C h

#print axioms emit_recovery

end TcpLayerTopRowEmitRecords
