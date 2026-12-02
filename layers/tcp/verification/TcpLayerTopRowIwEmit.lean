import TcpLayerTopRowEmitRecordsCtx

/-! # `CwndFloor` across a row emit (`TcpLayerTopRowIwEmit`)

`Conn::sent` keeps the congestion state, SND.UNA and the ISS; it moves the persist probe
position only for a one-octet probe at SND.UNA with nothing outstanding into a zero window
(`sent_zwp`, `ProbeAtSent`). Such a probe has text, so our SYN is acknowledged (no text goes
while it is not), and with nothing outstanding the row is not in fast recovery (`newreno_sync`
with `fast_una_le`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Inc.appendOwn)
set_option autoImplicit false

namespace TcpLayerTopRowEmitRecords

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {tx : Tx} {more : SendMore} {end1 : U64}

/-- **`CwndFloor` across the emit.** -/
theorem emit_cwnd_floor (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : TcpLayerTopRowReads.RowReads row inc) : TcpLayerTopRowReads.CwndFloor row' := by
  intro _
  have hft : HasFourTuple row.state := C.hfour
  have hrec : TcpLayerTopRowRecovery.RowRecovery row inc :=
    ((C.hRowsP.2 at_ row C.hslot).last inc (by rw [C.hcs_nm]; simp)).1
  have hcong : row'.incarnation.congestion = row.incarnation.congestion := C.hpost.congestion_eq
  have huna : row'.incarnation.send.una = row.incarnation.send.una := C.hcore.send_una_eq
  have hiss : row'.incarnation.send.iss = row.incarnation.send.iss := C.hcore.send_iss_eq
  obtain ⟨f1, f2, f3⟩ := h.cwnd_floor hft
  have hwf := (C.hRowsP.1.slot_wf at_ row C.hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  obtain ⟨_, hiss_una, _, _, _⟩ := hwf
  have hiu : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val := hiss_una
  change row'.incarnation.congestion.mss.val ≤ row'.incarnation.congestion.ssthresh.val ∧
    (row'.incarnation.congestion.recovery ≠ .Fast ∨
        row'.incarnation.retrans.probe_at = row'.incarnation.send.una →
      row'.incarnation.congestion.mss.val ≤ row'.incarnation.congestion.cwnd.val) ∧
    (row'.incarnation.retrans.probe_at = seq.FAR ∨
      row'.incarnation.send.iss.val < row'.incarnation.send.una.val ∧
        row'.incarnation.retrans.probe_at.val ≤ row'.incarnation.send.una.val)
  rw [hcong, huna, hiss]
  rcases C.hpost.probe_at_sent with keep | ⟨_, _, hpm, hseq, htext, _, hpa⟩
  · rw [keep]
    exact ⟨f1, f2, f3⟩
  · -- a probe with text: our SYN is acknowledged
    have hsynAcked : row.incarnation.send.iss.val < row.incarnation.send.una.val := by
      rcases Nat.lt_or_ge row.incarnation.send.iss.val row.incarnation.send.una.val with lt | ge
      · exact lt
      · exfalso
        have hu : row.send.una = row.send.iss :=
          UScalar.eq_of_val_eq (by change row.incarnation.send.una.val = _; omega)
        have hflags : TcpLayerTopTimersRowEmitResidual.PlanFlagFacts row s'.built.plan := C.hplan.1
        have text0 : row.send_buffer.len = 0#usize → s'.built.plan.text = 0#u64 := by
          intro hl
          apply UScalar.eq_of_val_eq
          by_contra hne
          have h0 : (0#u64 : U64).val = 0 := rfl
          have hpos : 0 < s'.built.plan.text.val := by omega
          obtain ⟨_, h2, _⟩ := C.hspan hpos
          have : row.send_buffer.len.val = 0 := by rw [hl]; rfl
          omega
        have hz : s'.built.plan.text = 0#u64 := by
          rcases (C.hRowsP.1.syn_una_iss_sync at_ row C.hslot hft).2 hu with e | e | e | e
          · exact (hflags.synSent_only e).1
          · exact hflags.synRecv_no_text e
          · exact text0 (C.hrm0.syn_unacked_no_text hft hu e)
          · exact text0 (h.closing_no_text e hu)
        rw [htext] at hz
        cases hz
    -- nothing outstanding: not in fast recovery
    have notFast : row.incarnation.congestion.recovery ≠ .Fast := by
      intro hf
      have hle := h.fast_una_le hft hf
      have hum : row.incarnation.send.una = row.incarnation.send.max := hpm.symm
      have humv := congrArg UScalar.val hum
      have hissMax : row.send.iss.val < row.send.max.val := by
        change row.incarnation.send.iss.val < row.incarnation.send.max.val; omega
      obtain ⟨some_, none_⟩ := hrec.newreno_sync hft hissMax
      change row.incarnation.send.una.val ≤ row.incarnation.congestion.recover.val at hle
      cases he : newRenoRecoveryEnd inc.agreed (entries inc.log) with
      | none =>
        have := none_ he
        change row.incarnation.congestion.recover.val + 1 < row.incarnation.send.una.val at this
        omega
      | some e =>
        obtain ⟨_, _, hmax⟩ := some_ e he
        change row.incarnation.congestion.recover.val + 1 ≤ row.incarnation.send.max.val ∨
          (row.incarnation.send.una.val = row.incarnation.send.max.val ∧
            row.incarnation.congestion.recover.val = row.incarnation.send.una.val ∧
            row.incarnation.congestion.recovery ≠ .Fast) at hmax
        rcases hmax with lt | ⟨_, _, nf⟩
        · omega
        · exact nf hf
    refine ⟨f1, fun _ => f2 (Or.inl notFast), Or.inr ⟨hsynAcked, ?_⟩⟩
    rw [hpa, hpm]

end TcpLayerTopRowEmitRecords

#print axioms TcpLayerTopRowEmitRecords.emit_cwnd_floor
