import TcpLayerTopEmitSendHeader

/-! # Row emit: the non-SYN clause of `SendRules`

For a segment a row emits without SYN and without RST (`SendRules`, the `f.syn = false` clause):
the connection is synchronized, the ACK bit is set, SEG.SEQ is at most SND.NXT, a pure ACK at
SND.NXT, and SEG.ACK is RCV.NXT (RFC 9293 sections 3.4, 3.10.7). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersRowEmitResidual (PlanFlagFacts)

namespace TcpLayerTopEmitSendNonSyn

variable {Bf Rn : Type}
  {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
  {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
  {pl : output.Plan} {seg : Segment}

/-- A non-SYN segment never comes from SYN-SENT: a SYN-SENT plan is the SYN (`synSent_only`),
and the segment's SYN bit is the plan's (`hsyn`). -/
theorem not_synSent_of_nonSyn (hff : PlanFlagFacts row pl)
    (hsyn : seg.header.flags.syn = pl.flags.val.testBit 1)
    (hsyn_f : seg.header.flags.syn = false) : row.state ≠ .SynSent := by
  intro h
  have h1 := (hff.synSent_only h).2.2
  rw [← hsyn, hsyn_f] at h1
  cases h1

/-- The non-SYN segment's connection is synchronized after the log (`synced`): the phase of the
pre-emit log is the row's (`RowMatchesInc.phase_eq`), which is `SYN-RECEIVED` or `synchronized`
for a row with a four-tuple that is not in SYN-SENT. -/
theorem synced_clause (hft : HasFourTuple row.state)
    (hrm0 : RowMatchesInc lwB lwE l nm row inc) (hnotS : row.state ≠ .SynSent) :
    synced inc.agreed inc.proto = true := by
  have hph := hrm0.phase_eq
  have key : rowPhase row = .synReceived ∨ rowPhase row = .synchronized := by
    unfold rowPhase
    cases hst : row.state <;> simp_all [HasFourTuple]
  unfold synced
  rw [hph]
  rcases key with k | k <;> rw [k]

/-- The non-SYN segment carries ACK (`ack_unless_syn`, and the ACK bit is the plan's bit 4). -/
theorem ack_clause (hff : PlanFlagFacts row pl)
    (hsyn : seg.header.flags.syn = pl.flags.val.testBit 1)
    (hack : seg.header.flags.ack = pl.flags.val.testBit 4)
    (hsyn_f : seg.header.flags.syn = false) : seg.header.flags.ack = true := by
  have h1 : pl.flags.val.testBit 1 = false := hsyn.symm.trans hsyn_f
  rw [hack]
  exact hff.ack_unless_syn h1

/-- SEG.ACK is RCV.NXT once ACK is set, so it is the receive state's next (`RcvNxtOk`). -/
theorem rcvNxt_clause (hft : HasFourTuple row.state)
    (hrm0 : RowMatchesInc lwB lwE l nm row inc) (hnotS : row.state ≠ .SynSent)
    (hack_ack : seg.header.flags.ack = true →
      seg.header.ack = UInt32.ofNat row.incarnation.recv.next.val)
    (hfl : seg.header.flags.ack = true) :
    RcvNxtOk inc.agreed inc.proto seg.header.ack := by
  obtain ⟨rs, hrs, hnext, -⟩ := hrm0.rcv_sync hft hnotS
  unfold RcvNxtOk
  rw [hrs]
  exact (hack_ack hfl).trans hnext.symm

/-- **The non-SYN clause of `SendRules`** (`f.syn = false → f.rst = false → …`).
The premises are those of `rowEmitStepResidual_of_minimal` (TcpLayerTopTimersRowEmitResidualAssembly):
`hft` is `ready.live` (HasFourTuple), `hrm0` is `RowMatchesInc`, `hff` is `PlanFlagFacts` from
`prepare_row_plan_facts`, `hsyn`/`hack`/`hseq` are the wire facts of `write_wire_facts`/`hencs`,
`hack_ack` is the ACK field of the assembly (`hack`), and `hsyn_f`/`hno_rst` are the clause's
hypotheses. The SEG.SEQ ≤ SND.NXT conjunct and the keep-alive conjunct are not yet proved (both
`sorry`): they need the planner fact that every planned segment starts at or below SND.NXT, which
no premise above gives. -/
theorem nonSyn_clause (hft : HasFourTuple row.state)
    (hrm0 : RowMatchesInc lwB lwE l nm row inc) (hff : PlanFlagFacts row pl)
    (hsyn : seg.header.flags.syn = pl.flags.val.testBit 1)
    (hack : seg.header.flags.ack = pl.flags.val.testBit 4)
    (hack_ack : seg.header.flags.ack = true →
      seg.header.ack = UInt32.ofNat row.incarnation.recv.next.val)
    (hsyn_f : seg.header.flags.syn = false) (hno_rst : seg.header.flags.rst = false) :
    synced inc.agreed inc.proto = true ∧ seg.header.flags.ack = true ∧
      le32 seg.header.seq (sndState inc.agreed inc.proto).nxt = true ∧
      (seg.segLen = 0 → keepAliveForm (sndState inc.agreed inc.proto) seg = false →
        seg.header.seq = (sndState inc.agreed inc.proto).nxt) ∧
      RcvNxtOk inc.agreed inc.proto seg.header.ack := by
  have hnotS := not_synSent_of_nonSyn hff hsyn hsyn_f
  have hfl := ack_clause hff hsyn hack hsyn_f
  refine ⟨synced_clause hft hrm0 hnotS, hfl, ?_, ?_, rcvNxt_clause hft hrm0 hnotS hack_ack hfl⟩
  · sorry
  · sorry

end TcpLayerTopEmitSendNonSyn
