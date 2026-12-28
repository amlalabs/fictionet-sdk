import TcpLayer.Inv.TopInv.SynAckHeldReads
import TcpLayer.Lemmas.Stream.ResendGate
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.PlanNewTxFacts

/-! # A held SYN,ACK retry is never the prepared row (`SynAckHeld.not_prepared`)

A row that holds its SYN,ACK retry (`TcpLayerTopInv.SynAckHeld`) has SND.NXT = ISS in
SYN-RECEIVED, so the only segment the planner makes for it is the SYN,ACK at ISS
(`plan_unsent_syn`). That segment starts below SND.MAX and is not the exempt first SYN,ACK
(the mark is `Gone`), so `prepare` selects it only when the R1/R2 gate lets it go
(`ResendGate`), and the gate is closed (`R2Blocked`). The other prepared plan, the owed
acknowledgment alone after a denial, needs `ack_owed`, which a held row does not have.
So the row that `emit` sends from is not held: the send step proves
`DueInv.owed_conn_replies` from the ready alternative alone. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopStreamResendGate (R2Blocked ResendGate)
open TcpLayerTopTimersBurstHost (PreparedRowReady)
set_option autoImplicit false

namespace TcpLayerTopStreamHeld

/-- A plan with SYN occupies sequence space. -/
theorem syn_occupies {flags : U8} (syn : flags.val.testBit 1 = true) :
    (flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8 := by
  intro zero
  have value := congrArg UScalar.val zero
  rw [UScalar.val_and, UScalar.val_or] at value
  have synValue : arrive.SYN.val = 2 := arrive.SYN_val
  have finValue : arrive.FIN.val = 1 := arrive.FIN_val
  rw [synValue, finValue] at value
  have bit := congrArg (fun n => Nat.testBit n 1) value
  simp only [Nat.testBit_and, syn] at bit
  revert bit; decide

/-- The prepared row is not a held SYN,ACK retry. -/
theorem not_prepared {Bf Rn : Type}
    {iR : core.convert.AsRef Bf (Slice U8)} {iM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {row : conn.Conn Bf Rn} {inc : Inc Msg} {clock : U64} {built : output.Built} {len : Usize}
    (ready : PreparedRowReady iR iM eR eM row built len)
    (gate : ResendGate row clock built.plan) : ¬ SynAckHeld row inc clock := by
  intro held
  obtain ⟨-, state, -, next, sent, first, ack, blocked, -⟩ := held
  change row.incarnation.state = .SynReceived at state
  change row.incarnation.ack_owed = false at ack
  change row.incarnation.send.next = row.incarnation.send.iss at next
  change row.incarnation.send.iss.val < row.incarnation.send.max.val at sent
  change row.incarnation.send_cold.first_syn_ack = .Gone at first
  rcases ready.planner_source with ⟨source, same, -, planned⟩ | ⟨-, -, -, ackOwed, -⟩
  · have send : source.incarnation.send = row.incarnation.send := by rw [← same]
    have sourceState : source.incarnation.state = row.incarnation.state := by rw [← same]
    obtain ⟨syn, seq⟩ := TcpLayerTopTimersBurstSent.plan_unsent_syn iR iM eR eM source built.plan
      planned (by rw [send]; exact next)
      (by rw [sourceState]; intro closing; rw [state] at closing; cases closing)
    refine gate ?_ (.inr (.inl (syn_occupies syn))) ?_ blocked
    · rw [seq, send]
      exact sent
    · intro exempt
      have owed := exempt.1
      rw [first] at owed
      cases owed
  · rw [ack] at ackOwed
    cases ackOwed

end TcpLayerTopStreamHeld
