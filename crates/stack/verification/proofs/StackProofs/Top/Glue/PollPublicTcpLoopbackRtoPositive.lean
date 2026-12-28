import TcpLayer.Lemmas.Data.General.Go.Host.Rto.AdvancingAckSentBefore
import TcpLayer.Effect.Conn.RtoMs

/-! # The retransmission timeout stays positive over an ACK, whatever the configuration -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopCloseArriveAckSpec

set_option autoImplicit false

namespace StackGlue.Poll

theorem loopback_rto_positive_of_ack_observation {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {before after : conn.Conn B E} {stamps : Option (U32 × U32)} {una ack : U64}
    {valid : (RttProofs.config before.incarnation.rtt_config).Valid}
    (observation : AckRttObservation iR iM eR eM before stamps una ack after.incarnation.rtt valid)
    (clock : before.now.val < seq.FAR.val)
    (positive : 0#u64 < TcpEffect.rtoMs before) : 0#u64 < TcpEffect.rtoMs after := by
  change 0 < (TcpEffect.rtoMs before).val at positive
  change 0 < (TcpEffect.rtoMs after).val
  rw [TcpEffect.rtoMs_val] at positive ⊢
  have first : 0 < before.incarnation.rtt.rto.val := (Nat.lt_min.mp positive).1
  refine Nat.lt_min.mpr ⟨?_, (Nat.lt_min.mp positive).2⟩
  obtain ⟨tv, native, _⟩ := TcpLayerTopCloseSpec.tx_tsval_spec iR iM eR eM before
  have sample := observation clock tv native
  cases chosen : ackRttSample eR eM before stamps una ack tv with
  | none =>
    simp only [chosen] at sample
    rw [sample]
    exact first
  | some observed =>
    simp only [chosen] at sample
    have timeout := congrArg (fun state : RttSpec.FiniteTcp.State => state.rto) sample
    by_cases eligible : (RttProofs.sample observed).Eligible
    · simp only [RttSpec.FiniteTcp.observe, eligible, ↓reduceIte, RttSpec.FiniteTcp.measure,
        RttSpec.Precision.timeout] at timeout
      obtain ⟨_, floor, _, caps⟩ := valid
      have limit : 0 < RttSpec.clockLimit := by unfold RttSpec.clockLimit; decide
      change after.incarnation.rtt.rto.val = _ at timeout
      rw [timeout]
      cases cap : (RttProofs.config before.incarnation.rtt_config).maximum with
      | none => simp only; omega
      | some most =>
        have := (caps most cap).1
        simp only
        omega
    · simp only [RttSpec.FiniteTcp.observe, eligible, ↓reduceIte] at timeout
      change after.incarnation.rtt.rto.val = before.incarnation.rtt.rto.val at timeout
      rw [timeout]
      exact first

#print axioms loopback_rto_positive_of_ack_observation

end StackGlue.Poll
