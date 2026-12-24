import TcpLayer.Effect.Arrive.RetryPassiveSyn
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Advice.Advised

/-! # The row the passive SYN retry leaves

`rewoundRow row eff`: the answered row (`owing`: output owed, the pace clock restarted) with
SND.NXT back at the ISS. The native retry (`TcpEffect.passiveSynRetryRow`) leaves it below R1,
and leaves it with its negative advice owed once R1 is reached (RFC 9293 section 3.8.3 (b)).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopDataGeneralClassify (owing)

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynRecvArmOtherRetry

variable {Bf Rn : Type}

/-- The answered row with SND.NXT back at the ISS and its idle timer armed again. -/
def rewoundRow (row : conn.Conn Bf Rn) (eff : U64) : conn.Conn Bf Rn :=
  TcpEffect.rearmed
    { owing { row with now := eff } row.ack_owed true row.challenge row.ecn.ece_owed row.cold_mask eff with
      incarnation.send.next := row.send.iss }

/-- Below R1 the retry leaves the rewound row. -/
theorem passiveSynRetryRow_of_below {row : conn.Conn Bf Rn} {eff : U64}
    (below : ¬ row.incarnation.retrans.retransmissions >= conn.R1_RETRANSMISSIONS) :
    TcpEffect.passiveSynRetryRow { row with now := eff } = rewoundRow row eff := by
  unfold TcpEffect.passiveSynRetryRow
  split
  · rename_i reached
    exact absurd reached below
  · rfl

/-- Past R1 the retry leaves the rewound row with its negative advice owed. -/
theorem passiveSynRetryRow_of_reached {row : conn.Conn Bf Rn} {eff : U64}
    (reached : row.incarnation.retrans.retransmissions >= conn.R1_RETRANSMISSIONS) :
    TcpEffect.passiveSynRetryRow { row with now := eff } =
      TcpLayerTopAdviceEntry.advised (rewoundRow row eff) := by
  unfold TcpEffect.passiveSynRetryRow
  split
  · rfl
  · rename_i below
    exact absurd reached below

end TcpLayerTopHandshakeSynRecvArmOtherRetry
