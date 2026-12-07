import FictionetLayerTcp.Groups.conn_ChallengeLimit_Insts_CoreCmpPartialEqChallengeLimit_eq

open Aeneas Aeneas.Std Result

namespace fictionet_layer_tcp

/-- Equality compares when the challenge window started and how many acknowledgements it used. -/
theorem conn.ChallengeLimit.eq_eq (left right : conn.ChallengeLimit) :
    conn.ChallengeLimit.Insts.CoreCmpPartialEqChallengeLimit.eq left right = (do
      if left.window_ms = right.window_ms then ok (left.count = right.count) else ok false) := by
  unfold conn.ChallengeLimit.Insts.CoreCmpPartialEqChallengeLimit.eq
  rfl

end fictionet_layer_tcp
