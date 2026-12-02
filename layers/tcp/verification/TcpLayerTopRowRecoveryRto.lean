import TcpLayerTopRowRecovery
import TcpLayerTopRowRecoveryRound
import TcpLayerTopTimersTickRtoShape

/-! # `RowRecovery` after a retransmission timeout (`RowRecovery.of_rto`)

Every retransmission timeout with data outstanding builds the new row's `RowRecovery` here,
from the old record and the backoff's host fields (`BackoffHostFields`). A new field that the
backoff fixes (for example from what `BackoffHostFields` says about the new row) is proved once,
in this theorem.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopRowRecovery

/-- A retransmission timeout ends every open recovery round. -/
theorem specRound_of_rto {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {t : Nat} {es : List (Entry Msg)}
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ .timerExpired t :: es)
    (quiet : ∀ e ∈ es, Quiet e) : SpecRound row inc' := by
  intro _ _ episode _
  have noEpisode := lossEpisode_fst_snoc_timer inc.agreed (entries inc.log) t
  have tail := append_quiet_of_snoc (lossEpisode inc.agreed)
    (lossEpisode_snoc_quiet inc.agreed) (entries inc.log ++ [.timerExpired t]) es quiet
  have history : entries inc'.log = (entries inc.log ++ [.timerExpired t]) ++ es := by
    rw [log]
    simp
  rw [agreed, history, tail, noEpisode] at episode
  cases episode

/-- **A retransmission timeout with data outstanding**, as `RowRecovery.backoff`, with the
resend owed after the backoff read from `BackoffHostFields` (`resend_none`: no `Lost` resend). -/
theorem RowRecovery.of_rto {Bf Rn : Type} {row0 row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {t : Nat} {now : U64} {es : List (Entry Msg)} (h : RowRecovery row inc)
    (fields : TcpLayerTopTimersTickRtoShape.BackoffHostFields row0 row' now)
    (four' : HasFourTuple row'.state → HasFourTuple row.state)
    (hout : earliestOutstanding inc.agreed inc.proto = some (UInt32.ofNat row.send.una.val))
    (hnxt : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat row.send.max.val)
    (iss : row'.send.iss = row.send.iss)
    (una : row'.send.una = row.send.una) (smax : row'.send.max = row.send.max)
    (flightLe : row.send.max.val - row.send.una.val ≤ 1073741826)
    (recover : row'.congestion.recover.val + 1 = row.send.max.val)
    (since : row'.retrans.retry_since = row.retrans.retry_since)
    (count : row'.retrans.retransmissions.val =
      min (retransmissionTimeouts inc.agreed (entries inc.log ++ [.timerExpired t])
        (UInt32.ofNat row.send.una.val)) U8.max)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ .timerExpired t :: es)
    (quiet : ∀ e ∈ es, Quiet e) (flight : row.send.una.val < row.send.max.val)
    (rewind : row'.send.next.val = row'.send.una.val)
    (timeout : row'.state = .SynSent → row'.congestion.recovery = .Timeout)
    (rtoEst : RtoEst row inc → RtoEst row' inc')
    (lastSend : LastSendLe row inc → LastSendLe row' inc')
    (origin : DeferredOriginRowInv row inc → DeferredOriginRowInv row' inc')
    (sinceFar : UnaSinceFar row → UnaSinceFar row')
    (flightCover : FlightCover row inc → FlightCover row' inc')
    (resent : ResentSync row inc → ResentSync row' inc')
    (fastGate : FastGate row inc → FastGate row' inc') :
    RowRecovery row' inc' :=
  h.backoff four' hout hnxt iss una smax flightLe recover since count agreed log quiet flight rewind
    timeout rtoEst lastSend origin sinceFar flightCover resent fastGate (fun l => by
      rcases fields.resend_none with h0 | ⟨h0, -⟩ <;>
        exact absurd (h0.symm.trans l) (by nofun))

#print axioms RowRecovery.of_rto

end TcpLayerTopRowRecovery
