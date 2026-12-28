import TcpLayer.Lemmas.Timers.ExpiryInTime
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskEval

/-! # The timer of a row runs out no sooner than one RTO after the first segment last went -/

open Aeneas Aeneas.Std
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopTimersTickRow

variable {deviceMtu : U32} {Bf Rn : Type}
  {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
  {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}

theorem expiryAfterSend_of_row (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (four : HasFourTuple row.state) (issUna : row.send.iss.val ≤ row.send.una.val)
    (unaMax : row.send.una.val ≤ row.send.max.val) (span : row.send.max.val - row.send.una.val ≤ 1073741826)
    (armed : row.timers.retransmit ≠ seq.FAR) {now : Nat} (due : row.timers.retransmit.val ≤ now) :
    ExpiryAfterSend tcpEndpointConfig.rto inc.agreed (entries inc.log) now := by
  intro y t0 r0 first last
  rw [show earliestOutstanding inc.agreed (proj (entries inc.log)) = _ from
    earliestOutstanding_of_row matched four issUna unaMax span] at first
  split at first
  next sent =>
    obtain rfl := Option.some.inj first
    exact (matched.retrans_timer_ge_lastSend four armed sent t0 r0 last).trans (by exact_mod_cast due)
  · cases first

end TcpLayerTopTimersTickRow
