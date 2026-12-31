import TcpLayer.Effect.Output.ProbingFinNotSent
import TcpLayer.Lemmas.Close.Arrive.Common.TimeWaitSendClean
import TcpLayer.Lemmas.Timers.Waits

/-! # A TIME-WAIT row has nothing to send -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopCloseArriveCommon

set_option autoImplicit false

namespace TcpLayerTopCloseArriveTimeWait

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type}

/-- A TIME-WAIT row has nothing to send: its send buffer is empty and its FIN is acknowledged. -/
theorem timeWait_not_waits
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {cs : Nat → List (Inc Msg)} {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (notBefore : NotBeforeInv deviceMtu mem laws s cs l)
    (active : ActiveRowInc deviceMtu mem laws s cs l i row inc) (state : row.state = .TimeWait) :
    ¬ TcpLayerTopTimersWaits.Waits row := by
  obtain ⟨_, next, empty, _, _, _, _, _, at', sent, _, acked⟩ :=
    timeWait_send_facts reads rows notBefore active state
  rintro (text | fin)
  · change row.send_buffer.len = 0#usize at empty
    rw [empty] at text
    exact absurd text (by simp)
  · rw [TcpLayerTopTimersWaits.finUnsent_acked sent acked (Nat.le_of_eq (congrArg UScalar.val next).symm)] at fin
    cases fin

/-- A TIME-WAIT row probes no window. -/
theorem timeWait_not_probing
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {cs : Nat → List (Inc Msg)} {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (notBefore : NotBeforeInv deviceMtu mem laws s cs l)
    (active : ActiveRowInc deviceMtu mem laws s cs l i row inc) (state : row.state = .TimeWait) :
    TcpEffect.probing row = false :=
  Bool.eq_false_iff.mpr fun on =>
    timeWait_not_waits reads rows notBefore active state (TcpEffect.probing_iff_waits.mp on).2.2.2

end TcpLayerTopCloseArriveTimeWait
