import RfcFormTcpRowPlaces
import LayerTcpAcceptance.NamedReadings
import TcpLayer.Lemmas.Close.Call.Lists
import TcpLayer.Lemmas.RowAsLog.UserCalls

/-! # The user ended no connection of an open row that is not released, except by CLOSE

`no_abort_told`: no event of an open row's record is an ABORT (RFC 9293 3.10.5: "Delete the TCB, enter CLOSED
state, and return"). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus

set_option autoImplicit false

namespace TcpLayerRowAsLog

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
  {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}

theorem no_abort_told
    (own : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l)
      cs (tcpCookieTags cookieKey))
    (openFirst : OpenedLog (toHostLog l)) (active : ActiveRowInc deviceMtu mem laws s cs l i row inc)
    {x : Tagged Msg} (inside : x ∈ subLog (slotRecordId i row) (toHostLog l)) {t : Nat} :
    x.ev ≠ .entry (.user t .abort) := fun abort => by
  have matched := active.2.2.2
  have live : connectionLive inc.agreed (entries inc.log) inc.start.isReopened = true := by
    by_cases listens_ : row.state = .Listen
    · exact TcpLayerTopCloseCall.connectionLive_of_listening _ _ _ (matched.listen_sync listens_).2.1
    · exact (matched.live_sync (by have := active.2.1; cases state : row.state <;> simp_all [HasFourTuple])).1
  have inLast := Uniq.abort_in_last (own.1 _ active.in_names) (openFirst.first _) (Uniq.passiveFirst_of_hostRules own.2 _)
    inside abort active.2.2.1 (fun first => by
      unfold connectionLive at live
      rw [first] at live
      simp only [Bool.false_and, Bool.or_false, Bool.and_eq_true] at live
      exact live.1)
  have none_ := matched.no_abort_call
  rw [List.any_eq_true.mpr ⟨_, inLast, rfl⟩] at none_
  cases none_

end TcpLayerRowAsLog
