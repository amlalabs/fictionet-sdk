import TcpLayer.Lemmas.Close.Arrive.Common.TimeWaitSendClean

/-! # A row in TIME-WAIT holds no text (`timeWait_empty`), and no row that is let go (`letGo_empty`) -/

open Aeneas Aeneas.Std
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopCloseArriveCommon

variable {M B E W O : Type} {mem : memory.Memory M B E W O} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M B E W O} {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)} {i : Usize} {row : conn.Conn B E}

/-- Its FIN is acknowledged, so all its text is. -/
theorem timeWait_empty
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
      (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (notBefore : NotBeforeInv deviceMtu mem laws s cs l)
    (slot : SlotSome mem s i row) (timeWait : row.state = .TimeWait) : row.send_buffer.len = 0#usize := by
  obtain ⟨inc, last, matched, _⟩ := ((rows.slot_wf i row slot).connected (by rw [timeWait]; trivial)).matched
  exact (timeWait_send_clean reads rows notBefore ⟨slot, by rw [timeWait]; nofun, last, matched⟩ timeWait).2.2.1

theorem letGo_empty
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
      (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (notBefore : NotBeforeInv deviceMtu mem laws s cs l)
    (slot : SlotSome mem s i row) (gone : LetGo row) : row.send_buffer.len = 0#usize :=
  gone.2.elim (timeWait_empty reads rows notBefore slot)
    fun over => ((rows.slot_wf i row slot).unconnected_empty (by rw [over]; exact id)).1

end TcpLayerTopCloseArriveCommon
