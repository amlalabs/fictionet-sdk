import TcpLayer.Lemmas.Close.Arrive.Common.TimeWaitEmpty
import TcpLayer.Lemmas.Segment.Fin.PlanResendFinSpan

/-! # A row that sends text has its send buffer (`ring_of_text`) -/

open Aeneas Aeneas.Std
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopTimersRowEmit

variable {M B E W O : Type} {mem : memory.Memory M B E W O} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M B E W O} {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)} {i : Usize} {row : conn.Conn B E}

/-- A row that is let go holds no text, and a plan takes its text from what the row holds. -/
theorem ring_of_text
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
      (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (notBefore : NotBeforeInv deviceMtu mem laws s cs l) (slot : SlotSome mem s i row) {plan : output.Plan}
    (span : TcpLayerSegmentFin.PlanTextSpan row plan) (text : 0 < plan.text.val) :
    RingWf (bufLaw laws) row.send_buffer :=
  (rows.slot_wf i row slot).send_wf fun gone => by
    have inside := span text
    rw [TcpLayerTopCloseArriveCommon.letGo_empty reads rows notBefore slot gone] at inside
    exact absurd (inside.1.trans_lt (Nat.lt_add_of_pos_right text)) (Nat.not_lt_of_le inside.2.1)

end TcpLayerTopTimersRowEmit
