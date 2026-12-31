import TcpLayer.Inv.TopInv.RowDefs.ActiveRow
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Top.Calls.SynAcked

/-! # The handshake of a row, from its send numbers

A row with a connection has done its handshake exactly when SND.UNA is past ISS: "If SND.UNA < SEG.ACK =<
SND.NXT, then enter ESTABLISHED state" (RFC 9293 3.10.7.4). The row keeps both numbers unwrapped, so the
comparison holds for the life of the connection. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {cs ds : Nat → List (Inc Msg)}
  {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}

theorem established_of_active
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l)
      cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s ds l)
    (active : ActiveRowInc deviceMtu mem laws s cs l i row inc) (four : HasFourTuple row.state) :
    established inc.agreed inc.proto = decide (row.send.iss.val < row.send.una.val) := by
  have matched := active.2.2.2
  have wf := (rows.slot_wf i row active.1).connected four
  have first := wf.iss_le_una
  have below := Nat.le_trans wf.una_le_next wf.next_le_max
  by_cases past : row.send.iss.val < row.send.una.val
  · rw [decide_eq_true past]
    exact established_of_acked reads matched.in_names (List.mem_of_getLast? active.2.2.1)
      ((matched.snd_sync four (by omega)).2.2.2.1.trans (decide_eq_true past))
  · have young : (sndState inc.agreed inc.proto).synAcked = false := by
      by_cases sent : row.send.iss.val < row.send.max.val
      · exact (matched.snd_sync four sent).2.2.2.1.trans (decide_eq_false past)
      · exact sndState_synAcked_false_of_ourSyns_nil _ _ (matched.unsent_syn_no_syns four (by omega)).1
    rw [decide_eq_false past]
    simp only [established, young, Bool.and_false]

#print axioms established_of_active

end TcpTop
