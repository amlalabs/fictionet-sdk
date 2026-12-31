import TcpLayer.Lemmas.PureAck.Host
import TcpLayer.Lemmas.PureAck.RowSteps

/-! # A predicted pure ACK, whole -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerFlow (OneConnection)

set_option autoImplicit false

namespace TcpLayerPureAck

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- A pure ACK for something new, on a row in SYN-RECEIVED, FIN-WAIT-1, CLOSE-WAIT, CLOSING or
LAST-ACK that reads it by header prediction: what the host answers, and the row after. -/
theorem tcp_pure_ack_readback (laws : TcpStorageLaws mem) {h : Tcp M Bf Rn Rw Ow} {i : Usize}
    {b : conn.Conn Bf Rn} {put : Option (conn.Conn Bf Rn) → Rw}
    {net : fictionet_proto_tcp.segment.Network} {sp dp : U16} {bytes : Slice U8} {window : U16}
    {ack now : U64} {mtu : U32} {syns : Syns} {traffic : U8}
    (row : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut h.rows i = ok (some b, put))
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count h.rows = ok n)
    (one : ∀ sp dp, OneConnection mem h.rows net sp dp) (sound : WellFormedRow laws b)
    (segment : PureAck b net sp dp bytes window ack)
    (ready : ReadyForAck b (TcpLayerStepClock.effNow h now))
    (unmarked : TcpEffect.ceOf traffic = false)
    (size : bytes.length = 20) :
    ∃ a rows flows, Tcp.take mem h net bytes syns traffic now mtu =
        ok (.Row i, { h with clock := TcpLayerStepClock.effNow h now, rows := rows, flows := flows,
                             reports_owed := h.reports_owed || a.reports.pending }) ∧
      Machines.Storage.RowsAgree mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst rows (put (some a)) ∧
      PureAckTaken laws b ack window (TcpLayerStepClock.effNow h now) a := by
  obtain ⟨_, _, _, seqWire, _, _, _, _, _, _, _, _, at_, _⟩ := segment.segment
  obtain ⟨a, steps, taken⟩ := row_steps laws sound ready at_ segment.opened segment.new
  obtain ⟨rows, flows, run, same⟩ := host_takes_steps laws (mtu := mtu) (syns := syns) row counted one segment ready
    unmarked size at_ steps
  exact ⟨a, rows, flows, run, same, taken⟩

end TcpLayerPureAck
