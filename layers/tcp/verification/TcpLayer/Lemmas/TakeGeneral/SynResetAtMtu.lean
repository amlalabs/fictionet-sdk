import FictionetLayerTcp.Groups.Tcp_syn_would_owe_reset
import TcpLayer.Effect.Tcp.ListenSynWouldOweReset

/-! # The SYN reset guard at a device MTU

`Tcp::syn_would_owe_reset` reads the host's rows alone, and reads the device
MTU and the network only on a LISTEN row: a SYN opening a listener owes a
reset when the device MSS leaves no room past the Timestamps option. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTakeGeneral

variable {M Bf Rn Rw Ow : Type}

/-- Two hosts with the same row at `at_` answer the guard alike. -/
theorem syn_would_owe_reset_eq_of_row (mem : memory.Memory M Bf Rn Rw Ow)
    {a b : Tcp M Bf Rn Rw Ow} {at_ : Usize}
    (same : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row a.rows at_ =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row b.rows at_)
    (sg : arrive.Seg) (mss : Option U16) (net : fictionet_proto_tcp.segment.Network)
    (mtu : U32) :
    Tcp.syn_would_owe_reset mem a at_ sg mss net mtu =
      Tcp.syn_would_owe_reset mem b at_ sg mss net mtu := by
  unfold Tcp.syn_would_owe_reset
  rw [same]

/-- Off a LISTEN row the guard does not read the device MTU or the network. -/
theorem syn_would_owe_reset_not_listen (mem : memory.Memory M Bf Rn Rw Ow)
    (s : Tcp M Bf Rn Rw Ow) {at_ : Usize} {row : conn.Conn Bf Rn}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
    (notListen : row.incarnation.state ≠ .Listen)
    (sg : arrive.Seg) (mss : Option U16) (net net' : fictionet_proto_tcp.segment.Network)
    (mtu mtu' : U32) :
    Tcp.syn_would_owe_reset mem s at_ sg mss net mtu =
      Tcp.syn_would_owe_reset mem s at_ sg mss net' mtu' := by
  unfold Tcp.syn_would_owe_reset
  simp only [read, bind_ok]
  cases state : row.incarnation.state <;> first | exact absurd state notListen | rfl

/-- Off a LISTEN row the guard is the one without a device MTU. -/
theorem syn_would_owe_reset_not_listen_zero (mem : memory.Memory M Bf Rn Rw Ow)
    (s : Tcp M Bf Rn Rw Ow) {at_ : Usize} {row : conn.Conn Bf Rn}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
    (notListen : row.incarnation.state ≠ .Listen)
    (sg : arrive.Seg) (mss : Option U16) (net : fictionet_proto_tcp.segment.Network) (mtu : U32) :
    Tcp.syn_would_owe_reset mem s at_ sg mss net mtu =
      TcpEffect.synResetWithoutDevice mem s at_ sg mss :=
  syn_would_owe_reset_not_listen mem s read notListen sg mss net _ mtu 0#u32

end TcpLayerTakeGeneral
