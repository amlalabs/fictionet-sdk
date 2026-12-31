import FictionetLayerTcp.Groups.Tcp_syn_would_owe_reset
import Library
import TcpLayer.Effect.Arrive.Has

/-! # Whether a SYN owes a reset for its MSS

In SYN-SENT a SYN or SYN,ACK owes a reset when it leaves an effective send
MSS of 0, the decision `arrive_syn_sent` makes (RFC 9293 section 3.7.1). A
SYN opening a listener owes one when the device MSS leaves no room past the
Timestamps option. No other row owes one, and no segment without SYN or with
RST does. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {M B E R O : Type} (mem : memory.Memory M B E R O) {host other : Tcp M B E R O} {slot : Usize}
  (seg : arrive.Seg) (mss : Option U16) (net : fictionet_proto_tcp.segment.Network) (mtu : U32)

/-- Two hosts with the same row at `slot` answer alike. -/
theorem syn_would_owe_reset_eq_of_row
    (same : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row host.rows slot =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row other.rows slot) :
    Tcp.syn_would_owe_reset mem host slot seg mss net mtu =
      Tcp.syn_would_owe_reset mem other slot seg mss net mtu := by
  unfold Tcp.syn_would_owe_reset
  rw [same]

/-- A segment without SYN, or with RST, owes no reset. -/
theorem syn_would_owe_reset_of_flags {seg : arrive.Seg}
    (flags : ((seg.flags &&& arrive.SYN) != 0#u8) = false ∨ ((seg.flags &&& arrive.RST) != 0#u8) = true) :
    Tcp.syn_would_owe_reset mem host slot seg mss net mtu = ok false := by
  unfold Tcp.syn_would_owe_reset
  simp only [TcpLayerHas.has_eq, bind_ok]
  rcases flags with flag | flag <;> simp only [flag, Bool.false_eq_true, ↓reduceIte, ite_self]

/-- A row neither in SYN-SENT nor in LISTEN owes no reset. -/
theorem syn_would_owe_reset_quiet {row : conn.Conn B E}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row host.rows slot = ok (some row))
    (notSynSent : row.incarnation.state ≠ .SynSent) (notListen : row.incarnation.state ≠ .Listen) :
    Tcp.syn_would_owe_reset mem host slot seg mss net mtu = ok false := by
  unfold Tcp.syn_would_owe_reset
  simp only [TcpLayerHas.has_eq, bind_ok, read]
  cases state : row.incarnation.state <;>
    first
    | exact absurd state notSynSent
    | exact absurd state notListen
    | simp only [ite_self]

end TcpEffect
