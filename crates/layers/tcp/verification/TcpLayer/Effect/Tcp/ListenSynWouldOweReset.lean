import FictionetLayerTcp.Groups.Tcp_syn_would_owe_reset

/-! # The SYN reset guard without a device MTU override

In SYN-SENT a SYN or SYN,ACK owes a reset when it leaves an effective send
MSS of 0, the decision `arrive_syn_sent` makes (RFC 9293 section 3.7.1). A
SYN opening a listener never owes one for its MSS option: the peer's MSS
counts at least `MIN_SEND_MSS`, more than the Timestamps option; only a
device IP MTU can leave no room (`Tcp.syn_would_owe_reset`).

The zero MTU override makes the network argument irrelevant.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- The generated reset guard specialized to the ordinary receive path. -/
def synResetWithoutDevice {M B E R O : Type}
    (mem : memory.Memory M B E R O) (self : Tcp M B E R O)
    (slot : Usize) (seg : arrive.Seg) (mss : Option U16) : Result Bool :=
  Tcp.syn_would_owe_reset mem self slot seg mss (.V4 0#u32 0#u32) 0#u32

theorem syn_would_owe_reset_at_zero {M B E R O : Type}
    (mem : memory.Memory M B E R O) (self : Tcp M B E R O)
    (slot : Usize) (seg : arrive.Seg) (mss : Option U16)
    (net : fictionet_proto_tcp.segment.Network) :
    Tcp.syn_would_owe_reset mem self slot seg mss net 0#u32 =
      synResetWithoutDevice mem self slot seg mss := by
  simp [synResetWithoutDevice, Tcp.syn_would_owe_reset]

/-- The reset decision when a SYN is checked without a device override. -/
theorem Tcp.listen_syn_would_owe_reset_eq
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) («at» : Std.Usize) (seg : arrive.Seg) (mss : Option Std.U16) :
    synResetWithoutDevice memoryMemoryInst self «at» seg mss =
      ((do
      let b ← arrive.has seg.flags arrive.SYN
      if b
      then
        let b1 ← arrive.has seg.flags arrive.RST
        if b1
        then ok false
        else
          let o ←
            memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
              self.rows «at»
          match o with
          | none => ok false
          | some row =>
            let (s, b2) ←
              match row.incarnation.state with
              | conn.State.Closed => ok (conn.State.Closed, false)
              | conn.State.Listen => ok (conn.State.Listen, false)
              | conn.State.SynSent => ok (conn.State.SynSent, true)
              | conn.State.SynReceived => ok (conn.State.SynReceived, false)
              | conn.State.Established => ok (conn.State.Established, false)
              | conn.State.FinWait1 => ok (conn.State.FinWait1, false)
              | conn.State.FinWait2 => ok (conn.State.FinWait2, false)
              | conn.State.CloseWait => ok (conn.State.CloseWait, false)
              | conn.State.Closing => ok (conn.State.Closing, false)
              | conn.State.LastAck => ok (conn.State.LastAck, false)
              | conn.State.TimeWait => ok (conn.State.TimeWait, false)
            if b2
            then
              let b3 := core.option.Option.is_some seg.stamps
              let i ←
                arrive.Conn.send_mss_for
                  memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
                  memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
                  memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
                  memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst
                  { row with incarnation := { row.incarnation with state := s } }
                  mss b3
              ok (i = 0#u64)
            else ok false
      else ok false
      ) : Result Bool) := by
  unfold synResetWithoutDevice fictionet_layer_tcp.Tcp.syn_would_owe_reset
  congr 1
  funext syn
  split
  · congr 1
    funext rst
    split
    · rfl
    · congr 1
      funext row
      cases row with
      | none => rfl
      | some row =>
        cases state : row.incarnation.state <;> simp [state]
        rw [← state]
  · rfl

end TcpEffect
