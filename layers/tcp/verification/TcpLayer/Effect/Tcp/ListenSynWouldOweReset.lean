import FictionetLayerTcp.Groups.Tcp_listen_syn_would_owe_reset

/-! # `Tcp::listen_syn_would_owe_reset`, the one place proofs read it

A SYN opening a listener or reopening TIME-WAIT owes a reset when it leaves
no send room. A fresh connection starts with a path allowance and default
MSS larger than the Timestamps option. In SYN-SENT a SYN or SYN,ACK owes one
when it leaves an effective send MSS of 0, the decision `arrive_syn_sent`
makes (RFC 9293 section 3.7.1).

`Tcp.listen_syn_would_owe_reset_eq` states the call as the translation
writes it. It is the only proof that unfolds
`fictionet_layer_tcp.Tcp.listen_syn_would_owe_reset`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `Tcp::listen_syn_would_owe_reset` as the translation writes it. -/
theorem Tcp.listen_syn_would_owe_reset_eq
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) («at» : Std.Usize) (seg : arrive.Seg) (mss : Option Std.U16) :
    fictionet_layer_tcp.Tcp.listen_syn_would_owe_reset memoryMemoryInst self «at» seg mss =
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
            else
              match mss with
              | none => ok false
              | some mss1 =>
                let (s1, no_room) ←
                  if mss1 = 0#u16
                  then ok (row.settings, true)
                  else
                    do
                    let i ← lift (core.convert.num.FromU64U16.from mss1)
                    if i <= arrive.TIMESTAMPS_LEN
                    then
                      let b3 ←
                        if row.settings.offer_timestamps
                        then ok (core.option.Option.is_some seg.stamps)
                        else ok false
                      ok (row.settings, b3)
                    else ok (row.settings, false)
                if no_room
                then
                  match s with
                  | conn.State.Closed => ok false
                  | conn.State.Listen =>
                    let b3 ← arrive.has seg.flags arrive.FIN
                    ok (¬ b3)
                  | conn.State.SynSent => ok false
                  | conn.State.SynReceived => ok false
                  | conn.State.Established => ok false
                  | conn.State.FinWait1 => ok false
                  | conn.State.FinWait2 => ok false
                  | conn.State.CloseWait => ok false
                  | conn.State.Closing => ok false
                  | conn.State.LastAck => ok false
                  | conn.State.TimeWait =>
                    arrive.Conn.can_reopen_time_wait
                      memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
                      memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
                      memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
                      memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst
                      {
                        row
                          with
                          incarnation :=
                            { row.incarnation with state := conn.State.TimeWait },
                          settings := s1
                      } seg
                else ok false
      else ok false
      ) : Result Bool) := rfl

end TcpEffect
