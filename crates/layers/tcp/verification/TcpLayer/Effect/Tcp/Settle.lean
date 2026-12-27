import FictionetLayerTcp.Groups.Tcp_settle

/-! # `Tcp::settle`, the one place proofs read it

Clears the CLOSED row at `at` in place when it owes no unpulled report; a
reset it still owes goes to the host's ring first. Returns `false`, leaving
the host unchanged, when the place holds no row, the row is not CLOSED, it
has a report not pulled, or it owes a reset and the ring is full.

`Tcp.settle_eq` states the call as the translation writes it. It is the only
proof that unfolds `fictionet_layer_tcp.Tcp.settle`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `Tcp::settle` as the translation writes it. -/
theorem Tcp.settle_eq
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _}
    {Clause0_Owed : Type _}
    (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
    (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) («at» : Std.Usize) :
    fictionet_layer_tcp.Tcp.settle memoryMemoryInst self «at» =
      ((do
      let o ←
        memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
          self.rows «at»
      match o with
      | none => ok (false, self)
      | some row =>
        let b ←
          match row.incarnation.state with
          | conn.State.Closed => ok true
          | conn.State.Listen => ok false
          | conn.State.SynSent => ok false
          | conn.State.SynReceived => ok false
          | conn.State.Established => ok false
          | conn.State.FinWait1 => ok false
          | conn.State.FinWait2 => ok false
          | conn.State.CloseWait => ok false
          | conn.State.Closing => ok false
          | conn.State.LastAck => ok false
          | conn.State.TimeWait => ok false
        if (¬ b) || row.reports.pending
        then ok (false, self)
        else
          let b1 ←
            match row.reset with
            | conn.Reset.None => ok true
            | conn.Reset.Owed _ _ _ _ _ _ _ => ok false
          if b1
          then
            let (p, b2) ←
              match self.prepared with
              | Prepared.Nothing => ok (Prepared.Nothing, false)
              | Prepared.Reset => ok (Prepared.Reset, false)
              | Prepared.Row p1 =>
                do
                let b3 ← if p1 = «at»
                           then ok true
                           else ok false
                ok (self.prepared, b3)
            let p1 ← if b2
                       then ok Prepared.Nothing
                       else ok p
            let (o1, row_mut_back) ←
              memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut
                self.rows «at»
            match o1 with
            | none =>
              let t := row_mut_back none
              ok (true, { self with rows := t, prepared := p1 })
            | some row1 =>
              let row2 ←
                conn.Conn.reset_closed_in_place
                  memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
                  memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
                  memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
                  memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst row1
              let t := row_mut_back (some row2)
              ok (true, { self with rows := t, prepared := p1 })
          else
            let s ←
              memoryMemoryInst.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref
                self.owed
            let i := Slice.len s
            if self.owed_len >= i
            then ok (false, self)
            else
              let self1 ← Tcp.flush_row_reset memoryMemoryInst self «at»
              let (p, b2) ←
                match self1.prepared with
                | Prepared.Nothing => ok (Prepared.Nothing, false)
                | Prepared.Reset => ok (Prepared.Reset, false)
                | Prepared.Row p1 =>
                  do
                  let b3 ← if p1 = «at»
                             then ok true
                             else ok false
                  ok (self1.prepared, b3)
              let p1 ← if b2
                         then ok Prepared.Nothing
                         else ok p
              let (o1, row_mut_back) ←
                memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut
                  self1.rows «at»
              match o1 with
              | none =>
                let t := row_mut_back none
                ok (true, { self1 with rows := t, prepared := p1 })
              | some row1 =>
                let row2 ←
                  conn.Conn.reset_closed_in_place
                    memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
                    memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
                    memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
                    memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst row1
                let t := row_mut_back (some row2)
                ok (true, { self1 with rows := t, prepared := p1 })
      ) : Result (Bool × (Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed))) := rfl

end TcpEffect
