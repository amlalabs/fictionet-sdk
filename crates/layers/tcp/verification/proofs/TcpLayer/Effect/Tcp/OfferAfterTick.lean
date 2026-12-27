import FictionetLayerTcp.Groups.tick_if_not_deferred
import FictionetLayerTcp.Groups.Tcp_offer
import FictionetLayerTcp.Groups.Tcp_offer_after_tick

/-! # `Tcp::offer_after_tick`, the one place proofs read it

Cold path of [`offer`](Self::offer) when `row.incarnation.timers.wake <=
eff`: ticks the row, updates host flags, then plans output.

`Tcp.offer_after_tick_eq` states the call as the translation writes it. It
is the only proof that unfolds `fictionet_layer_tcp.Tcp.offer_after_tick`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `Tcp::offer_after_tick` as the translation writes it. -/
theorem Tcp.offer_after_tick_eq
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) («at» : Std.Usize) (now : Std.U64) (eff : Std.U64) :
    fictionet_layer_tcp.Tcp.offer_after_tick memoryMemoryInst self «at» now eff =
      ((do
      let (o, row_mut_back) ←
        memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut
          self.rows «at»
      match o with
      | none => let t := row_mut_back none
                ok (none, { self with rows := t })
      | some row =>
        let ((reported, advised), row1) ←
          tick_if_not_deferred
            memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
            memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
            memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
            memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst row eff
        let (t, b) ←
          if reported
          then let t1 := row_mut_back (some row1)
               ok (t1, true)
          else let t1 := row_mut_back (some row1)
               ok (t1, self.reports_owed)
        let b1 ← if advised
                   then ok true
                   else ok self.advice_owed
        let (o1, row_mut_back1) ←
          memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut
            t «at»
        match o1 with
        | none =>
          let t1 := row_mut_back1 none
          ok (none,
            {
              self
                with
                rows := t1, reports_owed := b, advice_owed := b1, clock := eff
            })
        | some row2 =>
          if row2.owes
          then
            let (r, b2) ←
              match row2.reset with
              | conn.Reset.None => ok (conn.Reset.None, true)
              | conn.Reset.Owed _ _ _ _ _ _ _ => ok (row2.reset, false)
            if b2
            then
              let (i, eff1) ← if now > eff
                                then ok (now, now)
                                else ok (eff, eff)
              let (planned, row3, b3) ←
                plan_row memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
                  memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
                  memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
                  memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst
                  { row2 with reset := r } self.key self.micros self.built eff1
              let (b4, row4, planned1) ←
                if planned = PLAN_AGAIN
                then
                  do
                  let (planned2, row5, b5) ←
                    plan_row
                      memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
                      memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
                      memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
                      memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst row3
                      self.key self.micros b3 eff1
                  ok (b5, row5, planned2)
                else ok (b3, row3, planned)
              if planned1 != 1#u8
              then
                let t1 := row_mut_back1 (some row4)
                ok (none,
                  {
                    self
                      with
                      rows := t1,
                      built := b4,
                      reports_owed := b,
                      advice_owed := b1,
                      clock := i
                  })
              else
                let i1 ← output.Built.length b4
                let t1 := row_mut_back1 (some row4)
                ok (some i1,
                  {
                    self
                      with
                      rows := t1,
                      prepared := (Prepared.Row «at»),
                      built := b4,
                      reports_owed := b,
                      advice_owed := b1,
                      clock := i
                  })
            else
              let t1 := row_mut_back1 (some { row2 with reset := r })
              Tcp.offer_reset memoryMemoryInst
                {
                  self
                    with
                    rows := t1, reports_owed := b, advice_owed := b1, clock := eff
                } «at» now
          else
            let t1 := row_mut_back1 o1
            ok (none,
              {
                self
                  with
                  rows := t1, reports_owed := b, advice_owed := b1, clock := eff
              })
      ) : Result ((Option Std.Usize) × (Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed))) := rfl

end TcpEffect
