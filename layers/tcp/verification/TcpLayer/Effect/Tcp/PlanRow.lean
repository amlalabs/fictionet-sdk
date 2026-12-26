import FictionetLayerTcp.Groups.PLAN_AGAIN
import TcpLayer.Effect.Conn.OwesNothing

/-! # `plan_row`, the one place proofs read it

`plan_row_eq` states the call as the translation writes it. It is the only
proof that unfolds `fictionet_layer_tcp.plan_row`. The call first moves the
row's clock up to its own time: `plan_row_moved` says it plans the row at that
time.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `plan_row` as the translation writes it. -/
theorem plan_row_eq
    {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)) (row : conn.Conn B E) (key : Array Std.U8 32#usize) (built : output.Built) (now : Std.U64) :
    fictionet_layer_tcp.plan_row coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst row key built now =
      ((do
      let i ← if now > row.now
                then ok now
                else ok row.now
      let b ←
        user.Conn.syn_unsent coreconvertAsRefBSliceU8Inst
          coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
          coreconvertAsMutESliceRunInst { row with now := i }
      let row1 ←
        if b
        then
          seat_syn_iss coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst
            coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst
            { row with now := i } key now
        else ok { row with now := i }
      let row2 ←
        output.Conn.resume_wait coreconvertAsRefBSliceU8Inst
          coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
          coreconvertAsMutESliceRunInst row1
      let p ←
        output.Conn.plan coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst
          coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst row2
      match p with
      | output.Planned.Segment plan =>
        if plan.text > 0#u64
        then
          let i1 ← seq.sub0 now row2.incarnation.last_send
          let i2 ←
            conn.Conn.rto_ms coreconvertAsRefBSliceU8Inst
              coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
              coreconvertAsMutESliceRunInst row2
          if i1 > i2
          then
            let (b1, row3) ←
              output.Conn.restart_after_idle coreconvertAsRefBSliceU8Inst
                coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
                coreconvertAsMutESliceRunInst row2 now
            if b1
            then ok (PLAN_AGAIN, row3, built)
            else
              if plan.seq < row3.incarnation.send.max
              then
                let i3 ← lift (arrive.SYN ||| arrive.FIN)
                let i4 ← lift (plan.flags &&& i3)
                if (plan.text > 0#u64) || (i4 != 0#u8)
                then
                  let b2 ←
                    arrive.Conn.retransmission_allowed coreconvertAsRefBSliceU8Inst
                      coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
                      coreconvertAsMutESliceRunInst row3 plan.flags now
                  if b2
                  then
                    let o ←
                      output.Conn.build coreconvertAsRefBSliceU8Inst
                        coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
                        coreconvertAsMutESliceRunInst row3 plan
                    match o with
                    | none => ok (0#u8, row3, built)
                    | some b3 => ok (1#u8, row3, b3)
                  else
                    let b3 ← seq.reached row3.incarnation.timers.persist now
                    let t ←
                      if b3
                      then
                        conn.Timers.settle
                          { row3.incarnation.timers with persist := seq.FAR }
                      else ok row3.incarnation.timers
                    let o ←
                      output.Conn.plan_ack coreconvertAsRefBSliceU8Inst
                        coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
                        coreconvertAsMutESliceRunInst
                        {
                          row3
                            with
                            incarnation := { row3.incarnation with timers := t }
                        }
                    match o with
                    | none =>
                      ok (0#u8,
                        {
                          row3
                            with
                            incarnation := { row3.incarnation with timers := t, wait_v6 := 0#u128 },
                            owes := false
                        }, built)
                    | some ack =>
                      let o1 ←
                        output.Conn.build coreconvertAsRefBSliceU8Inst
                          coreconvertAsMutBSliceU8Inst
                          coreconvertAsRefESliceRunInst
                          coreconvertAsMutESliceRunInst
                          {
                            row3
                              with
                              incarnation := { row3.incarnation with timers := t }
                          } ack
                      match o1 with
                      | none =>
                        ok (0#u8,
                          {
                            row3
                              with
                              incarnation := { row3.incarnation with timers := t }
                          }, built)
                      | some b4 =>
                        ok (1#u8,
                          {
                            row3
                              with
                              incarnation := { row3.incarnation with timers := t }
                          }, b4)
                else
                  let o ←
                    output.Conn.build coreconvertAsRefBSliceU8Inst
                      coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
                      coreconvertAsMutESliceRunInst row3 plan
                  match o with
                  | none => ok (0#u8, row3, built)
                  | some b2 => ok (1#u8, row3, b2)
              else
                let o ←
                  output.Conn.build coreconvertAsRefBSliceU8Inst
                    coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
                    coreconvertAsMutESliceRunInst row3 plan
                match o with
                | none => ok (0#u8, row3, built)
                | some b2 => ok (1#u8, row3, b2)
          else
            if plan.seq < row2.incarnation.send.max
            then
              let i3 ← lift (arrive.SYN ||| arrive.FIN)
              let i4 ← lift (plan.flags &&& i3)
              if (plan.text > 0#u64) || (i4 != 0#u8)
              then
                let b1 ←
                  arrive.Conn.retransmission_allowed coreconvertAsRefBSliceU8Inst
                    coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
                    coreconvertAsMutESliceRunInst row2 plan.flags now
                if b1
                then
                  let o ←
                    output.Conn.build coreconvertAsRefBSliceU8Inst
                      coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
                      coreconvertAsMutESliceRunInst row2 plan
                  match o with
                  | none => ok (0#u8, row2, built)
                  | some b2 => ok (1#u8, row2, b2)
                else
                  let b2 ← seq.reached row2.incarnation.timers.persist now
                  let t ←
                    if b2
                    then
                      conn.Timers.settle
                        { row2.incarnation.timers with persist := seq.FAR }
                    else ok row2.incarnation.timers
                  let o ←
                    output.Conn.plan_ack coreconvertAsRefBSliceU8Inst
                      coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
                      coreconvertAsMutESliceRunInst
                      {
                        row2
                          with
                          incarnation := { row2.incarnation with timers := t }
                      }
                  match o with
                  | none =>
                    ok (0#u8,
                      {
                        row2
                          with
                          incarnation := { row2.incarnation with timers := t, wait_v6 := 0#u128 },
                          owes := false
                      }, built)
                  | some ack =>
                    let o1 ←
                      output.Conn.build coreconvertAsRefBSliceU8Inst
                        coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
                        coreconvertAsMutESliceRunInst
                        {
                          row2
                            with
                            incarnation := { row2.incarnation with timers := t }
                        } ack
                    match o1 with
                    | none =>
                      ok (0#u8,
                        {
                          row2
                            with
                            incarnation := { row2.incarnation with timers := t }
                        }, built)
                    | some b3 =>
                      ok (1#u8,
                        {
                          row2
                            with
                            incarnation := { row2.incarnation with timers := t }
                        }, b3)
              else
                let o ←
                  output.Conn.build coreconvertAsRefBSliceU8Inst
                    coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
                    coreconvertAsMutESliceRunInst row2 plan
                match o with
                | none => ok (0#u8, row2, built)
                | some b1 => ok (1#u8, row2, b1)
            else
              let o ←
                output.Conn.build coreconvertAsRefBSliceU8Inst
                  coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
                  coreconvertAsMutESliceRunInst row2 plan
              match o with
              | none => ok (0#u8, row2, built)
              | some b1 => ok (1#u8, row2, b1)
        else
          if plan.seq < row2.incarnation.send.max
          then
            let i1 ← lift (arrive.SYN ||| arrive.FIN)
            let i2 ← lift (plan.flags &&& i1)
            if (plan.text > 0#u64) || (i2 != 0#u8)
            then
              let b1 ←
                arrive.Conn.retransmission_allowed coreconvertAsRefBSliceU8Inst
                  coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
                  coreconvertAsMutESliceRunInst row2 plan.flags now
              if b1
              then
                let o ←
                  output.Conn.build coreconvertAsRefBSliceU8Inst
                    coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
                    coreconvertAsMutESliceRunInst row2 plan
                match o with
                | none => ok (0#u8, row2, built)
                | some b2 => ok (1#u8, row2, b2)
              else
                let b2 ← seq.reached row2.incarnation.timers.persist now
                let t ←
                  if b2
                  then
                    conn.Timers.settle
                      { row2.incarnation.timers with persist := seq.FAR }
                  else ok row2.incarnation.timers
                let o ←
                  output.Conn.plan_ack coreconvertAsRefBSliceU8Inst
                    coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
                    coreconvertAsMutESliceRunInst
                    {
                      row2
                        with
                        incarnation := { row2.incarnation with timers := t }
                    }
                match o with
                | none =>
                  ok (0#u8,
                    {
                      row2
                        with
                        incarnation := { row2.incarnation with timers := t, wait_v6 := 0#u128 },
                        owes := false
                    }, built)
                | some ack =>
                  let o1 ←
                    output.Conn.build coreconvertAsRefBSliceU8Inst
                      coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
                      coreconvertAsMutESliceRunInst
                      {
                        row2
                          with
                          incarnation := { row2.incarnation with timers := t }
                      } ack
                  match o1 with
                  | none =>
                    ok (0#u8,
                      {
                        row2
                          with
                          incarnation := { row2.incarnation with timers := t }
                      }, built)
                  | some b3 =>
                    ok (1#u8,
                      {
                        row2
                          with
                          incarnation := { row2.incarnation with timers := t }
                      }, b3)
            else
              let o ←
                output.Conn.build coreconvertAsRefBSliceU8Inst
                  coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
                  coreconvertAsMutESliceRunInst row2 plan
              match o with
              | none => ok (0#u8, row2, built)
              | some b1 => ok (1#u8, row2, b1)
          else
            let o ←
              output.Conn.build coreconvertAsRefBSliceU8Inst
                coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
                coreconvertAsMutESliceRunInst row2 plan
            match o with
            | none => ok (0#u8, row2, built)
            | some b1 => ok (1#u8, row2, b1)
      | output.Planned.Held =>
        let row3 ←
          output.Conn.hold coreconvertAsRefBSliceU8Inst
            coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
            coreconvertAsMutESliceRunInst (owesNothing row2) now
        ok (0#u8, row3, built)
      | output.Planned.Nothing => ok (0#u8, owesNothing row2, built)
      ) : Result (Std.U8 × (conn.Conn B E) × output.Built)) := rfl

/-- The clock write of `plan_row` on a row at the call's time leaves the row's clock. -/
theorem plan_row_clock {row now : Std.U64} (same : row = now) :
    (if now > row then ok now else ok row) = ok row := by
  rw [same, ite_self]

/-- A row planned at a time not before its own is planned as the row at that time. -/
theorem plan_row_moved {B E : Type _}
    {bR : core.convert.AsRef B (Slice Std.U8)} {bM : core.convert.AsMut B (Slice Std.U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row : conn.Conn B E} {key : Array Std.U8 32#usize} {built : output.Built} {now : Std.U64}
    (before : row.now.val ≤ now.val) :
    fictionet_layer_tcp.plan_row bR bM eR eM row key built now =
      fictionet_layer_tcp.plan_row bR bM eR eM { row with now := now } key built now := by
  have moved : (if now > row.now then ok now else ok row.now) = ok now := by
    split
    · rfl
    · rename_i same
      have same : ¬ row.now.val < now.val := same
      rw [show row.now = now from UScalar.eq_of_val_eq (by omega)]
  rw [plan_row_eq, plan_row_eq, moved, ite_self]

end TcpEffect
