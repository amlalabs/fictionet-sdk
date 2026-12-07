import FictionetLayerTcp.Groups.PLAN_AGAIN

/-! # `plan_row`, the one place proofs read it

`plan_row_eq` states the call as the translation writes it. It is the only
proof that unfolds `fictionet_layer_tcp.plan_row`.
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
      let b ←
        user.Conn.syn_unsent coreconvertAsRefBSliceU8Inst
          coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
          coreconvertAsMutESliceRunInst row
      let row1 ←
        if b
        then
          seat_syn_iss coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst
            coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst row key now
        else ok row
      let p ←
        output.Conn.plan coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst
          coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst row1
      match p with
      | output.Planned.Segment plan =>
        if plan.text > 0#u64
        then
          let i ← seq.sub0 now row1.incarnation.last_send
          let i1 ←
            conn.Conn.rto_ms coreconvertAsRefBSliceU8Inst
              coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
              coreconvertAsMutESliceRunInst row1
          if i > i1
          then
            let (b1, row2) ←
              output.Conn.restart_after_idle coreconvertAsRefBSliceU8Inst
                coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
                coreconvertAsMutESliceRunInst row1 now
            if b1
            then ok (PLAN_AGAIN, row2, built)
            else
              if plan.seq < row2.incarnation.send.max
              then
                let i2 ← lift (arrive.SYN ||| arrive.FIN)
                let i3 ← lift (plan.flags &&& i2)
                if (plan.text > 0#u64) || (i3 != 0#u8)
                then
                  let (b2, row3) ←
                    arrive.Conn.retransmission_allowed coreconvertAsRefBSliceU8Inst
                      coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
                      coreconvertAsMutESliceRunInst row2 plan.flags now
                  if b2
                  then
                    let i4 ← if now > row3.now
                               then ok now
                               else ok row3.now
                    let o ←
                      output.Conn.build coreconvertAsRefBSliceU8Inst
                        coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
                        coreconvertAsMutESliceRunInst { row3 with now := i4 } plan
                    match o with
                    | none => ok (0#u8, { row3 with now := i4 }, built)
                    | some b3 => ok (1#u8, { row3 with now := i4 }, b3)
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
                            incarnation := { row3.incarnation with timers := t },
                            owes := false
                        }, built)
                    | some ack =>
                      let i4 ← if now > row3.now
                                 then ok now
                                 else ok row3.now
                      let o1 ←
                        output.Conn.build coreconvertAsRefBSliceU8Inst
                          coreconvertAsMutBSliceU8Inst
                          coreconvertAsRefESliceRunInst
                          coreconvertAsMutESliceRunInst
                          {
                            row3
                              with
                              incarnation := { row3.incarnation with timers := t },
                              now := i4
                          } ack
                      match o1 with
                      | none =>
                        ok (0#u8,
                          {
                            row3
                              with
                              incarnation := { row3.incarnation with timers := t },
                              now := i4
                          }, built)
                      | some b4 =>
                        ok (1#u8,
                          {
                            row3
                              with
                              incarnation := { row3.incarnation with timers := t },
                              now := i4
                          }, b4)
                else
                  let i4 ← if now > row2.now
                             then ok now
                             else ok row2.now
                  let o ←
                    output.Conn.build coreconvertAsRefBSliceU8Inst
                      coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
                      coreconvertAsMutESliceRunInst { row2 with now := i4 } plan
                  match o with
                  | none => ok (0#u8, { row2 with now := i4 }, built)
                  | some b2 => ok (1#u8, { row2 with now := i4 }, b2)
              else
                let i2 ← if now > row2.now
                           then ok now
                           else ok row2.now
                let o ←
                  output.Conn.build coreconvertAsRefBSliceU8Inst
                    coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
                    coreconvertAsMutESliceRunInst { row2 with now := i2 } plan
                match o with
                | none => ok (0#u8, { row2 with now := i2 }, built)
                | some b2 => ok (1#u8, { row2 with now := i2 }, b2)
          else
            if plan.seq < row1.incarnation.send.max
            then
              let i2 ← lift (arrive.SYN ||| arrive.FIN)
              let i3 ← lift (plan.flags &&& i2)
              if (plan.text > 0#u64) || (i3 != 0#u8)
              then
                let (b1, row2) ←
                  arrive.Conn.retransmission_allowed coreconvertAsRefBSliceU8Inst
                    coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
                    coreconvertAsMutESliceRunInst row1 plan.flags now
                if b1
                then
                  let i4 ← if now > row2.now
                             then ok now
                             else ok row2.now
                  let o ←
                    output.Conn.build coreconvertAsRefBSliceU8Inst
                      coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
                      coreconvertAsMutESliceRunInst { row2 with now := i4 } plan
                  match o with
                  | none => ok (0#u8, { row2 with now := i4 }, built)
                  | some b2 => ok (1#u8, { row2 with now := i4 }, b2)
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
                          incarnation := { row2.incarnation with timers := t },
                          owes := false
                      }, built)
                  | some ack =>
                    let i4 ← if now > row2.now
                               then ok now
                               else ok row2.now
                    let o1 ←
                      output.Conn.build coreconvertAsRefBSliceU8Inst
                        coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
                        coreconvertAsMutESliceRunInst
                        {
                          row2
                            with
                            incarnation := { row2.incarnation with timers := t },
                            now := i4
                        } ack
                    match o1 with
                    | none =>
                      ok (0#u8,
                        {
                          row2
                            with
                            incarnation := { row2.incarnation with timers := t },
                            now := i4
                        }, built)
                    | some b3 =>
                      ok (1#u8,
                        {
                          row2
                            with
                            incarnation := { row2.incarnation with timers := t },
                            now := i4
                        }, b3)
              else
                let i4 ← if now > row1.now
                           then ok now
                           else ok row1.now
                let o ←
                  output.Conn.build coreconvertAsRefBSliceU8Inst
                    coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
                    coreconvertAsMutESliceRunInst { row1 with now := i4 } plan
                match o with
                | none => ok (0#u8, { row1 with now := i4 }, built)
                | some b1 => ok (1#u8, { row1 with now := i4 }, b1)
            else
              let i2 ← if now > row1.now
                         then ok now
                         else ok row1.now
              let o ←
                output.Conn.build coreconvertAsRefBSliceU8Inst
                  coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
                  coreconvertAsMutESliceRunInst { row1 with now := i2 } plan
              match o with
              | none => ok (0#u8, { row1 with now := i2 }, built)
              | some b1 => ok (1#u8, { row1 with now := i2 }, b1)
        else
          if plan.seq < row1.incarnation.send.max
          then
            let i ← lift (arrive.SYN ||| arrive.FIN)
            let i1 ← lift (plan.flags &&& i)
            if (plan.text > 0#u64) || (i1 != 0#u8)
            then
              let (b1, row2) ←
                arrive.Conn.retransmission_allowed coreconvertAsRefBSliceU8Inst
                  coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
                  coreconvertAsMutESliceRunInst row1 plan.flags now
              if b1
              then
                let i2 ← if now > row2.now
                           then ok now
                           else ok row2.now
                let o ←
                  output.Conn.build coreconvertAsRefBSliceU8Inst
                    coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
                    coreconvertAsMutESliceRunInst { row2 with now := i2 } plan
                match o with
                | none => ok (0#u8, { row2 with now := i2 }, built)
                | some b2 => ok (1#u8, { row2 with now := i2 }, b2)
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
                        incarnation := { row2.incarnation with timers := t },
                        owes := false
                    }, built)
                | some ack =>
                  let i2 ← if now > row2.now
                             then ok now
                             else ok row2.now
                  let o1 ←
                    output.Conn.build coreconvertAsRefBSliceU8Inst
                      coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
                      coreconvertAsMutESliceRunInst
                      {
                        row2
                          with
                          incarnation := { row2.incarnation with timers := t },
                          now := i2
                      } ack
                  match o1 with
                  | none =>
                    ok (0#u8,
                      {
                        row2
                          with
                          incarnation := { row2.incarnation with timers := t },
                          now := i2
                      }, built)
                  | some b3 =>
                    ok (1#u8,
                      {
                        row2
                          with
                          incarnation := { row2.incarnation with timers := t },
                          now := i2
                      }, b3)
            else
              let i2 ← if now > row1.now
                         then ok now
                         else ok row1.now
              let o ←
                output.Conn.build coreconvertAsRefBSliceU8Inst
                  coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
                  coreconvertAsMutESliceRunInst { row1 with now := i2 } plan
              match o with
              | none => ok (0#u8, { row1 with now := i2 }, built)
              | some b1 => ok (1#u8, { row1 with now := i2 }, b1)
          else
            let i ← if now > row1.now
                      then ok now
                      else ok row1.now
            let o ←
              output.Conn.build coreconvertAsRefBSliceU8Inst
                coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
                coreconvertAsMutESliceRunInst { row1 with now := i } plan
            match o with
            | none => ok (0#u8, { row1 with now := i }, built)
            | some b1 => ok (1#u8, { row1 with now := i }, b1)
      | output.Planned.Held =>
        let row2 ←
          output.Conn.hold coreconvertAsRefBSliceU8Inst
            coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
            coreconvertAsMutESliceRunInst { row1 with owes := false } now
        ok (0#u8, row2, built)
      | output.Planned.Nothing => ok (0#u8, { row1 with owes := false }, built)
      ) : Result (Std.U8 × (conn.Conn B E) × output.Built)) := rfl

end TcpEffect
