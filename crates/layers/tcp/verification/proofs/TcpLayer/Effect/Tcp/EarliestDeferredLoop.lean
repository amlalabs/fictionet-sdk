import FictionetLayerTcp.Groups.Tcp_earliest_near_max_loop
import FictionetLayerTcp.Groups.Tcp_earliest_deferred_loop0

/-! Read one iteration of `Tcp.earliest_deferred_loop` through its translation. -/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem Tcp.earliest_deferred_loop_eq
  {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows
  : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M
  Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (i : Std.U64)
  (t : Clause0_Rows) (t1 : Clause0_Owed) (i1 : Std.Usize) (i2 : Std.Usize) (behind : Std.Usize)
  (a : Array Std.U8 32#usize) (o : Option cookie.CookieCodec)
  (o1 : Option Std.U64) (i3 : Std.U32) (i4 : Std.U64) (i5 : Std.Usize)
  (p : Prepared) (b : output.Built) (b1 : Bool) (b2 : Bool)
  (o2 : Option fictionet_interface_datagrams.TooBig) (mtu : Std.U32) (micros : Std.U64) (i6 : Std.U8)
  (i7 : Std.U64) (untimed : Bool) (i8 : Std.U64) (a1 : Array (Array Std.U32 4#usize) 256#usize) (bs : memory.BufferSizes)
  (has_deferred_rows : Bool) (floor : Std.U64) (ring_free : Bool)
  (count : Std.Usize) (wake : Std.U64) («at» : Std.Usize) :
    fictionet_layer_tcp.Tcp.earliest_deferred_loop1 memoryMemoryInst i t t1 i1 i2 behind a o o1 i3 i4 i5 p
      b b1 b2 o2 mtu micros i6 i7 untimed i8 a1 bs false has_deferred_rows floor ring_free count wake «at» =
      ((do
      if «at» < count
      then
        let o3 ←
          memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
            t «at»
        match o3 with
        | none =>
          let at1 ← «at» + 1#usize
          Tcp.earliest_deferred_loop1 memoryMemoryInst i t t1 i1 i2 behind a o o1 i3 i4 i5
            p b b1 b2 o2 mtu micros i6 i7 untimed i8 a1 bs false has_deferred_rows floor ring_free count wake
            at1
        | some row =>
          if has_deferred_rows
          then
            let i9 ← lift (row.incarnation.cold_mask &&& conn.COLD_DEFERRED)
            if i9 != 0#u8
            then
              if row.incarnation.user_timeout_at <= i8
              then ok 0#u64
              else
                let w ←
                  if row.incarnation.timers.wake < seq.FAR
                  then
                    if row.incarnation.timers.wake < floor
                    then ok floor
                    else ok row.incarnation.timers.wake
                  else ok i
                let wake1 ← if w < wake
                              then ok w
                              else ok wake
                let at1 ← «at» + 1#usize
                Tcp.earliest_deferred_loop1 memoryMemoryInst i t t1 i1 i2 behind a o o1 i3 i4
                  i5 p b b1 b2 o2 mtu micros i6 i7 untimed i8 a1 bs false has_deferred_rows floor ring_free count
                  wake1 at1
            else
              if row.owes
              then
                let (r, b3) ←
                  match row.reset with
                  | conn.Reset.None => ok (conn.Reset.None, false)
                  | conn.Reset.Owed _ _ _ _ _ _ _ => ok (row.reset, true)
                let p1 ←
                  output.Conn.plan
                    memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
                    memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
                    memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
                    memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst
                    { row with reset := r }
                let b4 ←
                  match p1 with
                  | output.Planned.Segment _ => ok false
                  | output.Planned.Held => ok false
                  | output.Planned.Nothing => ok true
                if (b3 && ring_free) || (¬ b4)
                then ok 0#u64
                else
                  let wake1 ←
                    if row.incarnation.timers.wake < wake
                    then ok row.incarnation.timers.wake
                    else ok wake
                  let at1 ← «at» + 1#usize
                  Tcp.earliest_deferred_loop1 memoryMemoryInst i t t1 i1 i2 behind a o o1
                    i3 i4 i5 p b b1 b2 o2 mtu micros i6 i7 untimed i8 a1 bs false has_deferred_rows floor
                    ring_free count wake1 at1
              else
                let wake1 ←
                  if row.incarnation.timers.wake < wake
                  then ok row.incarnation.timers.wake
                  else ok wake
                let at1 ← «at» + 1#usize
                Tcp.earliest_deferred_loop1 memoryMemoryInst i t t1 i1 i2 behind a o o1 i3
                  i4 i5 p b b1 b2 o2 mtu micros i6 i7 untimed i8 a1 bs false has_deferred_rows floor ring_free
                  count wake1 at1
          else
            if row.owes
            then
              let (r, b3) ←
                match row.reset with
                | conn.Reset.None => ok (conn.Reset.None, false)
                | conn.Reset.Owed _ _ _ _ _ _ _ => ok (row.reset, true)
              let p1 ←
                output.Conn.plan
                  memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
                  memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
                  memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
                  memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst
                  { row with reset := r }
              let b4 ←
                match p1 with
                | output.Planned.Segment _ => ok false
                | output.Planned.Held => ok false
                | output.Planned.Nothing => ok true
              if (b3 && ring_free) || (¬ b4)
              then ok 0#u64
              else
                let wake1 ←
                  if row.incarnation.timers.wake < wake
                  then ok row.incarnation.timers.wake
                  else ok wake
                let at1 ← «at» + 1#usize
                Tcp.earliest_deferred_loop1 memoryMemoryInst i t t1 i1 i2 behind a o o1 i3
                  i4 i5 p b b1 b2 o2 mtu micros i6 i7 untimed i8 a1 bs false has_deferred_rows floor ring_free
                  count wake1 at1
            else
              let wake1 ←
                if row.incarnation.timers.wake < wake
                then ok row.incarnation.timers.wake
                else ok wake
              let at1 ← «at» + 1#usize
              Tcp.earliest_deferred_loop1 memoryMemoryInst i t t1 i1 i2 behind a o o1 i3 i4
                i5 p b b1 b2 o2 mtu micros i6 i7 untimed i8 a1 bs false has_deferred_rows floor ring_free count
                wake1 at1
      else
        if (i2 > 0#usize) && (wake = seq.FAR)
        then ok i
        else
          let i9 ← seq.FAR / 2#u64
          if (wake = seq.FAR) && (i8 >= i9)
          then
            Tcp.earliest_near_max memoryMemoryInst
              {
                rows := t,
                owed := t1,
                owed_start := i1,
                owed_len := i2,
                owed_behind := behind,
                key := a,
                cookies := o,
                cookie_sent_at := o1,
                cookie_ack_mtu := i3,
                generation := i4,
                turn := i5,
                prepared := p,
                built := b,
                reports_owed := b1,
                advice_owed := b2,
                too_big := o2,
                device_mtu := mtu,
                micros,
                deferred_mask := i6,
                deferred_at := i7,
                text_untimed := untimed,
                clock := i8,
                flows := a1,
                sizes := bs
              }
          else ok wake
      ) : Result Std.U64) := by
  rw [fictionet_layer_tcp.Tcp.earliest_deferred_loop1.eq_def]
  simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_pure]
  rfl

end TcpEffect
