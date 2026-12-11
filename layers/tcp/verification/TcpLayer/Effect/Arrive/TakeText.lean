import FictionetLayerTcp.Groups.arrive_Conn_write_uncovered_loop

/-! # `Conn::take_text`, the one place proofs read it

`take_text` takes a segment's text into the receive buffer: text past RCV.NXT
is held early (`hold_early`); text already taken only owes an ACK; otherwise
the part that fits the window and the room is written (with early runs, around
them, `write_uncovered`, and the runs it reaches are joined,
`join_early_held`), and `text_taken` follows. It answers whether all of the
text was taken.

`take_text_eq` states the call as the translation writes it. It is the only
proof that unfolds `fictionet_layer_tcp.arrive.Conn.take_text`. -/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `arrive.Conn.take_text` as the translation writes it. -/
theorem take_text_eq
    {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)) (self : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice Std.U8) (position : Std.U64) :
    fictionet_layer_tcp.arrive.Conn.take_text coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self seg bytes position =
      ((do
      if position > self.incarnation.recv.next
      then
        let self1 ←
          arrive.Conn.hold_early coreconvertAsRefBSliceU8Inst
            coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
            coreconvertAsMutESliceRunInst self seg.at seg.text bytes position
        ok (false, self1)
      else
        let i ← self.incarnation.recv.next - position
        let skip ← lift (UScalar.cast .Usize i)
        if skip >= seg.text
        then
          ok (skip = seg.text,
            { self with incarnation := { self.incarnation with ack_owed := true } })
        else
          let window ←
            conn.Conn.receive_window coreconvertAsRefBSliceU8Inst
              coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
              coreconvertAsMutESliceRunInst self
          let offered ← seg.text - skip
          let i1 ← lift (UScalar.cast .U64 offered)
          let i2 ← seq.min64 i1 window
          let i3 ←
            conn.Conn.room coreconvertAsRefBSliceU8Inst
              coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
              coreconvertAsMutESliceRunInst self
          let i4 ← seq.min64 i2 i3
          let count ← lift (UScalar.cast .Usize i4)
          let «from» ← seg.at + skip
          let (self1, taken) ←
            if self.early.len = 0#usize
            then
              do
              let i5 ← «from» + count
              let s ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
                  { start := «from», «end» := i5 }
              let (n, r) ←
                ring.Ring.write coreconvertAsRefBSliceU8Inst
                  coreconvertAsMutBSliceU8Inst self.recv_buffer s
              let i6 ← lift (UScalar.cast .U64 n)
              let i7 ← self.incarnation.recv.next + i6
              ok
                ({
                   self
                     with
                     incarnation :=
                       {
                         self.incarnation
                           with
                           recv := { self.incarnation.recv with next := i7 }
                       },
                     recv_buffer := r
                 }, n)
            else
              do
              let i5 ← lift (UScalar.cast .U64 count)
              let i6 ←
                arrive.Conn.fin_room coreconvertAsRefBSliceU8Inst
                  coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
                  coreconvertAsMutESliceRunInst self
              let i7 ← seq.min64 i5 i6
              let count1 ← lift (UScalar.cast .Usize i7)
              let i8 ← «from» + count1
              let s ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
                  { start := «from», «end» := i8 }
              let self2 ←
                arrive.Conn.write_uncovered coreconvertAsRefBSliceU8Inst
                  coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
                  coreconvertAsMutESliceRunInst self self.incarnation.recv.next s
              let r ←
                ring.Ring.extend coreconvertAsRefBSliceU8Inst
                  coreconvertAsMutBSliceU8Inst self2.recv_buffer count1
              let i9 ← lift (UScalar.cast .U64 count1)
              let i10 ← self2.incarnation.recv.next + i9
              let b ← arrive.has seg.flags arrive.FIN
              let c ←
                if (b && (count1 = offered)) && (i10 < self2.incarnation.recv.edge)
                then
                  ok
                    {
                      self2
                        with
                        incarnation :=
                          {
                            self2.incarnation
                              with
                              recv := { self2.incarnation.recv with next := i10 }
                          },
                        recv_buffer := r
                    }
                else
                  arrive.Conn.join_early_held coreconvertAsRefBSliceU8Inst
                    coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
                    coreconvertAsMutESliceRunInst
                    {
                      self2
                        with
                        incarnation :=
                          {
                            self2.incarnation
                              with
                              recv := { self2.incarnation.recv with next := i10 }
                          },
                        recv_buffer := r
                    }
              ok (c, count1)
          let self2 ←
            arrive.Conn.text_taken coreconvertAsRefBSliceU8Inst
              coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
              coreconvertAsMutESliceRunInst { self1 with changed := true }
          ok (taken = offered, self2)
      ) : Result (Bool × (conn.Conn B E))) := rfl

end TcpEffect
