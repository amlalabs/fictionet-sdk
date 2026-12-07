import FictionetLayerTcp.Groups.Tcp_offer_reset

/-! # `Tcp::offer_reset`, the one place proofs read it

The reset an ABORT left owed on the row at `at`, moved to the host's owed
segments and chosen. Out of line: an abort is rare, and the walk over rows
stays a few instructions where it is made.

`Tcp.offer_reset_eq` states the call as the translation writes it. It is the
only proof that unfolds `fictionet_layer_tcp.Tcp.offer_reset`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `Tcp::offer_reset` as the translation writes it. -/
theorem Tcp.offer_reset_eq
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) («at» : Std.Usize) (now : Std.U64) :
    fictionet_layer_tcp.Tcp.offer_reset memoryMemoryInst self «at» now =
      ((do
      let s ←
        memoryMemoryInst.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref self.owed
      let i := Slice.len s
      if self.owed_len >= i
      then ok (none, self)
      else
        let (_, self1) ← Tcp.step_clock memoryMemoryInst self now
        let (o, row_mut_back) ←
          memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut
            self1.rows «at»
        match o with
        | none => let t := row_mut_back none
                  ok (none, { self1 with rows := t })
        | some row =>
          match row.reset with
          | conn.Reset.None =>
            let t := row_mut_back o
            ok (none, { self1 with rows := t })
          | conn.Reset.Owed ends seq tos hop_limit ts_present ts_val ts_ecr =>
            let (s1, b) ←
              match row.incarnation.state with
              | conn.State.Closed => ok (conn.State.Closed, true)
              | conn.State.Listen => ok (conn.State.Listen, false)
              | conn.State.SynSent => ok (conn.State.SynSent, false)
              | conn.State.SynReceived => ok (conn.State.SynReceived, false)
              | conn.State.Established => ok (conn.State.Established, false)
              | conn.State.FinWait1 => ok (conn.State.FinWait1, false)
              | conn.State.FinWait2 => ok (conn.State.FinWait2, false)
              | conn.State.CloseWait => ok (conn.State.CloseWait, false)
              | conn.State.Closing => ok (conn.State.Closing, false)
              | conn.State.LastAck => ok (conn.State.LastAck, false)
              | conn.State.TimeWait => ok (conn.State.TimeWait, false)
            let b1 ← if b
                       then ok false
                       else ok row.owes
            let t :=
              row_mut_back (some
                {
                  row
                    with
                    incarnation := { row.incarnation with state := s1 },
                    owes := b1,
                    reset := conn.Reset.None
                })
            let self2 ←
              Tcp.owe_with_ts memoryMemoryInst { self1 with rows := t } ends
                (arrive.Reply.Reset seq) tos hop_limit ts_present ts_val ts_ecr
            let s2 ←
              memoryMemoryInst.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref
                self2.owed
            let o1 ← Slice.index_usize s2 self2.owed_start
            if o1.ts_present
            then
              let i1 ← fictionet_proto_tcp.segment.FIXED_LEN + 12#usize
              ok (some i1, { self2 with prepared := Prepared.Reset })
            else
              ok (some fictionet_proto_tcp.segment.FIXED_LEN,
                { self2 with prepared := Prepared.Reset })
      ) : Result ((Option Std.Usize) × (Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed))) := rfl

end TcpEffect
