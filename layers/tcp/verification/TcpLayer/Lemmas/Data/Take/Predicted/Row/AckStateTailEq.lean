import FictionetLayerTcp
import TcpLayer.Effect.Tcp.TakePredictedStateAck
import TcpLayer.Effect.Arrive.ArriveAckWith
import TcpLayer.Lemmas.Data.General.Predicted.AckState
import TcpLayer.Lemmas.Data.Take.Predicted.Row.TakeWindowReports
import TcpLayer.Lemmas.Data.Take.Predicted.Row.PredictedAckTail

/-! # The tail of `Tcp::take_predicted_state_ack` (`TcpLayerTopDataTakePredictedStateAckTail`)

`take_predicted_state_ack_tail`: from its checksum check on, the pure-ACK branch
outside ESTABLISHED makes the steps the general path makes for the ACK
(`TcpLayerTopDataGeneralPredictedAckState`): the row clock, `ack_of_syn` when
due, the window fields and MAX.SND.WND, `advance_una`, `take_window` and
`after_ack`; on `Go` the TS.Recent update and the `owes` rule, on `Drop`
`owes` when an ACK is owed. It writes the row `X` the general path answers
and owes reports when `X` does. Only the stack's loopback proofs read it.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace TcpLayerTopDataTakePredictedStateAckTail

open TcpLayerArrive (ok_inj)
open TcpLayerTopDataGeneralPredictedSpec TcpLayerTopDataGeneralPredictedAckState
open TcpLayerTopDataTakePredictedRow (bind_ok_of ite_ok ts_block)

variable {M Bf Rn Rw Ow : Type}

theorem take_predicted_state_ack_tail_eq (mem : memory.Memory M Bf Rn Rw Ow)
    (self : Tcp M Bf Rn Rw Ow) (row_mut_back : Option (conn.Conn Bf Rn) → Rw) (at_ : Usize)
    (row c1 z y w X : conn.Conn Bf Rn) (s : conn.State) (i15 : conn.Idle) (a : conn.Agreed)
    (now : U64) (seq_wire : U32) (window : U16) (ack off : U64)
    (st : arrive.Step) (seg : arrive.Seg)
    (hs : s = row.incarnation.state) (hi15 : i15 = row.incarnation.idle) (ha : a = row.incarnation.agreed)
    (hseg_q : seg.seq = seq_wire) (hseg_w : seg.window = window)
    (hnoSyn : ((seg.flags &&& arrive.SYN) != 0#u8) = false)
    (hlt : row.incarnation.send.una < ack)
    (hopen : TcpEffect.ArriveAckWithOpened mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := if now > row.now then now else row.now } seg ack c1)
    (hoff : core.convert.num.FromU64U16.from seg.window <<< c1.incarnation.agreed.send_shift = ok off)
    (hz : arrive.Conn.advance_una mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { c1 with
        incarnation.has_rx_ack_window := true, incarnation.last_rx_ack_window := seg.window,
        incarnation.send := { c1.incarnation.send with
          max_window := if off > c1.incarnation.send.max_window then off
            else c1.incarnation.send.max_window } }
      ack seg.stamps = ok z)
    (hy : arrive.Conn.take_window mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst z z.incarnation.recv.next c1.incarnation.send.una ack off =
      ok y)
    (hw : arrive.Conn.after_ack mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst y = ok (st, w))
    (hX : (st = .Go ∧ ∃ u, conn.Conn.unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst (tsAfter w seg.stamps) = ok u ∧
        X = owedAfter (tsAfter w seg.stamps) u) ∨
      (st = .Drop ∧ X = { w with owes := w.incarnation.ack_owed || w.owes })) :
    ((do
      let i29 ← if now > row.now
                  then ok now
                  else ok row.now
      let b3 ←
        match s with
        | conn.State.Closed => ok false
        | conn.State.Listen => ok false
        | conn.State.SynSent => ok false
        | conn.State.SynReceived => ok true
        | conn.State.Established => ok false
        | conn.State.FinWait1 => ok false
        | conn.State.FinWait2 => ok false
        | conn.State.CloseWait => ok false
        | conn.State.Closing => ok false
        | conn.State.LastAck => ok false
        | conn.State.TimeWait => ok false
      let row1 ←
        if b3 || (row.incarnation.send.una = row.incarnation.send.iss)
        then
          do
          let i34 ← lift (core.convert.num.FromU64U16.from window)
          let i35 ← i34 <<< a.send_shift
          arrive.Conn.ack_of_syn
            mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst
            {
              row
                with
                incarnation :=
                  {
                    row.incarnation
                      with
                      state := s, idle := i15, agreed := a
                  },
                now := i29
            } seq_wire i35 ack
        else
          ok
            {
              row
                with
                incarnation :=
                  {
                    row.incarnation
                      with
                      state := s, idle := i15, agreed := a
                  },
                now := i29
            }
      let i30 ← lift (core.convert.num.FromU64U16.from window)
      let offered ← i30 <<< row1.incarnation.agreed.send_shift
      let i31 ←
        if offered > row1.incarnation.send.max_window
        then ok offered
        else ok row1.incarnation.send.max_window
      let row2 ←
        arrive.Conn.advance_una
          mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst
          {
            row1
              with
              incarnation :=
                {
                  row1.incarnation
                    with
                    has_rx_ack_window := true,
                    last_rx_ack_window := window,
                    send :=
                      { row1.incarnation.send with max_window := i31 }
                }
          } ack seg.stamps
      let row3 ←
        arrive.Conn.take_window
          mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row2
          row2.incarnation.recv.next row1.incarnation.send.una ack
          offered
      let (s1, row4) ←
        arrive.Conn.after_ack
          mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row3
      let b4 ←
        match s1 with
        | arrive.Step.Go => ok true
        | arrive.Step.Drop => ok false
        | arrive.Step.Reset _ => ok false
      let (r, ka, i32, a1, s2, r1, rc, b5) ←
        if b4
        then
          do
          let (s3, b6) ←
            match row4.incarnation.agreed.stamps with
            | conn.Stamps.Off => ok (conn.Stamps.Off, false)
            | conn.Stamps.On => ok (conn.Stamps.On, true)
          let (i33, r2, rc1) ←
            if b6
            then
              match seg.stamps with
              | none =>
                ok (row4.incarnation.ts_recent, row4.incarnation.recv,
                  row4.incarnation.recv_cold)
              | some p =>
                do
                let (value, _) := p
                let (i34, rc2) ←
                  if row4.incarnation.recv.next <=
                    row4.incarnation.last_ack_sent
                  then
                    do
                    let b7 ←
                      seq.le32 row4.incarnation.ts_recent value
                    let (i35, i36) ←
                      if b7
                      then ok (value, row4.now)
                      else
                        do
                        let i37 ←
                          seq.sub0 row4.now
                            row4.incarnation.recv_cold.ts_recent_at
                        let i38 ← arrive.TS_IDLE_LIMIT_MS
                        if i37 > i38
                        then ok (value, row4.now)
                        else
                          ok (row4.incarnation.ts_recent,
                            row4.incarnation.recv_cold.ts_recent_at)
                    ok (i35,
                      {
                        row4.incarnation.recv_cold
                          with
                          ts_recent_at := i36
                      })
                  else
                    ok (row4.incarnation.ts_recent,
                      row4.incarnation.recv_cold)
                ok (i34, row4.incarnation.recv, rc2)
            else
              ok (row4.incarnation.ts_recent, row4.incarnation.recv,
                row4.incarnation.recv_cold)
          let i34 ←
            conn.Conn.unsent
              mem.coreconvertAsRefSelf_BufferSliceU8Inst
              mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst
              mem.coreconvertAsMutSelf_RunsSliceRunInst
              {
                row4
                  with
                  incarnation :=
                    {
                      row4.incarnation
                        with
                        ts_recent := i33,
                        agreed :=
                          { row4.incarnation.agreed with stamps := s3 },
                        recv := r2,
                        recv_cold := rc1
                    }
              }
          let (f, b7) ←
            match row4.incarnation.send.fin with
            | conn.Fin.None => ok (conn.Fin.None, true)
            | conn.Fin.Queued => ok (conn.Fin.Queued, false)
            | conn.Fin.Sent _ => ok (row4.incarnation.send.fin, false)
          let (r3, b8) ←
            match row4.incarnation.resend with
            | conn.Resend.No => ok (conn.Resend.No, true)
            | conn.Resend.First => ok (conn.Resend.First, false)
            | conn.Resend.Lost => ok (conn.Resend.Lost, false)
          let (ka1, b9) ←
            match row4.incarnation.keep_alive_owed with
            | conn.KeepAlive.No => ok (conn.KeepAlive.No, false)
            | conn.KeepAlive.Owed => ok (conn.KeepAlive.Owed, true)
          let b10 ←
            if ((((row4.incarnation.ack_owed || (i34 > 0#u64)) || (¬
              b7)) || (¬ b8)) || b9) || (row4.incarnation.send.next =
              row4.incarnation.send.iss)
            then ok true
            else ok row4.owes
          ok (r3, ka1, i33,
            { row4.incarnation.agreed with stamps := s3 },
            { row4.incarnation.send with fin := f }, r2, rc1, b10)
        else
          do
          let b6 ←
            if row4.incarnation.ack_owed
            then ok true
            else ok row4.owes
          ok (row4.incarnation.resend,
            row4.incarnation.keep_alive_owed,
            row4.incarnation.ts_recent, row4.incarnation.agreed,
            row4.incarnation.send, row4.incarnation.recv,
            row4.incarnation.recv_cold, b6)
      if row4.reports.pending
      then
        let t :=
          row_mut_back (some
            {
              row4
                with
                incarnation :=
                  {
                    row4.incarnation
                      with
                      resend := r,
                      keep_alive_owed := ka,
                      ts_recent := i32,
                      agreed := a1,
                      send := s2,
                      recv := r1,
                      recv_cold := rc
                  },
                owes := b5
            })
        ok (some (Arrived.Row at_),
          { self with rows := t, reports_owed := true })
      else
        let t :=
          row_mut_back (some
            {
              row4
                with
                incarnation :=
                  {
                    row4.incarnation
                      with
                      resend := r,
                      keep_alive_owed := ka,
                      ts_recent := i32,
                      agreed := a1,
                      send := s2,
                      recv := r1,
                      recv_cold := rc
                  },
                owes := b5
            })
        ok (some (Arrived.Row at_), { self with rows := t })
    ) : Result (Option Arrived × Tcp M Bf Rn Rw Ow)) =
      ok (some (Arrived.Row at_), if X.reports.pending then
        { self with rows := row_mut_back (some X), reports_owed := true }
        else { self with rows := row_mut_back (some X) }) := by
  subst hs hi15 ha hseg_q hseg_w
  have hltv : row.incarnation.send.una.val < ack.val := (TcpLayerArrive.uscalar_lt_iff _ _).mp hlt
  refine bind_ok_of _ (ite_ok _ _) ?_
  refine bind_ok_of (TcpEffect.isSynReceived row) ?_ ?_
  · unfold TcpEffect.isSynReceived; cases row.incarnation.state <;> rfl
  refine bind_ok_of c1 ?_ ?_
  · split
    · rename_i hcnd
      simp only [Bool.or_eq_true, decide_eq_true_eq, TcpEffect.isSynReceived_iff] at hcnd
      cases hopen with
      | ackOfSyn _ offered_ok run =>
        rw [TcpEffect.offeredBy_of_no_syn _ seg hnoSyn] at offered_ok
        exact Library.bind_eq_ok.mpr ⟨_, rfl, Library.bind_eq_ok.mpr ⟨_, offered_ok, run⟩⟩
      | kept notDue => exact absurd ⟨hcnd, hltv⟩ notDue
    · rename_i hcnd
      simp only [Bool.or_eq_true, decide_eq_true_eq, TcpEffect.isSynReceived_iff, not_or] at hcnd
      cases hopen with
      | ackOfSyn due _ _ =>
        rcases due.1 with h | h
        · exact absurd h hcnd.1
        · exact absurd h hcnd.2
      | kept _ => rfl
  refine bind_ok_of _ rfl ?_
  refine bind_ok_of off hoff ?_
  refine bind_ok_of _ (ite_ok _ _) ?_
  refine bind_ok_of z hz ?_
  refine bind_ok_of y hy ?_
  refine bind_ok_of (st, w) hw ?_
  rcases hX with ⟨rfl, u, hu, rfl⟩ | ⟨rfl, rfl⟩
  · refine bind_ok_of true rfl ?_
    obtain ⟨tr, rcv, hx⟩ : ∃ tr rcv, tsAfter w seg.stamps =
        { w with incarnation.ts_recent := tr, incarnation.recv_cold := rcv } :=
      ⟨_, _, tsAfter_frame w seg.stamps⟩
    have hts := ts_block w seg.stamps
    rw [hx] at hts hu
    rw [hx]
    have hX : owedAfter ({ w with incarnation.ts_recent := tr, incarnation.recv_cold := rcv } : conn.Conn Bf Rn) u =
        { w with incarnation.ts_recent := tr, incarnation.recv_cold := rcv, owes := if TcpEffect.moreOwed ({ w with incarnation.ts_recent := tr, incarnation.recv_cold := rcv } : conn.Conn Bf Rn) u then true else w.owes } := by
      unfold owedAfter; split <;> rfl
    rw [hX]
    simp only [↓reduceIte]
    refine bind_ok_of (w.incarnation.resend, w.incarnation.keep_alive_owed, tr,
      { w.incarnation.agreed with stamps := w.incarnation.agreed.stamps },
      { w.incarnation.send with fin := w.incarnation.send.fin }, w.incarnation.recv, rcv,
      if TcpEffect.moreOwed ({ w with incarnation.ts_recent := tr, incarnation.recv_cold := rcv } : conn.Conn Bf Rn) u
        then true else w.owes) ?_ ?_
    · refine bind_ok_of _ hts.1 ?_
      refine bind_ok_of _ hts.2 ?_
      refine bind_ok_of u hu ?_
      unfold TcpEffect.moreOwed TcpEffect.finPending TcpEffect.resendOwed TcpEffect.keepAliveOwed
      dsimp only
      cases w.incarnation.send.fin <;> cases w.incarnation.resend <;>
        cases w.incarnation.keep_alive_owed <;>
        simp only [bind_ok, uncurry_apply_pair, ite_ok, Bool.or_false, Bool.or_true, Bool.false_or,
          Bool.true_or, Bool.not_true, Bool.not_false, Bool.not_eq_true', decide_true, decide_false,
          not_true_eq_false, not_false_eq_true, Bool.false_eq_true, ↓reduceIte, Bool.or_assoc]
    · cases w.reports.pending <;> rfl
  · refine bind_ok_of false rfl ?_
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine bind_ok_of (w.incarnation.resend, w.incarnation.keep_alive_owed, w.incarnation.ts_recent,
      w.incarnation.agreed, w.incarnation.send, w.incarnation.recv, w.incarnation.recv_cold,
      w.incarnation.ack_owed || w.owes) ?_ ?_
    · refine bind_ok_of (w.incarnation.ack_owed || w.owes) ?_ rfl
      cases w.incarnation.ack_owed <;> rfl
    · cases w.reports.pending <;> rfl

theorem take_predicted_state_ack_tail (mem : memory.Memory M Bf Rn Rw Ow)
    (self : Tcp M Bf Rn Rw Ow) (row_mut_back : Option (conn.Conn Bf Rn) → Rw) (at_ : Usize)
    (row c1 z y w X : conn.Conn Bf Rn) (s : conn.State) (i15 : conn.Idle) (a : conn.Agreed)
    (now : U64) (seq_wire : U32) (window : U16) (ack off : U64)
    (st : arrive.Step) (seg : arrive.Seg)
    (hs : s = row.incarnation.state) (hi15 : i15 = row.incarnation.idle) (ha : a = row.incarnation.agreed)
    (hseg_q : seg.seq = seq_wire) (hseg_w : seg.window = window)
    (hnoSyn : ((seg.flags &&& arrive.SYN) != 0#u8) = false)
    (hlt : row.incarnation.send.una < ack)
    (hopen : TcpEffect.ArriveAckWithOpened mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := if now > row.now then now else row.now } seg ack c1)
    (hoff : core.convert.num.FromU64U16.from seg.window <<< c1.incarnation.agreed.send_shift = ok off)
    (hz : arrive.Conn.advance_una mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { c1 with
        incarnation.has_rx_ack_window := true, incarnation.last_rx_ack_window := seg.window,
        incarnation.send := { c1.incarnation.send with
          max_window := if off > c1.incarnation.send.max_window then off
            else c1.incarnation.send.max_window } }
      ack seg.stamps = ok z)
    (hy : arrive.Conn.take_window mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst z z.incarnation.recv.next c1.incarnation.send.una ack off =
      ok y)
    (hw : arrive.Conn.after_ack mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst y = ok (st, w))
    (hX : (st = .Go ∧ ∃ u, conn.Conn.unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst (tsAfter w seg.stamps) = ok u ∧
        X = owedAfter (tsAfter w seg.stamps) u) ∨
      (st = .Drop ∧ X = { w with owes := w.incarnation.ack_owed || w.owes })) :
    ∃ host, ((do
      let i29 ← if now > row.now
                  then ok now
                  else ok row.now
      let b3 ←
        match s with
        | conn.State.Closed => ok false
        | conn.State.Listen => ok false
        | conn.State.SynSent => ok false
        | conn.State.SynReceived => ok true
        | conn.State.Established => ok false
        | conn.State.FinWait1 => ok false
        | conn.State.FinWait2 => ok false
        | conn.State.CloseWait => ok false
        | conn.State.Closing => ok false
        | conn.State.LastAck => ok false
        | conn.State.TimeWait => ok false
      let row1 ←
        if b3 || (row.incarnation.send.una = row.incarnation.send.iss)
        then
          do
          let i34 ← lift (core.convert.num.FromU64U16.from window)
          let i35 ← i34 <<< a.send_shift
          arrive.Conn.ack_of_syn
            mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst
            {
              row
                with
                incarnation :=
                  {
                    row.incarnation
                      with
                      state := s, idle := i15, agreed := a
                  },
                now := i29
            } seq_wire i35 ack
        else
          ok
            {
              row
                with
                incarnation :=
                  {
                    row.incarnation
                      with
                      state := s, idle := i15, agreed := a
                  },
                now := i29
            }
      let i30 ← lift (core.convert.num.FromU64U16.from window)
      let offered ← i30 <<< row1.incarnation.agreed.send_shift
      let i31 ←
        if offered > row1.incarnation.send.max_window
        then ok offered
        else ok row1.incarnation.send.max_window
      let row2 ←
        arrive.Conn.advance_una
          mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst
          {
            row1
              with
              incarnation :=
                {
                  row1.incarnation
                    with
                    has_rx_ack_window := true,
                    last_rx_ack_window := window,
                    send :=
                      { row1.incarnation.send with max_window := i31 }
                }
          } ack seg.stamps
      let row3 ←
        arrive.Conn.take_window
          mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row2
          row2.incarnation.recv.next row1.incarnation.send.una ack
          offered
      let (s1, row4) ←
        arrive.Conn.after_ack
          mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row3
      let b4 ←
        match s1 with
        | arrive.Step.Go => ok true
        | arrive.Step.Drop => ok false
        | arrive.Step.Reset _ => ok false
      let (r, ka, i32, a1, s2, r1, rc, b5) ←
        if b4
        then
          do
          let (s3, b6) ←
            match row4.incarnation.agreed.stamps with
            | conn.Stamps.Off => ok (conn.Stamps.Off, false)
            | conn.Stamps.On => ok (conn.Stamps.On, true)
          let (i33, r2, rc1) ←
            if b6
            then
              match seg.stamps with
              | none =>
                ok (row4.incarnation.ts_recent, row4.incarnation.recv,
                  row4.incarnation.recv_cold)
              | some p =>
                do
                let (value, _) := p
                let (i34, rc2) ←
                  if row4.incarnation.recv.next <=
                    row4.incarnation.last_ack_sent
                  then
                    do
                    let b7 ←
                      seq.le32 row4.incarnation.ts_recent value
                    let (i35, i36) ←
                      if b7
                      then ok (value, row4.now)
                      else
                        do
                        let i37 ←
                          seq.sub0 row4.now
                            row4.incarnation.recv_cold.ts_recent_at
                        let i38 ← arrive.TS_IDLE_LIMIT_MS
                        if i37 > i38
                        then ok (value, row4.now)
                        else
                          ok (row4.incarnation.ts_recent,
                            row4.incarnation.recv_cold.ts_recent_at)
                    ok (i35,
                      {
                        row4.incarnation.recv_cold
                          with
                          ts_recent_at := i36
                      })
                  else
                    ok (row4.incarnation.ts_recent,
                      row4.incarnation.recv_cold)
                ok (i34, row4.incarnation.recv, rc2)
            else
              ok (row4.incarnation.ts_recent, row4.incarnation.recv,
                row4.incarnation.recv_cold)
          let i34 ←
            conn.Conn.unsent
              mem.coreconvertAsRefSelf_BufferSliceU8Inst
              mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst
              mem.coreconvertAsMutSelf_RunsSliceRunInst
              {
                row4
                  with
                  incarnation :=
                    {
                      row4.incarnation
                        with
                        ts_recent := i33,
                        agreed :=
                          { row4.incarnation.agreed with stamps := s3 },
                        recv := r2,
                        recv_cold := rc1
                    }
              }
          let (f, b7) ←
            match row4.incarnation.send.fin with
            | conn.Fin.None => ok (conn.Fin.None, true)
            | conn.Fin.Queued => ok (conn.Fin.Queued, false)
            | conn.Fin.Sent _ => ok (row4.incarnation.send.fin, false)
          let (r3, b8) ←
            match row4.incarnation.resend with
            | conn.Resend.No => ok (conn.Resend.No, true)
            | conn.Resend.First => ok (conn.Resend.First, false)
            | conn.Resend.Lost => ok (conn.Resend.Lost, false)
          let (ka1, b9) ←
            match row4.incarnation.keep_alive_owed with
            | conn.KeepAlive.No => ok (conn.KeepAlive.No, false)
            | conn.KeepAlive.Owed => ok (conn.KeepAlive.Owed, true)
          let b10 ←
            if ((((row4.incarnation.ack_owed || (i34 > 0#u64)) || (¬
              b7)) || (¬ b8)) || b9) || (row4.incarnation.send.next =
              row4.incarnation.send.iss)
            then ok true
            else ok row4.owes
          ok (r3, ka1, i33,
            { row4.incarnation.agreed with stamps := s3 },
            { row4.incarnation.send with fin := f }, r2, rc1, b10)
        else
          do
          let b6 ←
            if row4.incarnation.ack_owed
            then ok true
            else ok row4.owes
          ok (row4.incarnation.resend,
            row4.incarnation.keep_alive_owed,
            row4.incarnation.ts_recent, row4.incarnation.agreed,
            row4.incarnation.send, row4.incarnation.recv,
            row4.incarnation.recv_cold, b6)
      if row4.reports.pending
      then
        let t :=
          row_mut_back (some
            {
              row4
                with
                incarnation :=
                  {
                    row4.incarnation
                      with
                      resend := r,
                      keep_alive_owed := ka,
                      ts_recent := i32,
                      agreed := a1,
                      send := s2,
                      recv := r1,
                      recv_cold := rc
                  },
                owes := b5
            })
        ok (some (Arrived.Row at_),
          { self with rows := t, reports_owed := true })
      else
        let t :=
          row_mut_back (some
            {
              row4
                with
                incarnation :=
                  {
                    row4.incarnation
                      with
                      resend := r,
                      keep_alive_owed := ka,
                      ts_recent := i32,
                      agreed := a1,
                      send := s2,
                      recv := r1,
                      recv_cold := rc
                  },
                owes := b5
            })
        ok (some (Arrived.Row at_), { self with rows := t })
    ) : Result (Option Arrived × Tcp M Bf Rn Rw Ow)) = ok (some (Arrived.Row at_), host) ∧
      host = { self with rows := row_mut_back (some X), reports_owed := self.reports_owed || X.reports.pending } := by
  refine ⟨_, take_predicted_state_ack_tail_eq mem self row_mut_back at_ row c1 z y w X s i15 a now seq_wire window
    ack off st seg hs hi15 ha hseg_q hseg_w hnoSyn hlt hopen hoff hz hy hw hX, ?_⟩
  cases X.reports.pending <;> cases self.reports_owed <;> rfl

end TcpLayerTopDataTakePredictedStateAckTail

#print axioms TcpLayerTopDataTakePredictedStateAckTail.take_predicted_state_ack_tail_eq
#print axioms TcpLayerTopDataTakePredictedStateAckTail.take_predicted_state_ack_tail
