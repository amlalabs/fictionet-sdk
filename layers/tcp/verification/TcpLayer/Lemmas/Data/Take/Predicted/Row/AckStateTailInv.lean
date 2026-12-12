import FictionetLayerTcp
import TcpLayer.Lemmas.Data.Take.Predicted.Row.AckStateTail

/-! # The tail of `Tcp::take_predicted_state_ack`, read backwards (`TcpLayerTopDataTakePredictedStateAckTail`)

`take_predicted_state_ack_tail_inv`: when the pure-ACK branch's tail answers, each
of the steps it makes answered: the row after `ack_of_syn` when due, the
offered window, `advance_una`, `take_window` and `after_ack`. These are the
steps `arrive_open_general_ack_state` composes into the general path's run.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedVariables false

namespace TcpLayerTopDataTakePredictedStateAckTail

open TcpLayerArrive (ok_inj)

variable {M Bf Rn Rw Ow : Type}

theorem take_predicted_state_ack_tail_inv (mem : memory.Memory M Bf Rn Rw Ow)
    (self : Tcp M Bf Rn Rw Ow) (row_mut_back : Option (conn.Conn Bf Rn) → Rw) (at_ : Usize)
    (row : conn.Conn Bf Rn) (s : conn.State) (i15 : conn.Idle) (a : conn.Agreed)
    (now : U64) (seq_wire : U32) (window : U16) (ack : U64)
    (seg : arrive.Seg)
    (hs : s = row.incarnation.state) (hi15 : i15 = row.incarnation.idle) (ha : a = row.incarnation.agreed)
    (hseg_q : seg.seq = seq_wire) (hseg_w : seg.window = window)
    (hlt : row.incarnation.send.una < ack)
    {R : Option Arrived × Tcp M Bf Rn Rw Ow}
    (hT : ((do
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
            } seq_wire window ack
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
    ) : Result (Option Arrived × Tcp M Bf Rn Rw Ow)) = ok R) :
    ∃ (c1 : conn.Conn Bf Rn) (off : U64) (z y : conn.Conn Bf Rn) (st : arrive.Step)
      (w : conn.Conn Bf Rn),
      TcpEffect.ArriveAckWithOpened mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        { row with now := if now > row.now then now else row.now } seg ack c1 ∧
      core.convert.num.FromU64U16.from seg.window <<< c1.incarnation.agreed.send_shift = ok off ∧
      arrive.Conn.advance_una mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        { c1 with
          incarnation.has_rx_ack_window := true, incarnation.last_rx_ack_window := seg.window,
          incarnation.send := { c1.incarnation.send with
            max_window := if off > c1.incarnation.send.max_window then off
              else c1.incarnation.send.max_window } }
        ack seg.stamps = ok z ∧
      arrive.Conn.take_window mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst z z.incarnation.recv.next c1.incarnation.send.una ack off =
        ok y ∧
      arrive.Conn.after_ack mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst y = ok (st, w) ∧
      ∀ X : conn.Conn Bf Rn,
        ((st = .Go ∧ ∃ u, conn.Conn.unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst
            (TcpLayerTopDataGeneralPredictedSpec.tsAfter w seg.stamps) = ok u ∧
            X = TcpLayerTopDataGeneralPredictedAckState.owedAfter
              (TcpLayerTopDataGeneralPredictedSpec.tsAfter w seg.stamps) u) ∨
          (st = .Drop ∧ X = { w with owes := w.incarnation.ack_owed || w.owes })) →
        R = (some (Arrived.Row at_), if X.reports.pending then
          { self with rows := row_mut_back (some X), reports_owed := true }
          else { self with rows := row_mut_back (some X) }) := by
  subst hs hi15 ha hseg_q hseg_w
  have hT0 := hT
  have hltv : row.incarnation.send.una.val < ack.val := (TcpLayerArrive.uscalar_lt_iff _ _).mp hlt
  obtain ⟨i29, hi29, hT⟩ := Library.bind_ok_inv hT
  have hi29' : i29 = if now > row.now then now else row.now := by
    by_cases hc : now > row.now
    · simp only [hc, ↓reduceIte] at hi29 ⊢; exact (ok_inj hi29).symm
    · simp only [hc, ↓reduceIte] at hi29 ⊢; exact (ok_inj hi29).symm
  subst hi29'
  obtain ⟨b3, hb3, hT⟩ := Library.bind_ok_inv hT
  have hb3' : b3 = TcpEffect.isSynReceived row := by
    unfold TcpEffect.isSynReceived; cases hs : row.incarnation.state <;> simp only [hs] at hb3 <;>
      exact (ok_inj hb3).symm
  subst hb3'
  obtain ⟨c1, hc1, hT⟩ := Library.bind_ok_inv hT
  have hopen : TcpEffect.ArriveAckWithOpened mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := if now > row.now then now else row.now } seg ack c1 := by
    split at hc1
    · rename_i hcnd
      simp only [Bool.or_eq_true, decide_eq_true_eq, TcpEffect.isSynReceived_iff] at hcnd
      exact .ackOfSyn ⟨hcnd, hltv⟩ hc1
    · rename_i hcnd
      simp only [Bool.or_eq_true, decide_eq_true_eq, TcpEffect.isSynReceived_iff, not_or] at hcnd
      rw [← ok_inj hc1]
      exact .kept (fun due => by rcases due.1 with h | h <;> [exact hcnd.1 h; exact hcnd.2 h])
  obtain ⟨i30, hi30, hT⟩ := Library.bind_ok_inv hT
  obtain ⟨off, hoff, hT⟩ := Library.bind_ok_inv hT
  obtain ⟨i31, hi31, hT⟩ := Library.bind_ok_inv hT
  have hi31' : i31 = if off > c1.incarnation.send.max_window then off
      else c1.incarnation.send.max_window := by
    by_cases hc : off > c1.incarnation.send.max_window
    · simp only [hc, ↓reduceIte] at hi31 ⊢; exact (ok_inj hi31).symm
    · simp only [hc, ↓reduceIte] at hi31 ⊢; exact (ok_inj hi31).symm
  subst hi31'
  obtain ⟨z, hz, hT⟩ := Library.bind_ok_inv hT
  obtain ⟨y, hy, hT⟩ := Library.bind_ok_inv hT
  obtain ⟨⟨st, w⟩, hw, -⟩ := Library.bind_ok_inv hT
  obtain rfl := ok_inj hi30
  refine ⟨c1, off, z, y, st, w, hopen, hoff, hz, hy, hw, fun X hX => ?_⟩
  have e := take_predicted_state_ack_tail_eq mem self row_mut_back at_ row c1 z y w X row.incarnation.state
    row.incarnation.idle row.incarnation.agreed now seg.seq seg.window ack off st seg rfl rfl rfl rfl rfl
    hlt hopen hoff hz hy hw hX
  exact ok_inj (hT0.symm.trans e)

end TcpLayerTopDataTakePredictedStateAckTail
