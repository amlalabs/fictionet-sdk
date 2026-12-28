import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaInnerTimerFrame
import TcpLayer.Lemmas.Data.Arrive.Core.ArriveNoteUrgentSpec
import TcpLayer.Lemmas.Data.General.Predicted.Open
import TcpLayer.Lemmas.Data.General.Predicted.Open.Ack
import TcpLayer.Lemmas.Data.General.Predicted.Rxw.Keeps
import TcpLayer.Lemmas.Data.General.Predicted.Spec
import TcpLayer.Lemmas.Data.General.Predicted.Window
import TcpLayer.Lemmas.Data.Take.Predicted.Row.TakeWindowReports
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Seq.Le32
import TcpLayer.Effect.Seq.Sub0

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace TcpLayerTopDataTakePredictedRow

open TcpLayerArrive (ok_inj bind_ok_inv uscalar_lt_iff uscalar_le_iff)
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopDataGeneralPredictedSpec TcpLayerTopDataGeneralPredictedOpen

section
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The Timestamps step both writers run: the agreed option, then TS.Recent
as `tsAfter` sets it. -/
theorem ts_block (x : conn.Conn B E) (stamps : Option (U32 × U32)) :
    (match x.agreed.stamps with
      | conn.Stamps.Off => ok (conn.Stamps.Off, false)
      | conn.Stamps.On => ok (conn.Stamps.On, true) : Result (conn.Stamps × Bool)) =
      ok (x.agreed.stamps, stampsOn x.agreed.stamps) ∧
    ((if stampsOn x.agreed.stamps
      then
        match stamps with
        | none =>
          ok (x.ts_recent, x.recv, x.recv_cold)
        | some p =>
          do
          let (value, _) := p
          let (i39, rc1) ←
            if x.recv.next <= x.last_ack_sent
            then
              do
              let b5 ← seq.le32 x.ts_recent value
              let (i40, i41) ←
                if b5
                then ok (value, x.now)
                else
                  do
                  let i42 ←
                    seq.sub0 x.now
                      x.recv_cold.ts_recent_at
                  let i43 ← arrive.TS_IDLE_LIMIT_MS
                  if i42 > i43
                  then ok (value, x.now)
                  else
                    ok (x.ts_recent,
                      x.recv_cold.ts_recent_at)
              ok (i40,
                { x.recv_cold with ts_recent_at := i41 })
            else ok (x.ts_recent, x.recv_cold)
          ok (i39, x.recv, rc1)
      else ok (x.ts_recent, x.recv, x.recv_cold)) :
        Result (U32 × conn.Receiving × conn.RecvCold)) =
      ok ((tsAfter x stamps).ts_recent, x.recv, (tsAfter x stamps).recv_cold) := by
  refine ⟨by cases x.agreed.stamps <;> rfl, ?_⟩
  unfold tsAfter
  cases hs : x.agreed.stamps
  · simp only [stampsOn, Bool.false_eq_true, ↓reduceIte]
  · cases stamps with
    | none => rfl
    | some p =>
      obtain ⟨v, e⟩ := p
      simp only [stampsOn, ↓reduceIte, uncurry_apply_pair, TcpEffect.le32_eq, TcpEffect.sub0_eq, lift, bind_ok,
        arrive.TS_IDLE_LIMIT_MS_eq, decide_eq_true_eq]
      split_ifs <;> simp only [bind_ok, uncurry_apply_pair]

end

variable {M Bf Rn Rw Ow : Type}

/-- `Tcp::take`'s data writer, from its checksum check on, writes the row
`arrive_open` answers on the row at the call's clock (`c1`), and
`arrive_open` answers no reply. The predicted path's guards give `arrive_open`'s
header prediction; its copy into the ring is `Ring::write` (`hwrite`). -/
theorem predicted_data_tail (memoryMemoryInst : memory.Memory M Bf Rn Rw Ow)
    (self1 : Tcp M Bf Rn Rw Ow) (row_mut_back : Option (conn.Conn Bf Rn) → Rw) (at_ : Usize)
    (row c1 X : conn.Conn Bf Rn) (rep : arrive.Reply) (s : conn.State) (i17 : conn.Idle)
    (a : conn.Agreed) (f : conn.Fin) (r : ring.Ring Bf) (now1 : U64) (window : U16)
    (text : Usize) (text64 : U64) (stamps : Option (U32 × U32)) (seg : arrive.Seg)
    (bytes : Slice U8) (n : Usize) (w rm : U64)
    (hs : s = row.state) (hi17 : i17 = row.idle) (ha : a = row.agreed) (hf : f = row.send.fin)
    (hc1 : c1 = { row with now := if now1 > row.now then now1 else row.now })
    (hseg_w : seg.window = window) (hseg_st : seg.stamps = stamps) (hseg_t : seg.text = text)
    (htext64 : text64 = UScalar.cast .U64 text)
    (hst : row.state = .Established) (hfin : row.send.fin = .None) (hid : row.idle = .Off)
    (hka : row.incarnation.last_keep_alive = seq.FAR)
    (hseq : seq.wire row.recv.next = ok seg.seq)
    (hflg : (seg.flags &&& ((((((arrive.SYN ||| arrive.RST) ||| arrive.FIN) ||| arrive.URG) |||
        arrive.ECE) ||| arrive.CWR) ||| arrive.ACK)) = arrive.ACK)
    (hearly : row.early.len = 0#usize) (hsw : row.send.window > 0#u64)
    (hwin : seg.window > 0#u16)
    (hts : seg.stamps.isSome = true ∨ row.agreed.stamps = .Off)
    (hpaws : arrive.Conn.paws_rejects_fields memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
      memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
      memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
      memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst c1 seg.flags seg.stamps = ok false)
    (htpos : text > 0#usize) (hack : seq.wire row.send.una = ok seg.ack)
    (huna : row.send.una ≤ row.send.max)
    (hw : conn.Conn.receive_window memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
      memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
      memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
      memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst row = ok w) (htw : text64 ≤ w)
    (hrm : conn.Conn.room memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
      memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
      memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
      memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst row = ok rm) (htrm : text64 ≤ rm)
    (hshift : row.agreed.send_shift.val ≤ 14)
    (hrlen : r.len = row.recv_buffer.len) (hn : r.len + text = ok n)
    (hwrite : ∀ i15 sl, seg.«at» + seg.text = ok i15 →
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes
        { start := seg.«at», «end» := i15 } = ok sl →
      ring.Ring.write memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
        memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst row.recv_buffer sl =
        ok (text, { r with len := n }))
    (hnext : row.recv.next.val + text.val < seq.LIMIT.val)
    (hgen : arrive.Conn.arrive_open memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
      memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
      memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
      memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst c1 seg bytes = ok (rep, X)) :
    rep = .None ∧ X.reports = row.reports ∧ TcpEffect.waitedRow X = X ∧
    ((do
          let i35 ← if now1 > row.now
                      then ok now1
                      else ok row.now
          let i36 ← lift (core.convert.num.FromU64U16.from window)
          let offered ← i36 <<< a.send_shift
          let i37 ←
            if offered > row.send.max_window
            then ok offered
            else ok row.send.max_window
          let row1 ←
            arrive.Conn.update_window_scaled
              memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
              memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
              memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
              memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst
              {
                row
                  with
                  incarnation.state := s,
                  incarnation.idle := i17,
                  incarnation.has_rx_ack_window := true,
                  incarnation.last_rx_ack_window := window,
                  recovery_exit := none,
                  now := i35,
                  incarnation.agreed := a,
                  incarnation.send :=
                    { row.send with max_window := i37, fin := f },
                  recv_buffer := r
              } row.recv.next row.send.una offered
          let (s2, b4) ←
            match row1.agreed.stamps with
            | conn.Stamps.Off => ok (conn.Stamps.Off, false)
            | conn.Stamps.On => ok (conn.Stamps.On, true)
          let (i38, r1, rc) ←
            if b4
            then
              match stamps with
              | none =>
                ok (row1.ts_recent, row1.recv, row1.recv_cold)
              | some p =>
                do
                let (value, _) := p
                let (i39, rc1) ←
                  if row1.recv.next <= row1.last_ack_sent
                  then
                    do
                    let b5 ← seq.le32 row1.ts_recent value
                    let (i40, i41) ←
                      if b5
                      then ok (value, row1.now)
                      else
                        do
                        let i42 ←
                          seq.sub0 row1.now
                            row1.recv_cold.ts_recent_at
                        let i43 ← arrive.TS_IDLE_LIMIT_MS
                        if i42 > i43
                        then ok (value, row1.now)
                        else
                          ok (row1.ts_recent,
                            row1.recv_cold.ts_recent_at)
                    ok (i40,
                      { row1.recv_cold with ts_recent_at := i41 })
                  else ok (row1.ts_recent, row1.recv_cold)
                ok (i39, row1.recv, rc1)
            else ok (row1.ts_recent, row1.recv, row1.recv_cold)
          let i39 ← row1.recv_buffer.len + text
          let i40 ← r1.next + text64
          let row2 ←
            arrive.Conn.text_taken
              memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
              memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
              memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
              memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst
              {
                row1
                  with
                  changed := true,
                  incarnation.ts_recent := i38,
                  incarnation.agreed := { row1.agreed with stamps := s2 },
                  incarnation.recv := { r1 with next := i40 },
                  recv_buffer := { row1.recv_buffer with len := i39 },
                  incarnation.recv_cold := rc
              }
          if row2.ack_owed
          then
            let t := row_mut_back (some { row2 with owes := true })
            ok (some (Arrived.Row at_), { self1 with rows := t })
          else
            let i41 ←
              conn.Conn.unsent
                memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
                memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
                memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
                memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst
                row2
            let (r2, b5) ←
              match row2.resend with
              | conn.Resend.No => ok (conn.Resend.No, true)
              | conn.Resend.First => ok (conn.Resend.First, false)
              | conn.Resend.Lost => ok (conn.Resend.Lost, false)
            let (ka, b6) ←
              match row2.keep_alive_owed with
              | conn.KeepAlive.No => ok (conn.KeepAlive.No, false)
              | conn.KeepAlive.Owed => ok (conn.KeepAlive.Owed, true)
            if (((i41 > 0#u64) || (¬ b5)) || b6) || (row2.send.next
              = row2.send.iss)
            then
              let t :=
                row_mut_back (some
                  {
                    row2
                      with
                      owes := true,
                      incarnation.resend := r2,
                      incarnation.keep_alive_owed := ka
                  })
              ok (some (Arrived.Row at_), { self1 with rows := t })
            else
              let t :=
                row_mut_back (some
                  { row2 with incarnation.resend := r2, incarnation.keep_alive_owed := ka })
              ok (some (Arrived.Row at_), { self1 with rows := t })
    ) : Result (Option Arrived × Tcp M Bf Rn Rw Ow)) =
      ok (some (Arrived.Row at_), { self1 with rows := row_mut_back (some X) }) := by
  -- the general path's run, step by step
  have hc1st : c1.state = .Established := by rw [hc1]; exact hst
  have hc1recv : c1.recv = row.recv := by rw [hc1]
  obtain ⟨hr, mw, y, i15, sl, taken, buf, nxt, c2, ⟨off, hoff, hmw⟩, windowed, hi15, hsl, hwr, hnxt, htt,
      hL1, hL2⟩ :=
    arrive_open_pred_data_spec _ _ _ _ c1 X rep seg bytes seg.seq seg.ack w rm
      hc1st (by rw [hc1]; exact hfin) (by rw [hc1]; exact hid) (by rw [hc1]; exact hka)
      (by rw [hc1recv]; exact hseq) rfl hflg (by rw [hc1]; exact hearly)
      (by rw [hc1]; exact hsw) hwin (by rw [hc1]; exact hts) hpaws (by rw [hseg_t]; exact htpos)
      (by rw [hc1]; exact hack) rfl (by rw [hc1]; exact huna)
      (by rw [receive_window_congr _ _ _ _ c1 row hc1recv]; exact hw)
      (by rw [hseg_t, ← htext64]; exact htw)
      (by rw [room_congr _ _ _ _ c1 row (by rw [hc1])]; exact hrm)
      (by rw [hseg_t, ← htext64]; exact htrm) (by rw [hc1]; exact hshift) hgen
  refine ⟨hr, ?_⟩
  obtain ⟨hyeq, -⟩ := update_window_out _ _ _ _ (by rw [hc1]; exact hshift) windowed
  have hyrecv : y.recv = row.recv := by rw [hyeq]; exact hc1recv
  have hybuffer : y.recv_buffer = row.recv_buffer := by rw [hyeq, hc1]
  have hwr' := hwrite i15 sl hi15 hsl
  rw [hybuffer, hwr'] at hwr
  obtain ⟨htk, hbuf⟩ := Prod.mk.inj (ok_inj hwr)
  subst htk hbuf
  rw [hyrecv] at hnxt
  let targ : conn.Conn Bf Rn :=
    { (tsAfter y seg.stamps) with
      changed := true
      incarnation.recv := { y.recv with next := nxt }
      recv_buffer := { r with len := n } }
  obtain ⟨c2', hc2', hc2eq, -, -, -, persist, -⟩ := TcpLayerTopDataArriveCore.arrive_text_taken_spec
    memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
    memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
    memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
    memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst targ
  rw [htt] at hc2'; obtain rfl := ok_inj hc2'
  have hnxtv : nxt.val = row.recv.next.val + text.val := by
    rw [TcpLayerArrive.add_ok _ _ _ hnxt, TcpLayerArrive.cast_usize_u64]
  have hc2next : c2.recv.next = nxt := by rw [hc2eq]
  have hnlim : ¬ c2.recv.next >= seq.LIMIT := by
    intro hge; have := (uscalar_le_iff _ _).mp hge; rw [hc2next, hnxtv] at this; omega
  obtain ⟨u, hu, hX⟩ := hL2 hnlim
  subst hX
  refine ⟨?_, ?_, ?_⟩
  · rw [owing_reports, hc2eq]
    show (tsAfter y seg.stamps).reports = row.reports
    rw [tsAfter_reports, hyeq, hc1]
  · have still := tsAfter_waited (TcpLayerTopInv.update_window_waited _ _ _ _ windowed) seg.stamps
    refine owing_waited (TcpLayerTopInv.waitedRow_still still ?_ ?_ ?_ ?_ ?_ ?_ ?_ persist) u <;> rw [hc2eq]
  -- the predicted path's run
  have hoff' : core.convert.num.FromU64U16.from window <<< a.send_shift = ok off := by
    rw [← hseg_w, ha]; rw [hc1] at hoff; exact hoff
  have hmw' : (if off > row.send.max_window then off else row.send.max_window) = mw := by
    rw [hmw, hc1]
  have hupd_g : arrive.Conn.update_window_scaled memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
      memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
      memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
      memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst
      { c1 with incarnation.has_rx_ack_window := true, incarnation.last_rx_ack_window := seg.window, incarnation.send := { c1.send with max_window := mw }, recovery_exit := none }
      c1.recv.next c1.send.una off = ok y := by
    rw [← update_window_eq_scaled _ _ _ _
      { c1 with incarnation.has_rx_ack_window := true, incarnation.last_rx_ack_window := seg.window, incarnation.send := { c1.send with max_window := mw }, recovery_exit := none }
      _ _ off seg.window hoff]; exact windowed
  have hupd := update_window_scaled_recv_buffer _ _ _ _ _ _ r _ _ _ hupd_g
  refine bind_ok_of _ (ite_ok _ _) ?_
  refine bind_ok_of _ rfl ?_
  refine bind_ok_of _ hoff' ?_
  refine bind_ok_of _ (ite_ok _ _) ?_
  refine bind_ok_of ({ y with recv_buffer := r }) ?_ ?_
  · rw [hmw', hs, hi17, ha, hf, ← hseg_w]
    rw [hc1] at hupd
    exact hupd
  -- TS.Recent, the text, `text_taken`
  refine bind_ok_of _ (ts_block ({ y with recv_buffer := r }) stamps).1 ?_
  refine bind_ok_of _ (ts_block ({ y with recv_buffer := r }) stamps).2 ?_
  refine bind_ok_of n hn ?_
  refine bind_ok_of nxt ?_ ?_
  · change y.recv.next + text64 = ok nxt
    rw [hyrecv, htext64]
    exact hnxt
  have harg : ({ y with
      changed := true,
      incarnation.ts_recent := (tsAfter ({ y with recv_buffer := r } : conn.Conn Bf Rn) stamps).ts_recent,
      incarnation.agreed := y.agreed,
      incarnation.recv := { y.recv with next := nxt },
      recv_buffer := { r with len := n },
      incarnation.recv_cold := (tsAfter ({ y with recv_buffer := r } : conn.Conn Bf Rn) stamps).recv_cold } :
        conn.Conn Bf Rn) = targ := by
    rw [tsAfter_recv_buffer]
    simp only [targ]
    rw [hseg_st, tsAfter_frame y stamps]
  have hfast : arrive.Conn.text_taken memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
      memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
      memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
      memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst
      ({ y with
      changed := true,
      incarnation.ts_recent := (tsAfter ({ y with recv_buffer := r } : conn.Conn Bf Rn) stamps).ts_recent,
      incarnation.agreed := y.agreed,
      incarnation.recv := { y.recv with next := nxt },
      recv_buffer := { r with len := n },
      incarnation.recv_cold := (tsAfter ({ y with recv_buffer := r } : conn.Conn Bf Rn) stamps).recv_cold } :
        conn.Conn Bf Rn) = ok c2 := by
    rw [harg]; exact htt
  refine bind_ok_of c2 hfast ?_
  unfold Owing
  cases hao : c2.ack_owed
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
    refine bind_ok_of u hu ?_
    cases hrs : c2.resend <;> cases hka : c2.keep_alive_owed
    all_goals
      simp only [bind_ok, uncurry_apply_pair, resendPending, keepAliveDue, Bool.or_false,
        Bool.or_true, Bool.false_or, Bool.true_or, Bool.not_true, Bool.not_false, decide_true,
        decide_false, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, ↓reduceIte]
    all_goals
      have resend : c2.incarnation.resend = _ := hrs
      have keepAlive : c2.incarnation.keep_alive_owed = _ := hka
      (try split_ifs) <;> simp only [← hao, ← resend, ← keepAlive]
  · simp only [↓reduceIte, Bool.true_or]

/-- `Tcp::take`'s pure ACK writer, from its checksum check on, writes the row
`arrive_open` answers on the row at the call's clock (`c1`), and
`arrive_open` answers no reply. -/
theorem predicted_ack_tail (memoryMemoryInst : memory.Memory M Bf Rn Rw Ow)
    (self1 : Tcp M Bf Rn Rw Ow) (row_mut_back : Option (conn.Conn Bf Rn) → Rw) (at_ : Usize)
    (row c1 X : conn.Conn Bf Rn) (rep : arrive.Reply) (s : conn.State) (i17 : conn.Idle)
    (a : conn.Agreed) (f : conn.Fin) (now1 : U64) (window : U16)
    (stamps : Option (U32 × U32)) (seg : arrive.Seg) (bytes : Slice U8) (ack : U64)
    (hs : s = row.state) (hi17 : i17 = row.idle) (ha : a = row.agreed) (hf : f = row.send.fin)
    (hc1 : c1 = { row with now := if now1 > row.now then now1 else row.now })
    (hseg_w : seg.window = window) (hseg_st : seg.stamps = stamps)
    (hst : row.state = .Established) (hfin : row.send.fin = .None) (hid : row.idle = .Off)
    (hka : row.incarnation.last_keep_alive = seq.FAR)
    (hseq : seq.wire row.recv.next = ok seg.seq)
    (hflg : (seg.flags &&& ((((((arrive.SYN ||| arrive.RST) ||| arrive.FIN) ||| arrive.URG) |||
        arrive.ECE) ||| arrive.CWR) ||| arrive.ACK)) = arrive.ACK)
    (hearly : row.early.len = 0#usize) (hsw : row.send.window > 0#u64)
    (hwin : seg.window > 0#u16)
    (hts : seg.stamps.isSome = true ∨ row.agreed.stamps = .Off)
    (hpaws : arrive.Conn.paws_rejects_fields memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
      memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
      memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
      memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst c1 seg.flags seg.stamps = ok false)
    (htz : ¬ seg.text > 0#usize)
    (hlift : seq.lift_seq row.send.una seg.ack = ok ack)
    (hlt : row.send.una < ack) (hle : ack ≤ row.send.max)
    (hshift : row.agreed.send_shift.val ≤ 14)
    (hnext : row.recv.next.val < seq.LIMIT.val)
    -- what `advance_una` needs of the row
    (lwB : PoolProofs.Lawful memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
      memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst)
    (lwE : PoolProofs.Lawful memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
      memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst)
    (hcms : TcpLayerTopInv.ColdMaskSound row) (hsend_buf : TcpLayerTopInv.RingWf lwB row.send_buffer)
    (hflightWf : TcpLayerTopInv.RowFlightWf lwE row)
    (hsacked : TcpLayerSackInv.RunsInv lwE row.sacked (row.send.una.val + 1) row.send.max.val)
    (hiss_lo : seq.CYCLE.val ≤ row.send.iss.val) (hiss_una : row.send.iss.val ≤ row.send.una.val)
    (hmax_lim : row.send.max.val < seq.LIMIT.val)
    (hflight : row.send.max.val - row.send.una.val ≤ 1073741826)
    (hcong : TcpLayerTopInv.CongestionWf row.congestion row.cc.cubic)
    (hrtt_v : (RttProofs.config row.rtt_config).Valid) (hrtt_b : (RttProofs.tcp row.rtt).Bounded)
    (hgen : arrive.Conn.arrive_open memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
      memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
      memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
      memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst c1 seg bytes = ok (rep, X)) :
    rep = .None ∧ X.reports = row.reports ∧ TcpEffect.waitedRow X = X ∧
    ((do
          let i32 ← if now1 > row.now
                      then ok now1
                      else ok row.now
          let i33 ← lift (core.convert.num.FromU64U16.from window)
          let offered ← i33 <<< a.send_shift
          let i34 ←
            if offered > row.send.max_window
            then ok offered
            else ok row.send.max_window
          let row1 ←
            arrive.Conn.advance_una
              memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
              memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
              memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
              memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst
              {
                row
                  with
                  incarnation.state := s,
                  incarnation.idle := i17,
                  incarnation.has_rx_ack_window := true,
                  incarnation.last_rx_ack_window := window,
                  now := i32,
                  incarnation.agreed := a,
                  incarnation.send :=
                    { row.send with max_window := i34, fin := f }
              } ack stamps
          let row2 ←
            arrive.Conn.take_window
              memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
              memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
              memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
              memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst
              row1 row1.recv.next row.send.una ack offered
          let (s1, b4) ←
            match row2.agreed.stamps with
            | conn.Stamps.Off => ok (conn.Stamps.Off, false)
            | conn.Stamps.On => ok (conn.Stamps.On, true)
          let (i35, r, rc) ←
            if b4
            then
              match stamps with
              | none =>
                ok (row2.ts_recent, row2.recv, row2.recv_cold)
              | some p =>
                do
                let (value, _) := p
                let (i36, rc1) ←
                  if row2.recv.next <= row2.last_ack_sent
                  then
                    do
                    let b5 ← seq.le32 row2.ts_recent value
                    let (i37, i38) ←
                      if b5
                      then ok (value, row2.now)
                      else
                        do
                        let i39 ←
                          seq.sub0 row2.now
                            row2.recv_cold.ts_recent_at
                        let i40 ← arrive.TS_IDLE_LIMIT_MS
                        if i39 > i40
                        then ok (value, row2.now)
                        else
                          ok (row2.ts_recent,
                            row2.recv_cold.ts_recent_at)
                    ok (i37,
                      { row2.recv_cold with ts_recent_at := i38 })
                  else ok (row2.ts_recent, row2.recv_cold)
                ok (i36, row2.recv, rc1)
            else ok (row2.ts_recent, row2.recv, row2.recv_cold)
          let i36 ←
            conn.Conn.unsent
              memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
              memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
              memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
              memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst
              {
                row2
                  with
                  incarnation.ts_recent := i35,
                  incarnation.agreed := { row2.agreed with stamps := s1 },
                  incarnation.recv := r,
                  incarnation.recv_cold := rc
              }
          let (r1, b5) ←
            match row2.resend with
            | conn.Resend.No => ok (conn.Resend.No, true)
            | conn.Resend.First => ok (conn.Resend.First, false)
            | conn.Resend.Lost => ok (conn.Resend.Lost, false)
          let (ka, b6) ←
            match row2.keep_alive_owed with
            | conn.KeepAlive.No => ok (conn.KeepAlive.No, false)
            | conn.KeepAlive.Owed => ok (conn.KeepAlive.Owed, true)
          if (((row2.ack_owed || (i36 > 0#u64)) || (¬ b5)) || b6) ||
            (row2.send.next = row2.send.iss)
          then
            let t :=
              row_mut_back (some
                {
                  row2
                    with
                    owes := true,
                    incarnation.resend := r1,
                    incarnation.keep_alive_owed := ka,
                    incarnation.ts_recent := i35,
                    incarnation.agreed := { row2.agreed with stamps := s1 },
                    incarnation.recv := r,
                    incarnation.recv_cold := rc
                })
            ok (some (Arrived.Row at_), { self1 with rows := t })
          else
            let t :=
              row_mut_back (some
                {
                  row2
                    with
                    incarnation.resend := r1,
                    incarnation.keep_alive_owed := ka,
                    incarnation.ts_recent := i35,
                    incarnation.agreed := { row2.agreed with stamps := s1 },
                    incarnation.recv := r,
                    incarnation.recv_cold := rc
                })
            ok (some (Arrived.Row at_), { self1 with rows := t })
    ) : Result (Option Arrived × Tcp M Bf Rn Rw Ow)) =
      ok (some (Arrived.Row at_), { self1 with rows := row_mut_back (some X) }) := by
  have hc1st : c1.state = .Established := by rw [hc1]; exact hst
  have hc1recv : c1.recv = row.recv := by rw [hc1]
  have hadv : ∀ (mw : U64) (z : conn.Conn Bf Rn), arrive.Conn.advance_una
      memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
      memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
      memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
      memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst
      { c1 with incarnation.has_rx_ack_window := true, incarnation.last_rx_ack_window := seg.window, incarnation.send := { c1.send with max_window := mw } }
      ack seg.stamps = ok z → z.agreed = c1.incarnation.agreed :=
    fun mw z hz => (TcpLayerTopDataGeneralPredictedRxw.advance_una_keeps _ _ _ _ _ z ack seg.stamps hz).2.2.2.2.2.1
  obtain ⟨hr, off, mw, z, y, hoff, hmw, hz, hy, hL1, hL2⟩ :=
    TcpLayerTopDataGeneralPredictedOpenAck.arrive_open_pred_ack_spec _ _ _ _ c1 X rep seg bytes
      seg.seq ack hc1st (by rw [hc1]; exact hfin) (by rw [hc1]; exact hid) (by rw [hc1]; exact hka)
      (by rw [hc1recv]; exact hseq) rfl hflg (by rw [hc1]; exact hearly)
      (by rw [hc1]; exact hsw) hwin (by rw [hc1]; exact hts) hpaws htz
      (by rw [hc1]; exact hlift) (by rw [hc1]; exact hlt) (by rw [hc1]; exact hle)
      (by rw [hc1]; exact hshift) hadv hgen
  refine ⟨hr, ?_⟩
  obtain ⟨-, -, -, -, hzrecv, -, -⟩ :=
    TcpLayerTopDataGeneralPredictedRxw.advance_una_keeps _ _ _ _ _ z ack seg.stamps hz
  obtain ⟨-, -, -, -, hyrecv, -, -⟩ :=
    TcpLayerTopDataGeneralPredictedWindow.take_window_frame _ _ _ _ _ _ _ _ _ _ hy
  have hyrecv' : y.recv = row.recv := hyrecv.trans (hzrecv.trans hc1recv)
  have hnlim : ¬ y.recv.next >= seq.LIMIT := by
    intro hge; have := (uscalar_le_iff _ _).mp hge; rw [hyrecv'] at this; omega
  obtain ⟨u, hu, hX⟩ := hL2 hnlim
  subst hX
  refine ⟨?_, owing_waited (tsAfter_waited (TcpLayerTopInv.take_window_waited _ _ _ _ hy) _) u, ?_⟩
  · rw [owing_reports, tsAfter_reports,
      take_window_reports _ _ _ _ _ _ _ _ _ _ hy]
    rw [TcpLayerTopDataGeneralPredictedSpec.advance_una_eq] at hz
    have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
    have hlimv : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
    have hltv : row.send.una.val < ack.val := (uscalar_lt_iff _ _).mp hlt
    have hlev : ack.val ≤ row.send.max.val := (uscalar_le_iff _ _).mp hle
    have hpow : 4294967296 ≤ 2 ^ UScalarTy.Usize.numBits := by
      simp only [UScalarTy.numBits]
      rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> norm_num
    obtain ⟨c', hc', -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
        -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
        -, -, -, -, -, -, -, hrep, -⟩ :=
      TcpLayerTopCloseArriveUnaSpec.advance_una_inner_total_spec _ _ _ _ lwB lwE
        { c1 with incarnation.has_rx_ack_window := true, incarnation.last_rx_ack_window := seg.window, incarnation.send := { c1.send with max_window := mw }, recovery_exit := none }
        ack seg.stamps false (by rw [hc1]; exact hcms) (by rw [hc1]; exact hsend_buf)
        (by rw [hc1]; exact hflightWf) (by rw [hc1]; exact hsacked) (by rw [hc1]; exact hiss_lo)
        (by rw [hc1]; show row.send.iss.val < seq.LIMIT.val; omega)
        (by rw [hc1]; exact hiss_una) (by rw [hc1]; exact hltv) (by rw [hc1]; exact hlev)
        (by rw [hc1]; show row.send.max.val ≤ seq.LIMIT.val; omega)
        (by rw [hc1]; exact hcong) (by rw [hc1]; exact hrtt_v) (by rw [hc1]; exact hrtt_b)
        (by
          rw [hc1]
          change min ack.val (match row.send.fin with
            | .None | .Queued => seq.FAR.val | .Sent position => position.val) -
              max row.send.una.val (row.send.iss.val + 1) < 2 ^ UScalarTy.Usize.numBits
          rw [hfin]
          have cap : min ack.val seq.FAR.val ≤ row.send.max.val := (Nat.min_le_left _ _).trans hlev
          have base := Nat.le_max_left row.send.una.val (row.send.iss.val + 1)
          omega)
    rw [hz] at hc'; obtain rfl := ok_inj hc'
    rw [hrep, hc1]
  have hoff' : core.convert.num.FromU64U16.from window <<< a.send_shift = ok off := by
    rw [← hseg_w, ha]; rw [hc1] at hoff; exact hoff
  have hmw' : (if off > row.send.max_window then off else row.send.max_window) = mw := by
    rw [hmw, hc1]
  refine bind_ok_of _ (ite_ok _ _) ?_
  refine bind_ok_of _ rfl ?_
  refine bind_ok_of _ hoff' ?_
  refine bind_ok_of _ (ite_ok _ _) ?_
  refine bind_ok_of z ?_ ?_
  · rw [hmw', hs, hi17, ha, hf, ← hseg_w, ← hseg_st]
    rw [hc1] at hz
    exact hz
  refine bind_ok_of y ?_ ?_
  · rw [hc1] at hy
    exact hy
  refine bind_ok_of _ (ts_block y stamps).1 ?_
  refine bind_ok_of _ (ts_block y stamps).2 ?_
  have hT : ({ y with incarnation.ts_recent := (tsAfter y stamps).ts_recent, incarnation.agreed := y.agreed, incarnation.recv := y.recv, incarnation.recv_cold := (tsAfter y stamps).recv_cold } : conn.Conn Bf Rn) =
      tsAfter y seg.stamps := by
    rw [hseg_st, tsAfter_frame y stamps]
  have hu' : conn.Conn.unsent memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
      memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
      memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
      memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst
      ({ y with incarnation.ts_recent := (tsAfter y stamps).ts_recent, incarnation.agreed := y.agreed, incarnation.recv := y.recv, incarnation.recv_cold := (tsAfter y stamps).recv_cold } : conn.Conn Bf Rn) = ok u := by
    rw [hT]; exact hu
  refine bind_ok_of u hu' ?_
  have hT2 := tsAfter_frame y stamps
  rw [← hseg_st] at hT2
  unfold Owing
  rw [hT2]
  rw [hseg_st]
  cases hrs : y.resend <;> cases hka : y.keep_alive_owed
  all_goals
    simp only [bind_ok, uncurry_apply_pair, resendPending, keepAliveDue, Bool.or_false,
      Bool.or_true, Bool.false_or, Bool.true_or, Bool.not_true, Bool.not_false, decide_true,
      decide_false, Bool.false_eq_true, not_true_eq_false, not_false_eq_true, ↓reduceIte]
  all_goals (try split_ifs) <;> simp only [← hrs, ← hka]

end TcpLayerTopDataTakePredictedRow

#print axioms TcpLayerTopDataTakePredictedRow.predicted_data_tail
#print axioms TcpLayerTopDataTakePredictedRow.predicted_ack_tail
