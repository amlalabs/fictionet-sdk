import TcpLayer.Lemmas.Data.General.Predicted.Open
import TcpLayer.Lemmas.Data.General.Predicted.Open.Ack
import TcpLayer.Lemmas.Data.General.Predicted
import TcpLayer.Lemmas.Data.Take.Fast.Decode
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner
import TcpLayer.Lemmas.Data.Arrive.Text
/-! # `Tcp::take`'s header-predicted writers write `arrive_open`'s row (`TcpLayerTopDataTakeFastRow`)

After its checksum checks, `Tcp::take`'s header-predicted branch
(layers/tcp/src/lib.rs) writes the row itself; the general path hands the
same segment to `Conn::arrive_open` (arrive.rs), whose header-predicted
branches write it there. The two run the same steps in a different order:
`Tcp::take` copies the text into the ring before it checks the checksum and
calls `update_window_scaled` with the scaled window where `arrive_open`
calls `update_window` with the field.

* `fast_data_tail`: the data writer (text acknowledging exactly SND.UNA)
  writes the row `arrive_open` answers on the row at the call's clock, and
  `arrive_open` answers no reply.
* `fast_ack_tail`: the same for the pure ACK writer (no text, SND.UNA <
  SEG.ACK <= SND.MAX).
* Both also give that `arrive_open`'s row keeps the reports of the row it ran
  on, so the reports the general path owes are already owed.
* `paws_mono`: PAWS keeps at the later clock (the general path ticks the row
  to the call's clock first) a segment it kept at the row's own clock.

Each takes `arrive_open`'s run and the facts the fast path's guards give, and
states the fast path's own steps from the checksum check on, as
layers/tcp/src/lib.rs translates them.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace TcpLayerTopDataTakeFastRow

open TcpLayerArrive (ok_inj bind_ok_inv uscalar_lt_iff uscalar_le_iff)
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopDataGeneralPredictedSpec TcpLayerTopDataGeneralPredictedOpen

/-- A bind whose first step answers `a` runs its rest on `a`. -/
theorem bind_ok_of {α β : Type} {m : Result α} {k : α → Result β} (a : α) {b : β}
    (hm : m = ok a) (hk : k a = ok b) : (do let x ← m; k x) = ok b := by
  rw [hm, bind_ok]; exact hk

theorem ite_ok {α : Type} {p : Prop} [Decidable p] (a b : α) :
    (if p then ok a else ok b : Result α) = ok (if p then a else b) := by
  split <;> rfl

theorem from_u16 (w : U16) : core.convert.num.FromU64U16.from w = UScalar.cast .U64 w :=
  UScalar.eq_of_val_eq (by
    rw [core.convert.num.FromU64U16.from_val_eq, UScalar.cast_val_eq]
    have : w.val < 65536 := w.bv.isLt
    simp only [UScalarTy.numBits]; omega)

section
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- `update_window` with the field is `update_window_scaled` with the field
scaled. -/
theorem update_window_eq_scaled (x : conn.Conn B E) (p a off : U64) (f : U16)
    (hoff : core.convert.num.FromU64U16.from f <<< x.agreed.send_shift = ok off) :
    arrive.Conn.update_window iR iM eR eM x p a f =
      arrive.Conn.update_window_scaled iR iM eR eM x p a off := by
  unfold arrive.Conn.update_window
  rw [from_u16] at hoff
  simp only [lift, bind_ok, hoff]

/-- `update_window_scaled` reads and writes only the send side. -/
theorem update_window_scaled_recv_buffer (x y : conn.Conn B E) (buffer : ring.Ring B) (p a w : U64)
    (h : arrive.Conn.update_window_scaled iR iM eR eM x p a w = ok y) :
    arrive.Conn.update_window_scaled iR iM eR eM { x with recv_buffer := buffer } p a w =
      ok { y with recv_buffer := buffer } := by
  unfold arrive.Conn.update_window_scaled at h ⊢
  obtain ⟨i, hi, h⟩ := bind_ok_inv h
  obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
  obtain ⟨d, hd, h⟩ := bind_ok_inv h
  obtain ⟨nw, hnw, h⟩ := bind_ok_inv h
  simp only [hi, hi1, bind_ok, hd]
  rw [hnw, bind_ok]
  cases nw
  · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢; rw [← ok_inj h]
  · simp only [↓reduceIte] at h ⊢; rw [← ok_inj h]

/-- TS.Recent's update reads no octet of the receive ring. -/
theorem tsAfter_recv_buffer (x : conn.Conn B E) (buffer : ring.Ring B) (st : Option (U32 × U32)) :
    tsAfter { x with recv_buffer := buffer } st = { tsAfter x st with recv_buffer := buffer } := by
  unfold tsAfter
  cases x.agreed.stamps <;> cases st <;> try rfl
  rename_i p; obtain ⟨v, e⟩ := p
  dsimp only
  split_ifs <;> rfl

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
      simp only [stampsOn, ↓reduceIte, uncurry_apply_pair, seq.le32, seq.sub0, lift, bind_ok,
        TcpLayerArrive.ts_idle_limit_ms_eq, decide_eq_true_eq]
      split_ifs <;> simp only [bind_ok, uncurry_apply_pair]

end

/-- PAWS keeps a segment at a later clock if it kept it at an earlier one:
the idle allowance only grows with the clock. -/
theorem paws_mono {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (x : conn.Conn B E) (n : U64) (flags : U8) (st : Option (U32 × U32)) (hn : x.now.val ≤ n.val)
    (h : arrive.Conn.paws_rejects_fields iR iM eR eM x flags st = ok false) :
    arrive.Conn.paws_rejects_fields iR iM eR eM { x with now := n } flags st = ok false := by
  unfold arrive.Conn.paws_rejects_fields at h ⊢
  rw [TcpLayerTopDataArriveText.arrive_has_spec, bind_ok] at h ⊢
  split
  · rfl
  rename_i hrst
  simp only [hrst, Bool.false_eq_true, ↓reduceIte] at h
  cases hs : x.agreed.stamps
  · simp only [hs, bind_ok, Bool.false_eq_true, ↓reduceIte]
  simp only [hs, bind_ok, ↓reduceIte] at h ⊢
  cases st with
  | none => rfl
  | some p =>
    obtain ⟨v, e⟩ := p
    simp only [uncurry_apply_pair] at h ⊢
    obtain ⟨b2, hb2⟩ : ∃ b, seq.lt32 v x.ts_recent = ok b := by
      unfold seq.lt32; simp only [lift, bind_ok]; exact ⟨_, rfl⟩
    rw [hb2, bind_ok] at h ⊢
    cases b2
    · rfl
    simp only [↓reduceIte, TcpLayerArrive.ts_idle_limit_ms_eq, bind_ok] at h ⊢
    obtain ⟨d1, hd1, hd1v⟩ := ok_of_spec (TcpLayerAcceptable.sub0_spec x.now x.recv_cold.ts_recent_at)
    obtain ⟨d2, hd2, hd2v⟩ := ok_of_spec (TcpLayerAcceptable.sub0_spec n x.recv_cold.ts_recent_at)
    rw [hd1, bind_ok] at h
    rw [hd2, bind_ok]
    have h1 : ¬ d1.val ≤ (2073600000#u64 : U64).val := by
      intro hle; have := ok_inj h; simp only [decide_eq_false_iff_not] at this
      exact this ((uscalar_le_iff _ _).mpr hle)
    have h2 : ¬ d2 ≤ 2073600000#u64 := by
      intro hle; have := (uscalar_le_iff _ _).mp hle; omega
    simp [h2]

/-! ## What the header-predicted branches leave of the reports -/

section reports
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

theorem update_window_scaled_reports (x y : conn.Conn B E) (p a w : U64)
    (h : arrive.Conn.update_window_scaled iR iM eR eM x p a w = ok y) : y.reports = x.reports := by
  rcases TcpLayerTopDataGeneralPredictedWindow.update_window_scaled_cases iR iM eR eM x y p a w h with
    e | e <;> subst e <;> rfl

/-- `take_window` leaves the reports. -/
theorem take_window_reports (x y : conn.Conn B E) (p u a w : U64)
    (h : arrive.Conn.take_window iR iM eR eM x p u a w = ok y) : y.reports = x.reports := by
  unfold arrive.Conn.take_window at h
  obtain ⟨y1, hy1, h⟩ := bind_ok_inv h
  have h1 := update_window_scaled_reports iR iM eR eM x y1 p a w hy1
  split at h
  · obtain ⟨i, -, h⟩ := bind_ok_inv h
    obtain ⟨i1, -, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, hcm, fields, -⟩ := TcpLayerTopCloseArriveSyncSpec.zwp_acked_frame_spec iR iM eR eM
        { y1 with incarnation.send := { y1.send with window := i1 } }
      rw [hcm] at h
      rw [← ok_inj h, fields]; exact h1
    · rw [← ok_inj h]; exact h1
  · rw [← ok_inj h]; exact h1

/-- `Owing` and `tsAfter` leave the reports. -/
theorem owing_reports (c : conn.Conn B E) (u : U64) : (Owing c u).reports = c.reports := by
  unfold Owing; split <;> rfl

theorem tsAfter_reports (x : conn.Conn B E) (st : Option (U32 × U32)) :
    (tsAfter x st).reports = x.reports := by
  rw [tsAfter_frame]

end reports


/-- `Tcp::take`'s data writer, from its checksum check on, writes the row
`arrive_open` answers on the row at the call's clock (`c1`), and
`arrive_open` answers no reply. The fast path's guards give `arrive_open`'s
header prediction; its copy into the ring is `Ring::write` (`hwrite`). -/
theorem fast_data_tail {M Bf Rn Rw Ow : Type} (memoryMemoryInst : memory.Memory M Bf Rn Rw Ow)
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
    rep = .None ∧ X.reports = row.reports ∧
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
            ok (Arrived.Row at_, { self1 with rows := t })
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
              ok (Arrived.Row at_, { self1 with rows := t })
            else
              let t :=
                row_mut_back (some
                  { row2 with incarnation.resend := r2, incarnation.keep_alive_owed := ka })
              ok (Arrived.Row at_, { self1 with rows := t })
    ) : Result (Arrived × Tcp M Bf Rn Rw Ow)) =
      ok (Arrived.Row at_, { self1 with rows := row_mut_back (some X) }) := by
  -- the general path's run, step by step
  have hc1st : c1.state = .Established := by rw [hc1]; exact hst
  have hc1recv : c1.recv = row.recv := by rw [hc1]
  obtain ⟨hr, mw, y, i15, sl, taken, buf, nxt, c2, ⟨off, hoff, hmw⟩, hy, hi15, hsl, hwr, hnxt, htt,
      hL1, hL2⟩ :=
    arrive_open_pred_data_spec _ _ _ _ c1 X rep seg bytes seg.seq seg.ack w rm
      hc1st (by rw [hc1]; exact hfin) (by rw [hc1]; exact hid)
      (by rw [hc1recv]; exact hseq) rfl hflg (by rw [hc1]; exact hearly)
      (by rw [hc1]; exact hsw) hwin (by rw [hc1]; exact hts) hpaws (by rw [hseg_t]; exact htpos)
      (by rw [hc1]; exact hack) rfl (by rw [hc1]; exact huna)
      (by rw [receive_window_congr _ _ _ _ c1 row hc1recv]; exact hw)
      (by rw [hseg_t, ← htext64]; exact htw)
      (by rw [room_congr _ _ _ _ c1 row (by rw [hc1])]; exact hrm)
      (by rw [hseg_t, ← htext64]; exact htrm) (by rw [hc1]; exact hshift) hgen
  refine ⟨hr, ?_⟩
  obtain ⟨hyeq, -⟩ := update_window_out _ _ _ _ (by rw [hc1]; exact hshift) hy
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
  obtain ⟨c2', hc2', hc2eq, -⟩ := TcpLayerTopDataArriveCore.arrive_text_taken_spec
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
  refine ⟨?_, ?_⟩
  · rw [owing_reports, hc2eq]
    show (tsAfter y seg.stamps).reports = row.reports
    rw [tsAfter_reports, hyeq, hc1]
  -- the fast path's run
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
      _ _ off seg.window hoff]; exact hy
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
theorem fast_ack_tail {M Bf Rn Rw Ow : Type} (memoryMemoryInst : memory.Memory M Bf Rn Rw Ow)
    (self1 : Tcp M Bf Rn Rw Ow) (row_mut_back : Option (conn.Conn Bf Rn) → Rw) (at_ : Usize)
    (row c1 X : conn.Conn Bf Rn) (rep : arrive.Reply) (s : conn.State) (i17 : conn.Idle)
    (a : conn.Agreed) (f : conn.Fin) (now1 : U64) (window : U16)
    (stamps : Option (U32 × U32)) (seg : arrive.Seg) (bytes : Slice U8) (ack : U64)
    (hs : s = row.state) (hi17 : i17 = row.idle) (ha : a = row.agreed) (hf : f = row.send.fin)
    (hc1 : c1 = { row with now := if now1 > row.now then now1 else row.now })
    (hseg_w : seg.window = window) (hseg_st : seg.stamps = stamps)
    (hst : row.state = .Established) (hfin : row.send.fin = .None) (hid : row.idle = .Off)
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
    rep = .None ∧ X.reports = row.reports ∧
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
            ok (Arrived.Row at_, { self1 with rows := t })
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
            ok (Arrived.Row at_, { self1 with rows := t })
    ) : Result (Arrived × Tcp M Bf Rn Rw Ow)) =
      ok (Arrived.Row at_, { self1 with rows := row_mut_back (some X) }) := by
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
      seg.seq ack hc1st (by rw [hc1]; exact hfin) (by rw [hc1]; exact hid)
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
  refine ⟨?_, ?_⟩
  · rw [owing_reports, tsAfter_reports,
      take_window_reports _ _ _ _ _ _ _ _ _ _ hy]
    rw [TcpLayerTopDataGeneralPredictedSpec.advance_una_eq] at hz
    have hcyc : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
    have hlimv : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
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
        (by rw [hc1]; exact hsacked) (by rw [hc1]; exact hiss_lo)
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


end TcpLayerTopDataTakeFastRow

#print axioms TcpLayerTopDataTakeFastRow.paws_mono
#print axioms TcpLayerTopDataTakeFastRow.take_window_reports
#print axioms TcpLayerTopDataTakeFastRow.fast_data_tail
#print axioms TcpLayerTopDataTakeFastRow.fast_ack_tail
