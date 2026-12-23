import Library
import TcpLayer.Effect.Tcp.TakePredictedStateAckEq
import TcpLayer.Effect.Tcp.TakePredictedStateAckRun
import TcpLayer.Lemmas.Data.Take.Predicted.Row.PredictedAckTail

/-! # The effect lemma of `Tcp::take_predicted_state_ack`

`Tcp.take_predicted_state_ack_effect`: the function answers `r` exactly when
`TakePredictedStateAckRun` (`TakePredictedStateAckRun.lean`) has a run to `r`. It
is the only proof that unfolds the function; every user reads the relation
through it. `run_ok` builds each arm's answer step by step from the generated
body; `run_of_ok` walks the body to the arm it took.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

namespace TcpEffect

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

section

set_option linter.unusedSimpArgs false

open TcpLayerTopDataGeneralPredictedSpec TcpLayerTopDataGeneralPredictedAckState

private theorem bind_of {α β : Type} {m : Result α} {k : α → Result β} (a : α) {b : β}
    (hm : m = ok a) (hk : k a = ok b) : Std.bind m k = ok b := by
  rw [hm, bind_ok]; exact hk

private theorem ite_t {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

private theorem ite_f {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

private theorem ite_ok' {α : Type} {p : Prop} [Decidable p] (a b : α) :
    (if p then ok a else ok b : Result α) = ok (if p then a else b) := by
  split <;> rfl

private def predState : conn.State → Bool
  | .SynReceived | .FinWait1 | .CloseWait | .Closing | .LastAck => true
  | _ => false

private def synRcvd : conn.State → Bool
  | .SynReceived => true
  | _ => false

private def idleOff : conn.Idle → Bool
  | .Off => true
  | .On => false

private theorem predState_iff (st : conn.State) : predState st = true ↔ PredictedAckState st := by
  cases st <;> simp [predState, PredictedAckState]

private theorem synRcvd_iff (st : conn.State) : synRcvd st = true ↔ st = .SynReceived := by
  cases st <;> simp [synRcvd]

private theorem idleOff_iff (i : conn.Idle) : idleOff i = true ↔ i = .Off := by
  cases i <;> simp [idleOff]

private theorem add_ok {x y : U64} (h : x.val + y.val < 2 ^ 64) :
    ∃ z : U64, x + y = ok z ∧ z.val = x.val + y.val := by
  have e := U64.add_spec (x := x) (y := y) (by scalar_tac)
  cases hz : x + y <;> simp_all

private theorem u64_ext {x y : U64} (h : x.val = y.val) : x = y := by scalar_tac

private theorem ok_of_spec' {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

private theorem shr16_ok (x : U32) : ∃ v, x >>> 16#i32 = ok v := by
  obtain ⟨v, hv, -⟩ := ok_of_spec' (U32.ShiftRight_IScalar_spec x 16#i32 (by decide) (by decide))
  exact ⟨v, hv⟩

set_option hygiene false in
local macro "step " h:term : tactic => `(tactic| refine bind_of _ $h ?_)

set_option hygiene false in
local macro "tt " h:term : tactic => `(tactic| (refine Eq.trans (ite_t ?hc) ?_; case hc => exact $h))

set_option hygiene false in
local macro "ff " h:term : tactic => `(tactic| (refine Eq.trans (ite_f ?hc) ?_; case hc => exact $h))

set_option hygiene false in
/-- The header words and the row: every arm past `row_mut`, up to the prediction's test. -/
local macro "prefix_row" : tactic => `(tactic| (
  obtain ⟨hseq, hack, hw3, ⟨i1, hi1, rfl⟩, ⟨i2, hi2, rfl⟩, rfl, hw4, hlen⟩ := header
  unfold Tcp.take_predicted_state_ack
  ff long
  step hseq; step hack; step hw3; step hi1; step rfl; step hi2; step rfl; step rfl; step rfl; step rfl
  step hw4; step hlen; step row_some
  refine bind_of (row.incarnation.state, predState row.incarnation.state)
    (by cases row.incarnation.state <;> rfl) ?_
  step rfl; step rfl; step rfl; step rfl; step rfl; step rfl; step rfl; step rx_ok
  refine bind_of (row.incarnation.idle, idleOff row.incarnation.idle)
    (by cases row.incarnation.idle <;> rfl) ?_
  step wake_ok
  split <;> rename_i hc))

set_option hygiene false in
/-- The arms past the prediction's test: the test passes. -/
local macro "prefix_test" : tactic => `(tactic| (
  prefix_row
  case isFalse =>
    exfalso; apply hc
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, -, g12⟩ := tests
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, predState_iff, idleOff_iff]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩, g8⟩, g9⟩, g10⟩, ?_⟩, ?_⟩ <;> simp [g12]))

set_option hygiene false in
/-- The options block, from `options` with its pass bit generalized to `okv`. -/
local macro "options_step" : tactic => `(tactic| (
  refine bind_of (a, okv, optSum, stamps) ?_ ?_
  · cases options with
    | bare five =>
      ff five
      refine bind_of (row.incarnation.agreed.stamps,
        !TcpLayerTopDataGeneralPredictedSpec.stampsOn row.incarnation.agreed.stamps)
        (by cases row.incarnation.agreed.stamps <;> rfl) ?_
      rfl
    | @stamped o0 o1 o2 sum ts rejects eight o0_ok o1_ok o2_ok sum_eq ts_ok paws_ok =>
      tt eight
      step o0_ok; step o1_ok; step o2_ok; step rfl; step rfl
      obtain ⟨x1, h1, v1⟩ := add_ok (x := core.convert.num.FromU64U32.from o0)
        (y := core.convert.num.FromU64U32.from o1)
        (by simp only [fromU64U32_val']; scalar_tac)
      step h1; step rfl
      obtain ⟨x2, h2, v2⟩ := add_ok (x := x1) (y := core.convert.num.FromU64U32.from o2)
        (by simp only [fromU64U32_val'] at v1 ⊢; scalar_tac)
      obtain rfl : x2 = optSum := u64_ext (by simp only [fromU64U32_val'] at v1 v2; omega)
      step h2
      rcases ts_ok with ⟨rfl, rfl⟩ | ⟨hne, h19, h20, c1, c2, c3, c4, hc1, hc2, hc3, hc4, rfl⟩
      · refine bind_of (true, some (o1, o2)) (ite_t rfl) ?_
        step paws_ok
        refine bind_of (!rejects, x2, some (o1, o2)) ?_ rfl
        tt rfl
        exact bind_of (!rejects) (by cases rejects <;> rfl) rfl
      · refine bind_of (true, some (c1 ||| c2, c3 ||| c4)) ?_ ?_
        · ff hne; step h19; step rfl
          tt (by simp [h20])
          step hc1; step hc2; step rfl; step hc3; step hc4; step rfl; rfl
        step paws_ok
        refine bind_of (!rejects, x2, some (c1 ||| c2, c3 ||| c4)) ?_ rfl
        tt rfl
        exact bind_of (!rejects) (by cases rejects <;> rfl) rfl
    | @other o0 o1 o2 sum rejects eight o0_ok o1_ok o2_ok sum_eq not_ts paws_ok =>
      tt eight
      step o0_ok; step o1_ok; step o2_ok; step rfl; step rfl
      obtain ⟨x1, h1, v1⟩ := add_ok (x := core.convert.num.FromU64U32.from o0)
        (y := core.convert.num.FromU64U32.from o1)
        (by simp only [fromU64U32_val']; scalar_tac)
      step h1; step rfl
      obtain ⟨x2, h2, v2⟩ := add_ok (x := x1) (y := core.convert.num.FromU64U32.from o2)
        (by simp only [fromU64U32_val'] at v1 ⊢; scalar_tac)
      obtain rfl : x2 = optSum := u64_ext (by simp only [fromU64U32_val'] at v1 v2; omega)
      step h2
      obtain ⟨i19, h19⟩ := shr16_ok o0
      refine bind_of (false, none) ?_ ?_
      · ff not_ts.1; step h19; step rfl
        ff (by
          intro hc'
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc'
          exact not_ts.2 ⟨hc'.1 ▸ h19, hc'.2⟩)
        rfl
      step paws_ok
      refine bind_of (false, x2, none) ?_ rfl
      exact ite_f Bool.false_ne_true
  ))

private theorem fromU64U32_val' (x : U32) : (core.convert.num.FromU64U32.from x).val = x.val := by
  change (BitVec.setWidth 64 x.bv).toNat = x.val
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (by scalar_tac)

private theorem fromU64U16_val' (x : U16) : (core.convert.num.FromU64U16.from x).val = x.val := by
  change (BitVec.setWidth 64 x.bv).toNat = x.val
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (by scalar_tac)

private theorem run_declined (self : Tcp M Bf Rn Rw Ow) (at_ : Usize) (bytes : Slice U8) (now : U64)
    {seqWire ackWire w3 w4 rx : U32} {dataOffset headerLen : Usize} {flags : U8}
    {window : U16} {wakeDue : Bool} {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (long : ¬ Slice.len bytes < fictionet_proto_tcp.segment.FIXED_LEN)
    (header : PredictedHeader bytes seqWire ackWire w3 w4 dataOffset flags window headerLen)
    (row_some : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut self.rows at_ =
      ok (some row, back))
    (rx_ok : seq.wire row.incarnation.recv.next = ok rx)
    (wake_ok : seq.reached row.incarnation.timers.wake now = ok wakeDue)
    (fails : ¬ PredictedTests row bytes seqWire dataOffset flags window headerLen rx wakeDue) :
    Tcp.take_predicted_state_ack mem self at_ bytes now =
      ok (none, { self with rows := back (some row) }) := by
  prefix_row
  · exfalso; apply fails
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, predState_iff, idleOff_iff] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩ := hc
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, by simpa using h11, by simpa using h12⟩
  · rfl

private theorem run_options_bad (self : Tcp M Bf Rn Rw Ow) (at_ : Usize) (bytes : Slice U8) (now : U64)
    {seqWire ackWire w3 w4 rx : U32} {dataOffset headerLen : Usize} {flags : U8}
    {window : U16} {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    {a : conn.Agreed} {optSum : U64} {stamps : Option (U32 × U32)}
    (long : ¬ Slice.len bytes < fictionet_proto_tcp.segment.FIXED_LEN)
    (header : PredictedHeader bytes seqWire ackWire w3 w4 dataOffset flags window headerLen)
    (row_some : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut self.rows at_ =
      ok (some row, back))
    (rx_ok : seq.wire row.incarnation.recv.next = ok rx)
    (wake_ok : seq.reached row.incarnation.timers.wake now = ok false)
    (tests : PredictedTests row bytes seqWire dataOffset flags window headerLen rx false)
    (options : PredictedOptions mem row bytes dataOffset flags a false optSum stamps) :
    Tcp.take_predicted_state_ack mem self at_ bytes now =
      ok (none, { self with rows := back (some { row with incarnation.agreed := a }) }) := by
  generalize hk : false = okv at options
  prefix_test
  options_step
  rw [← hk]
  rfl

private theorem cast_len_val (bytes : Slice U8) :
    (UScalar.cast .U64 (Slice.len bytes)).val = bytes.length := by
  rw [UScalar.cast_val_eq, Slice.len_val]
  apply Nat.mod_eq_of_lt
  have h := (Slice.len bytes).hBounds
  rw [Slice.len_val, UScalarTy.Usize_numBits_eq] at h
  have e64 : (UScalarTy.U64).numBits = 64 := rfl
  rw [e64]
  rcases System.Platform.numBits_eq with e | e <;> rw [e] at h <;> omega

set_option hygiene false in
/-- The checksum sums, from `total_eq`. -/
local macro "sum_step" : tactic => `(tactic| (
  have htot : total.val < 2 ^ 64 := by scalar_tac
  have hl := cast_len_val bytes
  step pc_ok; step rfl
  obtain ⟨x17, h17, v17⟩ := add_ok (x := pc)
    (y := core.convert.num.FromU64U16.from row.incarnation.ends.local_port)
    (by simp only [fromU64U16_val', fromU64U32_val'] at *; omega)
  step h17; step rfl
  obtain ⟨x19, h19, v19⟩ := add_ok (x := x17)
    (y := core.convert.num.FromU64U16.from row.incarnation.ends.remote_port)
    (by simp only [fromU64U16_val', fromU64U32_val'] at *; omega)
  step h19; step rfl
  obtain ⟨x22, h22, v22⟩ := add_ok (x := x19) (y := UScalar.cast .U64 (Slice.len bytes))
    (by simp only [fromU64U16_val', fromU64U32_val'] at *; omega)
  step h22; step rfl
  obtain ⟨x24, h24, v24⟩ := add_ok (x := x22) (y := core.convert.num.FromU64U32.from seqWire)
    (by simp only [fromU64U16_val', fromU64U32_val'] at *; omega)
  step h24; step rfl
  obtain ⟨x26, h26, v26⟩ := add_ok (x := x24) (y := core.convert.num.FromU64U32.from ackWire)
    (by simp only [fromU64U16_val', fromU64U32_val'] at *; omega)
  step h26; step rfl
  obtain ⟨x28, h28, v28⟩ := add_ok (x := x26) (y := core.convert.num.FromU64U32.from w3)
    (by simp only [fromU64U16_val', fromU64U32_val'] at *; omega)
  step h28; step rfl
  obtain ⟨x30, h30, v30⟩ := add_ok (x := x28) (y := core.convert.num.FromU64U32.from w4)
    (by simp only [fromU64U16_val', fromU64U32_val'] at *; omega)
  step h30
  obtain ⟨xt, ht, vt⟩ := add_ok (x := x30) (y := optSum)
    (by simp only [fromU64U16_val', fromU64U32_val'] at *; omega)
  obtain rfl : xt = total := u64_ext (by simp only [fromU64U16_val', fromU64U32_val'] at *; omega)
  step ht; step sum_ok; step value_ok))

private theorem run_ack_outside (self : Tcp M Bf Rn Rw Ow) (at_ : Usize) (bytes : Slice U8) (now : U64)
    {seqWire ackWire w3 w4 rx : U32} {dataOffset headerLen : Usize} {flags : U8}
    {window : U16} {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    {a : conn.Agreed} {optSum ack : U64} {stamps : Option (U32 × U32)}
    (long : ¬ Slice.len bytes < fictionet_proto_tcp.segment.FIXED_LEN)
    (header : PredictedHeader bytes seqWire ackWire w3 w4 dataOffset flags window headerLen)
    (row_some : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut self.rows at_ =
      ok (some row, back))
    (rx_ok : seq.wire row.incarnation.recv.next = ok rx)
    (wake_ok : seq.reached row.incarnation.timers.wake now = ok false)
    (tests : PredictedTests row bytes seqWire dataOffset flags window headerLen rx false)
    (options : PredictedOptions mem row bytes dataOffset flags a true optSum stamps)
    (lift : seq.lift_seq row.incarnation.send.una ackWire = ok ack)
    (outside : ¬ (row.incarnation.send.una < ack ∧ ack ≤ row.incarnation.send.max)) :
    Tcp.take_predicted_state_ack mem self at_ bytes now =
      ok (none, { self with rows := back (some { row with incarnation.agreed := a }) }) := by
  generalize hk : true = okv at options
  prefix_test
  options_step
  rw [← hk]
  step lift
  ff (by simpa only [Bool.and_eq_true, decide_eq_true_eq] using outside)
  rfl

private theorem run_bad_sum (self : Tcp M Bf Rn Rw Ow) (at_ : Usize) (bytes : Slice U8) (now : U64)
    {seqWire ackWire w3 w4 rx : U32} {dataOffset headerLen : Usize} {flags : U8}
    {window : U16} {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    {a : conn.Agreed} {optSum ack pc total : U64} {stamps : Option (U32 × U32)}
    {sum : fictionet_codec.checksum.Internet} {v : U16}
    (long : ¬ Slice.len bytes < fictionet_proto_tcp.segment.FIXED_LEN)
    (header : PredictedHeader bytes seqWire ackWire w3 w4 dataOffset flags window headerLen)
    (row_some : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut self.rows at_ =
      ok (some row, back))
    (rx_ok : seq.wire row.incarnation.recv.next = ok rx)
    (wake_ok : seq.reached row.incarnation.timers.wake now = ok false)
    (tests : PredictedTests row bytes seqWire dataOffset flags window headerLen rx false)
    (options : PredictedOptions mem row bytes dataOffset flags a true optSum stamps)
    (lift : seq.lift_seq row.incarnation.send.una ackWire = ok ack)
    (inside : row.incarnation.send.una < ack ∧ ack ≤ row.incarnation.send.max)
    (pc_ok : fictionet_proto_tcp.segment.pseudo_const row.incarnation.ends.network = ok pc)
    (total_eq : total.val = pc.val + row.incarnation.ends.local_port.val +
      row.incarnation.ends.remote_port.val + bytes.length + seqWire.val + ackWire.val +
      w3.val + w4.val + optSum.val)
    (sum_ok : fictionet_codec.checksum.Internet.of_total total = ok sum)
    (value_ok : fictionet_codec.checksum.Internet.value sum = ok v) (bad : v ≠ 0#u16) :
    Tcp.take_predicted_state_ack mem self at_ bytes now =
      ok (some .Dropped, { self with rows := back (some { row with incarnation.agreed := a }) }) := by
  generalize hk : true = okv at options
  prefix_test
  options_step
  rw [← hk]
  step lift
  tt (by simpa only [Bool.and_eq_true, decide_eq_true_eq] using inside)
  sum_step
  tt (by rw [bne_iff_ne]; exact bad)
  rfl

set_option hygiene false in
/-- The taken arms from the checksum on, up to `after_ack`. -/
local macro "taken_prefix" : tactic => `(tactic| (
  generalize hk : true = okv at options
  prefix_test
  options_step
  rw [← hk]
  step lift
  tt (by simpa only [Bool.and_eq_true, decide_eq_true_eq] using inside)
  sum_step
  refine bind_of (if now > row.now then now else row.now) (ite_ok' _ _) ?_
  refine bind_of (synRcvd row.incarnation.state) (by cases row.incarnation.state <;> rfl) ?_
  cases opened
  case' ackOfSyn due shifted run =>
    refine bind_of row1 (Eq.trans (ite_t ?hc) (Library.bind_eq_ok.mpr ⟨_, rfl, Library.bind_eq_ok.mpr ⟨_, shifted, run⟩⟩)) ?_
    case hc => simpa only [Bool.or_eq_true, synRcvd_iff, decide_eq_true_eq] using due
  case' kept notDue =>
    refine bind_of _ (ite_f ?hc) ?_
    case hc => simpa only [Bool.or_eq_true, synRcvd_iff, decide_eq_true_eq] using notDue
  all_goals (
    step rfl; step offered_ok
    refine bind_of _ (ite_ok' _ _) ?_
    step advance_ok; step window_ok; step after_ok)))

private theorem run_taken_go (self : Tcp M Bf Rn Rw Ow) (at_ : Usize) (bytes : Slice U8) (now : U64)
    {seqWire ackWire w3 w4 rx : U32} {dataOffset headerLen : Usize} {flags : U8}
    {window : U16} {row row1 row2 row3 row4 : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw}
    {a : conn.Agreed} {optSum ack pc total offered u : U64} {stamps : Option (U32 × U32)}
    {sum : fictionet_codec.checksum.Internet}
    (long : ¬ Slice.len bytes < fictionet_proto_tcp.segment.FIXED_LEN)
    (header : PredictedHeader bytes seqWire ackWire w3 w4 dataOffset flags window headerLen)
    (row_some : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut self.rows at_ =
      ok (some row, back))
    (rx_ok : seq.wire row.incarnation.recv.next = ok rx)
    (wake_ok : seq.reached row.incarnation.timers.wake now = ok false)
    (tests : PredictedTests row bytes seqWire dataOffset flags window headerLen rx false)
    (options : PredictedOptions mem row bytes dataOffset flags a true optSum stamps)
    (lift : seq.lift_seq row.incarnation.send.una ackWire = ok ack)
    (inside : row.incarnation.send.una < ack ∧ ack ≤ row.incarnation.send.max)
    (pc_ok : fictionet_proto_tcp.segment.pseudo_const row.incarnation.ends.network = ok pc)
    (total_eq : total.val = pc.val + row.incarnation.ends.local_port.val +
      row.incarnation.ends.remote_port.val + bytes.length + seqWire.val + ackWire.val +
      w3.val + w4.val + optSum.val)
    (sum_ok : fictionet_codec.checksum.Internet.of_total total = ok sum)
    (value_ok : fictionet_codec.checksum.Internet.value sum = ok 0#u16)
    (opened : PredictedOpened mem
      { row with incarnation.agreed := a, now := if now > row.now then now else row.now }
      seqWire window ack row1)
    (offered_ok : core.convert.num.FromU64U16.from window <<< row1.incarnation.agreed.send_shift =
      ok offered)
    (advance_ok : arrive.Conn.advance_una mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row1 with
          incarnation.has_rx_ack_window := true,
          incarnation.last_rx_ack_window := window,
          incarnation.send.max_window := (if offered > row1.incarnation.send.max_window then offered
            else row1.incarnation.send.max_window) } ack stamps = ok row2)
    (window_ok : arrive.Conn.take_window mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row2 row2.incarnation.recv.next
      row1.incarnation.send.una ack offered = ok row3)
    (after_ok : arrive.Conn.after_ack mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row3 = ok (.Go, row4))
    (unsent_ok : conn.Conn.unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      (TcpLayerTopDataGeneralPredictedSpec.tsAfter row4 stamps) = ok u) :
    Tcp.take_predicted_state_ack mem self at_ bytes now =
      ok (some (.Row at_), predictedHost self back
        (TcpLayerTopDataGeneralPredictedAckState.owedAfter
          (TcpLayerTopDataGeneralPredictedSpec.tsAfter row4 stamps) u)) := by
  taken_prefix
  all_goals (
    refine bind_of true rfl ?_
    obtain ⟨tr, rcv, hx⟩ : ∃ tr rcv, tsAfter row4 stamps =
        { row4 with incarnation.ts_recent := tr, incarnation.recv_cold := rcv } :=
      ⟨_, _, tsAfter_frame row4 stamps⟩
    have hts := TcpLayerTopDataTakePredictedRow.ts_block row4 stamps
    rw [hx] at hts unsent_ok
    rw [hx]
    have hX : owedAfter ({ row4 with incarnation.ts_recent := tr, incarnation.recv_cold := rcv } : conn.Conn Bf Rn) u = { row4 with incarnation.ts_recent := tr, incarnation.recv_cold := rcv, owes := if TcpEffect.moreOwed ({ row4 with incarnation.ts_recent := tr, incarnation.recv_cold := rcv } : conn.Conn Bf Rn) u then true else row4.owes } := by
      unfold owedAfter; split <;> rfl
    rw [hX]
    refine bind_of (row4.incarnation.resend, row4.incarnation.keep_alive_owed, tr,
      { row4.incarnation.agreed with stamps := row4.incarnation.agreed.stamps },
      { row4.incarnation.send with fin := row4.incarnation.send.fin }, row4.incarnation.recv, rcv,
      if TcpEffect.moreOwed ({ row4 with incarnation.ts_recent := tr, incarnation.recv_cold := rcv } : conn.Conn Bf Rn) u then true else row4.owes) ?_ ?_
    · refine bind_of _ hts.1 ?_
      refine bind_of _ hts.2 ?_
      refine bind_of u unsent_ok ?_
      unfold TcpEffect.moreOwed TcpEffect.finPending TcpEffect.resendOwed TcpEffect.keepAliveOwed
      dsimp only
      cases row4.incarnation.send.fin <;> cases row4.incarnation.resend <;>
        cases row4.incarnation.keep_alive_owed <;>
        simp only [bind_ok, uncurry_apply_pair, ite_ok', Bool.or_false, Bool.or_true, Bool.false_or,
          Bool.true_or, Bool.not_true, Bool.not_false, Bool.not_eq_true', decide_true, decide_false,
          not_true_eq_false, not_false_eq_true, Bool.false_eq_true, ↓reduceIte, Bool.or_assoc]
    · unfold predictedHost
      by_cases hp : row4.reports.pending = true
      · simp only [hp, ↓reduceIte]; rfl
      · simp only [hp, Bool.false_eq_true, ↓reduceIte]; rfl)

private theorem run_taken_other (self : Tcp M Bf Rn Rw Ow) (at_ : Usize) (bytes : Slice U8) (now : U64)
    {seqWire ackWire w3 w4 rx : U32} {dataOffset headerLen : Usize} {flags : U8}
    {window : U16} {row row1 row2 row3 row4 : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw} {st : arrive.Step}
    {a : conn.Agreed} {optSum ack pc total offered : U64} {stamps : Option (U32 × U32)}
    {sum : fictionet_codec.checksum.Internet}
    (long : ¬ Slice.len bytes < fictionet_proto_tcp.segment.FIXED_LEN)
    (header : PredictedHeader bytes seqWire ackWire w3 w4 dataOffset flags window headerLen)
    (row_some : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut self.rows at_ =
      ok (some row, back))
    (rx_ok : seq.wire row.incarnation.recv.next = ok rx)
    (wake_ok : seq.reached row.incarnation.timers.wake now = ok false)
    (tests : PredictedTests row bytes seqWire dataOffset flags window headerLen rx false)
    (options : PredictedOptions mem row bytes dataOffset flags a true optSum stamps)
    (lift : seq.lift_seq row.incarnation.send.una ackWire = ok ack)
    (inside : row.incarnation.send.una < ack ∧ ack ≤ row.incarnation.send.max)
    (pc_ok : fictionet_proto_tcp.segment.pseudo_const row.incarnation.ends.network = ok pc)
    (total_eq : total.val = pc.val + row.incarnation.ends.local_port.val +
      row.incarnation.ends.remote_port.val + bytes.length + seqWire.val + ackWire.val +
      w3.val + w4.val + optSum.val)
    (sum_ok : fictionet_codec.checksum.Internet.of_total total = ok sum)
    (value_ok : fictionet_codec.checksum.Internet.value sum = ok 0#u16)
    (opened : PredictedOpened mem
      { row with incarnation.agreed := a, now := if now > row.now then now else row.now }
      seqWire window ack row1)
    (offered_ok : core.convert.num.FromU64U16.from window <<< row1.incarnation.agreed.send_shift =
      ok offered)
    (advance_ok : arrive.Conn.advance_una mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row1 with
          incarnation.has_rx_ack_window := true,
          incarnation.last_rx_ack_window := window,
          incarnation.send.max_window := (if offered > row1.incarnation.send.max_window then offered
            else row1.incarnation.send.max_window) } ack stamps = ok row2)
    (window_ok : arrive.Conn.take_window mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row2 row2.incarnation.recv.next
      row1.incarnation.send.una ack offered = ok row3)
    (after_ok : arrive.Conn.after_ack mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row3 = ok (st, row4))
    (not_go : st ≠ .Go) :
    Tcp.take_predicted_state_ack mem self at_ bytes now =
      ok (some (.Row at_), predictedHost self back
        { row4 with owes := row4.incarnation.ack_owed || row4.owes }) := by
  taken_prefix
  all_goals (
    refine bind_of false (by cases st <;> first | exact absurd rfl not_go | rfl) ?_
    refine bind_of (row4.incarnation.resend, row4.incarnation.keep_alive_owed,
      row4.incarnation.ts_recent, row4.incarnation.agreed, row4.incarnation.send, row4.incarnation.recv,
      row4.incarnation.recv_cold, row4.incarnation.ack_owed || row4.owes) ?_ ?_
    · exact bind_of (row4.incarnation.ack_owed || row4.owes)
        (by cases row4.incarnation.ack_owed <;> rfl) rfl
    · unfold predictedHost
      by_cases hp : row4.reports.pending = true
      · simp only [hp, ↓reduceIte]; rfl
      · simp only [hp, Bool.false_eq_true, ↓reduceIte]; rfl)

private theorem run_short (self : Tcp M Bf Rn Rw Ow) (at_ : Usize) (bytes : Slice U8) (now : U64)
    (short : Slice.len bytes < fictionet_proto_tcp.segment.FIXED_LEN) :
    Tcp.take_predicted_state_ack mem self at_ bytes now = ok (none, self) := by
  unfold Tcp.take_predicted_state_ack
  tt short
  rfl

private theorem run_no_row (self : Tcp M Bf Rn Rw Ow) (at_ : Usize) (bytes : Slice U8) (now : U64)
    {seqWire ackWire w3 w4 : U32} {dataOffset headerLen : Usize} {flags : U8}
    {window : U16} {back : Option (conn.Conn Bf Rn) → Rw}
    (long : ¬ Slice.len bytes < fictionet_proto_tcp.segment.FIXED_LEN)
    (header : PredictedHeader bytes seqWire ackWire w3 w4 dataOffset flags window headerLen)
    (row_none : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut self.rows at_ =
      ok (none, back)) :
    Tcp.take_predicted_state_ack mem self at_ bytes now =
      ok (none, { self with rows := back none }) := by
  obtain ⟨hseq, hack, hw3, ⟨i1, hi1, rfl⟩, ⟨i2, hi2, rfl⟩, rfl, hw4, hlen⟩ := header
  unfold Tcp.take_predicted_state_ack
  ff long
  step hseq; step hack; step hw3; step hi1; step rfl; step hi2; step rfl; step rfl; step rfl; step rfl
  step hw4; step hlen; step row_none
  rfl

private theorem run_ok {self : Tcp M Bf Rn Rw Ow} {at_ : Usize} {bytes : Slice U8} {now : U64}
    {r : Option Arrived × Tcp M Bf Rn Rw Ow} (run : TakePredictedStateAckRun mem self at_ bytes now r) :
    Tcp.take_predicted_state_ack mem self at_ bytes now = ok r := by
  cases run with
  | short short => exact run_short mem self at_ bytes now short
  | no_row long header row_none => exact run_no_row mem self at_ bytes now long header row_none
  | declined long header row_some rx_ok wake_ok fails =>
    exact run_declined mem self at_ bytes now long header row_some rx_ok wake_ok fails
  | options_bad long header row_some rx_ok wake_ok tests options =>
    exact run_options_bad mem self at_ bytes now long header row_some rx_ok wake_ok tests options
  | ack_outside long header row_some rx_ok wake_ok tests options lift outside =>
    exact run_ack_outside mem self at_ bytes now long header row_some rx_ok wake_ok tests options lift
      outside
  | bad_sum long header row_some rx_ok wake_ok tests options lift inside pc_ok total_eq sum_ok
      value_ok bad =>
    exact run_bad_sum mem self at_ bytes now long header row_some rx_ok wake_ok tests options lift
      inside pc_ok total_eq sum_ok value_ok bad
  | taken_go long header row_some rx_ok wake_ok tests options lift inside pc_ok total_eq sum_ok
      value_ok opened offered_ok advance_ok window_ok after_ok unsent_ok =>
    exact run_taken_go mem self at_ bytes now long header row_some rx_ok wake_ok tests options lift
      inside pc_ok total_eq sum_ok value_ok opened offered_ok advance_ok window_ok after_ok unsent_ok
  | taken_other long header row_some rx_ok wake_ok tests options lift inside pc_ok total_eq sum_ok
      value_ok opened offered_ok advance_ok window_ok after_ok not_go =>
    exact run_taken_other mem self at_ bytes now long header row_some rx_ok wake_ok tests options lift
      inside pc_ok total_eq sum_ok value_ok opened offered_ok advance_ok window_ok after_ok not_go

private theorem ite_cases' {α : Type} {c : Prop} [Decidable c] {a b r : α}
    (h : (if c then a else b) = r) : (c ∧ a = r) ∨ (¬ c ∧ b = r) := by
  by_cases hc : c
  · exact Or.inl ⟨hc, by simpa [hc] using h⟩
  · exact Or.inr ⟨hc, by simpa [hc] using h⟩

private theorem add_val {x y z : U64} (h : x + y = ok z) : z.val = x.val + y.val := by
  have e := UScalar.add_equiv x y
  rw [h] at e
  simp only [Result.match.ok] at e
  exact e.2.1

private theorem lift_eq {α : Type} {x y : α} (h : lift x = ok y) : y = x := (Library.ok_inj h).symm

set_option hygiene false in
local macro "bnd " x:ident hx:ident : tactic =>
  `(tactic| (
    replace h := Library.bind_ok_inv h
    obtain ⟨$x, $hx, h⟩ := h))

set_option hygiene false in
local macro "bndl " x:ident : tactic =>
  `(tactic| (
    replace h := Library.bind_ok_inv h
    obtain ⟨$x, hl, h⟩ := h
    obtain rfl := lift_eq hl))

private theorem run_of_ok {self : Tcp M Bf Rn Rw Ow} {at_ : Usize} {bytes : Slice U8} {now : U64}
    {r : Option Arrived × Tcp M Bf Rn Rw Ow}
    (h : Tcp.take_predicted_state_ack mem self at_ bytes now = ok r) :
    TakePredictedStateAckRun mem self at_ bytes now r := by
  have fin : ∀ r', TakePredictedStateAckRun mem self at_ bytes now r' →
      TakePredictedStateAckRun mem self at_ bytes now r := fun r' run => by
    obtain rfl := Library.ok_inj (h.symm.trans (run_ok mem run)); exact run
  unfold Tcp.take_predicted_state_ack at h
  replace h := ite_cases' h; rcases h with ⟨long, -⟩ | ⟨long, h⟩
  · exact fin _ (.short long)
  bnd seqWire hseq; bnd ackWire hack; bnd w3 hw3; bnd i1 hi1; bndl d; bnd i2 hi2; bndl i3; bndl fl
  bndl i4; bndl win; bnd w4 hw4; bnd headerLen hlen
  have header : PredictedHeader bytes seqWire ackWire w3 w4 (UScalar.cast .Usize i1)
      (UScalar.cast .U8 (i2 &&& 255#u32)) (UScalar.cast .U16 (w3 &&& 65535#u32)) headerLen :=
    ⟨hseq, hack, hw3, ⟨i1, hi1, rfl⟩, ⟨i2, hi2, rfl⟩, rfl, hw4, hlen⟩
  replace h := Library.bind_ok_inv h; obtain ⟨⟨o, back⟩, hmut, h⟩ := h
  cases o with
  | none => exact fin _ (.no_row long header hmut)
  | some row =>
  replace h := Library.bind_ok_inv h; obtain ⟨⟨s, b⟩, hsb, h⟩ := h
  obtain ⟨rfl, rfl⟩ : s = row.incarnation.state ∧ b = predState row.incarnation.state := by
    revert hsb; cases row.incarnation.state <;> intro hsb <;>
      exact ⟨(Prod.mk.inj (Library.ok_inj hsb)).1.symm, (Prod.mk.inj (Library.ok_inj hsb)).2.symm⟩
  bndl i6; bndl i7; bndl i8; bndl i9; bndl i10; bndl i11; bndl i12; bnd rx hrx
  replace h := Library.bind_ok_inv h; obtain ⟨⟨i14, b1⟩, hidl, h⟩ := h
  obtain ⟨rfl, rfl⟩ : i14 = row.incarnation.idle ∧ b1 = idleOff row.incarnation.idle := by
    revert hidl; cases row.incarnation.idle <;> intro hidl <;>
      exact ⟨(Prod.mk.inj (Library.ok_inj hidl)).1.symm, (Prod.mk.inj (Library.ok_inj hidl)).2.symm⟩
  bnd wakeDue hwake
  replace h := ite_cases' h; rcases h with ⟨hc, h⟩ | ⟨hc, -⟩
  swap
  · refine fin _ (.declined long header hmut hrx hwake fun tests => hc ?_)
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12⟩ := tests
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, predState_iff, idleOff_iff]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩, g8⟩, g9⟩, g10⟩, ?_⟩, ?_⟩ <;> simp [g11, g12]
  have tests : PredictedTests row bytes seqWire (UScalar.cast .Usize i1)
      (UScalar.cast .U8 (i2 &&& 255#u32)) (UScalar.cast .U16 (w3 &&& 65535#u32)) headerLen rx
      wakeDue := by
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, predState_iff, idleOff_iff] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩ := hc
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, by simpa using h11, by simpa using h12⟩
  obtain rfl : wakeDue = false := tests.2.2.2.2.2.2.2.2.2.2.1
  replace h := Library.bind_ok_inv h; obtain ⟨⟨a, okb, optSum, stamps⟩, hopt, h⟩ := h
  have options : PredictedOptions mem row bytes (UScalar.cast .Usize i1)
      (UScalar.cast .U8 (i2 &&& 255#u32)) a okb optSum stamps := by
    replace hopt := ite_cases' hopt; rcases hopt with ⟨eight, hopt⟩ | ⟨five, hopt⟩
    · replace hopt := Library.bind_ok_inv hopt; obtain ⟨o0, o0_ok, hopt⟩ := hopt
      replace hopt := Library.bind_ok_inv hopt; obtain ⟨o1, o1_ok, hopt⟩ := hopt
      replace hopt := Library.bind_ok_inv hopt; obtain ⟨o2, o2_ok, hopt⟩ := hopt
      replace hopt := Library.bind_ok_inv hopt; obtain ⟨x15, hl, hopt⟩ := hopt; obtain rfl := lift_eq hl
      replace hopt := Library.bind_ok_inv hopt; obtain ⟨x16, hl, hopt⟩ := hopt; obtain rfl := lift_eq hl
      replace hopt := Library.bind_ok_inv hopt; obtain ⟨x17, h17, hopt⟩ := hopt
      replace hopt := Library.bind_ok_inv hopt; obtain ⟨x18, hl, hopt⟩ := hopt; obtain rfl := lift_eq hl
      replace hopt := Library.bind_ok_inv hopt; obtain ⟨sum, hsum, hopt⟩ := hopt
      have sum_eq : sum.val = o0.val + o1.val + o2.val := by
        rw [add_val hsum, add_val h17, fromU64U32_val', fromU64U32_val', fromU64U32_val']
      replace hopt := Library.bind_ok_inv hopt; obtain ⟨⟨okts, ts⟩, hts, hopt⟩ := hopt
      replace hopt := Library.bind_ok_inv hopt; obtain ⟨rej, hrej, hopt⟩ := hopt
      replace hopt := Library.bind_ok_inv hopt; obtain ⟨⟨b4, i19, o3⟩, hb4, hopt⟩ := hopt
      obtain ⟨rfl, rfl, rfl, rfl⟩ : row.incarnation.agreed = a ∧ b4 = okb ∧ i19 = optSum ∧
          o3 = stamps := by
        have e := Library.ok_inj hopt
        simp only [Prod.mk.injEq] at e
        exact e
      replace hts := ite_cases' hts; rcases hts with ⟨hmagic, hts⟩ | ⟨hne, hts⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hts)
        replace hb4 := ite_cases' hb4; rcases hb4 with ⟨-, hb4⟩ | ⟨hf, -⟩
        · replace hb4 := Library.bind_ok_inv hb4; obtain ⟨b5, hb5, hb4⟩ := hb4
          have e4 := Library.ok_inj hb4
          simp only [Prod.mk.injEq] at e4
          obtain ⟨rfl, rfl, rfl⟩ := e4
          obtain rfl : b5 = !rej := by cases rej <;> exact (Library.ok_inj hb5).symm
          exact .stamped eight o0_ok o1_ok o2_ok sum_eq (Or.inl ⟨hmagic, rfl⟩) hrej
        · exact absurd rfl hf
      · replace hts := Library.bind_ok_inv hts; obtain ⟨i19', h19, hts⟩ := hts
        replace hts := Library.bind_ok_inv hts; obtain ⟨i20, hl, hts⟩ := hts; obtain rfl := lift_eq hl
        replace hts := ite_cases' hts; rcases hts with ⟨hcnd, hts⟩ | ⟨hcnd, hts⟩
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcnd
          obtain ⟨rfl, hcast⟩ := hcnd
          replace hts := Library.bind_ok_inv hts; obtain ⟨c1, hc1, hts⟩ := hts
          replace hts := Library.bind_ok_inv hts; obtain ⟨c2, hc2, hts⟩ := hts
          replace hts := Library.bind_ok_inv hts; obtain ⟨c12, hl, hts⟩ := hts; obtain rfl := lift_eq hl
          replace hts := Library.bind_ok_inv hts; obtain ⟨c3, hc3, hts⟩ := hts
          replace hts := Library.bind_ok_inv hts; obtain ⟨c4, hc4, hts⟩ := hts
          replace hts := Library.bind_ok_inv hts; obtain ⟨c34, hl, hts⟩ := hts; obtain rfl := lift_eq hl
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hts)
          replace hb4 := ite_cases' hb4; rcases hb4 with ⟨-, hb4⟩ | ⟨hf, -⟩
          · replace hb4 := Library.bind_ok_inv hb4; obtain ⟨b5, hb5, hb4⟩ := hb4
            have e4 := Library.ok_inj hb4
            simp only [Prod.mk.injEq] at e4
            obtain ⟨rfl, rfl, rfl⟩ := e4
            obtain rfl : b5 = !rej := by cases rej <;> exact (Library.ok_inj hb5).symm
            exact .stamped eight o0_ok o1_ok o2_ok sum_eq
              (Or.inr ⟨hne, h19, hcast, c1, c2, c3, c4, hc1, hc2, hc3, hc4, rfl⟩) hrej
          · exact absurd rfl hf
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hts)
          replace hb4 := ite_cases' hb4; rcases hb4 with ⟨hf, -⟩ | ⟨-, hb4⟩
          · exact absurd hf Bool.false_ne_true
          have e4 := Library.ok_inj hb4
          simp only [Prod.mk.injEq] at e4
          obtain ⟨rfl, rfl, rfl⟩ := e4
          refine .other eight o0_ok o1_ok o2_ok sum_eq ⟨hne, fun ⟨e, ec⟩ => hcnd ?_⟩ hrej
          rw [e] at h19
          obtain rfl := Library.ok_inj h19
          simp [ec]
    · replace hopt := Library.bind_ok_inv hopt; obtain ⟨⟨s1, b3⟩, hs1, hopt⟩ := hopt
      obtain ⟨rfl, rfl⟩ : s1 = row.incarnation.agreed.stamps ∧
          b3 = !TcpLayerTopDataGeneralPredictedSpec.stampsOn row.incarnation.agreed.stamps := by
        revert hs1; cases row.incarnation.agreed.stamps <;> intro hs1 <;>
          exact ⟨(Prod.mk.inj (Library.ok_inj hs1)).1.symm, (Prod.mk.inj (Library.ok_inj hs1)).2.symm⟩
      have e := Library.ok_inj hopt
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      exact .bare five
  cases okb
  · exact fin _ (.options_bad long header hmut hrx hwake tests options)
  bnd ack hlift
  replace h := ite_cases' h; rcases h with ⟨hin, h⟩ | ⟨hout, -⟩
  swap
  · exact fin _ (.ack_outside long header hmut hrx hwake tests options hlift
      (by simpa only [Bool.and_eq_true, decide_eq_true_eq] using hout))
  have inside : row.incarnation.send.una < ack ∧ ack ≤ row.incarnation.send.max := by
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using hin
  bnd pc hpc; bndl y16; bnd x17 h17; bndl y18; bnd x19 h19; bndl y21; bnd x22 h22; bndl y23
  bnd x24 h24; bndl y25; bnd x26 h26; bndl y27; bnd x28 h28; bndl y29; bnd x30 h30
  bnd total htot; bnd sum hsum; bnd v hv
  have total_eq : total.val = pc.val + row.incarnation.ends.local_port.val +
      row.incarnation.ends.remote_port.val + bytes.length + seqWire.val + ackWire.val +
      w3.val + w4.val + optSum.val := by
    rw [add_val htot, add_val h30, add_val h28, add_val h26, add_val h24, add_val h22, add_val h19,
      add_val h17, fromU64U16_val', fromU64U16_val', cast_len_val, fromU64U32_val', fromU64U32_val',
      fromU64U32_val', fromU64U32_val']
  replace h := ite_cases' h; rcases h with ⟨hbad, -⟩ | ⟨hgood, h⟩
  · exact fin _ (.bad_sum long header hmut hrx hwake tests options hlift inside hpc total_eq hsum hv
      (bne_iff_ne.mp hbad))
  obtain rfl : v = 0#u16 := Classical.byContradiction fun hne => hgood (bne_iff_ne.mpr hne)
  bnd i33 h33
  obtain rfl : i33 = if now > row.now then now else row.now := by
    rw [ite_ok'] at h33; exact (Library.ok_inj h33).symm
  bnd b3 hb3
  obtain rfl : b3 = synRcvd row.incarnation.state := by
    revert hb3; cases row.incarnation.state <;> intro hb3 <;> exact (Library.ok_inj hb3).symm
  bnd row1 hrow1
  have opened : PredictedOpened mem
      { row with incarnation.agreed := a, now := if now > row.now then now else row.now }
      seqWire (UScalar.cast .U16 (w3 &&& 65535#u32)) ack row1 := by
    replace hrow1 := ite_cases' hrow1; rcases hrow1 with ⟨hdue, hrun⟩ | ⟨hnot, hkept⟩
    · obtain ⟨wide, widened, hrun⟩ := Library.bind_ok_inv hrun
      obtain rfl := Library.ok_inj widened
      obtain ⟨offered, shifted, hrun⟩ := Library.bind_ok_inv hrun
      exact .ackOfSyn (by simpa only [Bool.or_eq_true, synRcvd_iff, decide_eq_true_eq] using hdue)
        shifted hrun
    · obtain rfl := Library.ok_inj hkept
      exact .kept (by simpa only [Bool.or_eq_true, synRcvd_iff, decide_eq_true_eq] using hnot)
  bndl i34; bnd offered hoff; bnd i35 h35
  obtain rfl : i35 = if offered > row1.incarnation.send.max_window then offered
      else row1.incarnation.send.max_window := by
    rw [ite_ok'] at h35; exact (Library.ok_inj h35).symm
  bnd row2 h2; bnd row3 h3
  replace h := Library.bind_ok_inv h; obtain ⟨⟨st, row4⟩, hafter, h⟩ := h
  bnd b4 hb4'
  cases st with
  | Go =>
    obtain rfl : b4 = true := (Library.ok_inj hb4').symm
    replace h := Library.bind_ok_inv h; obtain ⟨tup, htup, -⟩ := h
    replace htup := Library.bind_ok_inv htup; obtain ⟨⟨s3, b6⟩, hs3, htup⟩ := htup
    replace htup := Library.bind_ok_inv htup; obtain ⟨⟨i37, r2, rc1⟩, hi37, htup⟩ := htup
    replace htup := Library.bind_ok_inv htup; obtain ⟨u, hu, -⟩ := htup
    have hts := TcpLayerTopDataTakePredictedRow.ts_block row4 stamps
    have e1 := Library.ok_inj (hs3.symm.trans hts.1)
    simp only [Prod.mk.injEq] at e1
    obtain ⟨rfl, rfl⟩ := e1
    have e2 := Library.ok_inj (hi37.symm.trans hts.2)
    simp only [Prod.mk.injEq] at e2
    obtain ⟨rfl, rfl, rfl⟩ := e2
    have unsent_ok : conn.Conn.unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst (tsAfter row4 stamps) = ok u := by
      rw [tsAfter_frame]; exact hu
    exact fin _ (.taken_go long header hmut hrx hwake tests options hlift inside hpc total_eq hsum hv
      opened hoff h2 h3 hafter unsent_ok)
  | Drop =>
    exact fin _ (.taken_other long header hmut hrx hwake tests options hlift inside hpc total_eq hsum
      hv opened hoff h2 h3 hafter (by intro e; cases e))
  | Reset x =>
    exact fin _ (.taken_other long header hmut hrx hwake tests options hlift inside hpc total_eq hsum
      hv opened hoff h2 h3 hafter (by intro e; cases e))

end

/-- The effect lemma of `Tcp::take_predicted_state_ack`. -/
theorem Tcp.take_predicted_state_ack_effect (self : Tcp M Bf Rn Rw Ow) (at_ : Usize)
    (bytes : Slice U8) (now : U64) (r : Option Arrived × Tcp M Bf Rn Rw Ow) :
    Tcp.take_predicted_state_ack mem self at_ bytes now = ok r ↔
      TakePredictedStateAckRun mem self at_ bytes now r :=
  ⟨run_of_ok mem, run_ok mem⟩

end TcpEffect
