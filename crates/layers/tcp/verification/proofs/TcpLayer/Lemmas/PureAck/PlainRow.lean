import TcpLayer.Effect.Arrive.AckOfSyn
import TcpLayer.Effect.Arrive.TakeWindow
import TcpLayer.Lemmas.Arrive.AdvanceUnaHotFields
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveFinSpec
import TcpLayer.Lemmas.PureAck.Steps
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec

/-! # A row with every optional feature off keeps them off through a pure ACK -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpEffect

set_option autoImplicit false

namespace TcpLayerPureAck

/-- `Kept x y` for a step that writes none of the fields `Kept` reads, or clears the
TIME-WAIT reopen mark or the R1 advice. -/
local macro "kept_rfl" : tactic =>
  `(tactic| (constructor <;> first | rfl | exact id | exact fun _ => rfl))

section conn
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- What the steps keep of the fields `Plain` reads, the mask, the recovery and the
congestion window apart. -/
private structure Kept (x y : conn.Conn B E) : Prop where
  settings : y.settings = x.settings
  ecn : y.ecn = x.ecn
  agreed : y.agreed = x.agreed
  urgent : y.send_cold.urgent_active = x.send_cold.urgent_active
  lossEnd : y.send_cold.prev_loss_end = x.send_cold.prev_loss_end
  sackDups : y.send_cold.sack_dups = x.send_cold.sack_dups
  recvCold : y.recv_cold = x.recv_cold
  sacked : y.sacked = x.sacked
  reopened : x.reopen.from_tw = false → y.reopen.from_tw = false
  advice : x.retrans.r1_advised = false → y.retrans.r1_advised = false

private theorem Kept.refl (x : conn.Conn B E) : Kept x x :=
  (by kept_rfl)

private theorem Kept.trans {x y z : conn.Conn B E} (p : Kept x y) (q : Kept y z) : Kept x z :=
  ⟨q.settings.trans p.settings, q.ecn.trans p.ecn, q.agreed.trans p.agreed,
    q.urgent.trans p.urgent, q.lossEnd.trans p.lossEnd, q.sackDups.trans p.sackDups,
    q.recvCold.trans p.recvCold,
    q.sacked.trans p.sacked, fun h => q.reopened (p.reopened h), fun h => q.advice (p.advice h)⟩

private theorem Kept.plain {x y : conn.Conn B E} (kept : Kept x y) (plain : Plain x)
    (recovery : y.congestion.recovery = .None)
    (mask : y.cold_mask.val &&& (conn.COLD_RX.val ||| conn.COLD_LIMITED.val) = 0) : Plain y where
  tos := (congrArg conn.Settings.tos kept.settings).trans plain.tos
  hopLimit := (congrArg conn.Settings.hop_limit kept.settings).trans plain.hopLimit
  algorithm := (congrArg conn.Settings.algorithm kept.settings).trans plain.algorithm
  ecn := by rw [kept.ecn, kept.agreed]; exact plain.ecn
  urgent := by rw [kept.urgent, kept.recvCold]; exact plain.urgent
  loss := ⟨kept.lossEnd.trans plain.loss.1, recovery, by rw [kept.sacked]; exact plain.loss.2.2⟩
  sackDups := kept.sackDups.trans plain.sackDups
  reopened := kept.reopened plain.reopened
  advice := kept.advice plain.advice
  mask := mask

/-! ## Opening -/

/-- Refreshing the mask of a plain row leaves only the bits it stores. -/
theorem refresh_plain {x y : conn.Conn B E}
    (run : conn.Conn.refresh_cold_mask iR iM eR eM x = ok y) (plain : Plain x)
    (stamps : x.agreed.stamps = .Off) (early : x.early.len = 0#usize)
    (window : 0 < x.send.window.val) :
    y = { x with incarnation.cold_mask := y.cold_mask } ∧
    y.cold_mask.val &&& conn.COLD_TX.val = 0 ∧
    y.cold_mask.val &&& (conn.COLD_RX.val ||| conn.COLD_LIMITED.val) = 0 ∧
    y.cold_mask.val &&& conn.COLD_IW.val = x.cold_mask.val &&& conn.COLD_IW.val := by
  have open_ : (x.send.window == 0#u64) = false := by
    rw [beq_eq_false_iff_ne]
    intro same
    rw [same] at window
    exact absurd window (by decide)
  have tx : coldTx x = false := by
    unfold coldTx
    simp [show x.tos = 0#u8 from plain.tos, show x.hop_limit = none from plain.hopLimit,
      plain.ecn, stamps, plain.urgent, plain.loss, open_, early, plain.algorithm]
  have rx : coldRx x = false := by
    unfold coldRx
    simp [plain.ecn, plain.urgent, plain.loss, plain.sackDups, plain.reopened, plain.advice, plain.algorithm]
  obtain ⟨i, shift, eval, _, _⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_eval iR iM eR eM x
  rw [run] at eval
  have result := Library.ok_inj eval
  have zero : i.val = 0 := by
    rw [rx] at shift
    obtain ⟨out, same, value, _⟩ := Library.ok_of_spec
      (UScalar.ShiftLeft_IScalar_spec (UScalar.cast_fromBool .U8 false) 1#i32
        (UScalar.size .U8) (by decide) (by decide) rfl)
    rw [Library.ok_inj (shift.symm.trans same), value]
    decide
  have value : y.cold_mask.val = x.cold_mask.val &&& 28 := by
    have words : ((conn.COLD_DEFERRED ||| conn.COLD_IW) ||| conn.COLD_LIMITED).val = 28 := by
      rewrite [conn.COLD_DEFERRED_eq, conn.COLD_IW_eq, conn.COLD_LIMITED_eq]; decide
    have none_ : (UScalar.cast_fromBool .U8 false).val = 0 := by decide
    rw [result, tx]
    change (((UScalar.cast_fromBool .U8 false) ||| i) ||| (x.cold_mask &&& _)).val = _
    rw [UScalar.val_or, UScalar.val_or, UScalar.val_and, words, zero, none_]
    simp
  have kept : x.cold_mask.val &&& conn.COLD_LIMITED.val = 0 := by
    have mask := congrArg (· &&& conn.COLD_LIMITED.val) plain.mask
    rw [conn.COLD_RX_val, conn.COLD_LIMITED_val] at *
    simpa only [Nat.and_assoc, show (2 ||| 16) &&& 16 = 16 by decide, Nat.zero_and] using mask
  refine ⟨by rw [result], ?_, ?_, ?_⟩
  · rw [value, conn.COLD_TX_val, Nat.and_assoc, show 28 &&& 1 = 0 by decide, Nat.and_zero]
  · rw [conn.COLD_LIMITED_val] at kept
    rw [value, conn.COLD_RX_val, conn.COLD_LIMITED_val, Nat.and_assoc,
      show 28 &&& (2 ||| 16) = 16 by decide, kept]
  · rw [value, conn.COLD_IW_val, Nat.and_assoc, show 28 &&& 8 = 8 by decide]

/-- What the ACK step starts from: the features off, the mask clear, and what the steps
before it kept. -/
private structure Ready (b x : conn.Conn B E) : Prop where
  plain : Plain x
  tx : x.cold_mask.val &&& conn.COLD_TX.val = 0
  iw : x.cold_mask.val &&& conn.COLD_IW.val = b.cold_mask.val &&& conn.COLD_IW.val
  una : x.send.una = b.send.una
  iss : x.send.iss = b.send.iss
  cwnd : x.congestion.cwnd = b.congestion.cwnd
  flight : x.flight = b.flight

private theorem shifted_pos {window : U16} {shift : U8} {wnd : U64} (small : shift.val ≤ 14)
    (opened : 0 < window.val) (run : UScalar.cast .U64 window <<< shift = ok wnd) : 0 < wnd.val := by
  obtain ⟨out, same, value⟩ :=
    TcpLayerTopCloseArriveAckOfSynSpec.window_shift_spec window shift small
  rw [Library.ok_inj (run.symm.trans same), value]
  exact Nat.mul_pos opened (Nat.two_pow_pos _)

private theorem opened_ready {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    {b x y : conn.Conn Bf Rn} {seqWire : U32} {window : U16} {ack : U64}
    (off : Plain x) (stamps : x.agreed.stamps = .Off) (early : x.early.len = 0#usize)
    (small : x.agreed.send_shift.val ≤ 14) (positive : 0 < window.val)
    (tx : x.state = .SynReceived ∨ x.send.una = x.send.iss ∨ x.cold_mask.val &&& conn.COLD_TX.val = 0)
    (mask : x.cold_mask = b.cold_mask) (una : x.send.una = b.send.una) (iss : x.send.iss = b.send.iss)
    (cong : x.congestion = b.congestion) (flight : x.flight = b.flight)
    (opened : TcpEffect.PredictedOpened mem x seqWire window ack y) : Ready b y := by
  cases opened with
  | kept notDue =>
    refine ⟨off, ?_, by rw [mask], una, iss, congrArg congestion.Congestion.cwnd cong, flight⟩
    rcases tx with h | h | h
    · exact absurd (Or.inl h) notDue
    · exact absurd (Or.inr h) notDue
    · exact h
  | ackOfSyn _ shift run =>
    cases (TcpEffect.ack_of_syn_effect _ _ _ _ x seqWire _ ack y).mp run with
    | established _ _ _ refresh | finWait1 _ _ _ refresh | other _ _ refresh =>
      obtain ⟨row, tx, rx, iw⟩ := refresh_plain _ _ _ _ refresh
        (off.frame rfl off.mask) stamps early (shifted_pos small positive shift)
      have kept : Kept x y := by rw [row]; kept_rfl
      refine ⟨kept.plain off (by rw [row]; exact off.loss.2.1) rx, tx, iw.trans (by rw [← mask]),
        ?_, ?_, ?_, ?_⟩
      · rw [row]; exact una
      · rw [row]; exact iss
      · rw [row]
        exact (congrArg congestion.Congestion.cwnd cong : x.congestion.cwnd = b.congestion.cwnd)
      · rw [row]; exact flight

/-! ## SND.UNA moves -/

private theorem timer_kept {x y : conn.Conn B E} {at_ : U64}
    (run : conn.Conn.set_retransmit iR iM eR eM x at_ = ok y) :
    Kept x y ∧ y.flight = x.flight ∧ y.cold_mask = x.cold_mask := by
  rw [conn.Conn.set_retransmit_eq] at run
  have result := run
  rw [← Library.ok_inj result]
  exact ⟨(by kept_rfl), rfl, rfl⟩

/-- The initial-window bit after the ACK leaves the handshake's edge. -/
private def IwAfter (x : conn.Conn B E) (ack : U64) (y : conn.Conn B E) : Prop :=
  (y.cold_mask.val &&& conn.COLD_IW.val ≠ 0 ↔
    if x.send.una.val ≤ x.send.iss.val + 1 then ack.val = x.send.iss.val + 1
    else x.cold_mask.val &&& conn.COLD_IW.val ≠ 0)

private theorem IwAfter.of_mask {x y z : conn.Conn B E} {ack : U64} (iw : IwAfter x ack y)
    (mask : z.cold_mask = y.cold_mask) : IwAfter x ack z := by
  unfold IwAfter at iw ⊢
  rw [mask]
  exact iw

private theorem next_val {iss next : U64} (run : iss + 1#u64 = ok next) :
    next.val = iss.val + 1 := by
  have := UScalar.add_equiv iss 1#u64
  rw [run] at this
  exact this.2.1

private theorem edge_kept {x y : conn.Conn B E} {issNext ack : U64} {buf : ring.Ring B}
    {acknowledged : Bool × flight.Flight E} (next : x.send.iss + 1#u64 = ok issNext)
    (run : AdvanceUnaHandshake iR iM eR eM (advanceUnaFlight x acknowledged) issNext ack buf y) :
    Kept x y ∧ y.flight = acknowledged.2 ∧ y.congestion = x.congestion ∧ IwAfter x ack y ∧
    (∀ bits : Nat, bits &&& conn.COLD_IW.val = 0 →
      y.cold_mask.val &&& bits = x.cold_mask.val &&& bits) := by
  have value := next_val next
  cases run with
  | past_edge past =>
    have beyond : ¬ x.send.una.val ≤ x.send.iss.val + 1 := by
      have : issNext.val < x.send.una.val := past
      omega
    refine ⟨(by kept_rfl), rfl, rfl, ?_, fun _ _ => rfl⟩
    unfold IwAfter
    rw [ite_eq_right beyond]
    exact Iff.rfl
  | left_edge early edge =>
    have before : x.send.una.val ≤ x.send.iss.val + 1 := by
      have : x.send.una.val ≤ issNext.val := early
      omega
    cases (left_handshake_edge_effect iR iM eR eM _ _ _ _).mp edge with
    | begin_data _ _ _ add | keep_rtt _ add =>
      refine ⟨(by kept_rfl), rfl, rfl, ?_, fun bits disjoint =>
        leftHandshakeMask_other_bits x.incarnation.cold_mask _ bits disjoint⟩
      have edgeVal := next_val add
      change _ = x.send.iss.val + 1 at edgeVal
      unfold IwAfter
      rw [ite_eq_left before]
      change (leftHandshakeMask x.incarnation.cold_mask _).val &&& conn.COLD_IW.val ≠ 0 ↔ _
      rw [leftHandshakeMask_iw_bit, conn.COLD_IW_val, ← edgeVal]
      simp [UScalar.eq_equiv]

private theorem congestion_kept {x y z : conn.Conn B E} {ack acked : U64}
    (run : AdvanceUnaCongestion iR iM eR eM x y ack acked none false z)
    (mask : y.cold_mask &&& (conn.COLD_RX ||| conn.COLD_LIMITED) = 0#u8)
    (calm : y.congestion.recovery = .None) :
    Kept y z ∧ z.flight = y.flight ∧ z.cold_mask = y.cold_mask := by
  cases run with
  | cold guard _ =>
    rcases guard with cold | echo
    · exact absurd mask cold
    · cases echo
  | fast _ _ sample fast _ =>
    obtain ⟨pass, r, sampled⟩ := sample_from_ack_congestion iR iM eR eM _ _ _ _ sample
    rw [sampled, TcpLayerTopDataGeneralGoAdvCong.hyAcked_recovery] at fast
    exact absurd (calm.symm.trans fast) (by intro h; cases h)
  | open_ack _ _ sample _ _ =>
    obtain ⟨_, _, _, row⟩ := sample_from_ack_changes iR iM eR eM _ _ _ _ sample
    rw [row]
    exact ⟨(by kept_rfl), rfl, rfl⟩

private theorem flight_kept_idle {table : flight.Flight E} {ack : U64}
    {acknowledged : Bool × flight.Flight E} (idle : table.retry_end = 0#u64)
    (run : flight.Flight.acknowledge eR eM table ack = ok acknowledged) : acknowledged.2 = table := by
  unfold flight.Flight.acknowledge at run
  rw [flight_has_retry_eq, bind_ok, idle] at run
  simp at run
  rw [← run]

private theorem advanced_kept {x z : conn.Conn B E} {ack : U64}
    (run : arrive.Conn.advance_una_inner iR iM eR eM x ack none false = ok z)
    (mask : x.cold_mask &&& (conn.COLD_RX ||| conn.COLD_LIMITED) = 0#u8)
    (calm : x.congestion.recovery = .None) :
    Kept x z ∧ IwAfter x ack z ∧ (x.flight.retry_end = 0#u64 → z.flight = x.flight) := by
  have middle {y y2 : conn.Conn B E} {issNext acked : U64} {buf : ring.Ring B}
      {acknowledged : Bool × flight.Flight E} (next : x.send.iss + 1#u64 = ok issNext)
      (table : flight.Flight.acknowledge eR eM x.flight ack = ok acknowledged)
      (edge : AdvanceUnaHandshake iR iM eR eM (advanceUnaFlight x acknowledged) issNext ack buf y)
      (cong : AdvanceUnaCongestion iR iM eR eM x y ack acked none false y2) :
      Kept x y2 ∧ IwAfter x ack y2 ∧ (x.flight.retry_end = 0#u64 → y2.flight = x.flight) := by
    obtain ⟨kept, tracked, same, iw, bits⟩ := edge_kept iR iM eR eM next edge
    have clear : y.cold_mask &&& (conn.COLD_RX ||| conn.COLD_LIMITED) = 0#u8 := by
      apply UScalar.eq_of_val_eq
      rw [UScalar.val_and, bits _ (by rw [conn.COLD_RX_eq, conn.COLD_LIMITED_eq, conn.COLD_IW_eq]; decide)]
      exact congrArg UScalar.val mask
    obtain ⟨kept2, tracked2, mask2⟩ := congestion_kept iR iM eR eM cong clear (by rw [same]; exact calm)
    exact ⟨kept.trans kept2, iw.of_mask mask2, fun idle =>
      tracked2.trans (tracked.trans (flight_kept_idle eR eM idle table))⟩
  cases (advance_una_inner_effect iR iM eR eM x ack none false z).mp run with
  | all_acked next _ _ _ _ table edge cong _ timer =>
    obtain ⟨kept, iw, tracked⟩ := middle next table edge cong
    cases timer with
    | set set =>
      obtain ⟨k, f, m⟩ := timer_kept iR iM eR eM set
      exact ⟨kept.trans { k with }, iw.of_mask m, fun idle => f.trans (tracked idle)⟩
  | in_flight next _ _ _ _ table edge cong _ _ timer =>
    obtain ⟨kept, iw, tracked⟩ := middle next table edge cong
    cases timer with
    | set set =>
      obtain ⟨k, f, m⟩ := timer_kept iR iM eR eM set
      exact ⟨kept.trans { k with advice := fun _ => k.advice rfl }, iw.of_mask m,
        fun idle => f.trans (tracked idle)⟩

/-! ## The window, and what follows the ACK -/

private theorem windowed_kept {x y : conn.Conn B E} {position una ack window : U64}
    (run : arrive.Conn.take_window iR iM eR eM x position una ack window = ok y)
    (opened : 0 < y.send.window.val) :
    Kept x y ∧ y.cold_mask = x.cold_mask ∧ y.congestion = x.congestion ∧ y.flight = x.flight := by
  have update {z : conn.Conn B E}
      (h : arrive.Conn.record_window iR iM eR eM x position ack window = ok z) :
      Kept x z ∧ z.cold_mask = x.cold_mask ∧ z.congestion = x.congestion ∧ z.flight = x.flight := by
    rw [record_window_eq] at h
    rw [← Library.ok_inj h, recordWindow_frame]
    exact ⟨(by kept_rfl), rfl, rfl, rfl⟩
  obtain @⟨taken, applied, rfl⟩ := (take_window_effect iR iM eR eM x position una ack window y).mp run
  suffices took : Kept x taken ∧ taken.cold_mask = x.cold_mask ∧ taken.congestion = x.congestion ∧
      taken.flight = x.flight by
    have open_ : taken.incarnation.send.window ≠ 0#u64 := fun zero => by
      rw [show (waitedRow (closedSince x taken)).send.window = 0#u64 from zero] at opened
      exact absurd opened (by decide)
    rw [closedSince_open fun _ => open_]
    exact ⟨took.1.trans (by kept_rfl), took.2⟩
  replace opened : 0 < taken.send.window.val := opened
  cases applied with
  | matched h => exact update h
  | shrunk_zero _ _ _ _ zwp =>
    obtain ⟨d, answered, row, _⟩ :=
      TcpLayerTopCloseArriveSyncSpec.zwp_acked_frame_spec iR iM eR eM _
    have send := congrArg (fun r : conn.Conn B E => r.send.window) row
    rw [Library.ok_inj (zwp.symm.trans answered), send] at opened
    exact absurd opened (by change ¬ 0 < (0#u64).val; decide)
  | shrunk_nonzero h _ _ _ _ =>
    obtain ⟨k, m, c, f⟩ := update h
    exact ⟨k.trans (by kept_rfl), m, c, f⟩

private theorem closed_mask (mask : U8) (k : Nat) (clear : mask.val &&& k = 0) :
    (mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).val &&& k = 0 := by
  rw [UScalar.val_and, Nat.and_assoc, Nat.and_comm _ k, ← Nat.and_assoc, clear, Nat.zero_and]

private theorem after_kept {x y : conn.Conn B E} {step : arrive.Step}
    (run : arrive.Conn.after_ack iR iM eR eM x = ok (step, y)) :
    Kept x y ∧ y.congestion = x.congestion ∧ y.send.window = x.send.window ∧
    (∀ k : Nat, x.cold_mask.val &&& k = 0 → y.cold_mask.val &&& k = 0) ∧
    (y.state ≠ .Closed → y.cold_mask = x.cold_mask ∧ y.flight = x.flight) := by
  have same : Kept x x ∧ x.congestion = x.congestion ∧ x.send.window = x.send.window ∧
      (∀ k : Nat, x.cold_mask.val &&& k = 0 → x.cold_mask.val &&& k = 0) ∧
      (x.state ≠ .Closed → x.cold_mask = x.cold_mask ∧ x.flight = x.flight) :=
    ⟨.refl x, rfl, rfl, fun _ => id, fun _ => ⟨rfl, rfl⟩⟩
  obtain ⟨step', y', run', still, moved⟩ := TcpLayerTopCloseArriveSpec.after_ack_spec iR iM eR eM x
  cases Library.ok_inj (run.symm.trans run')
  by_cases acked : (match x.incarnation.send.fin with
      | .Sent at' => x.incarnation.send.una.val > at'.val | _ => (false : Bool) = true)
  · obtain ⟨finWait1, closing, lastAck, other⟩ := moved acked
    by_cases h1 : x.incarnation.state = .FinWait1
    · obtain ⟨_, off, on⟩ := finWait1 h1
      obtain ⟨timers, marker, armed⟩ := armedFinWait2_row_shape (afterAckFinWait2 x)
      cases idle : x.incarnation.idle with
      | Off =>
        rw [off idle, armed]
        exact ⟨(by kept_rfl), rfl, rfl, fun _ => id, fun _ => ⟨rfl, rfl⟩⟩
      | On =>
        obtain ⟨_, _, row, _⟩ := on idle
        rw [row, armed]
        exact ⟨(by kept_rfl), rfl, rfl, fun _ => id, fun _ => ⟨rfl, rfl⟩⟩
    by_cases h2 : x.incarnation.state = .Closing
    · obtain ⟨_, _, row, _⟩ := closing h2
      rw [row]
      exact ⟨(by kept_rfl), rfl, rfl, fun _ => id, fun _ => ⟨rfl, rfl⟩⟩
    by_cases h3 : x.incarnation.state = .LastAck
    · obtain ⟨_, row⟩ := lastAck h3
      rw [row]
      exact ⟨(by kept_rfl), rfl, rfl,
        fun k clear => closed_mask x.cold_mask k clear, fun live => absurd rfl live⟩
    · rw [(other h1 h2 h3).2]; exact same
  · rw [(still acked).2]; exact same

end conn

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- The largest congestion window the code grows to (`congestion::LARGEST_WINDOW`). -/
private abbrev Capped (b : conn.Conn Bf Rn) : Prop := b.congestion.cwnd.val ≤ 1073725440

private theorem calls_plain {b row1 row2 row3 row4 : conn.Conn Bf Rn} {window : U16}
    {offered position una ack : U64} {step : arrive.Step} (ready : Ready b row1)
    (advanced : arrive.Conn.advance_una mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst (noted row1 window offered) ack none = ok row2)
    (windowed : arrive.Conn.take_window mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row2 position una ack offered = ok row3)
    (after : arrive.Conn.after_ack mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row3 = ok (step, row4))
    (opened : 0 < row4.send.window.val) :
    Plain row4 ∧ row4.cold_mask.val &&& conn.COLD_TX.val = 0 ∧
    (Capped b → b.congestion.cwnd.val ≤ row4.congestion.cwnd.val) ∧
    (row4.state ≠ .Closed → IwAfter b ack row4) ∧
    (b.flight.retry_end = 0#u64 → row4.state ≠ .Closed → row4.flight = b.flight) := by
  rw [advance_una_eq] at advanced
  have clear : row1.cold_mask &&& (conn.COLD_RX ||| conn.COLD_LIMITED) = 0#u8 := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.val_and, UScalar.val_or]
    exact ready.plain.mask
  obtain ⟨k1, iw, f1⟩ := advanced_kept _ _ _ _ advanced clear ready.plain.loss.2.1
  obtain ⟨bits, grows, calm⟩ := advance_una_inner_hot_fields_with_recovery _ _ _ _ advanced clear
    (by
      change row1.congestion.recovery ≠ .Fast
      rw [ready.plain.loss.2.1]
      intro h; cases h)
  obtain ⟨k3, c3, w3, m3, live⟩ := after_kept _ _ _ _ after
  obtain ⟨k2, m2, c2, f2⟩ := windowed_kept _ _ _ _ windowed (by rw [← w3]; exact opened)
  have k0 : Kept row1 row2 := { k1 with }
  have mask2 (k : Nat) (apart : k &&& conn.COLD_IW.val = 0) (zero : row1.cold_mask.val &&& k = 0) :
      row4.cold_mask.val &&& k = 0 :=
    m3 k (by rw [m2]; exact (bits k apart).trans zero)
  refine ⟨((k0.trans k2).trans k3).plain ready.plain (by rw [c3, c2]; exact calm)
      (mask2 _ (by rw [conn.COLD_RX_val, conn.COLD_LIMITED_val, conn.COLD_IW_val]; decide) ready.plain.mask),
    mask2 _ (by rw [conn.COLD_TX_val, conn.COLD_IW_val]; decide) ready.tx, ?_, ?_, ?_⟩
  · intro capped
    rw [c3, c2, ← ready.cwnd]
    exact grows (by change row1.congestion.cwnd.val ≤ _; rw [ready.cwnd]; exact capped)
  · intro alive
    unfold IwAfter at iw ⊢
    rw [(live alive).1, m2, ← ready.una, ← ready.iss, ← ready.iw]
    exact iw
  · intro idle alive
    rw [(live alive).2, f2, ← ready.flight]
    exact f1 (by change row1.flight.retry_end = _; rw [ready.flight]; exact idle)

/-- Everything `PlainAfter` states; the congestion window does not fall when it starts at
most at the largest window. -/
theorem plain_after_capped (laws : TcpStorageLaws mem) {b a : conn.Conn Bf Rn} {seqWire : U32}
    {window : U16} {ack clock : U64} (sound : WellFormedRow laws b) (ready : ReadyForAck b clock)
    (opened : 0 < window.val) (steps : Steps mem b seqWire window ack clock a) (plain : Plain b)
    (positive : 0 < a.send.window.val)
    (tx : b.state = .SynReceived ∨ b.send.una = b.send.iss ∨
      b.cold_mask.val &&& conn.COLD_TX.val = 0) :
    Plain a ∧ a.cold_mask.val &&& conn.COLD_TX.val = 0 ∧
    (Capped b → b.congestion.cwnd.val ≤ a.congestion.cwnd.val) ∧
    (a.state ≠ .Closed → IwAfter b ack a) ∧
    (b.flight.retry_end = 0#u64 → a.state ≠ .Closed → a.flight = b.flight) := by
  have start {row1 : conn.Conn Bf Rn}
      (run : TcpEffect.PredictedOpened mem { b with now := rowTime b clock } seqWire window ack row1) :
      Ready b row1 :=
    opened_ready mem (x := { b with now := rowTime b clock }) (Kept.plain (x := b) (by kept_rfl) plain
      plain.loss.2.1 plain.mask) ready.stamps ready.early sound.shift opened tx rfl rfl rfl rfl rfl run
  cases steps with
  | @go _ _ _ row4 _ unsent run _ advanced windowed after _ =>
    have owed : ∃ owes : Bool,
        TcpLayerTopDataGeneralPredictedAckState.owedAfter row4 unsent = { row4 with owes := owes } := by
      unfold TcpLayerTopDataGeneralPredictedAckState.owedAfter
      split
      · exact ⟨_, rfl⟩
      · exact ⟨row4.owes, rfl⟩
    obtain ⟨owes, row⟩ := owed
    rw [row] at positive ⊢
    obtain ⟨p, t, c, i, f⟩ := calls_plain (start run) advanced windowed after positive
    exact ⟨Kept.plain (x := row4) (by kept_rfl) p p.loss.2.1 p.mask,
      t, c, i, f⟩
  | @other _ _ _ row4 _ _ run _ advanced windowed after _ =>
    obtain ⟨p, t, c, i, f⟩ := calls_plain (start run) advanced windowed after positive
    exact ⟨Kept.plain (x := row4) (by kept_rfl) p p.loss.2.1 p.mask,
      t, c, i, f⟩

theorem plain_after (laws : TcpStorageLaws mem) {b a : conn.Conn Bf Rn} {seqWire : U32} {window : U16}
    {ack clock : U64} (sound : WellFormedRow laws b) (ready : ReadyForAck b clock)
    (_at : seq.wire b.recv.next = ok seqWire) (opened : 0 < window.val)
    (_new : b.send.una.val < ack.val ∧ ack.val ≤ b.send.max.val)
    (steps : Steps mem b seqWire window ack clock a) : PlainAfter b ack a := by
  intro plain positive tx
  obtain ⟨p, t, c, i, f⟩ := plain_after_capped laws sound ready opened steps plain positive tx
  exact ⟨p, t, c sound.windowCap.1, i, f⟩

end TcpLayerPureAck
