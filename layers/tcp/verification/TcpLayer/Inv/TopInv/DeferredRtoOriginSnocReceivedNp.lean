import RfcFormTcpReading
import RfcFormTcpHeldReadings
import TcpProtoSpec.WireRoundTrip
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Seq.Constants

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopInv

/-- Frame: `TwLive` reads the state, the TIME-WAIT deadline and
`tw_at_far`; a step keeping those (and `deferred_at`) keeps it. -/
theorem TwLive.frame {Bf Rn : Type} {at_ : U64} {row row' : conn.Conn Bf Rn}
    (h : TwLive at_ row) (est : row'.state = row.state)
    (etw : row'.timers.time_wait = row.timers.time_wait)
    (efar : row'.tw_at_far = row.tw_at_far) : TwLive at_ row' := by
  intro htw
  rcases h (est ▸ htw) with h | ⟨h1, h2⟩
  · exact Or.inl (by rw [etw]; exact h)
  · exact Or.inr ⟨etw.trans h1, efar.trans h2⟩

/-- A row out of TIME-WAIT satisfies `TwLive` vacuously. -/
theorem TwLive.of_ne {Bf Rn : Type} {at_ : U64} {row : conn.Conn Bf Rn}
    (h : row.state ≠ .TimeWait) : TwLive at_ row :=
  fun htw => absurd htw h

/-- `TwLive` of a TIME-WAIT row whose deadline is `min (A + 2 MSL) FAR`
(`tw_at_far` exactly when that sum is FAR) and `at_` lies below `A + 2 MSL`. -/
theorem TwLive.of_exact {Bf Rn : Type} {at_ : U64} {row : conn.Conn Bf Rn} {A : Nat}
    (hex : row.timers.time_wait.val = min (A + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
      row.tw_at_far = decide (A + 2 * TcpProtoSpec.mslMs = seq.FAR.val))
    (hlt : at_.val < A + 2 * TcpProtoSpec.mslMs) : TwLive at_ row := by
  intro _
  have hfar : seq.FAR.val = 18446744073709551615 := seq.FAR_val
  have hat : at_.val ≤ 18446744073709551615 := by scalar_tac
  obtain ⟨htw, hflag⟩ := hex
  by_cases hgt : seq.FAR.val < A + 2 * TcpProtoSpec.mslMs
  · right
    rw [Nat.min_eq_right (Nat.le_of_lt hgt)] at htw
    refine ⟨UScalar.eq_of_val_eq htw, ?_⟩
    rw [hflag]; exact decide_eq_false (by omega)
  · left; rw [htw, Nat.min_eq_left (by omega)]; exact hlt

/-- A deferred TIME-WAIT row with deadline `min (A + 2 MSL) FAR` was deferred
below `A + 2 MSL`. -/
theorem TwLive.lt_anchor {Bf Rn : Type} {at_ : U64} {row : conn.Conn Bf Rn} {A : Nat}
    (h : TwLive at_ row) (hst : row.state = .TimeWait)
    (hex : row.timers.time_wait.val = min (A + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
      row.tw_at_far = decide (A + 2 * TcpProtoSpec.mslMs = seq.FAR.val)) :
    at_.val < A + 2 * TcpProtoSpec.mslMs := by
  have hfar : seq.FAR.val = 18446744073709551615 := seq.FAR_val
  have hat : at_.val ≤ 18446744073709551615 := by scalar_tac
  obtain ⟨htw, hflag⟩ := hex
  rcases h hst with hlt | ⟨hf, hff⟩
  · rw [htw] at hlt; exact Nat.lt_of_lt_of_le hlt (Nat.min_le_left _ _)
  · rw [hf] at htw
    rw [hff] at hflag
    have hne : A + 2 * TcpProtoSpec.mslMs ≠ seq.FAR.val := of_decide_eq_false hflag.symm
    by_cases hle : A + 2 * TcpProtoSpec.mslMs ≤ seq.FAR.val
    · rw [Nat.min_eq_left hle] at htw; exact absurd htw.symm hne
    · omega

/-- Frame: `TimersPast` reads the state, the two deadlines, `tw_at_far`, and what the retransmission timer runs for. -/
theorem TimersPast.frame {Bf Rn : Type} {at_ : U64} {row row' : conn.Conn Bf Rn} (h : TimersPast at_ row)
    (state : row'.state = row.state) (closing : row'.timers.time_wait = row.timers.time_wait)
    (far : row'.tw_at_far = row.tw_at_far) (retransmit : row'.timers.retransmit = row.timers.retransmit := by rfl)
    (runs : row'.send.una.val < row'.send.max.val ∨ row'.retrans.first_handoff = .Deferred →
      row.send.una.val < row.send.max.val ∨ row.retrans.first_handoff = .Deferred := by exact id) :
    TimersPast at_ row' :=
  ⟨by rw [retransmit]; exact h.retransmit ∘ runs, h.closing.frame state closing far⟩

/-- Timers that run out after a time run out after any time before it. -/
theorem TimersPast.mono {Bf Rn : Type} {at_ later : U64} {row : conn.Conn Bf Rn} (h : TimersPast later row)
    (le : at_.val ≤ later.val) : TimersPast at_ row :=
  ⟨le.trans_lt ∘ h.retransmit, fun waiting => (h.closing waiting).imp_left le.trans_lt⟩

/-- Carry `TimersPast` from the old row `h` to the goal's row: by
definitional equality when the step keeps `deferred_at`, the state, the
two deadlines and `tw_at_far`, otherwise through `TimersPast.frame`
with the step's field equations from the context. -/
macro "deferred_tw " h:term : tactic => `(tactic| first
  | exact $h
  | exact TcpLayerTopInv.TimersPast.frame $h (by first | rfl | assumption)
      (by first | rfl | assumption) rfl (by first | rfl | assumption))

/-- The lifted sequence positions for the previous loss window. Its end is
within 2^31 of SND.UNA: it is SND.MAX, or one loss flight past SND.MAX at a
timeout, and both spans are bounded by the peer window. Outside a loss
episode SND.UNA is below its end; inside one a partial ACK can carry SND.UNA
past it while the log and the row both keep the window (RFC 6582 section 3.2
step 3 clears nothing). -/
def rowPreviousLoss {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  match (lossEpisode inc.agreed (entries inc.log)).2 with
   | none => row.send_cold.prev_loss_end = 0#u64
   | some w =>
       row.send_cold.prev_loss_end ≠ 0#u64 ∧
       UInt32.ofNat row.send_cold.prev_loss_start.val = w.start ∧
       UInt32.ofNat row.send_cold.prev_loss_end.val = w.windowEnd ∧
       row.send_cold.prev_loss_start.val < row.send_cold.prev_loss_end.val ∧
       ((lossEpisode inc.agreed (entries inc.log)).1 = none →
         row.send.una.val < row.send_cold.prev_loss_end.val) ∧
       row.send_cold.prev_loss_end.val - row.send_cold.prev_loss_start.val < 2147483648 ∧
       row.send_cold.prev_loss_start.val - row.send.una.val < 2147483648 ∧
       row.send_cold.prev_loss_end.val - row.send.una.val < 2147483648

/-- After a repairing receive no loss episode runs. -/
theorem lossEpisode_after_repair (a : Agreed) (tr : List (Entry Msg)) (x : Rx) (m : RecvMore)
    (hrep : repairs a tr x = true) : (lossEpisode a (tr ++ [.received x m])).1 = none := by
  unfold repairs at hrep
  unfold lossEpisode at hrep ⊢
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  generalize List.foldl _ (none, none) (prefixes tr) = acc at hrep ⊢
  obtain ⟨a1, a2⟩ := acc
  cases a1 with
  | none => cases hrep
  | some ep =>
    dsimp only at hrep ⊢
    have hp : proj (tr ++ [Entry.received x m]) = proj tr ++ [.received x] := by
      unfold proj; rw [List.filterMap_append]; rfl
    rw [hp, hrep]
    simp only [↓reduceIte]
    split <;> rfl

/-- The run at `early_last` holds every octet of the newest segment at or past RCV.NXT that did
not advance the Acknowledgment Number (`newestOctet`): `hold_early` names the run it adds or
merges the segment into (RFC 2018 section 4, the first SACK block). -/
def EarlyLastNewest {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    (lwE : PoolProofs.Lawful eR eM) (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  HasFourTuple row.state → 0 < row.early.len.val →
    ∀ y, newestOctet inc.agreed inc.proto y = true →
      TcpProtoSpec.le32 (UInt32.ofNat row.recv.next.val) y = true →
      row.recv_cold.early_last.val < row.early.len.val ∧
      ∃ r ∈ (lwE.view row.early.rows).val[row.recv_cold.early_last.val]?,
        ∃ p, r.start.val ≤ p ∧ p < r.«end».val ∧ y = UInt32.ofNat p

/-- The serial window of an owed ACK of `n` across a receive: while RCV.NXT
moves forward from `a` to `b`, up to the offered edge `e`, the distance from
`n` to RCV.NXT plus the rest of the window stays below 2^31, so `n` stays at or
below RCV.NXT in the 32-bit sequence order (RFC 9293 section 3.4). -/
theorem owedWindow_after_receive (n : UInt32) {a b e : Nat}
    (hd : (UInt32.ofNat a - n).toNat + (e - a) < 2147483648) (hab : a ≤ b) (hbe : b ≤ e) :
    le32 n (UInt32.ofNat b) = true ∧ (UInt32.ofNat b - n).toNat + (e - b) < 2147483648 := by
  have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
  have hn : n.toNat < 4294967296 := n.toNat_lt
  have ka : (UInt32.ofNat a - n).toNat = (4294967296 - n.toNat + a % 4294967296) % 4294967296 := by
    rw [UInt32.toNat_sub, UInt32.toNat_ofNat', h32]
  have kb : (UInt32.ofNat b - n).toNat = (4294967296 - n.toNat + b % 4294967296) % 4294967296 := by
    rw [UInt32.toNat_sub, UInt32.toNat_ofNat', h32]
  rw [ka] at hd
  refine ⟨?_, ?_⟩
  · rw [TcpLayerArrive.le32_nat]
    simp only [UInt32.toNat_ofNat', decide_eq_true_eq]
    rw [h32]
    omega
  · rw [kb]
    omega

theorem HoldSpan.clock_mono {holdEnd before after : U64} (span : HoldSpan holdEnd before)
    (clock : before.val ≤ after.val) : HoldSpan holdEnd after := by
  obtain ⟨armed, rto, past, rest⟩ := span
  exact ⟨armed, rto, past.trans clock, rest⟩

/-- A hold that starts now, with an RTO in its range. -/
theorem HoldSpan.of_now {Bf Rn : Type} {row : conn.Conn Bf Rn} {clock : U64}
    (least : 1000 ≤ row.rtt.rto.val) (most : row.rtt.rto.val ≤ 60000)
    (now : row.now.val ≤ clock.val) :
    HoldSpan (core.num.U64.saturating_add row.now (TcpEffect.rtoMs row)) clock := by
  refine ⟨row.now.val, row.rtt.rto.val, now, least, most, ?_⟩
  rw [core.num.U64.saturating_add_val_eq, TcpEffect.rtoMs_val]
  change 1000 ≤ row.incarnation.rtt.rto.val at least
  change row.incarnation.rtt.rto.val ≤ 60000 at most
  have far : seq.FAR.val = 18446744073709551615 := by
    simp [seq.FAR_eq, core.num.U64.MAX, U64.rMax]
  have most' : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
    simp [U64.max, U64.numBits]
  rw [most', far]
  change _ = min (row.now.val + row.incarnation.rtt.rto.val) _
  omega

/-- A hold without an end in time needs a clock near its limit. -/
theorem HoldSpan.far {holdEnd clock : U64} (span : HoldSpan holdEnd clock)
    (far : holdEnd = seq.FAR) : seq.FAR.val / 2 ≤ clock.val := by
  obtain ⟨armed, rto, past, -, most, value⟩ := span
  rw [far] at value
  have limit : seq.FAR.val = 18446744073709551615 := by
    simp [seq.FAR_eq, core.num.U64.MAX, U64.rMax]
  omega

/-- The end of a hold is at least one second after a time that has passed. -/
theorem HoldSpan.floor {holdEnd clock : U64} (span : HoldSpan holdEnd clock) :
    ∃ armed, armed ≤ clock.val ∧ min (armed + 1000) seq.FAR.val ≤ holdEnd.val := by
  obtain ⟨armed, rto, past, least, -, value⟩ := span
  exact ⟨armed, past, by omega⟩

theorem EcnHoldClock.of_closed {Bf Rn : Type} {row : conn.Conn Bf Rn} {clock : U64}
    (closed : row.state = .Closed) : EcnHoldClock row clock := by
  intro four
  rw [closed] at four
  exact False.elim four

theorem EcnHoldClock.of_time_wait {Bf Rn : Type} {row : conn.Conn Bf Rn} {clock : U64}
    (waiting : row.state = .TimeWait) : EcnHoldClock row clock :=
  fun _ live => (live waiting).elim

/-- Without a hold there is nothing to say. -/
theorem EcnHoldClock.of_free {Bf Rn : Type} {row : conn.Conn Bf Rn} {clock : U64}
    (free : row.ecn.timer_hold = false) : EcnHoldClock row clock :=
  fun _ _ held => absurd held (by rw [free]; exact Bool.false_ne_true)

theorem EcnHoldClock.of_frame {Bf Rn : Type} {before after : conn.Conn Bf Rn}
    {beforeClock afterClock : U64} (prior : EcnHoldClock before beforeClock)
    (state : after.state = before.state)
    (hold : after.ecn.timer_hold = true → before.ecn.timer_hold = true)
    (timer : after.timers.retransmit = before.timers.retransmit)
    (clock : beforeClock.val ≤ afterClock.val)
    (holdEnd : after.ecn.timer_hold = true → after.ecn.hold_end = before.ecn.hold_end := by
      intro _; rfl)
    (now : before.now.val ≤ after.now.val := by exact Nat.le_refl _) :
    EcnHoldClock after afterClock := by
  intro four live held
  obtain ⟨saturated, span, opened⟩ := prior (state ▸ four) (state ▸ live) (hold held)
  refine ⟨fun far => (saturated (timer.symm.trans far)).trans clock, ?_, state ▸ opened⟩
  rw [holdEnd held]
  exact span.clock_mono now

theorem EcnHoldClock.clock_mono {Bf Rn : Type} {row : conn.Conn Bf Rn}
    {beforeClock afterClock : U64} (prior : EcnHoldClock row beforeClock)
    (clock : beforeClock.val ≤ afterClock.val) : EcnHoldClock row afterClock :=
  prior.of_frame rfl id rfl clock

/-- A row in SYN-RECEIVED holds nothing back for an echo. -/
theorem EcnHoldClock.unheld {Bf Rn : Type} {row : conn.Conn Bf Rn} {clock : U64}
    (prior : EcnHoldClock row clock) (state : row.state = .SynReceived) : row.ecn.timer_hold = false := by
  by_contra held
  exact (prior (by rw [state]; trivial) (by rw [state]; nofun) (by simpa using held)).2.2 state

theorem EcnHoldClock.rto_progress {Bf Rn : Type} {row : conn.Conn Bf Rn} {clock : U64}
    (prior : EcnHoldClock row clock) (four : HasFourTuple row.state) (live : row.state ≠ .TimeWait)
    (held : row.ecn.timer_hold = true) (far : row.timers.retransmit = seq.FAR) :
    RtoProgressClock row clock :=
  Or.inr ⟨held, (prior four live held).1 far⟩

section ProbeClock

variable {M : Type}

/-- An entry that is no received segment, no lower-layer deferral and no close
keeps the deferred origin. -/
theorem deferredRtoOrigin_snoc_keep (a : Agreed) (tr : List (Entry M)) (e : Entry M)
    (hr : ∀ x m, e ≠ .received x m) (hd : ∀ t y s, e ≠ .lowerDeferred t y s)
    (hc : ∀ t c, e ≠ .wire (.closed t c)) :
    deferredRtoOrigin a (tr ++ [e]) = deferredRtoOrigin a tr := by
  unfold deferredRtoOrigin
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  cases e with
  | received x m => exact absurd rfl (hr x m)
  | lowerDeferred t y s => exact absurd rfl (hd t y s)
  | wire w =>
    cases w with
    | closed t c => exact absurd rfl (hc t c)
    | _ => rfl
  | _ => rfl

/-- An entry that keeps the deferred origin and the probe count keeps the probe clock. -/
theorem rtoProbeSince_snoc_keep (a : Agreed) (tr : List (Entry M)) (e : Entry M) (y : UInt32)
    (hr : ∀ x m, e ≠ .received x m) (hd : ∀ t y s, e ≠ .lowerDeferred t y s)
    (hc : ∀ t c, e ≠ .wire (.closed t c))
    (hprobe : probeTransmissions a (tr ++ [e]) y = probeTransmissions a tr y) :
    rtoProbeSince a (tr ++ [e]) y = rtoProbeSince a tr y :=
  rtoProbeSince_congr (deferredRtoOrigin_snoc_keep a tr e hr hd hc) hprobe

/-- A received segment that keeps the oldest outstanding position and is no
processed ACK in the zero-window regime keeps the deferred origin. -/
theorem deferredRtoOrigin_snoc_received_keep (a : Agreed) (tr : List (Entry M)) (x : Rx)
    (m : RecvMore)
    (hsame : earliestOutstanding a (proj (tr ++ [.received x m])) = earliestOutstanding a (proj tr))
    (hquiet : (x.seg.header.flags.ack && x.d.action == .process &&
      (zeroWindowRegime a (proj tr) || zeroWindowRegime a (proj (tr ++ [.received x m])))) = false) :
    deferredRtoOrigin a (tr ++ [.received x m]) = deferredRtoOrigin a tr := by
  unfold deferredRtoOrigin
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only
  rw [hsame, hquiet]
  simp

/-- A received segment that is not processed keeps the deferred origin when it
keeps the sending state. -/
theorem deferredRtoOrigin_snoc_received_np (a : Agreed) (tr : List (Entry M)) (x : Rx)
    (m : RecvMore) (hnp : x.d.action ≠ .process)
    (hsnd : sndState a (proj (tr ++ [.received x m])) = sndState a (proj tr)) :
    deferredRtoOrigin a (tr ++ [.received x m]) = deferredRtoOrigin a tr := by
  refine deferredRtoOrigin_snoc_received_keep a tr x m (by unfold earliestOutstanding; rw [hsnd]) ?_
  have hb : (x.d.action == .process) = false := by
    cases hx : x.d.action <;> first | exact absurd hx hnp | rfl
  simp [hb]

/-- After a processed ACK in the zero-window regime no deferred origin carries
a probe clock. -/
theorem deferredProbe_snoc_received_zw (a : Agreed) (tr : List (Entry M)) (x : Rx)
    (m : RecvMore) (y : UInt32)
    (h : (x.seg.header.flags.ack && x.d.action == .process &&
      (zeroWindowRegime a (proj tr) || zeroWindowRegime a (proj (tr ++ [.received x m])))) = true) :
    ((deferredRtoOrigin a (tr ++ [.received x m])).filter (fun o => o.seq == y)).bind (·.probe) =
      none := by
  unfold deferredRtoOrigin
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  generalize List.foldl _ none (prefixes tr) = prev
  dsimp only
  split
  · rfl
  · split
    · rfl
    · cases prev with
      | none => rfl
      | some o =>
        simp only [Option.map, Option.filter]
        split <;> rfl

/-- After a processed ACK in the zero-window regime the probe count restarts. -/
theorem probeTransmissions_snoc_received_zw (a : Agreed) (tr : List (Entry M)) (x : Rx)
    (m : RecvMore) (y : UInt32)
    (h : (x.seg.header.flags.ack && x.d.action == .process &&
      (zeroWindowRegime a (proj tr) || zeroWindowRegime a (proj (tr ++ [.received x m])))) = true) :
    probeTransmissions a (tr ++ [.received x m]) y = (0, none) := by
  unfold probeTransmissions
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  generalize List.foldl _ (0, none) (prefixes tr) = prev
  dsimp only
  rw [h, Bool.or_true]
  rfl

end ProbeClock

/-- Entries that carry neither a receive, a congestion update nor a timeout
leave the CUBIC bounds unchanged. -/
theorem cubicCaBounds_snoc_quiet {M : Type} (a : Agreed) (tr : List (Entry M)) (e : Entry M)
    (noReceive : ∀ x m, e ≠ .received x m) (noCongestion : ∀ t c, e ≠ .congestion t c)
    (noTimeout : ∀ t, e ≠ .timerExpired t) :
    cubicCaBounds a (tr ++ [e]) = cubicCaBounds a tr := by
  unfold cubicCaBounds
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append]
  cases e <;> first
    | rfl
    | exact absurd rfl (noReceive _ _)
    | exact absurd rfl (noCongestion _ _)
    | exact absurd rfl (noTimeout _)

/-- A receive that acknowledges no new sequence space keeps the CUBIC bounds. -/
theorem cubicCaBounds_snoc_no_new_ack {M : Type} (a : Agreed) (tr : List (Entry M))
    (x : Rx) (m : RecvMore) (noAdvance : acksNew a (proj tr) x = false) :
    cubicCaBounds a (tr ++ [.received x m]) = cubicCaBounds a tr := by
  unfold cubicCaBounds
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  cases current : congestionNow tr <;> simp [current, noAdvance]

/-- CUBIC's congestion-avoidance state against the log (RFC 9438 sections 4.2-4.3).
While a CUBIC avoidance epoch is active (`epoch_active`, set only by the
avoidance arm of `congestion::cubic_new_ack`) and the row is not in TIME-WAIT, the
connection is synchronized, runs CUBIC outside fast recovery, has acknowledged data
past its SYN, and its Reno-friendly estimate `W_est` is within the log's
`cubicCaBounds` W_est bound (or the current cwnd), with the carried remainders
`est_rem` and `cwnd_cnt` below one step (`17 * cwnd`, `cwnd`). The next avoidance
ACK then grows cwnd within `cubicCaBounds` (`TcpLayerTopCubicSync`). -/
def rowCubicSync {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  HasFourTuple row.state → row.state ≠ .TimeWait → row.cc.cubic.epoch_active = true →
    established inc.agreed inc.proto = true ∧ row.settings.algorithm = .Cubic ∧
    row.congestion.recovery ≠ .Fast ∧ row.send.iss.val + 1 < row.send.una.val ∧
    row.cc.cubic.w_est.val ≤
      max (cubicCaBounds inc.agreed (entries inc.log)).2 row.congestion.cwnd.val ∧
    row.cc.cubic.est_rem.val < 17 * row.congestion.cwnd.val ∧
    row.cc.cubic.cwnd_cnt.val < row.congestion.cwnd.val

/-- The offer grows with the room: an offer that announces more than the kept window still
does after more room is freed. -/
theorem wndOf_scaled_mono {r1 r2 kept next sh step : Nat} (hr : r1 ≤ r2)
    (h : kept < wndScaled (wndOf r1 kept next sh step) sh) :
    kept < wndScaled (wndOf r2 kept next sh step) sh := by
  have hle := wndScaled_le (wndOf r1 kept next sh step) sh
  unfold wndOf at h hle ⊢
  by_cases e1 : r1 = kept
  · rw [ite_eq_left e1] at h hle; omega
  rw [ite_eq_right e1] at h hle
  by_cases s1 : kept + step ≤ r1
  swap
  · rw [ite_eq_right s1] at h hle; omega
  rw [ite_eq_left s1] at h hle
  rw [ite_eq_right (by omega : ¬ r2 = kept), ite_eq_left (by omega : kept + step ≤ r2)]
  by_cases n1 : 4611686018427387904 - 2 ^ 31 ≤ next
  · rw [ite_eq_left n1] at h
    rw [ite_eq_left n1]
    by_cases c1 : next + min r1 (65535 * 2 ^ sh) < 4611686018427387904 - 1
    · rw [ite_eq_left c1] at h
      by_cases c2 : next + min r2 (65535 * 2 ^ sh) < 4611686018427387904 - 1
      · rw [ite_eq_left c2]; exact lt_of_lt_of_le h (wndScaled_mono sh hr)
      · rw [ite_eq_right c2]
        rw [← wndScaled_min] at h
        exact lt_of_lt_of_le h (wndScaled_mono sh (by omega))
    · rw [ite_eq_right c1] at h
      rw [ite_eq_right (by
        have : min r1 (65535 * 2 ^ sh) ≤ min r2 (65535 * 2 ^ sh) := min_le_min hr (Nat.le_refl _)
        omega)]
      exact h
  · rw [ite_eq_right n1] at h
    rw [ite_eq_right n1]
    exact lt_of_lt_of_le h (wndScaled_mono sh hr)

/-- A RECEIVE that returned octets gives `ReadSinceAck`. -/
theorem readSinceAck_snoc_receive (tr : List (Entry Msg)) (t : Nat) (d : Bytes)
    (hd : 0 < d.length) : ReadSinceAck (tr ++ [.user t (.receive d)]) := by
  intro j t0 n hj hjt _ _ _ _
  have hjl : j < tr.length := by
    simp only [List.length_append, List.length_singleton] at hj
    by_contra hge
    have : j = tr.length := by omega
    subst this
    simp at hjt
  rw [List.take_append_of_le_length (Nat.le_of_lt hjl), receivedStream_append',
    List.length_append]
  have hle : (receivedStream (tr.take j)).length ≤ (receivedStream tr).length := by
    conv_rhs => rw [← List.take_append_drop j tr]
    rw [receivedStream_append', List.length_append]; omega
  have hr : (receivedStream ([Entry.user t (.receive d)] : List (Entry Msg))).length = d.length := by
    simp [receivedStream]
  omega

/-- The persist-probe latch of `onlyZeroWindowProbeOutstanding`: some segment was sent
as the one-octet probe at SND.UNA with nothing else outstanding into a zero effective
window, and no ACK has moved SND.UNA since. -/
def probeLatched (a : TcpProtoSpec.Agreed) (p : List TcpProtoSpec.Event) : Bool :=
  let zero q := TcpProtoSpec.adoptedZero a q
  (TcpProtoSpec.withPrefix p).foldl (fun probe pe =>
    let before := TcpProtoSpec.sndState a pe.1
    match pe.2 with
    | .sent x =>
      probe || (zero pe.1 && before.synAcked && before.nxt == before.una &&
        x.seg.firstDataSeq == before.una && x.seg.data.length == 1 && x.seg.segLen == 1)
    | .received _ => probe && (TcpProtoSpec.sndStep a before pe).una == before.una
    | .closed .. => false
    | _ => probe) false

/-- The latch after one more event. -/
theorem probeLatched_snoc (a : TcpProtoSpec.Agreed) (p : List TcpProtoSpec.Event)
    (e : TcpProtoSpec.Event) :
    probeLatched a (p ++ [e]) =
      (let before := TcpProtoSpec.sndState a p
       match e with
       | .sent x =>
         probeLatched a p || (TcpProtoSpec.adoptedZero a p && before.synAcked &&
           before.nxt == before.una && x.seg.firstDataSeq == before.una &&
           x.seg.data.length == 1 && x.seg.segLen == 1)
       | .received _ =>
         probeLatched a p && (TcpProtoSpec.sndStep a before (p, e)).una == before.una
       | .closed .. => false
       | _ => probeLatched a p) := by
  unfold probeLatched
  rw [withPrefix_snoc_latch, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- A send keeps the latch. -/
theorem probeLatched_snoc_sent (a : TcpProtoSpec.Agreed) (p : List TcpProtoSpec.Event)
    (x : TcpProtoSpec.Tx) (h : probeLatched a p = true) :
    probeLatched a (p ++ [.sent x]) = true := by
  rw [probeLatched_snoc]; simp [h]

/-- An arrival that leaves SND.UNA where it was keeps the latch. -/
theorem probeLatched_snoc_received (a : TcpProtoSpec.Agreed) (p : List TcpProtoSpec.Event)
    (x : TcpProtoSpec.Rx) (h : probeLatched a p = true)
    (huna : (TcpProtoSpec.sndState a (p ++ [.received x])).una = (TcpProtoSpec.sndState a p).una) :
    probeLatched a (p ++ [.received x]) = true := by
  have hs : TcpProtoSpec.sndState a (p ++ [.received x]) =
      TcpProtoSpec.sndStep a (TcpProtoSpec.sndState a p) (p, .received x) := by
    unfold TcpProtoSpec.sndState
    rw [withPrefix_snoc_latch, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [hs] at huna
  rw [probeLatched_snoc]; simp [h, huna]

/-- A send of the one-octet probe at SND.UNA with nothing outstanding into a zero effective
window sets the latch. -/
theorem probeLatched_snoc_probe (a : TcpProtoSpec.Agreed) (p : List TcpProtoSpec.Event)
    (x : TcpProtoSpec.Tx) (hz : TcpProtoSpec.adoptedZero a p = true)
    (hsa : (TcpProtoSpec.sndState a p).synAcked = true)
    (hnx : (TcpProtoSpec.sndState a p).nxt = (TcpProtoSpec.sndState a p).una)
    (hfd : x.seg.firstDataSeq = (TcpProtoSpec.sndState a p).una)
    (hlen : x.seg.data.length = 1) (hsl : x.seg.segLen = 1) :
    probeLatched a (p ++ [.sent x]) = true := by
  rw [probeLatched_snoc]; simp [hz, hsa, hnx, hfd, hlen, hsl]

/-- An event other than a send, an arrival or the close keeps the latch. -/
theorem probeLatched_snoc_of (a : TcpProtoSpec.Agreed) (p : List TcpProtoSpec.Event)
    (e : TcpProtoSpec.Event) (hs : ∀ x, e ≠ .sent x) (hr : ∀ x, e ≠ .received x)
    (hc : ∀ t c, e ≠ .closed t c) :
    probeLatched a (p ++ [e]) = probeLatched a p := by
  rw [probeLatched_snoc]
  cases e <;> simp_all

theorem probeLatched_snoc_received_iff (a : TcpProtoSpec.Agreed) (p : List TcpProtoSpec.Event)
    (x : TcpProtoSpec.Rx)
    (huna : (TcpProtoSpec.sndState a (p ++ [.received x])).una = (TcpProtoSpec.sndState a p).una) :
    probeLatched a (p ++ [.received x]) = probeLatched a p := by
  have hstep : (TcpProtoSpec.sndStep a (TcpProtoSpec.sndState a p) (p, .received x)).una =
      (TcpProtoSpec.sndState a p).una := by
    have : TcpProtoSpec.sndState a (p ++ [.received x]) =
        TcpProtoSpec.sndStep a (TcpProtoSpec.sndState a p) (p, .received x) := by
      unfold TcpProtoSpec.sndState
      rw [withPrefix_snoc_latch, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [← this]; exact huna
  rw [probeLatched_snoc]; simp [hstep]

theorem probeLatched_snoc_received_false (a : TcpProtoSpec.Agreed) (p : List TcpProtoSpec.Event)
    (x : TcpProtoSpec.Rx)
    (huna : (TcpProtoSpec.sndState a (p ++ [.received x])).una ≠ (TcpProtoSpec.sndState a p).una) :
    probeLatched a (p ++ [.received x]) = false := by
  have hstep : (TcpProtoSpec.sndStep a (TcpProtoSpec.sndState a p) (p, .received x)).una ≠
      (TcpProtoSpec.sndState a p).una := by
    have : TcpProtoSpec.sndState a (p ++ [.received x]) =
        TcpProtoSpec.sndStep a (TcpProtoSpec.sndState a p) (p, .received x) := by
      unfold TcpProtoSpec.sndState
      rw [withPrefix_snoc_latch, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [← this]; exact huna
  rw [probeLatched_snoc]; simp [hstep]

theorem probeLatched_snoc_received_of_false (a : TcpProtoSpec.Agreed) (p : List TcpProtoSpec.Event)
    (x : TcpProtoSpec.Rx) (hf : probeLatched a p = false) :
    probeLatched a (p ++ [.received x]) = false := by
  rw [probeLatched_snoc]; simp [hf]

theorem synAcked_of_probeLatched (a : TcpProtoSpec.Agreed) :
    ∀ p : List TcpProtoSpec.Event, probeLatched a p = true →
      (TcpProtoSpec.sndState a p).synAcked = true := by
  have stepSyn : ∀ (st : TcpProtoSpec.SndState) (q : List TcpProtoSpec.Event) (e : TcpProtoSpec.Event),
      st.synAcked = true → (∀ t c, e ≠ .closed t c) →
      (TcpProtoSpec.sndStep a st (q, e)).synAcked = true := by
    intro st q e hsa hnc
    cases e with
    | sent t =>
      unfold TcpProtoSpec.sndStep; dsimp only
      split_ifs <;> (try exact hsa) <;> (cases st.iss <;> exact hsa)
    | received x =>
      unfold TcpProtoSpec.sndStep; dsimp only
      split_ifs <;> simp [hsa]
    | closed t c => exact (hnc t c rfl).elim
    | _ => exact hsa
  intro p
  induction p using List.reverseRecOn with
  | nil => intro h; cases h
  | append_singleton p e ih =>
    intro h
    rw [probeLatched_snoc] at h
    simp only [TcpProtoSpec.sndState, withPrefix_snoc_latch, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
    cases e with
    | sent x =>
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with hp | ⟨⟨⟨⟨⟨_, hsa⟩, _⟩, _⟩, _⟩, _⟩
      · exact stepSyn _ p (.sent x) (ih hp) (fun _ _ h0 => by cases h0)
      · exact stepSyn _ p (.sent x) hsa (fun _ _ h0 => by cases h0)
    | received x =>
      simp only [Bool.and_eq_true] at h
      exact stepSyn _ p (.received x) (ih h.1) (fun _ _ h0 => by cases h0)
    | closed _ _ => cases h
    | _ => exact stepSyn _ p _ (ih h) (fun _ _ h0 => by cases h0)

theorem probeLatched_eq_false_of_not_synAcked (a : TcpProtoSpec.Agreed) (p : List TcpProtoSpec.Event)
    (h : (TcpProtoSpec.sndState a p).synAcked = false) :
    probeLatched a p = false := by
  cases hp : probeLatched a p with
  | false => rfl
  | true => exact absurd ((synAcked_of_probeLatched a p hp).symm.trans h) (by decide)

theorem onlyZeroWindowProbeOutstanding_eq (a : TcpProtoSpec.Agreed) (p : List TcpProtoSpec.Event) :
    TcpProtoSpec.onlyZeroWindowProbeOutstanding a p =
      ((TcpProtoSpec.adoptedZero a p && TcpProtoSpec.flightSize a p == 1) && probeLatched a p) := rfl

/-- `RowMatchesInc.probe_at_sync`: no persist probe is recorded (`retrans.probe_at = FAR`) in
LISTEN, SYN-SENT or SYN-RECEIVED (`sent_zwp` sets it only on a non-SYN send into a zero window),
or a recorded one lies at or below SND.UNA, and while it names SND.UNA that octet is outstanding
and the specification's probe latch is set. Outside TIME-WAIT, which sends no data. -/
def ProbeAtSync {Bf Rn : Type} (row : conn.Conn Bf Rn) (a : TcpProtoSpec.Agreed)
    (p : List TcpProtoSpec.Event) : Prop :=
  (HasFourTuple row.state ∨ row.state = .Listen) → row.state ≠ .TimeWait →
    (row.retrans.probe_at = seq.FAR ∨
    ((HasFourTuple row.state ∧ row.state ≠ .SynSent ∧ row.state ≠ .SynReceived) ∧
      row.retrans.probe_at.val ≤ row.send.una.val ∧
      (row.retrans.probe_at = row.send.una →
        row.send.una.val < row.send.max.val ∧ probeLatched a p = true))) ∧
    (HasFourTuple row.state → probeLatched a p = true → row.retrans.probe_at = row.send.una)

/-- `syn_recv_crossing_offer` for a row with the same state, crossing marker and
pinned Timestamps offer against a log with the same SYNs of ours. -/
theorem synRecvCrossingOffer_of_same {Bf Rn : Type} {row row' : conn.Conn Bf Rn}
    {p p' : List TcpProtoSpec.Event}
    (old : row.state = .SynReceived → row.send_cold.crossing ≠ .Settled →
      (TcpProtoSpec.ourSyns p).any (·.isInitialSyn) = true →
      (TcpProtoSpec.ourSyns p).any (fun s => !s.tsValues.isEmpty) =
        TcpLayerUser.connSynTimestampOffer row)
    (state : row'.state = row.state) (crossing : row'.send_cold.crossing = row.send_cold.crossing)
    (offer : TcpLayerUser.connSynTimestampOffer row' = TcpLayerUser.connSynTimestampOffer row)
    (ours : TcpProtoSpec.ourSyns p' = TcpProtoSpec.ourSyns p) :
    row'.state = .SynReceived → row'.send_cold.crossing ≠ .Settled →
      (TcpProtoSpec.ourSyns p').any (·.isInitialSyn) = true →
      (TcpProtoSpec.ourSyns p').any (fun s => !s.tsValues.isEmpty) =
        TcpLayerUser.connSynTimestampOffer row' := by
  intro hsr hcr initial
  rw [state] at hsr
  rw [crossing] at hcr
  rw [ours] at initial
  rw [ours, offer]
  exact old hsr hcr initial

/-- The last three clauses of `RowMatchesInc.ecn_sync` (the reduction window's
offsets, `reduced_until ≤ ecnReductionCeiling` and `MarkerCovers`, RFC 3168 section
6.1.2) carry to a row with the same SND.UNA, data end
(`TcpLayerTier1.eceDataEnd`), reduction ceiling, ISS and `reduced_until`, whose guard
implies the old one, and a log with the same last reduction offset, new data
sent and data acknowledged. -/
theorem reductionWindow_keep {M : Type} {una de max ru una' de' max' ru' iss iss' : Nat}
    {G G' : Prop} {a a' : Agreed}
    {tr tr' : List (Entry M)} {p p' : List Event}
    (h : ((una < ru ∨ de ≤ ru) →
      ∃ off, lastReductionOffset a tr = some off ∧
        (una < ru → sentNew a tr ≤ off ∨ ackedStreamOffset a p + (ru - una) ≤ off) ∧
        (de ≤ ru → sentNew a tr ≤ off)) ∧ ru ≤ max ∧ MarkerCovers G a tr de iss ru)
    (hl : lastReductionOffset a' tr' = lastReductionOffset a tr)
    (hs : sentNew a' tr' = sentNew a tr) (hk : ackedStreamOffset a' p' = ackedStreamOffset a p)
    (hu : una' = una) (hm : max' = max) (hr : ru' = ru) (hd : de' = de)
    (hG : G' → G) (hi : iss' = iss) :
    ((una' < ru' ∨ de' ≤ ru') →
      ∃ off, lastReductionOffset a' tr' = some off ∧
        (una' < ru' → sentNew a' tr' ≤ off ∨ ackedStreamOffset a' p' + (ru' - una') ≤ off) ∧
        (de' ≤ ru' → sentNew a' tr' ≤ off)) ∧ ru' ≤ max' ∧ MarkerCovers G' a' tr' de' iss' ru' := by
  subst hu hm hr hd hi
  obtain ⟨h9, h10, h11⟩ := h
  refine ⟨?_, h10, fun g off hoff => ?_⟩
  · rw [hl, hs, hk]
    exact h9
  · rw [hl] at hoff
    rw [hs]
    exact h11 (hG g) off hoff

/-- A receive, a send and a user call are no reductions (`lastReductionOffset`). -/
theorem lro_snoc_received {M : Type} (a : Agreed) (tr : List (Entry M)) (x : Rx) (m : RecvMore) :
    lastReductionOffset a (tr ++ [.received x m]) = lastReductionOffset a tr := by
  unfold lastReductionOffset; rw [TcpLayerUser.prefixes_snoc, List.foldl_append]; rfl

/-- An entry other than a send sends no new data (`sentNew`). -/
theorem sentNew_snoc_other {M : Type} (a : Agreed) (tr : List (Entry M)) (e : Entry M)
    (h : ∀ s m, e ≠ .sent s m) : sentNew a (tr ++ [e]) = sentNew a tr := by
  unfold sentNew; rw [TcpLayerUser.prefixes_snoc, List.map_append, List.sum_append]
  cases e <;> first | exact absurd rfl (h _ _) | simp

/-- A receive and a user call send no new data (`sentNew`). -/
theorem sentNew_snoc_rx_kept {M : Type} (a : Agreed) (tr : List (Entry M)) (x : Rx)
    (m : RecvMore) : sentNew a (tr ++ [.received x m]) = sentNew a tr := by
  unfold sentNew; rw [TcpLayerUser.prefixes_snoc, List.map_append, List.sum_append]; simp

end TcpLayerTopInv

namespace TcpLayerTopFrame
open TcpLayerTopInv

section ProbeAt
variable {Bf Rn : Type}

/-- `probe_at_sync` read off a live row outside TIME-WAIT. -/
theorem probeAt_of_live {row : conn.Conn Bf Rn} {a : TcpProtoSpec.Agreed} {q : List TcpProtoSpec.Event}
    (h : ProbeAtSync row a q) (hft : HasFourTuple row.state)
    (hntw : row.state ≠ .TimeWait) :
    row.retrans.probe_at = seq.FAR ∨
    ((row.state ≠ .SynSent ∧ row.state ≠ .SynReceived) ∧ row.retrans.probe_at.val ≤ row.send.una.val ∧
      (row.retrans.probe_at = row.send.una →
        row.send.una.val < row.send.max.val ∧ probeLatched a q = true)) := by
  unfold ProbeAtSync at *
  rcases (h (Or.inl hft) hntw).1 with h0 | ⟨⟨-, s1, s2⟩, h1, h2⟩
  · exact Or.inl h0
  · exact Or.inr ⟨⟨s1, s2⟩, h1, h2⟩

/-- Converse direction of `probe_at_sync` on a live row outside TIME-WAIT. -/
theorem probeAt_of_latched {row : conn.Conn Bf Rn} {a : TcpProtoSpec.Agreed} {q : List TcpProtoSpec.Event}
    (h : ProbeAtSync row a q) (hft : HasFourTuple row.state)
    (hntw : row.state ≠ .TimeWait) (hl : probeLatched a q = true) :
    row.retrans.probe_at = row.send.una :=
  (h (Or.inl hft) hntw).2 hft hl

/-- `probe_at_sync` for a live row outside TIME-WAIT from the probe position's facts. -/
theorem probeAt_holds {row : conn.Conn Bf Rn} {a : TcpProtoSpec.Agreed} {q : List TcpProtoSpec.Event}
    (h : HasFourTuple row.state → row.state ≠ .TimeWait →
      row.retrans.probe_at = seq.FAR ∨
      ((row.state ≠ .SynSent ∧ row.state ≠ .SynReceived) ∧ row.retrans.probe_at.val ≤ row.send.una.val ∧
        (row.retrans.probe_at = row.send.una →
          row.send.una.val < row.send.max.val ∧ probeLatched a q = true)))
    (hfar : row.state = .Listen → row.retrans.probe_at = seq.FAR)
    (hlatch : HasFourTuple row.state → row.state ≠ .TimeWait →
      probeLatched a q = true → row.retrans.probe_at = row.send.una) :
    ProbeAtSync row a q := by
  unfold ProbeAtSync at *
  intro hft hntw
  refine ⟨?_, fun hf hl => hlatch hf hntw hl⟩
  rcases hft with hft | hl
  · rcases h hft hntw with h0 | ⟨⟨s1, s2⟩, h1, h2⟩
    · exact Or.inl h0
    · exact Or.inr ⟨⟨hft, s1, s2⟩, h1, h2⟩
  · exact Or.inl (hfar hl)

/-- Nothing is recorded: `probe_at = FAR` and no persist probe is latched on a live row. -/
theorem probeAt_far {row : conn.Conn Bf Rn} {a : TcpProtoSpec.Agreed} {q : List TcpProtoSpec.Event}
    (h : row.retrans.probe_at = seq.FAR)
    (hnl : HasFourTuple row.state → row.state ≠ .TimeWait → probeLatched a q = false) :
    ProbeAtSync row a q :=
  fun _ hntw => ⟨Or.inl h, fun hf hl => absurd (hl.symm.trans (hnl hf hntw)) (by decide)⟩

/-- A row in the same state whose SND.UNA and recorded probe are kept and whose SND.MAX does
not fall, against a log that keeps the latch. -/
theorem probeAt_keep {row row' : conn.Conn Bf Rn} {a a' : TcpProtoSpec.Agreed} {q q' : List TcpProtoSpec.Event}
    (h : ProbeAtSync row a q)
    (hst : row'.state = row.state)
    (hpa : row'.retrans.probe_at = row.retrans.probe_at)
    (huna : row'.send.una = row.send.una) (hmax : row.send.max.val ≤ row'.send.max.val)
    (hlatch : probeLatched a' q' = probeLatched a q) :
    ProbeAtSync row' a' q' := by
  unfold ProbeAtSync at *
  intro hft hntw
  rw [hst] at hft hntw
  rw [hpa, huna, hst]
  obtain ⟨h1, h2⟩ := h hft hntw
  refine ⟨?_, fun hf hl => h2 hf (hlatch.symm.trans hl)⟩
  rcases h1 with h0 | ⟨hs, hb, h3⟩
  · exact Or.inl h0
  · exact Or.inr ⟨hs, hb, fun he => ⟨by have := (h3 he).1; omega, hlatch.trans (h3 he).2⟩⟩

/-- A LISTEN row records no persist probe. -/
theorem probeAt_listen_far {row : conn.Conn Bf Rn} {a : TcpProtoSpec.Agreed} {q : List TcpProtoSpec.Event}
    (h : ProbeAtSync row a q) (hl : row.state = .Listen) : row.retrans.probe_at = seq.FAR := by
  unfold ProbeAtSync at h
  rcases (h (Or.inr hl) (by rw [hl]; exact fun h0 => nomatch h0)).1 with h0 | ⟨⟨hf, -⟩, -⟩
  · exact h0
  · rw [hl] at hf; exact (show False from hf).elim

/-- A SYN-SENT or SYN-RECEIVED row records no persist probe. -/
theorem probeAt_presync_far {row : conn.Conn Bf Rn} {a : TcpProtoSpec.Agreed} {q : List TcpProtoSpec.Event}
    (h : ProbeAtSync row a q) (hs : row.state = .SynSent ∨ row.state = .SynReceived) :
    row.retrans.probe_at = seq.FAR := by
  unfold ProbeAtSync at h
  have hft : HasFourTuple row.state := by rcases hs with e | e <;> rw [e] <;> trivial
  have hntw : row.state ≠ .TimeWait := by rcases hs with e | e <;> rw [e] <;> exact fun h0 => nomatch h0
  rcases (h (Or.inl hft) hntw).1 with h0 | ⟨⟨-, s1, s2⟩, -⟩
  · exact h0
  · rcases hs with e | e
    · exact absurd e s1
    · exact absurd e s2

/-- A SYN-SENT or SYN-RECEIVED row whose SND.UNA is below `FAR` has no latched persist probe. -/
theorem probeAt_presync_unlatched {row : conn.Conn Bf Rn} {a : TcpProtoSpec.Agreed} {q : List TcpProtoSpec.Event}
    (h : ProbeAtSync row a q) (hs : row.state = .SynSent ∨ row.state = .SynReceived)
    (hne : row.send.una ≠ seq.FAR) :
    probeLatched a q = false := by
  have hft : HasFourTuple row.state := by rcases hs with e | e <;> rw [e] <;> trivial
  have hntw : row.state ≠ .TimeWait := by rcases hs with e | e <;> rw [e] <;> exact fun h0 => nomatch h0
  have hfar := probeAt_presync_far h hs
  cases hl : probeLatched a q with
  | false => rfl
  | true =>
    have heq := probeAt_of_latched h hft hntw hl
    exact absurd (heq.symm.trans hfar) hne
end ProbeAt
end TcpLayerTopFrame
