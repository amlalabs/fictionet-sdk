import TcpEngineRefines.Contracts
import TcpEngineRefines.Send.SendFin
import TcpEngineRefines.TimerReads
import TcpEngineRefines.Timers.Finalize
import TcpEngineRefines.Congestion
import TcpEngineRefines.TcbReads
import TcpEngineSpec.DispatchSent

/-! # Sending queued text (RFC 9293 sections 3.7.4, 3.8.6.2.1 and 3.9.1.2)

Unit T6 of the Fable parallel plan of 2026-11-19: `may_dispatch`,
`dispatch_count`, `dispatch_would` and `dispatch`.

`may_dispatch_spec`: the translated `may_dispatch` is `TcpSpec.mayDispatch`
(the SWS rules, Nagle, both windows, the timestamp clock's wrap guard and a
free place in the retransmission queue). The engine tests the clauses in
order and returns at the first that decides; `mayDispatchSteps` is the
spec's predicate in that order, and `mayDispatch_iff` shows the two agree.

`restart_spec`: the idle restart `dispatch`, `dispatch_count` and
`dispatch_would` start from is `TcpSpec.restarted` (RFC 5681 section 4.1).

`count_read`: `dispatch_count` is `TcpSpec.ownCount` (`CountRead`).

`dispatch_would_spec`: `dispatch_would` is a FIN ready to go or a send the
restarted TCB may make. `WouldRead` follows from it once SND.NXT plus the
payload limit is known to fit a word (the MSS bound, ledger 03:00).

`send_fin_room`: `send_fin_mid` with only the room a FIN it sends uses.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-- The clock, below the horizon, is below `far`. -/
theorem now_below {t : TcpSpec.Tcb} (clock : t.now < TcpSpec.horizon) :
    @LT.lt Nat instLTNat t.now 9223372036854775808 := by
  have c : @LT.lt Nat instLTNat t.now 4611686001247518720 := by
    have c0 : @LT.lt Nat instLTNat t.now TcpSpec.horizon := clock
    norm_num [TcpSpec.horizon] at c0
    exact c0
  omega

/-! ## The spec's predicate in the engine's order -/

/-- RFC 9293 section 3.8.6.2.1: the usable right edge, SND.UNA plus the
smaller of SND.WND and cwnd plus the limited transmit allowance (RFC 5681
section 3.2). -/
def usableRight (t : TcpSpec.Tcb) : Int :=
  t.sndUna + (min t.sndWindow (t.congestion.cwnd + TcpSpec.limitedTransmit t.congestion) : Nat)

/-- The clauses of `mayDispatch` after the timestamp clock's: the usable
window, the full-segment rule, then the SWS and Nagle rules and the
override timeout. -/
def dispatchTail (t : TcpSpec.Tcb) (count : Nat) : Prop :=
  if usableRight t < t.sndNext + count then False
  else if (TcpSpec.payloadLimit t ≤ t.unsent.length ∧
      t.sndNext + TcpSpec.payloadLimit t ≤ usableRight t) ∧ count ≠ TcpSpec.payloadLimit t then
    False
  else if count = TcpSpec.payloadLimit t then True
  else if (t.nagle = false ∨ t.sndNext = t.sndUna) ∧
      (count = t.unsent.length ∨ (count : Rat) ≥ t.sendFraction * t.maxWindow) then True
  else TcpSpec.due t.now t.overrideAt = true

/-- RFC 7323 section 5.4: while the timestamp clock has not ticked since
the last segment, the segment may not reach past the clock's window. -/
def dispatchStamp (t : TcpSpec.Tcb) (count : Nat) : Prop :=
  if t.timestampsActive = true ∧ TcpSpec.timestamp t = t.tsLastSent then
    if (((max 1 (TcpSpec.windowCap t) : Nat) : Int) < t.sndNext + count - t.tsClockStart) then False
    else dispatchTail t count
  else dispatchTail t count

/-- `TcpSpec.mayDispatch` in the order `may_dispatch` tests it. -/
def mayDispatchSteps (t : TcpSpec.Tcb) (count : Nat) : Prop :=
  if count = 0 ∨ t.unsent.length < count ∨ TcpSpec.payloadLimit t < count then False
  else if t.outstanding.length < t.sentCapacity then
    if t.ecnBlockedUntil.all (fun d => decide (d ≤ t.now)) = true then dispatchStamp t count
    else False
  else False

/-- With the earlier clauses holding, `mayDispatch` is the tail. -/
theorem mayDispatch_tail {t : TcpSpec.Tcb} {count : Nat}
    (h1 : ¬ (count = 0 ∨ t.unsent.length < count ∨ TcpSpec.payloadLimit t < count))
    (h2 : t.outstanding.length < t.sentCapacity)
    (h3 : t.ecnBlockedUntil.all (fun d => decide (d ≤ t.now)) = true)
    (ts : t.timestampsActive = false ∨ TcpSpec.timestamp t ≠ t.tsLastSent ∨
      t.sndNext + count - t.tsClockStart ≤ ((max 1 (TcpSpec.windowCap t) : Nat) : Int)) :
    TcpSpec.mayDispatch t count ↔ dispatchTail t count := by
  have c0 : 0 < count := by omega
  have cu : count ≤ t.unsent.length := by omega
  have cl : count ≤ TcpSpec.payloadLimit t := by omega
  unfold dispatchTail
  by_cases h5 : usableRight t < t.sndNext + count
  · rw [ite_eq_left h5]
    simp only [iff_false]
    intro m
    have := m.2.2.2.2.2.1
    unfold usableRight at h5
    omega
  rw [ite_eq_right h5]
  have w : t.sndNext + count ≤ t.sndUna +
      (min t.sndWindow (t.congestion.cwnd + TcpSpec.limitedTransmit t.congestion) : Nat) := by
    unfold usableRight at h5; omega
  by_cases h6 : (TcpSpec.payloadLimit t ≤ t.unsent.length ∧
      t.sndNext + TcpSpec.payloadLimit t ≤ usableRight t) ∧ count ≠ TcpSpec.payloadLimit t
  · rw [ite_eq_left h6]
    simp only [iff_false]
    intro m
    exact h6.2 (m.2.2.2.2.2.2.1 h6.1)
  rw [ite_eq_right h6]
  have full : (TcpSpec.payloadLimit t ≤ t.unsent.length ∧ t.sndNext + TcpSpec.payloadLimit t ≤
      t.sndUna + (min t.sndWindow (t.congestion.cwnd + TcpSpec.limitedTransmit t.congestion) :
        Nat)) → count = TcpSpec.payloadLimit t := fun hh => by
    by_contra ne
    exact h6 ⟨hh, ne⟩
  by_cases h7 : count = TcpSpec.payloadLimit t
  · rw [ite_eq_left h7]
    simp only [iff_true]
    exact ⟨c0, cu, cl, h3, ts, w, full, Or.inl h7, h2⟩
  rw [ite_eq_right h7]
  by_cases h8 : (t.nagle = false ∨ t.sndNext = t.sndUna) ∧
      (count = t.unsent.length ∨ (count : Rat) ≥ t.sendFraction * t.maxWindow)
  · rw [ite_eq_left h8]
    simp only [iff_true]
    exact ⟨c0, cu, cl, h3, ts, w, full, Or.inr (Or.inl h8), h2⟩
  rw [ite_eq_right h8]
  constructor
  · intro m
    rcases m.2.2.2.2.2.2.2.1 with e | e | e
    · exact absurd e h7
    · exact absurd e h8
    · exact e
  · intro d
    exact ⟨c0, cu, cl, h3, ts, w, full, Or.inr (Or.inr d), h2⟩

/-- `TcpSpec.mayDispatch` is `mayDispatchSteps`. -/
theorem mayDispatch_iff (t : TcpSpec.Tcb) (count : Nat) :
    TcpSpec.mayDispatch t count ↔ mayDispatchSteps t count := by
  unfold mayDispatchSteps
  by_cases h1 : count = 0 ∨ t.unsent.length < count ∨ TcpSpec.payloadLimit t < count
  · rw [ite_eq_left h1]
    simp only [iff_false]
    rintro ⟨a, b, c, -⟩
    omega
  rw [ite_eq_right h1]
  by_cases h2 : t.outstanding.length < t.sentCapacity
  swap
  · rw [ite_eq_right h2]
    simp only [iff_false]
    rintro ⟨-, -, -, -, -, -, -, -, sp⟩
    exact h2 sp
  rw [ite_eq_left h2]
  by_cases h3 : t.ecnBlockedUntil.all (fun d => decide (d ≤ t.now)) = true
  swap
  · rw [ite_eq_right h3]
    simp only [iff_false]
    rintro ⟨-, -, -, e, -⟩
    exact h3 e
  rw [ite_eq_left h3]
  unfold dispatchStamp
  by_cases ha : t.timestampsActive = true ∧ TcpSpec.timestamp t = t.tsLastSent
  · rw [ite_eq_left ha]
    by_cases ho : (((max 1 (TcpSpec.windowCap t) : Nat) : Int) < t.sndNext + count - t.tsClockStart)
    · rw [ite_eq_left ho]
      simp only [iff_false]
      rintro ⟨-, -, -, -, ts, -⟩
      rcases ts with x | x | x
      · rw [ha.1] at x; cases x
      · exact x ha.2
      · omega
    · rw [ite_eq_right ho]
      exact mayDispatch_tail h1 h2 h3 (Or.inr (Or.inr (by omega)))
  · rw [ite_eq_right ha]
    refine mayDispatch_tail h1 h2 h3 ?_
    cases hta : t.timestampsActive
    · exact Or.inl rfl
    · exact Or.inr (Or.inl fun e => ha ⟨hta, e⟩)

/-! ## The translated `may_dispatch` -/

/-- The part of the translated `may_dispatch` after the usable window is
read and SND.NXT + count computed (the four copies the translation makes,
for an ECN block or none and a timestamp guard or none, end in it). -/
def tailRest (s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (count limit right i2 : U64) : Result Bool :=
  if i2 > right
  then ok false
  else do
    let i6 ← s.tcb.snd_next + limit
    if ((limit <= s.unsent) && (i6 <= right)) && (count != limit)
    then ok false
    else
      if count = limit
      then ok true
      else
        let num := s.tcb.send_fraction.1
        let den := s.tcb.send_fraction.2
        let i7 ← lift (UScalar.cast .U128 count)
        let i8 ← lift (UScalar.cast .U128 den)
        let i9 ← i7 * i8
        let i10 ← lift (UScalar.cast .U128 num)
        let i11 ← lift (UScalar.cast .U128 s.tcb.max_window)
        let i12 ← i10 * i11
        if ((¬ s.tcb.nagle) || (s.tcb.snd_next = s.tcb.snd_una)) && ((count = s.unsent) || (i9 >=
          i12))
        then ok true
        else
          let o ← control.Tcb.deadline s.tcb control.OVERRIDE
          match o with
          | none => ok false
          | some «at» => ok («at» <= s.tcb.now)

/-- Two 64-bit numbers multiply inside 128 bits. -/
theorem wide_mul (x y : U64) :
    (UScalar.cast .U128 x).val * (UScalar.cast .U128 y).val ≤ U128.max := by
  simp only [U64.cast_U128_val_eq]
  have hx : x.val ≤ 2 ^ 64 - 1 := by scalar_tac
  have hy : y.val ≤ 2 ^ 64 - 1 := by scalar_tac
  rw [U128.max_eq]
  calc x.val * y.val ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul hx hy
    _ ≤ 340282366920938463463374607431768211455 := by norm_num

/-- RFC 9293 section 3.8.6.2.1: the tail of `may_dispatch` is
`dispatchTail`. -/
theorem tail_rest_spec {s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER}
    {t : TcpSpec.Tcb} (r : TcbRel s.tcb t) (clock : t.now < TcpSpec.horizon)
    (hU : s.unsent.val = t.unsent.length) (count limit right i2 : U64)
    (hl : limit.val = TcpSpec.payloadLimit t) (hr : (right.val : Int) = usableRight t)
    (h2 : (i2.val : Int) = t.sndNext + count.val)
    (lim : t.sndNext + (TcpSpec.payloadLimit t : Int) < 2 ^ 64) :
    ∃ b, tailRest s count limit right i2 = ok b ∧ (b = true ↔ dispatchTail t count.val) := by
  have nxt : (s.tcb.snd_next.val : Int) = t.sndNext := r.sndNext
  have una : (s.tcb.snd_una.val : Int) = t.sndUna := r.sndUna
  unfold tailRest dispatchTail
  by_cases h5 : usableRight t < t.sndNext + count.val
  · have g : i2 > right := by
      show right.val < i2.val
      omega
    rw [ite_eq_left g, ite_eq_left h5]
    exact ⟨false, rfl, by simp⟩
  have g : ¬ i2 > right := by
    show ¬ right.val < i2.val
    omega
  rw [ite_eq_right g, ite_eq_right h5]
  have b6 : s.tcb.snd_next.val + limit.val ≤ U64.max := by
    have : ((s.tcb.snd_next.val + limit.val : Nat) : Int) < 2 ^ 64 := by
      push_cast; rw [nxt, hl]; exact lim
    have : s.tcb.snd_next.val + limit.val < 2 ^ 64 := by exact_mod_cast this
    rw [U64.max_eq]; omega
  obtain ⟨i6, hi6, hi6v⟩ := TableProofs.ok_of_spec (U64.add_spec b6)
  simp only [hi6, bind_ok]
  have e6 : (((limit <= s.unsent) && (i6 <= right)) && (count != limit)) =
      decide ((TcpSpec.payloadLimit t ≤ t.unsent.length ∧
        t.sndNext + TcpSpec.payloadLimit t ≤ usableRight t) ∧ count.val ≠ TcpSpec.payloadLimit t) := by
    have a1 : decide (limit <= s.unsent) = decide (TcpSpec.payloadLimit t ≤ t.unsent.length) := by
      apply decide_eq_decide.mpr
      show limit.val ≤ s.unsent.val ↔ _
      rw [hl, hU]
    have a2 : decide (i6 <= right) =
        decide (t.sndNext + (TcpSpec.payloadLimit t : Int) ≤ usableRight t) := by
      apply decide_eq_decide.mpr
      show i6.val ≤ right.val ↔ _
      have : (i6.val : Int) = t.sndNext + TcpSpec.payloadLimit t := by
        rw [hi6v]; push_cast; rw [nxt, hl]
      omega
    have a3 : (count != limit) = decide (count.val ≠ TcpSpec.payloadLimit t) := by
      rw [← hl]
      cases h : decide (count = limit)
      · have ne : count ≠ limit := by simpa using h
        have : count.val ≠ limit.val := fun e => ne (UScalar.eq_of_val_eq e)
        simp [ne, this]
      · have eq : count = limit := by simpa using h
        simp [eq]
    rw [a1, a2, a3]
    simp only [Bool.decide_and]
  rw [e6]
  by_cases h6 : (TcpSpec.payloadLimit t ≤ t.unsent.length ∧
      t.sndNext + TcpSpec.payloadLimit t ≤ usableRight t) ∧ count.val ≠ TcpSpec.payloadLimit t
  · rw [ite_eq_left h6]
    rw [ite_eq_left (decide_eq_true h6)]
    exact ⟨false, rfl, by simp⟩
  rw [ite_eq_right h6]
  rw [ite_eq_right (fun h => h6 (of_decide_eq_true h))]
  have e7 : count = limit ↔ count.val = TcpSpec.payloadLimit t := by
    rw [← hl]
    exact ⟨fun e => by rw [e], fun e => UScalar.eq_of_val_eq e⟩
  by_cases h7 : count.val = TcpSpec.payloadLimit t
  · rw [ite_eq_left (e7.mpr h7), ite_eq_left h7]
    exact ⟨true, rfl, by simp⟩
  rw [ite_eq_right (fun e => h7 (e7.mp e)), ite_eq_right h7]
  obtain ⟨hden, hfrac⟩ := r.sendFraction
  simp only [lift, bind_ok]
  obtain ⟨i9, hi9, hi9v⟩ := TableProofs.ok_of_spec
    (U128.mul_spec (x := UScalar.cast .U128 count) (y := UScalar.cast .U128 s.tcb.send_fraction.2) (wide_mul count s.tcb.send_fraction.2))
  obtain ⟨i12, hi12, hi12v⟩ := TableProofs.ok_of_spec
    (U128.mul_spec (x := UScalar.cast .U128 s.tcb.send_fraction.1) (y := UScalar.cast .U128 s.tcb.max_window)
      (wide_mul s.tcb.send_fraction.1 s.tcb.max_window))
  simp only [hi9, hi12, bind_ok]
  simp only [U64.cast_U128_val_eq] at hi9v hi12v
  have mw : s.tcb.max_window.val = t.maxWindow := r.maxWindow
  have frac : decide (i9 >= i12) = decide ((count.val : Rat) ≥ t.sendFraction * t.maxWindow) := by
    apply decide_eq_decide.mpr
    show i12.val ≤ i9.val ↔ _
    rw [hi9v, hi12v, ← hfrac, ← mw]
    have dpos : (0 : Rat) < (s.tcb.send_fraction.2.val : Rat) := by exact_mod_cast hden
    rw [ge_iff_le, div_mul_eq_mul_div, div_le_iff₀ dpos]
    constructor
    · intro h; exact_mod_cast h
    · intro h; exact_mod_cast h
  have e8 : (((¬ s.tcb.nagle) || (s.tcb.snd_next = s.tcb.snd_una)) &&
      ((count = s.unsent) || (i9 >= i12))) =
      decide ((t.nagle = false ∨ t.sndNext = t.sndUna) ∧
        (count.val = t.unsent.length ∨ (count.val : Rat) ≥ t.sendFraction * t.maxWindow)) := by
    have b1 : decide (¬ s.tcb.nagle = true) = decide (t.nagle = false) := by
      rw [r.nagle]; cases t.nagle <;> rfl
    have b2 : decide (s.tcb.snd_next = s.tcb.snd_una) = decide (t.sndNext = t.sndUna) := by
      apply decide_eq_decide.mpr
      rw [← nxt, ← una]
      constructor
      · intro e; rw [e]
      · intro e; exact UScalar.eq_of_val_eq (by exact_mod_cast e)
    have b3 : decide (count = s.unsent) = decide (count.val = t.unsent.length) := by
      apply decide_eq_decide.mpr
      rw [← hU]
      exact ⟨fun e => by rw [e], fun e => UScalar.eq_of_val_eq e⟩
    rw [b1, b2, b3, frac]
    simp only [Bool.decide_and, Bool.decide_or]
  rw [e8]
  by_cases h8 : (t.nagle = false ∨ t.sndNext = t.sndUna) ∧
      (count.val = t.unsent.length ∨ (count.val : Rat) ≥ t.sendFraction * t.maxWindow)
  · rw [ite_eq_left h8]
    rw [ite_eq_left (decide_eq_true h8)]
    exact ⟨true, rfl, by simp⟩
  rw [ite_eq_right h8]
  rw [ite_eq_right (fun h => h8 (of_decide_eq_true h))]
  obtain ⟨o, ho, hov⟩ := deadline_spec s.tcb control.OVERRIDE
  have hrow := r.override
  unfold storedRow at hrow
  rw [← hov] at hrow
  simp only [ho, bind_ok]
  have f63 : far = 2 ^ 63 := rfl
  have hnow : s.tcb.now.val = t.now := r.now
  have hz := now_below clock
  cases o with
  | none =>
    have : t.overrideAt = none := by
      cases h : t.overrideAt with
      | none => rfl
      | some x => rw [h] at hrow; cases hrow
    refine ⟨false, rfl, ?_⟩
    rw [this]
    simp [TcpSpec.due]
  | some d =>
    obtain ⟨x, hx⟩ : ∃ x, t.overrideAt = some x := by
      cases h : t.overrideAt with
      | none => rw [h] at hrow; cases hrow
      | some x => exact ⟨x, rfl⟩
    rw [hx] at hrow
    simp only [Option.map_some, Option.some.injEq] at hrow
    refine ⟨_, rfl, ?_⟩
    rw [hx]
    simp only [TcpSpec.due, Option.any_some, decide_eq_true_eq]
    show d.val ≤ s.tcb.now.val ↔ @LE.le Nat instLENat x t.now
    have e : d.val = @min Nat instMinNat x far := hrow
    rw [e, hnow, f63]
    omega

/-- RFC 9293 sections 3.7.4 and 3.8.6.2.1: `may_dispatch` is
`TcpSpec.mayDispatch`. The premises are those of the reads: the held text
lies above RCV.NXT (`payload_limit` reads the held runs), the positions
fit the engine's words, and SND.NXT plus the payload limit fits a word
(the engine computes that sum). -/
theorem may_dispatch_spec (W : World B S)
    {s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {t : TcpSpec.Tcb}
    (body : Body W s t) (serves : W.Serves s.services)
    (above : ∀ e ∈ t.held, t.rcvNext < e.1) (pos : TcpSpec.Positions t)
    (lim : t.sndNext + (TcpSpec.payloadLimit t : Int) < 2 ^ 64) (count : U64) :
    ∃ b, rules.Tcp.may_dispatch W.asRef W.asMut W.clone W.services s count = ok b ∧
      (b = true ↔ TcpSpec.mayDispatch t count.val) := by
  rw [mayDispatch_iff]
  have r := body.tcb
  have clock := body.clock
  obtain ⟨L, hL, hLv⟩ := payload_limit_spec W body serves above
  have hU : s.unsent.val = t.unsent.length := by
    obtain ⟨-, -, -, -, h, -⟩ := body.send
    exact h
  have nxt : (s.tcb.snd_next.val : Int) = t.sndNext := r.sndNext
  unfold rules.Tcp.may_dispatch mayDispatchSteps
  simp only [hL, bind_ok]
  have e1 : ((decide (count = 0#u64) || decide (count > s.unsent)) || decide (count > L)) =
      decide (count.val = 0 ∨ t.unsent.length < count.val ∨ TcpSpec.payloadLimit t < count.val) := by
    have a1 : decide (count = 0#u64) = decide (count.val = 0) := by
      apply decide_eq_decide.mpr
      exact ⟨fun e => by rw [e]; rfl, fun e => UScalar.eq_of_val_eq e⟩
    have a2 : decide (count > s.unsent) = decide (t.unsent.length < count.val) := by
      apply decide_eq_decide.mpr
      show s.unsent.val < count.val ↔ _
      rw [hU]
    have a3 : decide (count > L) = decide (TcpSpec.payloadLimit t < count.val) := by
      apply decide_eq_decide.mpr
      show L.val < count.val ↔ _
      rw [hLv]
    rw [a1, a2, a3]
    simp only [Bool.decide_or, Bool.or_assoc]
  rw [e1]
  by_cases h1 : count.val = 0 ∨ t.unsent.length < count.val ∨ TcpSpec.payloadLimit t < count.val
  · rw [ite_eq_left h1]
    rw [ite_eq_left (decide_eq_true h1)]
    exact ⟨false, rfl, by simp⟩
  rw [ite_eq_right h1]
  rw [ite_eq_right (fun h => h1 (of_decide_eq_true h))]
  have cl : count.val ≤ TcpSpec.payloadLimit t := by omega
  rw [sent_spare_spec W s t body]
  simp only [bind_ok]
  by_cases h2 : t.outstanding.length < t.sentCapacity
  swap
  · rw [ite_eq_right h2]
    rw [ite_eq_right (fun h => h2 (of_decide_eq_true h))]
    exact ⟨false, rfl, by simp⟩
  rw [ite_eq_left h2]
  rw [ite_eq_left (decide_eq_true h2)]
  -- SND.NXT + count, the timestamp clock's test and the usable window.
  have b2 : s.tcb.snd_next.val + count.val ≤ U64.max := by
    have : ((s.tcb.snd_next.val + count.val : Nat) : Int) < 2 ^ 64 := by
      push_cast; rw [nxt]; omega
    have : s.tcb.snd_next.val + count.val < 2 ^ 64 := by exact_mod_cast this
    rw [U64.max_eq]; omega
  obtain ⟨i2, hi2, hi2v⟩ := TableProofs.ok_of_spec (U64.add_spec b2)
  have h2v : (i2.val : Int) = t.sndNext + count.val := by rw [hi2v]; push_cast; rw [nxt]
  obtain ⟨R, hR, hRv⟩ := usable_right_spec r pos.sendWindow
  have hr : (R.val : Int) = usableRight t := hRv
  obtain ⟨w, hw, hwv⟩ := timestamp_spec r clock
  have hts : (s.tcb.timestamps_active && decide (w = s.tcb.ts_last_sent)) =
      decide (t.timestampsActive = true ∧ TcpSpec.timestamp t = t.tsLastSent) := by
    have a : decide (w = s.tcb.ts_last_sent) = decide (TcpSpec.timestamp t = t.tsLastSent) := by
      apply decide_eq_decide.mpr
      rw [← hwv, ← r.tsLastSent, seq_eq]
    rw [a, r.timestampsActive]
    cases t.timestampsActive <;> simp
  obtain ⟨cx, hcx, hcxv⟩ := window_cap_spec r pos.scale
  obtain ⟨cap, hcap, hcapv⟩ := TableProofs.ok_of_spec (max64_spec 1#u64 cx)
  have tsc := r.tsClockRange
  have tscv : s.tcb.ts_clock_start.val = t.tsClockStart := r.tsClockStart
  have i3v := hcast128 i2
  have i2b : i2.val < 2 ^ 64 := by scalar_tac
  obtain ⟨i4, hi4, hi4v⟩ := TableProofs.ok_of_spec
    (I128.sub_spec (x := UScalar.hcast .I128 i2) (y := s.tcb.ts_clock_start)
      (by rw [i3v]; scalar_tac) (by rw [i3v]; scalar_tac))
  rw [i3v] at hi4v
  have i5v := hcast128 cap
  have over : i4 > UScalar.hcast .I128 cap ↔
      (((max 1 (TcpSpec.windowCap t) : Nat) : Int) < t.sndNext + count.val - t.tsClockStart) := by
    show (UScalar.hcast .I128 cap : I128).val < i4.val ↔ _
    rw [i5v, hi4v, tscv, hcapv, hcxv]
    have : ((1#u64 : U64).val) = 1 := rfl
    rw [this]
    push_cast
    omega
  have tail := tail_rest_spec r clock hU count L R i2 hLv hr h2v lim
  have hecn := r.ecnBlocked
  unfold stored at hecn
  have f63 : far = 2 ^ 63 := rfl
  have hnow : s.tcb.now.val = t.now := r.now
  have hz := now_below clock
  -- The timestamp guard and the tail, whatever the ECN block.
  have rest : ∃ b, (do
        let i ← control.Tcb.timestamp s.tcb
        if s.tcb.timestamps_active && (i = s.tcb.ts_last_sent)
        then
          let i1 ← control.Tcb.window_cap s.tcb
          let cap ← control.max64 1#u64 i1
          let i2 ← s.tcb.snd_next + count
          let i3 ← lift (UScalar.hcast .I128 i2)
          let i4 ← i3 - s.tcb.ts_clock_start
          let i5 ← lift (UScalar.hcast .I128 cap)
          if i4 > i5
          then ok false
          else
            let right ← control.Tcb.usable_right s.tcb
            tailRest s count L right i2
        else
          let right ← control.Tcb.usable_right s.tcb
          let i1 ← s.tcb.snd_next + count
          tailRest s count L right i1 : Result Bool) = ok b ∧
      (b = true ↔ dispatchStamp t count.val) := by
    simp only [hw, bind_ok, hts]
    unfold dispatchStamp
    by_cases ha : t.timestampsActive = true ∧ TcpSpec.timestamp t = t.tsLastSent
    · rw [ite_eq_left ha, ite_eq_left (decide_eq_true ha)]
      simp only [hcx, hcap, hi2, lift, hi4, bind_ok]
      by_cases ho : (((max 1 (TcpSpec.windowCap t) : Nat) : Int) <
          t.sndNext + count.val - t.tsClockStart)
      · rw [ite_eq_left ho, ite_eq_left (over.mpr ho)]
        exact ⟨false, rfl, by simp⟩
      · rw [ite_eq_right ho, ite_eq_right (fun h => ho (over.mp h))]
        simp only [hR, bind_ok]
        exact tail
    · rw [ite_eq_right ha, ite_eq_right (fun h => ha (of_decide_eq_true h))]
      simp only [hR, hi2, bind_ok]
      exact tail
  cases he : s.tcb.ecn_blocked_until with
  | none =>
    rw [he] at hecn
    dsimp only
    have sn : t.ecnBlockedUntil = none := by
      cases h : t.ecnBlockedUntil with
      | none => rfl
      | some x => rw [h] at hecn; simp at hecn
    have ok' : t.ecnBlockedUntil.all (fun d => decide (d ≤ t.now)) = true := by rw [sn]; rfl
    rw [ite_eq_left ok']
    exact rest
  | some d =>
    rw [he] at hecn
    dsimp only
    obtain ⟨x, hx⟩ : ∃ x, t.ecnBlockedUntil = some x := by
      cases h : t.ecnBlockedUntil with
      | none => rw [h] at hecn; simp at hecn
      | some x => exact ⟨x, rfl⟩
    rw [hx] at hecn
    simp only [Option.map_some, Option.some.injEq] at hecn
    have g : (d > s.tcb.now) ↔ ¬ x ≤ t.now := by
      show s.tcb.now.val < d.val ↔ ¬ @LE.le Nat instLENat x t.now
      have e : d.val = @min Nat instMinNat x far := hecn
      rw [e, hnow, f63]
      omega
    by_cases hd : x ≤ t.now
    · have ok' : t.ecnBlockedUntil.all (fun d => decide (d ≤ t.now)) = true := by
        rw [hx]; simpa using hd
      rw [ite_eq_left ok', ite_eq_right (fun h => (g.mp h) hd)]
      exact rest
    · have no : ¬ t.ecnBlockedUntil.all (fun d => decide (d ≤ t.now)) = true := by
        rw [hx]; simpa using hd
      rw [ite_eq_right no, ite_eq_left (g.mpr hd)]
      exact ⟨false, rfl, by simp⟩


/-! ## The idle restart and the count -/

/-- An idle time below `far` passes an RTO stopped at `far` exactly when
it passes the RTO. -/
theorem idleRestart_far (C : TcpSpec.Congestion) (ch : TcpSpec.Choice) (idle rto : Nat)
    (small : idle < 2 ^ 63) :
    TcpSpec.idleRestart C ch idle (min rto far) = TcpSpec.idleRestart C ch idle rto := by
  have f63 : far = 2 ^ 63 := rfl
  unfold TcpSpec.idleRestart
  by_cases h : idle > rto
  · have h' : idle > min rto far := by rw [f63]; omega
    rw [ite_eq_left h, ite_eq_left h']
  · have h' : ¬ idle > min rto far := by rw [f63]; omega
    rw [ite_eq_right h, ite_eq_right h']

/-- RFC 5681 section 4.1: the congestion state `dispatch`, `dispatch_count`
and `dispatch_would` start from is `TcpSpec.restarted`'s. The engine's RTO
stops at `far`, which the idle time (at most the clock, below the horizon)
never reaches. -/
theorem restart_spec {tc : control.Tcb} {t : TcpSpec.Tcb} (r : TcbRel tc t)
    (clock : t.now < TcpSpec.horizon) (ch : control.Choice) (c : TcpSpec.Choice)
    (hc : choice ch = c) :
    ∃ idle rto x, control.sub0 tc.now tc.last_sent_at = ok idle ∧ tc.rto = ok rto ∧
      control.idle_restart tc.congestion ch idle rto = ok x ∧
      cong x = (TcpSpec.restarted t c).congestion := by
  obtain ⟨idle, hidle, hidlev⟩ := TableProofs.ok_of_spec (sub0_spec tc.now tc.last_sent_at)
  obtain ⟨rto, hrto, hrtov⟩ := rto_spec r
  obtain ⟨x, hx, hxv⟩ := TableProofs.ok_of_spec (idle_restart_spec tc.congestion ch idle rto)
  refine ⟨idle, rto, x, hidle, hrto, hx, ?_⟩
  have hz := now_below clock
  have hn : tc.now.val = t.now := r.now
  have small : tc.now.val - tc.last_sent_at.val < 2 ^ 63 := by omega
  rw [hxv, r.congestion, hc, hidlev, hrtov, idleRestart_far _ _ _ _ small, r.now, r.lastSentAt]
  rfl

/-- The spec fields `Body` reads keep across the idle restart. -/
theorem keeps_restarted (t : TcpSpec.Tcb) (c : TcpSpec.Choice) : Keeps t (TcpSpec.restarted t c) := by
  constructor <;> rfl

/-- The engine with its congestion state restarted is related to
`TcpSpec.restarted`. -/
theorem body_restarted (W : World B S)
    {s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {t : TcpSpec.Tcb}
    (body : Body W s t) (c : TcpSpec.Choice) (x : control.Congestion)
    (hx : cong x = (TcpSpec.restarted t c).congestion) :
    Body W { s with tcb := { s.tcb with congestion := x } } (TcpSpec.restarted t c) := by
  have r := body.tcb
  have tr : TcbRel { s.tcb with congestion := x } (TcpSpec.restarted t c) :=
    { r with congestion := hx }
  have k := keeps_restarted t c
  exact body_tcb body tr k (fun base text sh => SendShape.keep k rfl base text sh)

/-- `dispatch_count` is `TcpSpec.ownCount`: as much as both windows and one
segment allow, after the idle restart, and the engine is unchanged. -/
theorem count_read (W : World B S) :
    CountRead W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER := by
  intro s a P L rel m _
  have body := rel.body
  have r := body.tcb
  have pos := rel.positions
  obtain ⟨idle, rto, x, hidle, hrto, hx, hxv⟩ :=
    restart_spec r body.clock s.choice a.choice rel.frame.choice
  have body' := body_restarted W body a.choice x hxv
  have tr := body'.tcb
  obtain ⟨R, hR, hRv⟩ := usable_right_spec tr pos.sendWindow
  obtain ⟨room, hroom, hroomv⟩ := TableProofs.ok_of_spec (sub0_spec R s.tcb.snd_next)
  have wf : a.engine.tcb.Wf := m.wf.1
  have above : ∀ e ∈ (TcpSpec.restarted a.engine.tcb a.choice).held,
      (TcpSpec.restarted a.engine.tcb a.choice).rcvNext < e.1 :=
    fun e he => (wf.2.2.1.2.2.2.2.1 e he).1
  obtain ⟨lim, hlim, hlimv⟩ := payload_limit_spec W body' rel.frame.serves above
  obtain ⟨u, hu, huv⟩ := TableProofs.ok_of_spec (min64_spec s.unsent lim)
  obtain ⟨cnt, hc, hcv⟩ := TableProofs.ok_of_spec (min64_spec room u)
  have hU : s.unsent.val = a.engine.tcb.unsent.length := by
    obtain ⟨-, -, -, -, h, -⟩ := body.send
    exact h
  have nxt : (s.tcb.snd_next.val : Int) = a.engine.tcb.sndNext := r.sndNext
  refine ⟨cnt, ?_, ?_⟩
  · unfold Tcp.dispatch_count
    simp only [hidle, hrto, hx, hR, hroom, hlim, hu, hc, bind_ok]
  · rw [hcv, hroomv, huv, hlimv, hU]
    have en : (TcpSpec.restarted a.engine.tcb a.choice).sndNext = a.engine.tcb.sndNext := rfl
    have eu : (TcpSpec.restarted a.engine.tcb a.choice).unsent = a.engine.tcb.unsent := rfl
    have sub : ((R.val : Int) - (s.tcb.snd_next.val : Int)).toNat = R.val - s.tcb.snd_next.val := by
      omega
    unfold TcpSpec.ownCount
    dsimp only
    rw [← hRv, en, eu, ← nxt, sub]


/-- The payload limit reads the MSS, which the idle restart keeps. -/
theorem payloadLimit_restarted (t : TcpSpec.Tcb) (c : TcpSpec.Choice) :
    TcpSpec.payloadLimit (TcpSpec.restarted t c) = TcpSpec.payloadLimit t := by
  unfold TcpSpec.restarted TcpSpec.idleRestart
  split <;> rfl

/-- `TcpSpec.Positions` reads no congestion field. -/
theorem positions_restarted {t : TcpSpec.Tcb} (p : TcpSpec.Positions t) (c : TcpSpec.Choice) :
    TcpSpec.Positions (TcpSpec.restarted t c) :=
  ⟨p.base, p.rcvHigh, p.window, p.scale, p.sendCapacity, p.sendEnd, p.sendWindow, p.peerWindow⟩

/-- RFC 9293 sections 3.10.2, 3.10.4 and 3.8.6.2.1: `dispatch_would` is a
FIN ready to go, or a send the restarted TCB may make, and leaves the
engine as it was. The premise is `may_dispatch_spec`'s: SND.NXT plus the
payload limit fits a word. -/
theorem dispatch_would_spec (W : World B S)
    {s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {P : TcpSpec.SocketPair} {L : UInt64} (rel : Rel W s a)
    (m : TcpSpec.Mid P L a.choice a.engine) (count : U64)
    (lim : a.engine.tcb.sndNext + (TcpSpec.payloadLimit a.engine.tcb : Int) < 2 ^ 64) :
    ∃ b, Tcp.dispatch_would W.asRef W.asMut W.clone W.services s count = ok (b, s) ∧
      (b = true ↔ TcpSpec.finReady a.engine.tcb = true ∨
        (TcpSpec.sending (TcpSpec.restarted a.engine.tcb a.choice) = true ∧
          TcpSpec.mayDispatch (TcpSpec.restarted a.engine.tcb a.choice) count.val)) := by
  have body := rel.body
  have r := body.tcb
  have pos := rel.positions
  have hready := fin_ready_spec W s a.engine.tcb body pos.sendWindow
  cases hf : TcpSpec.finReady a.engine.tcb
  · obtain ⟨idle, rto, x, hidle, hrto, hx, hxv⟩ :=
      restart_spec r body.clock s.choice a.choice rel.frame.choice
    have body' := body_restarted W body a.choice x hxv
    have wf : a.engine.tcb.Wf := m.wf.1
    have above : ∀ e ∈ (TcpSpec.restarted a.engine.tcb a.choice).held,
        (TcpSpec.restarted a.engine.tcb a.choice).rcvNext < e.1 :=
      fun e he => (wf.2.2.1.2.2.2.2.1 e he).1
    obtain ⟨b2, hb2, hb2v⟩ := may_dispatch_spec W body' rel.frame.serves above
      (positions_restarted pos a.choice)
      (by rw [payloadLimit_restarted]; exact lim) count
    refine ⟨TcpSpec.sending (TcpSpec.restarted a.engine.tcb a.choice) && b2, ?_, ?_⟩
    · unfold Tcp.dispatch_would
      simp only [hready, hf, Bool.false_eq_true, ↓reduceIte, hidle, hrto, hx, bind_ok,
        sending_spec body'.tcb, hb2]
    · rw [Bool.and_eq_true, hb2v]
      simp
  · refine ⟨true, ?_, by simp⟩
    unfold Tcp.dispatch_would
    simp only [hready, hf, bind_ok, ↓reduceIte]

/-- `send_fin_mid` with the room it uses: a FIN that is not ready stages
nothing, so only a FIN sent needs a free place. -/
theorem send_fin_room (W : World B S)
    {s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {rel fx : List TcpSpec.Effect} (mid : Mid W s a t rel fx)
    {SS Y D : Nat} (side : TcpSpec.SendReach.Side SS Y D t)
    (fits : t.sndUna + (t.sndWindow : Int) < 2 ^ 64) (scale : t.receiveScale ≤ 14)
    (room : fx.length + (TcpSpec.sendFin t).2.length ≤ 24) :
    ∃ s', rules.Tcp.send_fin W.asRef W.asMut W.clone W.services s = ok s' ∧
      Mid W s' a (TcpSpec.sendFin t).1 rel (fx ++ (TcpSpec.sendFin t).2) := by
  have hready := fin_ready_spec W s t mid.body fits
  cases hf : TcpSpec.finReady t
  · refine ⟨s, ?_, ?_⟩
    · unfold rules.Tcp.send_fin
      simp only [hready, hf, bind_ok, Bool.false_eq_true, ↓reduceIte]
    · simp only [TcpSpec.sendFin, hf, Bool.false_eq_true, ↓reduceIte, List.append_nil]
      exact mid
  · have one : (TcpSpec.sendFin t).2.length = 1 := by
      simp [TcpSpec.sendFin, hf]
    exact send_fin_mid W mid side fits scale (by omega)


/-! ## `dispatch` -/


/-- A send that does not go leaves only the FIN. -/
theorem dispatch_fin (t : TcpSpec.Tcb) (c : TcpSpec.Choice) (count : Nat)
    (no : ¬ (TcpSpec.sending (TcpSpec.restarted t c) = true ∧
      TcpSpec.mayDispatch (TcpSpec.restarted t c) count)) :
    TcpSpec.dispatch t c count = TcpSpec.sendFin t := by
  change (if TcpSpec.sending (TcpSpec.restarted t c) = true ∧
    TcpSpec.mayDispatch (TcpSpec.restarted t c) count then _ else _) = _
  rw [ite_eq_right no]

/-- A monadic `if` of two returns is the return of the `if`. -/
theorem if_ok {α : Type} (p : Prop) [Decidable p] (x y : α) :
    (if p then ok x else ok y : Result α) = ok (if p then x else y) := by
  by_cases h : p
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]

/-- RFC 9293 sections 3.8.6.2.1 and 3.9.1.2, RFC 5681 sections 3.1, 3.2
and 4.1: `dispatch` is `TcpSpec.dispatch`, in the middle of an event,
over `render` (`RenderContract`). The premises besides the contract's are
the facts a send needs that `Inside` does not yet carry: SND.NXT plus the
payload limit and SND.UNA plus cwnd inside 64 bits, and the
limited-transmit count below 2^63. -/
theorem dispatch_mid (W : World B S)
    (render : RenderContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    {s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {n : Nat} {t : TcpSpec.Tcb} {fx : List TcpSpec.Effect}
    (mid : Mid W s a t [] fx) (ins : Inside a.choice n t) (count : U64)
    (room : fx.length + (TcpSpec.dispatch t a.choice count.val).2.length ≤ 24)
    (slack : n + 1 ≤ TcpSpec.innerSlack)
    (lim : t.sndNext + (TcpSpec.payloadLimit t : Int) < 2 ^ 64)
    (cw : t.sndUna + ((TcpSpec.restarted t a.choice).congestion.cwnd : Int) < 2 ^ 64)
    (ls : (TcpSpec.restarted t a.choice).congestion.limitedSent < 2 ^ 63) :
    ∃ s', rules.Tcp.dispatch W.asRef W.asMut W.clone W.services s count = ok s' ∧
      Mid W s' a (TcpSpec.dispatch t a.choice count.val).1 []
        (fx ++ (TcpSpec.dispatch t a.choice count.val).2) := by
  have b := mid.body
  have r := b.tcb
  have pos := ins.1.positions
  have wf := ins.1.wf
  obtain ⟨SS, Y, D, side⟩ := ins.2
  have above : ∀ e ∈ t.held, t.rcvNext < e.1 := fun e he => (wf.2.2.1.2.2.2.2.1 e he).1
  obtain ⟨idle, rto, x, hidle, hrto, hx, hxv⟩ :=
    restart_spec r b.clock s.choice a.choice mid.frame.choice
  have b' := body_restarted W b a.choice x hxv
  obtain ⟨b1, hb1, hb1v⟩ := may_dispatch_spec W b' mid.frame.serves above
    (positions_restarted pos a.choice) (by rw [payloadLimit_restarted]; exact lim) count
  unfold rules.Tcp.dispatch
  simp only [hidle, hrto, hx, bind_ok, sending_spec b'.tcb, hb1]
  by_cases go : TcpSpec.sending (TcpSpec.restarted t a.choice) = true ∧
      TcpSpec.mayDispatch (TcpSpec.restarted t a.choice) count.val
  swap
  · have hc : ¬ (TcpSpec.sending (TcpSpec.restarted t a.choice) && b1) = true := by
      rw [Bool.and_eq_true, hb1v]; exact go
    rw [ite_eq_right hc]
    rw [dispatch_fin t a.choice count.val go] at room ⊢
    exact send_fin_room W mid side pos.sendWindow pos.scale room
  obtain ⟨hsend, may⟩ := go
  have hc : (TcpSpec.sending (TcpSpec.restarted t a.choice) && b1) = true := by
    rw [Bool.and_eq_true, hb1v]; exact ⟨hsend, may⟩
  rw [ite_eq_left hc]
  have insU1 := TcpSpec.dispatchSent_inner count.val ins.1 (by omega) hsend may
  have sideU := TcpSpec.dispatchSent_side t a.choice count.val side hsend may
  have posU := insU1.positions
  rw [TcpSpec.dispatch_eq_sent t a.choice count.val hsend may] at room ⊢
  set U := TcpSpec.dispatchSent t a.choice count.val with hUdef
  set sp := TcpSpec.dispatchEntry t a.choice count.val with hspdef
  -- The engine's words.
  have una : (s.tcb.snd_una.val : Int) = t.sndUna := r.sndUna
  have nxt : (s.tcb.snd_next.val : Int) = t.sndNext := r.sndNext
  have hU : s.unsent.val = t.unsent.length := by
    obtain ⟨-, -, -, -, h, -⟩ := b.send
    exact h
  have hcw : x.cwnd.val = (TcpSpec.restarted t a.choice).congestion.cwnd := by
    rw [← hxv]; rfl
  have hls : x.limited_sent.val = (TcpSpec.restarted t a.choice).congestion.limitedSent := by
    rw [← hxv]; rfl
  obtain ⟨c0, cu, -, -, -, win, -, -, spare⟩ := may
  have cu' : count.val ≤ t.unsent.length := cu
  have spare' : t.outstanding.length < t.sentCapacity := spare
  have win' : t.sndNext + (count.val : Int) ≤ t.sndUna +
      ((min t.sndWindow ((TcpSpec.restarted t a.choice).congestion.cwnd +
        TcpSpec.limitedTransmit (TcpSpec.restarted t a.choice).congestion) : Nat) : Int) := win
  have wle := Nat.min_le_left t.sndWindow ((TcpSpec.restarted t a.choice).congestion.cwnd +
    TcpSpec.limitedTransmit (TcpSpec.restarted t a.choice).congestion)
  have fits := pos.sendWindow
  have endFits : t.sndNext + (count.val : Int) < 2 ^ 64 := by omega
  have bi : s.tcb.snd_una.val + x.cwnd.val ≤ U64.max := by
    have : ((s.tcb.snd_una.val + x.cwnd.val : Nat) : Int) < 2 ^ 64 := by
      push_cast; rw [una, hcw]; exact cw
    have : s.tcb.snd_una.val + x.cwnd.val < 2 ^ 64 := by exact_mod_cast this
    rw [U64.max_eq]; omega
  obtain ⟨i, hi, hiv⟩ := TableProofs.ok_of_spec (U64.add_spec bi)
  obtain ⟨i1, hi1, hi1v⟩ := TableProofs.ok_of_spec (sub0_spec i s.tcb.snd_next)
  obtain ⟨bey, hbey, hbeyv⟩ := TableProofs.ok_of_spec (sub0_spec count i1)
  have b2 : s.tcb.snd_next.val + count.val ≤ U64.max := by
    have : ((s.tcb.snd_next.val + count.val : Nat) : Int) < 2 ^ 64 := by
      push_cast; rw [nxt]; exact endFits
    have : s.tcb.snd_next.val + count.val < 2 ^ 64 := by exact_mod_cast this
    rw [U64.max_eq]; omega
  obtain ⟨i2, hi2, hi2v⟩ := TableProofs.ok_of_spec (U64.add_spec b2)
  have b3 : x.limited_sent.val + bey.val ≤ U64.max := by
    rw [U64.max_eq, hls, hbeyv]
    have : count.val - i1.val ≤ count.val := Nat.sub_le _ _
    have := side.room
    have := side.capacity
    have := ins.1.capacity
    omega
  obtain ⟨i3, hi3, hi3v⟩ := TableProofs.ok_of_spec (U64.add_spec b3)
  have b4 : count.val ≤ s.unsent.val := by rw [hU]; exact cu'
  obtain ⟨i4, hi4, hi4v, -⟩ := TableProofs.ok_of_spec (U64.sub_spec b4)
  -- The send side: the text and the queue entry.
  obtain ⟨base, text, rv, sv, hu, hu2, htext, shape⟩ := b.send
  have holds : TcpSpec.holdsSequence t.state = true := TcpSpec.SendReach.holds_of_sending hsend
  have finNone : t.finSeq = none := by
    cases hf : t.finSeq with
    | none => rfl
    | some f =>
      have := (shape.fin (by rw [hf]; rfl)).2
      rw [this] at cu'
      simp at cu'
      omega
  have atNext : base + (text.length : Int) = t.sndNext + t.unsent.length :=
    shape.cursor.unsent_at holds finNone
  have textLen : text.length = (t.outstanding.flatMap (·.data)).length + t.unsent.length := by
    rw [htext, List.length_append]
  have startAt : t.sndNext = base + ((t.outstanding.flatMap (·.data)).length : Int) := by
    omega
  let e : send.Sent :=
    { send.Sent.EMPTY with
      start := s.tcb.snd_next
      len := count
      psh := (count = s.unsent)
      first_sent_at := s.tcb.now
      sent_at := s.tcb.now }
  have hpsh : decide (count = s.unsent) = decide (count.val = t.unsent.length) := by
    apply decide_eq_decide.mpr
    rw [← hU]
    exact ⟨fun h => by rw [h], fun h => UScalar.eq_of_val_eq h⟩
  have takeLen : (t.unsent.take count.val).length = count.val := by
    rw [List.length_take]; omega
  have ts : (textStart e : Int) = t.sndNext := by
    simp only [textStart, e, send.Sent.EMPTY, Bool.false_eq_true, ↓reduceIte, add_zero]
    exact nxt
  have erel : SentRel base text e sp :=
    { start := nxt
      syn := by simp [e, send.Sent.EMPTY, hspdef, TcpSpec.dispatchEntry]
      fin := by simp [e, send.Sent.EMPTY, hspdef, TcpSpec.dispatchEntry]
      psh := hpsh
      len := takeLen.symm
      data := by
        show t.unsent.take count.val = (text.drop ((textStart e : Int) - base).toNat).take count.val
        have k : ((textStart e : Int) - base).toNat = (t.outstanding.flatMap (·.data)).length := by
          rw [ts, startAt]; omega
        rw [k]
        conv => rhs; rw [htext]
        rw [List.drop_left]
      retained := by
        rw [ts, startAt]; omega
      firstSentAt := r.now
      sentAt := r.now
      transmissions := by simp [e, send.Sent.EMPTY, hspdef, TcpSpec.dispatchEntry]
      timeoutSent := by simp [e, send.Sent.EMPTY, hspdef, TcpSpec.dispatchEntry]
      probe := by simp [e, send.Sent.EMPTY, hspdef, TcpSpec.dispatchEntry]
      probeMtu := by simp [e, send.Sent.EMPTY, hspdef, TcpSpec.dispatchEntry] }
  obtain ⟨ok_, q', hpush, hb, hview, -⟩ :=
    sent_push_back_spec s.sent base text t.outstanding (liveStamps t) sv e sp erel (by simp [e, send.Sent.EMPTY])
  have lenlt : s.sent.len.val < SENT.val := by
    rw [← ringEntries_length s.sent sv.len, sv.entries.length_eq, ← b.sentCapacity]
    exact spare'
  have sv' := hview (hb.mpr lenlt)
  -- The timing record.
  let o : Option control.Timed :=
    if core.option.Option.is_none s.tcb.timing then
      some { start := s.tcb.snd_next, stop := i2, sent_at := s.tcb.now }
    else s.tcb.timing
  have ho : o.map timed = (TcpSpec.restarted t a.choice).timing.or
      (some ⟨(TcpSpec.restarted t a.choice).sndNext,
        (TcpSpec.restarted t a.choice).sndNext + count.val,
        (TcpSpec.restarted t a.choice).now⟩) := by
    have rt := r.timing
    show o.map timed = t.timing.or (some ⟨t.sndNext, t.sndNext + count.val, t.now⟩)
    simp only [o]
    cases ht : s.tcb.timing with
    | none =>
      rw [ht] at rt
      have tn : t.timing = none := by
        cases h : t.timing with
        | none => rfl
        | some _ => rw [h] at rt; simp at rt
      have isn : core.option.Option.is_none (none : Option control.Timed) = true := rfl
      rw [tn, isn, ite_eq_left rfl]
      simp only [Option.map_some, Option.none_or, timed, Option.some.injEq,
        TcpSpec.Timed.mk.injEq]
      refine ⟨nxt, ?_, r.now⟩
      rw [hi2v]; push_cast; rw [nxt]
    | some y =>
      rw [ht] at rt
      have tn : t.timing = some (timed y) := by rw [← rt]; rfl
      have isn : core.option.Option.is_none (some y) = false := rfl
      rw [tn, isn, ite_eq_right Bool.false_ne_true]
      rfl
  -- The engine's TCB after the send.
  let tc : control.Tcb :=
    { s.tcb with
      snd_next := i2, congestion := { x with limited_sent := i3 },
      last_sent_at := s.tcb.now, timing := o }
  have tr := b'.tcb
  have hcong : cong { x with limited_sent := i3 } = U.congestion := by
    have e1 : cong { x with limited_sent := i3 } = { cong x with limitedSent := i3.val } := rfl
    have e3 : i3.val = (TcpSpec.restarted t a.choice).congestion.limitedSent +
        TcpSpec.beyondCwnd (TcpSpec.restarted t a.choice) count.val := by
      rw [hi3v, hls, hbeyv, hi1v, hiv]
      unfold TcpSpec.beyondCwnd
      have u1 : (TcpSpec.restarted t a.choice).sndUna = t.sndUna := rfl
      have u2 : (TcpSpec.restarted t a.choice).sndNext = t.sndNext := rfl
      rw [u1, u2, ← hcw]
      omega
    rw [e1, hxv, e3]
    try rfl
  have r' : TcbRel tc U :=
    { tr with
      sndNext := by show (i2.val : Int) = t.sndNext + count.val; rw [hi2v]; push_cast; rw [nxt]
      congestion := hcong
      lastSentAt := r.now
      timing := ho }
  -- The relation at the TCB after the send.
  have flatU : U.outstanding.flatMap (·.data) =
      t.outstanding.flatMap (·.data) ++ t.unsent.take count.val := by
    show (t.outstanding ++ [sp]).flatMap (·.data) = _
    rw [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rfl
  have htext' : text = U.outstanding.flatMap (·.data) ++ U.unsent := by
    rw [flatU]
    show text = t.outstanding.flatMap (·.data) ++ t.unsent.take count.val ++ t.unsent.drop count.val
    rw [List.append_assoc, List.take_append_drop]
    exact htext
  have hu' : i4.val = U.unsent.length := by
    show i4.val = (t.unsent.drop count.val).length
    rw [hi4v, List.length_drop, hU]
  have hu2' : U.unsent = text.drop (text.length - i4.val) := by
    show t.unsent.drop count.val = text.drop (text.length - i4.val)
    rw [hu2, List.drop_drop, hi4v, hU]
    congr 1
    omega
  have shape' : SendShape base text U :=
    { cursor := fun _ => by
        show base + (text.length : Int) + (if t.finSeq.isSome then 1 else 0) =
          t.sndNext + count.val + ((t.unsent.drop count.val).length : Int)
        rw [finNone, List.length_drop]
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, add_zero]
        push_cast [cu']
        omega
      packed := packed_append base t.outstanding sp shape.packed
        (noFin_of_count (side.finNone finNone)) (by
          show t.sndNext + (if false = true then 1 else 0) = _
          simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
          exact startAt)
      fin := fun h => absurd h (by show ¬ t.finSeq.isSome = true; rw [finNone]; simp)
      quiet := fun _ => finNone }
  have spanU : U.sndNext - U.sndUna ≤ 64 * SACK_WORDS.val := by
    have fl := sideU.flight
    have cap := sideU.capacity
    have sf := b.sackFits
    have cap' : U.sendCapacity = t.sendCapacity := rfl
    have ord := sideU.order
    omega
  have board' : BoardView s.peer U :=
    boardView_extend b.board rfl rfl (by show t.sndNext ≤ t.sndNext + count.val; omega)
      (fun x hx => (side.sackRange x hx).2) spanU
  have w0 := b.window
  have ob := mid.outlets
  have f := mid.frame
  have m1 : Mid W { s with tcb := tc, unsent := i4, sent := q' } a U [] fx :=
    { body :=
        { tcb := r'
          window := ⟨w0.shape, w0.runs, w0.next, w0.ready, w0.held⟩
          send := ⟨base, text, rv, sv', hu', hu2', htext', shape'⟩
          gather := b.gather
          board := board'
          deferredLen := b.deferredLen
          deferredFull := b.deferredFull
          deferred := b.deferred
          deferredExact := b.deferredExact
          retained := b.retained
          retainedExact := b.retainedExact
          retainedFormed := b.retainedFormed
          options := b.options
          sentCapacity := b.sentCapacity
          clock := b.clock
          recvFits := b.recvFits
          sackFits := b.sackFits }
      outlets := ⟨ob.ip, ob.user⟩
      frame := ⟨f.pair, f.ipCapacity, f.userCapacity, f.batchReserve, f.choice, f.serves, f.recv,
        f.deferFits⟩
      staged := mid.staged
      releasing := mid.releasing
      released := mid.released
      owed := mid.owed }
  have hend : sentEnd e < 2 ^ 64 := by
    have b2' := b2
    rw [U64.max_eq] at b2'
    simp only [sentEnd, sentLength, e, send.Sent.EMPTY, Bool.false_eq_true, ↓reduceIte, add_zero]
    omega
  obtain ⟨seg, s1, hseg, hsegv, hexact, hraw, m2⟩ :=
    render { s with tcb := tc, unsent := i4, sent := q' } a (n + 1) U fx base text e sp m1
      ⟨insU1, SS, Y, D, sideU⟩ rv erel hend
  have roomE : fx.length < 24 := by simp at room; omega
  obtain ⟨s2, hemit, -, m3⟩ := emit_mid W m2 seg roomE ⟨hexact, hraw⟩
  obtain ⟨s3, hfin, m4⟩ := send_fin_room W m3 sideU posU.sendWindow posU.scale (by
    simp only [List.length_append, List.length_singleton]
    simp only [List.length_cons] at room
    omega)
  refine ⟨s3, ?_, ?_⟩
  · have hpush' := hpush
    have hseg' := hseg
    simp only [e, tc, o] at hpush' hseg'
    simp at hseg'
    simp [hi, hi1, hbey, hi2, hi3, if_ok, hi4, hpush', hseg', hemit, hfin]
  · rw [hsegv] at m4
    have ef : fx ++ (TcpSpec.Effect.segment (TcpSpec.render U sp) :: (TcpSpec.sendFin U).2) =
        fx ++ [TcpSpec.Effect.segment (TcpSpec.render U sp)] ++ (TcpSpec.sendFin U).2 := by
      simp
    rw [ef]
    exact m4


/-! ## The contracts over the facts the spec service is adding

T0 03:40 ruled that `congestion.mss ≤ 65535` goes into `Tcb.Carried` and
cwnd into `Inner` with the margin; the limited-transmit count is asked for
on the ledger (T6 03:28). Until they land, `may_dispatch_of` and
`dispatch_of` take them as named facts of every `Inside` TCB, and are not
counted. Each discharge is one line from `Inside`. -/

/-- The payload limit is at most the MSS. -/
theorem payloadLimit_le_mss (t : TcpSpec.Tcb) : TcpSpec.payloadLimit t ≤ t.congestion.mss := by
  unfold TcpSpec.payloadLimit
  exact Nat.sub_le _ _

/-- RFC 5681 section 4.1: the idle restart never raises cwnd. -/
theorem restarted_cwnd_le (t : TcpSpec.Tcb) (c : TcpSpec.Choice) :
    (TcpSpec.restarted t c).congestion.cwnd ≤ t.congestion.cwnd := by
  unfold TcpSpec.restarted TcpSpec.idleRestart TcpSpec.pick
  dsimp only
  split
  · dsimp only
    split <;> omega
  · exact le_refl _

/-- The idle restart keeps the limited-transmit count. -/
theorem restarted_limitedSent (t : TcpSpec.Tcb) (c : TcpSpec.Choice) :
    (TcpSpec.restarted t c).congestion.limitedSent = t.congestion.limitedSent := by
  unfold TcpSpec.restarted TcpSpec.idleRestart
  split <;> rfl

/-- Up to six cycles past the margin, SND.NXT is below `2^63`. -/
theorem inner_snd_below {c : TcpSpec.Choice} {n : Nat} {t : TcpSpec.Tcb}
    (i : TcpSpec.Inner c n t) : t.sndNext < 2 ^ 63 := by
  have w := i.within
  unfold TcpSpec.Tcb.Within at w
  rw [TcpSpec.horizon_margin] at w
  have few := i.few
  unfold TcpSpec.innerSlack at few
  have spread : (n : Int) * 2 ^ 32 ≤ 6 * 2 ^ 32 :=
    Int.mul_le_mul_of_nonneg_right (by exact_mod_cast few) (by norm_num)
  omega

/-- `may_dispatch` is `TcpSpec.mayDispatch` (`MayDispatchContract`), over
the MSS bound T0 ruled into `Tcb.Carried`. -/
theorem may_dispatch_of (W : World B S)
    (mss : ∀ c n t, Inside c n t → t.congestion.mss ≤ 65535) :
    MayDispatchContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER := by
  intro s a n t fx count mid ins
  have i := ins.1
  have hm := mss _ _ _ ins
  have hb := inner_snd_below i
  have hp := payloadLimit_le_mss t
  exact may_dispatch_spec W mid.body mid.frame.serves
    (fun e he => (i.wf.2.2.1.2.2.2.2.1 e he).1) i.positions (by omega) count

/-- `dispatch` is `TcpSpec.dispatch` (`DispatchContract`), over `render`'s
contract and the three word bounds: the MSS (T0 03:40, `Tcb.Carried`),
cwnd (T0 03:40, `Inner`) and the limited-transmit count (T6 03:28). -/
theorem dispatch_of (W : World B S)
    (render : RenderContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (mss : ∀ c n t, Inside c n t → t.congestion.mss ≤ 65535)
    (cwnd : ∀ c n t, Inside c n t → t.congestion.cwnd < 2 ^ 63)
    (lsent : ∀ c n t, Inside c n t → t.congestion.limitedSent < 2 ^ 63) :
    DispatchContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER := by
  intro s a n t fx count mid ins slack room
  have i := ins.1
  obtain ⟨SS, Y, D, side⟩ := ins.2
  have hb := inner_snd_below i
  have ord := side.order
  have hm := mss _ _ _ ins
  have hp := payloadLimit_le_mss t
  have hc := cwnd _ _ _ ins
  have hr := restarted_cwnd_le t a.choice
  have hl := lsent _ _ _ ins
  exact dispatch_mid W render mid ins count room slack (by omega) (by omega)
    (by rw [restarted_limitedSent]; exact hl)

#print axioms mayDispatch_tail
#print axioms mayDispatch_iff
#print axioms tail_rest_spec
#print axioms may_dispatch_spec
#print axioms restart_spec
#print axioms keeps_restarted
#print axioms body_restarted
#print axioms count_read
#print axioms now_below
#print axioms wide_mul
#print axioms idleRestart_far
#print axioms payloadLimit_restarted
#print axioms positions_restarted
#print axioms dispatch_would_spec
#print axioms send_fin_room
#print axioms dispatch_fin
#print axioms if_ok
#print axioms dispatch_mid
#print axioms payloadLimit_le_mss
#print axioms restarted_cwnd_le
#print axioms restarted_limitedSent
#print axioms inner_snd_below
#print axioms may_dispatch_of
#print axioms dispatch_of

end TcpEngineRefines
