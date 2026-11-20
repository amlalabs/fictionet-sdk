import TcpEngineRefines.ReportCount
import TcpEngineRefines.TcbReads
import TcpEngineRefines.Receive.Window
import TcpEngineRefines.Receive.Text
import TcpEngineRefines.Receive.MidRecv
import TcpEngineRefines.Receive.ReceiveFin
import TcpEngineRefines.Events.Acknowledgment
import TcpEngineRefines.Events.Abort
import TcpEngineRefines.Send.Ranges
import TcpEngineRefines.Contracts

/-! # Delivery and the receive window (RFC 9293 sections 3.8.6.2.2 and 3.10.3)

- `receive_window_spec`: `receive_window` is `TcpSpec.receiveWindow`. The
  engine computes the receiver SWS rule in 128-bit integers scaled by the
  fraction's denominator; `window_rule` shows that is the spec's rational
  comparison.
- `deliver_mid`: `deliver` is `TcpSpec.deliver`, Mid -> Mid. It hands the
  first ready octets to the application in a fresh buffer, moves the window
  past them, advances the window by the SWS rule, reports urgent data, and
  sends a window update when the window grew. With nothing to hand over it
  reports the end of the stream once.
- `hold_window_mid`: the `.holdWindow` command, Mid -> Mid against
  `TcpSpec.stepCore`, and `hold_window_core` through `command_core`.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-- One step of a translated `do` block whose first value is known. -/
local macro "deliver_bind" : tactic => `(tactic| first | rw [bind_tc_ok] | rw [bind_ok])

/-! ## The receiver SWS rule in integers -/

/-- RFC 9293 section 3.8.6.2.2: the spec's rational test, scaled by the
fraction's denominator, is the engine's integer test. -/
theorem window_rule (free rw num den cap pl : Nat) (hd : 0 < den) :
    ((free : Rat) ≥ (rw : Rat) + max 1 (min ((num : Rat) / den * cap) pl)) ↔
      rw * den + max den (min (num * cap) (pl * den)) ≤ free * den := by
  have hd' : (0 : Rat) < den := by exact_mod_cast hd
  have e : (den : Rat) * ((num : Rat) / den * cap) = num * cap := by
    rw [← mul_assoc, mul_comm (den : Rat) ((num : Rat) / den), div_mul_cancel₀ _ hd'.ne']
  have key : ((rw * den + max den (min (num * cap) (pl * den)) : Nat) : Rat) =
      ((rw : Rat) + max 1 (min ((num : Rat) / den * cap) pl)) * den := by
    rw [add_mul, mul_comm (max _ _) (den : Rat), mul_max_of_nonneg _ _ hd'.le,
      mul_min_of_nonneg _ _ hd'.le, mul_one, e, mul_comm (den : Rat) pl]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_max, Nat.cast_min]
  rw [← Nat.cast_le (α := Rat), key, Nat.cast_mul, ge_iff_le]
  exact (mul_le_mul_iff_of_pos_right hd').symm

/-! ## `receive_window` -/

theorem cast128 (x : U64) : (UScalar.cast .U128 x).val = x.val := U64.cast_U128_val_eq x

/-- RFC 9293 section 3.8.6.2.2 (`TcpSpec.receiveWindow`): with `ready`
octets unread (`rest`), `receive_window` is the spec's window of the TCB
with `rest` ready. -/
theorem receive_window_spec (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {rel fx : List TcpSpec.Effect} (mid : Mid W s a t rel fx)
    (pos : TcpSpec.Positions t) (above : ∀ e ∈ t.held, t.rcvNext < e.1)
    (ready : U64) (rest : List UInt8) (hready : ready.val = rest.length) :
    ∃ r, rules.TcpConnection.receive_window W.asRef W.asMut W.clone W.services s ready = ok r ∧
      r.val = TcpSpec.receiveWindow { t with ready := rest } := by
  have hwin_eq : TcpSpec.receiveWindow { t with ready := rest } =
      (if !t.holdWindow && ((min (t.receiveCapacity - rest.length - t.held.length)
          (TcpSpec.windowCap t) : Nat) : Rat) ≥ t.rcvWindow +
          max 1 (min (t.receiveFraction * t.receiveCapacity) (TcpSpec.payloadLimit t))
        then min (t.receiveCapacity - rest.length - t.held.length) (TcpSpec.windowCap t)
        else t.rcvWindow) := rfl
  rw [hwin_eq]
  have r := mid.body.tcb
  have wv := mid.body.window
  have hheld : s.window.held_count.val = t.held.length := by
    rw [← heldList_length s.window wv.shape, wv.held.length_eq]
  have hcap : t.receiveCapacity < 2 ^ 32 := by
    have := mid.body.recvFits; have := mid.frame.recv; omega
  have hrw : t.rcvWindow < 2 ^ 32 := by
    have := pos.window; unfold TcpSpec.honoredWindow at this; omega
  obtain ⟨i, hi, hiv⟩ := TableProofs.ok_of_spec (sub0_spec s.tcb.receive_capacity ready)
  obtain ⟨i2, hi2, hi2v⟩ := TableProofs.ok_of_spec (sub0_spec i s.window.held_count)
  obtain ⟨i3, hi3, hi3v⟩ := window_cap_spec r pos.scale
  obtain ⟨free, hfree, hfreev⟩ := TableProofs.ok_of_spec (min64_spec i2 i3)
  have hfv : free.val = min (t.receiveCapacity - rest.length - t.held.length)
      (TcpSpec.windowCap t) := by
    rw [hfreev, hi2v, hiv, hheld, hi3v, r.receiveCapacity, hready]
  have hcapw : TcpSpec.windowCap t ≤ TcpSpec.largestWindow := by
    unfold TcpSpec.windowCap TcpSpec.largestWindow
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) pos.scale)
  have hfree30 : free.val < 2 ^ 30 := by
    have : TcpSpec.largestWindow < 2 ^ 30 := by unfold TcpSpec.largestWindow; norm_num
    omega
  by_cases hh : s.tcb.hold_window = true
  · refine ⟨s.tcb.rcv_window, ?_, ?_⟩
    · unfold rules.TcpConnection.receive_window
      simp only [hi, receive.Window.impl.held, hi2, hi3, hfree, bind_ok, hh, ↓reduceIte]
    · have ht : t.holdWindow = true := by rw [← r.holdWindow]; exact hh
      simp only [ht, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact r.rcvWindow
  · have hh' : s.tcb.hold_window = false := by simpa using hh
    have ht : t.holdWindow = false := by rw [← r.holdWindow]; exact hh'
    obtain ⟨hd0, hfrac⟩ := r.receiveFraction
    obtain ⟨pl, hpl, hplv⟩ := payload_limit_spec W mid.body mid.frame.serves above
    rcases hrf : s.tcb.receive_fraction with ⟨num, den⟩
    rw [hrf] at hd0 hfrac
    simp only at hd0 hfrac
    have hnum := num.hBounds
    have hden := den.hBounds
    have hplb := pl.hBounds
    simp only [UScalarTy.numBits] at hnum hden hplb
    have hcapv : s.tcb.receive_capacity.val = t.receiveCapacity := r.receiveCapacity
    have hrwv : s.tcb.rcv_window.val = t.rcvWindow := r.rcvWindow
    obtain ⟨share, hs, hsv⟩ := TableProofs.ok_of_spec
      (U128.mul_spec (x := UScalar.cast .U128 num) (y := UScalar.cast .U128 s.tcb.receive_capacity)
        (by rw [cast128, cast128, hcapv]; scalar_tac))
    obtain ⟨limit, hl, hlv⟩ := TableProofs.ok_of_spec
      (U128.mul_spec (x := UScalar.cast .U128 pl) (y := UScalar.cast .U128 den)
        (by rw [cast128, cast128]; scalar_tac))
    obtain ⟨i9, h9, h9v⟩ := TableProofs.ok_of_spec
      (U128.mul_spec (x := UScalar.cast .U128 free) (y := UScalar.cast .U128 den)
        (by rw [cast128, cast128]; scalar_tac))
    obtain ⟨i11, h11, h11v⟩ := TableProofs.ok_of_spec
      (U128.mul_spec (x := UScalar.cast .U128 s.tcb.rcv_window) (y := UScalar.cast .U128 den)
        (by rw [cast128, cast128, hrwv]; scalar_tac))
    rw [cast128, cast128] at hsv hlv h9v h11v
    let step : U128 := if share < limit then share else limit
    let step1 : U128 := if step < UScalar.cast .U128 den then UScalar.cast .U128 den else step
    have hstepv : step.val = min share.val limit.val := by
      simp only [step]; split
      · rename_i h; have : share.val < limit.val := h; omega
      · rename_i h; have : ¬ share.val < limit.val := h; omega
    have hstep1v : step1.val = max den.val step.val := by
      simp only [step1]; split
      · rename_i h; have : step.val < (UScalar.cast .U128 den).val := h; rw [cast128] at this ⊢; omega
      · rename_i h; have : ¬ step.val < (UScalar.cast .U128 den).val := h; rw [cast128] at this; omega
    have b1 : t.rcvWindow * den.val ≤ 2 ^ 32 * 2 ^ 64 := Nat.mul_le_mul hrw.le hden.le
    have b2 : num.val * s.tcb.receive_capacity.val ≤ 2 ^ 64 * 2 ^ 32 :=
      Nat.mul_le_mul hnum.le (by rw [hcapv]; omega)
    have b3 : min (num.val * s.tcb.receive_capacity.val) limit.val ≤
        num.val * s.tcb.receive_capacity.val := Nat.min_le_left _ _
    obtain ⟨i12, h12, h12v⟩ := TableProofs.ok_of_spec
      (U128.add_spec (x := i11) (y := step1) (by
        rw [h11v, hstep1v, hstepv, hsv, hrwv]; scalar_tac))
    have hcond : (i9 >= i12) ↔ (s.tcb.rcv_window.val * den.val +
        max den.val (min (num.val * s.tcb.receive_capacity.val) (pl.val * den.val)) ≤
          free.val * den.val) := by
      show i12.val ≤ i9.val ↔ _
      rw [h12v, h11v, hstep1v, hstepv, hsv, hlv, h9v]
    refine ⟨if i9 >= i12 then free else s.tcb.rcv_window, ?_, ?_⟩
    · unfold rules.TcpConnection.receive_window
      simp only [hi, receive.Window.impl.held, hi2, hi3, hfree, bind_ok, hh',
        Bool.false_eq_true, ↓reduceIte]
      rw [hrf]
      -- The fraction's pair, taken apart (a translated `let (num, den)`).
      show (lift (UScalar.cast .U128 den) >>= _) = _
      have e1 : (if share < limit then (ok share : Result U128) else ok limit) = ok step := by
        simp only [step]; split <;> rfl
      have e2 : (if step < UScalar.cast .U128 den then (ok (UScalar.cast .U128 den) : Result U128)
          else ok step) = ok step1 := by
        simp only [step1]; split <;> rfl
      simp only [lift]; deliver_bind
      simp only [bind_ok, hs, hpl, hl, h9, h11, e1, e2, h12]
      split <;> rfl
    · have rule := window_rule free.val t.rcvWindow num.val den.val t.receiveCapacity pl.val
        (by omega)
      simp only [ht, Bool.not_false, Bool.true_and]
      rw [← hfrac, ← hplv, ← hfv]
      by_cases hc : i9 >= i12
      · have h1 := hcond.mp hc
        rw [hrwv, hcapv] at h1
        have h2 := rule.mpr h1
        simp only [hc, ↓reduceIte, h2, decide_true]
      · have h1 : ¬ _ := fun x => hc (hcond.mpr x)
        rw [hrwv, hcapv] at h1
        have h2 : ¬ _ := fun x => h1 (rule.mp x)
        simp only [hc, ↓reduceIte, h2, decide_false, Bool.false_eq_true]
        exact hrwv

#print axioms window_rule
#print axioms receive_window_spec

/-! ## Moving the relation -/

/-- A services value that still serves the world keeps the relation. -/
theorem mid_services {W : World B S}
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {rel fx : List TcpSpec.Effect} (mid : Mid W s a t rel fx) (st : S)
    (serves : W.Serves st) : Mid W { s with services := st } a t rel fx := by
  have b := mid.body
  have o := mid.outlets
  have f := mid.frame
  exact
    { body :=
        { tcb := b.tcb, window := b.window, send := b.send, gather := b.gather, board := b.board,
          deferredLen := b.deferredLen, deferredFull := b.deferredFull, deferred := b.deferred,
          deferredExact := b.deferredExact, retained := b.retained,
          retainedExact := b.retainedExact, retainedFormed := b.retainedFormed, options := b.options,
          sentCapacity := b.sentCapacity, clock := b.clock, recvFits := b.recvFits,
          sackFits := b.sackFits }
      outlets := ⟨o.ip, o.user⟩
      frame := ⟨f.pair, f.ipCapacity, f.userCapacity, f.batchReserve, f.choice, serves, f.recv,
        f.deferFits⟩
      staged := mid.staged
      releasing := mid.releasing
      released := mid.released
      owed := mid.owed }

/-- `Positions` reads none of the fields an edit here changes. -/
theorem positions_of {t t' : TcpSpec.Tcb} (pos : TcpSpec.Positions t)
    (rcvNext : t'.rcvNext = t.rcvNext) (rcvWindow : t'.rcvWindow = t.rcvWindow)
    (maxRcvRight : t'.maxRcvRight = t.maxRcvRight) (scale : t'.receiveScale = t.receiveScale)
    (sendCapacity : t'.sendCapacity = t.sendCapacity) (sndNext : t'.sndNext = t.sndNext)
    (sndUna : t'.sndUna = t.sndUna) (sndWindow : t'.sndWindow = t.sndWindow) :
    TcpSpec.Positions t' := by
  have hw : TcpSpec.honoredWindow t' = TcpSpec.honoredWindow t := by
    unfold TcpSpec.honoredWindow; rw [rcvNext, rcvWindow, maxRcvRight]
  exact ⟨by rw [rcvNext]; exact pos.base, by rw [rcvNext]; exact pos.rcvHigh,
    by rw [hw]; exact pos.window, by rw [scale]; exact pos.scale,
    by rw [sendCapacity]; exact pos.sendCapacity, by rw [sndNext, sendCapacity]; exact pos.sendEnd,
    by rw [sndUna, sndWindow]; exact pos.sendWindow, by rw [sndWindow]; exact pos.peerWindow⟩

/-- Two runs written one after the other over a buffer of their length. -/
theorem setSlice_two (l a b : List U8) (h : l.length = a.length + b.length) :
    (l.setSlice! 0 a).setSlice! a.length b = a ++ b := by
  have h1 : l.setSlice! 0 a = a ++ l.drop a.length := by
    simp only [List.setSlice!, List.take_zero, List.nil_append, Nat.sub_zero, Nat.zero_add]
    rw [Nat.min_eq_left (by omega), List.take_of_length_le (le_refl _)]
  rw [h1]
  simp only [List.setSlice!, List.length_append, List.length_drop]
  rw [List.take_left' rfl, Nat.min_eq_left (by omega), List.take_of_length_le (le_refl _),
    List.drop_eq_nil_of_le (by simp only [List.length_append, List.length_drop]; omega),
    List.append_nil]

/-! ## `deliver` -/

/-- The urgent report of `TcpSpec.deliver`: given the positions passed to
the application after and before the delivery. -/
def urgentFx (up : Option Int) (report : Bool) (passed before : Int) : List TcpSpec.Effect :=
  match up with
  | some up =>
    if !report then [] else if passed < up then [TcpSpec.Effect.urgent (up - passed).toNat]
    else if before < up then [.urgent 0]
    else []
  | none => []

theorem urgentFx_length (up : Option Int) (report : Bool) (passed before : Int) :
    (urgentFx up report passed before).length ≤ 1 := by
  unfold urgentFx
  split
  · split
    · simp
    · split
      · simp
      · split <;> simp
  · simp

/-- RFC 9293 section 3.10.3 (MUST-31's user signal): the urgent report,
staged. `passed` and `before` are the receive positions, plus `2^32`. -/
theorem urgent_mid (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {rel fx : List TcpSpec.Effect} (mid : Mid W s a t rel fx)
    (passed before : U64) (P Bf : Int)
    (hp : (passed.val : Int) = P + 2 ^ 32) (hb : (before.val : Int) = Bf + 2 ^ 32)
    (room : urgentFx t.rcvUp t.reportErrors P Bf ≠ [] → fx.length < 24) :
    ∃ s', (match s.tcb.rcv_up with
      | none => ok s
      | some up =>
        if s.tcb.report_errors
        then
          if passed < up
          then
            do
            let i5 ← up - passed
            rules.TcpConnection.tell W.asRef W.asMut W.clone W.services s (types.Notice.Urgent i5)
          else
            if before < up
            then rules.TcpConnection.tell W.asRef W.asMut W.clone W.services s (types.Notice.Urgent 0#u64)
            else ok s
        else ok s) = ok s' ∧ s'.tcb = s.tcb ∧
      Mid W s' a t rel (fx ++ urgentFx t.rcvUp t.reportErrors P Bf) := by
  have r := mid.body.tcb
  have hup := fin_option_view r.rcvUp
  rw [hup, ← r.reportErrors]
  cases hu : s.tcb.rcv_up with
  | none => exact ⟨s, rfl, rfl, by simpa [urgentFx] using mid⟩
  | some up =>
    simp only [urgentFx, Option.map_some]
    by_cases he : s.tcb.report_errors = true
    · simp only [he, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
      by_cases h1 : passed < up
      · have h1' : passed.val < up.val := h1
        have hs : P < (up.val : Int) - 2 ^ 32 := by omega
        obtain ⟨i5, hi5, hi5v, -⟩ := TableProofs.ok_of_spec (U64.sub_spec (x := up) (y := passed)
          (by omega))
        obtain ⟨s', hs', ht, m⟩ := tell_mid W mid (.Urgent i5)
          (room (by
            have e : ((2 : Int) ^ 32) = 4294967296 := by norm_num
            rw [hup, hu, ← r.reportErrors, he]; rw [e] at hs; simp [urgentFx, hs]))
        refine ⟨s', by simp only [h1, ↓reduceIte, hi5, bind_ok, hs'], ht, ?_⟩
        simp only [hs, ↓reduceIte]
        have : i5.val = ((up.val : Int) - 2 ^ 32 - P).toNat := by omega
        simpa only [notice, this] using m
      · have h1' : ¬ passed.val < up.val := h1
        have hs : ¬ P < (up.val : Int) - 2 ^ 32 := by omega
        simp only [h1, ↓reduceIte, hs]
        by_cases h2 : before < up
        · have h2' : before.val < up.val := h2
          have hs2 : Bf < (up.val : Int) - 2 ^ 32 := by omega
          obtain ⟨s', hs', ht, m⟩ := tell_mid W mid (.Urgent 0#u64)
            (room (by
              have e : ((2 : Int) ^ 32) = 4294967296 := by norm_num
              rw [hup, hu, ← r.reportErrors, he]; rw [e] at hs hs2; simp [urgentFx, hs, hs2]))
          refine ⟨s', by simp only [h2, ↓reduceIte, hs'], ht, ?_⟩
          simp only [hs2, ↓reduceIte]
          have z0 : (0#u64 : U64).val = 0 := rfl
          simpa only [notice, z0] using m
        · have h2' : ¬ before.val < up.val := h2
          have hs2 : ¬ Bf < (up.val : Int) - 2 ^ 32 := by omega
          refine ⟨s, by simp only [h2, ↓reduceIte], rfl, ?_⟩
          simp only [hs2, ↓reduceIte, List.append_nil]
          exact mid
    · have he' : s.tcb.report_errors = false := by simpa using he
      exact ⟨s, by simp only [he', Bool.false_eq_true, ↓reduceIte], rfl,
        by simpa [he'] using mid⟩

/-- RFC 9293 sections 3.8.6.2.2, 3.8.5 and 3.10.3 (`TcpSpec.deliver`):
`deliver`, Mid -> Mid. -/
theorem deliver_mid (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {rel fx : List TcpSpec.Effect} (mid : Mid W s a t rel fx)
    (pos : TcpSpec.Positions t) (above : ∀ e ∈ t.held, t.rcvNext < e.1)
    (delivered : t.delivered < 2 ^ 63)
    (room : fx.length + (TcpSpec.deliver t).2.length ≤ 24) :
    ∃ s', rules.TcpConnection.deliver W.asRef W.asMut W.clone W.services s = ok s' ∧
      Mid W s' a (TcpSpec.deliver t).1 rel (fx ++ (TcpSpec.deliver t).2) := by
  have r := mid.body.tcb
  have wv := mid.body.window
  have hreadyv : s.window.ready.val = t.ready.length := by
    rw [← wv.ready]; simp [readyList]
  obtain ⟨count, hcnt, hcountv⟩ := TableProofs.ok_of_spec
    (min64_spec s.tcb.delivery_limit s.window.ready)
  have hcount : count.val = min t.deliveryLimit.toNat t.ready.length := by
    rw [hcountv, r.deliveryLimit, hreadyv]
  by_cases hc0 : count = 0#u64
  · have hz : min t.deliveryLimit.toNat t.ready.length = 0 := by
      rw [← hcount, hc0]; rfl
    have hspec : TcpSpec.deliver t = if t.peerFin && t.ready.isEmpty && !t.endSent then
        ({ t with endSent := true }, [.endOfStream]) else (t, []) := by
      unfold TcpSpec.deliver
      simp only [hz, ↓reduceIte]
    have hcond : (s.tcb.peer_fin && (s.window.ready = 0#u64) && ¬ s.tcb.end_sent) =
        (t.peerFin && t.ready.isEmpty && !t.endSent) := by
      rw [r.peerFin, r.endSent]
      have : (s.window.ready = 0#u64) ↔ t.ready.isEmpty = true := by
        rw [List.isEmpty_iff, ← List.length_eq_zero_iff, ← hreadyv]
        exact ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq (by rw [h]; rfl)⟩
      by_cases h : s.window.ready = 0#u64
      · simp [h, this.mp h]
      · have : ¬ t.ready.isEmpty = true := fun x => h (this.mpr x)
        simp [h, this]
    rw [hspec]
    by_cases hb : (t.peerFin && t.ready.isEmpty && !t.endSent) = true
    · have r' : TcbRel { s.tcb with end_sent := true } { t with endSent := true } :=
        { r with endSent := rfl }
      have k : Keeps t { t with endSent := true } := by constructor <;> rfl
      obtain ⟨s', hp, -, m⟩ := tell_mid W (mid_tcb mid r' k (SendShape.keep k rfl)) .EndOfStream
        (by rw [hspec] at room; simp only [hb, ↓reduceIte, List.length_singleton] at room; omega)
      refine ⟨s', ?_, ?_⟩
      · unfold rules.TcpConnection.deliver
        simp only [receive.Window.impl.ready, bind_ok, hcnt, hc0, ↓reduceIte]
        rw [hcond]
        simp only [hb, ↓reduceIte]
        exact hp
      · simpa only [hb, ↓reduceIte, notice] using m
    · have hb' : (t.peerFin && t.ready.isEmpty && !t.endSent) = false := by simpa using hb
      refine ⟨s, ?_, ?_⟩
      · unfold rules.TcpConnection.deliver
        simp only [receive.Window.impl.ready, bind_ok, hcnt, hc0, ↓reduceIte]
        rw [hcond]
        simp only [hb', Bool.false_eq_true, ↓reduceIte]
      · simpa only [hb', Bool.false_eq_true, ↓reduceIte, List.append_nil] using mid
  · unfold rules.TcpConnection.deliver
    simp only [receive.Window.impl.ready, bind_ok, hcnt, hc0, ↓reduceIte, lift]
    have r := mid.body.tcb
    have wv := mid.body.window
    have sh := wv.shape
    have hrecv := mid.frame.recv
    have hN := sh.ready_le
    have hreadyv : s.window.ready.val = t.ready.length := by
      rw [← wv.ready]; simp [readyList]
    have hcle : count.val ≤ s.window.ready.val := by rw [hcount, hreadyv]; omega
    have hcpos : 0 < count.val := by
      rcases Nat.eq_zero_or_pos count.val with h | h
      · exact absurd (UScalar.eq_of_val_eq (by rw [h]; rfl)) hc0
      · exact h
    -- The buffer and the two slices.
    have hcu : (UScalar.cast .Usize count).val = count.val := narrow count (by scalar_tac)
    obtain ⟨buf, st, hbuf, hbl, hwr, hst⟩ := W.buffer s.services (UScalar.cast .Usize count)
      mid.frame.serves
    rw [hcu] at hbl
    obtain ⟨fa, fb, hrd, hab⟩ := readable_spec s.window sh count
    have habl : fa.val.length + fb.val.length = count.val := by
      have := congrArg List.length hab
      simp only [List.length_map, List.length_append, List.length_take] at this
      rw [this]; simp only [readyList, List.length_map, List.length_range]; omega
    obtain ⟨back, hmut, hback⟩ := W.writeView buf hwr
    have z : (0#usize : Usize).val = 0 := rfl
    obtain ⟨n1, out1, hc1, hn1, ho1⟩ := copy_into_spec (W.view buf) 0#usize fa 0#usize (Slice.len fa)
      (by rw [z]; omega) (by rw [z]; omega)
    have hfa : (Slice.len fa).val = fa.val.length := Slice.len_val fa
    have hfb : (Slice.len fb).val = fb.val.length := Slice.len_val fb
    have hn1v : n1.val = fa.val.length := by
      have := hn1
      simp only [hfa, hbl, z, Nat.sub_zero] at this
      omega
    have ho1l : out1.val.length = count.val := by rw [ho1, List.length_setSlice!, hbl]
    obtain ⟨n2, out2, hc2, hn2, ho2⟩ := copy_into_spec out1 n1 fb 0#usize (Slice.len fb)
      (by omega) (by rw [z]; omega)
    have hn2v : n2.val = fb.val.length := by
      have := hn2
      simp only [hfb, ho1l, hn1v, z, Nat.sub_zero] at this
      omega
    have ho2v : out2.val = fa.val ++ fb.val := by
      rw [ho2, ho1, z, hn2v, hn1v, List.drop_zero, List.drop_zero, List.take_of_length_le (le_refl _),
        List.take_of_length_le (le_refl _)]
      exact setSlice_two _ _ _ (by rw [hbl]; omega)
    have ho2l : out2.val.length = (W.view buf).val.length := by
      rw [ho2v, List.length_append, hbl]; omega
    obtain ⟨hview, -⟩ := hback out2 ho2l
    -- The window after the delivery.
    obtain ⟨w, hskip, wsh, wre, wready, wnext, wheld⟩ := skip_refines s.window sh wv.runs count (by
      have hn := wv.next
      have := pos.rcvHigh
      have := pos.base
      unfold nextPos at hn
      have : (s.window.start.val + s.window.ready.val : Nat) < 2 ^ 63 := by
        split at hn <;> omega
      scalar_tac)
    obtain ⟨rest, hrest, hrestv, -⟩ := TableProofs.ok_of_spec (U64.sub_spec (x := s.window.ready)
      (y := count) hcle)
    let t1 : TcpSpec.Tcb := { t with ready := t.ready.drop (min t.deliveryLimit.toNat t.ready.length) }
    have k1 : KeepsRecv t t1 := by constructor <;> rfl
    have wv1 : WindowView w t1 :=
      { shape := wsh, runs := wre, next := by rw [wnext]; exact wv.next,
        ready := by rw [wready, wv.ready, hcount],
        held := by rw [wheld]; exact wv.held }
    have r1 : TcbRel s.tcb t1 := { r with rcvWindow := r.rcvWindow }
    have pos1 : TcpSpec.Positions t1 := positions_of pos rfl rfl rfl rfl rfl rfl rfl rfl
    have m1 : Mid W { s with window := w, services := st } a t1 rel fx :=
      mid_services (mid_recv mid r1 wv1 k1 (SendShape.keepRecv k1 rfl)) st hst
    have hrest1 : rest.val = t1.ready.length := by
      simp only [t1, List.length_drop]; rw [hrestv, hreadyv, ← hcount]
    obtain ⟨window, hwin, hwinv⟩ := receive_window_spec W m1 pos1 above rest t1.ready hrest1
    replace hwinv : window.val = TcpSpec.receiveWindow t1 := hwinv
    -- The positions passed to the application.
    have hrn := r.rcvNext
    unfold rpos at hrn
    have hbase := pos.base
    have hfin : ∃ fin : U64, (if s.tcb.peer_fin then (ok (back out2, 1#u64) : Result (B × U64))
        else ok (back out2, 0#u64)) = ok (back out2, fin) ∧
        fin.val = if t.peerFin then 1 else 0 := by
      rw [← r.peerFin]
      split
      · exact ⟨1#u64, rfl, rfl⟩
      · exact ⟨0#u64, rfl, rfl⟩
    obtain ⟨fin, hfn, hfinv⟩ := hfin
    have hfle : fin.val ≤ 1 := by rw [hfinv]; split <;> omega
    have hready32 : s.window.ready.val < 2 ^ 32 := by omega
    obtain ⟨i3, hi3, hi3v, -⟩ := TableProofs.ok_of_spec (U64.sub_spec (x := s.tcb.rcv_next)
      (y := fin) (by omega))
    obtain ⟨passed, hpassed, hpassedv, -⟩ := TableProofs.ok_of_spec (U64.sub_spec (x := i3)
      (y := rest) (by omega))
    obtain ⟨before, hbefore, hbeforev, -⟩ := TableProofs.ok_of_spec (U64.sub_spec (x := i3)
      (y := s.window.ready) (by omega))
    have hdel := r.delivered
    obtain ⟨i4, hi4, hi4v⟩ := add_ok s.tcb.delivered count (by omega)
    -- The delivered octets.
    have hnew : byte_stream.octets.Octets.new W.asRef (back out2) =
        ok (.Range { bytes := back out2, start := 0#usize, «end» := Slice.len out2 }) := by
      unfold byte_stream.octets.Octets.new piece.Piece.new
      rw [W.viewed (back out2), hview]
      simp only [bind_ok]
    let bytes := t.ready.take (min t.deliveryLimit.toNat t.ready.length)
    have hbytes : bytes.length = count.val := by
      simp only [bytes, List.length_take]; omega
    have hrange :
        range W.view (.Range { bytes := back out2, start := 0#usize, «end» := Slice.len out2 }) =
          ⟨bytes, bytes.length⟩ := by
      simp only [range, octets, OctetsProofs.backing, hview, z, List.drop_zero, Nat.sub_zero,
        Slice.len_val]
      rw [List.take_of_length_le (le_refl _), ho2v, hab, wv.ready, hcount]
      congr 1
      rw [List.length_append, habl, hbytes]
    -- The TCB after the delivery.
    let u : TcpSpec.Tcb :=
      { t with
        ready := t1.ready, delivered := t.delivered + bytes.length,
        rcvWindow := TcpSpec.receiveWindow t1 }
    have ru : TcbRel { s.tcb with rcv_window := window, delivered := i4 } u :=
      { r with rcvWindow := hwinv, delivered := by show i4.val = t.delivered + bytes.length; omega }
    have ku : KeepsRecv t u := by constructor <;> rfl
    have wvu : WindowView w u :=
      { shape := wsh, runs := wre, next := wv1.next, ready := wv1.ready, held := wv1.held }
    have mu : Mid W
        { s with
          tcb := { s.tcb with rcv_window := window, delivered := i4 }, window := w,
          services := st } a u rel fx :=
      mid_services (mid_recv mid ru wvu ku (SendShape.keepRecv ku rfl)) st hst
    -- The spec's result.
    have hspec : TcpSpec.deliver t = (u, [.data ⟨bytes, bytes.length⟩] ++
        urgentFx u.rcvUp u.reportErrors (t.rcvNext - (if t.peerFin then 1 else 0) - t1.ready.length)
          (t.rcvNext - (if t.peerFin then 1 else 0) - t.ready.length) ++
        if TcpSpec.receiveWindow t1 > t.rcvWindow then [TcpSpec.acknowledgment u] else []) := by
      have hne : min t.deliveryLimit.toNat t.ready.length ≠ 0 := by omega
      unfold TcpSpec.deliver
      simp only [hne, ↓reduceIte]
      rfl
    rw [hspec] at room
    simp only [List.length_append, List.length_singleton] at room
    obtain ⟨s1, hs1, ht1, m1'⟩ := tell_mid W mu
      (.Data (.Range { bytes := back out2, start := 0#usize, «end» := Slice.len out2 })) (by omega)
    rw [notice, hrange] at m1'
    have hP : (passed.val : Int) = (t.rcvNext - (if t.peerFin then 1 else 0) - t1.ready.length) +
        2 ^ 32 := by
      rw [hpassedv, hi3v, hfinv, hrest1]; split <;> push_cast <;> omega
    have hB : (before.val : Int) = (t.rcvNext - (if t.peerFin then 1 else 0) - t.ready.length) +
        2 ^ 32 := by
      rw [hbeforev, hi3v, hfinv, hreadyv]; split <;> push_cast <;> omega
    obtain ⟨s2, hs2, ht2, m2⟩ := urgent_mid W m1' passed before _ _ hP hB (fun hne => by
      have := List.length_pos_of_ne_nil hne
      simp only [List.length_append, List.length_singleton]
      omega)
    have hwin' : (window > s.tcb.rcv_window) ↔ TcpSpec.receiveWindow t1 > t.rcvWindow := by
      show s.tcb.rcv_window.val < window.val ↔ _
      rw [hwinv, r.rcvWindow]
    -- Below, each pair the engine takes apart (`let (a, b) ← ...`) is read
    -- through `show`, and the urgent report through `urgent_mid`.
    rw [hspec]
    by_cases hg : window > s.tcb.rcv_window
    · have hg' := hwin'.mp hg
      obtain ⟨s3, hs3, -, m3⟩ := emit_acknowledgment_mid W m2 pos.scale (by
        simp only [hg', ↓reduceIte, List.length_singleton] at room
        simp only [List.length_append, List.length_singleton]
        omega)
      refine ⟨s3, ?_, ?_⟩
      · rw [hbuf, bind_ok]
        show (receive.Window.readable s.window count >>=
          fun (p : Slice U8 × Slice U8) => _) = _
        rw [hrd]; deliver_bind
        show (W.asMut.as_mut buf >>= fun (p : Slice U8 × (Slice U8 → B)) => _) = _
        rw [hmut]; deliver_bind
        show (send.copy_into (W.view buf) 0#usize fa 0#usize (Slice.len fa) >>=
          fun (p : Usize × Slice U8) => _) = _
        rw [hc1]; deliver_bind
        show (send.copy_into out1 n1 fb 0#usize (Slice.len fb) >>=
          fun (p : Usize × Slice U8) => _) = _
        rw [hc2]; deliver_bind
        show (receive.Window.skip s.window count >>= _) = _
        rw [hskip]; deliver_bind; rw [hrest]; deliver_bind; rw [hwin]; deliver_bind
        rw [hfn]; deliver_bind
        show (s.tcb.rcv_next - fin >>= _) = _
        rw [hi3]; deliver_bind; rw [hpassed]; deliver_bind; rw [hbefore]; deliver_bind
        rw [hi4]; deliver_bind; rw [hnew]; deliver_bind; rw [hs1]; deliver_bind
        refine Eq.trans (congrArg (fun z => z >>= _) hs2) ?_
        deliver_bind; rw [ite_eq_left_of_eq_true _ _ (eq_true hg)]
        exact hs3
      · simpa only [hg', ↓reduceIte, List.append_assoc] using m3
    · have hg' : ¬ TcpSpec.receiveWindow t1 > t.rcvWindow := fun x => hg (hwin'.mpr x)
      refine ⟨s2, ?_, ?_⟩
      · rw [hbuf, bind_ok]
        show (receive.Window.readable s.window count >>=
          fun (p : Slice U8 × Slice U8) => _) = _
        rw [hrd]; deliver_bind
        show (W.asMut.as_mut buf >>= fun (p : Slice U8 × (Slice U8 → B)) => _) = _
        rw [hmut]; deliver_bind
        show (send.copy_into (W.view buf) 0#usize fa 0#usize (Slice.len fa) >>=
          fun (p : Usize × Slice U8) => _) = _
        rw [hc1]; deliver_bind
        show (send.copy_into out1 n1 fb 0#usize (Slice.len fb) >>=
          fun (p : Usize × Slice U8) => _) = _
        rw [hc2]; deliver_bind
        show (receive.Window.skip s.window count >>= _) = _
        rw [hskip]; deliver_bind; rw [hrest]; deliver_bind; rw [hwin]; deliver_bind
        rw [hfn]; deliver_bind
        show (s.tcb.rcv_next - fin >>= _) = _
        rw [hi3]; deliver_bind; rw [hpassed]; deliver_bind; rw [hbefore]; deliver_bind
        rw [hi4]; deliver_bind; rw [hnew]; deliver_bind; rw [hs1]; deliver_bind
        refine Eq.trans (congrArg (fun z => z >>= _) hs2) ?_
        deliver_bind; rw [ite_eq_right_of_eq_false _ _ (eq_false hg)]
      · simpa only [hg', ↓reduceIte, List.append_nil, List.append_assoc] using m2

/-! ## `hold_window` -/

/-- RFC 9293 sections 3.8.6.2.2 and 3.10.7.1: the `.holdWindow` command,
Mid -> Mid. The window is recomputed under the new setting; a synchronized
connection whose window grew sends the update. -/
theorem hold_window_mid (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {rel fx : List TcpSpec.Effect} (c : TcpSpec.Choice)
    (mid : Mid W s a t rel fx) (pos : TcpSpec.Positions t)
    (above : ∀ e ∈ t.held, t.rcvNext < e.1) (room : fx.length + 2 ≤ 24) (on : Bool) :
    ∃ s', rules.TcpConnection.hold_window W.asRef W.asMut W.clone W.services s on =
        ok ((TcpSpec.stepCore t c (.holdWindow on)).2.2, s') ∧
      Mid W s' a (TcpSpec.stepCore t c (.holdWindow on)).1 rel
        (fx ++ (TcpSpec.stepCore t c (.holdWindow on)).2.1) := by
  have r := mid.body.tcb
  have wv := mid.body.window
  have hreadyv : s.window.ready.val = t.ready.length := by
    rw [← wv.ready]; simp [readyList]
  let t0 : TcpSpec.Tcb := { t with holdWindow := on }
  have r0 : TcbRel { s.tcb with hold_window := on } t0 := { r with holdWindow := rfl }
  have k0 : Keeps t t0 := by constructor <;> rfl
  have m0 := mid_tcb mid r0 k0 (SendShape.keep k0 rfl)
  obtain ⟨window, hwin, hwinv⟩ := receive_window_spec W m0
    (positions_of pos rfl rfl rfl rfl rfl rfl rfl rfl) above s.window.ready t0.ready hreadyv
  replace hwinv : window.val = TcpSpec.receiveWindow t0 := hwinv
  let u : TcpSpec.Tcb := { t0 with rcvWindow := TcpSpec.receiveWindow t0 }
  have ru : TcbRel { s.tcb with rcv_window := window, hold_window := on } u :=
    { r with holdWindow := rfl, rcvWindow := hwinv }
  have ku : Keeps t u := by constructor <;> rfl
  obtain ⟨s1, hs1, ht1, m1⟩ := tell_mid W (mid_tcb mid ru ku (SendShape.keep ku rfl)) .Ok
    (by omega)
  have hsync : control.synchronized s1.tcb.state = ok (TcpSpec.synchronized t.state) := by
    rw [ht1, synchronized_state]; simp only [r.state]
  have hspec : TcpSpec.stepCore t c (.holdWindow on) = (u, [.ok] ++
      if TcpSpec.synchronized t.state && decide (t.rcvWindow < TcpSpec.receiveWindow t0) then
        [TcpSpec.acknowledgment u] else [], false) := rfl
  have hlt : (s.tcb.rcv_window < window) ↔ t.rcvWindow < TcpSpec.receiveWindow t0 := by
    show s.tcb.rcv_window.val < window.val ↔ _
    rw [hwinv, r.rcvWindow]
  rw [hspec]
  by_cases hg : (TcpSpec.synchronized t.state && decide (t.rcvWindow < TcpSpec.receiveWindow t0))
      = true
  · have hg' : (TcpSpec.synchronized t.state && decide (s.tcb.rcv_window < window)) = true := by
      simpa only [Bool.and_eq_true, decide_eq_true_eq, hlt] using hg
    obtain ⟨s2, hs2, -, m2⟩ := emit_acknowledgment_mid W m1 pos.scale (by simp; omega)
    refine ⟨s2, ?_, ?_⟩
    · unfold rules.TcpConnection.hold_window
      simp only [receive.Window.impl.ready, bind_ok, hwin, hs1, hsync, hg', ↓reduceIte, hs2]
    · simpa only [hg, ↓reduceIte, notice, List.append_assoc] using m2
  · have hg' : (TcpSpec.synchronized t.state && decide (s.tcb.rcv_window < window)) = false := by
      rw [Bool.eq_false_iff]
      intro h
      apply hg
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      exact ⟨h.1, hlt.mp h.2⟩
    refine ⟨s1, ?_, ?_⟩
    · unfold rules.TcpConnection.hold_window
      simp only [receive.Window.impl.ready, bind_ok, hwin, hs1, hsync, hg', Bool.false_eq_true,
        ↓reduceIte]
    · simpa only [hg, Bool.false_eq_true, ↓reduceIte, notice, List.append_nil] using m1

/-- The `.holdWindow` command through `command_core`, in the settings'
shape (`Events/Settings.lean`). -/
theorem hold_window_core (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} (c : TcpSpec.Choice) (mid : Mid W s a t [] []) (pos : TcpSpec.Positions t)
    (above : ∀ e ∈ t.held, t.rcvNext < e.1) (on : Bool) :
    ∃ s', rules.TcpConnection.command_core W.asRef W.asMut W.clone W.services s (.HoldWindow on) =
        ok ((TcpSpec.stepCore t c (.holdWindow on)).2.2, s') ∧
      Mid W s' a (TcpSpec.stepCore t c (.holdWindow on)).1 (TcpSpec.releasedBy t c (.holdWindow on))
        (TcpSpec.stepCore t c (.holdWindow on)).2.1 := by
  obtain ⟨s', hs', m⟩ := hold_window_mid W c mid pos above (by simp) on
  refine ⟨s', ?_, ?_⟩
  · simp only [rules.TcpConnection.command_core]
    exact hs'
  · simpa only [TcpSpec.releasedBy, List.nil_append] using m

#print axioms mid_services
#print axioms setSlice_two
#print axioms urgent_mid
#print axioms deliver_mid
#print axioms hold_window_mid
#print axioms hold_window_core

/-! ## The contracts (`Contracts.lean`, unit T10) -/

/-- RFC 9293 section 3.10.7.4: every held position lies above RCV.NXT
(`Tcb.HeldWf`). -/
theorem held_above {t : TcpSpec.Tcb} (wf : t.Wf) : ∀ e ∈ t.held, t.rcvNext < e.1 := by
  obtain ⟨-, -, ⟨-, -, -, -, hin, -⟩, -⟩ := wf
  exact fun e he => (hin e he).1

theorem receive_window_of :
    ReceiveWindowContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER := by
  intro s a n t fx ready rest mid ins hr _
  exact receive_window_spec W mid ins.1.positions (held_above ins.1.wf) ready rest hr

theorem hold_window_of :
    HoldWindowContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER := by
  intro s a n t on mid ins
  obtain ⟨s', hs', m⟩ := hold_window_mid W a.choice mid ins.1.positions (held_above ins.1.wf)
    (by simp) on
  exact ⟨s', hs', by simpa only [List.nil_append] using m⟩

/-- `DeliverContract`, word for word: the delivered count fits its word
(`Tcb.WordsFit`), and one delivery adds at most the ready octets, below
`2^32`. -/
theorem deliver_of (W : World B S) :
    DeliverContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER := by
  intro s a n t fx mid ins words room
  exact deliver_mid W mid ins.1.positions (held_above ins.1.wf) words.2.2.2.2.2.2.1 room

#print axioms held_above
#print axioms receive_window_of
#print axioms hold_window_of
#print axioms deliver_of

end TcpEngineRefines
