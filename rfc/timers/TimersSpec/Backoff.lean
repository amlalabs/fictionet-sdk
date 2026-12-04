module

public import TimersSpec.TickRate

@[expose] public section

/-!
# Backoff

Retransmission delays that grow with each unanswered try.

* Randomized exponential backoff, the MUST of RFC 2131 section 4.1, and
  DHCP's recommended 4, 8, 16, 32, 64 seconds with one second of jitter.
* The retransmission timeout of RFC 8415 section 15, which RFC 7559 section 2
  requires for IPv6 Router Solicitations.

TCP's RTO (RFC 6298) and QUIC's PTO (RFC 9002) are computed from an RTT
estimate. They live with that estimate in the shared RTT specification, not
here.
-/

namespace TimersSpec

/-! ## Exponential growth up to a level

RFC 2131 section 4.1 and RFC 1123 section 6.1.3.3 ask for exponential backoff
without defining it. The reading used here: every delay is at least an
exponential `a * (num / den)^k` with `num / den > 1`, or has reached a level
`floor` that the backoff climbs to. Jitter, a cap, the growth factor and the
level are the implementation's choice, and a delay may depend on the delays
before it. -/

/-- The delay `x` before retransmission `k` is at least `a * (num / den)^k`,
or at least `floor`. -/
abbrev AboveEnvelope (a num den floor k x : Nat) : Prop :=
  a * num ^ k ≤ den ^ k * x ∨ floor ≤ x

/-- Bernoulli's inequality, `(num / den)^k ≥ 1 + k (num / den - 1)`, without
division. -/
theorem bernoulli_inequality {num den : Nat} (h : den ≤ num) (k : Nat) :
    den ^ k * (den + k * (num - den)) ≤ num ^ k * den := by
  obtain ⟨e, rfl⟩ : ∃ e, num = den + e := ⟨num - den, by omega⟩
  rw [Nat.add_sub_cancel_left]
  induction k with
  | zero => simp
  | succ k ih =>
    have step : (den + e) * (den ^ k * (den + k * e)) ≤ (den + e) * ((den + e) ^ k * den) :=
      Nat.mul_le_mul_left _ ih
    have expand : den ^ (k + 1) * (den + (k + 1) * e) + e * (den ^ k * (k * e)) =
        (den + e) * (den ^ k * (den + k * e)) := by
      rw [Nat.pow_succ]
      grind
    have shift : (den + e) ^ (k + 1) * den = (den + e) * ((den + e) ^ k * den) := by
      rw [Nat.pow_succ, Nat.mul_comm _ (den + e), Nat.mul_assoc]
    omega

/-- The exponential passes any level: from some retransmission on,
`a * (num / den)^k > floor`. -/
theorem envelope_eventually_gt {a num den : Nat} (ha : 0 < a) (hden : 0 < den) (hnum : den < num)
    (floor : Nat) : ∃ K, ∀ k, K ≤ k → den ^ k * floor < a * num ^ k := by
  refine ⟨floor * den + 1, fun k hk => ?_⟩
  have hb := bernoulli_inequality (Nat.le_of_lt hnum) k
  have hp : 0 < den ^ k := Nat.pow_pos hden
  have h1 : den ^ k * k ≤ den ^ k * (den + k * (num - den)) := by
    apply Nat.mul_le_mul_left
    have : k ≤ k * (num - den) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have h2 : num ^ k * den ≤ a * (num ^ k * den) := Nat.le_mul_of_pos_left _ ha
  have h3 : den ^ k * (floor * den) < den ^ k * k := Nat.mul_lt_mul_of_pos_left (by omega) hp
  have h4 : den ^ k * floor * den < a * num ^ k * den := by
    rw [Nat.mul_assoc (den ^ k), Nat.mul_assoc a]
    omega
  exact Nat.lt_of_mul_lt_mul_right h4

/-- From some retransmission on, every delay above the envelope is at least
`floor`. -/
theorem AboveEnvelope.eventually_floor_le {a num den floor : Nat} (ha : 0 < a) (hden : 0 < den)
    (hnum : den < num) : ∃ K, ∀ k x, K ≤ k → AboveEnvelope a num den floor k x → floor ≤ x := by
  obtain ⟨K, hK⟩ := envelope_eventually_gt ha hden hnum floor
  refine ⟨K, fun k x hk hx => ?_⟩
  rcases hx with e | e
  · have : den ^ k * floor < den ^ k * x := Nat.lt_of_lt_of_le (hK k hk) e
    exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left this)
  · exact e

/-! ## Randomized exponential backoff (RFC 2131 section 4.1) -/

/-- A retransmission strategy over draws of type `α`: the delay before
retransmission `k` (counting from 0), given the `k + 1` draws made so far,
the latest first. A delay may depend on every earlier draw, so a strategy can
double its previous randomized delay. The empty list is no retransmission;
its value is never read. -/
abbrev RetransmissionStrategy (α : Type) := List α → Nat

/-- Fictionet's backoff profile chooses a minimum growth factor of three
halves, a saturation level at least twice every initial delay, and an
initial envelope at least half every initial delay. RFC 2131 section 4.1
and RFC 1123 section 6.1.3.3 leave these magnitudes open. These are explicit
implementation choices, not numeric requirements attributed to those RFCs.
They give the exponential a real growth span despite bounded jitter. -/
abbrev GrowthProfileOk (a num den floor first : Nat) : Prop :=
  0 < a ∧ 0 < den ∧ 3 * den ≤ 2 * num ∧
    first ≤ 2 * a ∧ 2 * first ≤ floor ∧ first < floor

/-- RFC 2131 section 4.1: "The client MUST adopt a retransmission strategy
that incorporates a randomized exponential backoff algorithm". The RFC gives
an example, not a definition. This is the reading used here.

* Exponential backoff: there is an exponential `a * (num / den)^k`, with
  the growth and span choices in `GrowthProfileOk`, such that
  each delay is at or above the exponential or at or above `floor`, for
  every sequence of draws. So delays climb from the first delay to `floor`
  at least exponentially, and stay at or above it once the exponential has
  passed it. Below the exponential's reach the delay may jitter freely
  around `floor`, and there may be no cap at all.
* Randomized: some delay depends on the draws.

The profile is a sufficient implementation of the RFC requirement. Other
profiles require their own stated growth and span choices. -/
def RandomizedExponentialBackoff {α : Type} (s : RetransmissionStrategy α) : Prop :=
  (∃ a num den floor, (∀ x, GrowthProfileOk a num den floor (s [x])) ∧
    ∀ x earlier, AboveEnvelope a num den floor earlier.length (s (x :: earlier))) ∧
  ∃ h h', h.length = h'.length ∧ s h ≠ s h'

/-- Under a randomized exponential backoff, from some retransmission on every
delay is longer than every possible first delay. -/
theorem RandomizedExponentialBackoff.outgrows_first {α : Type} {s : RetransmissionStrategy α}
    (hs : RandomizedExponentialBackoff s) :
    ∃ K, ∀ x earlier y, K ≤ earlier.length → s [y] < s (x :: earlier) := by
  classical
  obtain ⟨⟨a, num, den, floor, hprofile, henv⟩, h, h', _, hne⟩ := hs
  have inhabited : Nonempty α := by
    cases h with
    | nil =>
      cases h' with
      | nil => exact False.elim (hne rfl)
      | cons x xs => exact ⟨x⟩
    | cons x xs => exact ⟨x⟩
  obtain ⟨x⟩ := inhabited
  have hp := hprofile x
  obtain ⟨K, hK⟩ := AboveEnvelope.eventually_floor_le (a := a) (num := num) (den := den)
    (floor := floor) hp.1 hp.2.1 (by
    have := hp.2.2.1; omega)
  exact ⟨K, fun x earlier y hk => Nat.lt_of_lt_of_le (hprofile y).2.2.2.2.2
    (hK _ _ hk (henv x earlier))⟩

/-- The declared growth span is observable: every initial delay is at
least doubled by every sufficiently late delay, for every draw history. -/
theorem RandomizedExponentialBackoff.eventually_double_first {α : Type}
    {s : RetransmissionStrategy α} (hs : RandomizedExponentialBackoff s) (y : α) :
    ∃ K, ∀ x earlier, K ≤ earlier.length → 2 * s [y] ≤ s (x :: earlier) := by
  obtain ⟨⟨a, num, den, floor, hp, he⟩, _⟩ := hs
  have p := hp y
  obtain ⟨K, hK⟩ := AboveEnvelope.eventually_floor_le (a := a) (num := num) (den := den)
    (floor := floor) p.1 p.2.1 (by have := p.2.2.1; omega)
  exact ⟨K, fun x earlier hk => Nat.le_trans p.2.2.2.2.1 (hK _ _ hk (he x earlier))⟩

namespace Dhcp

/-- RFC 2131 section 4.1: "For example, in a 10Mb/sec Ethernet
internetwork, the delay before the first retransmission SHOULD be 4
seconds". In milliseconds. -/
def ethernetFirstDelayMs : Nat := 4000

/-- Once sixteen doublings have occurred, any positive millisecond initial
delay is already above the RFC's 64-second ceiling. Avoid constructing an
ever larger power just to discard it under `min`. Zero remains zero. -/
def cappedBase (initial k : Nat) : Nat :=
  if initial = 0 then 0 else min (initial * 2 ^ (min k 16)) 64000

theorem cappedBase_eq (initial k : Nat) :
    cappedBase initial k = min (initial * 2 ^ k) 64000 := by
  by_cases zero : initial = 0
  · simp [cappedBase, zero]
  · by_cases small : k ≤ 16
    · simp [cappedBase, zero, Nat.min_eq_left small]
    · have large : 16 ≤ k := by omega
      have power : 2 ^ 16 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) large
      have scaled : 2 ^ k ≤ initial * 2 ^ k := Nat.le_mul_of_pos_left _ (by omega)
      have floor : 64000 ≤ initial * 2 ^ 16 := by
        have := Nat.le_mul_of_pos_left (2 ^ 16) (show 0 < initial by omega)
        omega
      have ceiling : 64000 ≤ initial * 2 ^ k := by omega
      simp [cappedBase, zero, Nat.min_eq_right large, Nat.min_eq_right floor, Nat.min_eq_right ceiling]

/-- RFC 2131 section 4.1 SHOULD: `initial` milliseconds, randomized by -1 s
to +1 s and doubled up to 64 seconds. The draw is the jitter in whole
milliseconds from 0 to 2000. The RFC permits non-integer randomization. -/
def retransmitDelay (c : TickRate) (initial k : Nat) (w : Fin 2001) : Nat :=
  c.ms (cappedBase initial k - 1000 + w.val)

/-- `retransmitDelay` as a strategy: retransmission `k` uses the latest
draw. -/
def retransmitStrategy (c : TickRate) (initial : Nat) : RetransmissionStrategy (Fin 2001)
  | [] => 0
  | w :: earlier => retransmitDelay c initial earlier.length w

/-- RFC 2131 section 4.4.5: in RENEWING and REBINDING, "the client SHOULD
wait one-half of the remaining time until T2 (in RENEWING state) and
one-half of the remaining lease time (in REBINDING state), down to a minimum
of 60 seconds, before retransmitting the DHCPREQUEST message". `until` is T2
or the lease's end. -/
def renewWait (c : TickRate) (now «until» : Nat) : Nat := max ((«until» - now) / 2) (c.s 60)

/-- RFC 2131 section 4.4.1: "The client SHOULD wait a random time between one
and ten seconds to desynchronize the use of DHCP at startup", before its
first DHCPDISCOVER. -/
abbrev StartupDelayOk (c : TickRate) (delay : Nat) : Prop := c.s 1 ≤ delay ∧ delay ≤ c.s 10

/-- A startup delay for a draw of 0 to 9000 milliseconds: one second plus the
draw. -/
def startupDelay (c : TickRate) (w : Fin 9001) : Nat := c.ms (1000 + w.val)

/-- RFC 2131 section 3.1 step 5: after a DHCPDECLINE, "The client SHOULD wait
a minimum of ten seconds before restarting the configuration process". -/
abbrev DeclineWaitOk (c : TickRate) (wait : Nat) : Prop := c.s 10 ≤ wait

theorem startupDelay_ok (c : TickRate) (w : Fin 9001) : StartupDelayOk c (startupDelay c w) := by
  have := w.isLt
  unfold StartupDelayOk startupDelay TickRate.ms TickRate.s
  constructor
  · rw [Nat.mul_assoc, Nat.one_mul]; exact Nat.mul_le_mul_right _ (by omega)
  · rw [Nat.mul_assoc, show 10 * (1000 * c.ticksPerMs) = 10000 * c.ticksPerMs by omega]
    exact Nat.mul_le_mul_right _ (by omega)

/-- The recommended DHCP schedule satisfies the declared growth profile
for first-delay centers from 3 s to 30.5 s. These bounds give the envelope
and saturation span in `GrowthProfileOk`; they are not RFC bounds on the
internetwork's choice of first delay. -/
theorem retransmitStrategy_randomized (c : TickRate) {initial : Nat} (low : 3000 ≤ initial)
    (high : initial ≤ 30500) : RandomizedExponentialBackoff (retransmitStrategy c initial) := by
  have hp := c.positive
  refine ⟨⟨(initial - 1000) * c.ticksPerMs, 2, 1, 63000 * c.ticksPerMs,
    fun w => ?_, fun w earlier => ?_⟩,
    [⟨0, by decide⟩], [⟨2000, by decide⟩], rfl, fun e => ?_⟩
  · have := w.isLt
    simp only [GrowthProfileOk, retransmitStrategy, retransmitDelay, cappedBase_eq, TickRate.ms, List.length_nil, Nat.pow_zero,
      Nat.mul_one]
    refine ⟨Nat.mul_pos (by omega) hp, by decide, by decide, ?_, ?_, ?_⟩
    · rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    · rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    · exact Nat.mul_lt_mul_of_pos_right (by omega) hp
  · have := w.isLt
    have hk : 1 ≤ 2 ^ earlier.length := Nat.one_le_two_pow
    simp only [AboveEnvelope, retransmitStrategy, retransmitDelay, cappedBase_eq, TickRate.ms, Nat.one_pow,
      Nat.one_mul]
    rw [show (initial - 1000) * c.ticksPerMs * 2 ^ earlier.length =
      (initial * 2 ^ earlier.length - 1000 * 2 ^ earlier.length) * c.ticksPerMs by
        rw [Nat.mul_right_comm, Nat.sub_mul]]
    generalize 2 ^ earlier.length = p at *
    by_cases hc : initial * p ≤ 64000
    · left
      rw [Nat.min_eq_left hc]
      exact Nat.mul_le_mul_right _ (by omega)
    · right
      rw [Nat.min_eq_right (by omega)]
      exact Nat.mul_le_mul_right _ (by omega)
  · simp only [retransmitStrategy, retransmitDelay, cappedBase_eq, TickRate.ms, List.length_nil] at e
    have := Nat.eq_of_mul_eq_mul_right hp e
    omega

end Dhcp


/-! ## The retransmission timeout of RFC 8415 section 15

RFC 7559 section 2: hosts "MUST use the exponential backoff algorithm for
retransmits that is described in Section 14 of [RFC3315]" to retransmit
Router Solicitations. RFC 8415 section 15 now holds that algorithm. -/

/-- RFC 8415 section 15: `j` is `RAND * rt` for a "randomization factor
(RAND), which is a random number chosen with a uniform distribution between
-0.1 and +0.1". -/
abbrev RandOffsetOk (rt : Nat) (j : Int) : Prop := -(rt : Int) ≤ 10 * j ∧ 10 * j ≤ rt

/-- RFC 8415 section 15: "RT = IRT + RAND*IRT" for the first transmission. -/
def RtFirstOk (irt rt : Nat) : Prop := ∃ j, RandOffsetOk irt j ∧ (rt : Int) = irt + j

/-- RFC 8415 section 15: "RT = 2*RTprev + RAND*RTprev"; when MRT is not 0
and "RT > MRT", then "RT = MRT + RAND*MRT". -/
def RtNextOk (mrt prev rt : Nat) : Prop :=
  ∃ j, RandOffsetOk prev j ∧
    (((mrt = 0 ∨ 2 * (prev : Int) + j ≤ mrt) ∧ (rt : Int) = 2 * prev + j) ∨
     (mrt ≠ 0 ∧ (mrt : Int) < 2 * prev + j ∧ ∃ j', RandOffsetOk mrt j' ∧ (rt : Int) = mrt + j'))

/-- RFC 8415 section 15: each RT after the first follows from the one before. -/
def RtChain (mrt : Nat) : List Nat → Prop
  | a :: b :: rest => RtNextOk mrt a b ∧ RtChain mrt (b :: rest)
  | _ => True

/-- RFC 8415 section 15: "Unless MRC is zero, the message exchange fails once
the client has transmitted the message MRC times"; "Unless MRD is zero, the
message exchange fails once MRD seconds have elapsed since the client first
transmitted the message"; with both zero, "the client continues to transmit
the message until it receives a response". -/
def exchangeFails (mrc mrd sent elapsed : Nat) : Bool :=
  (mrc != 0 && decide (mrc ≤ sent)) || (mrd != 0 && decide (mrd ≤ elapsed))

/-- A RAND draw in thousandths, from 0 to 200, standing for -0.1 to +0.1. -/
def randOffset (rt : Nat) (d : Fin 201) : Int :=
  if 100 ≤ d.val then ((rt * (d.val - 100) / 1000 : Nat) : Int)
  else -((rt * (100 - d.val) / 1000 : Nat) : Int)

/-- The first RT for a draw. -/
def rtFirst (irt : Nat) (d : Fin 201) : Nat := (irt + randOffset irt d).toNat

/-- The next RT for two draws: one for the doubling, one for the cap. -/
def rtNext (mrt prev : Nat) (d d' : Fin 201) : Nat :=
  if mrt ≠ 0 ∧ (mrt : Int) < 2 * prev + randOffset prev d then (mrt + randOffset mrt d').toNat
  else (2 * prev + randOffset prev d).toNat

theorem tenth_le (rt x : Nat) (hx : x ≤ 100) : 10 * (rt * x / 1000) ≤ rt := by
  have h1 : rt * x / 1000 ≤ rt * 100 / 1000 := Nat.div_le_div_right (Nat.mul_le_mul_left _ hx)
  have h2 : rt * 100 / 1000 = rt / 10 := by
    rw [show (1000 : Nat) = 10 * 100 from rfl, Nat.mul_div_mul_right _ _ (by decide)]
  have h3 : 10 * (rt / 10) ≤ rt := Nat.mul_div_le rt 10
  omega

theorem randOffset_ok (rt : Nat) (d : Fin 201) : RandOffsetOk rt (randOffset rt d) := by
  have hd := d.isLt
  unfold randOffset RandOffsetOk
  split
  · have := tenth_le rt (d.val - 100) (by omega)
    omega
  · have := tenth_le rt (100 - d.val) (by omega)
    omega

theorem rtFirst_ok (irt : Nat) (d : Fin 201) : RtFirstOk irt (rtFirst irt d) := by
  have h := randOffset_ok irt d
  refine ⟨randOffset irt d, h, ?_⟩
  unfold rtFirst RandOffsetOk at *
  rw [Int.toNat_of_nonneg (by omega)]

theorem rtNext_ok (mrt prev : Nat) (d d' : Fin 201) :
    RtNextOk mrt prev (rtNext mrt prev d d') := by
  have h := randOffset_ok prev d
  have h' := randOffset_ok mrt d'
  refine ⟨randOffset prev d, h, ?_⟩
  unfold rtNext
  split
  · rename_i hc
    refine .inr ⟨hc.1, hc.2, randOffset mrt d', h', ?_⟩
    unfold RandOffsetOk at h'
    rw [Int.toNat_of_nonneg (by omega)]
  · rename_i hc
    refine .inl ⟨?_, ?_⟩
    · by_cases hm : mrt = 0
      · exact .inl hm
      · exact .inr (by omega)
    · unfold RandOffsetOk at h
      rw [Int.toNat_of_nonneg (by omega)]

/-- RFC 8415 section 15 as a strategy: each draw is a pair, the first part
for the doubling and the second for the cap. The first RT is `rtFirst`; each
next one doubles the RT before it with `rtNext`. -/
def rtStrategy (irt mrt : Nat) : RetransmissionStrategy (Fin 201 × Fin 201)
  | [] => 0
  | [x] => rtFirst irt x.1
  | x :: y :: earlier => rtNext mrt (rtStrategy irt mrt (y :: earlier)) x.1 x.2

theorem rtFirst_bounds (irt : Nat) (d : Fin 201) :
    irt - irt / 10 ≤ rtFirst irt d ∧ rtFirst irt d ≤ irt + irt / 10 := by
  have h := randOffset_ok irt d
  unfold rtFirst
  generalize randOffset irt d = j at *
  unfold RandOffsetOk at h
  have key : (((irt : Int) + j).toNat : Int) = irt + j := Int.toNat_of_nonneg (by omega)
  generalize ((irt : Int) + j).toNat = r at *
  omega

/-- Each RT after the first is MRT within ten percent, or at least 1.9 times
the RT before it and at most MRT. -/
theorem rtNext_bounds (mrt prev : Nat) (d d' : Fin 201) :
    (mrt ≠ 0 ∧ mrt - mrt / 10 ≤ rtNext mrt prev d d' ∧ rtNext mrt prev d d' ≤ mrt + mrt / 10) ∨
    (19 * prev ≤ 10 * rtNext mrt prev d d' ∧ (mrt = 0 ∨ rtNext mrt prev d d' ≤ mrt)) := by
  have h := randOffset_ok prev d
  have h' := randOffset_ok mrt d'
  unfold rtNext
  generalize randOffset prev d = j at *
  generalize randOffset mrt d' = j' at *
  unfold RandOffsetOk at h h'
  split
  · rename_i hc
    have key : (((mrt : Int) + j').toNat : Int) = mrt + j' := Int.toNat_of_nonneg (by omega)
    generalize ((mrt : Int) + j').toNat = r at *
    left
    omega
  · rename_i hc
    have key : ((2 * (prev : Int) + j).toNat : Int) = 2 * prev + j := Int.toNat_of_nonneg (by omega)
    generalize (2 * (prev : Int) + j).toNat = r at *
    right
    by_cases hm : mrt = 0
    · omega
    · have : ¬ (mrt : Int) < 2 * prev + j := fun l => hc ⟨hm, l⟩
      omega

theorem rtStrategy_aboveEnvelope (irt mrt : Nat) (hmrt : mrt = 0 ∨ 3 * irt ≤ mrt) :
    ∀ (earlier : List (Fin 201 × Fin 201)) x,
      AboveEnvelope (irt - irt / 10) 19 10 (2 * (irt + irt / 10)) earlier.length
        (rtStrategy irt mrt (x :: earlier))
  | [], x => by
    have := rtFirst_bounds irt x.1
    left
    simp only [rtStrategy, List.length_nil, Nat.pow_zero, Nat.mul_one, Nat.one_mul]
    exact this.1
  | y :: earlier, x => by
    have ih := rtStrategy_aboveEnvelope irt mrt hmrt earlier y
    have hb := rtNext_bounds mrt (rtStrategy irt mrt (y :: earlier)) x.1 x.2
    simp only [rtStrategy, List.length_cons]
    generalize rtStrategy irt mrt (y :: earlier) = p at *
    generalize rtNext mrt p x.1 x.2 = s at *
    unfold AboveEnvelope at *
    rcases hb with ⟨hm, hlo, _⟩ | ⟨hstep, _⟩
    · right
      omega
    · rcases ih with e | e
      · left
        rw [Nat.pow_succ, Nat.pow_succ]
        calc (irt - irt / 10) * (19 ^ earlier.length * 19)
            = (irt - irt / 10) * 19 ^ earlier.length * 19 := by rw [Nat.mul_assoc]
          _ ≤ 10 ^ earlier.length * p * 19 := Nat.mul_le_mul_right _ e
          _ = 10 ^ earlier.length * (19 * p) := by rw [Nat.mul_assoc, Nat.mul_comm p]
          _ ≤ 10 ^ earlier.length * (10 * s) := Nat.mul_le_mul_left _ hstep
          _ = 10 ^ earlier.length * 10 * s := by rw [Nat.mul_assoc]
      · right
        omega

/-- The RFC 8415 section 15 backoff satisfies the declared growth profile
when IRT is at least ten ticks (so RAND moves it) and MRT is zero or at
least three times IRT. These are sufficient bounds for this profile. -/
theorem rtStrategy_randomized {irt mrt : Nat} (hirt : 10 ≤ irt) (hmrt : mrt = 0 ∨ 3 * irt ≤ mrt) :
    RandomizedExponentialBackoff (rtStrategy irt mrt) := by
  have low := rtFirst_bounds irt ⟨0, by decide⟩
  have high := rtFirst_bounds irt ⟨200, by decide⟩
  refine ⟨⟨irt - irt / 10, 19, 10, 2 * (irt + irt / 10),
    fun x => ?_, fun x earlier => rtStrategy_aboveEnvelope irt mrt hmrt earlier x⟩,
    [(⟨0, by decide⟩, ⟨0, by decide⟩)], [(⟨200, by decide⟩, ⟨0, by decide⟩)], rfl, fun e => ?_⟩
  · have := (rtFirst_bounds irt x.1).2
    simp only [GrowthProfileOk, rtStrategy]
    omega
  · simp only [rtStrategy] at e
    have j0 : randOffset irt ⟨0, by decide⟩ = -((irt / 10 : Nat) : Int) := by
      unfold randOffset
      split
      · rename_i h
        exact absurd h (by decide)
      · show -((irt * (100 - 0) / 1000 : Nat) : Int) = _
        rw [show irt * (100 - 0) / 1000 = irt / 10 by omega]
    have j1 : randOffset irt ⟨200, by decide⟩ = ((irt / 10 : Nat) : Int) := by
      unfold randOffset
      split
      · show ((irt * (200 - 100) / 1000 : Nat) : Int) = _
        rw [show irt * (200 - 100) / 1000 = irt / 10 by omega]
      · rename_i h
        exact absurd (by decide) h
    unfold rtFirst at e
    rw [j0, j1] at e
    have k0 : (((irt : Int) + -((irt / 10 : Nat) : Int)).toNat : Int) = irt + -((irt / 10 : Nat) : Int) :=
      Int.toNat_of_nonneg (by omega)
    have k1 : (((irt : Int) + ((irt / 10 : Nat) : Int)).toNat : Int) = irt + ((irt / 10 : Nat) : Int) :=
      Int.toNat_of_nonneg (by omega)
    rw [e] at k0
    omega

end TimersSpec
