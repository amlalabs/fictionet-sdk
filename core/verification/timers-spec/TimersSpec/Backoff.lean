import TimersSpec.TickRate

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

/-! ## Randomized exponential backoff (RFC 2131 section 4.1) -/

/-- `x`, held to `cap` when there is one. -/
def capAt (cap : Option Nat) (x : Nat) : Nat :=
  match cap with
  | none => x
  | some c => min x c

/-- A retransmission strategy: the delay before retransmission `k`
(counting from 0) for each value of a uniform draw from `Fin n`. -/
abbrev RetransmissionStrategy (n : Nat) := Nat → Fin n → Nat

/-- An exponential center `base * (num / den)^k`, held to `cap`. -/
def backoffCenter (base num den : Nat) (cap : Option Nat) (k : Nat) : Nat :=
  capAt cap (base * num ^ k / den ^ k)

/-- The sum of a stage's delays over every draw. Divided by `n`, it is the
mean delay of that stage for a uniform draw. -/
def delaySum {n : Nat} (s : RetransmissionStrategy n) (k : Nat) : Nat :=
  ((List.finRange n).map (s k)).sum

/-- RFC 2131 section 4.1: "The client MUST adopt a retransmission strategy
that incorporates a randomized exponential backoff algorithm". The RFC gives
an example, not a definition. This is the reading used here: each delay is
within `radius` of an exponential center that grows by `num / den > 1` up to
an optional cap; the jitter is smaller than the first center, so every delay
is positive; the mean delay grows whenever the center grows; and every stage
depends on its draw. The growth factor, cap, jitter size and distribution
are the implementation's choice. -/
def RandomizedExponentialBackoff {n : Nat} (s : RetransmissionStrategy n) : Prop :=
  ∃ (base : Nat) (cap : Option Nat) (num den radius : Nat),
    0 < base ∧ (∀ c, cap = some c → base < c) ∧ 0 < den ∧ den < num ∧ radius < base ∧
    (∀ k w, backoffCenter base num den cap k ≤ s k w + radius ∧
      s k w ≤ backoffCenter base num den cap k + radius) ∧
    (∀ k, backoffCenter base num den cap k < backoffCenter base num den cap (k + 1) →
      delaySum s k < delaySum s (k + 1)) ∧
    (∀ k, ∃ a b, s k a ≠ s k b)

theorem sum_map_le_of_le {α : Type} (l : List α) (f g : α → Nat) (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x List.mem_cons_self) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem sum_map_lt_of_lt {α : Type} (l : List α) (f g : α → Nat) (h : ∀ x ∈ l, f x < g x)
    (ne : l ≠ []) : (l.map f).sum < (l.map g).sum := by
  cases l with
  | nil => exact absurd rfl ne
  | cons x xs =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_lt_add_of_lt_of_le (h x List.mem_cons_self)
      (sum_map_le_of_le xs f g (fun y hy => Nat.le_of_lt (h y (List.mem_cons_of_mem _ hy))))

namespace Dhcp

/-- RFC 2131 section 4.1: "For example, in a 10Mb/sec Ethernet
internetwork, the delay before the first retransmission SHOULD be 4
seconds". In milliseconds. -/
def ethernetFirstDelayMs : Nat := 4000

/-- RFC 2131 section 4.1 SHOULD: the delay before the first retransmission is
`initial` milliseconds, "chosen to allow sufficient time for replies from the
server to be delivered based on the characteristics of the internetwork",
"randomized by the value of a uniform random number chosen from the range -1
to +1"; it is "doubled with subsequent retransmissions up to a maximum of 64
seconds". The draw is the jitter in whole milliseconds from 0 to 2000,
standing for -1 s to +1 s; the RFC permits "a non-integer randomization
value". -/
def retransmitDelay (c : TickRate) (initial k : Nat) (w : Fin 2001) : Nat :=
  c.ms (min (initial * 2 ^ k) 64000 - 1000 + w.val)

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

theorem center_eq (c : TickRate) (initial k : Nat) :
    backoffCenter (initial * c.ticksPerMs) 2 1 (some (64000 * c.ticksPerMs)) k =
      min (initial * 2 ^ k) 64000 * c.ticksPerMs := by
  simp only [backoffCenter, capAt, Nat.one_pow, Nat.div_one]
  rw [Nat.mul_right_comm, Nat.mul_min_mul_right]

theorem initial_le_center {initial : Nat} (h : initial < 64000) (k : Nat) :
    initial ≤ min (initial * 2 ^ k) 64000 := by
  have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have : initial ≤ initial * 2 ^ k := Nat.le_mul_of_pos_right _ this
  exact Nat.le_min.mpr ⟨this, Nat.le_of_lt h⟩

/-- The recommended DHCP schedule is a randomized exponential backoff for
any first delay above the one second jitter and below the 64 second cap. -/
theorem retransmitDelay_randomized (c : TickRate) {initial : Nat} (low : 1000 < initial)
    (high : initial < 64000) : RandomizedExponentialBackoff (retransmitDelay c initial) := by
  have hp := c.positive
  refine ⟨initial * c.ticksPerMs, some (64000 * c.ticksPerMs), 2, 1, 1000 * c.ticksPerMs,
    Nat.mul_pos (by omega) hp, ?_, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · intro x hx
    cases hx
    exact Nat.mul_lt_mul_of_pos_right high hp
  · exact Nat.mul_lt_mul_of_pos_right low hp
  · intro k w
    rw [center_eq]
    have hm := initial_le_center high k
    have hw := w.isLt
    simp only [retransmitDelay, TickRate.ms]
    constructor
    · rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
    · rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
  · intro k hk
    rw [center_eq, center_eq] at hk
    have hlt := Nat.lt_of_mul_lt_mul_right hk
    have hm := initial_le_center high k
    refine sum_map_lt_of_lt _ _ _ (fun w _ => ?_)
      (List.ne_nil_of_mem (List.mem_finRange ⟨0, by decide⟩))
    simp only [retransmitDelay, TickRate.ms]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hp
  · intro k
    refine ⟨⟨0, by decide⟩, ⟨2000, by decide⟩, fun h => ?_⟩
    have hm := initial_le_center high k
    simp only [retransmitDelay, TickRate.ms] at h
    have := Nat.eq_of_mul_eq_mul_right hp h
    omega

end Dhcp

/-! ## The retransmission timeout of RFC 8415 section 15

RFC 7559 section 2: hosts "MUST use the exponential backoff algorithm for
retransmits that is described in Section 14 of [RFC3315]", which RFC 8415
section 15 now holds, to retransmit Router Solicitations. -/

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

end TimersSpec
