import TcpEngineSpec.Inner
import TcpEngineSpec.Room

/-!
# The engine's counting words (T0 05:12, rulings 1 and 5 of 07:44)

The spec counts the congestion window, its threshold, the duplicate-ACK
count, the octets counted toward the next window increase, the
limited-transmit counts, the octets delivered and the times the head entry
was sent without limit. The machine holds each in a 64-bit word and stops
taking work when one nears it (`Engine.Spent`), so each is bounded at an
event's start. They are not sequence positions and never cost margin: no
word sits in `Inner` or on its cycle index.

A function that reads or adds to a word once takes `Tcb.WordsFit` (each
word below `2^63`); one that grows a word and then calls another takes
`Tcb.WordsNear` (each below `2^62 + 2^50`), and passes the fact down with a
frame or growth lemma. At a passing `Engine.Spent` test every word is below
`horizon - 2^32` (`Engine.words_of_live`); the limited-transmit allowance is
`Tcb.AllowanceWord`'s, at most 131070.
-/

namespace TcpSpec

set_option autoImplicit false

/-- Each counting word below `bound`: cwnd, ssthresh, the duplicate-ACK
count, bytesAcked, the octets sent by limited transmit and its allowance,
the octets delivered, and the head entry's transmission count. -/
def Tcb.WordsBelow (bound : Nat) (t : Tcb) : Prop :=
  t.congestion.cwnd < bound ∧ t.congestion.ssthresh < bound ∧
    t.congestion.duplicateAcks < bound ∧ t.congestion.bytesAcked < bound ∧
    t.congestion.limitedSent < bound ∧ t.congestion.limitedAllowance < bound ∧
    t.delivered < bound ∧ ∀ x, t.outstanding.head? = some x → x.transmissions < bound

/-- The words at an event's start, and at any point of it before a
function grows one: far enough below `2^63` that one event's growth leaves
them fitting. -/
def Tcb.WordsNear (t : Tcb) : Prop := t.WordsBelow (2 ^ 62 + 2 ^ 50)

/-- The words fit: what a function that reads or adds to one once needs. -/
def Tcb.WordsFit (t : Tcb) : Prop := t.WordsBelow (2 ^ 63)

theorem Tcb.WordsBelow.mono {t : Tcb} {b b' : Nat} (h : t.WordsBelow b) (le : b ≤ b') :
    t.WordsBelow b' := by
  obtain ⟨a, s, d, k, l, w, v, i⟩ := h
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    fun x hx => by have := i x hx; omega⟩

/-- Near is fitting. -/
theorem Tcb.WordsNear.fit {t : Tcb} (h : t.WordsNear) : t.WordsFit :=
  Tcb.WordsBelow.mono h (by norm_num)

/-- A TCB whose words, outstanding queue and delivered count are another's
has its word bounds. -/
theorem Tcb.WordsBelow.congr {t u : Tcb} {b : Nat} (h : t.WordsBelow b)
    (cong : u.congestion = t.congestion) (out : u.outstanding = t.outstanding)
    (delivered : u.delivered = t.delivered) : u.WordsBelow b := by
  unfold Tcb.WordsBelow
  rw [cong, out, delivered]
  exact h

/-- At a passing `Engine.Spent` test every word is below the margin
`horizon - 2^32`: each is tested there, except the limited-transmit
allowance, which `Tcb.AllowanceWord` bounds by 131070. -/
theorem Engine.words_of_live {e : Engine} (live : ¬ e.Spent) (h : e.tcb.Carried) :
    e.tcb.WordsBelow (2 ^ 62 - 2 ^ 34 - 2 ^ 32) := by
  have hz : horizon - 2 ^ 32 = 2 ^ 62 - 2 ^ 34 - 2 ^ 32 := by norm_num [horizon]
  have a := h.sendFacts.allowance.1
  unfold Engine.Spent at live
  rw [hz] at live
  simp only [not_or, not_le] at live
  obtain ⟨-, -, hd, hc, hu, hb, hs, hl, -, hh⟩ := live
  refine ⟨hc, hs, hu, hb, hl, ?_, hd, fun x hx => ?_⟩
  · have : 65535 * min 2 e.tcb.congestion.duplicateAcks ≤ 65535 * 2 :=
      Nat.mul_le_mul_left _ (Nat.min_le_left _ _)
    omega
  · rw [hx] at hh
    simp only [Option.any_some, decide_eq_true_eq, not_le] at hh
    exact hh

/-- `WordsNear` at an event's start. -/
theorem Engine.near_of_live {e : Engine} (live : ¬ e.Spent) (h : e.tcb.Carried) :
    e.tcb.WordsNear :=
  (Engine.words_of_live live h).mono (by norm_num)

/-! ## Growth

One function grows each word by less than `2^42`, or sets it below `2^42`:
an ACK adds at most the flight (below `sendCapacity + 2`, under `2^41`),
a loss sets the threshold to at most equation (4) of RFC 5681 over that
flight, a duplicate adds one, a retransmission one to the head's count.
`t.Grows n u` says `u`'s words are `t`'s grown by at most `n` such steps,
at any bound of at least `2^42`. -/

/-- The six congestion words below `bound`. -/
def Congestion.Below (bound : Nat) (c : Congestion) : Prop :=
  c.cwnd < bound ∧ c.ssthresh < bound ∧ c.duplicateAcks < bound ∧ c.bytesAcked < bound ∧
    c.limitedSent < bound ∧ c.limitedAllowance < bound

/-- `d`'s congestion words are `c`'s grown by less than one step of `2^42`. -/
def Congestion.Grows (c d : Congestion) : Prop :=
  ∀ b, 2 ^ 42 ≤ b → c.Below b → d.Below (b + 2 ^ 42)

/-- `u`'s counting words are `t`'s grown by at most `n` steps of `2^42`. -/
def Tcb.Grows (n : Nat) (t u : Tcb) : Prop :=
  ∀ b, 2 ^ 42 ≤ b → t.WordsBelow b → u.WordsBelow (b + n * 2 ^ 42)

/-- `u`'s head entry was sent at most `k` more times than `t`'s. -/
def Tcb.HeadLe (k : Nat) (t u : Tcb) : Prop :=
  ∀ x, u.outstanding.head? = some x →
    ∃ y, t.outstanding.head? = some y ∧ x.transmissions ≤ y.transmissions + k

theorem Congestion.Grows.refl (c : Congestion) : c.Grows c :=
  fun _ _ h => ⟨by have := h.1; omega, by have := h.2.1; omega, by have := h.2.2.1; omega,
    by have := h.2.2.2.1; omega, by have := h.2.2.2.2.1; omega, by have := h.2.2.2.2.2; omega⟩

theorem Tcb.HeadLe.same {t u : Tcb} (h : u.outstanding = t.outstanding ∨ u.outstanding = []) :
    t.HeadLe 0 u := by
  intro x hx
  rcases h with e | e
  · rw [e] at hx
    exact ⟨x, hx, Nat.le_refl _⟩
  · rw [e] at hx
    simp at hx

theorem Tcb.Grows.trans {m n : Nat} {t u v : Tcb} (h : t.Grows m u) (k : u.Grows n v) :
    t.Grows (m + n) v := by
  intro b hb ht
  have h2 := k (b + m * 2 ^ 42) (le_trans hb (Nat.le_add_right _ _)) (h b hb ht)
  have e : b + m * 2 ^ 42 + n * 2 ^ 42 = b + (m + n) * 2 ^ 42 := by ring
  rw [e] at h2
  exact h2

/-- A step that grows nothing, then one that grows `n`. -/
theorem Tcb.Grows.then {n : Nat} {t u v : Tcb} (h : t.Grows 0 u) (k : u.Grows n v) :
    t.Grows n v := by
  intro b hb ht
  have h1 := h b hb ht
  rw [Nat.zero_mul, Nat.add_zero] at h1
  exact k b hb h1

theorem Tcb.Grows.mono {m n : Nat} {t u : Tcb} (h : t.Grows m u) (le : m ≤ n) : t.Grows n u :=
  fun b hb ht => (h b hb ht).mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _)

/-- A function that leaves every word, the queue's head count and the
delivered count as they were grows nothing. -/
theorem Tcb.Grows.of_same {t u : Tcb} (cong : u.congestion = t.congestion)
    (head : t.HeadLe 0 u) (delivered : u.delivered = t.delivered) : t.Grows 0 u := by
  intro b _ h
  rw [Nat.zero_mul, Nat.add_zero]
  obtain ⟨c1, c2, c3, c4, c5, c6, d, hh⟩ := h
  refine ⟨by rw [cong]; exact c1, by rw [cong]; exact c2, by rw [cong]; exact c3,
    by rw [cong]; exact c4, by rw [cong]; exact c5, by rw [cong]; exact c6,
    by rw [delivered]; exact d, fun x hx => ?_⟩
  obtain ⟨y, hy, le⟩ := head x hx
  have := hh y hy
  omega

/-- A few steps from `WordsNear` leave the words fitting. -/
theorem Tcb.Grows.fit {t u : Tcb} {n : Nat} (g : t.Grows n u) (few : n ≤ 4096)
    (near : t.WordsNear) : u.WordsFit := by
  have h := g (2 ^ 62 + 2 ^ 50) (by norm_num) near
  have m : n * 2 ^ 42 ≤ 4096 * 2 ^ 42 := Nat.mul_le_mul_right _ few
  exact h.mono (by omega)

/-- A function that grows no word keeps `WordsNear`. -/
theorem Tcb.Grows.near {t u : Tcb} (g : t.Grows 0 u) (h : t.WordsNear) : u.WordsNear := by
  have := g (2 ^ 62 + 2 ^ 50) (by norm_num) h
  rwa [Nat.zero_mul, Nat.add_zero] at this

/-- A function that grows no word keeps `WordsFit`. -/
theorem Tcb.Grows.keepFit {t u : Tcb} (g : t.Grows 0 u) (h : t.WordsFit) : u.WordsFit := by
  have := g (2 ^ 63) (by norm_num) h
  rwa [Nat.zero_mul, Nat.add_zero] at this

/-- One step: the congestion words grow by less than `2^42`, the head's
count by at most one, the delivered count not at all. -/
theorem Tcb.Grows.of_parts {t u : Tcb} (cong : t.congestion.Grows u.congestion)
    (head : t.HeadLe 1 u) (delivered : u.delivered = t.delivered) : t.Grows 1 u := by
  intro b hb h
  rw [Nat.one_mul]
  obtain ⟨c1, c2, c3, c4, c5, c6, d, hh⟩ := h
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := cong b hb ⟨c1, c2, c3, c4, c5, c6⟩
  refine ⟨e1, e2, e3, e4, e5, e6, by rw [delivered]; omega, fun x hx => ?_⟩
  obtain ⟨y, hy, le⟩ := head x hx
  have := hh y hy
  omega

/-- `pick` never exceeds its high bound. -/
theorem pick_le (ch : Option Nat) (lo hi : Nat) : pick ch lo hi ≤ hi := by
  unfold pick
  split
  · exact Nat.le_refl _
  · exact Nat.min_le_left _ _

/-- RFC 5681 section 3.2: an ACK of new data grows each word by at most the
octets it acknowledges or one MSS. -/
theorem newAck_grows (c : Congestion) (ch : Choice) (bc : Bool) (bytes : Nat)
    (fresh : bytes < 2 ^ 41) (mss : c.mss ≤ 65535) : c.Grows (newAck c ch bc bytes) := by
  intro b hb h
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := h
  have p1 := pick_le ch.growth 0 (min bytes c.mss)
  have p1' := Nat.min_le_right bytes c.mss
  have p2 := pick_le ch.growth 0 c.mss
  unfold newAck
  generalize c.mss * c.mss / c.cwnd = q
  have p3 := Nat.min_le_left c.mss (max 1 q)
  split_ifs <;> simp only [Congestion.Below] <;> omega

/-- RFC 5681 section 3.2: a duplicate ACK adds one to the count and at most
an MSS to cwnd and the allowance, or sets the threshold to equation (4)
over the flight and cwnd to it plus three MSS. -/
theorem duplicateAck_grows (c : Congestion) (ch : Choice) (flight : Nat) (allow : Bool)
    (small : flight < 2 ^ 41) (mss : c.mss ≤ 65535) :
    c.Grows (duplicateAck c ch flight allow) := by
  intro b hb h
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := h
  have q : lossThreshold (flight - c.limitedSent) c.mss < 2 ^ 41 := by
    unfold lossThreshold
    omega
  have q2 : chosenThreshold ch (flight - c.limitedSent) c.mss < 2 ^ 41 :=
    Nat.lt_of_le_of_lt (pick_le _ _ _) q
  unfold duplicateAck
  dsimp only
  split_ifs <;> simp only [Congestion.Below] <;> omega

/-- RFC 3168 section 6.1.2: the ECN reaction halves cwnd at most, and sets
the threshold to half the flight or two MSS. -/
theorem reactEcn_grows (before after : Tcb) (p : Segment)
    (small : (before.sndNext - before.sndUna).toNat < 2 ^ 41)
    (mss : after.congestion.mss ≤ 65535) :
    after.congestion.Grows (reactEcn before after p).congestion := by
  intro b hb h
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := h
  unfold reactEcn
  split
  · exact Congestion.Grows.refl _ b hb ⟨c1, c2, c3, c4, c5, c6⟩
  split
  · simp only [Congestion.Below]
    have := Nat.min_le_right before.congestion.cwnd after.congestion.cwnd
    omega
  · simp only [Congestion.Below]
    have := Nat.min_le_right before.congestion.cwnd after.congestion.cwnd
    omega

theorem takeSample_delivered (t : Tcb) (ack : Int) : (takeSample t ack).delivered = t.delivered := by
  unfold takeSample
  dsimp only
  repeat' (first | rfl | split)

theorem takeTimestampSample_delivered (t : Tcb) (p : Segment) (ack : Int) :
    (takeTimestampSample t p ack).delivered = t.delivered := by
  unfold takeTimestampSample
  repeat' (first | exact takeSample_delivered t ack | rfl | split)

/-- Counts never rise from the head of a queue that `Tcb.SentOrder`
orders back: a filtered queue's head was sent at most as often. -/
theorem head_filter_le (l : List Sent) (q : Sent → Bool)
    (order : l.Pairwise (fun a b => b.transmissions ≤ a.transmissions)) :
    ∀ x, (l.filter q).head? = some x →
      ∃ y, l.head? = some y ∧ x.transmissions ≤ y.transmissions := by
  intro x hx
  have mem : x ∈ l := List.mem_of_mem_filter (List.mem_of_mem_head? (Option.mem_def.mpr hx))
  cases l with
  | nil => simp at mem
  | cons y rest =>
    refine ⟨y, rfl, ?_⟩
    rcases List.mem_cons.mp mem with e | e
    · rw [e]
    · exact (List.pairwise_cons.mp order).1 x e

/-- RFC 9293 section 3.10.7.4, fifth step: `ackAdvance` grows the
congestion words by one ACK's worth and never raises the head's count. -/
theorem ackAdvance_grows (t : Tcb) (c : Choice) (p : Segment) (ack : Int)
    (small : (t.sndNext - t.sndUna).toNat < 2 ^ 41) (mss : t.congestion.mss ≤ 65535)
    (order : t.outstanding.Pairwise (fun a b => b.transmissions ≤ a.transmissions)) :
    t.Grows 1 (ackAdvance t c p ack) := by
  have cong : t.congestion.Grows (ackAdvance t c p ack).congestion := by
    unfold ackAdvance
    dsimp only
    split_ifs with h1 h2
    · apply newAck_grows _ _ _ _ _ mss
      unfold ackedText
      have := min_le_left ack (t.finSeq.getD ack)
      have := le_max_left t.sndUna (t.iss + 1)
      omega
    · exact duplicateAck_grows _ _ _ _ small mss
    · exact Congestion.Grows.refl _
  refine Tcb.Grows.of_parts cong ?_ ?_
  · intro x hx
    unfold ackAdvance at hx
    dsimp only at hx
    split_ifs at hx <;> first
      | exact ⟨x, hx, by omega⟩
      | (rw [List.head?_map] at hx
         obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hx
         obtain ⟨y, hy, le⟩ := head_filter_le _ _ order z hz
         exact ⟨y, hy, by simp only [Sent.after]; omega⟩)
  · unfold ackAdvance
    dsimp only
    split_ifs <;> first | exact takeTimestampSample_delivered t p ack | rfl

/-- `reactEcn` grows the congestion words of the TCB it reacts on by one
step and keeps its queue and delivered count. -/
theorem reactEcn_tcb_grows (before after : Tcb) (p : Segment)
    (small : (before.sndNext - before.sndUna).toNat < 2 ^ 41)
    (mss : after.congestion.mss ≤ 65535) : after.Grows 1 (reactEcn before after p) := by
  refine Tcb.Grows.of_parts (reactEcn_grows before after p small mss) ?_ ?_
  · have e : (reactEcn before after p).outstanding = after.outstanding := by
      unfold reactEcn; split
      · rfl
      split <;> rfl
    intro x hx
    rw [e] at hx
    exact ⟨x, hx, by omega⟩
  · unfold reactEcn; split
    · rfl
    split <;> rfl

/-- The window update grows no word. -/
theorem ackWindow_grows (t : Tcb) (p : Segment) (ack : Int) (u : Tcb) :
    u.Grows 0 (ackWindow t p ack u) := by
  unfold ackWindow
  split
  · exact Tcb.Grows.of_same rfl (Tcb.HeadLe.same (Or.inl rfl)) rfl
  · exact Tcb.Grows.of_same rfl (Tcb.HeadLe.same (Or.inl rfl)) rfl

/-- The FIN's acknowledgment grows no word. -/
theorem ackFin_grows (t : Tcb) (ack : Int) (u : Tcb) : u.Grows 0 (ackFin t ack u) := by
  unfold ackFin
  split
  · split
    · exact Tcb.Grows.of_same rfl (Tcb.HeadLe.same (Or.inl rfl)) rfl
    · exact Tcb.Grows.of_same rfl (Tcb.HeadLe.same (Or.inl rfl)) rfl
    · exact Tcb.Grows.of_same rfl (Tcb.HeadLe.same (Or.inr rfl)) rfl
    · exact Tcb.Grows.of_same rfl (Tcb.HeadLe.same (Or.inl rfl)) rfl
  · exact Tcb.Grows.of_same rfl (Tcb.HeadLe.same (Or.inl rfl)) rfl

/-- RFC 9293 section 3.8.6: a retransmission adds one to the head's count. -/
theorem retransmitHead_grows (t : Tcb) : t.Grows 1 (retransmitHead t).1 := by
  refine Tcb.Grows.of_parts ?_ ?_ ?_
  · have e : (retransmitHead t).1.congestion = t.congestion := by
      unfold retransmitHead
      dsimp only
      repeat' (first | rfl | split)
    rw [e]; exact Congestion.Grows.refl _
  · intro x hx
    unfold retransmitHead at hx
    split at hx
    · exact ⟨x, hx, by omega⟩
    · rename_i s rest hs
      dsimp only at hx
      split_ifs at hx <;> first
        | exact ⟨x, hx, by omega⟩
        | (have e := Option.some.inj hx
           subst e
           exact ⟨s, by rw [hs]; rfl, Nat.le_refl _⟩)
  · unfold retransmitHead
    dsimp only
    repeat' (first | rfl | split)

/-- RFC 6298 rule 5.7 and RFC 5681 section 3.1: the end of the handshake
sets cwnd to at most one MSS, below `2^42`. -/
theorem finishHandshake_grows (t : Tcb) (c : Choice) (mss : t.congestion.mss ≤ 65535) :
    t.Grows 0 (finishHandshake t c) := by
  intro b hb h
  rw [Nat.zero_mul, Nat.add_zero]
  unfold finishHandshake
  split
  · obtain ⟨c1, c2, c3, c4, c5, c6, d, hh⟩ := h
    have := pick_le c.oneSegment 1 t.congestion.mss
    exact ⟨by dsimp only; omega, c2, c3, c4, c5, c6, d, hh⟩
  · exact h

/-- The handshake's end grows no word. -/
theorem ackStart_grows (t : Tcb) (c : Choice) (ack : Int) (mss : t.congestion.mss ≤ 65535) :
    t.Grows 0 (ackStart t c ack) := by
  have g0 : t.Grows 0 (if t.state = .synReceived then
      { t with state := if t.closeQueued then .finWaitOne else .established } else t) := by
    split
    · exact Tcb.Grows.of_same rfl (Tcb.HeadLe.same (Or.inl rfl)) rfl
    · exact Tcb.Grows.of_same rfl (Tcb.HeadLe.same (Or.inl rfl)) rfl
  have m0 : (if t.state = .synReceived then
      { t with state := if t.closeQueued then .finWaitOne else .established } else t).congestion.mss
      ≤ 65535 := by
    split
    · exact mss
    · exact mss
  have g1 := g0.then (finishHandshake_grows _ c m0)
  unfold ackStart
  dsimp only
  split
  · exact g1
  · exact g0

/-- RFC 7323 section 4.3: `updateRecent` touches only the timestamps. -/
theorem updateRecent_words (t : Tcb) (p : Segment) :
    (updateRecent t p).congestion = t.congestion ∧ (updateRecent t p).outstanding = t.outstanding ∧
      (updateRecent t p).delivered = t.delivered := by
  unfold updateRecent
  split
  · split_ifs <;> exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

/-- RFC 5681 section 3.1: the initial window is at most four MSS. -/
theorem initialWindow_le (mss : Nat) : initialWindow mss ≤ 4 * mss := by
  unfold initialWindow
  split_ifs <;> omega

/-- RFC 9293 section 3.10.7.2 and RFC 5681 section 3.1: the peer's SYN sets
cwnd to the initial window, at most four 16-bit MSS. -/
theorem negotiate_grows (t : Tcb) (c : Choice) (p : Segment) : t.Grows 0 (negotiate t c p) := by
  intro b hb h
  rw [Nat.zero_mul, Nat.add_zero]
  obtain ⟨c1, c2, c3, c4, c5, c6, d, hh⟩ := h
  have m := effectiveMss_word p.mss t.ipv6 t.pathMtu t.ipOptionBytes
    (if t.timestampsEnabled && p.timestamps.isSome then 12 else 0) (segment_mss_word p)
  have i := initialWindow_le (effectiveMss p.mss t.ipv6 t.pathMtu t.ipOptionBytes
    (if t.timestampsEnabled && p.timestamps.isSome then 12 else 0))
  have k := pick_le c.initialWindow 1 (initialWindow (effectiveMss p.mss t.ipv6 t.pathMtu
    t.ipOptionBytes (if t.timestampsEnabled && p.timestamps.isSome then 12 else 0)))
  exact ⟨by unfold negotiate; dsimp only; omega, c2, c3, c4, c5, c6, d, hh⟩

/-- The idle restart only lowers cwnd. -/
theorem restarted_grows (t : Tcb) (c : Choice) : t.Grows 0 (restarted t c) := by
  intro b _ h
  rw [Nat.zero_mul, Nat.add_zero]
  obtain ⟨c1, c2, c3, c4, c5, c6, d, hh⟩ := h
  have le : (restarted t c).congestion.cwnd ≤ t.congestion.cwnd := by
    unfold restarted idleRestart
    dsimp only
    split
    · dsimp only
      have := pick_le c.restartWindow 1 (min t.congestion.initial t.congestion.cwnd)
      have := Nat.min_le_right t.congestion.initial t.congestion.cwnd
      omega
    · exact Nat.le_refl _
  have keep : ∀ f : Congestion → Nat, (∀ x, f { t.congestion with cwnd := x } = f t.congestion) →
      f (restarted t c).congestion = f t.congestion := by
    intro f hf
    unfold restarted idleRestart
    dsimp only
    split
    · exact hf _
    · rfl
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, d, hh⟩
  · rw [keep Congestion.ssthresh (fun _ => rfl)]; exact c2
  · rw [keep Congestion.duplicateAcks (fun _ => rfl)]; exact c3
  · rw [keep Congestion.bytesAcked (fun _ => rfl)]; exact c4
  · rw [keep Congestion.limitedSent (fun _ => rfl)]; exact c5
  · rw [keep Congestion.limitedAllowance (fun _ => rfl)]; exact c6

/-- RFC 1191 and RFC 8201: a new path MTU only lowers cwnd. -/
theorem updatePath_grows (t : Tcb) (mtu : Nat) : t.Grows 0 (updatePath t mtu) := by
  intro b hb h
  rw [Nat.zero_mul, Nat.add_zero]
  obtain ⟨c1, c2, c3, c4, c5, c6, d, hh⟩ := h
  refine ⟨?_, c2, c3, c4, c5, c6, d, hh⟩
  unfold updatePath
  dsimp only
  generalize effectiveMss t.peerMss t.ipv6 mtu t.ipOptionBytes
    (if t.timestampsActive then 12 else 0) = m
  split
  · rename_i lt
    have le : t.congestion.cwnd * m / max 1 t.congestion.mss ≤ t.congestion.cwnd := by
      apply Nat.div_le_of_le_mul
      have : m ≤ max 1 t.congestion.mss := by omega
      calc t.congestion.cwnd * m ≤ t.congestion.cwnd * max 1 t.congestion.mss :=
            Nat.mul_le_mul_left _ this
        _ = max 1 t.congestion.mss * t.congestion.cwnd := Nat.mul_comm _ _
    generalize t.congestion.cwnd * m / max 1 t.congestion.mss = q at le
    omega
  · exact c1

#print axioms Tcb.WordsBelow.mono
#print axioms Tcb.WordsNear.fit
#print axioms Tcb.WordsBelow.congr
#print axioms Engine.words_of_live
#print axioms Engine.near_of_live
#print axioms Tcb.Grows.trans
#print axioms Tcb.Grows.of_parts
#print axioms newAck_grows
#print axioms duplicateAck_grows
#print axioms reactEcn_grows
#print axioms ackAdvance_grows
#print axioms reactEcn_tcb_grows
#print axioms ackWindow_grows
#print axioms ackFin_grows
#print axioms retransmitHead_grows
#print axioms restarted_grows
#print axioms updatePath_grows

end TcpSpec
