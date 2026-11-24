import DhcpEngineServerReplyMsg

section

/-! # Lease times on the wire (RFC 2131 section 4.4.5, RFC 2132 section 9.2)

`durBytes`: the four octets `duration_octets` writes for a duration;
`dur_decode`: a duration below the 0xffffffff that means infinity
(`Wire`) reads back as itself. `times_ok_spec`: `receive::times_ok` is
`timesB`, and `times_iff`: `timesB` is `ServerTimesMust` of a message
whose lease time and timers are those durations. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerDraft DhcpServerReplyMsg

namespace DhcpServerTimes

/-- A duration the wire carries as itself: seconds below 0xffffffff. -/
def Wire : Duration → Prop
  | .Seconds n => n.val < 4294967295
  | .Infinity => True

/-- The octets of a duration, big-endian, 0xffffffff for infinity. -/
def durBytes : Duration → Dhcp.Bytes
  | .Seconds n => DhcpHostDefaults.wordBytes (ip n)
  | .Infinity => [255, 255, 255, 255]

/-- `duration_octets`: the octets of `d`. -/
theorem duration_octets_spec (d : Duration) :
    ∃ a, server.reply.duration_octets d = ok a ∧ octs a.val = durBytes d := by
  cases d with
  | Seconds n =>
    obtain ⟨w, hw, hwv⟩ := word_octets_spec n
    exact ⟨w, hw, hwv⟩
  | Infinity => exact ⟨_, rfl, rfl⟩

theorem durBytes_length (d : Duration) : (durBytes d).length = 4 := by
  cases d <;> rfl

/-- A duration the wire carries as itself reads back as itself. -/
theorem dur_decode (d : Duration) (hw : Wire d) :
    Dhcp.Kind.duration.decode (durBytes d) = some (.duration (durOf d)) := by
  cases d with
  | Infinity => decide
  | Seconds n =>
    have hw' : n.val < 4294967295 := hw
    have hne : ip n ≠ 0xFFFFFFFF := by
      intro h
      have := congrArg UInt32.toNat h
      rw [ip_toNat] at this
      simp at this
      omega
    simp only [Dhcp.Kind.decode, durBytes, DhcpHostDefaults.wordBytes, List.length_cons,
      List.length_nil, Dhcp.Kind.lengthOk, Nat.reduceAdd, beq_self_eq_true, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    rw [← DhcpHostDefaults.wordBytes.eq_1, word32_wordBytes]
    simp only [Dhcp.Duration.ofWord, hne, ↓reduceIte, durOf, ip_toNat]

/-- A lease or timer option holding `durBytes d` reads as `d`. -/
theorem durOpt_of (mm : Dhcp.Message) (c : UInt8) (d : Duration)
    (hk : Dhcp.kindOf c = some .duration) (h : mm.opts c = some (durBytes d)) (hw : Wire d) :
    mm.durationOpt c = some (durOf d) := by
  simp [Dhcp.Message.durationOpt, Dhcp.Message.value, h, hk, dur_decode d hw]

theorem durOpt_none (mm : Dhcp.Message) (c : UInt8) (h : mm.opts c = none) :
    mm.durationOpt c = none := by
  simp [Dhcp.Message.durationOpt, Dhcp.Message.value, h]

/-! ## `times_ok` -/

/-- A duration in eighths of a second, `none` for infinity. -/
def eighthsOf : Duration → Option Nat
  | .Seconds n => some (8 * n.val)
  | .Infinity => none

/-- `durBefore` on eighths. -/
def beforeN : Option Nat → Option Nat → Bool
  | none, _ => false
  | some _, none => true
  | some x, some y => decide (x < y)

/-- `ServerTimesMust` of lease `lease` and timers `t1`, `t2`, in eighths. -/
def timesB (lease : Duration) (t1 t2 : Option Duration) : Bool :=
  let l := eighthsOf lease
  let e1 := match t1 with
    | some d => eighthsOf d
    | none => l.map (· / 2)
  let e2 := match t2 with
    | some d => eighthsOf d
    | none => l.map (fun x => x / 8 * 7)
  (beforeN e1 e2 && beforeN e2 l) || (l.isNone && e1.isNone && e2.isNone)

theorem eighths_seconds (n : U32) :
    ∃ e, server.receive.eighths (.Seconds n) = ok (some e) ∧ e.val = 8 * n.val := by
  unfold server.receive.eighths
  have hn := DhcpEngineValues.u32_lt n
  simp only [lift, bind_ok]
  obtain ⟨e, he, hev⟩ := Library.ok_of_spec
    (U64.mul_spec (x := 8#u64) (y := UScalar.cast .U64 n)
      (by simp only [UScalar.cast_val_eq, UScalarTy.numBits]; scalar_tac))
  rw [he, bind_ok]
  refine ⟨e, rfl, ?_⟩
  rw [hev]
  simp only [UScalar.cast_val_eq, UScalarTy.numBits]
  have : n.val % 2 ^ 64 = n.val := Nat.mod_eq_of_lt (by omega)
  rw [this]; rfl

theorem eighths_infinity : server.receive.eighths .Infinity = ok none := rfl

theorem before_spec (a b : Option U64) :
    server.receive.before a b = ok (beforeN (a.map UScalar.val) (b.map UScalar.val)) := by
  cases a with
  | none => rfl
  | some x =>
    cases b with
    | none => rfl
    | some y =>
      simp only [server.receive.before, Option.map_some, beforeN, Result.ok.injEq]
      rfl

theorem half_spec (x : U64) : ∃ q, x / 2#u64 = ok q ∧ q.val = x.val / 2 :=
  Library.ok_of_spec (U64.div_spec x (y := 2#u64) (by simp))

theorem seven_spec (x : U64) (hx : x.val ≤ 8 * 4294967295) :
    ∃ i q, x / 8#u64 = ok i ∧ i * 7#u64 = ok q ∧ q.val = x.val / 8 * 7 := by
  obtain ⟨i, hi, hiv⟩ := Library.ok_of_spec (U64.div_spec x (y := 8#u64) (by simp))
  obtain ⟨q, hq, hqv⟩ := Library.ok_of_spec (U64.mul_spec (x := i) (y := 7#u64) (by scalar_tac))
  refine ⟨i, q, hi, hq, ?_⟩
  rw [hqv, hiv]
  rfl

/-- A timer in eighths. -/
theorem timer_eighths (d : Duration) :
    ∃ e : Option U64, server.receive.eighths d = ok e ∧ e.map UScalar.val = eighthsOf d := by
  cases d with
  | Infinity => exact ⟨none, rfl, rfl⟩
  | Seconds n =>
    obtain ⟨e, he, hev⟩ := eighths_seconds n
    exact ⟨some e, he, by simp [eighthsOf, hev]⟩

/-- A pair a computation returns, taken apart. -/
theorem bind_pair {α β γ : Type} (x : Result (α × β)) (a : α) (b : β) (f : α → β → Result γ)
    (hx : x = ok (a, b)) : (do let (u, v) ← x; f u v) = f a b := by
  rw [hx, bind_ok]
  rfl

theorem ite_ok (p : Prop) [Decidable p] :
    (if p then ok true else ok false : Result Bool) = ok (decide p) := by
  by_cases h : p <;> simp [h]

/-- `times_ok` is `timesB`. -/
theorem times_ok_spec (lease : Duration) (t1 t2 : Option Duration) :
    server.receive.times_ok lease t1 t2 = ok (timesB lease t1 t2) := by
  unfold server.receive.times_ok
  cases lease with
  | Infinity =>
    rw [eighths_infinity, bind_ok]
    rcases t1 with _ | d1 <;> rcases t2 with _ | d2
    · rw [bind_pair _ none none _ (by simp only [bind_ok])]
      rw [bind_pair _ none none _ (by simp only [bind_ok])]
      simp only [before_spec, bind_ok]
      simp [timesB, eighthsOf, beforeN]
    · obtain ⟨e2, he2, he2v⟩ := timer_eighths d2
      rw [bind_pair _ none none _ (by simp only [bind_ok])]
      rw [bind_pair _ none e2 _ (by simp only [he2, bind_ok])]
      simp only [before_spec, bind_ok]
      simp only [timesB]
      rw [← he2v]
      rcases e2 with _ | x2 <;> simp [eighthsOf, beforeN]
    · obtain ⟨e1, he1, he1v⟩ := timer_eighths d1
      rw [bind_pair _ none e1 _ (by simp only [he1, bind_ok])]
      rw [bind_pair _ none none _ (by simp only [bind_ok])]
      simp only [before_spec, bind_ok]
      simp only [timesB]
      rw [← he1v]
      rcases e1 with _ | x1 <;> simp [eighthsOf, beforeN]
    · obtain ⟨e1, he1, he1v⟩ := timer_eighths d1
      obtain ⟨e2, he2, he2v⟩ := timer_eighths d2
      rw [bind_pair _ none e1 _ (by simp only [he1, bind_ok])]
      rw [bind_pair _ none e2 _ (by simp only [he2, bind_ok])]
      simp only [before_spec, bind_ok]
      simp only [timesB]
      rw [← he1v, ← he2v]
      rcases e1 with _ | x1 <;> rcases e2 with _ | x2 <;> simp [ite_ok, eighthsOf, beforeN]
  | Seconds n =>
    obtain ⟨l, hl, hlv⟩ := eighths_seconds n
    have hn := DhcpEngineValues.u32_lt n
    have hlb : l.val ≤ 8 * 4294967295 := by omega
    rw [hl, bind_ok]
    obtain ⟨q, hq, hqv⟩ := half_spec l
    obtain ⟨i, s, hi, hs, hsv⟩ := seven_spec l hlb
    rcases t1 with _ | d1 <;> rcases t2 with _ | d2
    · rw [bind_pair _ (some l) (some q) _ (by simp only [hq, bind_ok])]
      rw [bind_pair _ (some l) (some s) _ (by simp only [hi, hs, bind_ok])]
      simp only [before_spec, bind_ok]
      simp only [timesB]
      simp [ite_ok, eighthsOf, beforeN, Option.map_some, hqv, hsv, hlv]
    · obtain ⟨e2, he2, he2v⟩ := timer_eighths d2
      rw [bind_pair _ (some l) (some q) _ (by simp only [hq, bind_ok])]
      rw [bind_pair _ (some l) e2 _ (by simp only [he2, bind_ok])]
      simp only [before_spec, bind_ok]
      simp only [timesB]
      rw [← he2v]
      rcases e2 with _ | x2 <;> simp [ite_ok, eighthsOf, beforeN, Option.map_some, hqv, hlv]
    · obtain ⟨e1, he1, he1v⟩ := timer_eighths d1
      rw [bind_pair _ (some l) e1 _ (by simp only [he1, bind_ok])]
      rw [bind_pair _ (some l) (some s) _ (by simp only [hi, hs, bind_ok])]
      simp only [before_spec, bind_ok]
      simp only [timesB]
      rw [← he1v]
      rcases e1 with _ | x1 <;> simp [ite_ok, eighthsOf, beforeN, Option.map_some, hsv, hlv]
    · obtain ⟨e1, he1, he1v⟩ := timer_eighths d1
      obtain ⟨e2, he2, he2v⟩ := timer_eighths d2
      rw [bind_pair _ (some l) e1 _ (by simp only [he1, bind_ok])]
      rw [bind_pair _ (some l) e2 _ (by simp only [he2, bind_ok])]
      simp only [before_spec, bind_ok]
      simp only [timesB]
      rw [← he1v, ← he2v]
      rcases e1 with _ | x1 <;> rcases e2 with _ | x2 <;> simp [ite_ok, eighthsOf, beforeN, Option.map_some, hlv]

/-- Carrying neither timer meets `ServerTimesMust`, for a lease of at least a
second. -/
theorem neither_ok (lease : Duration) (h : lease ≠ .Seconds 0#u32) :
    timesB lease none none = true := by
  cases lease with
  | Infinity => rfl
  | Seconds n =>
    have hn : n.val ≠ 0 := by
      intro h0
      apply h
      congr 1
      apply UScalar.eq_of_val_eq
      rw [h0]; rfl
    simp only [timesB, eighthsOf, Option.map_some, beforeN, Option.isNone_some, Bool.false_and,
      Bool.or_false, Bool.and_eq_true, decide_eq_true_eq]
    constructor <;> omega

/-! ## `ServerTimesMust` -/

/-- `ServerTimesMust` of a message carrying lease time `lease` and the
timers `t1` and `t2` is `timesB`. -/
theorem times_iff (mm : Dhcp.Message) (lease : Duration) (t1 t2 : Option Duration)
    (h51 : mm.durationOpt 51 = some (durOf lease)) (h58 : mm.durationOpt 58 = t1.map durOf)
    (h59 : mm.durationOpt 59 = t2.map durOf) :
    Dhcp.ServerTimesMust mm ↔ timesB lease t1 t2 = true := by
  unfold Dhcp.ServerTimesMust
  rw [h51, h58, h59]
  dsimp only
  rcases lease with n | _ <;> rcases t1 with _ | (x | _) <;> rcases t2 with _ | (y | _)
  · simp [timesB, eighthsOf, beforeN, durOf, Dhcp.Duration.scale, Dhcp.durBefore]
    omega
  · simp [timesB, eighthsOf, beforeN, durOf, Dhcp.Duration.scale, Dhcp.durBefore]
    omega
  · simp [timesB, eighthsOf, beforeN, durOf, Dhcp.Duration.scale, Dhcp.durBefore]
  · simp [timesB, eighthsOf, beforeN, durOf, Dhcp.Duration.scale, Dhcp.durBefore]
    omega
  · simp [timesB, eighthsOf, beforeN, durOf, Dhcp.Duration.scale, Dhcp.durBefore]
  · simp [timesB, eighthsOf, beforeN, durOf, Dhcp.Duration.scale, Dhcp.durBefore]
  · simp [timesB, eighthsOf, beforeN, durOf, Dhcp.Duration.scale, Dhcp.durBefore]
  · simp [timesB, eighthsOf, beforeN, durOf, Dhcp.Duration.scale, Dhcp.durBefore]
  · simp [timesB, eighthsOf, beforeN, durOf, Dhcp.Duration.scale, Dhcp.durBefore]
  · simp [timesB, eighthsOf, beforeN, durOf, Dhcp.Duration.scale, Dhcp.durBefore]
  · simp [timesB, eighthsOf, beforeN, durOf, Dhcp.Duration.scale, Dhcp.durBefore]
  · simp [timesB, eighthsOf, beforeN, durOf, Dhcp.Duration.scale, Dhcp.durBefore]
  · simp [timesB, eighthsOf, beforeN, durOf, Dhcp.Duration.scale, Dhcp.durBefore]
  · simp [timesB, eighthsOf, beforeN, durOf, Dhcp.Duration.scale, Dhcp.durBefore]
  · simp [timesB, eighthsOf, beforeN, durOf, Dhcp.Duration.scale, Dhcp.durBefore]
  · simp [timesB, eighthsOf, beforeN, durOf, Dhcp.Duration.scale, Dhcp.durBefore]
  · simp [timesB, eighthsOf, beforeN, durOf, Dhcp.Duration.scale, Dhcp.durBefore]
  · simp [timesB, eighthsOf, beforeN, durOf, Dhcp.Duration.scale, Dhcp.durBefore]

end DhcpServerTimes

end

section

/-! # Which timers an offer or acknowledgement carries (`receive::choose_timers`)

`rank_spec`: `rank` is `rankN`, selected values the client requested
first (100 each), then other selected values (10 each), then each timer
carried (1 each). `timers_fit_spec`: `timers_fit` is `fitB`, a choice that
carries only timers with a value and meets `ServerTimesMust` (`timesB`).
`choose_spec`: on a lease of at least a second, `choose_timers` returns a
choice that fits and ranks at least as high as every choice that fits. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerDraft DhcpServerTimes

namespace DhcpServerChoose

/-- The rank of carrying `c1` of `a` and `c2` of `b`. -/
def rankN (a b : server.select.Timer) (c1 c2 : Bool) : Nat :=
  (if (c1 && a.selected) = true then (if a.requested = true then 100 else 10) else 0) +
    (if (c2 && b.selected) = true then (if b.requested = true then 100 else 10) else 0) +
    (if c1 = true then 1 else 0) + (if c2 = true then 1 else 0)

/-- The timer a choice carries: the candidate's value when chosen. -/
def pickT (c : Bool) (v : Option Duration) : Option Duration := if c = true then v else none

/-- A choice that carries only timers with a value and meets `ServerTimesMust`. -/
def fitB (lease : Duration) (a b : server.select.Timer) (c1 c2 : Bool) : Bool :=
  !(c1 && a.value.isNone) && !(c2 && b.value.isNone) &&
    timesB lease (pickT c1 a.value) (pickT c2 b.value)

theorem add_ok (x y : U32) (h : x.val + y.val ≤ 4294967295) :
    ∃ z, x + y = ok z ∧ z.val = x.val + y.val :=
  Library.ok_of_spec (U32.add_spec (x := x) (y := y) (by scalar_tac))

theorem part_spec (c s q : Bool) (r0 : U32) (hr0 : r0.val ≤ 200) :
    ∃ r, (if (c && s) = true then (do
        let i ← if q = true then ok 100#u32 else ok 10#u32
        r0 + i) else ok r0) = ok r ∧
      r.val = r0.val + (if (c && s) = true then (if q = true then 100 else 10) else 0) := by
  by_cases hc : (c && s) = true
  · simp only [hc, ↓reduceIte]
    cases q
    · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
      obtain ⟨z, hz, hzv⟩ := add_ok r0 10#u32 (by simp; omega)
      exact ⟨z, hz, by rw [hzv]; rfl⟩
    · simp only [↓reduceIte, bind_ok]
      obtain ⟨z, hz, hzv⟩ := add_ok r0 100#u32 (by simp; omega)
      exact ⟨z, hz, by rw [hzv]; rfl⟩
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    exact ⟨r0, rfl, by simp⟩

theorem inc_spec (c : Bool) (r0 : U32) (hr0 : r0.val ≤ 300) :
    ∃ r, (if c = true then r0 + 1#u32 else ok r0) = ok r ∧
      r.val = r0.val + (if c = true then 1 else 0) := by
  cases c
  · exact ⟨r0, rfl, by simp⟩
  · simp only [↓reduceIte]
    obtain ⟨z, hz, hzv⟩ := add_ok r0 1#u32 (by simp; omega)
    exact ⟨z, hz, by rw [hzv]; rfl⟩

theorem part_le (c s q : Bool) :
    (if (c && s) = true then (if q = true then 100 else 10) else 0) ≤ 100 := by
  split
  · split <;> omega
  · omega

theorem inc_le (c : Bool) : (if c = true then 1 else 0) ≤ 1 := by
  split <;> omega

/-- `rank` is `rankN`. -/
theorem rank_spec (a b : server.select.Timer) (c1 c2 : Bool) :
    ∃ r, server.receive.rank a b c1 c2 = ok r ∧ r.val = rankN a b c1 c2 := by
  unfold server.receive.rank
  have h0 : (0#u32 : U32).val = 0 := rfl
  obtain ⟨r, hr, hrv⟩ := part_spec c1 a.selected a.requested 0#u32 (by rw [h0]; omega)
  rw [h0] at hrv
  rw [hr, bind_ok]
  have h1 := part_le c1 a.selected a.requested
  obtain ⟨r1, hr1, hr1v⟩ := part_spec c2 b.selected b.requested r (by omega)
  rw [hr1, bind_ok]
  have h2 := part_le c2 b.selected b.requested
  obtain ⟨r2, hr2, hr2v⟩ := inc_spec c1 r1 (by omega)
  rw [hr2, bind_ok]
  have h3 := inc_le c1
  obtain ⟨r3, hr3, hr3v⟩ := inc_spec c2 r2 (by omega)
  refine ⟨r3, hr3, ?_⟩
  rw [hr3v, hr2v, hr1v, hrv]
  simp only [rankN, Nat.zero_add]

/-- `timers_fit` is `fitB`. -/
theorem timers_fit_spec (lease : Duration) (a b : server.select.Timer) (c1 c2 : Bool) :
    server.receive.timers_fit lease a b c1 c2 = ok (fitB lease a b c1 c2) := by
  unfold server.receive.timers_fit
  rw [bind_pair _ a.value a.value.isNone _ (by
    rcases a with ⟨v, s, q⟩
    cases v <;> rfl)]
  by_cases h1 : (c1 && a.value.isNone) = true
  · simp only [h1, ↓reduceIte, fitB, Bool.not_true, Bool.false_and]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    rw [bind_pair _ b.value b.value.isNone _ (by
      rcases b with ⟨v, s, q⟩
      cases v <;> rfl)]
    by_cases h2 : (c2 && b.value.isNone) = true
    · simp only [h2, ↓reduceIte, fitB, Bool.not_true, Bool.and_false, Bool.false_and]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      have e1 : (if c1 = true then ok a.value else ok none : Result (Option Duration)) =
          ok (pickT c1 a.value) := by cases c1 <;> rfl
      have e2 : (if c2 = true then ok b.value else ok none : Result (Option Duration)) =
          ok (pickT c2 b.value) := by cases c2 <;> rfl
      rw [e1, bind_ok, e2, bind_ok, times_ok_spec]
      simp only [fitB, Bool.not_eq_true] at h1 h2 ⊢
      simp [h1, h2]

/-- A bound on every choice, from a bound on each of the four. -/
theorem best4 (f : Bool → Bool → Bool) (r : Bool → Bool → Nat) (R : Nat)
    (h00 : f false false = true → r false false ≤ R) (h01 : f false true = true → r false true ≤ R)
    (h10 : f true false = true → r true false ≤ R) (h11 : f true true = true → r true true ≤ R) :
    ∀ x y, f x y = true → r x y ≤ R := by
  intro x y
  cases x <;> cases y
  · exact h00
  · exact h01
  · exact h10
  · exact h11

theorem lt_u32 (x y : U32) : x < y ↔ x.val < y.val := UScalar.lt_equiv x y

/-- A triple a computation returns, taken apart. -/
theorem bind_triple {α β γ δ : Type} (x : Result (α × β × γ)) (a : α) (b : β) (c : γ)
    (f : α → β → γ → Result δ) (hx : x = ok (a, b, c)) :
    (do let (u, v, w) ← x; f u v w) = f a b c := by
  rw [hx, bind_ok]
  rfl

/-- `choose_timers`: on a lease of at least a second, a choice that fits and
that no other choice that fits outranks. -/
theorem choose_spec (lease : Duration) (a b : server.select.Timer) (hl : lease ≠ .Seconds 0#u32) :
    ∃ c1 c2, server.receive.choose_timers lease a b = ok (c1, c2) ∧
      fitB lease a b c1 c2 = true ∧
      ∀ x y, fitB lease a b x y = true → rankN a b x y ≤ rankN a b c1 c2 := by
  obtain ⟨R1, hR1, hR1v⟩ := rank_spec a b false true
  obtain ⟨R2, hR2, hR2v⟩ := rank_spec a b true false
  obtain ⟨R3, hR3, hR3v⟩ := rank_spec a b true true
  have h00 : fitB lease a b false false = true := by
    simp [fitB, pickT, neither_ok lease hl]
  have hr0 : rankN a b false false = 0 := by simp [rankN]
  have hA : (if a.selected = true then (if a.requested = true then 100 else 10) else 0) ≤ 100 := by
    have := part_le true a.selected a.requested
    simpa using this
  have hB : (if b.selected = true then (if b.requested = true then 100 else 10) else 0) ≤ 100 := by
    have := part_le true b.selected b.requested
    simpa using this
  have hr1 : rankN a b false true =
      (if b.selected = true then (if b.requested = true then 100 else 10) else 0) + 1 := by
    simp [rankN]
  have hr2 : rankN a b true false =
      (if a.selected = true then (if a.requested = true then 100 else 10) else 0) + 1 := by
    simp [rankN]
  have hr3 : rankN a b true true =
      (if a.selected = true then (if a.requested = true then 100 else 10) else 0) +
        (if b.selected = true then (if b.requested = true then 100 else 10) else 0) + 2 := by
    simp [rankN]
  have hz : (0#u32 : U32).val = 0 := rfl
  have g1 : R1 > 0#u32 := (lt_u32 _ _).2 (by rw [hz]; omega)
  have g2 : R2 > 0#u32 := (lt_u32 _ _).2 (by rw [hz]; omega)
  have g3 : R3 > 0#u32 := (lt_u32 _ _).2 (by rw [hz]; omega)
  have g31 : R3 > R1 := (lt_u32 _ _).2 (by omega)
  have g32 : R3 > R2 := (lt_u32 _ _).2 (by omega)
  unfold server.receive.choose_timers
  rw [timers_fit_spec, bind_ok]
  cases hf1 : fitB lease a b false true
  · rw [bind_pair _ false 0#u32 _ (by rfl), timers_fit_spec, bind_ok]
    cases hf2 : fitB lease a b true false
    · rw [bind_triple _ false false 0#u32 _ (by rfl), timers_fit_spec, bind_ok]
      cases hf3 : fitB lease a b true true
      · refine ⟨false, false, rfl, h00, best4 _ _ _ (fun _ => by omega) (fun h => by simp_all)
          (fun h => by simp_all) (fun h => by simp_all)⟩
      · simp only [↓reduceIte, hR3, bind_ok, g3]
        refine ⟨true, true, rfl, hf3, best4 _ _ _ (fun _ => by omega) (fun _ => by omega)
          (fun _ => by omega) (fun _ => by omega)⟩
    · rw [bind_triple _ true false R2 _ (by simp only [↓reduceIte, hR2, bind_ok, g2]),
        timers_fit_spec, bind_ok]
      cases hf3 : fitB lease a b true true
      · refine ⟨true, false, rfl, hf2, best4 _ _ _ (fun _ => by omega) (fun h => by simp_all)
          (fun _ => by omega) (fun h => by simp_all)⟩
      · simp only [↓reduceIte, hR3, bind_ok, g32]
        refine ⟨true, true, rfl, hf3, best4 _ _ _ (fun _ => by omega) (fun _ => by omega)
          (fun _ => by omega) (fun _ => by omega)⟩
  · rw [bind_pair _ true R1 _ (by simp only [↓reduceIte, hR1, bind_ok, g1]), timers_fit_spec,
      bind_ok]
    cases hf2 : fitB lease a b true false
    · rw [bind_triple _ false true R1 _ (by rfl), timers_fit_spec, bind_ok]
      cases hf3 : fitB lease a b true true
      · refine ⟨false, true, rfl, hf1, best4 _ _ _ (fun _ => by omega) (fun _ => by omega)
          (fun h => by simp_all) (fun h => by simp_all)⟩
      · simp only [↓reduceIte, hR3, bind_ok, g31]
        refine ⟨true, true, rfl, hf3, best4 _ _ _ (fun _ => by omega) (fun _ => by omega)
          (fun _ => by omega) (fun _ => by omega)⟩
    · by_cases hc : R2 > R1
      · rw [bind_triple _ true false R2 _ (by simp only [↓reduceIte, hR2, bind_ok, hc]),
          timers_fit_spec, bind_ok]
        have hc' := (lt_u32 _ _).1 hc
        cases hf3 : fitB lease a b true true
        · refine ⟨true, false, rfl, hf2, best4 _ _ _ (fun _ => by omega) (fun _ => by omega)
            (fun _ => by omega) (fun h => by simp_all)⟩
        · simp only [↓reduceIte, hR3, bind_ok, g32]
          refine ⟨true, true, rfl, hf3, best4 _ _ _ (fun _ => by omega) (fun _ => by omega)
            (fun _ => by omega) (fun _ => by omega)⟩
      · rw [bind_triple _ false true R1 _ (by simp only [↓reduceIte, hR2, bind_ok, hc]),
          timers_fit_spec, bind_ok]
        have hc' : ¬ R1.val < R2.val := fun h => hc ((lt_u32 _ _).2 h)
        cases hf3 : fitB lease a b true true
        · refine ⟨false, true, rfl, hf1, best4 _ _ _ (fun _ => by omega) (fun _ => by omega)
            (fun _ => by omega) (fun h => by simp_all)⟩
        · simp only [↓reduceIte, hR3, bind_ok, g31]
          refine ⟨true, true, rfl, hf3, best4 _ _ _ (fun _ => by omega) (fun _ => by omega)
            (fun _ => by omega) (fun _ => by omega)⟩

end DhcpServerChoose

end
