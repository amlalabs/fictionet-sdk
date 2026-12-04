import DhcpEngine.Effect.Values.Times
import DhcpEngine.Lemmas.Server.Reply.Msg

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
  refine ⟨i, q, hi, ⟨hq, ?_⟩⟩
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
    obtain ⟨i, s, hi, ⟨hs, hsv⟩⟩ := seven_spec l hlb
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

/-- The server picks the value of timer `t`: no rule selects one, and its
candidate is the server's computed timer. -/
def freeB (t : server.select.Timer) : Bool := !t.selected && t.value.isSome

/-- A value a reply may carry for timer `t`: none, the value a rule selects,
or, when the server picks it, any duration the wire carries as itself. -/
def Adm (t : server.select.Timer) : Option Duration → Prop
  | none => True
  | some d => (t.selected = true ∧ t.value = some d) ∨ (freeB t = true ∧ Wire d)

/-- A pair of timer values that fit a lease and match presence flags `c1`, `c2`. -/
structure FitOk (lease : Duration) (a b : server.select.Timer) (c1 c2 : Bool)
    (v1 v2 : Option Duration) : Prop where
  adm1 : Adm a v1
  adm2 : Adm b v2
  some1 : v1.isSome = c1
  some2 : v2.isSome = c2
  fit : timesB lease v1 v2 = true

/-- Witness that some timer values matching `c1`, `c2` fit a lease. -/
structure FitWitness (lease : Duration) (a b : server.select.Timer) (c1 c2 : Bool) where
  v1 : Option Duration
  v2 : Option Duration
  ok : FitOk lease a b c1 c2 v1 v2

/-- Some values of the timers `c1` and `c2` a reply may carry meet
`ServerTimesMust`. -/
abbrev FitE (lease : Duration) (a b : server.select.Timer) (c1 c2 : Bool) : Prop :=
  Nonempty (FitWitness lease a b c1 c2)

/-- What `choose_timers` returns: values a reply may carry, meeting
`ServerTimesMust`, ranked at least as high as any other such values. -/
structure ChosenOk (lease : Duration) (a b : server.select.Timer) (tm : server.receive.Timers) :
    Prop where
  adm1 : Adm a tm.t1
  adm2 : Adm b tm.t2
  fit : timesB lease tm.t1 tm.t2 = true
  best : ∀ v1 v2, Adm a v1 → Adm b v2 → timesB lease v1 v2 = true →
    rankN a b v1.isSome v2.isSome ≤ rankN a b tm.t1.isSome tm.t2.isSome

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

theorem free_spec (t : server.select.Timer) : server.receive.free t = ok (freeB t) := by
  rcases t with ⟨v, s, q⟩
  cases s <;> cases v <;> rfl

theorem carried_spec (c : Bool) (t : server.select.Timer) :
    server.receive.carried c t = ok (pickT c t.value) := by
  cases c <;> rfl

theorem div2_spec (y : U32) : ∃ z, y / 2#u32 = ok z ∧ z.val = y.val / 2 := by
  obtain ⟨z, hz, hzv⟩ := Library.ok_of_spec (U32.div_spec y (y := 2#u32) (by simp))
  exact ⟨z, hz, by rw [hzv]; rfl⟩

theorem sat_sub_one (n : U32) : (core.num.U32.saturating_sub n 1#u32).val = n.val - 1 := by
  have hn := DhcpEngineValues.u32_lt n
  show (BitVec.ofNat 32 (max 0 (n.val - (1#u32 : U32).val))).toNat = n.val - 1
  rw [BitVec.toNat_ofNat]
  have h1 : (1#u32 : U32).val = 1 := rfl
  rw [h1, Nat.zero_max]
  exact Nat.mod_eq_of_lt (by omega)

/-- A U32 below another is a duration the wire carries as itself. -/
theorem wire_le (n z : U32) (h : z.val < n.val) : Wire (.Seconds z) := by
  have := DhcpEngineValues.u32_lt n
  show z.val < 4294967295
  omega

/-- Half of a U32 is a duration the wire carries as itself. -/
theorem wire_half (y z : U32) (h : z.val = y.val / 2) : Wire (.Seconds z) := by
  have := DhcpEngineValues.u32_lt y
  show z.val < 4294967295
  omega

theorem lease_pos (lease : Duration) (hl : lease ≠ .Seconds 0#u32) (n : U32)
    (hn : lease = .Seconds n) : 1 ≤ n.val := by
  rcases Nat.eq_zero_or_pos n.val with h0 | h0
  · exact absurd (by rw [hn]; congr 1; exact UScalar.eq_of_val_eq (by rw [h0]; rfl)) hl
  · exact h0

/-- The fallback T1, alone or with a T2 the server does not pick: it meets
`ServerTimesMust` whenever some T1 does. -/
theorem fallback_t1_spec (lease : Duration) (c2 : Bool) (b : server.select.Timer)
    (hl : lease ≠ .Seconds 0#u32) (hfree : (c2 && freeB b) = false) :
    ∃ d, server.receive.fallback_t1 lease c2 b = ok d ∧ Wire d ∧
      ((∃ x, Wire x ∧ timesB lease (some x) (pickT c2 b.value) = true) →
        timesB lease (some d) (pickT c2 b.value) = true) := by
  unfold server.receive.fallback_t1 server.receive.fixed_finite
  rw [free_spec]
  cases c2 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
    unfold server.receive.lease_half
    cases hlease : lease with
    | Infinity =>
      refine ⟨_, rfl, trivial, fun _ => ?_⟩
      simp [timesB, eighthsOf, beforeN, pickT]
    | Seconds n =>
      have h1 := lease_pos lease hl n hlease
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨z, hz, hzv⟩ := div2_spec n
      rw [hz, bind_ok]
      refine ⟨_, rfl, wire_half n z hzv, fun _ => ?_⟩
      simp [timesB, eighthsOf, beforeN, pickT]
      omega
  | true =>
    have hfb : freeB b = false := by simpa using hfree
    simp only [↓reduceIte, bind_ok, hfb, Bool.false_eq_true]
    simp only [pickT, ↓reduceIte]
    cases hbv : b.value with
    | none =>
      simp only [bind_ok]
      unfold server.receive.lease_half
      cases hlease : lease with
      | Infinity => exact ⟨_, rfl, trivial, fun _ => by simp [timesB, eighthsOf, beforeN]⟩
      | Seconds n =>
        simp only [↓reduceIte, lift, bind_ok]
        have hs := sat_sub_one n
        have h1 := lease_pos lease hl n hlease
        obtain ⟨z, hz, hzv⟩ := div2_spec (core.num.U32.saturating_sub n 1#u32)
        rw [hz, bind_ok]
        refine ⟨_, rfl, wire_half _ z hzv, fun _ => ?_⟩
        simp [timesB, eighthsOf, beforeN]
        omega
    | some y =>
      cases y with
      | Seconds y =>
        simp only [bind_ok]
        obtain ⟨z, hz, hzv⟩ := div2_spec y
        rw [hz, bind_ok]
        refine ⟨_, rfl, wire_half y z hzv, fun ⟨x, _, hx⟩ => ?_⟩
        cases lease <;> cases x <;> simp [timesB, eighthsOf, beforeN] at hx ⊢
        all_goals omega
      | Infinity =>
        simp only [bind_ok]
        unfold server.receive.lease_half
        cases hlease : lease with
        | Infinity =>
          refine ⟨_, rfl, trivial, fun _ => ?_⟩
          simp [timesB, eighthsOf, beforeN]
        | Seconds n =>
          simp only [↓reduceIte, lift, bind_ok]
          obtain ⟨z, hz, hzv⟩ := div2_spec (core.num.U32.saturating_sub n 1#u32)
          rw [hz, bind_ok]
          refine ⟨_, rfl, wire_half _ z hzv, fun ⟨x, _, hx⟩ => ?_⟩
          exfalso
          cases x <;> simp [timesB, eighthsOf, beforeN] at hx

/-- The fallback T2, after the T1 `u1` the reply carries (or none): it meets
`ServerTimesMust` whenever some T2 does. -/
theorem fallback_t2_spec (lease : Duration) (u1 : Option Duration)
    (hl : lease ≠ .Seconds 0#u32) :
    ∃ d, server.receive.fallback_t2 lease u1 = ok d ∧ Wire d ∧
      ((∃ y, Wire y ∧ timesB lease u1 (some y) = true) → timesB lease u1 (some d) = true) := by
  unfold server.receive.fallback_t2
  cases hlease : lease with
  | Seconds n =>
    simp only [lift, bind_ok]
    have hs := sat_sub_one n
    have h1 := lease_pos lease hl n hlease
    refine ⟨_, rfl, wire_le n _ (by omega), fun ⟨y, _, hy⟩ => ?_⟩
    rcases u1 with _ | (x | _) <;> cases y <;>
      simp [timesB, eighthsOf, beforeN, hs] at hy ⊢
    all_goals omega
  | Infinity =>
    rcases u1 with _ | (x | _)
    · refine ⟨_, rfl, trivial, fun _ => ?_⟩
      simp [timesB, eighthsOf, beforeN]
    · refine ⟨_, rfl, (by decide : (4294967294#u32 : U32).val < 4294967295), fun ⟨y, hyw, hy⟩ => ?_⟩
      cases y with
      | Infinity => simp [timesB, eighthsOf, beforeN] at hy
      | Seconds z =>
        have hz : z.val < 4294967295 := hyw
        have h4 : (4294967294#u32 : U32).val = 4294967294 := rfl
        simp [timesB, eighthsOf, beforeN, h4] at hy ⊢
        omega
    · refine ⟨_, rfl, trivial, fun _ => ?_⟩
      simp [timesB, eighthsOf, beforeN]

/-- Both fallbacks, when the server picks both timers: they meet
`ServerTimesMust` whenever some two timers do. -/
theorem fallback_both_spec (lease : Duration) (b : server.select.Timer)
    (hl : lease ≠ .Seconds 0#u32) (hfb : freeB b = true) :
    ∃ d1, server.receive.fallback_t1 lease true b = ok d1 ∧ Wire d1 ∧
      ∃ d2, server.receive.fallback_t2 lease (some d1) = ok d2 ∧ Wire d2 ∧
        ((∃ x y, Wire x ∧ Wire y ∧ timesB lease (some x) (some y) = true) →
          timesB lease (some d1) (some d2) = true) := by
  unfold server.receive.fallback_t1 server.receive.fixed_finite
  rw [free_spec, hfb]
  simp only [↓reduceIte, bind_ok]
  unfold server.receive.lease_half server.receive.fallback_t2
  cases hlease : lease with
  | Infinity =>
    refine ⟨_, rfl, trivial, ⟨_, rfl, trivial, fun _ => ?_⟩⟩
    simp [timesB, eighthsOf, beforeN]
  | Seconds n =>
    simp only [↓reduceIte, lift, bind_ok]
    have hs := sat_sub_one n
    have h1 := lease_pos lease hl n hlease
    obtain ⟨z, hz, hzv⟩ := div2_spec (core.num.U32.saturating_sub n 1#u32)
    rw [hz, bind_ok]
    refine ⟨_, rfl, wire_half _ z hzv, ⟨_, rfl, wire_le n _ (by omega), fun ⟨x, y, _, ⟨_, hxy⟩⟩ => ?_⟩⟩
    have hn1 : 2 ≤ n.val := by
      cases x <;> cases y <;> simp [timesB, eighthsOf, beforeN] at hxy
      all_goals omega
    simp [timesB, eighthsOf, beforeN, hs]
    omega

/-- The value of a timer the server does not pick, carried or not. -/
theorem adm_fixed (t : server.select.Timer) (c : Bool) (hw : ∀ d, t.value = some d → Wire d)
    (hn : ¬ (c = true ∧ t.value = none)) : Adm t (pickT c t.value) := by
  cases c with
  | false => trivial
  | true =>
    cases hv : t.value with
    | none => exact absurd ⟨rfl, hv⟩ hn
    | some d =>
      simp only [pickT, ↓reduceIte]
      cases hsel : t.selected
      · exact Or.inr ⟨by simp [freeB, hsel, hv], hw d hv⟩
      · exact Or.inl ⟨hsel, hv⟩

theorem some_fixed (t : server.select.Timer) (c : Bool) (hn : ¬ (c = true ∧ t.value = none)) :
    (pickT c t.value).isSome = c := by
  cases c with
  | false => rfl
  | true => cases hv : t.value with
    | none => exact absurd ⟨rfl, hv⟩ hn
    | some _ => simp [pickT]

/-- An admissible value of a timer the server does not pick is its candidate. -/
theorem fixed_of (t : server.select.Timer) (c : Bool) (v : Option Duration)
    (hf : (c && freeB t) = false) (ha : Adm t v) (hc : v.isSome = c) : v = pickT c t.value := by
  cases v with
  | none => cases c <;> simp_all [pickT]
  | some d =>
    have hc' : c = true := by simpa using hc.symm
    subst hc'
    rcases ha with ⟨-, hv⟩ | ⟨hfr, -⟩
    · simp [pickT, hv]
    · simp [hfr] at hf

theorem nonempty_of (t : server.select.Timer) (c : Bool) (v : Option Duration)
    (ha : Adm t v) (hc : v.isSome = c) : ¬ (c = true ∧ t.value = none) := by
  intro ⟨hc1, hn⟩
  subst hc1
  cases v with
  | none => cases hc
  | some d =>
    rcases ha with ⟨-, hv⟩ | ⟨hfr, -⟩
    · rw [hn] at hv; cases hv
    · simp [freeB, hn] at hfr

theorem wire_adm (t : server.select.Timer) (v : Option Duration)
    (hw : ∀ d, t.value = some d → Wire d) (ha : Adm t v) : ∀ d, v = some d → Wire d := by
  intro d hd
  subst hd
  rcases ha with ⟨-, hv⟩ | ⟨-, hwd⟩
  · exact hw d hv
  · exact hwd

/-- `timers_fit`: the values it returns are values a reply may carry that
meet `ServerTimesMust`, and it returns some whenever there are such values. -/
theorem timers_fit_spec (lease : Duration) (a b : server.select.Timer) (c1 c2 : Bool)
    (hl : lease ≠ .Seconds 0#u32) (hwa : ∀ d, a.value = some d → Wire d)
    (hwb : ∀ d, b.value = some d → Wire d) :
    ∃ o, server.receive.timers_fit lease a b c1 c2 = ok o ∧
      (∀ t, o = some t → FitOk lease a b c1 c2 t.t1 t.t2) ∧
      (FitE lease a b c1 c2 → o.isSome = true) := by
  unfold server.receive.timers_fit
  rw [bind_pair _ a.value a.value.isNone _ (by
    rcases a with ⟨v, s, q⟩
    cases v <;> rfl)]
  by_cases h1 : (c1 && a.value.isNone) = true
  · simp only [h1, ↓reduceIte]
    refine ⟨none, rfl, (fun t ht => by cases ht), fun hfe => ?_⟩
    obtain ⟨hw⟩ := hfe
    exfalso
    apply nonempty_of a c1 hw.v1 hw.ok.adm1 hw.ok.some1
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h1
    exact h1
  have hn1 : ¬ (c1 = true ∧ a.value = none) := by
    intro ⟨hc, hv⟩; simp [hc, hv] at h1
  simp only [h1, Bool.false_eq_true, ↓reduceIte]
  rw [bind_pair _ b.value b.value.isNone _ (by
    rcases b with ⟨v, s, q⟩
    cases v <;> rfl)]
  by_cases h2 : (c2 && b.value.isNone) = true
  · simp only [h2, ↓reduceIte]
    refine ⟨none, rfl, (fun t ht => by cases ht), fun hfe => ?_⟩
    obtain ⟨hw⟩ := hfe
    exfalso
    apply nonempty_of b c2 hw.v2 hw.ok.adm2 hw.ok.some2
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h2
    exact h2
  have hn2 : ¬ (c2 = true ∧ b.value = none) := by
    intro ⟨hc, hv⟩; simp [hc, hv] at h2
  simp only [h2, Bool.false_eq_true, ↓reduceIte]
  have ea : ({ a with value := a.value } : server.select.Timer) = a := rfl
  have eb : ({ b with value := b.value } : server.select.Timer) = b := rfl
  rw [ea, eb, carried_spec, bind_ok, carried_spec, bind_ok, times_ok_spec, bind_ok]
  have hA0 := adm_fixed a c1 hwa hn1
  have hB0 := adm_fixed b c2 hwb hn2
  have hs1 := some_fixed a c1 hn1
  have hs2 := some_fixed b c2 hn2
  by_cases ht : timesB lease (pickT c1 a.value) (pickT c2 b.value) = true
  · simp only [ht, ↓reduceIte]
    exact ⟨_, rfl, fun t he => by
      cases he; exact { adm1 := hA0, adm2 := hB0, some1 := hs1, some2 := hs2, fit := ht },
      fun _ => rfl⟩
  simp only [ht, Bool.false_eq_true, ↓reduceIte]
  rw [free_spec, bind_ok]
  cases hF1 : (c1 && freeB a) with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
    rw [free_spec, bind_ok]
    cases hF2 : (c2 && freeB b) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, times_ok_spec, ht]
      refine ⟨none, rfl, (fun t he => by cases he), fun hfe => ?_⟩
      obtain ⟨hw⟩ := hfe
      have hv := hw.ok.fit
      rw [fixed_of a c1 hw.v1 hF1 hw.ok.adm1 hw.ok.some1,
        fixed_of b c2 hw.v2 hF2 hw.ok.adm2 hw.ok.some2] at hv
      exact absurd hv ht
    | true =>
      have hc2t : c2 = true := by simp at hF2; exact hF2.1
      have hfb : freeB b = true := by simp at hF2; exact hF2.2
      subst hc2t
      simp only [↓reduceIte]
      obtain ⟨d, hd, hdw, hdt⟩ := fallback_t2_spec lease (pickT c1 a.value) hl
      rw [hd, bind_ok, bind_ok, times_ok_spec, bind_ok]
      cases hfit : timesB lease (pickT c1 a.value) (some d)
      · refine ⟨none, rfl, (fun t he => by cases he), fun hfe => ?_⟩
        obtain ⟨hw⟩ := hfe
        have hv := hw.ok.fit
        rw [fixed_of a c1 hw.v1 hF1 hw.ok.adm1 hw.ok.some1] at hv
        cases hv2 : hw.v2 with
        | none => have := hw.ok.some2; rw [hv2] at this; cases this
        | some y =>
          have := hdt ⟨y, wire_adm b _ hwb hw.ok.adm2 y hv2, hv2 ▸ hv⟩
          rw [hfit] at this; cases this
      · exact ⟨_, rfl, fun t he => by
          cases he
          exact { adm1 := hA0, adm2 := Or.inr ⟨hfb, hdw⟩, some1 := hs1, some2 := rfl, fit := hfit },
          fun _ => rfl⟩
  | true =>
    have hc1t : c1 = true := by simp at hF1; exact hF1.1
    have hfa : freeB a = true := by simp at hF1; exact hF1.2
    subst hc1t
    simp only [↓reduceIte]
    cases hF2 : (c2 && freeB b) with
    | false =>
      obtain ⟨d, hd, hdw, hdt⟩ := fallback_t1_spec lease c2 b hl hF2
      rw [hd, bind_ok, bind_ok, free_spec, bind_ok]
      simp only [hF2, Bool.false_eq_true, ↓reduceIte, bind_ok, times_ok_spec]
      cases hfit : timesB lease (some d) (pickT c2 b.value)
      · refine ⟨none, rfl, (fun t he => by cases he), fun hfe => ?_⟩
        obtain ⟨hw⟩ := hfe
        have hv := hw.ok.fit
        rw [fixed_of b c2 hw.v2 hF2 hw.ok.adm2 hw.ok.some2] at hv
        cases hv1 : hw.v1 with
        | none => have := hw.ok.some1; rw [hv1] at this; cases this
        | some x =>
          have := hdt ⟨x, wire_adm a _ hwa hw.ok.adm1 x hv1, hv1 ▸ hv⟩
          rw [hfit] at this; cases this
      · exact ⟨_, rfl, fun t he => by
          cases he
          exact { adm1 := Or.inr ⟨hfa, hdw⟩, adm2 := hB0, some1 := rfl, some2 := hs2, fit := hfit },
          fun _ => rfl⟩
    | true =>
      have hc2t : c2 = true := by simp at hF2; exact hF2.1
      have hfb : freeB b = true := by simp at hF2; exact hF2.2
      subst hc2t
      obtain ⟨d1, hd1, hw1, ⟨d2, hd2, hw2, hdt⟩⟩ := fallback_both_spec lease b hl hfb
      rw [hd1, bind_ok, bind_ok, free_spec, bind_ok]
      simp only [hfb, ↓reduceIte, Bool.and_self, bind_ok, hd2, times_ok_spec]
      cases hfit : timesB lease (some d1) (some d2)
      · refine ⟨none, rfl, (fun t he => by cases he), fun hfe => ?_⟩
        obtain ⟨hw⟩ := hfe
        have hv := hw.ok.fit
        cases hv1 : hw.v1 with
        | none => have := hw.ok.some1; rw [hv1] at this; cases this
        | some x =>
          cases hv2 : hw.v2 with
          | none => have := hw.ok.some2; rw [hv2] at this; cases this
          | some y =>
            have := hdt ⟨x, y, wire_adm a _ hwa hw.ok.adm1 x hv1,
              ⟨wire_adm b _ hwb hw.ok.adm2 y hv2, hv1 ▸ hv2 ▸ hv⟩⟩
            rw [hfit] at this; cases this
      · exact ⟨_, rfl, fun t he => by
          cases he
          exact { adm1 := Or.inr ⟨hfa, hw1⟩, adm2 := Or.inr ⟨hfb, hw2⟩,
                  some1 := rfl, some2 := rfl, fit := hfit },
          fun _ => rfl⟩

/-- The best of the four, from a bound on each. -/
theorem best_of (lease : Duration) (a b : server.select.Timer) (R : Nat)
    (h01 : FitE lease a b false true → rankN a b false true ≤ R)
    (h10 : FitE lease a b true false → rankN a b true false ≤ R)
    (h11 : FitE lease a b true true → rankN a b true true ≤ R) :
    ∀ v1 v2, Adm a v1 → Adm b v2 → timesB lease v1 v2 = true →
      rankN a b v1.isSome v2.isSome ≤ R := by
  intro v1 v2 ha hb ht
  have hf : FitE lease a b v1.isSome v2.isSome :=
    ⟨{ v1 := v1, v2 := v2, ok := { adm1 := ha, adm2 := hb, some1 := rfl, some2 := rfl, fit := ht } }⟩
  cases h1 : v1.isSome <;> cases h2 : v2.isSome <;> rw [h1, h2] at hf
  · simp [rankN]
  · exact h01 hf
  · exact h10 hf
  · exact h11 hf

theorem lt_u32 (x y : U32) : x < y ↔ x.val < y.val := UScalar.lt_equiv x y

/-- The empty choice. -/
def noTimers : server.receive.Timers := { t1 := none, t2 := none }

/-- `choose_timers`: on a lease of at least a second, values a reply may
carry that meet `ServerTimesMust`, ranked at least as high as any other. -/
theorem choose_spec (lease : Duration) (a b : server.select.Timer) (hl : lease ≠ .Seconds 0#u32)
    (hwa : ∀ d, a.value = some d → Wire d) (hwb : ∀ d, b.value = some d → Wire d) :
    ∃ tm, server.receive.choose_timers lease a b = ok tm ∧ ChosenOk lease a b tm := by
  obtain ⟨R1, hR1, hR1v⟩ := rank_spec a b false true
  obtain ⟨R2, hR2, hR2v⟩ := rank_spec a b true false
  obtain ⟨R3, hR3, hR3v⟩ := rank_spec a b true true
  obtain ⟨o1, ho1, hs1, hc1⟩ := timers_fit_spec lease a b false true hl hwa hwb
  obtain ⟨o2, ho2, hs2, hc2⟩ := timers_fit_spec lease a b true false hl hwa hwb
  obtain ⟨o3, ho3, hs3, hc3⟩ := timers_fit_spec lease a b true true hl hwa hwb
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
  have hn : ∀ {o : Option server.receive.Timers}, o = none → o.isSome = true → False := by
    intro o ho h; rw [ho] at h; cases h
  -- each choice that may come back
  have ok_of : ∀ (t : server.receive.Timers) (c1 c2 : Bool),
      FitOk lease a b c1 c2 t.t1 t.t2 →
      (FitE lease a b false true → rankN a b false true ≤ rankN a b c1 c2) →
      (FitE lease a b true false → rankN a b true false ≤ rankN a b c1 c2) →
      (FitE lease a b true true → rankN a b true true ≤ rankN a b c1 c2) →
      ChosenOk lease a b t := by
    intro t c1 c2 hok h01 h10 h11
    refine ⟨hok.adm1, hok.adm2, hok.fit, ?_⟩
    rw [hok.some1, hok.some2]
    exact best_of lease a b _ h01 h10 h11
  -- the four choices
  unfold server.receive.choose_timers
  rw [ho1, bind_ok]
  rcases o1 with _ | t1
  · rw [bind_pair _ noTimers 0#u32 _ (by rfl), ho2, bind_ok]
    rcases o2 with _ | t2
    · rw [bind_pair _ noTimers 0#u32 _ (by rfl), ho3, bind_ok]
      rcases o3 with _ | t3
      · exact ⟨noTimers, rfl, {
          adm1 := trivial, adm2 := trivial, fit := neither_ok lease hl,
          best := best_of lease a b _
            (fun h => (hn rfl (hc1 h)).elim) (fun h => (hn rfl (hc2 h)).elim)
            (fun h => (hn rfl (hc3 h)).elim) }⟩
      · simp only [hR3, bind_ok, g3, ↓reduceIte]
        exact ⟨t3, rfl, ok_of t3 true true (hs3 t3 rfl) (fun _ => by omega) (fun _ => by omega)
          (fun _ => by omega)⟩
    · rw [bind_pair _ t2 R2 _ (by simp only [hR2, bind_ok, g2, ↓reduceIte]), ho3, bind_ok]
      rcases o3 with _ | t3
      · exact ⟨t2, rfl, ok_of t2 true false (hs2 t2 rfl) (fun h => (hn rfl (hc1 h)).elim)
          (fun _ => by omega) (fun h => (hn rfl (hc3 h)).elim)⟩
      · simp only [hR3, bind_ok, g32, ↓reduceIte]
        exact ⟨t3, rfl, ok_of t3 true true (hs3 t3 rfl) (fun _ => by omega) (fun _ => by omega)
          (fun _ => by omega)⟩
  · rw [bind_pair _ t1 R1 _ (by simp only [hR1, bind_ok, g1, ↓reduceIte]), ho2, bind_ok]
    rcases o2 with _ | t2
    · rw [bind_pair _ t1 R1 _ (by rfl), ho3, bind_ok]
      rcases o3 with _ | t3
      · exact ⟨t1, rfl, ok_of t1 false true (hs1 t1 rfl) (fun _ => by omega)
          (fun h => (hn rfl (hc2 h)).elim) (fun h => (hn rfl (hc3 h)).elim)⟩
      · simp only [hR3, bind_ok, g31, ↓reduceIte]
        exact ⟨t3, rfl, ok_of t3 true true (hs3 t3 rfl) (fun _ => by omega) (fun _ => by omega)
          (fun _ => by omega)⟩
    · by_cases hc : R2 > R1
      · rw [bind_pair _ t2 R2 _ (by simp only [hR2, bind_ok, hc, ↓reduceIte]), ho3, bind_ok]
        have hc' := (lt_u32 _ _).1 hc
        rcases o3 with _ | t3
        · exact ⟨t2, rfl, ok_of t2 true false (hs2 t2 rfl) (fun _ => by omega) (fun _ => by omega)
            (fun h => (hn rfl (hc3 h)).elim)⟩
        · simp only [hR3, bind_ok, g32, ↓reduceIte]
          exact ⟨t3, rfl, ok_of t3 true true (hs3 t3 rfl) (fun _ => by omega) (fun _ => by omega)
            (fun _ => by omega)⟩
      · rw [bind_pair _ t1 R1 _ (by simp only [hR2, bind_ok, hc, ↓reduceIte]), ho3, bind_ok]
        have hc' : ¬ R1.val < R2.val := fun h => hc ((lt_u32 _ _).2 h)
        rcases o3 with _ | t3
        · exact ⟨t1, rfl, ok_of t1 false true (hs1 t1 rfl) (fun _ => by omega) (fun _ => by omega)
            (fun h => (hn rfl (hc3 h)).elim)⟩
        · simp only [hR3, bind_ok, g31, ↓reduceIte]
          exact ⟨t3, rfl, ok_of t3 true true (hs3 t3 rfl) (fun _ => by omega) (fun _ => by omega)
            (fun _ => by omega)⟩

end DhcpServerChoose

end
