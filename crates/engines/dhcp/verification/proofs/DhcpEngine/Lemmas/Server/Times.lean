import DhcpEngine.Effect.Values.Times
import DhcpEngine.Lemmas.Server.Reply.Msg
import DhcpEngine.Effect.Server.Receive.ChooseTimers
import DhcpEngine.Effect.Server.Reply.DurationOctets

section

/-! # Lease times on the wire (RFC 2131 section 4.4.5, RFC 2132 section 9.2)

`durBytes`: the four octets `duration_octets` writes for a duration;
`dur_decode`: a duration below the 0xffffffff that means infinity
(`Wire`) reads back as itself. `times_iff`: `timesB`, what
`receive::times_ok` answers (`times_ok_eq`), is `ServerTimesMust` of a
message whose lease time and timers are those durations. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerDraft DhcpServerReplyMsg DhcpServerRecv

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
  refine ⟨_, duration_octets_eq d, ?_⟩
  cases d with
  | Seconds n => exact wordOctets_octs n
  | Infinity => rfl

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

`rankN` (`receive::rank`) ranks selected values the client requested
first (100 each), then other selected values (10 each), then each timer
carried (1 each). `timers_fit_spec`: what `timers_fit` answers
(`timersFitOf`) carries only timers with a value and meets
`ServerTimesMust` (`timesB`). `choose_spec`: on a lease of at least a
second, `choose_timers` returns a choice that fits and ranks at least as
high as every choice that fits. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerDraft DhcpServerTimes DhcpServerRecv

namespace DhcpServerChoose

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
    Wire (fallbackT1Of lease c2 b) ∧
      ((∃ x, Wire x ∧ timesB lease (some x) (pickT c2 b.value) = true) →
        timesB lease (some (fallbackT1Of lease c2 b)) (pickT c2 b.value) = true) := by
  unfold fallbackT1Of fixedFiniteOf
  cases c2 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hlease : lease with
    | Infinity =>
      refine ⟨trivial, fun _ => ?_⟩
      simp [leaseHalfOf, timesB, eighthsOf, beforeN, pickT]
    | Seconds n =>
      have h1 := lease_pos lease hl n hlease
      have hz := halfWord_val n.val (DhcpEngineValues.u32_lt n)
      refine ⟨wire_half n (halfWord n.val) hz, fun _ => ?_⟩
      simp [leaseHalfOf, timesB, eighthsOf, beforeN, pickT, hz]
      omega
  | true =>
    have hfb : freeB b = false := by simpa using hfree
    simp only [↓reduceIte, hfb, Bool.false_eq_true]
    simp only [pickT, ↓reduceIte]
    cases hbv : b.value with
    | none =>
      cases hlease : lease with
      | Infinity =>
        exact ⟨trivial, fun _ => by simp [leaseHalfOf, timesB, eighthsOf, beforeN]⟩
      | Seconds n =>
        have h1 := lease_pos lease hl n hlease
        have hz := halfWord_val (n.val - 1) (by have := DhcpEngineValues.u32_lt n; omega)
        refine ⟨wire_le n (halfWord (n.val - 1)) (by rw [hz]; omega), fun _ => ?_⟩
        simp [leaseHalfOf, timesB, eighthsOf, beforeN, hz]
        omega
    | some y =>
      cases y with
      | Seconds y =>
        have hz := halfWord_val y.val (DhcpEngineValues.u32_lt y)
        refine ⟨wire_half y (halfWord y.val) hz, fun ⟨x, _, hx⟩ => ?_⟩
        cases lease <;> cases x <;> simp [timesB, eighthsOf, beforeN, hz] at hx ⊢
        all_goals omega
      | Infinity =>
        cases hlease : lease with
        | Infinity =>
          refine ⟨trivial, fun _ => ?_⟩
          simp [leaseHalfOf, timesB, eighthsOf, beforeN]
        | Seconds n =>
          have hz := halfWord_val (n.val - 1) (by have := DhcpEngineValues.u32_lt n; omega)
          have h1 := lease_pos lease hl n hlease
          refine ⟨wire_le n (halfWord (n.val - 1)) (by rw [hz]; omega), fun ⟨x, _, hx⟩ => ?_⟩
          exfalso
          cases x <;> simp [timesB, eighthsOf, beforeN] at hx

/-- The fallback T2, after the T1 `u1` the reply carries (or none): it meets
`ServerTimesMust` whenever some T2 does. -/
theorem fallback_t2_spec (lease : Duration) (u1 : Option Duration)
    (hl : lease ≠ .Seconds 0#u32) :
    Wire (fallbackT2Of lease u1) ∧
      ((∃ y, Wire y ∧ timesB lease u1 (some y) = true) →
        timesB lease u1 (some (fallbackT2Of lease u1)) = true) := by
  cases hlease : lease with
  | Seconds n =>
    have hs := sat_sub_one n
    have h1 := lease_pos lease hl n hlease
    refine ⟨wire_le n _ (by omega), fun ⟨y, _, hy⟩ => ?_⟩
    rcases u1 with _ | (x | _) <;> cases y <;>
      simp [fallbackT2Of, timesB, eighthsOf, beforeN, hs] at hy ⊢
    all_goals omega
  | Infinity =>
    rcases u1 with _ | (x | _)
    · refine ⟨trivial, fun _ => ?_⟩
      simp [fallbackT2Of, timesB, eighthsOf, beforeN]
    · refine ⟨(by decide : (4294967294#u32 : U32).val < 4294967295), fun ⟨y, hyw, hy⟩ => ?_⟩
      cases y with
      | Infinity => simp [timesB, eighthsOf, beforeN] at hy
      | Seconds z =>
        have hz : z.val < 4294967295 := hyw
        have h4 : (4294967294#u32 : U32).val = 4294967294 := rfl
        simp [fallbackT2Of, timesB, eighthsOf, beforeN, h4] at hy ⊢
        omega
    · refine ⟨trivial, fun _ => ?_⟩
      simp [fallbackT2Of, timesB, eighthsOf, beforeN]

/-- Both fallbacks, when the server picks both timers: they meet
`ServerTimesMust` whenever some two timers do. -/
theorem fallback_both_spec (lease : Duration) (b : server.select.Timer)
    (hl : lease ≠ .Seconds 0#u32) (hfb : freeB b = true) :
    Wire (fallbackT1Of lease true b) ∧
      Wire (fallbackT2Of lease (some (fallbackT1Of lease true b))) ∧
        ((∃ x y, Wire x ∧ Wire y ∧ timesB lease (some x) (some y) = true) →
          timesB lease (some (fallbackT1Of lease true b))
            (some (fallbackT2Of lease (some (fallbackT1Of lease true b)))) = true) := by
  have hff : fixedFiniteOf true b = none := by
    simp only [fixedFiniteOf, ↓reduceIte, hfb]
  have hf1 : fallbackT1Of lease true b = leaseHalfOf lease true := by
    simp only [fallbackT1Of, hff]
  rw [hf1]
  cases hlease : lease with
  | Infinity =>
    refine ⟨trivial, trivial, fun _ => ?_⟩
    simp [leaseHalfOf, fallbackT2Of, timesB, eighthsOf, beforeN]
  | Seconds n =>
    have hs := sat_sub_one n
    have h1 := lease_pos lease hl n hlease
    have hz := halfWord_val (n.val - 1) (by have := DhcpEngineValues.u32_lt n; omega)
    refine ⟨wire_le n (halfWord (n.val - 1)) (by rw [hz]; omega),
      wire_le n _ (by omega), fun ⟨x, y, _, ⟨_, hxy⟩⟩ => ?_⟩
    have hn1 : 2 ≤ n.val := by
      cases x <;> cases y <;> simp [timesB, eighthsOf, beforeN] at hxy
      all_goals omega
    simp [leaseHalfOf, fallbackT2Of, timesB, eighthsOf, beforeN, hs, hz]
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
    (∀ t, timersFitOf lease a b c1 c2 = some t → FitOk lease a b c1 c2 t.t1 t.t2) ∧
      (FitE lease a b c1 c2 → (timersFitOf lease a b c1 c2).isSome = true) := by
  by_cases h1 : (c1 && a.value.isNone) = true
  · have e : timersFitOf lease a b c1 c2 = none := by
      unfold timersFitOf
      simp only [h1, ↓reduceIte]
    rw [e]
    refine ⟨(fun t ht => by cases ht), fun hfe => ?_⟩
    obtain ⟨hw⟩ := hfe
    exfalso
    apply nonempty_of a c1 hw.v1 hw.ok.adm1 hw.ok.some1
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h1
    exact h1
  have hn1 : ¬ (c1 = true ∧ a.value = none) := by
    intro ⟨hc, hv⟩; simp [hc, hv] at h1
  by_cases h2 : (c2 && b.value.isNone) = true
  · have e : timersFitOf lease a b c1 c2 = none := by
      unfold timersFitOf
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
    rw [e]
    refine ⟨(fun t ht => by cases ht), fun hfe => ?_⟩
    obtain ⟨hw⟩ := hfe
    exfalso
    apply nonempty_of b c2 hw.v2 hw.ok.adm2 hw.ok.some2
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h2
    exact h2
  have hn2 : ¬ (c2 = true ∧ b.value = none) := by
    intro ⟨hc, hv⟩; simp [hc, hv] at h2
  have hA0 := adm_fixed a c1 hwa hn1
  have hB0 := adm_fixed b c2 hwb hn2
  have hs1 := some_fixed a c1 hn1
  have hs2 := some_fixed b c2 hn2
  by_cases ht : timesB lease (pickT c1 a.value) (pickT c2 b.value) = true
  · have e : timersFitOf lease a b c1 c2 =
        some (carry (pickT c1 a.value) (pickT c2 b.value)) := by
      unfold timersFitOf
      simp only [h1, h2, ht, Bool.false_eq_true, ↓reduceIte]
    rw [e]
    exact ⟨fun t he => by
      cases he; exact { adm1 := hA0, adm2 := hB0, some1 := hs1, some2 := hs2, fit := ht },
      fun _ => rfl⟩
  have e : timersFitOf lease a b c1 c2 =
      if timesB lease (fitU1 lease a b c1 c2) (fitU2 lease a b c1 c2) = true then
        some (carry (fitU1 lease a b c1 c2) (fitU2 lease a b c1 c2))
      else none := by
    unfold timersFitOf
    simp only [h1, h2, ht, Bool.false_eq_true, ↓reduceIte]
  rw [e]
  cases hF1 : (c1 && freeB a) with
  | false =>
    have hu1 : fitU1 lease a b c1 c2 = pickT c1 a.value := by
      simp only [fitU1, hF1, Bool.false_eq_true, ↓reduceIte]
    cases hF2 : (c2 && freeB b) with
    | false =>
      have hu2 : fitU2 lease a b c1 c2 = pickT c2 b.value := by
        simp only [fitU2, hF2, Bool.false_eq_true, ↓reduceIte]
      rw [hu1, hu2, ite_eq_right ht]
      refine ⟨(fun t he => by cases he), fun hfe => ?_⟩
      obtain ⟨hw⟩ := hfe
      have hv := hw.ok.fit
      rw [fixed_of a c1 hw.v1 hF1 hw.ok.adm1 hw.ok.some1,
        fixed_of b c2 hw.v2 hF2 hw.ok.adm2 hw.ok.some2] at hv
      exact absurd hv ht
    | true =>
      have hc2t : c2 = true := by simp at hF2; exact hF2.1
      have hfb : freeB b = true := by simp at hF2; exact hF2.2
      subst hc2t
      have hu2 : fitU2 lease a b c1 true = some (fallbackT2Of lease (pickT c1 a.value)) := by
        simp only [fitU2, hF2, ↓reduceIte, hu1]
      rw [hu1, hu2]
      obtain ⟨hdw, hdt⟩ := fallback_t2_spec lease (pickT c1 a.value) hl
      cases hfit : timesB lease (pickT c1 a.value) (some (fallbackT2Of lease (pickT c1 a.value)))
      · rw [ite_eq_right Bool.false_ne_true]
        refine ⟨(fun t he => by cases he), fun hfe => ?_⟩
        obtain ⟨hw⟩ := hfe
        have hv := hw.ok.fit
        rw [fixed_of a c1 hw.v1 hF1 hw.ok.adm1 hw.ok.some1] at hv
        cases hv2 : hw.v2 with
        | none => have := hw.ok.some2; rw [hv2] at this; cases this
        | some y =>
          have := hdt ⟨y, wire_adm b _ hwb hw.ok.adm2 y hv2, hv2 ▸ hv⟩
          rw [hfit] at this; cases this
      · rw [ite_eq_left rfl]
        exact ⟨fun t he => by
          cases he
          exact { adm1 := hA0, adm2 := Or.inr ⟨hfb, hdw⟩, some1 := hs1, some2 := rfl, fit := hfit },
          fun _ => rfl⟩
  | true =>
    have hc1t : c1 = true := by simp at hF1; exact hF1.1
    have hfa : freeB a = true := by simp at hF1; exact hF1.2
    subst hc1t
    have hu1 : fitU1 lease a b true c2 = some (fallbackT1Of lease c2 b) := by
      simp only [fitU1, hF1, ↓reduceIte]
    cases hF2 : (c2 && freeB b) with
    | false =>
      have hu2 : fitU2 lease a b true c2 = pickT c2 b.value := by
        simp only [fitU2, hF2, Bool.false_eq_true, ↓reduceIte]
      rw [hu1, hu2]
      obtain ⟨hdw, hdt⟩ := fallback_t1_spec lease c2 b hl hF2
      cases hfit : timesB lease (some (fallbackT1Of lease c2 b)) (pickT c2 b.value)
      · rw [ite_eq_right Bool.false_ne_true]
        refine ⟨(fun t he => by cases he), fun hfe => ?_⟩
        obtain ⟨hw⟩ := hfe
        have hv := hw.ok.fit
        rw [fixed_of b c2 hw.v2 hF2 hw.ok.adm2 hw.ok.some2] at hv
        cases hv1 : hw.v1 with
        | none => have := hw.ok.some1; rw [hv1] at this; cases this
        | some x =>
          have := hdt ⟨x, wire_adm a _ hwa hw.ok.adm1 x hv1, hv1 ▸ hv⟩
          rw [hfit] at this; cases this
      · rw [ite_eq_left rfl]
        exact ⟨fun t he => by
          cases he
          exact { adm1 := Or.inr ⟨hfa, hdw⟩, adm2 := hB0, some1 := rfl, some2 := hs2, fit := hfit },
          fun _ => rfl⟩
    | true =>
      have hc2t : c2 = true := by simp at hF2; exact hF2.1
      have hfb : freeB b = true := by simp at hF2; exact hF2.2
      subst hc2t
      have hu2 : fitU2 lease a b true true =
          some (fallbackT2Of lease (some (fallbackT1Of lease true b))) := by
        simp only [fitU2, hF2, ↓reduceIte, hu1]
      rw [hu1, hu2]
      obtain ⟨hw1, hw2, hdt⟩ := fallback_both_spec lease b hl hfb
      cases hfit : timesB lease (some (fallbackT1Of lease true b))
          (some (fallbackT2Of lease (some (fallbackT1Of lease true b))))
      · rw [ite_eq_right Bool.false_ne_true]
        refine ⟨(fun t he => by cases he), fun hfe => ?_⟩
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
      · rw [ite_eq_left rfl]
        exact ⟨fun t he => by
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
    ⟨{ v1 := v1, v2 := v2, ok := { adm1 := ha, adm2 := hb, some1 := rfl, some2 := rfl, fit := ht }
        }⟩
  cases h1 : v1.isSome <;> cases h2 : v2.isSome <;> rw [h1, h2] at hf
  · simp [rankN]
  · exact h01 hf
  · exact h10 hf
  · exact h11 hf

theorem lt_u32 (x y : U32) : x < y ↔ x.val < y.val := UScalar.lt_equiv x y

/-- `choose_timers`: on a lease of at least a second, values a reply may
carry that meet `ServerTimesMust`, ranked at least as high as any other. -/
theorem choose_spec (lease : Duration) (a b : server.select.Timer) (hl : lease ≠ .Seconds 0#u32)
    (hwa : ∀ d, a.value = some d → Wire d) (hwb : ∀ d, b.value = some d → Wire d) :
    ∃ tm, server.receive.choose_timers lease a b = ok tm ∧ ChosenOk lease a b tm := by
  refine ⟨_, choose_timers_eq lease a b, ?_⟩
  obtain ⟨hs1, hc1⟩ := timers_fit_spec lease a b false true hl hwa hwb
  obtain ⟨hs2, hc2⟩ := timers_fit_spec lease a b true false hl hwa hwb
  obtain ⟨hs3, hc3⟩ := timers_fit_spec lease a b true true hl hwa hwb
  have hR1v := rankWord_val a b false true
  have hR2v := rankWord_val a b true false
  have hR3v := rankWord_val a b true true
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
  have g1 : rankWord a b false true > 0#u32 := (lt_u32 _ _).2 (by rw [hz]; omega)
  have g31 : rankWord a b true true > rankWord a b false true := (lt_u32 _ _).2 (by omega)
  have g32 : rankWord a b true true > rankWord a b true false := (lt_u32 _ _).2 (by omega)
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
  -- the choices
  unfold chooseOf choiceT1 choiceT2 noTimers
  rcases ho1 : timersFitOf lease a b false true with _ | t1 <;>
    rcases ho2 : timersFitOf lease a b true false with _ | t2 <;>
    rcases ho3 : timersFitOf lease a b true true with _ | t3 <;>
    simp only [g1, ↓reduceIte]
  · exact {
      adm1 := trivial, adm2 := trivial, fit := neither_ok lease hl,
      best := best_of lease a b _
        (fun h => (hn ho1 (hc1 h)).elim) (fun h => (hn ho2 (hc2 h)).elim)
        (fun h => (hn ho3 (hc3 h)).elim) }
  · have g3 : rankWord a b true true > 0#u32 := (lt_u32 _ _).2 (by rw [hz]; omega)
    simp only [g3, ↓reduceIte]
    exact ok_of t3 true true (hs3 t3 ho3) (fun _ => by omega) (fun _ => by omega)
      (fun _ => by omega)
  · have g2 : rankWord a b true false > 0#u32 := (lt_u32 _ _).2 (by rw [hz]; omega)
    simp only [g2, ↓reduceIte]
    exact ok_of t2 true false (hs2 t2 ho2) (fun h => (hn ho1 (hc1 h)).elim)
      (fun _ => by omega) (fun h => (hn ho3 (hc3 h)).elim)
  · have g2 : rankWord a b true false > 0#u32 := (lt_u32 _ _).2 (by rw [hz]; omega)
    simp only [g2, g32, ↓reduceIte]
    exact ok_of t3 true true (hs3 t3 ho3) (fun _ => by omega) (fun _ => by omega)
      (fun _ => by omega)
  · exact ok_of t1 false true (hs1 t1 ho1) (fun _ => by omega)
      (fun h => (hn ho2 (hc2 h)).elim) (fun h => (hn ho3 (hc3 h)).elim)
  · simp only [g31, ↓reduceIte]
    exact ok_of t3 true true (hs3 t3 ho3) (fun _ => by omega) (fun _ => by omega)
      (fun _ => by omega)
  · by_cases hc : rankWord a b true false > rankWord a b false true
    · have hc' := (lt_u32 _ _).1 hc
      simp only [hc, ↓reduceIte]
      exact ok_of t2 true false (hs2 t2 ho2) (fun _ => by omega) (fun _ => by omega)
        (fun h => (hn ho3 (hc3 h)).elim)
    · have hc' : ¬ (rankWord a b false true).val < (rankWord a b true false).val :=
        fun h => hc ((lt_u32 _ _).2 h)
      simp only [hc, ↓reduceIte]
      exact ok_of t1 false true (hs1 t1 ho1) (fun _ => by omega) (fun _ => by omega)
        (fun h => (hn ho3 (hc3 h)).elim)
  · by_cases hc : rankWord a b true false > rankWord a b false true
    · simp only [hc, g32, ↓reduceIte]
      exact ok_of t3 true true (hs3 t3 ho3) (fun _ => by omega) (fun _ => by omega)
        (fun _ => by omega)
    · simp only [hc, g31, ↓reduceIte]
      exact ok_of t3 true true (hs3 t3 ho3) (fun _ => by omega) (fun _ => by omega)
        (fun _ => by omega)

end DhcpServerChoose

end
