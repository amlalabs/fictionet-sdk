import FictionetEngineDns
import DnsEngine.Effect.Lib.Bind
import Library

/-! # `responder::rate::credit` and `debit`, the one place proofs read them

A reply to a network is counted on its account in two steps: `credit` adds what the account earned since its last reply, `debit` takes one
credit off. `count_ok` says what the two do together. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open responder.rate (Account Config Verdict)

set_option autoImplicit false

namespace DnsEffect.Responder.Rate

/-- An account that a rate limit with these settings can have: it owes no more than it earns in the window, and it is never quite full, since
it is debited by one after each credit. -/
structure Sound (settings : Config) (account : Account) : Prop where
  owes : -(settings.responses_per_second.val * settings.window_s.val : Int) ≤ account.balance.val
  below : account.balance.val < settings.responses_per_second.val
  slipped : settings.slip.val ≠ 0 → account.slipped.val < settings.slip.val

/-- The reply was counted on a full account, at the second `now`. -/
structure Full (settings : Config) (now : Nat) (verdict : Verdict) (new : Account) : Prop where
  sent : verdict = .Send
  balance : new.balance.val = settings.responses_per_second.val - 1
  second : new.second.val = now
  sound : Sound settings new

/-- The reply was counted on the account `old` after it became full again: the clock went on since its last reply, or went back by more than 5
seconds. -/
structure Refilled (settings : Config) (old : Account) (now : Nat) (verdict : Verdict) (new : Account) : Prop
    extends Full settings now verdict new where
  moved : old.second.val < now ∨ now + 5 < old.second.val

/-- What `debit` makes of an account with so many credits, after so many replies since the last truncated one. The reply goes whole if there is a
credit for it. -/
structure Debited (settings : Config) (credits : Int) (slipped : Nat) (verdict : Verdict) (new : Account) : Prop where
  debit : credits - 1 ≤ new.balance.val
  sent : verdict = .Send → new.balance.val = credits - 1 ∧ 0 ≤ new.balance.val
  held : verdict ≠ .Send → new.balance.val < 0
  drops : settings.slip.val = 0 → verdict ≠ .Slip
  slips : settings.slip.val ≠ 0 → verdict ≠ .Send → (verdict = .Slip ↔ slipped = 0) ∧ new.slipped.val = (slipped + 1) % settings.slip.val

/-- The reply was counted on the account `old`, which earned the rate for each second since its last reply. A clock that went back by at most 5
seconds counts as standing still. -/
structure Earned (settings : Config) (old : Account) (now : Nat) (verdict : Verdict) (new : Account) : Prop where
  second : new.second.val = max old.second.val now
  back : old.second.val ≤ now + 5
  sound : Sound settings new
  debited : Debited settings (old.balance.val + settings.responses_per_second.val * (new.second.val - old.second.val)) old.slipped.val verdict new

/-- An account just made for a prefix is full. -/
def Fresh (settings : Config) (now : Nat) (account : Account) : Prop :=
  account.balance.val = settings.responses_per_second.val ∧ account.second.val = now ∧ account.slipped.val = 0

/-- What an account earns in some seconds. -/
theorem earned_nonneg (settings : Config) {seconds : Int} (some : 0 ≤ seconds) : 0 ≤ (settings.responses_per_second.val : Int) * seconds :=
  Int.mul_nonneg (Int.natCast_nonneg _) some

/-- No product of a rate and a count of seconds that is not more than the largest window comes near the ends of an `i64`. -/
private theorem small (rate : U32) {seconds : Nat} (few : seconds ≤ 3600) : rate.val * seconds ≤ 2 ^ 44 := by
  have := Nat.mul_le_mul rate.hBounds.le few
  scalar_tac

/-- The value of a number that fits an `i64`, as one. -/
theorem signed_val {ty : UScalarTy} (value : UScalar ty) (fits : value.val ≤ I64.max) : (UScalar.hcast .I64 value : I64).val = value.val := by
  simpa [lift] using UScalar.hcast_inBounds_spec .I64 value (by scalar_tac)

private theorem credit_spec {settings : Config} (window : 1 ≤ settings.window_s.val ∧ settings.window_s.val ≤ 3600)
    (old : Account) (now : U64) (sound : Fresh settings now.val old ∨ Sound settings old) :
    responder.rate.credit old settings now ⦃ new => new.prefix = old.prefix ∧ new.turn = old.turn ∧
      (Fresh settings now.val new ∧ (Fresh settings now.val old ∨ Sound settings old ∧ (old.second.val < now.val ∨ now.val + 5 < old.second.val)) ∨
        Sound settings old ∧ new.balance.val < settings.responses_per_second.val ∧ new.slipped = old.slipped ∧
        new.second.val = max old.second.val now.val ∧ old.second.val ≤ now.val + 5 ∧
        new.balance.val = old.balance.val + settings.responses_per_second.val * (new.second.val - old.second.val)) ⦄ := by
  have rate := signed_val settings.responses_per_second (by scalar_tac)
  have apart := Library.u64_saturating_sub_val now old.second
  have behind := Library.u64_saturating_sub_val old.second now
  simp only [responder.rate.credit, responder.rate.signed, bind_ok, lift]
  split
  · rename_i back
    simp [responder.rate.STEP_BACK_S] at back
    exact (WP.spec_ok _).mpr ⟨rfl, rfl, .inl ⟨⟨rate, rfl, rfl⟩, sound.imp_right fun sound => ⟨sound, .inr (by omega)⟩⟩⟩
  · split
    · rename_i age
      simp at age
      exact (WP.spec_ok _).mpr ⟨rfl, rfl, .inl ⟨⟨rate, rfl, rfl⟩, sound.imp_right fun sound => ⟨sound, .inl (by omega)⟩⟩⟩
    · rename_i back age
      simp [responder.rate.STEP_BACK_S] at back age
      have earns := signed_val (core.num.U64.saturating_sub now old.second) (by scalar_tac)
      have most := small settings.responses_per_second (seconds := (core.num.U64.saturating_sub now old.second).val) (by omega)
      have owed := small settings.responses_per_second window.2
      have range : -2 ^ 44 ≤ old.balance.val ∧ old.balance.val ≤ settings.responses_per_second.val := by
        rcases sound with fresh | sound
        · exact ⟨by rw [fresh.1]; omega, fresh.1.le⟩
        · exact ⟨by have := sound.owes; omega, sound.below.le⟩
      step*
      · scalar_tac
      · rename_i full
        rcases sound with fresh | sound
        · exact .inl ⟨⟨rate, show i1.val = now.val by have := fresh.2.1; omega, rfl⟩, .inl fresh⟩
        · have := sound.below
          have : (core.num.U64.saturating_sub now old.second).val ≠ 0 := fun none => by
            simp only [ge_iff_le, IScalar.le_equiv, i4_post, i3_post, rate, earns, none] at full
            omega
          exact .inl ⟨⟨rate, show i1.val = now.val by omega, rfl⟩, .inr ⟨sound, .inl (by omega)⟩⟩
      · rename_i short
        simp only [ge_iff_le, not_le, IScalar.lt_equiv, rate] at short
        rcases sound with fresh | sound
        · have := fresh.1
          have := earned_nonneg settings (Int.natCast_nonneg (now.val - old.second.val))
          rw [i4_post, i3_post, rate, earns, apart] at short
          omega
        · refine .inr ⟨sound, short, by omega, by omega, ?_⟩
          simp only [i4_post, i3_post, rate, earns, i1_post]
          push_cast
          ring

private theorem debit_spec {settings : Config} (limited : settings.responses_per_second.val ≠ 0)
    (window : 1 ≤ settings.window_s.val ∧ settings.window_s.val ≤ 3600) (old : Account)
    (low : -(settings.responses_per_second.val * settings.window_s.val : Int) ≤ old.balance.val)
    (slipped : settings.slip.val ≠ 0 → old.slipped.val < settings.slip.val) :
    responder.rate.debit old settings ⦃ (verdict, new) => new.prefix = old.prefix ∧ new.turn = old.turn ∧ new.second = old.second ∧
      -(settings.responses_per_second.val * settings.window_s.val : Int) ≤ new.balance.val ∧
      new.balance.val ≤ max (old.balance.val - 1) (-1) ∧
      (settings.slip.val ≠ 0 → new.slipped.val < settings.slip.val) ∧
      Debited settings old.balance.val old.slipped.val verdict new ⦄ := by
  have most := small settings.responses_per_second window.2
  have some : 0 < settings.responses_per_second.val * settings.window_s.val := Nat.mul_pos (by omega) (by omega)
  have rate := signed_val settings.responses_per_second (by scalar_tac)
  have seconds := signed_val settings.window_s (by scalar_tac)
  simp only [responder.rate.debit, responder.rate.signed, bind_ok]
  step*
  · exact ⟨by scalar_tac, by scalar_tac, slipped, by constructor <;> simp <;> scalar_tac⟩
  · rw [rate, seconds] at i3_post
    have next : settings.slip.val ≠ 0 → (old.slipped.val + 1) % settings.slip.val =
        if settings.slip.val ≤ old.slipped.val + 1 then 0 else old.slipped.val + 1 := fun slipping => by
      have := slipped slipping
      split
      · rw [show old.slipped.val + 1 = settings.slip.val by omega, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    split <;> step* <;> try (split <;> step*)
    all_goals exact ⟨by scalar_tac, by scalar_tac, by scalar_tac, by constructor <;> grind⟩

/-- What the rate limit makes of one account for a reply at the second `now`. -/
theorem count_ok {settings : Config} (limited : settings.responses_per_second.val ≠ 0)
    (window : 1 ≤ settings.window_s.val ∧ settings.window_s.val ≤ 3600) (old : Account) (now : U64)
    (sound : Fresh settings now.val old ∨ Sound settings old) :
    ∃ mid verdict new, responder.rate.credit old settings now = ok mid ∧ responder.rate.debit mid settings = ok (verdict, new) ∧
      new.prefix = old.prefix ∧ new.turn = old.turn ∧
        (Fresh settings now.val old ∧ Full settings now.val verdict new ∨
          Sound settings old ∧ (Refilled settings old now.val verdict new ∨ Earned settings old now.val verdict new)) := by
  obtain ⟨mid, credited, isPrefix, isTurn, mid_⟩ := Lib.ok_of_spec (credit_spec window old now sound)
  have low : -(settings.responses_per_second.val * settings.window_s.val : Int) ≤ mid.balance.val := by
    rcases mid_ with ⟨fresh, -⟩ | ⟨sound, -, -, second, -, balance⟩
    · have := earned_nonneg settings (Int.natCast_nonneg settings.window_s.val)
      have := fresh.1
      omega
    · have := earned_nonneg settings (seconds := mid.second.val - old.second.val) (by omega)
      have := sound.owes
      omega
  have fits : settings.slip.val ≠ 0 → mid.slipped.val < settings.slip.val := fun some => by
    rcases mid_ with ⟨fresh, -⟩ | ⟨sound, -, same, -⟩
    · have := fresh.2.2
      omega
    · exact same ▸ sound.slipped some
  obtain ⟨⟨verdict, new⟩, debited, isPrefix', isTurn', second, owes, most, slipped, new_⟩ := Lib.ok_of_spec (debit_spec limited window mid low fits)
  have sound' : Sound settings new := by
    refine ⟨owes, ?_, slipped⟩
    have := mid_.elim (fun ⟨fresh, _⟩ => fresh.1.le) fun ⟨_, short, _⟩ => short.le
    omega
  refine ⟨mid, verdict, new, credited, debited, isPrefix'.trans isPrefix, isTurn'.trans isTurn, ?_⟩
  rcases mid_ with ⟨fresh, was⟩ | ⟨sound, -, same, isSecond, back, balance⟩
  · have := fresh.1
    have sent : verdict = .Send := by
      by_contra held
      have := new_.held held
      have := new_.debit
      omega
    have full : Full settings now.val verdict new := ⟨sent, by rw [(new_.sent sent).1, fresh.1], by rw [second, fresh.2.1], sound'⟩
    exact was.imp (⟨·, full⟩) fun ⟨sound, moved⟩ => ⟨sound, .inl ⟨full, moved⟩⟩
  · refine .inr ⟨sound, .inr ⟨by rw [second, isSecond], back, sound', ?_⟩⟩
    rwa [second, ← balance, ← same]

end DnsEffect.Responder.Rate
