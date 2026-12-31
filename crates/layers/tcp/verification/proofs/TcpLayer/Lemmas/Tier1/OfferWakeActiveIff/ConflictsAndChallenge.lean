import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff.ReportsAndUrgent
import TcpLayer.Effect.Tcp.SameEnds

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTier1

open TcpLayerUser (connSynTimestampOffer syn_timestamp_offer_readback)


open OfferWakeInternal

variable {M Bf Rn Rw Ow : Type}

theorem connect_conflicts_loop_iff
    (mem : memory.Memory M Bf Rn Rw Ow) (t : Rw) (skip : Usize) (ends : conn.Ends)
    (count : Usize)
    (hrows : ∀ j : Usize, j.val < count.val → j ≠ skip →
      ∃ o, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t j = ok o)
    (k : Nat) :
    ∀ i : Usize, count.val - i.val ≤ k →
      ∃ b : Bool, Tcp.connect_conflicts_loop mem t skip ends count i = ok b ∧
        (b = true ↔ ∃ j : Usize, i.val ≤ j.val ∧ j.val < count.val ∧ j ≠ skip ∧
          ∃ r : conn.Conn Bf Rn,
            mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t j = ok (some r) ∧
            r.incarnation.state ≠ .Closed ∧ r.incarnation.state ≠ .Listen ∧ r.incarnation.ends = ends) := by
  induction k with
  | zero =>
    intro i hk
    rw [TcpEffect.Tcp.connect_conflicts_loop_eq]
    have hnot : ¬ (i < count) := by
      intro hlt; have : i.val < count.val := hlt; omega
    rw [ite_eq_right hnot]
    refine ⟨false, rfl, ?_⟩
    constructor
    · intro hf; cases hf
    · rintro ⟨j, hij, hjc, _⟩; omega
  | succ k ih =>
    intro i hk
    rw [TcpEffect.Tcp.connect_conflicts_loop_eq]
    by_cases hlt : i < count
    · rw [ite_eq_left hlt]
      have hlt_v : i.val < count.val := hlt
      have hsucc : ∃ i1 : Usize, i + 1#usize = ok i1 ∧ i1.val = i.val + 1 := by
        obtain ⟨i1, hi1, hi1_v⟩ := ok_of_spec
          (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
        exact ⟨i1, hi1, by simpa using hi1_v⟩
      obtain ⟨i1, hi1, hi1_v⟩ := hsucc
      by_cases hne : i != skip
      · rw [ite_eq_left hne]
        have hne' : i ≠ skip := by
          intro heq; subst heq; simp at hne
        obtain ⟨o, ho⟩ := hrows i hlt_v hne'
        rw [ho, bind_ok]
        cases o with
        | none =>
          dsimp only
          rw [hi1, bind_ok]
          obtain ⟨b, hb, hiff⟩ := ih i1 (by omega)
          refine ⟨b, hb, ?_⟩
          rw [hiff]
          constructor
          · rintro ⟨j, hij, hjc, hjs, r, hr, h1, h2, h3⟩
            exact ⟨j, by omega, hjc, hjs, r, hr, h1, h2, h3⟩
          · rintro ⟨j, hij, hjc, hjs, r, hr, h1, h2, h3⟩
            by_cases heq : j = i
            · subst heq; rw [ho] at hr; exact absurd (ok_inj hr) (by simp)
            · have hne_v : j.val ≠ i.val := fun hv => heq (UScalar.eq_of_val_eq hv)
              exact ⟨j, by omega, hjc, hjs, r, hr, h1, h2, h3⟩
        | some r =>
          dsimp only
          obtain ⟨se, hse_eq, hse_iff⟩ := TcpEffect.same_ends_spec r.incarnation.ends ends
          cases hst : r.incarnation.state
          all_goals
            simp only [bind_ok, hse_eq]
          · -- Closed
            simp only [not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true,
              ↓reduceIte, hi1, bind_ok]
            obtain ⟨b, hb, hiff⟩ := ih i1 (by omega)
            refine ⟨b, hb, ?_⟩
            rw [hiff]
            constructor
            · rintro ⟨j, hij, hjc, hjs, r', hr', h1, h2, h3⟩
              exact ⟨j, by omega, hjc, hjs, r', hr', h1, h2, h3⟩
            · rintro ⟨j, hij, hjc, hjs, r', hr', h1, h2, h3⟩
              by_cases heq : j = i
              · subst heq; rw [ho] at hr'
                have hrr := Option.some.inj (ok_inj hr')
                subst hrr; exact absurd hst h1
              · have hne_v : j.val ≠ i.val := fun hv => heq (UScalar.eq_of_val_eq hv)
                exact ⟨j, by omega, hjc, hjs, r', hr', h1, h2, h3⟩
          · -- Listen
            simp only [not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true,
              ↓reduceIte, hi1, bind_ok]
            obtain ⟨b, hb, hiff⟩ := ih i1 (by omega)
            refine ⟨b, hb, ?_⟩
            rw [hiff]
            constructor
            · rintro ⟨j, hij, hjc, hjs, r', hr', h1, h2, h3⟩
              exact ⟨j, by omega, hjc, hjs, r', hr', h1, h2, h3⟩
            · rintro ⟨j, hij, hjc, hjs, r', hr', h1, h2, h3⟩
              by_cases heq : j = i
              · subst heq; rw [ho] at hr'
                have hrr := Option.some.inj (ok_inj hr')
                subst hrr; exact absurd hst h2
              · have hne_v : j.val ≠ i.val := fun hv => heq (UScalar.eq_of_val_eq hv)
                exact ⟨j, by omega, hjc, hjs, r', hr', h1, h2, h3⟩
          all_goals
            simp only [Bool.false_eq_true, not_false_eq_true, decide_true, Bool.true_and]
            cases hse : se
            · simp only [Bool.false_eq_true, ↓reduceIte, hi1, bind_ok]
              obtain ⟨b, hb, hiff⟩ := ih i1 (by omega)
              refine ⟨b, hb, ?_⟩
              rw [hiff]
              constructor
              · rintro ⟨j, hij, hjc, hjs, r', hr', h1, h2, h3⟩
                exact ⟨j, by omega, hjc, hjs, r', hr', h1, h2, h3⟩
              · rintro ⟨j, hij, hjc, hjs, r', hr', h1, h2, h3⟩
                by_cases heq : j = i
                · subst heq; rw [ho] at hr'
                  have hrr := Option.some.inj (ok_inj hr')
                  subst hrr
                  have hst' := hse_iff.mpr h3
                  rw [hse] at hst'; cases hst'
                · have hne_v : j.val ≠ i.val := fun hv => heq (UScalar.eq_of_val_eq hv)
                  exact ⟨j, by omega, hjc, hjs, r', hr', h1, h2, h3⟩
            · simp only [↓reduceIte]
              refine ⟨true, rfl, ?_⟩
              constructor
              · intro _
                refine ⟨i, Nat.le_refl _, hlt_v, hne', r, ho, ?_, ?_, hse_iff.mp hse⟩
                · rw [hst]; intro hc; cases hc
                · rw [hst]; intro hl; cases hl
              · intro _; rfl
      · rw [ite_eq_right hne, hi1, bind_ok]
        have heq_skip : i = skip := UScalar.eq_of_val_eq (by simpa using hne)
        obtain ⟨b, hb, hiff⟩ := ih i1 (by omega)
        refine ⟨b, hb, ?_⟩
        rw [hiff]
        constructor
        · rintro ⟨j, hij, hjc, hjs, r, hr, h1, h2, h3⟩
          exact ⟨j, by omega, hjc, hjs, r, hr, h1, h2, h3⟩
        · rintro ⟨j, hij, hjc, hjs, r, hr, h1, h2, h3⟩
          have hne_v : j.val ≠ i.val :=
            fun hv => hjs (by rw [← heq_skip]; exact UScalar.eq_of_val_eq hv)
          exact ⟨j, by omega, hjc, hjs, r, hr, h1, h2, h3⟩
    · rw [ite_eq_right hlt]
      refine ⟨false, rfl, ?_⟩
      constructor
      · intro hf; cases hf
      · rintro ⟨j, hij, hjc, _⟩
        have : ¬ (i.val < count.val) := hlt; omega

/-! ## Gap 6: Challenge-ACK throttling & TIME-WAIT SYN reuse (RFC 5961 / 6191 / MAY-2) -/

/-- RFC 5961 §7 (`TcpProtoSpec.ChallengeOk`) with per-connection invalid/challenge
ACK pacing (`conn.INVALID_RATELIMIT_MS`): `conn.Conn.owe_challenge_ack` leaves the
row unchanged when within the 500 ms pacing interval; otherwise it refreshes
`recv_cold.invalid_ack_at` to `now`, rolls the fixed challenge window on first use
or after `challenge_interval_ms`, and increments `challenge.count` and sets
`ack_owed = true` iff the effective count is strictly below `challenge_limit`. -/
theorem owe_challenge_ack_rfc {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E)
    (h : conn.Conn.owe_challenge_ack iR iM eR eM c = ok c') :
    let paced : Bool :=
      decide (c.incarnation.recv_cold.invalid_ack_at.val ≤ c.now.val ∧
        c.now.val - c.incarnation.recv_cold.invalid_ack_at.val < conn.INVALID_RATELIMIT_MS.val)
    let rollover : Bool :=
      decide (c.incarnation.challenge.count = 0#u32) ||
        decide (c.settings.challenge_interval_ms.val ≤ c.now.val - c.incarnation.challenge.window_ms.val)
    let effCount : Nat := if rollover then 0 else c.incarnation.challenge.count.val
    let effWin : U64 := if rollover then c.now else c.incarnation.challenge.window_ms
    (paced = true → c' = c) ∧
    (paced = false →
      c'.incarnation.recv_cold.invalid_ack_at = c.now ∧
      c'.incarnation.challenge.window_ms = effWin ∧
      (effCount < c.settings.challenge_limit.val →
        c'.incarnation.ack_owed = true ∧ c'.incarnation.challenge.count.val = effCount + 1) ∧
      (c.settings.challenge_limit.val ≤ effCount →
        c'.incarnation.ack_owed = c.incarnation.ack_owed ∧ c'.incarnation.challenge.count.val = effCount)) ∧
    (∀ cfg : TcpProtoSpec.LocalConfig, cfg.ackThrottle = true →
      TcpProtoSpec.ChallengeOk cfg (paced || decide (c.settings.challenge_limit.val ≤ effCount))
        (if !paced && decide (effCount < c.settings.challenge_limit.val) then .replyAck else .dropSilent)) := by
  dsimp only
  rw [TcpEffect.owe_challenge_ack_eq] at h
  obtain rfl := ok_inj h
  have hp_eq : TcpEffect.invalidAckWithinPace c =
      decide (c.incarnation.recv_cold.invalid_ack_at.val ≤ c.now.val ∧
        c.now.val - c.incarnation.recv_cold.invalid_ack_at.val < conn.INVALID_RATELIMIT_MS.val) := rfl
  have hr_eq : TcpEffect.challengeWindowRolls c =
      (decide (c.incarnation.challenge.count = 0#u32) ||
        decide (c.settings.challenge_interval_ms.val ≤ c.now.val - c.incarnation.challenge.window_ms.val)) := rfl
  have hcnt_val : (TcpEffect.challengeEffCountU32 c).val =
      (if TcpEffect.challengeWindowRolls c then 0 else c.incarnation.challenge.count.val) := by
    unfold TcpEffect.challengeEffCountU32
    cases TcpEffect.challengeWindowRolls c <;> rfl
  have hchal : ∀ cfg : TcpProtoSpec.LocalConfig, cfg.ackThrottle = true →
      TcpProtoSpec.ChallengeOk cfg
        (TcpEffect.invalidAckWithinPace c ||
          decide (c.settings.challenge_limit.val ≤
            (if TcpEffect.challengeWindowRolls c then 0 else c.incarnation.challenge.count.val)))
        (if !TcpEffect.invalidAckWithinPace c &&
            decide ((if TcpEffect.challengeWindowRolls c then 0 else c.incarnation.challenge.count.val) <
              c.settings.challenge_limit.val)
          then .replyAck else .dropSilent) := by
    intro cfg hth
    unfold TcpProtoSpec.ChallengeOk
    cases hp : TcpEffect.invalidAckWithinPace c
    · simp only [Bool.false_or, Bool.not_false, Bool.true_and]
      by_cases hlt' : (if TcpEffect.challengeWindowRolls c then 0 else c.incarnation.challenge.count.val) <
          c.settings.challenge_limit.val
      · simp only [hlt', decide_true, ↓reduceIte]; exact Or.inl trivial
      · simp only [hlt', decide_false, Bool.false_eq_true, ↓reduceIte]
        exact Or.inr ⟨hth, decide_eq_true (Nat.le_of_not_gt hlt'), trivial⟩
    · simp only [Bool.true_or, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact Or.inr ⟨hth, trivial, trivial⟩
  rw [← hp_eq, ← hr_eq]
  refine ⟨?_, ?_, hchal⟩
  · intro hp
    unfold TcpEffect.oweChallengeAckRow
    rw [hp]; rfl
  · intro hp
    unfold TcpEffect.oweChallengeAckRow
    rw [hp]
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hlt : TcpEffect.challengeEffCountU32 c < c.settings.challenge_limit
    · have hltV : (TcpEffect.challengeEffCountU32 c).val < c.settings.challenge_limit.val := hlt
      rw [ite_eq_left hlt]
      refine ⟨rfl, rfl, fun _ => ⟨rfl, ?_⟩, fun hge => by rw [hcnt_val] at hltV; omega⟩
      have hmax : c.settings.challenge_limit.val < 4294967296 := c.settings.challenge_limit.hBounds
      rw [core.num.U32.saturating_add_val_eq, hcnt_val]
      have h32 : UScalar.max UScalarTy.U32 = 4294967295 := by rw [UScalar.max_def]; simp [UScalarTy.numBits]
      have h1 : (1#u32).val = 1 := rfl
      rw [h32, h1]
      omega
    · have hgeV : c.settings.challenge_limit.val ≤ (TcpEffect.challengeEffCountU32 c).val := by
        have : ¬ (TcpEffect.challengeEffCountU32 c).val < c.settings.challenge_limit.val := hlt
        omega
      rw [ite_eq_right hlt]
      exact ⟨rfl, rfl, fun hlt' => by rw [hcnt_val] at hgeV; omega, fun _ => ⟨rfl, hcnt_val⟩⟩


end TcpLayerTier1
