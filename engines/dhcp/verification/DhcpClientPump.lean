import DhcpClientFire
import DhcpClientChain

/-! # The pump and the tick

`pump_spec`: the translated `pump` (three rounds of `fire`) is the whole
`ClientPump` from a state with the invariant and room in the counters
for three timer steps. Each round is `fire_spec`; a round that takes no
step ends the pump there (`ClientPump.done` or `.full`), and three rounds
that all take a step cannot happen (`no_three_timers`, since the
recommended retransmission delays are positive).

`tick_spec`: `tick ms` is `ClientAdvance ms` (RFC 2131 sections 4.1 and
4.4.5: the clock moves, then due timers run), keeping the invariant; it
refuses, with the state unchanged, exactly when a counter is past
`LIMIT` or the clock would pass it. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open TableProofs (ok_of_spec)

namespace DhcpClient

/-- `n` timer steps in a row. -/
inductive TimerSteps (c : DhcpEngineSpec.ClientConfig) (r : DhcpEngineSpec.Entropy) :
    Nat → DhcpEngineSpec.ClientState → DhcpEngineSpec.ClientState → Prop where
  | zero (a : DhcpEngineSpec.ClientState) : TimerSteps c r 0 a a
  | succ {n : Nat} {a b d : DhcpEngineSpec.ClientState} :
      DhcpEngineSpec.ClientTimer c r a b → TimerSteps c r n b d → TimerSteps c r (n + 1) a d

/-- The recommended retransmission delays are positive (RFC 2131
section 4.1: at least three seconds). -/
theorem recommended_pos (k : Nat) (w : Fin 2001) : 0 < DhcpEngineSpec.recommendedBackoff k w := by
  rw [DhcpEngineSpec.recommendedBackoff_eq, DhcpEngineSpec.retryCenter_eq]
  have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  omega

/-- No timer step is enabled: none is due, or the due one waits for room.
Then `ClientPump c r a a` for every entropy source. Every call that ends
with the pump leaves a settled state (`settled_of_pump`), and a call that
does not pump first starts the spec's transition from there. -/
def Settled (c : DhcpEngineSpec.ClientConfig) (a : DhcpEngineSpec.ClientState) : Prop :=
  DhcpEngineSpec.timerKind c a = none ∨
    (¬ DhcpEngineSpec.ClientOutputRoom c a ∧
      DhcpEngineSpec.timerKind c a ≠ some .expire ∧
      DhcpEngineSpec.timerKind c a ≠ some .candidateExpire ∧
      DhcpEngineSpec.timerKind c a ≠ some .renew ∧ DhcpEngineSpec.timerKind c a ≠ some .rebind)

theorem Settled.pump {c : DhcpEngineSpec.ClientConfig} {a : DhcpEngineSpec.ClientState}
    (h : Settled c a) (r : DhcpEngineSpec.Entropy) : DhcpEngineSpec.ClientPump c r a a := by
  rcases h with h | ⟨h1, h2, h3, h4, h5⟩
  · exact .done _ h
  · exact .full _ h1 h2 h3 h4 h5

theorem settled_of_pump {c : DhcpEngineSpec.ClientConfig} {r : DhcpEngineSpec.Entropy}
    {a b : DhcpEngineSpec.ClientState} (h : DhcpEngineSpec.ClientPump c r a b) : Settled c b := by
  induction h with
  | done _ h => exact Or.inl h
  | full _ h1 h2 h3 h4 h5 => exact Or.inr ⟨h1, h2, h3, h4, h5⟩
  | step _ _ ih => exact ih

/-- The start state is settled. -/
theorem settled_start (c : DhcpEngineSpec.ClientConfig) : Settled c {} :=
  Or.inl (by simp [DhcpEngineSpec.timerKind, DhcpEngineSpec.reached])

section Client

variable {B : Type} {OFFERS OUT : Usize} {inst : core.convert.AsRef B (Slice U8)}
  {cl : core.clone.Clone B} {msg : Received B → DhcpEngineSpec.Message}
  {c : DhcpEngineSpec.ClientConfig} {E : Type} {einst : Entropy E} {e : E}
  {r : DhcpEngineSpec.Entropy}

theorem pump_loop_zero (s : Client B OFFERS OUT) :
    Client.pump_loop inst cl einst s e 0#u8 = ok s := by
  rw [Client.pump_loop]
  simp

/-- `rounds` rounds of `fire`: the whole pump, or `rounds` timer steps.
When the choice timer is due with room, the first round is the choice of
the first acceptable offer (`FirstChoice`), and the rest goes on from it. -/
theorem pump_loop_spec (he : EntropyRel einst e r) (hf : Faithful cl msg) :
    ∀ (k : Nat) (s : Client B OFFERS OUT) (a : DhcpEngineSpec.ClientState) (rounds : U8),
      rounds.val = k → Related msg c s a → Inv msg c s a → Budget k a →
      ∃ s', Client.pump_loop inst cl einst s e rounds = ok s' ∧
        ∃ a', Related msg c s' a' ∧ Inv msg c s' a' ∧
          (DhcpEngineSpec.ClientPump c r a a' ∨ TimerSteps c r k a a') ∧
          (DhcpEngineSpec.timerKind c a = some .choose → DhcpEngineSpec.ClientOutputRoom c a →
            0 < k → ∀ m, a.offers.find? (DhcpEngineSpec.acceptableOffer c) = some m →
            DhcpEngineSpec.ClientTimer c r a (DhcpEngineSpec.chooseOffer c r a m) ∧
            (DhcpEngineSpec.ClientPump c r (DhcpEngineSpec.chooseOffer c r a m) a' ∨
              TimerSteps c r (k - 1) (DhcpEngineSpec.chooseOffer c r a m) a')) := by
  intro k
  induction k with
  | zero =>
    intro s a rounds hr h hi _
    refine ⟨s, ?_, a, h, hi, Or.inr (.zero a), fun _ _ h0 => absurd h0 (by omega)⟩
    rw [Client.pump_loop]
    have : ¬ rounds > 0#u8 := by
      intro hg; have := (UScalar.lt_equiv _ _).mp hg; simp at this; omega
    simp [this]
  | succ k ih =>
    intro s a rounds hr h hi hb
    have hpos : rounds > 0#u8 := by
      rw [gt_iff_lt, UScalar.lt_equiv]; simp; omega
    obtain ⟨b, s1, hs1, hres⟩ := fire_spec (inst := inst) (cl := cl) he hf h hi hb
    rcases hres with ⟨rfl, hss, hpump, hnot⟩ | ⟨rfl, a1, hstep, hfc, h1, hi1, hb1⟩
    · refine ⟨s, ?_, a, h, hi, Or.inl hpump, fun hk hroom _ _ _ => ?_⟩
      · rw [Client.pump_loop]
        rw [hss] at hs1
        simp only [hpos, ↓reduceIte, hs1, bind_ok]
        exact pump_loop_zero s
      · rcases hnot with hn | hn
        · rw [hk] at hn; cases hn
        · exact absurd hroom hn
    · obtain ⟨r1, hr1, hr1v⟩ := ok_of_spec (U8.sub_spec (x := rounds) (y := 1#u8)
        (by simp; omega))
      obtain ⟨s', hs', a', h', hi', hres', -⟩ :=
        ih s1 a1 r1 (by rw [hr1v.1]; simp; omega) h1 hi1 hb1
      refine ⟨s', ?_, a', h', hi', ?_, fun hk _ _ m hm => ?_⟩
      · rw [Client.pump_loop]
        simp only [hpos, ↓reduceIte, hs1, bind_ok, hr1]
        exact hs'
      · rcases hres' with hp | hs
        · exact Or.inl (.step hstep hp)
        · exact Or.inr (.succ hstep hs)
      · rw [hfc hk m hm] at hstep hres'
        exact ⟨hstep, hres'⟩

/-- `pump` is the whole `ClientPump`, keeping the invariant. -/
theorem pump_spec (he : EntropyRel einst e r) (hf : Faithful cl msg)
    {s : Client B OFFERS OUT} {a : DhcpEngineSpec.ClientState}
    (h : Related msg c s a) (hi : Inv msg c s a) (hb : Budget 3 a) :
    ∃ s', Client.pump inst cl einst s e = ok s' ∧
      ∃ a', DhcpEngineSpec.ClientPump c r a a' ∧ Related msg c s' a' ∧ Inv msg c s' a' := by
  obtain ⟨s', hs', a', h', hi', hres, -⟩ :=
    pump_loop_spec (inst := inst) he hf 3 s a 3#u8 rfl h hi hb
  refine ⟨s', hs', a', ?_, h', hi'⟩
  rcases hres with hp | hs
  · exact hp
  · exfalso
    have hpos : ∀ k w, 0 < c.retry k w := by
      intro k w; rw [h.fixed.config.retry]; exact recommended_pos k w
    rcases hs with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, -⟩⟩⟩
    exact no_three_timers hpos h1 h2 h3

/-- `pump` from a state whose choice timer is due, with room: the pump is
the choice of the first acceptable collected offer (the Rust's
`first_acceptable`), then the whole `ClientPump` from there. -/
theorem pump_chooses (he : EntropyRel einst e r) (hf : Faithful cl msg)
    {s : Client B OFFERS OUT} {a : DhcpEngineSpec.ClientState}
    (h : Related msg c s a) (hi : Inv msg c s a) (hb : Budget 3 a)
    (hk : DhcpEngineSpec.timerKind c a = some .choose)
    (hroom : DhcpEngineSpec.ClientOutputRoom c a) {m : DhcpEngineSpec.Message}
    (hm : a.offers.find? (DhcpEngineSpec.acceptableOffer c) = some m) :
    ∃ s', Client.pump inst cl einst s e = ok s' ∧
      ∃ a', DhcpEngineSpec.ClientPump c r (DhcpEngineSpec.chooseOffer c r a m) a' ∧
        Related msg c s' a' ∧ Inv msg c s' a' := by
  obtain ⟨s', hs', a', h', hi', -, hch⟩ :=
    pump_loop_spec (inst := inst) he hf 3 s a 3#u8 rfl h hi hb
  refine ⟨s', hs', a', ?_, h', hi'⟩
  obtain ⟨h0, hres⟩ := hch hk hroom (by omega) m hm
  rcases hres with hp | hs
  · exact hp
  · exfalso
    have hpos : ∀ k w, 0 < c.retry k w := by
      intro k w; rw [h.fixed.config.retry]; exact recommended_pos k w
    rcases hs with _ | ⟨h1, _ | ⟨h2, -⟩⟩
    exact no_three_timers hpos h0 h1 h2

/-- `within`: every counter is within `LIMIT`. -/
theorem within_spec (s : Client B OFFERS OUT) :
    Client.within inst cl s = ok (decide (s.now.val ≤ limit) &&
      decide (s.entropy_index.val ≤ limit) && decide (s.tries.val ≤ limit)) := by
  unfold Client.within
  simp only [limit_eq, bind_ok, UScalar.le_equiv]
  rfl

/-- Moving the clock keeps the invariant. -/
theorem Inv.advance {s : Client B OFFERS OUT} {a : DhcpEngineSpec.ClientState}
    (hi : Inv msg c s a) (t : U64) (ms : Nat) (hn : a.now + ms ≤ limit) :
    Inv msg c { s with now := t } { a with now := a.now + ms } where
  within := ⟨hn, hi.within.2.1, hi.within.2.2⟩
  started := by have := hi.started; simp only; omega
  requested := by have := hi.requested; simp only; omega
  charge := hi.charge
  facts := hi.facts
  chosen := hi.chosen
  ahead := hi.ahead
  candidate := hi.candidate

/-- `tick`: `ClientAdvance` keeping the invariant, and with it the whole
`ClientTransition` (the pump after a settled advance goes nowhere), ending
settled; or a refusal past `LIMIT` with the state unchanged. -/
theorem tick_spec (he : EntropyRel einst e r) (hf : Faithful cl msg)
    {s : Client B OFFERS OUT} {a : DhcpEngineSpec.ClientState}
    (h : Related msg c s a) (hi : Inv msg c s a) (ms : U64) :
    ∃ b s', Client.tick inst cl einst s e ms = ok (b, s') ∧
      ((b = true ∧ ∃ a', DhcpEngineSpec.ClientAdvance c r ms.val a a' ∧
          DhcpEngineSpec.ClientTransition c r a (.tick ms.val) .consumed a' ∧
          Related msg c s' a' ∧ Inv msg c s' a' ∧ Settled c a' ∧
          ∀ m, DhcpEngineSpec.timerKind c { a with now := a.now + ms.val } = some .choose →
            DhcpEngineSpec.ClientOutputRoom c { a with now := a.now + ms.val } →
            a.offers.find? (DhcpEngineSpec.acceptableOffer c) = some m →
            DhcpEngineSpec.ClientPump c r
              (DhcpEngineSpec.chooseOffer c r { a with now := a.now + ms.val } m) a') ∨
        (b = false ∧ s' = s ∧ (limit < a.now ∨ limit < a.entropyIndex ∨ limit < a.tries ∨
          limit < a.now + ms.val))) := by
  obtain ⟨xs, hq, rfl⟩ := h.queue
  unfold Client.tick
  rw [within_spec]
  simp only [bind_ok]
  by_cases hw : s.now.val ≤ limit ∧ s.entropy_index.val ≤ limit ∧ s.tries.val ≤ limit
  · obtain ⟨hn, hix, ht⟩ := hw
    simp only [hn, hix, ht, decide_true, Bool.and_self, ↓reduceIte, limit_eq, bind_ok]
    obtain ⟨d, hd, hdv⟩ := ok_of_spec (U64.sub_spec (x := 4611686018427387904#u64) (y := s.now)
      (by simp; unfold limit at hn; omega))
    simp only [hd, bind_ok]
    by_cases hms : ms > d
    · simp only [hms, ↓reduceIte]
      refine ⟨false, s, rfl, Or.inr ⟨rfl, rfl, Or.inr (Or.inr (Or.inr ?_))⟩⟩
      have := (UScalar.lt_equiv _ _).mp hms
      simp only [view]
      simp at hdv
      unfold limit at *
      omega
    · simp only [hms, ↓reduceIte]
      have hle : s.now.val + ms.val ≤ limit := by
        have : ¬ d.val < ms.val := fun hh => hms ((UScalar.lt_equiv _ _).mpr hh)
        simp at hdv; unfold limit at *; omega
      obtain ⟨t, ht', htv⟩ := ok_of_spec (U64.add_spec (x := s.now) (y := ms)
        (by unfold limit at hle; scalar_tac))
      simp only [ht', bind_ok]
      have h1 : Related msg c { s with now := t } { view msg s xs with now := s.now.val + ms.val } :=
        ⟨h.fixed, h.rows, xs, hq, by simp [view, htv, offers]⟩
      have hi1 : Inv msg c { s with now := t } { view msg s xs with now := s.now.val + ms.val } :=
        hi.advance t ms.val hle
      have hb1 : Budget 3 { view msg s xs with now := s.now.val + ms.val } :=
        budget_of_limit hle (by simpa [view] using hix) (by simpa [view] using ht)
      obtain ⟨s', hs', a', hp, h', hi'⟩ := pump_spec (inst := inst) he hf h1 hi1 hb1
      have hset := settled_of_pump hp
      have hch : ∀ m, DhcpEngineSpec.timerKind c { view msg s xs with now := s.now.val + ms.val } =
            some .choose →
          DhcpEngineSpec.ClientOutputRoom c { view msg s xs with now := s.now.val + ms.val } →
          (view msg s xs).offers.find? (DhcpEngineSpec.acceptableOffer c) = some m →
          DhcpEngineSpec.ClientPump c r (DhcpEngineSpec.chooseOffer c r
            { view msg s xs with now := s.now.val + ms.val } m) a' := by
        intro m hk hroom hm
        obtain ⟨s2, hs2, a2, hp2, h2, -⟩ := pump_chooses (inst := inst) he hf h1 hi1 hb1 hk hroom hm
        rw [hs'] at hs2
        simp only [ok.injEq] at hs2
        subst hs2
        rw [related_unique h' h2]
        exact hp2
      refine ⟨true, s', by simp [hs'], Or.inl ⟨rfl, a', .current hp,
        .step (.tick (.current hp)) (hset.pump r), h', hi', hset, hch⟩⟩
  · have hf' : (decide (s.now.val ≤ limit) && decide (s.entropy_index.val ≤ limit) &&
        decide (s.tries.val ≤ limit)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      omega
    simp only [hf', Bool.false_eq_true, ↓reduceIte]
    refine ⟨false, s, rfl, Or.inr ⟨rfl, rfl, ?_⟩⟩
    simp only [view]
    omega

end Client

end DhcpClient

#print axioms DhcpClient.pump_spec
#print axioms DhcpClient.pump_chooses
#print axioms DhcpClient.tick_spec
