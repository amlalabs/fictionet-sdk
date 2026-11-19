import DhcpClientFire
import DhcpClientChain

/-! # The pump and the tick

`pump_spec`: the translated `pump` (three rounds of `fire`) is the whole
`ClientPump` from a state with the invariant and room in the counters
for three timer steps, each choice of offer in it the first acceptable
one (`ClientPumpFirst`). Each round is `fire_spec`; a round that takes no
step ends the pump there (`ClientPump.done` or `.full`), and three rounds
that all take a step cannot happen (`no_three_timers`, since the
recommended retransmission delays are positive).

`tick_spec`: `tick ms` is `ClientAdvance ms` (RFC 2131 sections 4.1 and
4.4.5: the clock moves, then due timers run), as a `ClientPumpFirst`,
keeping the invariant; it refuses, with the state unchanged, exactly when
a counter is past `LIMIT` or the clock would pass it. -/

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

/-! ## The Rust's transitions

`ClientTimer.choose` allows any acceptable collected offer (RFC 2131
section 4.4.1 leaves the choice to the client). The Rust takes the first
acceptable one in the order collected (`FirstChoice`). `ClientPumpFirst`
is `ClientPump` with every timer step also a `FirstChoice` step, and
`ClientOperationFirst` and `ClientTransitionFirst` are `ClientOperation`
and `ClientTransition` with every pump in them a `ClientPumpFirst`. Each
implies the spec relation it narrows (`.pump`, `.op`, `.spec`). -/

section First

open DhcpEngineSpec (ClientState ClientTimer ClientPump ClientOperation
  ClientTransition ClientAction ClientObservation ClientRoom ClientInputStep ClientOutputRoom)

/-- `ClientPump` whose every choice of offer is the first acceptable one. -/
inductive ClientPumpFirst (c : DhcpEngineSpec.ClientConfig) (r : DhcpEngineSpec.Entropy) :
    ClientState → ClientState → Prop where
  | done (s : ClientState) : DhcpEngineSpec.timerKind c s = none → ClientPumpFirst c r s s
  | full (s : ClientState) : ¬ ClientOutputRoom c s →
      DhcpEngineSpec.timerKind c s ≠ some .expire → DhcpEngineSpec.timerKind c s ≠ some .candidateExpire →
      DhcpEngineSpec.timerKind c s ≠ some .renew → DhcpEngineSpec.timerKind c s ≠ some .rebind →
      ClientPumpFirst c r s s
  | step {s t u : ClientState} : ClientTimer c r s t → FirstChoice c r s t →
      ClientPumpFirst c r t u → ClientPumpFirst c r s u

theorem ClientPumpFirst.pump {c : DhcpEngineSpec.ClientConfig} {r : DhcpEngineSpec.Entropy} {a b : ClientState}
    (h : ClientPumpFirst c r a b) : ClientPump c r a b := by
  induction h with
  | done _ h => exact .done _ h
  | full _ h1 h2 h3 h4 h5 => exact .full _ h1 h2 h3 h4 h5
  | step ht _ _ ih => exact .step ht ih

/-- From a state whose choice timer is due with room, the pump starts with
the choice of the first acceptable collected offer. -/
theorem ClientPumpFirst.chooses {c : DhcpEngineSpec.ClientConfig} {r : DhcpEngineSpec.Entropy}
    {a b : ClientState} (h : ClientPumpFirst c r a b) (hk : DhcpEngineSpec.timerKind c a = some .choose)
    (hroom : ClientOutputRoom c a) {m : DhcpEngineSpec.Message}
    (hm : a.offers.find? (DhcpEngineSpec.acceptableOffer c) = some m) :
    ClientPumpFirst c r (DhcpEngineSpec.chooseOffer c r a m) b := by
  cases h with
  | done _ h => rw [hk] at h; cases h
  | full _ h => exact absurd hroom h
  | step _ hfc hp => rw [← hfc hk m hm]; exact hp

theorem Settled.pumpFirst {c : DhcpEngineSpec.ClientConfig} {a : ClientState} (h : Settled c a)
    (r : DhcpEngineSpec.Entropy) : ClientPumpFirst c r a a := by
  rcases h with h | ⟨h1, h2, h3, h4, h5⟩
  · exact .done _ h
  · exact .full _ h1 h2 h3 h4 h5

theorem settled_of_pumpFirst {c : DhcpEngineSpec.ClientConfig} {r : DhcpEngineSpec.Entropy} {a b : ClientState}
    (h : ClientPumpFirst c r a b) : Settled c b := by
  induction h with
  | done _ h => exact Or.inl h
  | full _ h1 h2 h3 h4 h5 => exact Or.inr ⟨h1, h2, h3, h4, h5⟩
  | step _ _ _ ih => exact ih

/-- `ClientOperation` with each of its pumps a `ClientPumpFirst`; the tick's
pump (`ClientAdvance.current`) runs from the state at the new time. -/
inductive ClientOperationFirst (c : DhcpEngineSpec.ClientConfig) (r : DhcpEngineSpec.Entropy) :
    ClientState → ClientAction → ClientObservation → ClientState → Prop where
  | tick {s t : ClientState} {ms : Nat} : ClientPumpFirst c r { s with now := s.now + ms } t →
      ClientOperationFirst c r s (.tick ms) .consumed t
  | receive {s t u : ClientState} {m : DhcpEngineSpec.Message} : ClientPumpFirst c r s t →
      ClientRoom c t → ClientInputStep c r t m u →
      ClientOperationFirst c r s (.receive m) .consumed u
  | fullReceive {s t : ClientState} {m : DhcpEngineSpec.Message} : ClientPumpFirst c r s t →
      ¬ ClientRoom c t → ClientOperationFirst c r s (.receive m) .blocked t
  | clear {s t : ClientState} {a : Dhcp.IPv4} {x : DhcpEngineSpec.Candidate} : ClientPumpFirst c r s t →
      t.candidate = some x → x.lease.configuration.address = a → ClientOutputRoom c t →
      ClientOperationFirst c r s (.probe a .clear) .consumed (DhcpEngineSpec.bindClient c t x.lease)
  | conflict {s t : ClientState} {a : Dhcp.IPv4} {x : DhcpEngineSpec.Candidate} : ClientPumpFirst c r s t →
      t.candidate = some x → x.lease.configuration.address = a → ClientOutputRoom c t →
      ClientOperationFirst c r s (.probe a .inUse) .consumed
        (DhcpEngineSpec.declineClient c r t x.lease)
  | fullProbe {s t : ClientState} {a : Dhcp.IPv4} {result : DhcpEngineSpec.ProbeResult}
      {x : DhcpEngineSpec.Candidate} :
      ClientPumpFirst c r s t → t.candidate = some x → x.lease.configuration.address = a →
      ¬ ClientOutputRoom c t → ClientOperationFirst c r s (.probe a result) .blocked t
  | staleProbe {s t : ClientState} {a : Dhcp.IPv4} {result : DhcpEngineSpec.ProbeResult} :
      ClientPumpFirst c r s t →
      (∀ x, t.candidate = some x → x.lease.configuration.address ≠ a) →
      ClientOperationFirst c r s (.probe a result) .consumed t
  | boot {s t : ClientState} {saved : Option DhcpEngineSpec.Lease} : ClientPumpFirst c r s t →
      t.phase = .stopped → ClientOutputRoom c t →
      ClientOperationFirst c r s (.command (.boot saved)) .consumed
        (DhcpEngineSpec.bootClient r t saved)
  | changed {s t : ClientState} : ClientPumpFirst c r s t →
      ClientOutputRoom c t →
      ClientOperationFirst c r s (.command .networkChanged) .consumed
        (DhcpEngineSpec.bootClient r { t with lease := none, outputs := t.outputs ++
          (t.lease.toList.map fun l => .notice (.stopAddress l.configuration.address)) }
          t.lease)
  | inform {s t : ClientState} {a : Dhcp.IPv4} : ClientPumpFirst c r s t →
      t.phase = .stopped → a ≠ 0 → ClientOutputRoom c t →
      ClientOperationFirst c r s (.command (.inform a)) .consumed
        (DhcpEngineSpec.startInform c r t a)
  | early {s t : ClientState} {l : DhcpEngineSpec.Lease} : ClientPumpFirst c r s t →
      t.phase = .bound → t.lease = some l → ClientOutputRoom c t →
      ClientOperationFirst c r s (.command .renewEarly) .consumed
        (DhcpEngineSpec.beginRenewal c r t l false)
  | release {s t : ClientState} {l : DhcpEngineSpec.Lease} : ClientPumpFirst c r s t → t.lease = some l →
      ClientOutputRoom c t →
      ClientOperationFirst c r s (.command .release) .consumed
        (DhcpEngineSpec.releaseClient c t l)
  | busy {s t : ClientState} {command : DhcpEngineSpec.ClientCommand} : ClientPumpFirst c r s t →
      ¬ ClientOutputRoom c t → ClientOperationFirst c r s (.command command) .busy t
  | drainEmpty (s : ClientState) : s.outputs = [] →
      ClientOperationFirst c r s .drain (.output none) s
  | drain (s : ClientState) (o : DhcpEngineSpec.ClientOutput) (rest : List DhcpEngineSpec.ClientOutput) :
      s.outputs = o :: rest →
      ClientOperationFirst c r s .drain (.output (some o)) { s with outputs := rest }

theorem ClientOperationFirst.op {c : DhcpEngineSpec.ClientConfig} {r : DhcpEngineSpec.Entropy} {s t : ClientState}
    {x : ClientAction} {o : ClientObservation} (h : ClientOperationFirst c r s x o t) :
    ClientOperation c r s x o t := by
  cases h with
  | tick hp => exact .tick (.current hp.pump)
  | receive hp h1 h2 => exact .receive hp.pump h1 h2
  | fullReceive hp h1 => exact .fullReceive hp.pump h1
  | clear hp h1 h2 h3 => exact .clear hp.pump h1 h2 h3
  | conflict hp h1 h2 h3 => exact .conflict hp.pump h1 h2 h3
  | fullProbe hp h1 h2 h3 => exact .fullProbe hp.pump h1 h2 h3
  | staleProbe hp h1 => exact .staleProbe hp.pump h1
  | boot hp h1 h2 => exact .boot hp.pump h1 h2
  | changed hp h1 => exact .changed hp.pump h1
  | inform hp h1 h2 h3 => exact .inform hp.pump h1 h2 h3
  | early hp h1 h2 h3 => exact .early hp.pump h1 h2 h3
  | release hp h1 h2 => exact .release hp.pump h1 h2
  | busy hp h1 => exact .busy hp.pump h1
  | drainEmpty h1 => exact .drainEmpty _ h1
  | drain _ _ h1 => exact .drain _ _ _ h1

/-- `ClientTransition` with both of its pumps (inside the operation and
after it) a `ClientPumpFirst`: the transition the Rust takes. -/
inductive ClientTransitionFirst (c : DhcpEngineSpec.ClientConfig) (r : DhcpEngineSpec.Entropy) :
    ClientState → ClientAction → ClientObservation → ClientState → Prop where
  | step {s t u : ClientState} {action : ClientAction} {observation : ClientObservation} :
      ClientOperationFirst c r s action observation t → ClientPumpFirst c r t u →
      ClientTransitionFirst c r s action observation u

theorem ClientTransitionFirst.spec {c : DhcpEngineSpec.ClientConfig} {r : DhcpEngineSpec.Entropy}
    {s u : ClientState} {x : ClientAction} {o : ClientObservation}
    (h : ClientTransitionFirst c r s x o u) : ClientTransition c r s x o u := by
  obtain ⟨hop, hp⟩ := h
  exact .step hop.op hp.pump

end First

section Client

variable {B : Type} {OFFERS OUT : Usize} {inst : core.convert.AsRef B (Slice U8)}
  {cl : core.clone.Clone B} {msg : Received B → DhcpEngineSpec.Message}
  {c : DhcpEngineSpec.ClientConfig} {E : Type} {einst : Entropy E} {e : E}
  {r : DhcpEngineSpec.Entropy}

theorem pump_loop_zero (s : Client B OFFERS OUT) :
    Client.pump_loop inst cl einst s e 0#u8 = ok s := by
  rw [Client.pump_loop]
  simp

/-- `rounds` rounds of `fire`: the whole pump, each choice of offer the
first acceptable one (`ClientPumpFirst`), or `rounds` timer steps. -/
theorem pump_loop_spec (he : EntropyRel einst e r) (hf : Faithful cl msg) :
    ∀ (k : Nat) (s : Client B OFFERS OUT) (a : DhcpEngineSpec.ClientState) (rounds : U8),
      rounds.val = k → Related msg c s a → Inv msg c s a → Budget k a →
      ∃ s', Client.pump_loop inst cl einst s e rounds = ok s' ∧
        ∃ a', Related msg c s' a' ∧ Inv msg c s' a' ∧
          (ClientPumpFirst c r a a' ∨ TimerSteps c r k a a') := by
  intro k
  induction k with
  | zero =>
    intro s a rounds hr h hi _
    refine ⟨s, ?_, a, h, hi, Or.inr (.zero a)⟩
    rw [Client.pump_loop]
    have : ¬ rounds > 0#u8 := by
      intro hg; have := (UScalar.lt_equiv _ _).mp hg; simp at this; omega
    simp [this]
  | succ k ih =>
    intro s a rounds hr h hi hb
    have hpos : rounds > 0#u8 := by
      rw [gt_iff_lt, UScalar.lt_equiv]; simp; omega
    obtain ⟨b, s1, hs1, hres⟩ := fire_spec (inst := inst) (cl := cl) he hf h hi hb
    rcases hres with ⟨rfl, hss, hset, -⟩ | ⟨rfl, a1, hstep, hfc, h1, hi1, hb1⟩
    · refine ⟨s, ?_, a, h, hi, Or.inl (hset.pumpFirst r)⟩
      rw [Client.pump_loop]
      rw [hss] at hs1
      simp only [hpos, ↓reduceIte, hs1, bind_ok]
      exact pump_loop_zero s
    · obtain ⟨r1, hr1, hr1v⟩ := ok_of_spec (U8.sub_spec (x := rounds) (y := 1#u8)
        (by simp; omega))
      obtain ⟨s', hs', a', h', hi', hres'⟩ :=
        ih s1 a1 r1 (by rw [hr1v.1]; simp; omega) h1 hi1 hb1
      refine ⟨s', ?_, a', h', hi', ?_⟩
      · rw [Client.pump_loop]
        simp only [hpos, ↓reduceIte, hs1, bind_ok, hr1]
        exact hs'
      · rcases hres' with hp | hs
        · exact Or.inl (.step hstep hfc hp)
        · exact Or.inr (.succ hstep hs)

/-- `pump` is the whole `ClientPump`, each choice of offer the first
acceptable one (`ClientPumpFirst`), keeping the invariant. -/
theorem pump_spec (he : EntropyRel einst e r) (hf : Faithful cl msg)
    {s : Client B OFFERS OUT} {a : DhcpEngineSpec.ClientState}
    (h : Related msg c s a) (hi : Inv msg c s a) (hb : Budget 3 a) :
    ∃ s', Client.pump inst cl einst s e = ok s' ∧
      ∃ a', ClientPumpFirst c r a a' ∧ Related msg c s' a' ∧ Inv msg c s' a' := by
  obtain ⟨s', hs', a', h', hi', hres⟩ :=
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
`first_acceptable`), then the whole `ClientPumpFirst` from there. -/
theorem pump_chooses (he : EntropyRel einst e r) (hf : Faithful cl msg)
    {s : Client B OFFERS OUT} {a : DhcpEngineSpec.ClientState}
    (h : Related msg c s a) (hi : Inv msg c s a) (hb : Budget 3 a)
    (hk : DhcpEngineSpec.timerKind c a = some .choose)
    (hroom : DhcpEngineSpec.ClientOutputRoom c a) {m : DhcpEngineSpec.Message}
    (hm : a.offers.find? (DhcpEngineSpec.acceptableOffer c) = some m) :
    ∃ s', Client.pump inst cl einst s e = ok s' ∧
      ∃ a', ClientPumpFirst c r (DhcpEngineSpec.chooseOffer c r a m) a' ∧
        Related msg c s' a' ∧ Inv msg c s' a' := by
  obtain ⟨s', hs', a', hp, h', hi'⟩ := pump_spec (inst := inst) he hf h hi hb
  exact ⟨s', hs', a', hp.chooses hk hroom hm, h', hi'⟩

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

/-- `tick`: the clock moves and the pump runs from the new time, each
choice of offer the first acceptable one (`ClientPumpFirst`, so
`ClientAdvance`), keeping the invariant; with it the whole transition the
Rust takes (`ClientTransitionFirst`: the pump after a settled advance
goes nowhere), ending settled. Or a refusal past `LIMIT` with the state
unchanged. -/
theorem tick_spec (he : EntropyRel einst e r) (hf : Faithful cl msg)
    {s : Client B OFFERS OUT} {a : DhcpEngineSpec.ClientState}
    (h : Related msg c s a) (hi : Inv msg c s a) (ms : U64) :
    ∃ b s', Client.tick inst cl einst s e ms = ok (b, s') ∧
      ((b = true ∧ ∃ a', ClientPumpFirst c r { a with now := a.now + ms.val } a' ∧
          ClientTransitionFirst c r a (.tick ms.val) .consumed a' ∧
          Related msg c s' a' ∧ Inv msg c s' a' ∧ Settled c a') ∨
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
      have hset := settled_of_pumpFirst hp
      refine ⟨true, s', by simp [hs'], Or.inl ⟨rfl, a', hp,
        .step (.tick hp) (hset.pumpFirst r), h', hi', hset⟩⟩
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
