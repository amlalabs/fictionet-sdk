import DhcpClientBoot

/-! # Renewing early

`early_inv`: from BOUND with a lease, the translated `begin_renewal` (not
rebinding) is the spec's `beginRenewal` (RFC 2131 section 4.4.5) and keeps
the invariant.

`command_renew_spec`: the translated `command RenewEarly` from a settled
state with the invariant. Consumed exactly when the client is BOUND with a
lease and the output has room: `ClientOperation.early` then the pump,
keeping `Inv` and ending settled. Busy exactly when the spec's `busy`
applies. Otherwise refused with the state unchanged, past `LIMIT` or where
the spec has no operation. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open TableProofs (ok_of_spec)

namespace DhcpClient

section Client

variable {B : Type} {OFFERS OUT : Usize} {inst : core.convert.AsRef B (Slice U8)}
  {cl : core.clone.Clone B} {msg : Received B → DhcpEngineSpec.Message}
  {c : DhcpEngineSpec.ClientConfig} {E : Type} {einst : Entropy E} {e : E}
  {r : DhcpEngineSpec.Entropy}

theorem renewable_true {s : Client B OFFERS OUT} {L : Lease B} (hp : s.phase = .Bound)
    (hl : s.lease = some L) : Client.renewable inst cl s = ok true := by
  unfold Client.renewable
  simp [hp, hl]

theorem renewable_false {s : Client B OFFERS OUT} (h : s.phase ≠ .Bound ∨ s.lease = none) :
    Client.renewable inst cl s = ok false := by
  unfold Client.renewable
  rcases h with h | h
  · cases hp : s.phase <;> simp_all
  · cases hp : s.phase <;> simp [h]

/-- The lease of the spec state is the view of the Rust lease. -/
theorem lease_view {s : Client B OFFERS OUT} {a : DhcpEngineSpec.ClientState}
    (h : Related msg c s a) : a.lease = s.lease.map (leaseOf msg s) := by
  obtain ⟨xs, -, rfl⟩ := h.queue
  rfl

/-- `beginRenewal` from BOUND keeps the invariant. -/
theorem early_inv (he : EntropyRel einst e r) {s : Client B OFFERS OUT}
    {a : DhcpEngineSpec.ClientState} (h : Related msg c s a) (hi : Inv msg c s a)
    (hset : Settled c a) (hn : a.now ≤ limit) (hix : a.entropyIndex ≤ limit)
    (hp : a.phase = .bound) (hroom : DhcpEngineSpec.ClientOutputRoom c a)
    {L : Lease B} (hL : s.lease = some L) :
    ∃ s', Client.begin_renewal inst cl einst s e false = ok s' ∧
      Related msg c s' (DhcpEngineSpec.beginRenewal c r a (leaseOf msg s L) false) ∧
      Inv msg c s' (DhcpEngineSpec.beginRenewal c r a (leaseOf msg s L) false) := by
  have hal : a.lease = some (leaseOf msg s L) := by rw [lease_view h, hL]; rfl
  have hroom' : a.outputs.length < c.outputCapacity := by
    unfold DhcpEngineSpec.ClientOutputRoom at hroom; omega
  obtain ⟨s', hs', h', hk⟩ := begin_renewal_spec (inst := inst) (cl := cl) he h hi.within
    (by unfold limit at *; omega) hroom' hL false
  have hop : DhcpEngineSpec.ClientOperation c r a (.command .renewEarly) .consumed
      (DhcpEngineSpec.beginRenewal c r a (leaseOf msg s L) false) :=
    .early (hset.pump r) hp hal hroom
  have hfr : Frame msg c s s' := hk.frame
  refine ⟨s', hs', h', ⟨?_, ?_, ?_, DhcpEngineSpec.ClientOutputBound.operation_charge hop hi.charge,
    hfr.facts hi.facts, hfr.chosen hi.chosen, ?_, candidatePhase_operation hi.candidate hop⟩⟩
  · have := hi.within.2.2
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [DhcpEngineSpec.beginRenewal, DhcpEngineSpec.scheduleRenewal,
        DhcpEngineSpec.emitClient, DhcpEngineSpec.newTransaction] <;> unfold limit at * <;> omega
  · simp [DhcpEngineSpec.beginRenewal, DhcpEngineSpec.scheduleRenewal,
      DhcpEngineSpec.emitClient, DhcpEngineSpec.newTransaction]
  · simp [DhcpEngineSpec.beginRenewal, DhcpEngineSpec.scheduleRenewal,
      DhcpEngineSpec.emitClient, DhcpEngineSpec.newTransaction]
  · rw [hfr.ahead]
    simp only [DhcpEngineSpec.beginRenewal, DhcpEngineSpec.scheduleRenewal,
      DhcpEngineSpec.emitClient, DhcpEngineSpec.newTransaction]
    exact hi.ahead.append_plain (by simp [isRelease, DhcpEngineSpec.clientMessage])

/-- `command RenewEarly` from a settled state with the invariant: the
spec's early renewal then the pump; busy exactly when the spec's `busy`
applies; refused past `LIMIT` or when the spec has no operation (not BOUND
with a lease). -/
theorem command_renew_spec (he : EntropyRel einst e r) (hf : Faithful cl msg)
    (hOUT : OUT.val + 6 ≤ Usize.max) {s : Client B OFFERS OUT} {a : DhcpEngineSpec.ClientState}
    (h : Related msg c s a) (hi : Inv msg c s a) (hset : Settled c a) :
    ∃ ans s', Client.command inst cl einst s e Command.RenewEarly = ok (ans, s') ∧
      ((ans = .Consumed ∧ ∃ a', DhcpEngineSpec.ClientTransition c r a
          (.command (command msg s .RenewEarly)) .consumed a' ∧
          Related msg c s' a' ∧ Inv msg c s' a' ∧ Settled c a') ∨
        (ans = .Busy ∧ s' = s ∧
          DhcpEngineSpec.ClientTransition c r a (.command (command msg s .RenewEarly)) .busy a) ∨
        (ans = .Refused ∧ s' = s ∧
          ((limit < a.now ∨ limit < a.entropyIndex ∨ limit < a.tries) ∨
            ∀ o t, ¬ DhcpEngineSpec.ClientOperation c r a
              (.command (command msg s .RenewEarly)) o t))) := by
  unfold Client.command
  rw [within_spec]
  simp only [bind_ok]
  have hv : a.now = s.now.val ∧ a.entropyIndex = s.entropy_index.val ∧ a.tries = s.tries.val ∧
      a.phase = phase s.phase := by
    obtain ⟨xs, -, rfl⟩ := h.queue; exact ⟨rfl, rfl, rfl, rfl⟩
  by_cases hw : s.now.val ≤ limit ∧ s.entropy_index.val ≤ limit ∧ s.tries.val ≤ limit
  · obtain ⟨hn, hix, ht⟩ := hw
    simp only [hn, hix, ht, decide_true, Bool.and_self, ↓reduceIte]
    rw [output_room_spec h hOUT]
    simp only [bind_ok]
    by_cases hroom : DhcpEngineSpec.ClientOutputRoom c a
    · simp only [hroom, decide_true, ↓reduceIte]
      unfold Client.apply
      cases hL : s.lease with
      | some L =>
        by_cases hb : s.phase = .Bound
        · rw [renewable_true hb hL]
          have hb' : a.phase = .bound := by rw [hv.2.2.2, hb]; rfl
          obtain ⟨s1, hs1, h1, hi1⟩ := early_inv (inst := inst) (cl := cl) he h hi hset
            (hv.1 ▸ hn) (hv.2.1 ▸ hix) hb' hroom hL
          have hbud : Budget 3 (DhcpEngineSpec.beginRenewal c r a (leaseOf msg s L) false) := by
            refine ⟨?_, ?_, ?_⟩ <;>
              simp [DhcpEngineSpec.beginRenewal, DhcpEngineSpec.scheduleRenewal,
                DhcpEngineSpec.emitClient, DhcpEngineSpec.newTransaction] <;>
              unfold limit at * <;> omega
          obtain ⟨s2, hs2, a2, hp, h2, hi2⟩ := pump_spec (inst := inst) he hf hOUT h1 hi1 hbud
          have hal : a.lease = some (leaseOf msg s L) := by rw [lease_view h, hL]; rfl
          refine ⟨_, _, by simp [hs1, hs2], Or.inl ⟨rfl, a2, ?_, h2, hi2, settled_of_pump hp⟩⟩
          exact .step (.early (hset.pump r) hb' hal hroom) hp
        · rw [renewable_false (Or.inl hb)]
          simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
          refine ⟨.Refused, s, rfl, Or.inr (Or.inr ⟨rfl, rfl, Or.inr ?_⟩)⟩
          intro o t hop
          cases hop with
          | early hp hph _ _ =>
            rw [hset.pump_eq hp, hv.2.2.2] at hph
            cases hs : s.phase <;> simp_all [phase]
          | busy hp hnr => rw [hset.pump_eq hp] at hnr; exact hnr hroom
      | none =>
        rw [renewable_false (Or.inr hL)]
        simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
        refine ⟨.Refused, s, rfl, Or.inr (Or.inr ⟨rfl, rfl, Or.inr ?_⟩)⟩
        intro o t hop
        cases hop with
        | early hp _ hl _ =>
          rw [hset.pump_eq hp, lease_view h, hL] at hl
          cases hl
        | busy hp hnr => rw [hset.pump_eq hp] at hnr; exact hnr hroom
    · simp only [hroom, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨.Busy, s, rfl, Or.inr (Or.inl ⟨rfl, rfl, .step (.busy (hset.pump r) hroom)
        (hset.pump r)⟩)⟩
  · have hf' : (decide (s.now.val ≤ limit) && decide (s.entropy_index.val ≤ limit) &&
        decide (s.tries.val ≤ limit)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      omega
    simp only [hf', Bool.false_eq_true, ↓reduceIte]
    refine ⟨.Refused, s, rfl, Or.inr (Or.inr ⟨rfl, rfl, Or.inl ?_⟩)⟩
    rw [hv.1, hv.2.1, hv.2.2.1]
    omega

end Client

end DhcpClient

#print axioms DhcpClient.early_inv
#print axioms DhcpClient.command_renew_spec
