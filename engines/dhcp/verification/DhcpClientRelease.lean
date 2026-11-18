import DhcpClientDrain

/-! # Releasing the lease

`release_spec`: the translated `release` is `releaseClient` (RFC 2131
section 4.4.6): the DHCPRELEASE to the lease's server, STOPPED, the lease
kept as `releasing`, then the stop notice. `release_ahead` becomes the
queue's length up to and including that DHCPRELEASE, so the invariant's
`ReleaseAhead` holds by `ReleaseAhead.release`, and `Inv` holds after the
release (`release_inv`).

`command_release_spec`: the translated `command Release` from a settled
state with the invariant: refused only past `LIMIT` or when the spec has
no transition (no lease); busy exactly when the spec's `busy` applies;
otherwise `ClientOperation.release` then the pump, keeping `Inv`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open TableProofs (ok_of_spec)

namespace DhcpClient

/-- From a settled state the pump goes nowhere. -/
theorem Settled.pump_eq {c : DhcpEngineSpec.ClientConfig} {r : DhcpEngineSpec.Entropy}
    {a t : DhcpEngineSpec.ClientState} (hs : Settled c a) (h : DhcpEngineSpec.ClientPump c r a t) :
    t = a := by
  cases h with
  | done => rfl
  | full => rfl
  | step ht _ =>
    exfalso
    rcases hs with hs | ⟨hroom, h1, h2, h3, h4⟩
    · exact timer_due ht hs
    · cases ht <;> simp_all

section Client

variable {B : Type} {OFFERS OUT : Usize} {inst : core.convert.AsRef B (Slice U8)}
  {cl : core.clone.Clone B} {msg : Received B → DhcpEngineSpec.Message}
  {c : DhcpEngineSpec.ClientConfig} {E : Type} {einst : Entropy E} {e : E}
  {r : DhcpEngineSpec.Entropy}

/-- `release` is `releaseClient`; the count is the queue's length up to
its DHCPRELEASE. -/
theorem release_spec {s : Client B OFFERS OUT} {a : DhcpEngineSpec.ClientState}
    (h : Related msg c s a) (hroom : DhcpEngineSpec.ClientOutputRoom c a) {L : Lease B}
    (hL : s.lease = some L) :
    ∃ s', Client.release inst cl s = ok s' ∧
      Related msg c s' (DhcpEngineSpec.releaseClient c a
        (lease msg (s.config.fallback.val.map parameter) L)) ∧
      s'.release_ahead.val = a.outputs.length + 1 ∧
      s'.offers = s.offers ∧ s'.chosen = s.chosen := by
  obtain ⟨xs, hq, rfl⟩ := h.queue
  have hlen : xs.length + 6 ≤ OUT.val := by
    simpa [view, h.fixed.config.outputCapacity, DhcpEngineSpec.ClientOutputRoom] using hroom
  let fb := s.config.fallback.val.map parameter
  have h0 : Related msg c { s with lease := none } { view msg s xs with lease := none } :=
    ⟨h.fixed, h.rows, xs, hq, by simp [view, offers]⟩
  obtain ⟨s1, hs1, h1, ks1⟩ := emit_spec (inst := inst) (cl := cl) h0
    (by simp [view, h.fixed.config.outputCapacity]; omega)
    (k := Kind.Release L.configuration.address L.server) (ks := .release (lease msg fb L))
    ⟨lease_address msg fb L, rfl⟩
  obtain ⟨xs1, hq1, hv1⟩ := h1.queue
  have hl1 : xs1.length = xs.length + 1 := by
    have := congrArg (fun a => a.outputs.length) hv1
    simpa [view, DhcpEngineSpec.emitClient] using this.symm
  obtain ⟨n, hn, hnv⟩ := QueueProofs.len_spec s1.outputs xs1 hq1
  let s2 : Client B OFFERS OUT :=
    { s1 with
      next_at := none
      phase := Phase.Stopped
      candidate := none
      remembered := none
      releasing := some L
      release_ahead := n }
  obtain ⟨q, hpush, hq2⟩ := push_spec (inst := inst) (cl := cl) s2 xs1 hq1 (by omega)
    (Output.Notice (Notice.StopAddress L.configuration.address))
  refine ⟨{ s2 with outputs := q }, ?_, ⟨h1.fixed, h1.rows, _, hq2, ?_⟩, ?_, ks1.offers, ks1.chosen⟩
  · have hrel : Client.release inst cl s = (do
        let self1 ← Client.emit inst cl { s with lease := none }
          (Kind.Release L.configuration.address L.server)
        let i ← fictionet_core.queue.Queue.impl.len self1.outputs
        Client.notice inst cl
          { self1 with
            next_at := none
            phase := Phase.Stopped
            candidate := none
            remembered := none
            releasing := some L
            release_ahead := i }
          (Notice.StopAddress L.configuration.address)) := by
      unfold Client.release
      rw [hL]
      rfl
    rw [hrel]
    simp only [bind_ok, hs1, hn]
    simp only [Client.notice, s2] at hpush ⊢
    exact hpush
  · have e1 : view msg s1 xs1 = DhcpEngineSpec.emitClient c { view msg s xs with lease := none }
        (.release (lease msg fb L)) := hv1.symm
    have hfb : s1.config.fallback.val.map parameter = fb :=
      h1.fixed.config.fallback.symm.trans h.fixed.config.fallback
    have hL2 : view msg { s2 with outputs := q }
        (xs1 ++ [Output.Notice (Notice.StopAddress L.configuration.address)]) =
        { view msg s1 xs1 with
          phase := .stopped
          nextAt := none
          candidate := none
          remembered := none
          releasing := some (lease msg fb L)
          outputs := (view msg s1 xs1).outputs ++
            [.notice (.stopAddress (w32 L.configuration.address))] } := by
      simp [view, s2, phase, output, notice, offers, hfb]
    rw [hL2, e1]
    simp only [DhcpEngineSpec.releaseClient, DhcpEngineSpec.emitClient, lease_address]
    rfl
  · simp [s2, hnv, hl1, view]

/-- `release` keeps the invariant: the count points at its DHCPRELEASE
(`ReleaseAhead.release`), and the stop notice that follows is not one. -/
theorem release_inv {s : Client B OFFERS OUT} {a : DhcpEngineSpec.ClientState}
    (h : Related msg c s a) (hi : Inv msg c s a) (hroom : DhcpEngineSpec.ClientOutputRoom c a)
    {L : Lease B} (hL : s.lease = some L) :
    ∃ s', Client.release inst cl s = ok s' ∧
      Related msg c s' (DhcpEngineSpec.releaseClient c a
        (lease msg (s.config.fallback.val.map parameter) L)) ∧
      Inv msg c s' (DhcpEngineSpec.releaseClient c a
        (lease msg (s.config.fallback.val.map parameter) L)) := by
  obtain ⟨s', hs', h', hk, hoff, hch⟩ := release_spec (inst := inst) (cl := cl) h hroom hL
  refine ⟨s', hs', h', ⟨hi.within, hi.started, ?_, ?_, ?_, ?_⟩⟩
  · have := hi.charge
    simp only [DhcpEngineSpec.ClientOutputBound.charge, DhcpEngineSpec.ClientOutputBound.reserved,
      DhcpEngineSpec.releaseClient, DhcpEngineSpec.emitClient, List.length_append,
      List.length_cons, List.length_nil, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    unfold DhcpEngineSpec.ClientOutputRoom at hroom
    omega
  · exact fun i hi' o ho => hi.facts i hi' o (by simpa [hoff] using ho)
  · exact fun o ho => hi.chosen o (hch ▸ ho)
  · simp only [DhcpEngineSpec.releaseClient, DhcpEngineSpec.emitClient]
    rw [hk, show a.outputs.length + 1 = (a.outputs ++ [DhcpEngineSpec.ClientOutput.send
      ⟨DhcpEngineSpec.clientMessage c a (.release (lease msg (s.config.fallback.val.map parameter) L)),
        DhcpEngineSpec.clientDestination c a
          (.release (lease msg (s.config.fallback.val.map parameter) L))⟩]).length by simp]
    exact ReleaseAhead.release (by simp [releaseFor, DhcpEngineSpec.clientMessage])
      (by simp [releaseFor])

/-- `command Release` from a settled state with the invariant: the spec's
release then the pump; busy exactly when the spec's `busy` applies;
refused past `LIMIT` or when the spec has no operation (no lease). -/
theorem command_release_spec (he : EntropyRel einst e r) (hf : Faithful cl msg)
    (hOUT : OUT.val + 6 ≤ Usize.max) {s : Client B OFFERS OUT} {a : DhcpEngineSpec.ClientState}
    (h : Related msg c s a) (hi : Inv msg c s a) (hset : Settled c a) :
    ∃ ans s', Client.command inst cl einst s e Command.Release = ok (ans, s') ∧
      ((ans = .Consumed ∧ ∃ a', DhcpEngineSpec.ClientTransition c r a (.command .release)
          .consumed a' ∧ Related msg c s' a' ∧ Inv msg c s' a' ∧ Settled c a') ∨
        (ans = .Busy ∧ s' = s ∧
          DhcpEngineSpec.ClientTransition c r a (.command .release) .busy a) ∨
        (ans = .Refused ∧ s' = s ∧
          ((limit < a.now ∨ limit < a.entropyIndex ∨ limit < a.tries) ∨
            ∀ o t, ¬ DhcpEngineSpec.ClientOperation c r a (.command .release) o t))) := by
  unfold Client.command
  rw [within_spec]
  simp only [bind_ok]
  have hv : a.now = s.now.val ∧ a.entropyIndex = s.entropy_index.val ∧ a.tries = s.tries.val := by
    obtain ⟨xs, -, rfl⟩ := h.queue; exact ⟨rfl, rfl, rfl⟩
  by_cases hw : s.now.val ≤ limit ∧ s.entropy_index.val ≤ limit ∧ s.tries.val ≤ limit
  · obtain ⟨hn, hix, ht⟩ := hw
    simp only [hn, hix, ht, decide_true, Bool.and_self, ↓reduceIte]
    rw [output_room_spec h hOUT]
    simp only [bind_ok]
    by_cases hroom : DhcpEngineSpec.ClientOutputRoom c a
    · simp only [hroom, decide_true, ↓reduceIte]
      unfold Client.apply
      cases hL : s.lease with
      | none =>
        simp only [bind_ok]
        refine ⟨_, _, rfl, Or.inr (Or.inr ⟨rfl, rfl, Or.inr ?_⟩)⟩
        intro o t hop
        have hal : a.lease = none := by obtain ⟨xs, -, rfl⟩ := h.queue; simp [view, hL]
        cases hop with
        | release hp hl _ => rw [hset.pump_eq hp] at hl; rw [hal] at hl; cases hl
        | busy hp hnr => rw [hset.pump_eq hp] at hnr; exact hnr hroom
      | some L =>
        obtain ⟨s1, hs1, h1, hi1⟩ := release_inv (inst := inst) (cl := cl) h hi hroom hL
        have hb : Budget 3 (DhcpEngineSpec.releaseClient c a
            (lease msg (s.config.fallback.val.map parameter) L)) :=
          budget_of_limit (by simpa [DhcpEngineSpec.releaseClient, DhcpEngineSpec.emitClient,
            hv.1] using hn) (by simpa [DhcpEngineSpec.releaseClient, DhcpEngineSpec.emitClient,
            hv.2.1] using hix) (by simpa [DhcpEngineSpec.releaseClient, DhcpEngineSpec.emitClient,
            hv.2.2] using ht)
        obtain ⟨s2, hs2, a2, hp, h2, hi2⟩ := pump_spec (inst := inst) he hf hOUT h1 hi1 hb
        refine ⟨_, _, by simp [hs1, hs2], Or.inl ⟨rfl, a2, ?_, h2, hi2, settled_of_pump hp⟩⟩
        have hal : a.lease = some (lease msg (s.config.fallback.val.map parameter) L) := by
          obtain ⟨xs, -, rfl⟩ := h.queue; simp [view, hL]
        exact .step (.release (hset.pump r) hal hroom) hp
    · simp only [hroom, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, _, rfl, Or.inr (Or.inl ⟨rfl, rfl, .step (.busy (hset.pump r) hroom)
        (hset.pump r)⟩)⟩
  · have hf' : (decide (s.now.val ≤ limit) && decide (s.entropy_index.val ≤ limit) &&
        decide (s.tries.val ≤ limit)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      omega
    simp only [hf', Bool.false_eq_true, ↓reduceIte]
    refine ⟨_, _, rfl, Or.inr (Or.inr ⟨rfl, rfl, Or.inl ?_⟩)⟩
    rw [hv.1, hv.2.1, hv.2.2]
    omega

end Client

end DhcpClient

#print axioms DhcpClient.release_inv
#print axioms DhcpClient.command_release_spec
