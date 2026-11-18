import DhcpClientEarly

/-! # Informing

`start_inform_spec`: the translated `start_inform` is `startInform` (RFC
2131 section 4.4.3): INFORMING for the external address, a new
transaction, the DHCPINFORM appended, and the first retransmission
scheduled.

`command_inform_spec`: the translated `command Inform(address)` from a
settled state with the invariant. Consumed exactly when the client is
STOPPED, the address is not 0 and the output has room:
`ClientOperation.inform` then the pump, keeping `Inv` and ending settled.
Busy exactly when the spec's `busy` applies. Otherwise refused with the
state unchanged, past `LIMIT` or where the spec has no operation. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open TableProofs (ok_of_spec)

namespace DhcpClient

section Client

variable {B : Type} {OFFERS OUT : Usize} {inst : core.convert.AsRef B (Slice U8)}
  {cl : core.clone.Clone B} {msg : Received B → DhcpEngineSpec.Message}
  {c : DhcpEngineSpec.ClientConfig} {E : Type} {einst : Entropy E} {e : E}
  {r : DhcpEngineSpec.Entropy}

/-- `startInform`. -/
theorem start_inform_spec (he : EntropyRel einst e r) {s : Client B OFFERS OUT}
    {a : DhcpEngineSpec.ClientState} (h : Related msg c s a) (hw : Within a)
    (hidx : a.entropyIndex + 2 ≤ 2 * limit) (hroom : a.outputs.length < c.outputCapacity)
    (x : U32) :
    ∃ s', Client.start_inform inst cl einst s e x = ok s' ∧
      Related msg c s' (DhcpEngineSpec.startInform c r a (w32 x)) ∧ Keeps s s' := by
  obtain ⟨xs, hq, rfl⟩ := h.queue
  have h0 : Related msg c
      { s with
        phase := .Informing
        started_at := s.now
        known_tried := false
        inform_address := some x }
      { view msg s xs with
        phase := .informing
        informAddress := some (w32 x)
        startedAt := (view msg s xs).now
        knownTried := false } :=
    ⟨h.fixed, h.rows, xs, hq, rfl⟩
  obtain ⟨s1, hs1, h1, hf1⟩ := new_transaction_spec (inst := inst) (cl := cl) he h0
    ⟨hw.1, hw.2.1, hw.2.2⟩
  generalize hn : DhcpEngineSpec.newTransaction c r
      { view msg s xs with
        phase := .informing
        informAddress := some (w32 x)
        startedAt := (view msg s xs).now
        knownTried := false } = n at h1
  have hnw : Within n := by
    rw [← hn]
    refine ⟨hw.1, ?_, ?_⟩ <;> simp [DhcpEngineSpec.newTransaction] <;> unfold limit at * <;> omega
  have hnroom : n.outputs.length < c.outputCapacity := by rw [← hn]; exact hroom
  obtain ⟨s2, hs2, h2, k2⟩ := emit_spec (inst := inst) (cl := cl) h1 hnroom
    (k := Kind.Inform x) (ks := .inform (w32 x)) rfl
  have hw2 : Within (DhcpEngineSpec.emitClient c n (.inform (w32 x))) := by
    simpa [DhcpEngineSpec.emitClient, Within] using hnw
  obtain ⟨s3, hs3, h3, -, k3⟩ := schedule_retry_spec (inst := inst) (cl := cl) he h2 hw2
  refine ⟨s3, ?_, ?_,
    ((show Keeps s
        { s with
          phase := .Informing
          started_at := s.now
          known_tried := false
          inform_address := some x } from ⟨rfl, rfl, rfl, rfl⟩).trans hf1.keeps).trans
      (k2.trans k3)⟩
  · unfold Client.start_inform
    simp only [hs1, hs2, hs3, bind_ok]
  · simp only [DhcpEngineSpec.startInform]
    rw [← hn] at h3
    exact h3

/-- `startInform` from STOPPED keeps the invariant. -/
theorem inform_inv (he : EntropyRel einst e r) {s : Client B OFFERS OUT}
    {a : DhcpEngineSpec.ClientState} (h : Related msg c s a) (hi : Inv msg c s a)
    (hset : Settled c a) (hn : a.now ≤ limit) (hix : a.entropyIndex ≤ limit)
    (hst : a.phase = .stopped) (hroom : DhcpEngineSpec.ClientOutputRoom c a)
    (x : U32) (hx : w32 x ≠ 0) :
    ∃ s', Client.start_inform inst cl einst s e x = ok s' ∧
      Related msg c s' (DhcpEngineSpec.startInform c r a (w32 x)) ∧
      Inv msg c s' (DhcpEngineSpec.startInform c r a (w32 x)) := by
  have hroom' : a.outputs.length < c.outputCapacity := by
    unfold DhcpEngineSpec.ClientOutputRoom at hroom; omega
  obtain ⟨s', hs', h', hk⟩ := start_inform_spec (inst := inst) (cl := cl) he h hi.within
    (by unfold limit at *; omega) hroom' x
  have hop : DhcpEngineSpec.ClientOperation c r a (.command (.inform (w32 x))) .consumed
      (DhcpEngineSpec.startInform c r a (w32 x)) :=
    .inform (hset.pump r) hst hx hroom
  have hfr : Frame msg c s s' := hk.frame
  refine ⟨s', hs', h', ⟨?_, ?_, ?_, DhcpEngineSpec.ClientOutputBound.operation_charge hop hi.charge,
    hfr.facts hi.facts, hfr.chosen hi.chosen, ?_, candidatePhase_operation hi.candidate hop⟩⟩
  · have := hi.within.2.2
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [DhcpEngineSpec.startInform, DhcpEngineSpec.scheduleRetry,
        DhcpEngineSpec.emitClient, DhcpEngineSpec.newTransaction] <;> unfold limit at * <;> omega
  · simp [DhcpEngineSpec.startInform, DhcpEngineSpec.scheduleRetry,
      DhcpEngineSpec.emitClient, DhcpEngineSpec.newTransaction]
  · simp [DhcpEngineSpec.startInform, DhcpEngineSpec.scheduleRetry,
      DhcpEngineSpec.emitClient, DhcpEngineSpec.newTransaction]
  · rw [hfr.ahead]
    simp only [DhcpEngineSpec.startInform, DhcpEngineSpec.scheduleRetry,
      DhcpEngineSpec.emitClient, DhcpEngineSpec.newTransaction]
    exact hi.ahead.append_plain (by simp [isRelease, DhcpEngineSpec.clientMessage])

theorem w32_ne_zero {x : U32} : w32 x ≠ 0 ↔ x ≠ 0#u32 := by
  constructor
  · intro h e; apply h; rw [e]; rfl
  · intro h e
    apply h
    have : x.val = 0 := by
      have := congrArg UInt32.toNat e
      simpa [w32] using this
    scalar_tac

/-- `command Inform(address)` from a settled state with the invariant:
the spec's inform then the pump; busy exactly when the spec's `busy`
applies; refused past `LIMIT` or when the spec has no operation (not
STOPPED, or the address is 0). -/
theorem command_inform_spec (he : EntropyRel einst e r) (hf : Faithful cl msg)
    (hOUT : OUT.val + 6 ≤ Usize.max) {s : Client B OFFERS OUT} {a : DhcpEngineSpec.ClientState}
    (h : Related msg c s a) (hi : Inv msg c s a) (hset : Settled c a) (x : U32) :
    ∃ ans s', Client.command inst cl einst s e (Command.Inform x) = ok (ans, s') ∧
      ((ans = .Consumed ∧ ∃ a', DhcpEngineSpec.ClientTransition c r a
          (.command (command msg s (.Inform x))) .consumed a' ∧
          Related msg c s' a' ∧ Inv msg c s' a' ∧ Settled c a') ∨
        (ans = .Busy ∧ s' = s ∧
          DhcpEngineSpec.ClientTransition c r a (.command (command msg s (.Inform x))) .busy a) ∨
        (ans = .Refused ∧ s' = s ∧
          ((limit < a.now ∨ limit < a.entropyIndex ∨ limit < a.tries) ∨
            ∀ o t, ¬ DhcpEngineSpec.ClientOperation c r a
              (.command (command msg s (.Inform x))) o t))) := by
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
      by_cases hst : s.phase = Phase.Stopped
      · simp only [hst]
        have hst' : a.phase = .stopped := by rw [hv.2.2.2, hst]; rfl
        by_cases hx : x = 0#u32
        · simp only [hx, ↓reduceIte, bind_ok]
          refine ⟨.Refused, s, rfl, Or.inr (Or.inr ⟨rfl, rfl, Or.inr ?_⟩)⟩
          intro o t hop
          cases hop with
          | inform _ _ hne _ => exact hne rfl
          | busy hp hnr => rw [hset.pump_eq hp] at hnr; exact hnr hroom
        · simp only [hx, ↓reduceIte]
          obtain ⟨s1, hs1, h1, hi1⟩ := inform_inv (inst := inst) (cl := cl) he h hi hset
            (hv.1 ▸ hn) (hv.2.1 ▸ hix) hst' hroom x (w32_ne_zero.mpr hx)
          have hb : Budget 3 (DhcpEngineSpec.startInform c r a (w32 x)) := by
            refine ⟨?_, ?_, ?_⟩ <;>
              simp [DhcpEngineSpec.startInform, DhcpEngineSpec.scheduleRetry,
                DhcpEngineSpec.emitClient, DhcpEngineSpec.newTransaction] <;>
              unfold limit at * <;> omega
          obtain ⟨s2, hs2, a2, hp, h2, hi2⟩ := pump_spec (inst := inst) he hf hOUT h1 hi1 hb
          refine ⟨_, _, by simp [hs1, hs2], Or.inl ⟨rfl, a2, ?_, h2, hi2, settled_of_pump hp⟩⟩
          exact .step (.inform (hset.pump r) hst' (w32_ne_zero.mpr hx) hroom) hp
      · have hrefuse : ∀ o t, ¬ DhcpEngineSpec.ClientOperation c r a
            (.command (command msg s (.Inform x))) o t := by
          intro o t hop
          cases hop with
          | inform hp hph _ _ =>
            rw [hset.pump_eq hp, hv.2.2.2] at hph
            cases hs : s.phase <;> simp_all [phase]
          | busy hp hnr => rw [hset.pump_eq hp] at hnr; exact hnr hroom
        cases hs : s.phase <;> simp only [hs, bind_ok] at hst ⊢ <;>
          first
            | exact (hst trivial).elim
            | exact ⟨.Refused, s, rfl, Or.inr (Or.inr ⟨rfl, rfl, Or.inr hrefuse⟩)⟩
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

#print axioms DhcpClient.start_inform_spec
#print axioms DhcpClient.command_inform_spec
