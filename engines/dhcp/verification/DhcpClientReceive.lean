import DhcpClientInput
import DhcpClientBoot

/-! # Receiving a message

* `input_effects`: what an input step does to the counters and the
  outputs (the fields of `TimerEffects`): no clock change, no DHCPRELEASE
  sent, at most one draw.
* `Inv.input`: an input step keeps the invariant.
* `receive_spec`: `receive` is the `receive` or `fullReceive` operation of
  the spec, then the pump; a message is returned to the caller exactly
  when the client has no room for it (`fullReceive`, observed as
  `blocked`) or a counter is past `LIMIT` (RFC 2131 sections 4.1 and
  4.4). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open TableProofs (ok_of_spec)

namespace DhcpClient

section Spec

open DhcpEngineSpec

theorem vendor_plain (c : DhcpEngineSpec.ClientConfig) (m : Message) :
    (vendorNotices c m).all (fun y => !isRelease y) = true := by
  dsimp only [vendorNotices]
  split <;> rfl

theorem stopped_plain (l : Option DhcpEngineSpec.Lease) :
    (l.toList.map fun l => ClientOutput.notice (.stopAddress l.configuration.address)).all
      (fun y => !isRelease y) = true := by
  cases l <;> rfl

/-- What an input step keeps, and how far it moves the counters. -/
theorem input_effects {c : DhcpEngineSpec.ClientConfig} {r : DhcpEngineSpec.Entropy} {a a' : ClientState} {m : Message}
    (h : ClientInputStep c r a m a') : TimerEffects a a' := by
  have hv := vendor_plain c m
  cases h with
  | discard => exact ⟨rfl, rfl, Or.inl rfl, Or.inl rfl, by omega, by omega, ⟨[], by simp, rfl⟩⟩
  | offer =>
    exact ⟨rfl, rfl, Or.inl rfl, Or.inl rfl, by simp [collectOffer], by simp [collectOffer],
      ⟨[], by simp [collectOffer], rfl⟩⟩
  | inform =>
    refine ⟨rfl, rfl, Or.inl rfl, Or.inl rfl, by simp [informAck], by simp [informAck],
      ⟨vendorNotices c m ++ [.notice (.initialized
        (configured c { m with yiaddr := a.informAddress.getD 0 }))], by simp [informAck], ?_⟩⟩
    simp only [List.all_append, hv]
    rfl
  | nak =>
    refine ⟨rfl, rfl, Or.inr rfl, Or.inl rfl, by simp [nakClient, restartClient],
      by simp [nakClient, restartClient],
      ⟨_, by simp [nakClient, restartClient], stopped_plain a.lease⟩⟩
  | ack _ _ l =>
    unfold acceptAck
    split
    · split
      · refine ⟨rfl, rfl, Or.inr rfl, Or.inl rfl, by simp [expireClient, restartClient],
          by simp [expireClient, restartClient], ⟨_, by simp [expireClient, restartClient]; rfl, rfl⟩⟩
      · exact ⟨rfl, rfl, Or.inr rfl, Or.inl rfl, by simp [restartClient], by simp [restartClient],
          ⟨[], by simp [restartClient], rfl⟩⟩
    · dsimp only
      split
      · refine ⟨rfl, rfl, Or.inl rfl, Or.inl rfl, by simp, by simp, ⟨_, by simp; rfl, ?_⟩⟩
        simp only [List.all_append, hv]
        rfl
      · refine ⟨rfl, rfl, Or.inl rfl, Or.inl rfl, by simp, by simp, ⟨_, by simp; rfl, ?_⟩⟩
        simp only [List.all_append, hv]
        rfl

end Spec

section Client

variable {B : Type} {OFFERS OUT : Usize} {inst : core.convert.AsRef B (Slice U8)}
  {cl : core.clone.Clone B} {bytes : B → Slice U8} {c : DhcpEngineSpec.ClientConfig}
  {E : Type} {einst : Entropy E} {e : E} {r : DhcpEngineSpec.Entropy}

/-- A step inside a call that `within` admitted, which moves the counters
no further than a timer step (`TimerEffects`), keeps the invariant and
leaves the pump's three rounds of budget. -/
theorem Inv.effects {msg : Received B → DhcpEngineSpec.Message} {s s' : Client B OFFERS OUT}
    {a a' : DhcpEngineSpec.ClientState} (hi : Inv msg c s a)
    (hn : a.now ≤ limit) (hix : a.entropyIndex ≤ limit) (ht : a.tries ≤ limit)
    (e : TimerEffects a a') (hf : Frame msg c s s')
    (hc : DhcpEngineSpec.ClientOutputBound.charge a' ≤ c.outputCapacity)
    (hcp : CandidatePhase a') :
    Inv msg c s' a' ∧ Budget 3 a' := by
  have hb' : Budget 3 a' := by
    refine ⟨e.now ▸ hn, ?_, ?_⟩
    · have := e.entropy; unfold limit at *; omega
    · have := e.tries; unfold limit at *; omega
  refine ⟨⟨hb'.within, ?_, ?_, hc, hf.facts hi.facts, hf.chosen hi.chosen, ?_, hcp⟩, hb'⟩
  · rcases e.started with h | h <;> rw [h, e.now]
    exact hi.started
  · rcases e.requestAt with h | h <;> rw [h, e.now]
    exact hi.requested
  · obtain ⟨ys, hys, hplain⟩ := e.outputs
    rw [hf.ahead, e.releasing, hys]
    exact hi.ahead.append_plain hplain

/-- An input step at a call that `within` admitted keeps the invariant and
leaves the pump's three rounds of budget. -/
theorem Inv.input {msg : Received B → DhcpEngineSpec.Message} {s s' : Client B OFFERS OUT}
    {a a' : DhcpEngineSpec.ClientState} {m : DhcpEngineSpec.Message} (hi : Inv msg c s a)
    (hn : a.now ≤ limit) (hix : a.entropyIndex ≤ limit) (ht : a.tries ≤ limit)
    (hstep : DhcpEngineSpec.ClientInputStep c r a m a') (hf : Frame msg c s s')
    (hc : DhcpEngineSpec.ClientOutputBound.charge a' ≤ c.outputCapacity) :
    Inv msg c s' a' ∧ Budget 3 a' :=
  Inv.effects hi hn hix ht (input_effects hstep) hf hc (candidatePhase_input hi.candidate hstep)

/-- `receive`, two-sided: the message is taken (`none`) exactly when the
client has room, and then the call is the spec's `receive` operation and
the pump; it is handed back with the state unchanged exactly when there is
no room (`fullReceive`, observed as `blocked`) or a counter is past
`LIMIT`. -/
theorem receive_spec (hb : AsBytes inst bytes) (hf : Faithful cl (msgOf bytes))
    (he : EntropyRel einst e r) (hOUT : OUT.val + 6 ≤ Usize.max) {s : Client B OFFERS OUT}
    {a : DhcpEngineSpec.ClientState} (h : Related (msgOf bytes) c s a)
    (hi : Inv (msgOf bytes) c s a) (hset : Settled c a) (m : Received B) (hd : Decoded bytes m) :
    ∃ ret s', Client.receive inst cl einst s e m = ok (ret, s') ∧
      ((ret = none ∧ ∃ a', DhcpEngineSpec.ClientTransition c r a (.receive (msgOf bytes m))
          .consumed a' ∧ Related (msgOf bytes) c s' a' ∧ Inv (msgOf bytes) c s' a' ∧
          Settled c a') ∨
        (ret = some m ∧ s' = s ∧ ¬ DhcpEngineSpec.ClientRoom c a ∧
          DhcpEngineSpec.ClientTransition c r a (.receive (msgOf bytes m)) .blocked a) ∨
        (ret = some m ∧ s' = s ∧ (limit < a.now ∨ limit < a.entropyIndex ∨ limit < a.tries))) := by
  unfold Client.receive
  rw [within_spec]
  simp only [bind_ok]
  have hv : a.now = s.now.val ∧ a.entropyIndex = s.entropy_index.val ∧ a.tries = s.tries.val := by
    obtain ⟨xs, -, rfl⟩ := h.queue; exact ⟨rfl, rfl, rfl⟩
  by_cases hw : s.now.val ≤ limit ∧ s.entropy_index.val ≤ limit ∧ s.tries.val ≤ limit
  · obtain ⟨hn, hix, ht⟩ := hw
    simp only [hn, hix, ht, decide_true, Bool.and_self, ↓reduceIte]
    rw [room_spec h hOUT]
    by_cases hroom : DhcpEngineSpec.ClientRoom c a
    · rw [decide_eq_true hroom]
      simp only [bind_ok, ↓reduceIte]
      obtain ⟨s1, hs1, a1, hstep, h1, hfr⟩ := input_spec (inst := inst) (cl := cl) hb hf he h hi
        hroom m hd
      have hop : DhcpEngineSpec.ClientOperation c r a (.receive (msgOf bytes m)) .consumed a1 :=
        .receive (hset.pump r) hroom hstep
      obtain ⟨hi1, hb1⟩ := Inv.input hi (hv.1 ▸ hn) (hv.2.1 ▸ hix) (hv.2.2 ▸ ht) hstep hfr
        (DhcpEngineSpec.ClientOutputBound.operation_charge hop hi.charge)
      obtain ⟨s2, hs2, a2, hp, h2, hi2⟩ := pump_spec (inst := inst) he hf hOUT h1 hi1 hb1
      exact ⟨none, s2, by simp [hs1, hs2], Or.inl ⟨rfl, a2, .step hop hp, h2, hi2,
        settled_of_pump hp⟩⟩
    · rw [decide_eq_false hroom]
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
      exact ⟨some m, s, rfl, Or.inr (Or.inl ⟨rfl, rfl, hroom,
        .step (.fullReceive (hset.pump r) hroom) (hset.pump r)⟩)⟩
  · have hf' : (decide (s.now.val ≤ limit) && decide (s.entropy_index.val ≤ limit) &&
        decide (s.tries.val ≤ limit)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      omega
    simp only [hf', Bool.false_eq_true, ↓reduceIte]
    refine ⟨some m, s, rfl, Or.inr (Or.inr ⟨rfl, rfl, ?_⟩)⟩
    rw [hv.1, hv.2.1, hv.2.2]
    omega

end Client

end DhcpClient

#print axioms DhcpClient.input_effects
#print axioms DhcpClient.receive_spec
