import DhcpClientInform

/-! # A network change

`command_changed_spec`: the translated `command NetworkChanged` from a
settled state with the invariant (RFC 2131 sections 3.2 and 3.7). With
room in the output it is `ClientOperation.changed` then the pump: the
lease, if any, is withdrawn with its stop notice and offered to the boot
as the saved lease to verify, keeping `Inv` and ending settled. Busy
exactly when the spec's `busy` applies. Refused, with the state
unchanged, only past `LIMIT`: the spec has no other refusal for it. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open TableProofs (ok_of_spec)

namespace DhcpClient

section Client

variable {B : Type} {OFFERS OUT : Usize} {inst : core.convert.AsRef B (Slice U8)}
  {cl : core.clone.Clone B} {msg : Received B → DhcpEngineSpec.Message}
  {c : DhcpEngineSpec.ClientConfig} {E : Type} {einst : Entropy E} {e : E}
  {r : DhcpEngineSpec.Entropy}

/-- The spec state a network change reaches from `a`, before the pump. -/
abbrev changedState (r : DhcpEngineSpec.Entropy) (a : DhcpEngineSpec.ClientState) :
    DhcpEngineSpec.ClientState :=
  DhcpEngineSpec.bootClient r { a with lease := none, outputs := a.outputs ++
    (a.lease.toList.map fun l => .notice (.stopAddress l.configuration.address)) } a.lease

/-- A Rust state related to the changed state, reached keeping the Rust
bookkeeping, has the invariant. -/
theorem changed_inv {s s' : Client B OFFERS OUT} {a : DhcpEngineSpec.ClientState}
    (hi : Inv msg c s a) (hset : Settled c a) (hroom : DhcpEngineSpec.ClientOutputRoom c a)
    (hix : a.entropyIndex ≤ limit)
    (hfr : Frame msg c s s') : Inv msg c s' (changedState r a) := by
  have hop : DhcpEngineSpec.ClientOperation c r a (.command .networkChanged) .consumed
      (changedState r a) := .changed (hset.pump r) hroom
  refine ⟨?_, ?_, ?_, DhcpEngineSpec.ClientOutputBound.operation_charge hop hi.charge,
    hfr.facts hi.facts, hfr.chosen hi.chosen, ?_, candidatePhase_operation hi.candidate hop⟩
  · obtain ⟨-, -, fn, fi, ft, -⟩ := boot_fields r { a with lease := none, outputs := a.outputs ++
      (a.lease.toList.map fun l => .notice (.stopAddress l.configuration.address)) } a.lease
    obtain ⟨h1, h2, h3⟩ := hi.within
    refine ⟨?_, ?_, ?_⟩
    · rw [fn]; exact h1
    · rw [fi]; simp only; unfold limit at *; omega
    · rw [ft]; unfold limit; omega
  · obtain ⟨-, -, fn, -, -, fs⟩ := boot_fields r { a with lease := none, outputs := a.outputs ++
      (a.lease.toList.map fun l => .notice (.stopAddress l.configuration.address)) } a.lease
    rw [fs, fn]
  · obtain ⟨-, -, fn, -⟩ := boot_fields r { a with lease := none, outputs := a.outputs ++
      (a.lease.toList.map fun l => .notice (.stopAddress l.configuration.address)) } a.lease
    rw [boot_request_at, fn]
    exact hi.requested
  · obtain ⟨ho, hr, -⟩ := boot_fields r { a with lease := none, outputs := a.outputs ++
      (a.lease.toList.map fun l => .notice (.stopAddress l.configuration.address)) } a.lease
    rw [hfr.ahead, ho, hr]
    exact hi.ahead.append_plain (by cases a.lease <;> simp [isRelease])

/-- The Rust half of a network change: the translated branch is the
spec's `changedState`, keeping the Rust bookkeeping. -/
theorem changed_spec (he : EntropyRel einst e r) {s : Client B OFFERS OUT}
    {a : DhcpEngineSpec.ClientState} (h : Related msg c s a) (hw : Within a)
    (hroom : a.outputs.length < c.outputCapacity) :
    ∃ s', Client.apply inst cl einst s e Command.NetworkChanged = ok (.Consumed, s') ∧
      Related msg c s' (changedState r a) ∧ Frame msg c s s' := by
  obtain ⟨xs, hq, rfl⟩ := h.queue
  cases hL : s.lease with
  | none =>
    have hap : Client.apply inst cl einst s e Command.NetworkChanged = (do
        let (self1, saved1) ← ok (({ s with lease := none } : Client B OFFERS OUT),
          (none : Option (Lease B)))
        let self2 ← Client.boot inst cl einst self1 e saved1
        ok (Answer.Consumed, self2)) := by
      unfold Client.apply
      rw [hL]
      rfl
    have hs : ({ s with lease := none } : Client B OFFERS OUT) = s := by
      cases s; simp_all
    have hv : ({ view msg s xs with
        lease := none
        outputs := (view msg s xs).outputs ++
          ((view msg s xs).lease.toList.map fun l =>
            DhcpEngineSpec.ClientOutput.notice (.stopAddress l.configuration.address)) } :
          DhcpEngineSpec.ClientState) = view msg s xs := by
      simp [view, hL]
    obtain ⟨s', hs', h', -, hfr⟩ := boot_spec (inst := inst) (cl := cl) he
      ⟨h.fixed, h.rows, xs, hq, rfl⟩ hw none
    refine ⟨s', ?_, ?_, hfr⟩
    · rw [hap]
      simp only [bind_ok]
      change Aeneas.Std.bind (Client.boot inst cl einst { s with lease := none } e none)
        (fun self2 => ok (Answer.Consumed, self2)) = _
      rw [hs, hs']
      simp only [bind_ok]
    · simp only [changedState]
      rw [hv]
      have : (view msg s xs).lease = none := by simp [view, hL]
      rw [this]
      simpa using h'
  | some L =>
    have hap : Client.apply inst cl einst s e Command.NetworkChanged = (do
        let (self1, saved1) ← (do
          let self2 ← Client.notice inst cl { s with lease := none }
            (Notice.StopAddress L.configuration.address)
          ok (self2, some L))
        let self2 ← Client.boot inst cl einst self1 e saved1
        ok (Answer.Consumed, self2)) := by
      unfold Client.apply
      rw [hL]
      rfl
    have hlen : xs.length < OUT.val := by
      simpa [view, h.fixed.config.outputCapacity] using hroom
    obtain ⟨q, hpush, hq'⟩ := push_spec (inst := inst) (cl := cl)
      { s with lease := none } xs hq hlen (Output.Notice (Notice.StopAddress L.configuration.address))
    let s1 : Client B OFFERS OUT := { s with lease := none, outputs := q }
    have h1 : Related msg c s1
        { view msg s xs with
          lease := none
          outputs := (view msg s xs).outputs ++
            ((view msg s xs).lease.toList.map fun l =>
              DhcpEngineSpec.ClientOutput.notice (.stopAddress l.configuration.address)) } := by
      refine ⟨h.fixed, h.rows, xs ++ [Output.Notice (Notice.StopAddress L.configuration.address)],
        hq', ?_⟩
      simp [s1, view, output, notice, offers, hL, lease_address]
    have hw1 : Within { view msg s xs with
          lease := none
          outputs := (view msg s xs).outputs ++
            ((view msg s xs).lease.toList.map fun l =>
              DhcpEngineSpec.ClientOutput.notice (.stopAddress l.configuration.address)) } :=
      ⟨hw.1, hw.2.1, hw.2.2⟩
    obtain ⟨s', hs', h', -, hfr⟩ := boot_spec (inst := inst) (cl := cl) he h1 hw1 (some L)
    refine ⟨s', ?_, ?_, (Frame.of_eq rfl rfl (Or.inl rfl) : Frame msg c s s1).trans hfr⟩
    · rw [hap]
      simp only [Client.notice, hpush, bind_ok]
      change Aeneas.Std.bind (Client.boot inst cl einst s1 e (some L))
        (fun self2 => ok (Answer.Consumed, self2)) = _
      rw [hs']
      simp only [bind_ok]
    · have : (view msg s xs).lease = some (leaseOf msg s L) := by simp [view, hL]
      simp only [changedState]
      rw [this] at h' ⊢
      exact h'

/-- `command NetworkChanged` from a settled state with the invariant: the
spec's network change then the pump; busy exactly when the spec's `busy`
applies; refused only past `LIMIT`. -/
theorem command_changed_spec (he : EntropyRel einst e r) (hf : Faithful cl msg)
    (hOUT : OUT.val + 6 ≤ Usize.max) {s : Client B OFFERS OUT} {a : DhcpEngineSpec.ClientState}
    (h : Related msg c s a) (hi : Inv msg c s a) (hset : Settled c a) :
    ∃ ans s', Client.command inst cl einst s e Command.NetworkChanged = ok (ans, s') ∧
      ((ans = .Consumed ∧ ∃ a', DhcpEngineSpec.ClientTransition c r a
          (.command (command msg s .NetworkChanged)) .consumed a' ∧
          Related msg c s' a' ∧ Inv msg c s' a' ∧ Settled c a') ∨
        (ans = .Busy ∧ s' = s ∧
          DhcpEngineSpec.ClientTransition c r a (.command (command msg s .NetworkChanged))
            .busy a) ∨
        (ans = .Refused ∧ s' = s ∧ (limit < a.now ∨ limit < a.entropyIndex ∨ limit < a.tries))) := by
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
      have hroom' : a.outputs.length < c.outputCapacity := by
        unfold DhcpEngineSpec.ClientOutputRoom at hroom; omega
      obtain ⟨s1, hs1, h1, hfr⟩ := changed_spec (inst := inst) (cl := cl) he h hi.within hroom'
      have hi1 : Inv msg c s1 (changedState r a) := changed_inv hi hset hroom (hv.2.1 ▸ hix) hfr
      have hb : Budget 3 (changedState r a) := by
        obtain ⟨-, -, fn, fi, ft, -⟩ := boot_fields r { a with lease := none, outputs := a.outputs ++
          (a.lease.toList.map fun l => .notice (.stopAddress l.configuration.address)) } a.lease
        refine ⟨?_, ?_, ?_⟩
        · rw [fn, hv.1]; exact hn
        · rw [fi]; simp only; rw [hv.2.1]; unfold limit at *; omega
        · rw [ft]; unfold limit; omega
      obtain ⟨s2, hs2, a2, hp, h2, hi2⟩ := pump_spec (inst := inst) he hf hOUT h1 hi1 hb
      refine ⟨_, _, by simp [hs1, hs2], Or.inl ⟨rfl, a2, ?_, h2, hi2, settled_of_pump hp⟩⟩
      exact .step (.changed (hset.pump r) hroom) hp
    · simp only [hroom, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨.Busy, s, rfl, Or.inr (Or.inl ⟨rfl, rfl, .step (.busy (hset.pump r) hroom)
        (hset.pump r)⟩)⟩
  · have hf' : (decide (s.now.val ≤ limit) && decide (s.entropy_index.val ≤ limit) &&
        decide (s.tries.val ≤ limit)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      omega
    simp only [hf', Bool.false_eq_true, ↓reduceIte]
    refine ⟨.Refused, s, rfl, Or.inr (Or.inr ⟨rfl, rfl, ?_⟩)⟩
    rw [hv.1, hv.2.1, hv.2.2]
    omega

end Client

end DhcpClient

#print axioms DhcpClient.changed_spec
#print axioms DhcpClient.command_changed_spec
