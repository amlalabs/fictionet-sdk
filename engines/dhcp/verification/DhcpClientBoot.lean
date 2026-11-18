import DhcpClientRelease
import DhcpClientExpiry

/-! # Booting

`boot_spec`: the translated `boot` is `bootClient` (RFC 2131 sections
3.1, 3.2 and 3.7): forget the last transaction identifier, restart, and
with a saved lease that was not rejected before, verify it from
INIT-REBOOT at once. It keeps the outputs and the Rust bookkeeping.

`command_boot_spec`: the translated `command Boot(saved)` from a settled
state with the invariant: refused only past `LIMIT` or when the spec has
no operation (the client is not STOPPED); busy exactly when the spec's
`busy` applies; otherwise `ClientOperation.boot` then the pump, keeping
`Inv` and ending settled. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open TableProofs (ok_of_spec)

namespace DhcpClient

section Client

variable {B : Type} {OFFERS OUT : Usize} {inst : core.convert.AsRef B (Slice U8)}
  {cl : core.clone.Clone B} {msg : Received B → DhcpEngineSpec.Message}
  {c : DhcpEngineSpec.ClientConfig} {E : Type} {einst : Entropy E} {e : E}
  {r : DhcpEngineSpec.Entropy}

/-- The spec's lease for a Rust lease of the client `s`. -/
abbrev leaseOf (msg : Received B → DhcpEngineSpec.Message) (s : Client B OFFERS OUT)
    (l : Lease B) : DhcpEngineSpec.Lease :=
  lease msg (s.fallback.val.map parameter) l

/-- The spec command for a Rust command of the client `s`. -/
def command (msg : Received B → DhcpEngineSpec.Message) (s : Client B OFFERS OUT) :
    Command B → DhcpEngineSpec.ClientCommand
  | .Boot saved => .boot (saved.map (leaseOf msg s))
  | .NetworkChanged => .networkChanged
  | .Inform a => .inform (w32 a)
  | .RenewEarly => .renewEarly
  | .Release => .release

/-- A call that keeps the Rust bookkeeping (`Frame`), the outputs and the
releasing lease keeps the invariant for any state within the machine
bound that starts its transaction no later than now and whose charge fits. -/
theorem Inv.of_frame {s s' : Client B OFFERS OUT} {a a' : DhcpEngineSpec.ClientState}
    (hi : Inv msg c s a) (hf : Frame msg c s s') (ho : a'.outputs = a.outputs)
    (hr : a'.releasing = a.releasing) (hw : Within a') (hs : a'.startedAt ≤ a'.now)
    (hq : a'.requestAt ≤ a'.now)
    (hc : DhcpEngineSpec.ClientOutputBound.charge a' ≤ c.outputCapacity)
    (hcp : CandidatePhase a') : Inv msg c s' a' where
  within := hw
  started := hs
  requested := hq
  charge := hc
  facts := hf.facts hi.facts
  chosen := hf.chosen hi.chosen
  ahead := by rw [hf.ahead, ho, hr]; exact hi.ahead
  candidate := hcp

/-- `bootClient`. -/
theorem boot_spec (he : EntropyRel einst e r) {s : Client B OFFERS OUT}
    {a : DhcpEngineSpec.ClientState} (h : Related msg c s a) (hw : Within a)
    (saved : Option (Lease B)) :
    ∃ s', Client.boot inst cl einst s e saved = ok s' ∧
      Related msg c s' (DhcpEngineSpec.bootClient r a (saved.map (leaseOf msg s))) ∧
      s'.outputs = s.outputs ∧ Frame msg c s s' := by
  obtain ⟨xs, hq, rfl⟩ := h.queue
  have h0 : Related msg c { s with last_xid := none } { view msg s xs with lastXid := none } :=
    ⟨h.fixed, h.rows, xs, hq, by simp [view, offers]⟩
  obtain ⟨s1, hs1, h1, hout, hfr0⟩ := restart_spec (inst := inst) (cl := cl) he h0 hw 0#u64
    (by simp)
  have hfr : Frame msg c s s1 :=
    (Frame.of_eq rfl rfl (Or.inl rfl) : Frame msg c s { s with last_xid := none }).trans hfr0
  have e0 : (0#u64).val = 0 := rfl
  unfold Client.boot
  simp only [hs1, bind_ok]
  obtain ⟨xs1, hq1, hv1⟩ := h1.queue
  have hfb : s1.fallback.val.map parameter = s.fallback.val.map parameter :=
    h1.fixed.fallback.symm.trans h.fixed.fallback
  cases saved with
  | none =>
    refine ⟨s1, rfl, ?_, hout, hfr⟩
    simpa [DhcpEngineSpec.bootClient] using h1
  | some L =>
    simp only [Option.map_some]
    by_cases hrj : s1.reboot_rejected = true
    · refine ⟨s1, by simp [hrj], ?_, hout, hfr⟩
      have hrj' : (DhcpEngineSpec.restartClient r { view msg s xs with lastXid := none }
          (0#u64).val).rebootRejected = true := by
        rw [hv1]; simpa [view] using hrj
      have hb : DhcpEngineSpec.bootClient r (view msg s xs) (some (leaseOf msg s L)) =
          DhcpEngineSpec.restartClient r { view msg s xs with lastXid := none } (0#u64).val := by
        unfold DhcpEngineSpec.bootClient
        simp only [e0] at hrj' ⊢
        simp only [hrj', ↓reduceIte]
      rw [hb]
      exact h1
    · have hrjf : s1.reboot_rejected = false := by simpa using hrj
      refine ⟨{ s1 with next_at := some s1.now, phase := .InitReboot, remembered := some L },
        by simp [hrjf], ⟨h1.fixed, h1.rows, xs1, hq1, ?_⟩, hout,
        hfr.trans (Frame.of_eq rfl rfl (Or.inl rfl))⟩
      have hrj' : (DhcpEngineSpec.restartClient r { view msg s xs with lastXid := none }
          (0#u64).val).rebootRejected = false := by
        rw [hv1]; simpa [view] using hrjf
      have hb : DhcpEngineSpec.bootClient r (view msg s xs) (some (leaseOf msg s L)) =
          { DhcpEngineSpec.restartClient r { view msg s xs with lastXid := none } (0#u64).val with
            phase := .initReboot, remembered := some (leaseOf msg s L),
            nextAt := some (DhcpEngineSpec.restartClient r { view msg s xs with lastXid := none }
              (0#u64).val).now } := by
        unfold DhcpEngineSpec.bootClient
        simp only [e0] at hrj' ⊢
        simp only [hrj', Bool.false_eq_true, ↓reduceIte]
      rw [hb, hv1]
      simp [view, phase, hfb, leaseOf, hrjf, offers]

/-- What `bootClient` keeps and moves: the outputs and the releasing
lease stay, the clock stays, one draw, no tries, and the transaction
starts now. -/
theorem boot_fields (r : DhcpEngineSpec.Entropy) (a : DhcpEngineSpec.ClientState)
    (saved : Option DhcpEngineSpec.Lease) :
    (DhcpEngineSpec.bootClient r a saved).outputs = a.outputs ∧
    (DhcpEngineSpec.bootClient r a saved).releasing = a.releasing ∧
    (DhcpEngineSpec.bootClient r a saved).now = a.now ∧
    (DhcpEngineSpec.bootClient r a saved).entropyIndex = a.entropyIndex + 1 ∧
    (DhcpEngineSpec.bootClient r a saved).tries = 0 ∧
    (DhcpEngineSpec.bootClient r a saved).startedAt = a.now := by
  unfold DhcpEngineSpec.bootClient DhcpEngineSpec.restartClient
  cases saved with
  | none => simp
  | some l => simp only; split <;> simp

/-- `bootClient` keeps the time of the last request. -/
theorem boot_request_at (r : DhcpEngineSpec.Entropy) (a : DhcpEngineSpec.ClientState)
    (saved : Option DhcpEngineSpec.Lease) :
    (DhcpEngineSpec.bootClient r a saved).requestAt = a.requestAt := by
  unfold DhcpEngineSpec.bootClient DhcpEngineSpec.restartClient
  cases saved with
  | none => simp
  | some l => simp only; split <;> simp

/-- `boot` keeps the invariant, from a state within `LIMIT`. -/
theorem boot_inv (he : EntropyRel einst e r) {s : Client B OFFERS OUT}
    {a : DhcpEngineSpec.ClientState} (h : Related msg c s a) (hi : Inv msg c s a)
    (hset : Settled c a) (hn : a.now ≤ limit) (hix : a.entropyIndex ≤ limit)
    (hst : a.phase = .stopped) (hroom : DhcpEngineSpec.ClientOutputRoom c a)
    (saved : Option (Lease B)) :
    ∃ s', Client.boot inst cl einst s e saved = ok s' ∧
      Related msg c s' (DhcpEngineSpec.bootClient r a (saved.map (leaseOf msg s))) ∧
      Inv msg c s' (DhcpEngineSpec.bootClient r a (saved.map (leaseOf msg s))) := by
  obtain ⟨s', hs', h', hout, hfr⟩ := boot_spec (inst := inst) (cl := cl) he h hi.within saved
  obtain ⟨fo, fr, fn, fi, ft, fs⟩ := boot_fields r a (saved.map (leaseOf msg s))
  refine ⟨s', hs', h', Inv.of_frame hi hfr fo fr ?_ ?_ ?_ ?_ (candidatePhase_boot r a _)⟩
  · have := hi.within.2.2
    refine ⟨?_, ?_, ?_⟩ <;> (try rw [fn]) <;> (try rw [fi]) <;> (try rw [ft]) <;> unfold limit at * <;>
      omega
  · rw [fs, fn]
  · rw [boot_request_at, fn]; exact hi.requested
  · exact DhcpEngineSpec.ClientOutputBound.operation_charge
      (.boot (r := r) (saved := saved.map (leaseOf msg s)) (hset.pump r) hst hroom) hi.charge

/-- `command Boot(saved)` from a settled state with the invariant: the
spec's boot then the pump; busy exactly when the spec's `busy` applies;
refused past `LIMIT` or when the spec has no operation (not STOPPED). -/
theorem command_boot_spec (he : EntropyRel einst e r) (hf : Faithful cl msg)
    (hOUT : OUT.val + 6 ≤ Usize.max) {s : Client B OFFERS OUT} {a : DhcpEngineSpec.ClientState}
    (h : Related msg c s a) (hi : Inv msg c s a) (hset : Settled c a)
    (saved : Option (Lease B)) :
    ∃ ans s', Client.command inst cl einst s e (Command.Boot saved) = ok (ans, s') ∧
      ((ans = .Consumed ∧ ∃ a', DhcpEngineSpec.ClientTransition c r a
          (.command (command msg s (.Boot saved))) .consumed a' ∧
          Related msg c s' a' ∧ Inv msg c s' a' ∧ Settled c a') ∨
        (ans = .Busy ∧ s' = s ∧
          DhcpEngineSpec.ClientTransition c r a (.command (command msg s (.Boot saved))) .busy a) ∨
        (ans = .Refused ∧ s' = s ∧
          ((limit < a.now ∨ limit < a.entropyIndex ∨ limit < a.tries) ∨
            ∀ o t, ¬ DhcpEngineSpec.ClientOperation c r a
              (.command (command msg s (.Boot saved))) o t))) := by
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
        obtain ⟨s1, hs1, h1, hi1⟩ := boot_inv (inst := inst) (cl := cl) he h hi hset
          (hv.1 ▸ hn) (hv.2.1 ▸ hix) hst' hroom saved
        have hb : Budget 3 (DhcpEngineSpec.bootClient r a (saved.map (leaseOf msg s))) := by
          obtain ⟨-, -, fn, fi, ft, -⟩ := boot_fields r a (saved.map (leaseOf msg s))
          refine ⟨?_, ?_, ?_⟩
          · rw [fn, hv.1]; exact hn
          · rw [fi, hv.2.1]; unfold limit at *; omega
          · rw [ft]; unfold limit; omega
        obtain ⟨s2, hs2, a2, hp, h2, hi2⟩ := pump_spec (inst := inst) he hf hOUT h1 hi1 hb
        refine ⟨_, _, by simp [hs1, hs2], Or.inl ⟨rfl, a2, ?_, h2, hi2, settled_of_pump hp⟩⟩
        exact .step (.boot (hset.pump r) hst' hroom) hp
      · have hrefuse : ∀ o t, ¬ DhcpEngineSpec.ClientOperation c r a
            (.command (command msg s (.Boot saved))) o t := by
          intro o t hop
          cases hop with
          | boot hp hph _ =>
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

#print axioms DhcpClient.boot_spec
#print axioms DhcpClient.command_boot_spec
