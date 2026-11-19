import DhcpClientConfiguration

/-! # The parts of an answer to a request

Step 2 of the receive path, the functions an accepted DHCPACK or DHCPNAK
runs:

* `fuzz_spec`: `fuzz` moves the default T1 and T2 as `fuzzLease` does
  (RFC 2131 section 4.4.5); the moved timers stay below the next
  boundary, so no sum overflows.
* `nak_spec`: `nak` is `nakClient` (RFC 2131 sections 3.1, 3.2 and
  4.4.5). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open TableProofs (ok_of_spec)

namespace DhcpClient

section Client

variable {B : Type} {OFFERS OUT : Usize} {inst : core.convert.AsRef B (Slice U8)}
  {cl : core.clone.Clone B} {E : Type} {einst : Entropy E} {e : E}
  {r : DhcpEngineSpec.Entropy}

/-- `fuzz`: the timers of `fuzzLease` on a lease whose timers `t` holds,
drawing at the entropy index. -/
theorem fuzz_spec (he : EntropyRel einst e r) (s : Client B OFFERS OUT) (f : Facts) (t : Times)
    (m : DhcpEngineSpec.Message) (hf : FactsOf f m) (l : DhcpEngineSpec.Lease)
    (hl : timesOf t = leaseTimes l) :
    ∃ t', Client.fuzz inst cl einst s e f t = ok t' ∧
      timesOf t' = leaseTimes (DhcpEngineSpec.fuzzLease m r s.entropy_index.val l) := by
  simp only [timesOf, leaseTimes, Prod.mk.injEq] at hl
  obtain ⟨hs, h1, h2, h3⟩ := hl
  unfold Client.fuzz DhcpEngineSpec.fuzzLease
  cases ht1 : t.t1 with
  | none => rw [ht1] at h1; rw [← h1]; exact ⟨t, rfl, by simp [timesOf, leaseTimes, hs, ht1, h2, h3]; simpa using h1⟩
  | some a =>
  cases ht2 : t.t2 with
  | none =>
    rw [ht2] at h2; rw [ht1] at h1; rw [← h1, ← h2]
    exact ⟨t, rfl, by simp [timesOf, leaseTimes, hs, ht1, ht2, h3, ← h1]; simpa using h2⟩
  | some b =>
  cases ht3 : t.expires with
  | none =>
    rw [ht3] at h3; rw [ht2] at h2; rw [ht1] at h1; rw [← h1, ← h2, ← h3]
    exact ⟨t, rfl, by simp [timesOf, leaseTimes, hs, ht1, ht2, ht3, ← h1, ← h2]; simpa using h3⟩
  | some c =>
  rw [ht1] at h1; rw [ht2] at h2; rw [ht3] at h3
  rw [← h1, ← h2, ← h3]
  simp only [Option.map_some]
  -- The two gaps, saturating, and the radius.
  obtain ⟨first, hfirst, hfv⟩ : ∃ x, (if b >= a then b - a else ok 0#u64) = ok x ∧
      x.val = b.val - a.val := by
    by_cases hba : a.val ≤ b.val
    · have hge : b >= a := (UScalar.le_equiv _ _).mpr hba
      obtain ⟨x, hx, hxv⟩ := ok_of_spec (U64.sub_spec (x := b) (y := a) hge)
      exact ⟨x, by simp [hge, hx], by rw [hxv.1]⟩
    · have hge : ¬ b >= a := fun h => hba ((UScalar.le_equiv _ _).mp h)
      exact ⟨0#u64, by simp [hge], by simp; omega⟩
  obtain ⟨second, hsecond, hsv⟩ : ∃ x, (if c >= b then c - b else ok 0#u64) = ok x ∧
      x.val = c.val - b.val := by
    by_cases hcb : b.val ≤ c.val
    · have hge : c >= b := (UScalar.le_equiv _ _).mpr hcb
      obtain ⟨x, hx, hxv⟩ := ok_of_spec (U64.sub_spec (x := c) (y := b) hge)
      exact ⟨x, by simp [hge, hx], by rw [hxv.1]⟩
    · have hge : ¬ c >= b := fun h => hcb ((UScalar.le_equiv _ _).mp h)
      exact ⟨0#u64, by simp [hge], by simp; omega⟩
  have hsm : (if first <= second then ok first else ok second : Result U64) =
      ok (if first.val ≤ second.val then first else second) := by
    by_cases hle : first.val ≤ second.val
    · simp [hle, (UScalar.le_equiv _ _).mpr hle]
    · have : ¬ first <= second := fun h => hle ((UScalar.le_equiv _ _).mp h)
      simp [hle, this]
  set smaller := (if first.val ≤ second.val then first else second) with hsmaller
  have hsmv : smaller.val = min (b.val - a.val) (c.val - b.val) := by
    rw [hsmaller]; split <;> omega
  obtain ⟨radius, hrad, hrv⟩ := ok_of_spec (U64.div_spec smaller (y := 4#u64) (by simp))
  have hrv' : radius.val = min (b.val - a.val) (c.val - b.val) / 4 := by rw [hrv, hsmv]; rfl
  -- The draw.
  obtain ⟨fz, hfz, hfzv, hfzle⟩ : ∃ x, (if radius = 0#u64 then ok 0#u64 else do
        let i ← radius - 1#u64
        draw einst e s.entropy_index i) = ok x ∧
      x.val = (if min (b.val - a.val) (c.val - b.val) / 4 == 0 then 0 else
        (r.bounded s.entropy_index.val (min (b.val - a.val) (c.val - b.val) / 4 - 1)).val) ∧
      x.val < max 1 (min (b.val - a.val) (c.val - b.val) / 4) := by
    by_cases hr0 : radius.val = 0
    · have : radius = 0#u64 := by scalar_tac
      refine ⟨0#u64, by simp [this], ?_, by simp⟩
      rw [← hrv', hr0]; rfl
    · have : radius ≠ 0#u64 := fun h => hr0 (by rw [h]; rfl)
      obtain ⟨i, hi, hiv⟩ := ok_of_spec (U64.sub_spec (x := radius) (y := 1#u64) (by scalar_tac))
      obtain ⟨x, hx, hxv⟩ := draw_spec he s.entropy_index i
      have hiv' : i.val = radius.val - 1 := by rw [hiv.1]; rfl
      refine ⟨x, by simp [this, hi, hx], ?_, ?_⟩
      · rw [hxv, hiv', ← hrv']
        simp [hr0]
      · rw [hxv, hiv']
        have := (r.bounded s.entropy_index.val (radius.val - 1)).isLt
        rw [← hrv']
        omega
  -- The moved timers stay below the next boundary, so they fit.
  have hbmax : b.val ≤ U64.max := by scalar_tac
  have hcmax : c.val ≤ U64.max := by scalar_tac
  have ha1 : a.val + fz.val ≤ U64.max := by
    by_cases h0 : min (b.val - a.val) (c.val - b.val) / 4 = 0
    · rw [h0] at hfzle; have := a.hBounds; scalar_tac
    · omega
  have hb1 : b.val + fz.val ≤ U64.max := by
    by_cases h0 : min (b.val - a.val) (c.val - b.val) / 4 = 0
    · rw [h0] at hfzle; scalar_tac
    · omega
  obtain ⟨n1, hn1, hn1v⟩ := ok_of_spec (U64.add_spec (x := a) (y := fz) ha1)
  obtain ⟨n2, hn2, hn2v⟩ := ok_of_spec (U64.add_spec (x := b) (y := fz) hb1)
  have hren := hf.renewal
  have hreb := hf.rebinding
  simp only [hfirst, hsecond, hsm, hrad, hfz, bind_ok]
  cases hr1 : f.renewal <;> cases hr2 : f.rebinding <;>
    simp only [hr1, hr2, Option.map_none, Option.map_some] at hren hreb <;>
    simp [hn1, hn2, timesOf, leaseTimes, hs, ← hren, ← hreb, hn1v, hn2v, hfzv]

variable {msg : Received B → DhcpEngineSpec.Message} {c : DhcpEngineSpec.ClientConfig}

/-- `rebooting`: the phase is REBOOTING. -/
theorem rebooting_spec (s : Client B OFFERS OUT) :
    Client.rebooting inst cl s = ok (phase s.phase == .rebooting) := by
  unfold Client.rebooting
  cases s.phase <;> rfl

/-- `nakClient`: the stop notice for a bound lease's address, then the
restart, with the reboot flag set in REBOOTING (RFC 2131 sections 3.1,
3.2 and 4.4.5). Room for the notice comes from the lease's reserved
slot. -/
theorem nak_spec (he : EntropyRel einst e r) {s : Client B OFFERS OUT}
    {a : DhcpEngineSpec.ClientState} (h : Related msg c s a) (hw : Within a)
    (hroom : a.outputs.length < c.outputCapacity) :
    ∃ s', Client.nak inst cl einst s e = ok s' ∧
      Related msg c s' (DhcpEngineSpec.nakClient r a) ∧ Frame msg c s s' := by
  obtain ⟨xs, hq, rfl⟩ := h.queue
  have hlen : xs.length < OUT.val := by
    simpa [view, h.fixed.config.outputCapacity] using hroom
  unfold Client.nak DhcpEngineSpec.nakClient
  rw [rebooting_spec, bind_ok]
  cases hl : s.lease with
  | none =>
    let s1 : Client B OFFERS OUT :=
      { s with reboot_rejected := s.reboot_rejected || (phase s.phase == .rebooting),
               previous_address := none }
    have h1 : Related msg c s1
        { view msg s xs with
          rebootRejected := (view msg s xs).rebootRejected ||
            (view msg s xs).phase == .rebooting
          previousAddress := (view msg s xs).lease.map (·.configuration.address)
          outputs := (view msg s xs).outputs ++ ((view msg s xs).lease.toList.map
            fun l => DhcpEngineSpec.ClientOutput.notice (.stopAddress l.configuration.address)) } := by
      refine ⟨h.fixed, h.rows, xs, hq, ?_⟩
      simp [s1, view, hl, offers]
    obtain ⟨s', hs', hr', -, hfr⟩ := restart_spec (inst := inst) (cl := cl) he h1 hw 0#u64
      (by simp)
    refine ⟨s', ?_, by simpa using hr',
      (Frame.of_eq rfl rfl (Or.inl rfl) : Frame msg c s s1).trans hfr⟩
    simpa [s1, hl] using hs'
  | some L =>
    obtain ⟨q, hpush, hq'⟩ := push_spec (inst := inst) (cl := cl)
      { s with reboot_rejected := s.reboot_rejected || (phase s.phase == .rebooting),
               previous_address := some L.configuration.address } xs hq hlen
      (Output.Notice (Notice.StopAddress L.configuration.address))
    let s1 : Client B OFFERS OUT :=
      { s with reboot_rejected := s.reboot_rejected || (phase s.phase == .rebooting),
               previous_address := some L.configuration.address, outputs := q }
    have h1 : Related msg c s1
        { view msg s xs with
          rebootRejected := (view msg s xs).rebootRejected ||
            (view msg s xs).phase == .rebooting
          previousAddress := (view msg s xs).lease.map (·.configuration.address)
          outputs := (view msg s xs).outputs ++ ((view msg s xs).lease.toList.map
            fun l => DhcpEngineSpec.ClientOutput.notice (.stopAddress l.configuration.address)) } := by
      refine ⟨h.fixed, h.rows, xs ++ [Output.Notice (Notice.StopAddress L.configuration.address)],
        hq', ?_⟩
      simp [s1, view, hl, offers, output, notice, lease, configuration]
      cases L.configuration.source <;> rfl
    obtain ⟨s', hs', hr', -, hfr⟩ := restart_spec (inst := inst) (cl := cl) he h1 hw 0#u64
      (by simp)
    refine ⟨s', ?_, by simpa using hr',
      (Frame.of_eq rfl rfl (Or.inl rfl) : Frame msg c s s1).trans hfr⟩
    unfold Client.notice
    rw [hl] at hpush
    simpa [hpush, s1, hl] using hs'

end Client

end DhcpClient

#print axioms DhcpClient.fuzz_spec
#print axioms DhcpClient.nak_spec
