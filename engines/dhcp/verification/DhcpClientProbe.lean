import DhcpClientReceive
import DhcpClientRelease

/-! # The address check

* `bind_spec`: the translated `bind` is `bindClient` (RFC 2131 sections
  3.1, 3.2 and 4.4.1): BOUND on the candidate lease, the offers dropped,
  the configuration and the address announced, and a changed address
  reported.
* `decline_spec`: the translated `decline` is `declineClient`: the
  DHCPDECLINE for the candidate, then a restart at least ten seconds out.
* `probe_spec`: the translated `probe`, two-sided, from a settled state
  with the invariant. A result for the candidate's address with room for
  its outputs is the spec's `clear` or `conflict` then the pump; a result
  for any other address is `staleProbe` with the state unchanged; a result
  for the candidate's address without room is `fullProbe` (`Busy`, the
  state unchanged); `Refused` with the state unchanged only past
  `LIMIT`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

namespace DhcpClient

/-- The spec's probe result for the translated one. -/
def probeResult : fictionet_engine_dhcp.ProbeResult → DhcpEngineSpec.ProbeResult
  | .Clear => .clear
  | .InUse => .inUse

/-- The state has a candidate lease for `address`: the lease the check is
for. -/
def Checks (a : DhcpEngineSpec.ClientState) (address : Dhcp.IPv4) : Prop :=
  ∃ x, a.candidate = some x ∧ x.lease.configuration.address = address

section Spec

open DhcpEngineSpec

/-- What `bindClient` keeps: no clock, counter or start change, and only
notices and an announcement appended. -/
theorem bind_effects (c : DhcpEngineSpec.ClientConfig) (a : ClientState) (l : Lease) :
    TimerEffects a (bindClient c a l) := by
  refine ⟨rfl, rfl, Or.inl rfl, Or.inl rfl, Nat.le_add_right _ _, Nat.le_add_right _ _, ?_⟩
  unfold bindClient
  refine ⟨_, List.append_assoc _ _ _, ?_⟩
  split
  · split <;> rfl
  · rfl

/-- What `declineClient` keeps: the clock; one draw, the tries reset, the
transaction restarted now, and only a DHCPDECLINE appended. -/
theorem decline_effects (c : DhcpEngineSpec.ClientConfig) (r : DhcpEngineSpec.Entropy)
    (a : ClientState) (l : Lease) :
    TimerEffects a (declineClient c r a l) := by
  refine ⟨rfl, rfl, Or.inr rfl, Or.inl rfl, ?_, ?_, ⟨_, rfl, ?_⟩⟩
  · simp [declineClient, restartClient, emitClient]
  · simp [declineClient, restartClient, emitClient]
  · simp [isRelease, clientMessage]

end Spec

section Client

variable {B : Type} {OFFERS OUT : Usize} {inst : core.convert.AsRef B (Slice U8)}
  {cl : core.clone.Clone B} {msg : Received B → DhcpEngineSpec.Message}
  {c : DhcpEngineSpec.ClientConfig} {E : Type} {einst : Entropy E} {e : E}
  {r : DhcpEngineSpec.Entropy}

/-- `bind` is `bindClient` on the candidate lease. -/
theorem bind_spec (hf : Faithful cl msg) {s : Client B OFFERS OUT}
    {a : DhcpEngineSpec.ClientState} (h : Related msg c s a)
    (hroom : a.outputs.length + 3 ≤ c.outputCapacity) {L : Lease B} (hL : s.candidate = some L) :
    ∃ s', Client.bind inst cl s = ok s' ∧
      Related msg c s' (DhcpEngineSpec.bindClient c a (lease msg c.fallback L)) ∧
      Frame msg c s s' := by
  obtain ⟨xs, hq, rfl⟩ := h.queue
  have hlen : xs.length + 3 ≤ OUT.val := by
    simpa [view, h.fixed.config.outputCapacity] using hroom
  obtain ⟨x, hx, hxv⟩ := configuration_clone (msg := msg) hf c.fallback L.configuration
  obtain ⟨A, hclear, hnone⟩ := clear_offers_spec (inst := inst) (cl := cl)
    { s with next_at := none, phase := Phase.Bound, lease := some L, candidate := none,
             chosen := none, remembered := none }
  let s1 : Client B OFFERS OUT :=
    { s with
      next_at := none
      phase := Phase.Bound
      lease := some L
      candidate := none
      chosen := none
      remembered := none
      offers := A
      offer_count := 0#usize
      choose_at := none
      reboot_rejected := false }
  obtain ⟨q1, hp1, hq1⟩ := push_spec (inst := inst) (cl := cl) s1 xs hq (by omega)
    (Output.Notice (Notice.Initialized x))
  obtain ⟨q2, hp2, hq2⟩ := push_spec (inst := inst) (cl := cl) { s1 with outputs := q1 } _ hq1
    (by simp; omega) (Output.AnnounceAddress L.configuration.address)
  have hcall : Client.bind inst cl s = (do
      let self3 ← Client.push inst cl { s1 with outputs := q1 }
        (Output.AnnounceAddress L.configuration.address)
      match self3.previous_address with
      | none => ok self3
      | some old =>
        if old != L.configuration.address then
          Client.notice inst cl self3 (Notice.AddressChanged old L.configuration.address)
        else ok self3) := by
    simp only [s1] at hp1
    unfold Client.bind Client.notice
    simp [hL, core.option.Option.take, hx, hclear, hp1]
    rfl
  have hrows : OfferRows ({ s1 with outputs := q2 } : Client B OFFERS OUT) :=
    ⟨by simp [s1], fun k hk => ⟨fun h => by simp [s1] at h, fun _ => hnone k hk⟩⟩
  have hfr : ∀ q, Frame msg c s ({ s1 with outputs := q } : Client B OFFERS OUT) :=
    fun q => Frame.of_empty rfl hnone (Or.inr rfl)
  rw [h.fixed.fallback] at hxv
  rw [hcall, hp2, bind_ok]
  cases hpa : s.previous_address with
  | none =>
    refine ⟨{ s1 with outputs := q2 }, by simp [s1, hpa], ⟨h.fixed, hrows, _, hq2, ?_⟩, hfr q2⟩
    simp [s1, view, offers, output, notice, hxv, h.fixed.fallback, h.fixed.config.hwAddr, phase,
      lease, configuration_address, hpa, DhcpEngineSpec.bindClient]
  | some old =>
    by_cases hne : old = L.configuration.address
    · refine ⟨{ s1 with outputs := q2 }, by simp [s1, hpa, hne], ⟨h.fixed, hrows, _, hq2, ?_⟩,
        hfr q2⟩
      simp [s1, view, offers, output, notice, hxv, h.fixed.fallback, h.fixed.config.hwAddr, phase,
        lease, configuration_address, hpa, hne, DhcpEngineSpec.bindClient]
    · obtain ⟨q3, hp3, hq3⟩ := push_spec (inst := inst) (cl := cl) { s1 with outputs := q2 } _ hq2
        (by simp; omega) (Output.Notice (Notice.AddressChanged old L.configuration.address))
      refine ⟨{ s1 with outputs := q3 }, ?_, ⟨h.fixed, ?_, _, hq3, ?_⟩, hfr q3⟩
      · simp only [s1] at hp3 ⊢
        simp only [hpa] at hp3
        simp [hpa, hne, Client.notice]
        simpa using hp3
      · exact ⟨hrows.1, hrows.2⟩
      · have hne' : w32 old ≠ w32 L.configuration.address := fun h => hne ((w32_eq_iff _ _).mp h)
        simp [s1, view, offers, output, notice, hxv, h.fixed.fallback, h.fixed.config.hwAddr, phase,
          lease, configuration_address, hpa, hne', DhcpEngineSpec.bindClient]

/-- `decline` is `declineClient` on the candidate lease. -/
theorem decline_spec (he : EntropyRel einst e r) {s : Client B OFFERS OUT}
    {a : DhcpEngineSpec.ClientState} (h : Related msg c s a) (hw : Within a)
    (hroom : a.outputs.length < c.outputCapacity) {L : Lease B} (hL : s.candidate = some L) :
    ∃ s', Client.decline inst cl einst s e = ok s' ∧
      Related msg c s' (DhcpEngineSpec.declineClient c r a (lease msg c.fallback L)) ∧
      Frame msg c s s' := by
  have hs : ({ s with candidate := some L } : Client B OFFERS OUT) = s := by rw [← hL]
  obtain ⟨s1, hs1, h1, hk1⟩ := emit_spec (inst := inst) (cl := cl) h hroom
    (k := Kind.Decline L.configuration.address L.server) (ks := .decline (lease msg c.fallback L))
    ⟨lease_address msg c.fallback L, rfl⟩
  obtain ⟨s2, hs2, h2, -, hfr2⟩ := restart_spec (inst := inst) (cl := cl) he h1 hw 10000#u64
    (by simp)
  refine ⟨s2, ?_, h2, hk1.frame.trans hfr2⟩
  have hcall : Client.decline inst cl einst s e = (do
      let s1 ← Client.emit inst cl s (Kind.Decline L.configuration.address L.server)
      Client.restart inst cl einst s1 e 10000#u64) := by
    unfold Client.decline
    simp [hL, hs]
  rw [hcall, hs1, bind_ok, hs2]

/-- `probe` on a state with a candidate lease `L`: the result is for
`L` exactly when the addresses agree. -/
theorem probe_some {s : Client B OFFERS OUT} {L : Lease B} (hL : s.candidate = some L)
    (address : U32) (result : fictionet_engine_dhcp.ProbeResult) :
    Client.probe inst cl einst s e address result = (do
      let b ← Client.within inst cl s
      if b then
        if L.configuration.address = address then
          let b1 ← Client.output_room inst cl s
          if b1 then
            let self1 ← match result with
              | .Clear => Client.bind inst cl s
              | .InUse => Client.decline inst cl einst s e
            let self2 ← Client.pump inst cl einst self1 e
            ok (Answer.Consumed, self2)
          else ok (Answer.Busy, s)
        else ok (Answer.Consumed, s)
      else ok (Answer.Refused, s)) := by
  have hs : ({ s with candidate := some L } : Client B OFFERS OUT) = s := by rw [← hL]
  unfold Client.probe
  simp [hL, hs]
  rfl

/-- `probe` on a state with no candidate lease. -/
theorem probe_none {s : Client B OFFERS OUT} (hL : s.candidate = none)
    (address : U32) (result : fictionet_engine_dhcp.ProbeResult) :
    Client.probe inst cl einst s e address result = (do
      let b ← Client.within inst cl s
      if b then ok (Answer.Consumed, s) else ok (Answer.Refused, s)) := by
  have hs : ({ s with candidate := none } : Client B OFFERS OUT) = s := by rw [← hL]
  unfold Client.probe
  simp [hL, hs]

/-- `probe` from a settled state with the invariant, two-sided: the
check's result for the candidate's address with room is the spec's
`clear` or `conflict` then the pump; for an address the state has no
candidate for, it is `staleProbe` with the state unchanged; for the
candidate's address without room it is `fullProbe` (`Busy`, the state
unchanged); `Refused`, the state unchanged, only past `LIMIT`. -/
theorem probe_spec (he : EntropyRel einst e r) (hf : Faithful cl msg)
    (hOUT : OUT.val + 6 ≤ Usize.max) {s : Client B OFFERS OUT} {a : DhcpEngineSpec.ClientState}
    (h : Related msg c s a) (hi : Inv msg c s a) (hset : Settled c a)
    (address : U32) (result : fictionet_engine_dhcp.ProbeResult) :
    ∃ ans s', Client.probe inst cl einst s e address result = ok (ans, s') ∧
      ((ans = .Consumed ∧ Checks a (w32 address) ∧ DhcpEngineSpec.ClientOutputRoom c a ∧
          ∃ a', DhcpEngineSpec.ClientTransition c r a (.probe (w32 address) (probeResult result))
            .consumed a' ∧ Related msg c s' a' ∧ Inv msg c s' a' ∧ Settled c a') ∨
        (ans = .Consumed ∧ s' = s ∧ ¬ Checks a (w32 address) ∧
          DhcpEngineSpec.ClientTransition c r a (.probe (w32 address) (probeResult result))
            .consumed a) ∨
        (ans = .Busy ∧ s' = s ∧ Checks a (w32 address) ∧ ¬ DhcpEngineSpec.ClientOutputRoom c a ∧
          DhcpEngineSpec.ClientTransition c r a (.probe (w32 address) (probeResult result))
            .blocked a) ∨
        (ans = .Refused ∧ s' = s ∧
          (limit < a.now ∨ limit < a.entropyIndex ∨ limit < a.tries))) := by
  have hv : a.now = s.now.val ∧ a.entropyIndex = s.entropy_index.val ∧ a.tries = s.tries.val := by
    obtain ⟨xs, -, rfl⟩ := h.queue; exact ⟨rfl, rfl, rfl⟩
  have hca : a.candidate = s.candidate.map fun l => ⟨lease msg c.fallback l⟩ := by
    obtain ⟨xs, -, rfl⟩ := h.queue; simp [view, h.fixed.fallback]
  by_cases hw : s.now.val ≤ limit ∧ s.entropy_index.val ≤ limit ∧ s.tries.val ≤ limit
  · obtain ⟨hn, hix, ht⟩ := hw
    have hb : Client.within inst cl s = ok true := by
      rw [within_spec]; simp [hn, hix, ht]
    cases hL : s.candidate with
    | none =>
      rw [probe_none hL, hb, bind_ok]
      simp only [↓reduceIte]
      have hc : ¬ Checks a (w32 address) := by
        rintro ⟨x, hx, -⟩; rw [hca, hL] at hx; cases hx
      refine ⟨.Consumed, s, rfl, Or.inr (Or.inl ⟨rfl, rfl, hc, ?_⟩)⟩
      exact .step (.staleProbe (hset.pump r) fun x hx => by rw [hca, hL] at hx; cases hx)
        (hset.pump r)
    | some L =>
      have hchk : Checks a (w32 address) ↔ L.configuration.address = address := by
        unfold Checks; rw [hca, hL]
        constructor
        · rintro ⟨x, hx, hxa⟩
          cases hx
          exact (w32_eq_iff _ _).mp (by rw [← lease_address msg c.fallback L]; exact hxa)
        · intro hx
          exact ⟨_, rfl, by rw [lease_address, hx]⟩
      rw [probe_some hL, hb, bind_ok]
      simp only [↓reduceIte]
      by_cases hadr : L.configuration.address = address
      · simp only [eq_true hadr, ↓reduceIte]
        have hc : Checks a (w32 address) := hchk.mpr hadr
        have hcand : a.candidate = some ⟨lease msg c.fallback L⟩ := by rw [hca, hL]; rfl
        have haddr : (lease msg c.fallback L).configuration.address = w32 address := by
          rw [lease_address, hadr]
        rw [output_room_spec h hOUT]
        simp only [bind_ok]
        by_cases hroom : DhcpEngineSpec.ClientOutputRoom c a
        · rw [decide_eq_true hroom]; simp only [↓reduceIte]
          have hn' : a.now ≤ limit := hv.1 ▸ hn
          have hix' : a.entropyIndex ≤ limit := hv.2.1 ▸ hix
          have ht' : a.tries ≤ limit := hv.2.2 ▸ ht
          cases result with
          | Clear =>
            obtain ⟨s1, hs1, h1, hfr⟩ := bind_spec (inst := inst) (cl := cl) hf h
              (by unfold DhcpEngineSpec.ClientOutputRoom at hroom; omega) hL
            have hop : DhcpEngineSpec.ClientOperation c r a (.probe (w32 address) .clear) .consumed
                (DhcpEngineSpec.bindClient c a (lease msg c.fallback L)) :=
              .clear (x := ⟨lease msg c.fallback L⟩) (hset.pump r) hcand haddr hroom
            obtain ⟨hi1, hb1⟩ := Inv.effects hi hn' hix' ht' (bind_effects c a _) hfr
              (DhcpEngineSpec.ClientOutputBound.operation_charge hop hi.charge)
              (candidatePhase_none rfl)
            obtain ⟨s2, hs2, a2, hp, h2, hi2⟩ := pump_spec (inst := inst) he hf hOUT h1 hi1 hb1
            exact ⟨.Consumed, s2, by simp [hs1, hs2], Or.inl ⟨rfl, hc, hroom, a2, .step hop hp,
              h2, hi2, settled_of_pump hp⟩⟩
          | InUse =>
            obtain ⟨s1, hs1, h1, hfr⟩ := decline_spec (inst := inst) (cl := cl) he h hi.within
              (by unfold DhcpEngineSpec.ClientOutputRoom at hroom; omega) hL
            have hop : DhcpEngineSpec.ClientOperation c r a (.probe (w32 address) .inUse) .consumed
                (DhcpEngineSpec.declineClient c r a (lease msg c.fallback L)) :=
              .conflict (x := ⟨lease msg c.fallback L⟩) (hset.pump r) hcand haddr hroom
            obtain ⟨hi1, hb1⟩ := Inv.effects hi hn' hix' ht' (decline_effects c r a _) hfr
              (DhcpEngineSpec.ClientOutputBound.operation_charge hop hi.charge)
              (candidatePhase_restart r _ _)
            obtain ⟨s2, hs2, a2, hp, h2, hi2⟩ := pump_spec (inst := inst) he hf hOUT h1 hi1 hb1
            exact ⟨.Consumed, s2, by simp [hs1, hs2], Or.inl ⟨rfl, hc, hroom, a2, .step hop hp,
              h2, hi2, settled_of_pump hp⟩⟩
        · rw [decide_eq_false hroom]; simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨.Busy, s, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hc, hroom,
            .step (.fullProbe (x := ⟨lease msg c.fallback L⟩) (hset.pump r) hcand haddr hroom)
              (hset.pump r)⟩))⟩
      · simp only [eq_false hadr, ↓reduceIte]
        have hc : ¬ Checks a (w32 address) := fun h => hadr (hchk.mp h)
        refine ⟨.Consumed, s, rfl, Or.inr (Or.inl ⟨rfl, rfl, hc, ?_⟩)⟩
        exact .step (.staleProbe (hset.pump r) fun x hx hxa => hc ⟨x, hx, hxa⟩) (hset.pump r)
  · have hf' : (decide (s.now.val ≤ limit) && decide (s.entropy_index.val ≤ limit) &&
        decide (s.tries.val ≤ limit)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      omega
    unfold Client.probe
    rw [within_spec]
    simp only [bind_ok, hf', Bool.false_eq_true, ↓reduceIte]
    refine ⟨.Refused, s, rfl, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ?_⟩))⟩
    rw [hv.1, hv.2.1, hv.2.2]
    omega

end Client

end DhcpClient

#print axioms DhcpClient.bind_spec
#print axioms DhcpClient.decline_spec
#print axioms DhcpClient.probe_spec
