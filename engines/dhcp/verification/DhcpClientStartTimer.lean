import DhcpClientTimers

/-! # The start timer

`start_spec`: the translated `start` is `startClient` (RFC 2131 sections
4.4.1 and 4.4.2): a new transaction from an empty offer table, then a
DHCPREQUEST for the remembered address from INIT-REBOOT, else a
DHCPDISCOVER to the known server or the limited broadcast, then the first
retry. Stated for every state `Related` to a spec state with room for one
output and room in the counters for its two draws. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open TableProofs (ok_of_spec)

namespace DhcpClient

section Client

variable {B : Type} {OFFERS OUT : Usize} {inst : core.convert.AsRef B (Slice U8)}
  {cl : core.clone.Clone B} {msg : Received B → DhcpEngineSpec.Message}
  {c : DhcpEngineSpec.ClientConfig} {E : Type} {einst : Entropy E} {e : E}
  {r : DhcpEngineSpec.Entropy}

/-- A state whose offer table is empty: none counted, every row empty. -/
theorem empty_rows (s : Client B OFFERS OUT) (a : Array (Option (Offer B)) OFFERS)
    (hnone : ∀ j (hj : j < OFFERS.val), a.val[j]'(by simp [a.property, hj]) = none) :
    OfferRows { s with offers := a, offer_count := 0#usize } :=
  ⟨by simp, fun k hk => ⟨fun h => by simp at h, fun _ => hnone k hk⟩⟩

/-- The state `start` begins its transaction from: started now, no offers,
no choice pending. -/
def startFrom (s : Client B OFFERS OUT) (ar : Array (Option (Offer B)) OFFERS) :
    Client B OFFERS OUT :=
  { s with
    started_at := s.now
    offers := ar
    offer_count := 0#usize
    choose_at := none }

/-- `startClient` once the transaction is new: the send for the phase and
remembered lease, then the first retry. -/
def startSend (c : DhcpEngineSpec.ClientConfig) (r : DhcpEngineSpec.Entropy)
    (s n : DhcpEngineSpec.ClientState) : DhcpEngineSpec.ClientState :=
  match s.phase, s.remembered with
  | .initReboot, some l =>
      DhcpEngineSpec.scheduleRetry c r
        (DhcpEngineSpec.emitClient c { n with phase := .rebooting } (.reboot l.configuration.address))
  | _, _ =>
      DhcpEngineSpec.scheduleRetry c r (DhcpEngineSpec.emitClient c
        { n with
          phase := .selecting
          remembered := none
          discoverSecs := 0
          discoverDestination := c.knownServer.getD 0xffffffff } .discover)

theorem startClient_eq (c : DhcpEngineSpec.ClientConfig) (r : DhcpEngineSpec.Entropy)
    (s : DhcpEngineSpec.ClientState) :
    DhcpEngineSpec.startClient c r s = startSend c r s (DhcpEngineSpec.newTransaction c r
      { s with startedAt := s.now, offers := [], chooseAt := none }) := by
  unfold DhcpEngineSpec.startClient startSend
  rfl

/-- The address a start from INIT-REBOOT asks for again. -/
def rebootAddress (s : Client B OFFERS OUT) : Option U32 :=
  match s.phase, s.remembered with
  | .InitReboot, some l => some l.configuration.address
  | _, _ => none

theorem reboot_address_spec (s : Client B OFFERS OUT) :
    Client.reboot_address inst cl s = ok (rebootAddress s) := by
  unfold Client.reboot_address rebootAddress
  cases s.phase <;> cases s.remembered <;> rfl

theorem known_or_broadcast_spec (s : Client B OFFERS OUT) :
    Client.known_or_broadcast inst cl s = ok (s.config.known_server.getD BROADCAST) := by
  unfold Client.known_or_broadcast
  cases s.config.known_server <;> rfl

/-- The DHCPDISCOVER branch of `startClient`: SELECTING, no remembered
lease, the send to the known server or the limited broadcast (RFC 2131
section 4.4.1), then the first retry. -/
theorem discover_spec (he : EntropyRel einst e r) {s2 : Client B OFFERS OUT}
    {n : DhcpEngineSpec.ClientState} (h2 : Related msg c s2 n) (hw2 : Within n)
    (hroom2 : n.outputs.length < c.outputCapacity) :
    ∃ s', (do
      let d ← Client.known_or_broadcast inst cl
        { s2 with phase := Phase.Selecting, discover_secs := 0#u16, remembered := none }
      let self3 ← Client.emit inst cl
        { s2 with
          phase := Phase.Selecting
          discover_secs := 0#u16
          discover_destination := d
          remembered := none } Kind.Discover
      Client.schedule_retry inst cl einst self3 e) = ok s' ∧
      Related msg c s' (DhcpEngineSpec.scheduleRetry c r (DhcpEngineSpec.emitClient c
        { n with
          phase := .selecting
          remembered := none
          discoverSecs := 0
          discoverDestination := c.knownServer.getD 0xffffffff } .discover)) ∧
      Keeps s2 s' := by
  obtain ⟨xs, hq, rfl⟩ := h2.queue
  have hks := h2.fixed.config.knownServer
  have hd : w32 (s2.config.known_server.getD BROADCAST) = c.knownServer.getD 0xffffffff := by
    rw [hks]
    cases s2.config.known_server with
    | none => exact w32_broadcast
    | some k => rfl
  have h3 : Related msg c
      { s2 with
        phase := Phase.Selecting
        discover_secs := 0#u16
        discover_destination := s2.config.known_server.getD BROADCAST
        remembered := none }
      { view msg s2 xs with
        phase := .selecting
        remembered := none
        discoverSecs := 0
        discoverDestination := c.knownServer.getD 0xffffffff } := by
    refine ⟨h2.fixed, h2.rows, xs, hq, ?_⟩
    simp only [view, hd, phase, Option.map_none]
    rfl
  obtain ⟨s4, hs4, h4, ks4⟩ := emit_spec (inst := inst) (cl := cl) h3 hroom2
    (k := Kind.Discover) (ks := .discover) trivial
  obtain ⟨s5, hs5, h5, -, ks5⟩ := schedule_retry_spec (inst := inst) (cl := cl) he h4 hw2
  exact ⟨s5, by simp only [known_or_broadcast_spec, bind_ok, hs4, hs5], h5,
    ⟨(ks4.trans ks5).chosen, (ks4.trans ks5).offers, (ks4.trans ks5).count,
      (ks4.trans ks5).ahead⟩⟩

/-- `startClient`. -/
theorem start_spec (he : EntropyRel einst e r) {s : Client B OFFERS OUT}
    {a : DhcpEngineSpec.ClientState} (h : Related msg c s a) (hw : Within a)
    (hidx : a.entropyIndex + 2 ≤ 2 * limit)
    (hroom : a.outputs.length < c.outputCapacity) :
    ∃ s', Client.start inst cl einst s e = ok s' ∧
      Related msg c s' (DhcpEngineSpec.startClient c r a) ∧ s'.chosen = s.chosen ∧
      Frame msg c s s' := by
  obtain ⟨xs, hq, rfl⟩ := h.queue
  obtain ⟨ar, hclear, hnone⟩ := clear_offers_spec (inst := inst) (cl := cl)
    { s with started_at := s.now }
  have h1 : Related msg c (startFrom s ar)
      { view msg s xs with startedAt := (view msg s xs).now, offers := [], chooseAt := none } := by
    refine ⟨h.fixed, empty_rows s ar hnone, xs, hq, ?_⟩
    simp [startFrom, view, offers]
  obtain ⟨s2, hs2, h2, x, lx, i, ra, hs2v⟩ :=
    new_transaction_spec (inst := inst) (cl := cl) he h1 hw
  have hw2 : Within (DhcpEngineSpec.newTransaction c r
      { view msg s xs with startedAt := (view msg s xs).now, offers := [], chooseAt := none }) := by
    obtain ⟨hn, -, -⟩ := hw
    refine ⟨hn, ?_, ?_⟩
    · simp only [DhcpEngineSpec.newTransaction]; omega
    · simp [DhcpEngineSpec.newTransaction, limit]
  rw [startClient_eq]
  generalize hn : DhcpEngineSpec.newTransaction c r
      { view msg s xs with startedAt := (view msg s xs).now, offers := [], chooseAt := none } = n
  rw [hn] at h2 hw2
  have hroom2 : n.outputs.length < c.outputCapacity := by
    rw [← hn]; exact hroom
  obtain ⟨xs2, hq2, rfl⟩ := h2.queue
  have hph : s2.phase = s.phase := by rw [hs2v]; rfl
  have hrem : s2.remembered = s.remembered := by rw [hs2v]; rfl
  have hfb : s2.config.fallback = s.config.fallback := by rw [hs2v]; rfl
  have hch : s2.chosen = s.chosen := by rw [hs2v]; rfl
  have hf2 : Frame msg c s s2 := by
    refine Frame.of_empty (by rw [hs2v]; rfl) ?_ (Or.inl hch)
    intro j hj
    have : s2.offers = ar := by rw [hs2v]; rfl
    simp only [this]
    exact hnone j hj
  have hfin : ∀ s5 : Client B OFFERS OUT, Keeps s2 s5 →
      s5.chosen = s.chosen ∧ Frame msg c s s5 := fun s5 k =>
    ⟨k.chosen.trans hch, hf2.trans k.frame⟩
  have hstart : Client.start inst cl einst s e = (do
      let self3 ← match rebootAddress s2 with
        | none => do
          let d ← Client.known_or_broadcast inst cl
            { s2 with phase := Phase.Selecting, discover_secs := 0#u16, remembered := none }
          Client.emit inst cl
            { s2 with
              phase := Phase.Selecting
              discover_secs := 0#u16
              discover_destination := d
              remembered := none } Kind.Discover
        | some address =>
          Client.emit inst cl { s2 with phase := Phase.Rebooting, remembered := s2.remembered }
            (Kind.Reboot address)
      Client.schedule_retry inst cl einst self3 e) := by
    unfold Client.start
    simp only [hclear, bind_ok]
    have : ({ { s with started_at := s.now } with
        offers := ar
        offer_count := 0#usize
        choose_at := none } : Client B OFFERS OUT) = startFrom s ar := rfl
    rw [this, hs2]
    simp only [bind_ok, reboot_address_spec]
    rfl
  rw [hstart]
  have vp : (view msg s xs).phase = phase s.phase := rfl
  have vr : (view msg s xs).remembered =
      s.remembered.map (lease msg (s.config.fallback.val.map parameter)) := rfl
  have hra : rebootAddress s2 = rebootAddress s := by
    simp only [rebootAddress, hph, hrem]
  rw [hra]
  simp only [startSend, vp, vr]
  cases hp : s.phase
  case InitReboot =>
    cases hr : s.remembered with
    | some L =>
      have h3 : Related msg c { s2 with phase := Phase.Rebooting, remembered := s2.remembered }
          { view msg s2 xs2 with phase := .rebooting } :=
        ⟨h2.fixed, h2.rows, xs2, hq2, rfl⟩
      obtain ⟨s4, hs4, h4, ks4⟩ := emit_spec (inst := inst) (cl := cl) h3 hroom2
        (k := Kind.Reboot L.configuration.address)
        (ks := .reboot (lease msg (s.config.fallback.val.map parameter) L).configuration.address)
        (lease_address msg _ L)
      obtain ⟨s5, hs5, h5, -, ks5⟩ := schedule_retry_spec (inst := inst) (cl := cl) he h4 hw2
      refine ⟨s5, ?_, by simpa [phase] using h5,
        hfin s5 ⟨(ks4.trans ks5).chosen, (ks4.trans ks5).offers, (ks4.trans ks5).count,
          (ks4.trans ks5).ahead⟩⟩
      simp only [rebootAddress, hp, hr, bind_ok, hs4, hs5]
    | none =>
      obtain ⟨s5, hs5, h5, hc5⟩ := discover_spec (inst := inst) (cl := cl) he h2 hw2 hroom2
      refine ⟨s5, ?_, by simpa [phase] using h5, hfin s5 hc5⟩
      simp only [rebootAddress, hp, hr, bind_ok, known_or_broadcast_spec] at hs5 ⊢
      exact hs5
  all_goals
    obtain ⟨s5, hs5, h5, hc5⟩ := discover_spec (inst := inst) (cl := cl) he h2 hw2 hroom2
    refine ⟨s5, ?_, by simpa [phase] using h5, hfin s5 hc5⟩
    simp only [rebootAddress, hp, bind_ok, known_or_broadcast_spec] at hs5 ⊢
    exact hs5

end Client

end DhcpClient

#print axioms DhcpClient.start_spec
