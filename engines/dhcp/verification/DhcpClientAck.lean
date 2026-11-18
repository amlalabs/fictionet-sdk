import DhcpClientAnswer

/-! # Accepting an ACK

Step 2 of the receive path, the functions an accepted DHCPACK runs:

* `vendor_notices_spec`: `vendor_notices` appends `vendorNotices` (RFC 2132
  sections 8.4 and 9.13).
* `hold_candidate_spec`, `bind_ack_spec`: the two ends of `acceptAck`, the
  candidate that waits for its address check (RFC 2131 sections 3.1 and
  4.4.1) and the lease a renewal applies at once (section 4.4.5).
* `accept_ack_spec`: `accept_ack` is `acceptAck`.
* `inform_ack_spec`: `inform_ack` is `informAck` (section 4.4.3). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open TableProofs (ok_of_spec)

namespace DhcpClient

section Client

variable {B : Type} {OFFERS OUT : Usize} {inst : core.convert.AsRef B (Slice U8)}
  {cl : core.clone.Clone B} {bytes : B → Slice U8} {c : DhcpEngineSpec.ClientConfig}

/-- `vendor_notices`: the notice of `vendorNotices`, if any, is pushed.
Only the scratch buffer and the queue change. -/
theorem vendor_notices_spec (hb : AsBytes inst bytes) {s : Client B OFFERS OUT}
    {a : DhcpEngineSpec.ClientState} (h : Related (msgOf bytes) c s a) (m : Received B)
    (hd : Decoded bytes m) (hr : Reads s bytes m)
    (hroom : a.outputs.length < c.outputCapacity) :
    ∃ sc q, Client.vendor_notices inst cl s m = ok { s with scratch := sc, outputs := q } ∧
      sc.val.length = s.scratch.val.length ∧
      Related (msgOf bytes) c { s with scratch := sc, outputs := q }
        { a with outputs := a.outputs ++ DhcpEngineSpec.vendorNotices c (msgOf bytes m) } := by
  obtain ⟨xs, hq, rfl⟩ := h.queue
  have hfx := h.fixed
  have hlen : xs.length < OUT.val := by
    simpa [view, hfx.config.outputCapacity] using hroom
  have hvc := hfx.config.vendorClass
  unfold DhcpEngineSpec.vendorNotices
  rw [hvc]
  cases hv : s.config.vendor_class with
  | none =>
    refine ⟨s.scratch, s.outputs, by unfold Client.vendor_notices; simp [hv], rfl, ?_⟩
    simpa using h
  | some v =>
    obtain ⟨sc1, hp1, hl1⟩ := client_parameter_spec (cl := cl) hb s hfx.scratch m 43#u8 hr
    have hP : (msgOf bytes m).parameters.any (fun p => p.code == 43) =
        (DhcpEngineSpec.Interface.parametersOfWire (wireOf bytes m)).any
          (fun p => p.code == w8 43#u8) := by
      rw [msgOf_parameters hd]; rfl
    have hfx1 := hfx.withScratch sc1 hl1
    have hr1 := hr.scratch sc1 hl1
    obtain ⟨sc2, hv2, hl2⟩ := vendor_recognized_spec (cl := cl) hb { s with scratch := sc1 } hfx1
      m hd hr1
    have hvk : (((msgOf bytes m).vendorClass.orElse fun _ => (some v).map octs).any
        c.recognizedVendors.contains) = vendorKnown c (msgOf bytes m) := by
      unfold vendorKnown; rw [hvc, hv]
    -- The test the Rust makes, as one Bool.
    set P := (DhcpEngineSpec.Interface.parametersOfWire (wireOf bytes m)).any
      (fun p => p.code == w8 43#u8) with hPdef
    set V := vendorKnown c (msgOf bytes m) with hVdef
    have hok : ∃ sc, Client.vendor_notices inst cl s m =
        (if P && V then ok { s with scratch := sc }
         else Client.notice inst cl { s with scratch := sc } Notice.VendorUnavailable) ∧
        sc.val.length = s.scratch.val.length := by
      unfold Client.vendor_notices
      cases hPv : P
      · exact ⟨sc1, by simp [hv, hp1, hPv], hl1⟩
      · refine ⟨sc2, ?_, by rw [hl2, hl1]⟩
        cases hVv : V <;> simp [hv, hp1, hPv, hv2, hVv]
    obtain ⟨sc, hsc, hl⟩ := hok
    have hspec : (P && V) = ((msgOf bytes m).parameters.any (fun p => p.code == 43) &&
        (((msgOf bytes m).vendorClass.orElse fun _ => (some v).map octs).any
          c.recognizedVendors.contains)) := by rw [hP, hvk]
    cases hPV : (P && V)
    swap
    · refine ⟨sc, s.outputs, ?_, hl, ?_⟩
      · rw [hsc, hPV]
        rfl
      · refine ⟨hfx.withScratch sc hl, h.rows, xs, hq, ?_⟩
        rw [hspec] at hPV
        simp [view, offers]
        simpa using hPV
    · obtain ⟨q, hpush, hq'⟩ := push_spec (inst := inst) (cl := cl) { s with scratch := sc } xs hq
        hlen (Output.Notice Notice.VendorUnavailable)
      refine ⟨sc, q, ?_, hl, ?_⟩
      · rw [hsc, hPV]
        exact hpush
      · refine ⟨hfx.withScratch sc hl, h.rows, xs ++ [Output.Notice Notice.VendorUnavailable],
          hq', ?_⟩
        rw [hspec] at hPV
        simp [view, output, notice, offers]
        simpa using hPV

/-- `hold_candidate`: the lease becomes the candidate, no timer runs, and
its address goes to the check (`acceptAck`, REQUESTING or REBOOTING). -/
theorem hold_candidate_spec {msg : Received B → DhcpEngineSpec.Message} {s : Client B OFFERS OUT}
    {a : DhcpEngineSpec.ClientState} (h : Related msg c s a)
    (hroom : a.outputs.length < c.outputCapacity) (L : Lease B) :
    ∃ s', Client.hold_candidate inst cl s L = ok s' ∧
      Related msg c s' { a with
        candidate := some ⟨lease msg c.fallback L⟩
        nextAt := none
        outputs := a.outputs ++
          [.checkAddress (lease msg c.fallback L).configuration.address 0 c.hwAddr] } ∧
      Frame msg c s s' := by
  obtain ⟨xs, hq, rfl⟩ := h.queue
  have hlen : xs.length < OUT.val := by
    simpa [view, h.fixed.config.outputCapacity] using hroom
  obtain ⟨q, hpush, hq'⟩ := push_spec (inst := inst) (cl := cl)
    { s with next_at := none, candidate := some L } xs hq hlen
    (Output.CheckAddress L.configuration.address)
  refine ⟨{ s with next_at := none, candidate := some L, outputs := q },
    by unfold Client.hold_candidate; exact hpush, ⟨h.fixed, h.rows, _, hq', ?_⟩,
    Frame.of_eq rfl rfl (Or.inl rfl)⟩
  simp [view, offers, output, lease_address, h.fixed.fallback, h.fixed.config.hwAddr]

/-- `bind_ack`: BOUND on the lease at once, announced
(`acceptAck`, RENEWING or REBINDING). -/
theorem bind_ack_spec {msg : Received B → DhcpEngineSpec.Message} (hf : Faithful cl msg)
    {s : Client B OFFERS OUT} {a : DhcpEngineSpec.ClientState} (h : Related msg c s a)
    (hroom : a.outputs.length < c.outputCapacity) (L : Lease B) :
    ∃ s', Client.bind_ack inst cl s L = ok s' ∧
      Related msg c s' { a with
        phase := .bound
        lease := some (lease msg c.fallback L)
        candidate := none
        nextAt := none
        rebootRejected := false
        outputs := a.outputs ++ [.notice (.initialized (lease msg c.fallback L).configuration)] } ∧
      Frame msg c s s' := by
  obtain ⟨xs, hq, rfl⟩ := h.queue
  have hlen : xs.length < OUT.val := by
    simpa [view, h.fixed.config.outputCapacity] using hroom
  obtain ⟨x, hx, hxv⟩ := configuration_clone (msg := msg) hf c.fallback L.configuration
  obtain ⟨q, hpush, hq'⟩ := push_spec (inst := inst) (cl := cl)
    { s with next_at := none, phase := Phase.Bound, reboot_rejected := false, lease := some L,
             candidate := none } xs hq hlen (Output.Notice (Notice.Initialized x))
  let s' : Client B OFFERS OUT :=
    { s with
      next_at := none
      phase := Phase.Bound
      reboot_rejected := false
      lease := some L
      candidate := none
      outputs := q }
  refine ⟨s', ?_, ⟨h.fixed, h.rows, _, hq', ?_⟩, Frame.of_eq rfl rfl (Or.inl rfl)⟩
  · unfold Client.bind_ack Client.notice
    rw [hx, bind_ok]
    exact hpush
  · rw [h.fixed.fallback] at hxv
    simp [s', view, offers, output, notice, hxv, h.fixed.fallback, phase, lease]

/-- `awaits_check`: REQUESTING or REBOOTING. -/
theorem awaits_check_spec (s : Client B OFFERS OUT) :
    Client.awaits_check inst cl s =
      ok (phase s.phase == .requesting || phase s.phase == .rebooting) := by
  unfold Client.awaits_check
  cases s.phase <;> rfl

end Client

/-! ## The lease an ACK gives -/

/-- `fuzzLease` moves only T1 and T2. -/
theorem fuzzLease_with (m : DhcpEngineSpec.Message) (r : DhcpEngineSpec.Entropy) (i : Nat)
    (l : DhcpEngineSpec.Lease) (cfg : DhcpEngineSpec.Configuration) :
    DhcpEngineSpec.fuzzLease m r i { l with configuration := cfg } =
      { DhcpEngineSpec.fuzzLease m r i l with configuration := cfg } := by
  rcases l with ⟨cf, sv, og, t1, t2, ex⟩
  cases t1 <;> cases t2 <;> cases ex <;> rfl

theorem fuzzLease_origin (m : DhcpEngineSpec.Message) (r : DhcpEngineSpec.Entropy) (i : Nat)
    (l : DhcpEngineSpec.Lease) : (DhcpEngineSpec.fuzzLease m r i l).origin = l.origin := by
  rcases l with ⟨cf, sv, og, t1, t2, ex⟩
  cases t1 <;> cases t2 <;> cases ex <;> rfl

/-- The Rust lease built from a configuration, timers and an origin is
the spec lease with those parts. -/
theorem lease_parts {B : Type} (msg : Received B → DhcpEngineSpec.Message)
    (fb : List DhcpEngineSpec.Parameter) (k : Configuration B) (t : Times) (o : U64)
    (L0 : DhcpEngineSpec.Lease) (ht : timesOf t = leaseTimes L0) (ho : L0.origin = o.val) :
    lease msg fb ⟨k, t.server, o, t.t1, t.t2, t.expires⟩ =
      { L0 with configuration := configuration msg fb k } := by
  rcases L0 with ⟨cf, sv, og, t1, t2, ex⟩
  simp only [timesOf, leaseTimes, Prod.mk.injEq] at ht
  obtain ⟨h1, h2, h3, h4⟩ := ht
  simp only at ho
  simp [lease, h1, h2, h3, h4, ho]

theorem vendorNotices_length (c : DhcpEngineSpec.ClientConfig) (m : DhcpEngineSpec.Message) :
    (DhcpEngineSpec.vendorNotices c m).length ≤ 1 := by
  dsimp only [DhcpEngineSpec.vendorNotices]
  split <;> simp

section Client

variable {B : Type} {OFFERS OUT : Usize} {inst : core.convert.AsRef B (Slice U8)}
  {cl : core.clone.Clone B} {bytes : B → Slice U8} {c : DhcpEngineSpec.ClientConfig}
  {E : Type} {einst : Entropy E} {e : E} {r : DhcpEngineSpec.Entropy}

/-- `accept_ack` is `acceptAck` for the lease `l` the ACK gives: its
timers are `t` and its origin is the request's first send. An expired
lease stops the client; otherwise the lease, with the ACK's configuration
and fuzzed default timers, waits for its address check (REQUESTING,
REBOOTING) or is applied at once (RFC 2131 sections 3.1, 4.4.1, 4.4.5). -/
theorem accept_ack_spec (hb : AsBytes inst bytes) (hf : Faithful cl (msgOf bytes))
    (he : EntropyRel einst e r) {s : Client B OFFERS OUT} {a : DhcpEngineSpec.ClientState}
    (h : Related (msgOf bytes) c s a) (hw : Within a)
    (hroom : a.outputs.length + 2 ≤ c.outputCapacity)
    (m : Received B) (hd : Decoded bytes m) (hr : Reads s bytes m)
    (f : Facts) (hfa : FactsOf f (msgOf bytes m)) (t : Times) (l : DhcpEngineSpec.Lease)
    (ht : timesOf t = leaseTimes l) (ho : l.origin = s.request_at.val) :
    ∃ s', Client.accept_ack inst cl einst s e m f t = ok s' ∧
      Related (msgOf bytes) c s' (DhcpEngineSpec.acceptAck c r a (msgOf bytes m) l) ∧
      Frame (msgOf bytes) c s s' := by
  have hexp : t.expires.map (·.val) = l.expires := by
    simp only [timesOf, leaseTimes, Prod.mk.injEq] at ht
    exact ht.2.2.2
  obtain ⟨xs, hq, rfl⟩ := h.queue
  have hnow : (view (msgOf bytes) s xs).now = s.now.val := rfl
  unfold DhcpEngineSpec.acceptAck
  rw [hnow]
  cases hre : DhcpEngineSpec.reached s.now.val l.expires with
  | true =>
    have hb' : reached s.now t.expires = ok true := by rw [reached_spec, hexp, hre]
    simp only [↓reduceIte]
    cases hl : s.lease with
    | none =>
      have hs : ({ s with lease := none } : Client B OFFERS OUT) = s := by rw [← hl]
      have h' : Related (msgOf bytes) c { s with lease := none } (view (msgOf bytes) s xs) := by
        rw [hs]; exact h
      obtain ⟨s', hs', hr', -, hfr⟩ := restart_spec (inst := inst) (cl := cl) he h' hw 0#u64
        (by simp)
      have hvl : (view (msgOf bytes) s xs).lease = none := by simp [view, hl]
      refine ⟨s', ?_, by rw [hvl]; exact hr', hs ▸ hfr⟩
      unfold Client.accept_ack
      simp [hb', hl, hs']
    | some L =>
      have hs : ({ s with lease := some L } : Client B OFFERS OUT) = s := by rw [← hl]
      have h' : Related (msgOf bytes) c { s with lease := some L } (view (msgOf bytes) s xs) := by
        rw [hs]; exact h
      obtain ⟨s', hs', hr', hfr⟩ := expire_spec (inst := inst) (cl := cl) he h' hw (by omega)
        L.configuration.address
      have hvl : (view (msgOf bytes) s xs).lease =
          some (lease (msgOf bytes) (s.fallback.val.map parameter) L) := by simp [view, hl]
      refine ⟨s', ?_, ?_, hs ▸ hfr⟩
      · unfold Client.accept_ack
        simp [hb', hl, hs']
      · rw [hvl]
        dsimp only
        unfold DhcpEngineSpec.expireClient
        rw [lease_address]
        exact hr'
  | false =>
    have hb' : reached s.now t.expires = ok false := by rw [reached_spec, hexp, hre]
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨t', hfz, ht'⟩ := fuzz_spec (inst := inst) (cl := cl) he s f t (msgOf bytes m) hfa l ht
    obtain ⟨k, sc, hcf, hl1, hk⟩ := configure_spec hb hf s h.fixed m hd hr m.reading.header.yiaddr
    have hk' : configuration (msgOf bytes) c.fallback k = DhcpEngineSpec.configured c (msgOf bytes m) := by
      rw [hk, ← msgOf_yiaddr hd]
    have hidx := (within_view hw).2.1
    obtain ⟨i, hi, hiv⟩ := ok_of_spec (U64.add_spec (x := s.entropy_index) (y := 1#u64)
      (by unfold limit at hidx; scalar_tac))
    let s1 : Client B OFFERS OUT := { s with scratch := sc, entropy_index := i }
    have h1 : Related (msgOf bytes) c s1
        { view (msgOf bytes) s xs with
          entropyIndex := (view (msgOf bytes) s xs).entropyIndex + 1 } := by
      refine ⟨h.fixed.withScratch sc hl1, h.rows, xs, hq, ?_⟩
      simp [s1, view, offers, hiv]
    have hr1 : Reads s1 bytes m := ⟨hr.long, by simp only [s1, hl1]; exact hr.room, hr.index⟩
    have hvl := vendorNotices_length c (msgOf bytes m)
    obtain ⟨sc2, q, hvn, hl2, h2⟩ := vendor_notices_spec (cl := cl) hb h1 m hd hr1
      (by simp only [view, List.length_map] at hroom ⊢; omega)
    let Lr : Lease B := ⟨k, t'.server, s.request_at, t'.t1, t'.t2, t'.expires⟩
    have hLr : lease (msgOf bytes) c.fallback Lr =
        DhcpEngineSpec.fuzzLease (msgOf bytes m) r s.entropy_index.val
          { l with configuration := DhcpEngineSpec.configured c (msgOf bytes m) } := by
      rw [lease_parts _ _ k t' s.request_at _ ht' (by rw [fuzzLease_origin, ho]), hk']
      exact (fuzzLease_with _ _ _ _ _).symm
    have hroom2 : ((view (msgOf bytes) s xs).outputs ++
        DhcpEngineSpec.vendorNotices c (msgOf bytes m)).length < c.outputCapacity := by
      simp only [List.length_append]
      omega
    have hfr1 : Frame (msgOf bytes) c s { s1 with scratch := sc2, outputs := q } :=
      Frame.of_eq rfl rfl (Or.inl rfl)
    cases hph : (phase s.phase == .requesting || phase s.phase == .rebooting) with
    | true =>
      obtain ⟨s', hs', hr', hfr⟩ := hold_candidate_spec (inst := inst) (cl := cl) h2 hroom2 Lr
      refine ⟨s', ?_, ?_, hfr1.trans hfr⟩
      · unfold Client.accept_ack
        simp [hb', hfz, hcf, hi, awaits_check_spec]
        simp only [s1] at hvn
        have hph' : phase s.phase = .requesting ∨ phase s.phase = .rebooting := by
          simpa using hph
        simp [hvn, hph']
        exact hs'
      · rw [hLr] at hr'
        simpa [view, hph] using hr'
    | false =>
      obtain ⟨s', hs', hr', hfr⟩ := bind_ack_spec (inst := inst) (cl := cl) hf h2 hroom2 Lr
      refine ⟨s', ?_, ?_, hfr1.trans hfr⟩
      · unfold Client.accept_ack
        simp [hb', hfz, hcf, hi, awaits_check_spec]
        simp only [s1] at hvn
        have hph' : ¬ (phase s.phase = .requesting ∨ phase s.phase = .rebooting) := by
          simpa using hph
        simp [hvn, hph']
        exact hs'
      · rw [hLr] at hr'
        simpa [view, hph] using hr'

/-- `notice`: the notice is pushed. -/
theorem notice_spec {msg : Received B → DhcpEngineSpec.Message} {s : Client B OFFERS OUT}
    {a : DhcpEngineSpec.ClientState} (h : Related msg c s a)
    (hroom : a.outputs.length < c.outputCapacity) (n : Notice B) :
    ∃ q, Client.notice inst cl s n = ok { s with outputs := q } ∧
      Related msg c { s with outputs := q }
        { a with outputs := a.outputs ++ [.notice (notice msg c.fallback n)] } := by
  obtain ⟨xs, hq, rfl⟩ := h.queue
  have hlen : xs.length < OUT.val := by
    simpa [view, h.fixed.config.outputCapacity] using hroom
  obtain ⟨q, hpush, hq'⟩ := push_spec (inst := inst) (cl := cl) s xs hq hlen (Output.Notice n)
  refine ⟨q, by unfold Client.notice; exact hpush, ⟨h.fixed, h.rows, _, hq', ?_⟩⟩
  simp [view, offers, output, h.fixed.fallback]

/-- `inform_ack` is `informAck`: INFORMED, the vendor notice, and the
configuration of the ACK for the address the INFORM was for (RFC 2131
section 4.4.3). -/
theorem inform_ack_spec (hb : AsBytes inst bytes) (hf : Faithful cl (msgOf bytes))
    {s : Client B OFFERS OUT} {a : DhcpEngineSpec.ClientState}
    (h : Related (msgOf bytes) c s a) (hroom : a.outputs.length + 2 ≤ c.outputCapacity)
    (m : Received B) (hd : Decoded bytes m) (hr : Reads s bytes m) :
    ∃ s', Client.inform_ack inst cl s m = ok s' ∧
      Related (msgOf bytes) c s' (DhcpEngineSpec.informAck c a (msgOf bytes m)) ∧
      Frame (msgOf bytes) c s s' := by
  obtain ⟨xs, hq, rfl⟩ := h.queue
  have h0 : Related (msgOf bytes) c { s with next_at := none, phase := Phase.Informed }
      { view (msgOf bytes) s xs with phase := .informed, nextAt := none } :=
    ⟨h.fixed, h.rows, xs, hq, by simp [view, offers, phase]⟩
  have hvl := vendorNotices_length c (msgOf bytes m)
  obtain ⟨sc, q, hvn, hl, h1⟩ := vendor_notices_spec (cl := cl) hb h0 m hd ⟨hr.long, hr.room, hr.index⟩
    (by simp only [view, List.length_map] at hroom ⊢; omega)
  have hroom1 : ((view (msgOf bytes) s xs).outputs ++
      DhcpEngineSpec.vendorNotices c (msgOf bytes m)).length < c.outputCapacity := by
    simp only [List.length_append]
    omega
  have hfx1 := h.fixed.withScratch sc hl
  cases hia : s.inform_address with
  | none =>
    obtain ⟨k, sc', hcf, hl', hk⟩ := configure_spec hb hf
      { s with next_at := none, phase := Phase.Informed, scratch := sc, outputs := q,
               inform_address := none } hfx1 m hd ⟨hr.long, by simpa [hl] using hr.room, hr.index⟩
      0#u32
    have h2 : Related (msgOf bytes) c
        { s with next_at := none, phase := Phase.Informed, scratch := sc', outputs := q,
                 inform_address := none }
        { view (msgOf bytes) s xs with
          phase := .informed
          nextAt := none
          outputs := (view (msgOf bytes) s xs).outputs ++
            DhcpEngineSpec.vendorNotices c (msgOf bytes m) } := by
      obtain ⟨ys, hys, hv⟩ := h1.queue
      refine ⟨h.fixed.withScratch sc' (by rw [hl', hl]), h.rows, ys, hys, ?_⟩
      rw [hv]
      simp [view, offers, hia]
    obtain ⟨q', hn, h3⟩ := notice_spec (inst := inst) (cl := cl) h2 hroom1 (Notice.Initialized k)
    refine ⟨{ s with next_at := none, phase := Phase.Informed, scratch := sc', outputs := q',
                     inform_address := none }, ?_, ?_, Frame.of_eq rfl rfl (Or.inl rfl)⟩
    · unfold Client.inform_ack
      rw [hvn, bind_ok]
      simp [hia, hcf, hn]
    · have hview : (view (msgOf bytes) s xs).informAddress = none := by simp [view, hia]
      unfold DhcpEngineSpec.informAck
      rw [hview]
      simp only [notice, hk, w32_zero] at h3
      simpa [hview] using h3
  | some A =>
    obtain ⟨k, sc', hcf, hl', hk⟩ := configure_spec hb hf
      { s with next_at := none, phase := Phase.Informed, scratch := sc, outputs := q,
               inform_address := some A } hfx1 m hd
      ⟨hr.long, by simpa [hl] using hr.room, hr.index⟩ A
    have h2 : Related (msgOf bytes) c
        { s with next_at := none, phase := Phase.Informed, scratch := sc', outputs := q,
                 inform_address := some A }
        { view (msgOf bytes) s xs with
          phase := .informed
          nextAt := none
          outputs := (view (msgOf bytes) s xs).outputs ++
            DhcpEngineSpec.vendorNotices c (msgOf bytes m) } := by
      obtain ⟨ys, hys, hv⟩ := h1.queue
      refine ⟨h.fixed.withScratch sc' (by rw [hl', hl]), h.rows, ys, hys, ?_⟩
      rw [hv]
      simp [view, offers, hia]
    obtain ⟨q', hn, h3⟩ := notice_spec (inst := inst) (cl := cl) h2 hroom1 (Notice.Initialized k)
    refine ⟨{ s with next_at := none, phase := Phase.Informed, scratch := sc', outputs := q',
                     inform_address := some A }, ?_, ?_, Frame.of_eq rfl rfl (Or.inl rfl)⟩
    · unfold Client.inform_ack
      rw [hvn, bind_ok]
      simp [hia, hcf, hn]
    · have hview : (view (msgOf bytes) s xs).informAddress = some (w32 A) := by simp [view, hia]
      unfold DhcpEngineSpec.informAck
      rw [hview]
      simp only [notice, hk] at h3
      simpa [hview] using h3

end Client

end DhcpClient

#print axioms DhcpClient.vendor_notices_spec
#print axioms DhcpClient.accept_ack_spec
#print axioms DhcpClient.inform_ack_spec
