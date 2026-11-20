import DhcpClientChoose

/-! # The retry timer

`retry_spec`: the translated `retry` is `retryClient` (RFC 2131 sections
4.1, 4.4.4 and 4.4.5): the retransmission identifier by the configured
policy, one more try, then the phase's send again, timed by the backoff
or halfway to T2 or expiry. Stated for every state `Related` to a spec
state with room for one output and room in the counters for its draws,
with the chosen offer's fields agreeing with its message (`OfferFact`,
part of the client invariant). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open TableProofs (ok_of_spec)

namespace DhcpClient

/-- `retryClient` once the identifier, try count and request time are
updated (`n`): the send for the phase, and its timing. `same` says the
identifier is unchanged. -/
def retryTail (c : DhcpEngineSpec.ClientConfig) (r : DhcpEngineSpec.Entropy) (same : Bool)
    (n : DhcpEngineSpec.ClientState) : DhcpEngineSpec.ClientState :=
  match n.phase, n.chosen, n.remembered, n.lease, n.informAddress with
  | .selecting, _, _, _, _ =>
      let n := { n with
        discoverSecs := if same then n.discoverSecs else DhcpEngineSpec.elapsedSeconds n
        discoverDestination := 0xffffffff }
      DhcpEngineSpec.scheduleRetry c r (DhcpEngineSpec.emitClient c n .discover)
  | .requesting, some o, _, _, _ =>
      DhcpEngineSpec.scheduleRetry c r (DhcpEngineSpec.emitClient c n (.select o))
  | .rebooting, _, some l, _, _ =>
      DhcpEngineSpec.scheduleRetry c r (DhcpEngineSpec.emitClient c n
        (.reboot l.configuration.address))
  | .renewing, _, _, some l, _ =>
      DhcpEngineSpec.scheduleRenewal (DhcpEngineSpec.emitClient c n (.renew l)) l.t2
  | .rebinding, _, _, some l, _ =>
      DhcpEngineSpec.scheduleRenewal (DhcpEngineSpec.emitClient c n (.rebind l)) l.expires
  | .informing, _, _, _, some a =>
      DhcpEngineSpec.scheduleRetry c r (DhcpEngineSpec.emitClient c n (.inform a))
  | _, _, _, _, _ => { n with nextAt := none }

/-- A retransmission's identifier, by the configured policy. -/
def retryXid (c : DhcpEngineSpec.ClientConfig) (r : DhcpEngineSpec.Entropy)
    (s : DhcpEngineSpec.ClientState) : UInt32 :=
  match c.retransmissionIdentifiers with
  | .reuse => s.xid
  | .random => r s.entropyIndex
  | .sequential => s.xid + 1

/-- When a retransmission's request counts from: the first DHCPREQUEST in
REQUESTING and REBOOTING; in RENEWING and REBINDING, now when the
identifier changes. -/
def retryRequestAt (c : DhcpEngineSpec.ClientConfig) (r : DhcpEngineSpec.Entropy)
    (s : DhcpEngineSpec.ClientState) : Nat :=
  if (s.phase == .renewing || s.phase == .rebinding) && retryXid c r s != s.xid
  then s.now else s.requestAt

/-- The entropy draws a retransmission's identifier takes. -/
def retryUsed (c : DhcpEngineSpec.ClientConfig) : Nat :=
  if c.retransmissionIdentifiers == .random then 1 else 0

/-- The updates `retryClient` makes before its send. -/
def retryHead (c : DhcpEngineSpec.ClientConfig) (r : DhcpEngineSpec.Entropy)
    (s : DhcpEngineSpec.ClientState) : DhcpEngineSpec.ClientState :=
  { s with
    xid := retryXid c r s
    lastXid := some (retryXid c r s)
    tries := s.tries + 1
    knownTried := true
    requestAt := retryRequestAt c r s
    entropyIndex := s.entropyIndex + retryUsed c }

theorem retryClient_eq (c : DhcpEngineSpec.ClientConfig) (r : DhcpEngineSpec.Entropy)
    (s : DhcpEngineSpec.ClientState) :
    DhcpEngineSpec.retryClient c r s =
      retryTail c r ((retryHead c r s).xid == s.xid) (retryHead c r s) := by
  unfold DhcpEngineSpec.retryClient retryTail retryHead retryXid retryRequestAt retryUsed
  rfl

section Client

variable {B : Type} {OFFERS OUT : Usize} {inst : core.convert.AsRef B (Slice U8)}
  {cl : core.clone.Clone B} {msg : Received B → DhcpEngineSpec.Message}
  {c : DhcpEngineSpec.ClientConfig} {E : Type} {einst : Entropy E} {e : E}
  {r : DhcpEngineSpec.Entropy}

/-- The send of `retryClient`, by phase. -/
theorem retry_send_spec (he : EntropyRel einst e r) {s : Client B OFFERS OUT}
    {n : DhcpEngineSpec.ClientState} (h : Related msg c s n) (hw : Within n)
    (hroom : n.outputs.length < c.outputCapacity)
    (hch : ∀ o, s.chosen = some o → OfferFact msg c o) (old : U32) :
    ∃ s', Client.retry_send inst cl einst s e old = ok s' ∧
      Related msg c s' (retryTail c r (w32 s.xid == w32 old) n) ∧ Keeps s s' := by
  obtain ⟨xs, hq, rfl⟩ := h.queue
  unfold Client.retry_send
  cases hp : s.phase
  case Selecting =>
    obtain ⟨t, ht, htv⟩ := elapsed_spec (inst := inst) (cl := cl) s
    have hprep : ∃ s1, Client.prepare_discover inst cl s old = ok s1 ∧
        Related msg c s1 { view msg s xs with
          discoverSecs := if (w32 s.xid == w32 old) then (view msg s xs).discoverSecs
            else DhcpEngineSpec.elapsedSeconds (view msg s xs)
          discoverDestination := 0xffffffff } ∧ s1.phase = s.phase ∧ Keeps s s1 := by
      unfold Client.prepare_discover
      have hel : DhcpEngineSpec.elapsedSeconds (view msg s xs) = w16 t := by
        rw [elapsedSeconds_eq, htv]; rfl
      by_cases e : s.xid = old
      · have hb : (s.xid != old) = false := by rw [e]; exact bne_self_eq_false old
        have hw' : (w32 s.xid == w32 old) = true := by rw [e]; exact beq_self_eq_true _
        refine ⟨{ s with discover_destination := BROADCAST }, by simp only [hb]; rfl,
          ⟨h.fixed, h.rows, xs, hq, ?_⟩, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩
        simp only [hw', ↓reduceIte]
        simp only [view, w32_broadcast]
        rfl
      · have hne : w32 s.xid ≠ w32 old := fun h' => e ((w32_eq_iff _ _).mp h')
        have hb : (s.xid != old) = true := by simp [e]
        have hw' : (w32 s.xid == w32 old) = false := by simp [hne]
        refine ⟨{ s with discover_secs := t, discover_destination := BROADCAST },
          by simp only [hb, ↓reduceIte, ht, bind_ok], ⟨h.fixed, h.rows, xs, hq, ?_⟩, rfl,
          ⟨rfl, rfl, rfl, rfl⟩⟩
        simp only [hw', Bool.false_eq_true, ↓reduceIte, hel]
        simp only [view, w32_broadcast]
        rfl
    obtain ⟨s1, hs1, h1, hp1, ks1⟩ := hprep
    obtain ⟨s2, hs2, h2, ks2⟩ := emit_spec (inst := inst) (cl := cl) h1 hroom
      (k := Kind.Discover) (ks := .discover) trivial
    obtain ⟨s3, hs3, h3, -, ks3⟩ := schedule_retry_spec (inst := inst) (cl := cl) he h2 hw
    refine ⟨s3, ?_, ?_, ks1.trans (ks2.trans ks3)⟩
    · simp only [hs1, bind_ok, Client.resend, hp1, hp, hs2, hs3]
    · simpa [retryTail, view, hp, phase] using h3
  case Requesting =>
    cases hc : s.chosen with
    | some o =>
      have hf := hch o hc
      have hk : KindRel (Kind.Select o.message.reading.header.xid o.server
          o.message.reading.header.yiaddr) (.select (msg o.message)) :=
        ⟨hf.xid, hf.server, hf.yiaddr⟩
      obtain ⟨s2, hs2, h2, ks2⟩ := emit_spec (inst := inst) (cl := cl) h hroom hk
      obtain ⟨s3, hs3, h3, -, ks3⟩ := schedule_retry_spec (inst := inst) (cl := cl) he h2 hw
      refine ⟨s3, ?_, by simpa [retryTail, view, hp, hc, phase] using h3, ks2.trans ks3⟩
      simp only [bind_ok, Client.resend, hp, hc, hs2, hs3]
    | none =>
      refine ⟨{ s with next_at := none }, ?_, ⟨h.fixed, h.rows, xs, hq, ?_⟩, ⟨rfl, rfl, rfl, rfl⟩⟩
      · simp only [bind_ok, Client.resend, hp, hc]
      · simp [retryTail, view, hp, hc, phase, offers]
  case Rebooting =>
    cases hc : s.remembered with
    | some L =>
      obtain ⟨s2, hs2, h2, ks2⟩ := emit_spec (inst := inst) (cl := cl) h hroom
        (k := Kind.Reboot L.configuration.address)
        (ks := .reboot (lease msg (s.fallback.val.map parameter) L).configuration.address)
        (lease_address msg _ L)
      obtain ⟨s3, hs3, h3, -, ks3⟩ := schedule_retry_spec (inst := inst) (cl := cl) he h2 hw
      refine ⟨s3, ?_, by simpa [retryTail, view, hp, hc, phase] using h3, ks2.trans ks3⟩
      simp only [bind_ok, Client.resend, hp, hc, hs2, hs3]
    | none =>
      refine ⟨{ s with next_at := none }, ?_, ⟨h.fixed, h.rows, xs, hq, ?_⟩, ⟨rfl, rfl, rfl, rfl⟩⟩
      · simp only [bind_ok, Client.resend, hp, hc]
      · simp [retryTail, view, hp, hc, phase, offers]
  case Renewing =>
    cases hc : s.lease with
    | some L =>
      obtain ⟨s2, hs2, h2, ks2⟩ := emit_spec (inst := inst) (cl := cl) h hroom
        (k := Kind.Renew L.configuration.address L.server)
        (ks := .renew (lease msg (s.fallback.val.map parameter) L))
        ⟨lease_address msg _ L, rfl⟩
      obtain ⟨s3, hs3, h3, -, ks3⟩ := schedule_renewal_spec (inst := inst) (cl := cl) h2 hw L.t2
      refine ⟨s3, ?_, by simpa [retryTail, view, hp, hc, phase, lease] using h3, ks2.trans ks3⟩
      simp only [bind_ok, Client.resend, hp, hc, hs2, hs3]
    | none =>
      refine ⟨{ s with next_at := none }, ?_, ⟨h.fixed, h.rows, xs, hq, ?_⟩, ⟨rfl, rfl, rfl, rfl⟩⟩
      · simp only [bind_ok, Client.resend, hp, hc]
      · simp [retryTail, view, hp, hc, phase, offers]
  case Rebinding =>
    cases hc : s.lease with
    | some L =>
      obtain ⟨s2, hs2, h2, ks2⟩ := emit_spec (inst := inst) (cl := cl) h hroom
        (k := Kind.Rebind L.configuration.address)
        (ks := .rebind (lease msg (s.fallback.val.map parameter) L))
        (lease_address msg _ L)
      obtain ⟨s3, hs3, h3, -, ks3⟩ := schedule_renewal_spec (inst := inst) (cl := cl) h2 hw L.expires
      refine ⟨s3, ?_, by simpa [retryTail, view, hp, hc, phase, lease] using h3, ks2.trans ks3⟩
      simp only [bind_ok, Client.resend, hp, hc, hs2, hs3]
    | none =>
      refine ⟨{ s with next_at := none }, ?_, ⟨h.fixed, h.rows, xs, hq, ?_⟩, ⟨rfl, rfl, rfl, rfl⟩⟩
      · simp only [bind_ok, Client.resend, hp, hc]
      · simp [retryTail, view, hp, hc, phase, offers]
  case Informing =>
    cases hc : s.inform_address with
    | some A =>
      obtain ⟨s2, hs2, h2, ks2⟩ := emit_spec (inst := inst) (cl := cl) h hroom
        (k := Kind.Inform A) (ks := .inform (w32 A)) rfl
      obtain ⟨s3, hs3, h3, -, ks3⟩ := schedule_retry_spec (inst := inst) (cl := cl) he h2 hw
      refine ⟨s3, ?_, by simpa [retryTail, view, hp, hc, phase] using h3, ks2.trans ks3⟩
      simp only [bind_ok, Client.resend, hp, hc, hs2, hs3]
    | none =>
      refine ⟨{ s with next_at := none }, ?_, ⟨h.fixed, h.rows, xs, hq, ?_⟩, ⟨rfl, rfl, rfl, rfl⟩⟩
      · simp only [bind_ok, Client.resend, hp, hc]
      · simp [retryTail, view, hp, hc, phase, offers]
  all_goals
    refine ⟨{ s with next_at := none }, ?_, ⟨h.fixed, h.rows, xs, hq, ?_⟩, ⟨rfl, rfl, rfl, rfl⟩⟩
    · simp only [bind_ok, Client.resend, hp]
    · simp [retryTail, view, hp, phase, offers]

/-- `retryClient`. -/
theorem retry_spec (he : EntropyRel einst e r) {s : Client B OFFERS OUT}
    {a : DhcpEngineSpec.ClientState} (h : Related msg c s a) (hw : Within a)
    (hidx : a.entropyIndex + 2 ≤ 2 * limit) (htries : a.tries + 1 ≤ 2 * limit)
    (hroom : a.outputs.length < c.outputCapacity)
    (hch : ∀ o, s.chosen = some o → OfferFact msg c o) :
    ∃ s', Client.retry inst cl einst s e = ok s' ∧
      Related msg c s' (DhcpEngineSpec.retryClient c r a) ∧ Keeps s s' := by
  obtain ⟨xs, hq, rfl⟩ := h.queue
  rw [retryClient_eq]
  obtain ⟨hnow, hidx0, htr0⟩ := within_view hw
  have hpol := h.fixed.config.retransmissionIdentifiers
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (U64.add_spec (x := s.tries) (y := 1#u64)
    (by unfold limit at htr0; scalar_tac))
  obtain ⟨wx, hx, hxv⟩ := he.word s.entropy_index
  -- The identifier, its draws and the request time, by policy.
  obtain ⟨xid, hrx, hxid⟩ : ∃ xid, Client.retransmission_xid inst cl einst s e = ok xid ∧
      w32 xid = retryXid c r (view msg s xs) := by
    unfold Client.retransmission_xid retryXid
    cases hp : s.config.retransmission_identifiers <;> rw [hp] at hpol
    · exact ⟨wx, by simp [hx], by simp [hpol, policy, hxv, view]⟩
    · exact ⟨core.num.U32.wrapping_add s.xid 1#u32, by simp,
        by simp [hpol, policy, view, w32_succ]⟩
    · exact ⟨s.xid, rfl, by simp [hpol, policy, view]⟩
  obtain ⟨used, hru, huv⟩ : ∃ used, Client.retransmission_draws inst cl s = ok used ∧
      used.val = retryUsed c := by
    unfold Client.retransmission_draws retryUsed
    cases hp : s.config.retransmission_identifiers <;> rw [hp] at hpol <;>
      exact ⟨_, rfl, by simp [hpol, policy]⟩
  have hne : (xid != s.xid) = (retryXid c r (view msg s xs) != (view msg s xs).xid) := by
    rw [← hxid, Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne, ne_eq, ne_eq]
    exact not_congr (w32_eq_iff xid s.xid).symm
  obtain ⟨ra, hra, hrav⟩ : ∃ ra, Client.retry_request_at inst cl
      { s with xid := xid, last_xid := some xid, tries := i, known_tried := true } s.xid =
        ok ra ∧
      ra.val = retryRequestAt c r (view msg s xs) := by
    unfold Client.retry_request_at Client.renewal_origin retryRequestAt
    rw [← hne]
    cases hp : s.phase <;> simp only [view, phase, hp] <;>
      first
      | exact ⟨_, rfl, by simp⟩
      | (by_cases hx : xid = s.xid
         · exact ⟨s.request_at, by simp [hx], by simp [hx]⟩
         · exact ⟨s.now, by simp [hx], by simp [hx]⟩)
  have hu1 : retryUsed c ≤ 1 := by unfold retryUsed; split <;> omega
  obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (U64.add_spec (x := s.entropy_index) (y := used)
    (by unfold limit at hidx0; scalar_tac))
  have h1 : Related msg c
      { s with
        xid := xid
        last_xid := some xid
        entropy_index := i2
        tries := i
        request_at := ra
        known_tried := true }
      (retryHead c r (view msg s xs)) := by
    refine ⟨h.fixed, h.rows, xs, hq, ?_⟩
    simp only [retryHead]
    rw [← hxid, ← hrav]
    simp only [view, hiv, hi2v, huv, Option.map_some]
    rfl
  have hw1 : Within (retryHead c r (view msg s xs)) := by
    refine ⟨hnow, ?_, ?_⟩
    · simp only [retryHead]; simp only [view] at hidx ⊢; omega
    · simp only [retryHead]; simp only [view] at htries ⊢; omega
  obtain ⟨s', hs', h', ks'⟩ := retry_send_spec (inst := inst) (cl := cl) he h1 hw1 hroom hch s.xid
  refine ⟨s', ?_, ?_, ⟨ks'.chosen, ks'.offers, ks'.count, ks'.ahead⟩⟩
  · unfold Client.retry
    simp only [hrx, hru, bind_ok, hi, hra, hi2]
    exact hs'
  · have hx1 : ((retryHead c r (view msg s xs)).xid == (view msg s xs).xid) =
        (w32 xid == w32 s.xid) := by
      simp only [retryHead, hxid]; rfl
    rw [hx1]
    exact h'

end Client

end DhcpClient

#print axioms DhcpClient.retry_send_spec
#print axioms DhcpClient.retry_spec
