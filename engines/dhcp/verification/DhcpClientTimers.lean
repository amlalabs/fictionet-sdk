import DhcpClientSend

/-! # The ordinary timers

`begin_renewal_spec`: the translated `begin_renewal` is `beginRenewal`
(RFC 2131 section 4.4.5: the T1 renewal and the T2 rebinding). Each is
stated for every state `Related` to a spec state with room for one more
output, and with room in the counters for the draws the step makes. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open TableProofs (ok_of_spec)

namespace DhcpClient

/-- Whether the phase is RENEWING. -/
def renewingP : fictionet_engine_dhcp.Phase → Bool
  | .Renewing => true
  | _ => false

theorem phase_renewing (p : fictionet_engine_dhcp.Phase) :
    (phase p == .renewing) = renewingP p := by
  cases p <;> rfl

section Client

variable {B : Type} {OFFERS OUT : Usize} {inst : core.convert.AsRef B (Slice U8)}
  {cl : core.clone.Clone B} {msg : Received B → DhcpEngineSpec.Message}
  {c : DhcpEngineSpec.ClientConfig} {E : Type} {einst : Entropy E} {e : E}
  {r : DhcpEngineSpec.Entropy}

/-- The state a renewal's transaction starts from: its phase, and its
start (rebinding continues a renewal's start, RFC 2131 Table 1). -/
def renewalStart (s : Client B OFFERS OUT) (rebinding : Bool) : Client B OFFERS OUT :=
  { s with
    phase := if rebinding then Phase.Rebinding else Phase.Renewing
    started_at := if rebinding && renewingP s.phase then s.started_at else s.now }

/-- `begin_renewal` once the lease is read: a new transaction from the
renewal's phase and start, the send, and the retry halfway to the target. -/
theorem begin_renewal_eq {s : Client B OFFERS OUT} {L : Lease B} (hL : s.lease = some L)
    (rebinding : Bool) :
    Client.begin_renewal inst cl einst s e rebinding = (do
      let self1 ← Client.new_transaction inst cl einst (renewalStart s rebinding) e
      if rebinding then
        let self2 ← Client.emit inst cl self1 (Kind.Rebind L.configuration.address)
        Client.schedule_renewal inst cl self2 L.expires
      else
        let self2 ← Client.emit inst cl self1 (Kind.Renew L.configuration.address L.server)
        Client.schedule_renewal inst cl self2 L.t2) := by
  have hs : ∀ p t, ({ s with phase := p, started_at := t, lease := some L } :
      Client B OFFERS OUT) = { s with phase := p, started_at := t } := by
    intro p t
    rw [← hL]
  unfold Client.begin_renewal
  simp only [hL, bind_ok]
  cases hp : s.phase <;> cases rebinding <;> simp [hs, renewingP, renewalStart, hp]

/-- `beginRenewal`: renewing at T1, rebinding at T2. -/
theorem begin_renewal_spec (he : EntropyRel einst e r) {s : Client B OFFERS OUT}
    {a : DhcpEngineSpec.ClientState} (h : Related msg c s a) (hw : Within a)
    (hidx : a.entropyIndex + 1 ≤ 2 * limit)
    (hroom : a.outputs.length < c.outputCapacity) {L : Lease B} (hL : s.lease = some L)
    (rebinding : Bool) :
    ∃ s', Client.begin_renewal inst cl einst s e rebinding = ok s' ∧
      Related msg c s' (DhcpEngineSpec.beginRenewal c r a
        (lease msg (s.config.fallback.val.map parameter) L) rebinding) ∧ Keeps s s' := by
  obtain ⟨xs, hq, rfl⟩ := h.queue
  rw [begin_renewal_eq hL]
  let a0 : DhcpEngineSpec.ClientState :=
    { view msg s xs with
      phase := if rebinding then .rebinding else .renewing
      startedAt := if rebinding && (view msg s xs).phase == .renewing then
        (view msg s xs).startedAt else (view msg s xs).now }
  have h0 : Related msg c (renewalStart s rebinding) a0 := by
    refine ⟨h.fixed, h.rows, xs, hq, ?_⟩
    have hph : ((view msg s xs).phase == .renewing) = renewingP s.phase := phase_renewing _
    simp only [a0, renewalStart, hph]
    cases rebinding <;> cases renewingP s.phase <;> rfl
  obtain ⟨s1, hs1, h1, ho1⟩ := new_transaction_spec (inst := inst) (cl := cl) he h0 hw
  have hw1 : Within (DhcpEngineSpec.newTransaction c r a0) := by
    obtain ⟨hn, -, -⟩ := hw
    refine ⟨hn, hidx, ?_⟩
    simp [DhcpEngineSpec.newTransaction, limit]
  have hroom1 : (DhcpEngineSpec.newTransaction c r a0).outputs.length < c.outputCapacity :=
    hroom
  have hl := lease_address msg (s.config.fallback.val.map parameter) L
  cases rebinding with
  | true =>
    obtain ⟨s2, hs2, h2, ks2⟩ := emit_spec (inst := inst) (cl := cl) h1 hroom1
      (k := Kind.Rebind L.configuration.address)
      (ks := .rebind (lease msg (s.config.fallback.val.map parameter) L)) hl
    have hw2 : Within (DhcpEngineSpec.emitClient c (DhcpEngineSpec.newTransaction c r a0)
        (.rebind (lease msg (s.config.fallback.val.map parameter) L))) := hw1
    obtain ⟨s3, hs3, h3, -, ks3⟩ := schedule_renewal_spec (inst := inst) (cl := cl) h2 hw2 L.expires
    refine ⟨s3, by simp only [hs1, hs2, hs3, bind_ok, ↓reduceIte], h3, ?_⟩
    exact ((⟨rfl, rfl, rfl, rfl⟩ : Keeps s (renewalStart s _)).trans ho1.keeps).trans (ks2.trans ks3)
  | false =>
    obtain ⟨s2, hs2, h2, ks2⟩ := emit_spec (inst := inst) (cl := cl) h1 hroom1
      (k := Kind.Renew L.configuration.address L.server)
      (ks := .renew (lease msg (s.config.fallback.val.map parameter) L)) ⟨hl, rfl⟩
    have hw2 : Within (DhcpEngineSpec.emitClient c (DhcpEngineSpec.newTransaction c r a0)
        (.renew (lease msg (s.config.fallback.val.map parameter) L))) := hw1
    obtain ⟨s3, hs3, h3, -, ks3⟩ := schedule_renewal_spec (inst := inst) (cl := cl) h2 hw2 L.t2
    refine ⟨s3, by simp only [hs1, hs2, hs3, bind_ok, Bool.false_eq_true, ↓reduceIte], h3, ?_⟩
    exact ((⟨rfl, rfl, rfl, rfl⟩ : Keeps s (renewalStart s _)).trans ho1.keeps).trans (ks2.trans ks3)

end Client

end DhcpClient

#print axioms DhcpClient.begin_renewal_spec
