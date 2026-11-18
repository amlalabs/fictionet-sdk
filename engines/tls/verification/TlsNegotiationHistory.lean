import TlsAuthHistory

/-! # Requests and certificate types follow the log

RFC 8446 sections 4.3.2, 4.4.2 and 4.6.2. Two facts the Certificate and
CertificateRequest cases of `Tls.SentHandshakeEventOk` read off the log,
held by the engine at every state of a run that has not failed:

* the request contexts the engine remembers (`State.requestContexts`) are
  the contexts of the CertificateRequests in the log, in order (section
  4.3.2: the context "MUST be unique within the scope of this connection");
* the log holds the server's EncryptedExtensions exactly when the phase is
  past it, and the certificate types the engine negotiated are the ones it
  names (section 4.4.2, RFC 7250 section 4.2).
-/

namespace TlsEngine

noncomputable section

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

/-- The phases before the server's EncryptedExtensions. -/
def BeforeExtensions (p : Phase) : Prop :=
  p = .start ∨ p = .retryHello ∨ p = .answerHello ∨ p = .encryptedExtensions

/-- The invariant. -/
def NegotiationHeld (cfg : Config) (c : State) (history : List Tls.HandshakeEvent) : Prop :=
  c.failed = false →
    c.requestContexts = (Tls.historyRequests history).map (·.context) ∧
    (BeforeExtensions c.phase →
      ∀ ee, (⟨true, .encryptedExtensions ee⟩ : Tls.HandshakeEvent) ∉ history) ∧
    (¬ BeforeExtensions c.phase →
      ∃ ee, (⟨true, .encryptedExtensions ee⟩ : Tls.HandshakeEvent) ∈ history) ∧
    (∀ ee, (⟨true, .encryptedExtensions ee⟩ : Tls.HandshakeEvent) ∈ history →
      Tls.NegotiatedCertificateType ee (fromServerOf cfg) c.ownCertificateType ∧
      Tls.NegotiatedCertificateType ee (!fromServerOf cfg) c.peerCertificateType)

theorem NegotiationHeld.start (cfg : Config) (now : Nat) :
    NegotiationHeld cfg ({ nowMs := now } : State) [] :=
  fun _ => ⟨rfl, (fun _ _ h => by cases h), (fun h => absurd (Or.inl rfl) h),
    (fun _ h => by cases h)⟩

/-! ## One committed message -/

section Commit

variable {w : Codec} {k : Crypto} {cfg : Config}

/-- Only EncryptedExtensions leaves the phases before it, and nothing
returns to them. -/
theorem nextPhase_beforeExtensions {c : State} {s : Side} {m : Body} {p : Phase}
    (order : nextPhase w c s m = some p) :
    (BeforeExtensions p → BeforeExtensions c.phase ∧ ∀ ee, m ≠ .encryptedExtensions ee) ∧
    (BeforeExtensions c.phase → ¬ BeforeExtensions p → ∃ ee, m = .encryptedExtensions ee) := by
  cases m <;> cases s <;> cases hp : c.phase <;> simp only [nextPhase, hp] at order <;>
    (try split_ifs at order) <;> (try simp only [Option.some.injEq] at order) <;>
    (try subst order) <;> simp_all [BeforeExtensions]

/-- Only EncryptedExtensions changes the negotiated certificate types. -/
theorem commit_certificateTypes (c : State) (s : Side) (m : Body) (phase : Phase)
    (other : ∀ ee, m ≠ .encryptedExtensions ee) :
    (commitMessage w k cfg c s m phase).ownCertificateType = c.ownCertificateType ∧
      (commitMessage w k cfg c s m phase).peerCertificateType = c.peerCertificateType := by
  rw [commitMessage_proj State.ownCertificateType (fun _ _ => rfl) (fun _ _ _ => rfl),
    commitMessage_proj State.peerCertificateType (fun _ _ => rfl) (fun _ _ _ => rfl)]
  cases m with
  | encryptedExtensions ee => exact absurd rfl (other ee)
  | _ =>
    simp only [applyMessage, installEarly, installHandshake, installApplication, setTraffic,
      startResponse] <;> (repeat' split) <;> first | exact ⟨rfl, rfl⟩ | simp

/-- The certificate type the engine reads from an EncryptedExtensions whose
extensions decode is the one the protocol negotiates (RFC 8446 section
4.4.2: X.509 when the extension is absent). -/
theorem selectedType_negotiated (ext : CodecExtensions w) {ee : List Extension}
    (decodes : ∀ e ∈ ee, interpreted e.etype = true → (w.extension .ee e.etype e.data).isSome)
    (fromServer : Bool) :
    Tls.NegotiatedCertificateType ee fromServer
      (match (findExt ee (if fromServer then 20 else 19)).bind
          (w.extension .ee (if fromServer then 20 else 19)) with
        | some (.certificateType kind) => kind
        | _ => 0) := by
  set t : UInt16 := if fromServer then 20 else 19 with ht
  have tIs : (if fromServer then Tls.ExtType.serverCertificateType
      else Tls.ExtType.clientCertificateType) = t := by
    cases fromServer <;> rfl
  have it : interpreted t = true := by cases fromServer <;> rfl
  unfold Tls.NegotiatedCertificateType
  simp only [tIs]
  cases found : findExt ee t with
  | none =>
    refine Or.inr ⟨fun has => ?_, rfl⟩
    have := (has_iff ee t).mpr has
    simp [Has, found] at this
  | some d =>
    have hv : ∃ v, w.extension .ee t d = some v := by
      obtain ⟨e, he, hd⟩ := Option.map_eq_some_iff.mp found
      subst hd
      have et : e.etype = t := by simpa using List.find?_some he
      have some_ := decodes e (List.mem_of_find?_eq_some he) (by rw [et]; exact it)
      rw [et] at some_
      exact Option.isSome_iff_exists.mp some_
    obtain ⟨v, value⟩ := hv
    have pv := ext.sound _ _ _ _ it value
    have t1920 : t = 19 ∨ t = 20 := by cases fromServer <;> simp [ht]
    obtain ⟨kind, rfl, pk⟩ : ∃ kind, v = .certificateType kind ∧ Tls.certificateTypeG.Parses d kind := by
      cases v <;> simp only [ExtValue.Parses] at pv <;>
        first
        | exact ⟨_, rfl, pv.2.2⟩
        | (exfalso; rcases t1920 with h | h <;> rw [h] at pv <;> simp at pv)
    simp only [Option.bind_some, value]
    exact Or.inl ⟨d, found, pk⟩

/-- The log's CertificateRequests after one more event. -/
theorem historyRequests_snoc (history : List Tls.HandshakeEvent) (s : Side) (m : Body) :
    Tls.historyRequests (history ++ [messageEvent s m]) = Tls.historyRequests history ++
      (match m with | .certificateRequest cr => if s = .server then [cr] else [] | _ => []) := by
  unfold Tls.historyRequests
  rw [List.filterMap_append]
  cases m <;> cases s <;> rfl

/-- One committed message keeps `NegotiationHeld`. -/
theorem NegotiationHeld.commit {c : State} {s : Side} {m : Body} {phase : Phase}
    {history : List Tls.HandshakeEvent} (ext : CodecExtensions w)
    (inv : NegotiationHeld cfg c history) (running : c.failed = false)
    (order : nextPhase w c s m = some phase) (checked : Good (handshakeChecks w k cfg c s m)) :
    NegotiationHeld cfg (commitMessage w k cfg c s m phase) (history ++ [messageEvent s m]) := by
  intro _
  obtain ⟨contexts, before, after, types⟩ := inv running
  obtain ⟨back, leave⟩ := nextPhase_beforeExtensions order
  have notEe : ∀ ee, m ≠ .encryptedExtensions ee →
      (⟨true, .encryptedExtensions ee⟩ : Tls.HandshakeEvent) ≠ messageEvent s m := by
    intro ee ne eq
    simp only [messageEvent, Tls.HandshakeEvent.mk.injEq] at eq
    exact ne eq.2.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- the remembered request contexts
    rw [historyRequests_snoc, commit_requestContexts, contexts]
    cases m with
    | certificateRequest cr =>
      rw [(nextPhase_certificateRequest order).1]
      simp
    | _ => simp
  · -- no EncryptedExtensions before its phase
    intro hp ee mem
    rw [commitMessage_phase] at hp
    obtain ⟨old, other⟩ := back hp
    rcases List.mem_append.mp mem with mem | mem
    · exact before old ee mem
    · exact notEe ee (other ee) (List.mem_singleton.mp mem)
  · -- an EncryptedExtensions after it
    intro hp
    rw [commitMessage_phase] at hp
    by_cases old : BeforeExtensions c.phase
    · obtain ⟨ee, rfl⟩ := leave old hp
      have server := (nextPhase_encryptedExtensions order).1
      subst server
      exact ⟨ee, List.mem_append_right _ (List.mem_singleton_self _)⟩
    · obtain ⟨ee, mem⟩ := after old
      exact ⟨ee, List.mem_append_left _ mem⟩
  · -- the negotiated types are the EncryptedExtensions'
    intro ee mem
    by_cases isEe : ∃ es, m = .encryptedExtensions es
    · obtain ⟨es, rfl⟩ := isEe
      obtain ⟨server, phaseIs, _⟩ := nextPhase_encryptedExtensions order
      subst server
      have none_ := before (Or.inr (Or.inr (Or.inr phaseIs)))
      have same : ee = es := by
        rcases List.mem_append.mp mem with mem | mem
        · exact absurd mem (none_ ee)
        · simpa [messageEvent] using List.mem_singleton.mp mem
      subst same
      have decodes := checked_of checked
        (p := ∀ e ∈ ee, interpreted e.etype = true → (w.extension .ee e.etype e.data).isSome)
        (a := 50) (by simp [messageChecks, eeChecks, extChecks])
      have own := selectedType_negotiated ext decodes (fromServerOf cfg)
      have peer := selectedType_negotiated ext decodes (!fromServerOf cfg)
      have hown : (commitMessage w k cfg c .server (.encryptedExtensions ee) phase).ownCertificateType =
          (match (findExt ee (if fromServerOf cfg then 20 else 19)).bind
              (w.extension .ee (if fromServerOf cfg then 20 else 19)) with
            | some (.certificateType kind) => kind
            | _ => 0) := by
        rw [commitMessage_proj State.ownCertificateType (fun _ _ => rfl) (fun _ _ _ => rfl)]
        simp only [applyMessage]
        cases hs : cfg.side <;> simp [fromServerOf, hs] <;> rfl
      have hpeer : (commitMessage w k cfg c .server (.encryptedExtensions ee) phase).peerCertificateType =
          (match (findExt ee (if !fromServerOf cfg then 20 else 19)).bind
              (w.extension .ee (if !fromServerOf cfg then 20 else 19)) with
            | some (.certificateType kind) => kind
            | _ => 0) := by
        rw [commitMessage_proj State.peerCertificateType (fun _ _ => rfl) (fun _ _ _ => rfl)]
        simp only [applyMessage]
        cases hs : cfg.side <;> simp [fromServerOf, hs] <;> rfl
      rw [hown, hpeer]
      exact ⟨own, peer⟩
    · have other : ∀ es, m ≠ .encryptedExtensions es := fun es h => isEe ⟨es, h⟩
      obtain ⟨own, peer⟩ := commit_certificateTypes (w := w) (k := k) (cfg := cfg) c s m phase other
      rw [own, peer]
      rcases List.mem_append.mp mem with mem | mem
      · exact types ee mem
      · exact absurd (List.mem_singleton.mp mem) (notEe ee (other ee))

end Commit

/-- The fields `NegotiationHeld` reads. -/
structure NKeeps (c d : State) : Prop where
  phase : d.phase = c.phase
  requestContexts : d.requestContexts = c.requestContexts
  ownCertificateType : d.ownCertificateType = c.ownCertificateType
  peerCertificateType : d.peerCertificateType = c.peerCertificateType

theorem NKeeps.refl (c : State) : NKeeps c c := ⟨rfl, rfl, rfl, rfl⟩

theorem NegotiationHeld.keep {cfg : Config} {c d : State} {history : List Tls.HandshakeEvent}
    (inv : NegotiationHeld cfg c history)
    (keep : d.failed = false → c.failed = false ∧ NKeeps c d) :
    NegotiationHeld cfg d history := by
  intro f
  obtain ⟨cf, v⟩ := keep f
  obtain ⟨contexts, before, after, types⟩ := inv cf
  rw [v.phase, v.requestContexts, v.ownCertificateType, v.peerCertificateType]
  exact ⟨contexts, before, after, types⟩

theorem NegotiationHeld.quiet {cfg : Config} {c d : State} {tr : List Tls.RuntimeStep}
    {obs : List Obs} (inv : NegotiationHeld cfg c (hist tr)) (quiet : obsEvents obs = [])
    (keep : d.failed = false → c.failed = false ∧ NKeeps c d) (snap : List Bytes) :
    NegotiationHeld cfg d (hist (pushAll snap tr obs)) := by
  rw [hist_pushAll, quiet, List.append_nil]
  exact inv.keep keep

theorem NKeeps.write {c d : State} (same : SameButWrite c d) : NKeeps c d := by
  unfold SameButWrite at same
  rw [same]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem commit_nkeeps {w : Codec} {k : Crypto} {cfg : Config} {c d : State} (s : Side) (m : Body)
    (phase : Phase) (same : SameButWrite c d) :
    NKeeps (commitMessage w k cfg c s m phase) (commitMessage w k cfg d s m phase) := by
  unfold SameButWrite at same
  rw [same]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rw [commit_requestContexts, commit_requestContexts]
  · rw [commitMessage_proj State.ownCertificateType (fun _ _ => rfl) (fun _ _ _ => rfl),
      commitMessage_proj State.ownCertificateType (fun _ _ => rfl) (fun _ _ _ => rfl)]
    cases m <;> simp only [applyMessage, installEarly, installHandshake, installApplication,
      setTraffic, startResponse] <;> (repeat' split) <;> rfl
  · rw [commitMessage_proj State.peerCertificateType (fun _ _ => rfl) (fun _ _ _ => rfl),
      commitMessage_proj State.peerCertificateType (fun _ _ => rfl) (fun _ _ _ => rfl)]
    cases m <;> simp only [applyMessage, installEarly, installHandshake, installApplication,
      setTraffic, startResponse] <;> (repeat' split) <;> rfl

theorem AbortL.negotiationHeld {w : Codec} {k : Crypto} {cfg : Config} {c d : State} {a : UInt8}
    {effects : List Effect} {obs : List Obs} {tr : List Tls.RuntimeStep}
    (abort : AbortL w k cfg c a d effects obs) (inv : NegotiationHeld cfg c (hist tr))
    (snap : List Bytes) : NegotiationHeld cfg d (hist (pushAll snap tr obs)) :=
  inv.quiet (by cases abort <;> rfl) (fun f => by cases abort <;> simp [erase] at f) snap

section Steps

variable {w : Codec} {k : Crypto} {cfg : Config}

theorem NegotiationHeld.committed {c : State} {s : Side} {m : Body} {phase : Phase}
    {tr : List Tls.RuntimeStep} (ext : CodecExtensions w)
    (inv : NegotiationHeld cfg c (hist tr)) (running : c.failed = false)
    (order : nextPhase w c s m = some phase) (checked : Good (handshakeChecks w k cfg c s m))
    (snap : List Bytes) :
    NegotiationHeld cfg (commitMessage w k cfg c s m phase)
      (hist (pushAll snap tr (committedObs w cfg c s m))) := by
  rw [hist_pushAll, committed_events]
  exact inv.commit ext running order checked

theorem ConsumeL.negotiationHeld {c d : State} {bytes : Bytes} {effects : List Effect}
    {obs : List Obs} {work : Nat} (consumed : ConsumeL w k cfg c bytes d effects obs work)
    {tr : List Tls.RuntimeStep} (ext : CodecExtensions w)
    (inv : NegotiationHeld cfg c (hist tr)) (running : c.failed = false) (snap : List Bytes) :
    NegotiationHeld cfg d (hist (pushAll snap tr obs)) := by
  induction consumed generalizing tr with
  | empty c => exact inv.quiet rfl (fun _ => ⟨running, ⟨rfl, rfl, rfl, rfl⟩⟩) snap
  | «prefix» c bytes _ _ => exact inv.quiet rfl (fun _ => ⟨running, ⟨rfl, rfl, rfl, rfl⟩⟩) snap
  | message c d e bytes frame rest m first tail obs work _ decoded received _ ih =>
    cases received with
    | accept phase order checked _ =>
      rw [pushAll_append]
      exact ih (inv.committed ext running order checked snap)
        (by rw [commit_failed]; exact running)
  | malformed _ _ _ _ _ _ _ _ _ abort => exact abort.negotiationHeld inv snap
  | unknown _ _ _ _ _ _ _ _ _ abort => exact abort.negotiationHeld inv snap
  | rejected _ _ _ _ _ _ _ _ _ _ _ _ abort => exact abort.negotiationHeld inv snap
  | boundary _ _ _ _ _ _ _ _ _ _ _ _ abort => exact abort.negotiationHeld inv snap
  | optional _ _ _ _ _ _ _ _ _ _ _ _ abort => exact abort.negotiationHeld inv snap

theorem DeliverL.negotiationHeld {c d : State} {kind : UInt8} {bytes : Bytes}
    {effects : List Effect} {obs : List Obs} (delivered : DeliverL w k cfg c kind bytes d effects obs)
    {tr : List Tls.RuntimeStep} (ext : CodecExtensions w)
    (inv : NegotiationHeld cfg c (hist tr)) (running : c.failed = false) (snap : List Bytes) :
    NegotiationHeld cfg d (hist (pushAll snap tr obs)) := by
  cases delivered with
  | handshake _ _ _ _ _ _ _ consumed => exact consumed.negotiationHeld ext inv running snap
  | application => exact inv.quiet rfl (fun _ => ⟨running, ⟨rfl, rfl, rfl, rfl⟩⟩) snap
  | canceledData => exact inv.quiet rfl (fun _ => ⟨running, ⟨rfl, rfl, rfl, rfl⟩⟩) snap
  | closure => exact inv.quiet rfl (fun _ => ⟨running, ⟨rfl, rfl, rfl, rfl⟩⟩) snap
  | canceled => exact inv.quiet rfl (fun _ => ⟨running, ⟨rfl, rfl, rfl, rfl⟩⟩) snap
  | fatal => exact inv.quiet rfl (fun f => by simp [erase] at f) snap
  | rejected _ _ _ _ _ _ _ _ abort => exact abort.negotiationHeld inv snap

theorem ReceiveRecordL.negotiationHeld {c d : State} {r : TLSPlaintext} {effects : List Effect}
    {obs : List Obs} (received : ReceiveRecordL w k cfg c r d effects obs)
    {tr : List Tls.RuntimeStep} (ext : CodecExtensions w)
    (inv : NegotiationHeld cfg c (hist tr)) (running : c.failed = false) (snap : List Bytes) :
    NegotiationHeld cfg d (hist (pushAll snap tr obs)) := by
  cases received with
  | ccs => exact inv.quiet rfl (fun _ => ⟨running, ⟨rfl, rfl, rfl, rfl⟩⟩) snap
  | plain _ _ _ _ _ _ _ delivered => exact delivered.negotiationHeld ext inv running snap
  | encrypted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ delivered =>
    have v : NKeeps c (bumpRead cfg { c with earlySkipEnded := true }) := by
      unfold bumpRead; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
    have f : (bumpRead cfg { c with earlySkipEnded := true }).failed = c.failed := by
      unfold bumpRead; split <;> rfl
    exact delivered.negotiationHeld ext (inv.keep (fun g => ⟨f ▸ g, v⟩)) (f.trans running) snap
  | handshakeAlert _ _ _ _ _ _ _ _ _ _ _ _ _ _ delivered =>
    exact delivered.negotiationHeld ext (inv.keep (fun g => ⟨g, ⟨rfl, rfl, rfl, rfl⟩⟩)) running snap
  | badHeader _ _ _ _ _ _ _ abort => exact abort.negotiationHeld inv snap
  | badMac _ _ _ _ _ _ _ _ _ _ _ _ abort => exact abort.negotiationHeld inv snap
  | badHandshakeAlert _ _ _ _ _ _ _ _ _ _ _ _ _ abort => exact abort.negotiationHeld inv snap
  | badInner _ _ _ _ _ _ _ _ _ _ _ _ abort => exact abort.negotiationHeld inv snap
  | skip => exact inv.quiet rfl (fun _ => ⟨running, ⟨rfl, rfl, rfl, rfl⟩⟩) snap
  | skipExceeded _ _ _ _ _ _ _ _ abort => exact abort.negotiationHeld inv snap
  | exhausted _ _ _ _ _ abort => exact abort.negotiationHeld inv snap

theorem LocalFlightL.negotiationHeld {c d : State} {messages : List Body} {effects : List Effect}
    {obs : List Obs} (flight : LocalFlightL w k cfg c messages d effects obs)
    {tr : List Tls.RuntimeStep} (ext : CodecExtensions w)
    (inv : NegotiationHeld cfg c (hist tr)) (running : c.failed = false) (snap : List Bytes) :
    NegotiationHeld cfg d (hist (pushAll snap tr obs)) := by
  induction flight generalizing tr with
  | last c m phase order checked _ enc => exact inv.committed ext running order checked snap
  | more c d m rest phase effects obs _ order checked _ enc _ ih =>
    rw [pushAll_append]
    exact ih (inv.committed ext running order checked snap) (by rw [commit_failed]; exact running)

theorem StepL.negotiationHeld {c d : State} {input : Input} {effects : List Effect}
    {obs : List Obs} (step : StepL w k cfg c input d effects obs) {tr : List Tls.RuntimeStep}
    (ext : CodecExtensions w) (inv : NegotiationHeld cfg c (hist tr)) (snap : List Bytes) :
    NegotiationHeld cfg d (hist (pushAll snap tr obs)) := by
  cases step with
  | receive _ _ _ _ _ running _ _ _ received =>
    exact received.negotiationHeld ext inv running snap
  | malformedRecord _ _ _ _ _ _ _ _ _ abort => exact abort.negotiationHeld inv snap
  | ignored => exact inv.quiet rfl (fun f => ⟨f, ⟨rfl, rfl, rfl, rfl⟩⟩) snap
  | send sent m phase _ running _ _ order checked _ enc chunks _ _ _ emit =>
    refine emit.preserve (fun s => NegotiationHeld cfg s _)
      (fun _ _ h => h.keep (fun f => ⟨f, ⟨rfl, rfl, rfl, rfl⟩⟩)) ?_
    have committed := inv.committed ext running order checked snap
    have v := commit_nkeeps (w := w) (k := k) (cfg := cfg) cfg.side m phase chunks.same
    exact committed.keep (fun _ => ⟨by rw [commit_failed]; exact running, v⟩)
  | sendFlight planned sent _ _ _ _ running _ _ flight _ _ _ _ emit =>
    refine emit.preserve (fun s => NegotiationHeld cfg s _)
      (fun _ _ h => h.keep (fun f => ⟨f, ⟨rfl, rfl, rfl, rfl⟩⟩)) ?_
    have held := flight.negotiationHeld ext inv running snap
    exact held.keep (d := sentFlight c planned sent) (fun f => ⟨f, ⟨rfl, rfl, rfl, rfl⟩⟩)
  | abortNegotiation _ _ _ _ _ _ abort => exact abort.negotiationHeld inv snap
  | invalidSelectedBinder _ _ _ _ _ _ _ _ _ _ _ _ _ abort => exact abort.negotiationHeld inv snap
  | invalidSelectedBinderFlight _ _ _ _ _ _ _ _ _ _ _ _ _ abort =>
    exact abort.negotiationHeld inv snap
  | share => exact inv.quiet rfl (fun f => ⟨f, ⟨rfl, rfl, rfl, rfl⟩⟩) snap
  | flush => exact inv.quiet rfl (fun f => ⟨f, ⟨rfl, rfl, rfl, rfl⟩⟩) snap
  | application d _ _ _ _ _ _ sent =>
    exact inv.quiet rfl (fun f => ⟨(sent.sameView).failed ▸ f, NKeeps.write sent.same⟩) snap
  | earlyApplication d _ _ _ _ _ _ _ sent =>
    exact inv.quiet rfl (fun f => ⟨(sent.sameView).failed ▸ f, NKeeps.write sent.same⟩) snap
  | ccs => exact inv.quiet rfl (fun f => ⟨f, ⟨rfl, rfl, rfl, rfl⟩⟩) snap
  | close d _ _ _ sent =>
    exact inv.quiet rfl (fun f => ⟨(sent.sameView).failed ▸ f, NKeeps.write sent.same⟩) snap
  | cancel d _ _ _ sent =>
    exact inv.quiet rfl (fun f => ⟨(sent.sameView).failed ▸ f, NKeeps.write sent.same⟩) snap
  | cleanEnd => exact inv.quiet rfl (fun f => ⟨f, ⟨rfl, rfl, rfl, rfl⟩⟩) snap
  | truncatedEnd => exact inv.quiet rfl (fun f => by simp [erase] at f) snap
  | transportFailure =>
    exact inv.quiet (by split <;> rfl) (fun f => by simp [erase] at f) snap
  | internalFailure _ _ _ _ abort => exact abort.negotiationHeld inv snap
  | tick =>
    exact inv.quiet (by simp [tickObs, obsEvents]) (fun f => ⟨f, ⟨rfl, rfl, rfl, rfl⟩⟩) snap
  | exporter => exact inv.quiet rfl (fun f => ⟨f, ⟨rfl, rfl, rfl, rfl⟩⟩) snap
  | earlyExporter => exact inv.quiet rfl (fun f => ⟨f, ⟨rfl, rfl, rfl, rfl⟩⟩) snap

end Steps

/-- RFC 8446 sections 4.3.2 and 4.4.2: at every state of a run that has not
failed, the remembered request contexts are the log's, and the negotiated
certificate types are those of the log's EncryptedExtensions, present
exactly when the phase is past it. -/
theorem LabeledRun.negotiationHeld {w : Codec} {k : Crypto} {cfg : Config}
    (r : LabeledRun w k cfg) : ∀ n, NegotiationHeld cfg (r.states n) (hist (r.trace n))
  | 0 => by
    rw [r.initial]
    exact NegotiationHeld.start cfg cfg.startTimeMs
  | n + 1 => (r.labeled n).negotiationHeld r.supported.codecExtensions
      (LabeledRun.negotiationHeld r n) _

#print axioms LabeledRun.negotiationHeld

end

end TlsEngine
