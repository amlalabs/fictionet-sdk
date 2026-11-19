import TlsRuntime

/-! # The client policy of an engine client

Spec done check 2. The protocol's client policy (`Tls.ClientPolicy`) that an
engine client with a given configuration and crypto services stands for:
`senderPolicy`. The runtime refinement (`LabeledRun.refines`), the first
ClientHello bridge (`SentHello.clientHelloOk`) and the per-message
refinement all use this one policy.
-/

namespace TlsEngine

/-! ## The client policy the engine's configuration stands for -/

/-- The identities in a ClientHello's pre_shared_key, as the engine decodes them. -/
def offeredIdentities (w : Codec) (ch : ClientHello) : List PskIdentity :=
  match (findExt ch.exts 41).bind (w.extension .ch 41) with
  | some (.offeredPsks o) => o.identities
  | _ => []

/-- RFC 8446 sections 4.2.11 and 4.6.1: the origin of a configured PSK
offered at time `now` (milliseconds): a ticket's age then, its
ticket_age_add, and its lifetime capped at seven days. -/
def originAt (now : Nat) (p : Psk) : Tls.PskOrigin :=
  if p.external then .external p.identity (some p.hash) p.suite p.alpn (decide (0 < p.earlyLimit))
  else .ticket ⟨UInt32.ofNat (min p.lifetime 604800), p.ageAdd, [], p.identity,
      [⟨42, Tls.u32 (UInt32.ofNat p.earlyLimit)⟩]⟩ (now - p.issuedAt) p.suite p.alpn
      ((p.certificateChain.head?).getD [])

/-- The configured PSKs a first ClientHello offers, in identity order, kept
when their origin has a TLS 1.3 hash. -/
def offeredPsks (w : Codec) (cfg : Config) (now : Nat) : Option ClientHello → List Psk
  | none => []
  | some ch => ((offeredIdentities w ch).filterMap fun i => pskByIdentity cfg i.identity).filter
      fun p => ((originAt now p).info).isSome

theorem info_match (l : List Tls.PskOrigin) (all : ∀ o ∈ l, o.info.isSome) :
    (l.filterMap Tls.PskOrigin.info).length = l.length ∧
    ∀ (i : Nat) (o : Tls.PskOrigin), l[i]? = some o →
      o.info = (l.filterMap Tls.PskOrigin.info)[i]? := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (all x (by simp))
    obtain ⟨len, at_⟩ := ih (fun o ho => all o (by simp [ho]))
    refine ⟨by simp [hy, len], ?_⟩
    intro i o hi
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      simp [hy]
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      simp only [List.filterMap_cons, hy, List.getElem?_cons_succ]
      exact at_ i o hi

theorem offeredPsks_info (w : Codec) (cfg : Config) (now : Nat) (head : Option ClientHello) :
    ∀ o ∈ (offeredPsks w cfg now head).map (originAt now), o.info.isSome := by
  intro o ho
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ho
  cases head with
  | none => simp [offeredPsks] at hp
  | some ch => exact (List.mem_filter.mp hp).2

/-- RFC 8446 section 9.1: the implementation an engine with configuration
`cfg` stands for, as a client or a server. It supports the configured
parameters and the mandatory-to-implement ones (which `Supported` also
requires of `cfg`). -/
def engineImpl (cfg : Config) : Tls.Implementation where
  suites := Tls.Suite.aes128GcmSha256 :: cfg.suites
  groups := Tls.Group.secp256r1 :: cfg.groups
  cvSchemes := Tls.Sig.rsaPssRsaeSha256 :: Tls.Sig.ecdsaSecp256r1Sha256 :: cfg.signatureAlgorithms
  certSchemes := Tls.Sig.rsaPkcs1Sha256 :: Tls.Sig.rsaPssRsaeSha256 ::
    Tls.Sig.ecdsaSecp256r1Sha256 :: cfg.certificateAlgorithms
  mtiSuite := by simp
  mtiGroup := by simp
  mtiCv := by simp
  mtiCert := by simp

/-- RFC 8446 sections 4.1.2, 4.2, 4.2.11 and 9.3, RFC 6066 section 3: the
protocol's client policy for an engine client with configuration `cfg`
whose first ClientHello `head` is sent at `now`. The implementation
supports the configured parameters and the mandatory-to-implement ones
(section 9.1, which `Supported` also requires of `cfg`). The offered PSKs
are the configured ones the hello names. Binder keys come from the key
schedule (section 7.1), and the hash functions are the crypto services.
A resumed ticket's certificate is valid for a name when X.509 name
validation accepts the saved chain for it (RFC 6125) and the name is the
ticket's own or one shared with it, as `SentHello` checks. The client
wants certificate authentication when it offers no PSK. -/
def senderPolicy (w : Codec) (k : Crypto) (cfg : Config) (services : RecordServicesOk w k)
    (now : Nat) (head : Option ClientHello) : Tls.ClientPolicy where
  impl := engineImpl cfg
  suites := cfg.suites
  groups := cfg.groups
  sigSchemes := cfg.signatureAlgorithms ++ cfg.certificateAlgorithms
  suitesSupported := fun _ h => List.mem_cons_of_mem _ h
  groupsSupported := fun _ h => List.mem_cons_of_mem _ h
  sigSchemesSupported := fun _ h => by
    rcases List.mem_append.mp h with h | h
    · exact Or.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
    · exact Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
  cachedSessionId := cfg.cachedSessionId
  wantsCertAuth := (head.bind fun ch => findExt ch.exts 41).isNone
  psks := ((offeredPsks w cfg now head).map (originAt now)).filterMap Tls.PskOrigin.info
  pskOrigins := (offeredPsks w cfg now head).map (originAt now)
  pskOriginsMatch :=
    let m := info_match _ (offeredPsks_info w cfg now head)
    ⟨m.1.symm, m.2⟩
  certificateValidForName := fun (cert : Bytes) (named : Option Bytes) => ∃ p ∈ cfg.psks, p.external = false ∧
    (p.certificateChain.head?).getD [] = cert ∧
    (p.certificateType = 0 → X509Spec.Path.TlsCertificate.SavedDnsIdentity cfg.x509.recognition
      p.certificateChain (named.getD [])) ∧
    (named.getD [] = p.serverName ∨ named.getD [] ∈ p.externallySharedNames)
  binderKey := fun i => match (offeredPsks w cfg now head)[i]? with
    | some p => derive w k p.hash (extract k p.hash (zeros p.hash) p.secret)
        (if p.external then "ext binder" else "res binder") []
    | none => []
  fns := fun h => ⟨k.hash h, k.hmac h, fun s l c n => expandLabel w k h s l c n⟩
  fnsValid := fun h => ⟨services.hashLength h, services.hmacLength h,
    fun _ _ _ _ _ => services.expandLength _ _ _ _⟩
  transport := cfg.transport

theorem offeredIdentities_of {w : Codec} {ch : ClientHello} {o : Tls.OfferedPsks}
    (h : ExtIs w ch.exts 41 (.offeredPsks o)) : offeredIdentities w ch = o.identities := by
  obtain ⟨d, found, dec⟩ := h
  unfold offeredIdentities
  rw [found]
  simp only [Option.bind_some]
  rw [show w.extension .ch 41 d = some (.offeredPsks o) from dec]

/-- RFC 8446 section 4.2.11.2: the engine's truncated ClientHello is the
protocol's, for the binders the engine decodes. -/
theorem truncateHello_of {w : Codec} {ch : ClientHello} {o : Tls.OfferedPsks}
    (eo : ExtIs w ch.exts 41 (.offeredPsks o)) :
    w.truncateHello ch = Tls.truncateClientHello (Tls.handshakeG.enc (Tls.clientHelloMsg ch)) o.binders := by
  obtain ⟨d, found, decd⟩ := eo
  unfold Codec.truncateHello
  rw [found]
  simp only [Option.bind_some]
  rw [show w.extension .ch 41 d = some (.offeredPsks o) from decd]
  rfl

theorem filterMap_filter_all {α β : Type} (f : α → Option β) (q : β → Bool) :
    ∀ (l : List α), (∀ (i : Nat) (a : α), l[i]? = some a → ∃ b, f a = some b ∧ q b = true) →
      ((l.filterMap f).filter q).length = l.length ∧
      ∀ i : Nat, ((l.filterMap f).filter q)[i]? = (l[i]?).bind f
  | [], _ => by simp
  | a :: l, all => by
    obtain ⟨b, fb, qb⟩ := all 0 a rfl
    obtain ⟨len, at_⟩ := filterMap_filter_all f q l (fun i x hx => all (i + 1) x (by simpa using hx))
    refine ⟨by simp [fb, qb, len], fun i => ?_⟩
    cases i with
    | zero => simp [fb, qb]
    | succ i => simp [fb, qb, at_ i]

/-- The policy's hash information for a configured PSK. -/
theorem originAt_info {k : Crypto} (now : Nat) {p : Psk}
    (services : ∀ s info, k.suite s = some info → Tls.suiteHash s = some info.hash)
    (ticketHash : p.external = false → (k.suite p.suite).map SuiteInfo.hash = some p.hash) :
    (originAt now p).info = some (p.hash, if p.external then none else
      some (now - p.issuedAt, p.ageAdd, UInt32.ofNat (min p.lifetime 604800))) := by
  cases hx : p.external with
  | true => simp [originAt, hx, Tls.PskOrigin.info]
  | false =>
    obtain ⟨info, hs, hh⟩ := Option.map_eq_some_iff.mp (ticketHash hx)
    simp [originAt, hx, Tls.PskOrigin.info, services _ _ hs, hh]

theorem originAt_identity (now : Nat) (p : Psk) : (originAt now p).identity = p.identity := by
  unfold originAt
  split <;> rfl

theorem pskByIdentity_identity {cfg : Config} {identity : Bytes} {p : Psk}
    (h : pskByIdentity cfg identity = some p) : p.identity = identity ∧ p ∈ cfg.psks := by
  unfold pskByIdentity at h
  exact ⟨by simpa using List.find?_some h, List.mem_of_find?_eq_some h⟩

/-- The policy's PSKs are the configured PSKs the offer names, in order. -/
theorem offeredPsks_of {w : Codec} {k : Crypto} {cfg : Config} (now : Nat)
    (services : RecordServicesOk w k) {ch : ClientHello} {o : Tls.OfferedPsks}
    (eo : ExtIs w ch.exts 41 (.offeredPsks o))
    (named : ∀ (i : Nat) (identity : PskIdentity), o.identities[i]? = some identity →
      ∃ p, pskByIdentity cfg identity.identity = some p ∧
        (p.external = false → (k.suite p.suite).map SuiteInfo.hash = some p.hash)) :
    (offeredPsks w cfg now (some ch)).length = o.identities.length ∧
    ∀ i : Nat, (offeredPsks w cfg now (some ch))[i]? =
      (o.identities[i]?).bind fun x => pskByIdentity cfg x.identity := by
  simp only [offeredPsks]
  rw [offeredIdentities_of eo]
  apply filterMap_filter_all
  intro i a ha
  obtain ⟨p, byId, th⟩ := named i a ha
  exact ⟨p, byId, by rw [originAt_info now services.suiteHash th]; rfl⟩

theorem senderPolicy_psk_at {w : Codec} {k : Crypto} {cfg : Config}
    {services : RecordServicesOk w k} {now : Nat} {head : Option ClientHello} {i : Nat}
    {x : Tls.PskInfo} (h : (senderPolicy w k cfg services now head).psks[i]? = some x) :
    ∃ p, (offeredPsks w cfg now head)[i]? = some p ∧ (originAt now p).info = some x := by
  obtain ⟨len, at_⟩ := info_match _ (offeredPsks_info w cfg now head)
  have lt : i < ((offeredPsks w cfg now head).map (originAt now)).length := by
    rw [← len]; exact (List.getElem?_eq_some_iff.mp h).1
  obtain ⟨q, hq⟩ : ∃ q, (offeredPsks w cfg now head)[i]? = some q := by
    simp only [List.length_map] at lt
    exact ⟨_, List.getElem?_eq_getElem lt⟩
  refine ⟨q, hq, ?_⟩
  have := at_ i (originAt now q) (by simp [hq])
  rw [this]
  exact h

theorem Supported.records {w : Codec} {k : Crypto} {cfg : Config}
    (supported : Supported w k cfg) : RecordServicesOk w k :=
  supported.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem Supported.groupServices {w : Codec} {k : Crypto} {cfg : Config}
    (supported : Supported w k cfg) : GroupServicesOk k cfg.groups :=
  supported.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem Supported.certificateServices {w : Codec} {k : Crypto} {cfg : Config}
    (supported : Supported w k cfg) : CertificateServicesOk k cfg :=
  supported.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

end TlsEngine
