import TlsHistory
import TlsGrammarPrefix
import TlsSharesGenerated

/-! # The engine's first ClientHello meets `Tls.ClientHelloOk`

Spec done check 2, the sender half of `Tls.SentHandshakeEventOk` for the
first ClientHello (RFC 8446 sections 4.1.2 and 4.2, RFC 6066 section 3).
The engine sends a ClientHello only when its message checks hold
(`helloChecks`) and its sender checks hold (`SentHello`).
`SentHello.clientHelloOk` shows these imply the protocol's
`Tls.ClientHelloOk` for the client policy `senderPolicy`, which is read
off the engine's configuration and crypto services.

The engine reads extensions through its decoder (`ExtIs`); the protocol
reads them through its grammars (`Tls.ExtIs`). `CodecExtensions` makes
every decoded value a grammar parse, and the grammars are prefix-free
(`TlsGrammarPrefix`), so the two readings name the same value.
-/

namespace TlsEngine

/-! ## Decoded extensions and protocol extensions -/

theorem findExt_eq (es : List Extension) (t : UInt16) : findExt es t = Tls.findExt es t := rfl

/-- An extension the checks require decoded has an engine value, and that
value is a parse of its bytes. -/
theorem decoded {w : Codec} (ext : CodecExtensions w) {p : Place} {es : List Extension}
    (ok : ∀ e ∈ es, interpreted e.etype = true → (w.extension p e.etype e.data).isSome)
    {t : UInt16} (it : interpreted t = true) {d : Bytes} (found : Tls.findExt es t = some d) :
    ∃ v, ExtIs w es t v ∧ ExtValue.Parses p t d v := by
  obtain ⟨e, he, hd⟩ := Option.map_eq_some_iff.mp found
  subst hd
  have mem := List.mem_of_find?_eq_some he
  have et : e.etype = t := by simpa using List.find?_some he
  subst et
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (ok e mem it)
  exact ⟨v, ⟨e.data, found, ext.context _ _ _ _ it hv⟩, ext.sound _ _ _ _ it hv⟩

/-- A protocol extension value is the engine's decoded value, when the
grammar is prefix-free and the only engine value parsing at this place and
type is `mk` of a grammar parse. -/
theorem extIs_of_proto {α : Type} {w : Codec} (ext : CodecExtensions w) {p : Place}
    {es : List Extension}
    (ok : ∀ e ∈ es, interpreted e.etype = true → (w.extension p e.etype e.data).isSome)
    {t : UInt16} (it : interpreted t = true) {g : Tls.Grammar α} (pf : g.PrefixFree)
    (mk : α → ExtValue) (shape : ∀ d v, ExtValue.Parses p t d v → ∃ a, v = mk a ∧ g.Parses d a)
    {a : α} (h : Tls.ExtIs es t g a) : ExtIs w es t (mk a) := by
  obtain ⟨d, found, parses⟩ := h
  obtain ⟨v, ev, pv⟩ := decoded ext ok it found
  obtain ⟨a', rfl, pa'⟩ := shape d v pv
  rwa [pf.unique parses pa']

/-- An engine extension value is a protocol extension value. -/
theorem ExtIs.proto {α : Type} {w : Codec} (ext : CodecExtensions w) {es : List Extension}
    {t : UInt16} {v : ExtValue} (h : ExtIs w es t v) (it : interpreted t = true)
    {g : Tls.Grammar α} {a : α}
    (sound : ∀ d, ExtValue.Parses (payloadPlace t v) t d v → g.Parses d a) :
    Tls.ExtIs es t g a := by
  obtain ⟨d, found, dec⟩ := h
  exact ⟨d, found, sound d (ext.sound _ _ _ _ it dec)⟩

/-! The ClientHello extension values, one lemma per type. -/

section values
variable {w : Codec} (ext : CodecExtensions w) {es : List Extension}
  (ok : ∀ e ∈ es, interpreted e.etype = true → (w.extension .ch e.etype e.data).isSome)
include ext ok

theorem groups_of_proto {gs : List UInt16} (h : Tls.ExtIs es 10 Tls.namedGroupListG gs) :
    ExtIs w es 10 (.groups gs) :=
  extIs_of_proto ext ok rfl Tls.namedGroupListG_prefixFree ExtValue.groups
    (fun d v pv => by
      cases v <;> simp [ExtValue.Parses] at pv ⊢
      exact pv) h

theorem schemes_of_proto {t : UInt16} (ht : t = 13 ∨ t = 50) {ss : List UInt16}
    (h : Tls.ExtIs es t Tls.signatureSchemeListG ss) : ExtIs w es t (.schemes ss) := by
  have it : interpreted t = true := by rcases ht with rfl | rfl <;> rfl
  exact extIs_of_proto ext ok it Tls.signatureSchemeListG_prefixFree ExtValue.schemes
    (fun d v pv => by
      rcases ht with rfl | rfl <;> cases v <;> simp [ExtValue.Parses] at pv ⊢ <;> exact pv) h

theorem shares_of_proto {ks : List Tls.KeyShareEntry} (h : Tls.ExtIs es 51 Tls.keyShareCH ks) :
    ExtIs w es 51 (.shares ks) :=
  extIs_of_proto ext ok rfl Tls.keyShareCH_prefixFree ExtValue.shares
    (fun d v pv => by
      cases v <;> simp [ExtValue.Parses] at pv ⊢
      exact pv) h

theorem offered_of_proto {o : Tls.OfferedPsks} (h : Tls.ExtIs es 41 Tls.offeredPsksG o) :
    ExtIs w es 41 (.offeredPsks o) :=
  extIs_of_proto ext ok rfl Tls.offeredPsksG_prefixFree ExtValue.offeredPsks
    (fun d v pv => by
      cases v <;> simp [ExtValue.Parses] at pv ⊢
      exact pv) h

theorem names_of_proto {ns : List Tls.ServerName} (h : Tls.ExtIs es 0 Tls.serverNameListG ns) :
    ExtIs w es 0 (.names ns) :=
  extIs_of_proto ext ok rfl Tls.serverNameListG_prefixFree ExtValue.names
    (fun d v pv => by
      cases v <;> simp [ExtValue.Parses] at pv ⊢
      exact pv) h

end values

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
  impl := {
    suites := Tls.Suite.aes128GcmSha256 :: cfg.suites
    groups := Tls.Group.secp256r1 :: cfg.groups
    cvSchemes := Tls.Sig.rsaPssRsaeSha256 :: Tls.Sig.ecdsaSecp256r1Sha256 :: cfg.signatureAlgorithms
    certSchemes := Tls.Sig.rsaPkcs1Sha256 :: Tls.Sig.rsaPssRsaeSha256 ::
      Tls.Sig.ecdsaSecp256r1Sha256 :: cfg.certificateAlgorithms
    mtiSuite := by simp
    mtiGroup := by simp
    mtiCv := by simp
    mtiCert := by simp }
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

/-! ## Facts the bridge reads -/

/-- Every type with a valid ClientHello body is in scope and allowed in the
ClientHello (RFC 8446 section 4.2 table). -/
theorem bodyValid_ch {t : UInt16} {d : Bytes} (h : Tls.ExtBodyValid .ch t d) :
    Tls.InScope t ∧ Tls.AllowedIn .ch t := by
  unfold Tls.ExtBodyValid at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals first
    | (obtain ⟨rfl | rfl, -⟩ := h <;> (unfold Tls.InScope Tls.AllowedIn; decide))
    | (obtain ⟨-, hk, -⟩ := h; cases hk)

theorem unallocated_sound {s : UInt16} (h : unallocatedSignature s = false) :
    ¬ Tls.Sig.IsUnallocatedLegacyPair s := by
  intro ⟨a, b, n1, n2, n3, n4, n5, n6, n7, n8⟩
  have a' : decide (s.toNat / 256 ≤ 6) = true := decide_eq_true a
  have b' : decide (s.toNat % 256 ≤ 3) = true := decide_eq_true b
  simp only [unallocatedSignature, a', b', Bool.true_and, Bool.not_eq_false',
    List.contains_eq_mem, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all [Tls.Sig.rsaPkcs1Sha1, Tls.Sig.ecdsaSha1,
    Tls.Sig.rsaPkcs1Sha256, Tls.Sig.ecdsaSecp256r1Sha256, Tls.Sig.rsaPkcs1Sha384,
    Tls.Sig.ecdsaSecp384r1Sha384, Tls.Sig.rsaPkcs1Sha512, Tls.Sig.ecdsaSecp521r1Sha512]

theorem sha1_of_legacy {s : UInt16} (h : Tls.Sig.IsLegacySha1 s) : sha1 s = true := by
  rcases h with rfl | rfl <;> rfl

/-- The engine's server name for a PSK (`nameOf`) is the protocol's
ClientHello.ServerName, with no name read as the empty name. -/
theorem serverName_of {w : Codec} (ext : CodecExtensions w) {ch : ClientHello}
    (ok : ∀ e ∈ ch.exts, interpreted e.etype = true → (w.extension .ch e.etype e.data).isSome) :
    ∃ named, ch.ServerName named ∧ named.getD [] = nameOf w ch := by
  cases hf : Tls.findExt ch.exts 0 with
  | none =>
    refine ⟨none, Or.inl ⟨rfl, Or.inl fun has => ?_⟩, ?_⟩
    · have := (has_iff ch.exts 0).mpr has
      simp [Has, findExt_eq, hf] at this
    · simp [nameOf, findExt_eq, hf]
  | some d =>
    obtain ⟨v, ev, pv⟩ := decoded ext ok rfl hf
    cases v <;> simp [ExtValue.Parses] at pv
    rename_i ns
    have dec : w.extension .ch 0 d = some (.names ns) := by
      obtain ⟨d', f', dec'⟩ := ev
      rw [findExt_eq, hf] at f'
      cases f'
      exact dec'
    have named : nameOf w ch = ((ns.find? fun n => n.nameType == 0).map Tls.ServerName.name).getD [] := by
      simp [nameOf, findExt_eq, hf, dec]
    cases hn : ns.find? (fun n => n.nameType == 0) with
    | some n =>
      refine ⟨some n.name, Or.inr ⟨ns, n, ⟨d, hf, pv⟩, List.mem_of_find?_eq_some hn, ?_, rfl⟩, ?_⟩
      · simpa [Tls.hostNameType] using List.find?_some hn
      · rw [named, hn]; rfl
    | none =>
      refine ⟨none, Or.inl ⟨rfl, Or.inr ⟨ns, ⟨d, hf, pv⟩, fun n hm eq => ?_⟩⟩, ?_⟩
      · have := List.find?_eq_none.mp hn n hm
        simp [Tls.hostNameType] at eq
        simp [eq] at this
      · rw [named, hn]; rfl

theorem offeredIdentities_of {w : Codec} {ch : ClientHello} {o : Tls.OfferedPsks}
    (h : ExtIs w ch.exts 41 (.offeredPsks o)) : offeredIdentities w ch = o.identities := by
  obtain ⟨d, found, dec⟩ := h
  unfold offeredIdentities
  rw [found]
  simp only [Option.bind_some]
  rw [show w.extension .ch 41 d = some (.offeredPsks o) from dec]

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

theorem legacy_of_sha1 {s : UInt16} (h : sha1 s = true) : Tls.Sig.IsLegacySha1 s := by
  simp only [sha1, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem obfuscatedAge_eq (age : Nat) (add : UInt32) :
    Tls.obfuscatedAge age add = UInt32.ofNat (age + add.toNat) := by
  apply UInt32.toNat_inj.mp
  simp [Tls.obfuscatedAge]

theorem ExtIs.has {w : Codec} {es : List Extension} {t : UInt16} {v : ExtValue}
    (h : ExtIs w es t v) : Has es t := by
  obtain ⟨d, found, _⟩ := h
  simp [Has, found]

/-! ## The offered PSKs -/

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

/-- RFC 8446 sections 4.2.11, 4.2.11.1, 4.2.11.2 and 4.6.1: the PSK clauses
of `Tls.ClientHelloOk` for the engine's first ClientHello. -/
theorem SentHello.pskOffer {w : Codec} {k : Crypto} {cfg : Config} {c : State} {ch : ClientHello}
    (supported : Supported w k cfg) (first : c.firstHello = none)
    (checked : Good (handshakeChecks w k cfg c cfg.side (.clientHello ch)))
    (sent : SentHello w k cfg c.nowMs c ch) {o : Tls.OfferedPsks} (ho : Tls.OfferedPsksOf ch o) :
    let pol := senderPolicy w k cfg supported.records c.nowMs (some ch)
    (Tls.PskOfferOk pol.psks o ∧ Tls.ClientPskOriginsOk pol ch o) ∧
      Tls.BindersOk pol.fns pol.binderKey pol.psks none ch o := by
  intro pol
  have ext := supported.codecExtensions
  have services := supported.records
  have dec := helloChecks_decode checked
  have lens : ∀ o, ExtIs w ch.exts 41 (.offeredPsks o) → o.identities.length = o.binders.length :=
    checked ((∀ o, ExtIs w ch.exts 41 (.offeredPsks o) → o.identities.length = o.binders.length), 47)
      (by simp [handshakeChecks, messageChecks, helloChecks, extChecks])
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, psksOk, _⟩ := sent
  have eo := offered_of_proto ext dec ho
  have each := psksOk o eo
  obtain ⟨plen, pat⟩ := offeredPsks_of c.nowMs services eo (fun i x hx => by
    obtain ⟨p, byId, _, th, _⟩ := each i x hx
    exact ⟨p, byId, th⟩)
  obtain ⟨ilen, _⟩ := info_match _ (offeredPsks_info w cfg c.nowMs (some ch))
  have psksLen : pol.psks.length = o.identities.length := by
    show (((offeredPsks w cfg c.nowMs (some ch)).map (originAt c.nowMs)).filterMap
      Tls.PskOrigin.info).length = _
    rw [ilen, List.length_map, plen]
  -- The PSK at an index of the policy, and what the engine checked for it.
  have at_ : ∀ (i : Nat) (x : Tls.PskInfo), pol.psks[i]? = some x →
      ∃ identity q, o.identities[i]? = some identity ∧
        pskByIdentity cfg identity.identity = some q ∧
        (offeredPsks w cfg c.nowMs (some ch))[i]? = some q ∧
        x = (q.hash, if q.external then none else
          some (c.nowMs - q.issuedAt, q.ageAdd, UInt32.ofNat (min q.lifetime 604800))) := by
    intro i x hx
    obtain ⟨q, hq, info⟩ := senderPolicy_psk_at hx
    rw [pat i] at hq
    obtain ⟨identity, hid, byId⟩ := Option.bind_eq_some_iff.mp hq
    obtain ⟨q', byId', _, th, _⟩ := each i identity hid
    rw [byId'] at byId
    cases byId
    rw [originAt_info c.nowMs services.suiteHash th] at info
    exact ⟨identity, q, hid, byId', by rw [pat i, hid]; exact byId', (Option.some.inj info).symm⟩
  refine ⟨⟨⟨psksLen.symm, by rw [← lens o eo, psksLen], fun i _ x hx => ?_⟩, fun i origin ho' => ?_⟩,
    fun i x hx => ?_⟩
  · -- PskOfferOk: binder lengths and ticket ages.
    obtain ⟨identity, q, hid, byId, _, rfl⟩ := at_ i x hx
    obtain ⟨q', byId', _, _, _, binderIs, ages⟩ := each i identity hid
    rw [byId'] at byId
    cases byId
    refine ⟨fun b hb => ?_, fun ageMs add life hp => ?_⟩
    · rw [binderIs] at hb
      cases hb
      exact services.hmacLength _ _ _
    · cases hx' : q.external
      · simp only [hx', Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at hp
        obtain ⟨rfl, rfl, rfl⟩ := hp
        simp only [hx', Bool.false_eq_true, ite_false] at ages
        obtain ⟨_, within, _, obf, _⟩ := ages
        have lifeNat : (UInt32.ofNat (min q.lifetime 604800)).toNat = min q.lifetime 604800 := by
          have := Nat.min_le_right q.lifetime 604800
          exact UInt32.toNat_ofNat_of_lt' (by have : UInt32.size = 4294967296 := rfl; omega)
        refine ⟨fun j hj => ?_, ?_, ?_⟩
        · rw [hid] at hj
          cases hj
          rw [obf, obfuscatedAge_eq]
        · rw [lifeNat]; exact within
        · exact Nat.le_trans within (Nat.mul_le_mul_right 1000 (Nat.min_le_right _ _))
      · simp [hx'] at hp
  · -- ClientPskOriginsOk: identities name their origins, and resumed names are valid.
    simp only [pol, senderPolicy, List.getElem?_map] at ho'
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp ho'
    rw [pat i] at hq
    obtain ⟨identity, hid, byId⟩ := Option.bind_eq_some_iff.mp hq
    obtain ⟨q', byId', _, _, _, _, ages⟩ := each i identity hid
    rw [byId'] at byId
    cases byId
    obtain ⟨idEq, mem⟩ := pskByIdentity_identity byId'
    refine ⟨⟨identity, hid, by rw [originAt_identity, idEq]⟩, ?_⟩
    intro t age suite alpn cert isTicket
    cases hx' : q.external
    · simp only [originAt, hx', Bool.false_eq_true, ite_false, Tls.PskOrigin.ticket.injEq] at isTicket
      obtain ⟨_, _, _, _, certEq⟩ := isTicket
      simp only [hx', Bool.false_eq_true, ite_false] at ages
      obtain ⟨_, _, _, _, saved, nameIs⟩ := ages
      obtain ⟨named, hn, getD⟩ := serverName_of ext dec
      exact ⟨named, hn, q, mem, hx', certEq, fun ct => by rw [getD]; exact saved ct,
        by rw [getD]; exact nameIs⟩
    · simp [originAt, hx'] at isTicket
  · -- BindersOk: each binder is the section 4.2.11.2 value.
    obtain ⟨identity, q, hid, byId, hq, rfl⟩ := at_ i x hx
    obtain ⟨q', byId', _, _, _, binderIs, _⟩ := each i identity hid
    rw [byId'] at byId
    cases byId
    rw [binderIs]
    have trunc : w.truncateHello ch =
        Tls.truncateClientHello (Tls.handshakeG.enc (Tls.clientHelloMsg ch)) o.binders := by
      obtain ⟨d, found, decd⟩ := eo
      unfold Codec.truncateHello
      rw [found]
      simp only [Option.bind_some]
      rw [show w.extension .ch 41 d = some (.offeredPsks o) from decd]
      rfl
    have key : pol.binderKey i = derive w k q.hash (extract k q.hash (zeros q.hash) q.secret)
        (if q.external then "ext binder" else "res binder") [] := by
      simp only [pol, senderPolicy, hq]
    simp only [binder, binderTranscript, first, trunc, List.nil_append, key]
    rfl

/-- RFC 8446 section 4.2.10: a client offering early data uses its first
PSK's stored suite, ALPN and limit. -/
theorem SentHello.earlyData {w : Codec} {k : Crypto} {cfg : Config} {c : State} {ch : ClientHello}
    (supported : Supported w k cfg)
    (sent : SentHello w k cfg c.nowMs c ch) (has : Tls.HasExt ch.exts 42) :
    ∃ identity suite alpn limit, Tls.ClientEarlyDataOk
      (senderPolicy w k cfg supported.records c.nowMs (some ch)) ch identity suite alpn limit := by
  have services := supported.records
  have ext := supported.codecExtensions
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, psksOk, _, _, _, early⟩ := sent
  obtain ⟨o, p, eo, firstId, byId, positive, _, hashS, _⟩ := early ((has_iff _ _).mpr has)
  have each := psksOk o eo
  obtain ⟨_, pat⟩ := offeredPsks_of c.nowMs services eo (fun i x hx => by
    obtain ⟨p, byId, _, th, _⟩ := each i x hx
    exact ⟨p, byId, th⟩)
  obtain ⟨first, hfirst, idEq⟩ := Option.map_eq_some_iff.mp firstId
  have at0 : o.identities[0]? = some first := by
    rw [List.head?_eq_getElem?] at hfirst; exact hfirst
  have head : (senderPolicy w k cfg services c.nowMs (some ch)).pskOrigins.head? =
      some (originAt c.nowMs p) := by
    show ((offeredPsks w cfg c.nowMs (some ch)).map (originAt c.nowMs)).head? = _
    rw [List.head?_eq_getElem?, List.getElem?_map, pat 0, at0, Option.bind_some, idEq, byId]
    rfl
  have offered : Tls.OfferedPsksOf ch o := by
    obtain ⟨d, found, decd⟩ := eo
    exact ⟨d, found, (ext.sound .ch 41 d (.offeredPsks o) rfl decd).2.2⟩
  obtain ⟨info, suiteInfo, hashEq⟩ : ∃ info, k.suite p.suite = some info ∧ info.hash = p.hash := by
    obtain ⟨info, h, e⟩ := Option.map_eq_some_iff.mp hashS
    exact ⟨info, h, e⟩
  have suiteHash : Tls.suiteHash p.suite = some p.hash := by
    rw [services.suiteHash _ _ suiteInfo, hashEq]
  have infoIs := originAt_info c.nowMs services.suiteHash (p := p) (fun _ => hashS)
  cases hx : p.external with
  | true =>
    refine ⟨p.identity, p.suite, p.alpn, none, has, originAt c.nowMs p, o, first, head, offered,
      hfirst, by rw [originAt_identity, idEq], by rw [originAt_identity], ?_, ?_⟩
    · simp [originAt, hx, Tls.PskOrigin.EarlyParameters, positive]
    · rw [infoIs]
      exact ⟨_, rfl, suiteHash⟩
  | false =>
    refine ⟨p.identity, p.suite, p.alpn, some (UInt32.ofNat p.earlyLimit), has, originAt c.nowMs p,
      o, first, head, offered, hfirst, by rw [originAt_identity, idEq], by rw [originAt_identity],
      ?_, ?_⟩
    · simp only [originAt, hx, Bool.false_eq_true, ite_false, Tls.PskOrigin.EarlyParameters]
      refine ⟨trivial, trivial, UInt32.ofNat p.earlyLimit,
        ⟨Tls.u32 (UInt32.ofNat p.earlyLimit), ?_, trivial, ?_⟩, rfl⟩
      · simp [Tls.findExt, Tls.ExtType.earlyData]
      · simp [Tls.earlyDataNST, Tls.u32G]
    · rw [infoIs]
      exact ⟨_, rfl, suiteHash⟩

/-- Spec done check 2, sender side: RFC 8446 sections 4.1.2, 4.2 and its
extension sections, 9.2 and 9.3, RFC 6066 section 3 and RFC 7685 section 3.
A first ClientHello the engine sends (its message checks and sender checks
hold, and it is encodable) satisfies the protocol's `Tls.ClientHelloOk` for
the client policy of the engine's configuration. The key shares it sends
come from private values it generated (`SharesGenerated`). -/
theorem SentHello.clientHelloOk {w : Codec} {k : Crypto} {cfg : Config} {c : State}
    {ch : ClientHello} (supported : Supported w k cfg) (shares : SharesGenerated k cfg c)
    (first : c.firstHello = none) (noRetry : c.retry = none)
    (checked : Good (handshakeChecks w k cfg c cfg.side (.clientHello ch)))
    (sent : SentHello w k cfg c.nowMs c ch) (encodable : w.encodable (.clientHello ch)) :
    Tls.ClientHelloOk (senderPolicy w k cfg supported.records c.nowMs (some ch)) ch := by
  have ext := supported.codecExtensions
  have groupServices := supported.groupServices
  have dec := helloChecks_decode checked
  have fact : ∀ (P : Prop) (a : UInt8), (P, a) ∈ handshakeChecks w k cfg c cfg.side (.clientHello ch) →
      P := fun P a h => checked (P, a) h
  have nodup := fact ((extTypes ch.exts).Nodup) 47
    (by simp [handshakeChecks, messageChecks, helloChecks, extChecks])
  have padding := fact (∀ e ∈ ch.exts, e.etype = 21 → Tls.PaddingBody e.data) 47
    (by simp [handshakeChecks, messageChecks, helloChecks, extChecks])
  have has43 := fact (Has ch.exts 43) 70
    (by simp [handshakeChecks, messageChecks, helloChecks, extChecks])
  have versions := fact (∃ vs, ExtIs w ch.exts 43 (.versions vs) ∧ 0x0304 ∈ vs) 70
    (by simp [handshakeChecks, messageChecks, helloChecks, extChecks])
  have compression := fact (ch.legacyCompressionMethods = [0]) 47
    (by simp [handshakeChecks, messageChecks, helloChecks, extChecks])
  have noPsk := fact (¬ Has ch.exts 41 → Has ch.exts 13 ∧ Has ch.exts 10) 109
    (by simp [handshakeChecks, messageChecks, helloChecks, extChecks])
  have groupsShares := fact (Has ch.exts 10 ↔ Has ch.exts 51) 109
    (by simp [handshakeChecks, messageChecks, helloChecks, extChecks])
  have pskModes := fact (Has ch.exts 41 → Has ch.exts 45) 109
    (by simp [handshakeChecks, messageChecks, helloChecks, extChecks])
  have pskLast := fact (Has ch.exts 41 → ch.exts.getLast?.map Tls.Extension.etype = some 41) 47
    (by simp [handshakeChecks, messageChecks, helloChecks, extChecks])
  have sent' := sent
  obtain ⟨version, _, session, _, suites, noCookie, _, versionsOnly, groupsIn, sigsOk, certSigsOk,
    sharesOk, _, _, namesOk, bodies, early⟩ := sent'
  have psk := fun o (ho : Tls.OfferedPsksOf ch o) => SentHello.pskOffer supported first checked sent ho
  refine ⟨by rw [version]; rfl, by simpa [Tls.Body.syn] using encodable.1, session, compression,
    suites, ?_, nodup, fun h => pskLast ((has_iff _ _).mpr h), fun e he =>
    ⟨(bodyValid_ch (bodies e he)).1, (bodyValid_ch (bodies e he)).2, bodies e he⟩, ?_,
    fun h => ?_, by rw [← has_iff, ← has_iff]; exact groupsShares, fun hw => ?_,
    fun h => (has_iff _ _).mp (pskModes ((has_iff _ _).mpr h)), fun h => ?_,
    fun h => noCookie noRetry ((has_iff _ _).mpr h), fun gs hgs => groupsIn gs (groups_of_proto ext dec hgs),
    fun ks hks => ?_, fun ss hss => ?_, fun ss hss => ?_, fun o ho => (psk o ho).1,
    fun h => SentHello.earlyData supported sent h, fun o ho => (psk o ho).2,
    fun ns hns => namesOk ns (names_of_proto ext dec hns), padding⟩
  · -- the extension block is present
    cases hx : ch.extensions with
    | none => simp [Has, findExt, Tls.ClientHello.exts, hx] at has43
    | some _ => rfl
  · -- supported_versions lists exactly TLS 1.3
    obtain ⟨vs, evs, mem⟩ := versions
    have exact13 := versionsOnly vs evs
    subst exact13
    exact ⟨[0x0304], ExtIs.proto ext evs rfl (fun _ pv => pv.2.2), by decide, by simp [Tls.Version.tls13]⟩
  · have both := noPsk (fun h' => h ((has_iff _ _).mp h'))
    exact ⟨(has_iff _ _).mp both.1, (has_iff _ _).mp both.2⟩
  · have none41 : ¬ Has ch.exts 41 := by
      simp only [senderPolicy, Option.bind_some, Option.isNone_iff_eq_none] at hw
      simp [Has, hw]
    exact (has_iff _ _).mp (noPsk none41).1
  · obtain ⟨o, p, eo, _⟩ := early ((has_iff _ _).mpr h)
    exact (has_iff _ _).mp eo.has
  · obtain ⟨nd, ⟨gs, egs, sub⟩, each, _⟩ := sharesOk ks (shares_of_proto ext dec hks)
    refine ⟨nd, ⟨gs, ExtIs.proto ext egs rfl (fun _ pv => pv.2.2), sub⟩, fun e he => ?_⟩
    obtain ⟨secret, mem, pub, _⟩ := each e he
    obtain ⟨gIn, seed, hs⟩ := shares _ mem
    simp only at gIn hs
    rw [← pub, hs]
    exact (groupServices e.group gIn).2.1 seed
  · obtain ⟨each, order⟩ := sigsOk ss (schemes_of_proto ext dec (Or.inl rfl) hss)
    refine ⟨fun s hs => ⟨List.mem_append.mpr (each s hs).1, unallocated_sound (each s hs).2⟩,
      fun i j lt s t hs ht ls => legacy_of_sha1 (order i j s t lt hs ht (sha1_of_legacy ls))⟩
  · obtain ⟨each, order⟩ := certSigsOk ss (schemes_of_proto ext dec (Or.inr rfl) hss)
    refine ⟨fun s hs => ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (each s hs).1)), unallocated_sound (each s hs).2⟩,
      fun i j lt s t hs ht ls => legacy_of_sha1 (order i j s t lt hs ht (sha1_of_legacy ls))⟩

#print axioms SentHello.clientHelloOk

/-- The hypotheses of `SentHello.clientHelloOk` are met: the accepted client
handshake `HandshakeExample` sends its first ClientHello from state
`shared`, whose one key share was generated from a seed for group 29. -/
theorem HandshakeExample.clientHelloOk :
    Tls.ClientHelloOk (senderPolicy HandshakeExample.codec HandshakeExample.crypto
      HandshakeExample.config HandshakeExample.supported.records HandshakeExample.shared.nowMs
      (some HandshakeExample.clientHello)) HandshakeExample.clientHello := by
  apply SentHello.clientHelloOk HandshakeExample.supported
  · intro p hp
    simp only [HandshakeExample.shared, HandshakeExample.start, List.mem_singleton] at hp
    subst hp
    exact ⟨by simp [HandshakeExample.config], List.replicate 64 0, rfl⟩
  · rfl
  · rfl
  · exact HandshakeExample.sendChecks.1
  · exact HandshakeExample.sendChecks.2.1
  · dsimp only [Codec.encodable, Tls.Body.syn, Tls.clientHelloG, Tls.extsG,
      Tls.listVec, Tls.extensionG, Tls.Bound.Holds]
    simp +decide [HandshakeExample.clientHello, HandshakeExample.publicValue]

#print axioms HandshakeExample.clientHelloOk

/-- Spec done check 2, sender side, for every reachable state: when a
reachable engine sends its first ClientHello (no earlier hello, no
HelloRetryRequest), that hello meets `Tls.ClientHelloOk` for the policy of
its configuration. -/
theorem Reachable.clientHelloOk {w : Codec} {k : Crypto} {cfg : Config} {e : Endpoint}
    (supported : Supported w k cfg) (reach : Reachable w k cfg e) {ch : ClientHello} {d : State}
    {effects : List Effect} (step : Step w k cfg e.connection (.send (.clientHello ch)) d effects)
    (first : e.connection.firstHello = none) (noRetry : e.connection.retry = none) :
    Tls.ClientHelloOk
      (senderPolicy w k cfg supported.records e.connection.nowMs (some ch)) ch := by
  cases step with
  | send _ _ _ _ _ _ _ _ checked sent encodable _ =>
    exact SentHello.clientHelloOk supported reach.sharesGenerated first noRetry checked sent encodable

#print axioms Reachable.clientHelloOk

end TlsEngine
