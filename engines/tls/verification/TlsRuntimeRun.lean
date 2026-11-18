import TlsSenderPolicy

/-! # Every engine run satisfies `Tls.RuntimeTraceOk`

The theorem `LabeledRun.refines`: for every run of the TLS engine, every
labeling of its steps, every prefix and both values of the transport-reuse
flag, the protocol trace of that prefix satisfies the protocol
specification's `Tls.RuntimeTraceOk`, from the engine's own role, for the
client policy of the engine's configuration (`senderPolicy`, the same
policy the ClientHello bridges use). The one hypothesis on the
configuration, `PskLimits`, says configured ticket PSKs keep their
max_early_data_size within the 32-bit field it came from. -/

namespace TlsEngine

noncomputable section

local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-! ## The first offered PSK alone, as a client policy

`clientPolicy` lists only the first offered PSK's origin and offers no
parameters. The refinement no longer uses it (it uses `senderPolicy`); it
stays with its early-data theorem `ClientEarlyDataOk_of_offer`. -/

/-- The mandatory-to-implement floor of RFC 8446 section 9.1. -/
def mtiImplementation : Tls.Implementation where
  suites := [Tls.Suite.aes128GcmSha256]
  groups := [Tls.Group.secp256r1]
  cvSchemes := [Tls.Sig.rsaPssRsaeSha256, Tls.Sig.ecdsaSecp256r1Sha256]
  certSchemes := [Tls.Sig.rsaPkcs1Sha256, Tls.Sig.rsaPssRsaeSha256, Tls.Sig.ecdsaSecp256r1Sha256]
  mtiSuite := by simp
  mtiGroup := by simp
  mtiCv := by simp
  mtiCert := by simp

/-- The origins the policy lists: the first offered PSK, when its origin has
TLS 1.3 hash information. -/
def originsFor (w : Codec) (cfg : Config) (head : Option ClientHello) : List Tls.PskOrigin :=
  match head.bind (earlyPsk w cfg) with
  | some p => if ((originOf p).info).isSome then [originOf p] else []
  | none => []

/-- The protocol's client policy for the client whose first ClientHello is
`head`. Only `pskOrigins` is read by `RuntimeTraceOk`: its head is the PSK
whose keys protect early data (RFC 8446 section 4.2.10). The remaining
fields describe no offer and are not read by the runtime relation. -/
def clientPolicy (w : Codec) (cfg : Config) (head : Option ClientHello) : Tls.ClientPolicy where
  impl := mtiImplementation
  suites := []
  groups := []
  sigSchemes := []
  suitesSupported := fun _ h => by cases h
  groupsSupported := fun _ h => by cases h
  sigSchemesSupported := fun _ h => by cases h
  cachedSessionId := none
  wantsCertAuth := true
  psks := (originsFor w cfg head).filterMap Tls.PskOrigin.info
  pskOrigins := originsFor w cfg head
  pskOriginsMatch := by
    unfold originsFor
    split
    · split
      · rename_i isSome
        obtain ⟨info, h⟩ := Option.isSome_iff_exists.mp isSome
        refine ⟨by simp [h], ?_⟩
        intro i p hp
        cases i with
        | zero => simp at hp; subst hp; simp [h]
        | succ i => simp at hp
      · exact ⟨rfl, fun i p hp => by simp at hp⟩
    · exact ⟨rfl, fun i p hp => by simp at hp⟩
  certificateValidForName := fun _ _ => True
  binderKey := fun _ => []
  fns := fun h => ⟨fun _ => List.replicate h.length 0, fun _ _ => List.replicate h.length 0,
    fun _ _ _ n => List.replicate n 0⟩
  fnsValid := fun h => ⟨fun _ => by simp, fun _ _ => by simp, fun _ _ _ _ _ => by simp⟩
  transport := cfg.transport

/-! ## The first ClientHello's offer survives failure -/

/-- What the protocol's early-data clause needs of a client's first hello. -/
def OfferAt (w : Codec) (k : Crypto) (cfg : Config) (tr : List Tls.RuntimeStep) : Prop :=
  ∀ ch, Tls.headHello tr = some ch → cfg.side = .client → EarlyOffer w k cfg ch

/-- A handshake event a client did not send: server messages. -/
def Obs.ServerSide : Obs → Prop
  | .handshake e => e.fromServer = true
  | _ => True

theorem headHello_pushAll {s : List Bytes} :
    ∀ {obs : List Obs} {tr : List Tls.RuntimeStep}, (∀ o ∈ obs, o.ServerSide) →
      Tls.headHello (pushAll s tr obs) = Tls.headHello tr
  | [], _, _ => rfl
  | o :: rest, tr, side => by
    rw [pushAll_cons, headHello_pushAll (fun o' m => side o' (List.mem_cons_of_mem _ m))]
    have here := side o List.mem_cons_self
    unfold Tls.headHello
    unfold push
    unfold Tls.runtimeHistory
    rw [List.filterMap_append]
    unfold Tls.historyClientHellos
    rw [List.filterMap_append, List.head?_append]
    cases h : (Tls.historyClientHellos (Tls.runtimeHistory tr)).head? with
    | some ch => simp only [Tls.historyClientHellos, Tls.runtimeHistory] at h; simp [h]
    | none =>
      simp only [Tls.historyClientHellos, Tls.runtimeHistory] at h
      rw [h]
      cases o <;> simp [Obs.steps, Obs.event]
      rename_i e
      obtain ⟨from_, body⟩ := e
      simp only [Obs.ServerSide] at here
      subst here
      cases body <;> rfl

/-- A handshake event the local endpoint did not send: the peer's messages. -/
def Obs.FromPeer (cfg : Config) : Obs → Prop
  | .handshake e => e.fromServer = !fromServerOf cfg
  | _ => True

theorem Obs.FromPeer.serverSide {cfg : Config} {o : Obs} (h : o.FromPeer cfg)
    (client : cfg.side = .client) : o.ServerSide := by
  cases o <;> simp_all [Obs.FromPeer, Obs.ServerSide, fromServerOf]

theorem committedObs_fromPeer {w : Codec} {cfg : Config} {c : State} {m : Body} :
    ∀ o ∈ committedObs w cfg c cfg.side.peer m, o.FromPeer cfg := by
  intro o mem
  unfold committedObs at mem
  rcases List.mem_cons.mp mem with rfl | mem
  · cases h : cfg.side <;> simp [Obs.FromPeer, messageEvent, fromServerOf, h, Side.peer]
  · unfold messageObs at mem
    cases m <;> (repeat' split at mem) <;> simp at mem <;>
      (try rcases mem with rfl | rfl) <;> trivial

theorem AbortL.fromPeer {w : Codec} {k : Crypto} {cfg : Config} {c d : State} {a : UInt8}
    {effects : List Effect} {obs : List Obs} (h : AbortL w k cfg c a d effects obs) :
    ∀ o ∈ obs, o.FromPeer cfg := by
  cases h <;> simp [Obs.FromPeer]

theorem ConsumeL.fromPeer {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {bytes : Bytes} {effects : List Effect} {obs : List Obs}
    (h : ConsumeL w k cfg c bytes d effects obs work) : ∀ o ∈ obs, o.FromPeer cfg := by
  induction h with
  | empty => simp
  | «prefix» => simp
  | message _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    intro o mem
    rcases List.mem_append.mp mem with mem | mem
    · exact committedObs_fromPeer o mem
    · exact ih o mem
  | malformed _ _ _ _ _ _ _ _ _ abort => exact abort.fromPeer
  | unknown _ _ _ _ _ _ _ _ _ abort => exact abort.fromPeer
  | rejected _ _ _ _ _ _ _ _ _ _ _ _ abort => exact abort.fromPeer
  | boundary _ _ _ _ _ _ _ _ _ _ _ _ abort => exact abort.fromPeer
  | optional _ _ _ _ _ _ _ _ _ _ _ _ abort => exact abort.fromPeer

theorem DeliverL.fromPeer {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {kind : UInt8} {bytes : Bytes} {effects : List Effect} {obs : List Obs}
    (h : DeliverL w k cfg c kind bytes d effects obs) : ∀ o ∈ obs, o.FromPeer cfg := by
  cases h with
  | handshake _ _ _ _ _ _ _ consumed => exact consumed.fromPeer
  | rejected _ _ _ _ _ _ _ _ abort => exact abort.fromPeer
  | _ => simp [Obs.FromPeer]

theorem ReceiveRecordL.fromPeer {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {r : TLSPlaintext} {effects : List Effect} {obs : List Obs}
    (h : ReceiveRecordL w k cfg c r d effects obs) : ∀ o ∈ obs, o.FromPeer cfg := by
  cases h with
  | plain _ _ _ _ _ _ _ delivered => exact delivered.fromPeer
  | encrypted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ delivered => exact delivered.fromPeer
  | handshakeAlert _ _ _ _ _ _ _ _ _ _ _ _ _ _ delivered => exact delivered.fromPeer
  | badHeader _ _ _ _ _ _ _ abort => exact abort.fromPeer
  | badMac _ _ _ _ _ _ _ _ _ _ _ _ abort => exact abort.fromPeer
  | badHandshakeAlert _ _ _ _ _ _ _ _ _ _ _ _ _ abort => exact abort.fromPeer
  | badInner _ _ _ _ _ _ _ _ _ _ _ _ abort => exact abort.fromPeer
  | skipExceeded _ _ _ _ _ _ _ _ abort => exact abort.fromPeer
  | exhausted _ _ _ _ _ abort => exact abort.fromPeer
  | _ => simp [Obs.FromPeer]

theorem AbortL.serverSide {w : Codec} {k : Crypto} {cfg : Config} {c d : State} {a : UInt8}
    {effects : List Effect} {obs : List Obs} (h : AbortL w k cfg c a d effects obs) :
    ∀ o ∈ obs, o.ServerSide := by
  cases h <;> simp [Obs.ServerSide]

theorem ReceiveRecordL.serverSide {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {r : TLSPlaintext} {effects : List Effect} {obs : List Obs}
    (h : ReceiveRecordL w k cfg c r d effects obs) (client : cfg.side = .client) :
    ∀ o ∈ obs, o.ServerSide :=
  fun o mem => (h.fromPeer o mem).serverSide client

/-- A client step that ends failed, or starts failed, sends no handshake
message of its own: only local sends carry a client hello, and they never
fail. -/
theorem StepL.serverSide {w : Codec} {k : Crypto} {cfg : Config} {c d : State} {input : Input}
    {effects : List Effect} {obs : List Obs} (step : StepL w k cfg c input d effects obs)
    (client : cfg.side = .client) (failed : d.failed = true) :
    ∀ o ∈ obs, o.ServerSide := by
  cases step with
  | receive _ _ _ _ _ _ _ _ _ received => exact received.serverSide client
  | malformedRecord _ _ _ _ _ _ _ _ _ abort => exact abort.serverSide
  | send sent m phase _ running _ _ _ _ _ _ chunks _ _ _ emit =>
    have ok := emit.preserve (fun s => s.failed = false) (fun _ _ h => h)
      (by rw [commit_failed, (chunks.sameView).failed, running])
    rw [ok] at failed; cases failed
  | sendFlight planned sent _ _ _ _ running _ _ flight _ _ _ _ emit =>
    have ok := emit.preserve (fun s => s.failed = false) (fun _ _ h => h)
      (show (sentFlight c planned sent).failed = false by
        change planned.failed = false; rw [flight.notFailed, running])
    rw [ok] at failed; cases failed
  | abortNegotiation _ _ _ _ _ _ abort => exact abort.serverSide
  | invalidSelectedBinder _ _ _ _ _ _ _ _ _ _ _ _ _ abort => exact abort.serverSide
  | invalidSelectedBinderFlight _ _ _ _ _ _ _ _ _ _ _ _ _ abort => exact abort.serverSide
  | internalFailure _ _ _ _ abort => exact abort.serverSide
  | tick =>
    intro o mem
    unfold tickObs at mem
    simp only [List.mem_map] at mem
    obtain ⟨_, _, rfl⟩ := mem
    trivial
  | transportFailure =>
    intro o mem
    split at mem <;> simp at mem
    rcases mem with rfl | rfl <;> trivial
  | _ => simp_all [Obs.ServerSide]

theorem LabeledRun.agree {w : Codec} {k : Crypto} {cfg : Config} (r : LabeledRun w k cfg)
    (pskLimits : PskLimits cfg) : ∀ n, Agree w k cfg (r.states n) (r.trace n)
  | 0 => by
    rw [r.initial]
    exact Agree.start w k cfg cfg.startTimeMs
  | n + 1 => (r.labeled n).agree (LabeledRun.agree r pskLimits n) r.supported pskLimits

theorem LabeledRun.offer {w : Codec} {k : Crypto} {cfg : Config} (r : LabeledRun w k cfg)
    (pskLimits : PskLimits cfg) : ∀ n, OfferAt w k cfg (r.trace n)
  | 0 => fun ch h => by
    simp [LabeledRun.trace, Tls.headHello, Tls.runtimeHistory, Tls.historyClientHellos] at h
  | n + 1 => by
    intro ch head client
    have agree := r.agree pskLimits (n + 1)
    cases hf : (r.states (n + 1)).failed
    · have run := agree.running hf
      exact run.firstOffer ch (run.firstHello.trans head) client
    · have same := headHello_pushAll (s := secretsOf (r.states (n + 1)))
        ((r.labeled n).serverSide client hf) (tr := r.trace n)
      exact LabeledRun.offer r pskLimits n ch (same.symm.trans head) client

/-! ## The refinement -/

theorem earlyPsk_of_offer {w : Codec} {cfg : Config} {ch : ClientHello} {o : Tls.OfferedPsks}
    {p : Psk} (ext : ExtIs w ch.exts 41 (.offeredPsks o))
    (first : o.identities.head?.map Tls.PskIdentity.identity = some p.identity)
    (byId : pskByIdentity cfg p.identity = some p) : earlyPsk w cfg ch = some p := by
  obtain ⟨bytes, found, decoded⟩ := ext
  obtain ⟨identity, head, idEq⟩ := Option.map_eq_some_iff.mp first
  unfold earlyPsk selectedIdentity
  rw [found]
  simp only [Option.bind_some]
  rw [show w.extension .ch 41 bytes = some (.offeredPsks o) from decoded]
  cases hl : o.identities with
  | nil => rw [hl] at head; cases head
  | cons x xs =>
    rw [hl] at head
    simp only [List.head?_cons, Option.some.injEq] at head
    subst head
    dsimp only
    rw [hl]
    simp only [List.getElem?_cons_zero, Option.bind_some]
    rw [idEq]
    exact byId

theorem ClientEarlyDataOk_of_offer {w : Codec} {k : Crypto} {cfg : Config} {ch : ClientHello}
    (supported : Supported w k cfg) (offer : EarlyOffer w k cfg ch)
    (has : Tls.HasExt ch.exts 42) :
    ∃ identity suite alpn, Tls.ClientEarlyDataOk (clientPolicy w cfg (some ch)) ch identity suite
      alpn ((earlyPsk w cfg ch).bind limitOf) := by
  have ext : CodecExtensions w := supported.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have services : RecordServicesOk w k := supported.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨o, p, extIs, first, byId, positive, member, hash⟩ := offer.2.1 ((has_iff _ _).mpr has)
  have pskIs := earlyPsk_of_offer extIs first byId
  obtain ⟨info, suiteInfo, hashEq⟩ : ∃ info, k.suite p.suite = some info ∧ info.hash = p.hash := by
    cases h : k.suite p.suite with
    | none => rw [h] at hash; cases hash
    | some info => rw [h] at hash; exact ⟨info, rfl, by simpa using hash⟩
  have suiteHash := services.suiteHash _ _ suiteInfo
  have offeredPsks : Tls.OfferedPsksOf ch o := by
    obtain ⟨bytes, found, decoded⟩ := extIs
    have parses := ext.sound .ch 41 bytes (.offeredPsks o) rfl decoded
    exact ⟨bytes, found, parses.2.2⟩
  obtain ⟨identity, head, idEq⟩ := Option.map_eq_some_iff.mp first
  cases hx : p.external with
  | true =>
    have origin : originOf p =
        .external p.identity (some p.hash) p.suite p.alpn (decide (0 < p.earlyLimit)) := by
      simp [originOf, hx]
    have infoSome : ((originOf p).info).isSome := by rw [origin]; simp [Tls.PskOrigin.info]
    have limitNone : (earlyPsk w cfg ch).bind limitOf = none := by rw [pskIs]; simp [limitOf, hx]
    rw [limitNone]
    refine ⟨p.identity, p.suite, p.alpn, has, originOf p, o, identity, ?_, offeredPsks, head,
      ?_, ?_, ?_, ?_⟩
    · simp [clientPolicy, originsFor, pskIs, infoSome]
    · rw [origin, idEq]; rfl
    · rw [origin]; rfl
    · rw [origin]; simp [Tls.PskOrigin.EarlyParameters, positive]
    · rw [origin]
      exact ⟨(p.hash, none), by simp [Tls.PskOrigin.info], by rw [suiteHash, hashEq]⟩
  | false =>
    have origin : originOf p = .ticket ⟨UInt32.ofNat p.lifetime, p.ageAdd, [], p.identity,
        [⟨42, Tls.u32 (UInt32.ofNat p.earlyLimit)⟩]⟩ 0 p.suite p.alpn
        ((p.certificateChain.head?).getD []) := by
      simp [originOf, hx]
    have infoSome : ((originOf p).info).isSome := by
      rw [origin]; simp [Tls.PskOrigin.info, suiteHash]
    have limitSome : (earlyPsk w cfg ch).bind limitOf = some (UInt32.ofNat p.earlyLimit) := by
      rw [pskIs]; simp [limitOf, hx]
    rw [limitSome]
    refine ⟨p.identity, p.suite, p.alpn, has, originOf p, o, identity, ?_, offeredPsks, head,
      ?_, ?_, ?_, ?_⟩
    · simp [clientPolicy, originsFor, pskIs, infoSome]
    · rw [origin, idEq]; rfl
    · rw [origin]; rfl
    · rw [origin]
      refine ⟨rfl, rfl, UInt32.ofNat p.earlyLimit, ⟨Tls.u32 (UInt32.ofNat p.earlyLimit), ?_, trivial, ?_⟩, rfl⟩
      · simp [Tls.findExt, Tls.ExtType.earlyData]
      · simp [Tls.earlyDataNST, Tls.u32G]
    · rw [origin]
      exact ⟨(info.hash, some (0, p.ageAdd, UInt32.ofNat p.lifetime)),
        by simp [Tls.PskOrigin.info, suiteHash], by simp [suiteHash]⟩

/-- RFC 8446 section 4.2.10, for the client policy of the configuration: a
client whose first ClientHello offers early data uses its first PSK's
stored suite, ALPN and limit. This holds for the policy at every time
`now`, since a ticket's age does not enter its early-data parameters. -/
theorem EarlyOffer.earlyData {w : Codec} {k : Crypto} {cfg : Config} {ch : ClientHello}
    (supported : Supported w k cfg) (offer : EarlyOffer w k cfg ch)
    (has : Tls.HasExt ch.exts 42) (now : Nat) :
    ∃ identity suite alpn, Tls.ClientEarlyDataOk
      (senderPolicy w k cfg supported.records now (some ch)) ch identity suite alpn
      ((earlyPsk w cfg ch).bind limitOf) := by
  have ext : CodecExtensions w := supported.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have services := supported.records
  obtain ⟨o, p, eo, firstId, byId, positive, _, hashS⟩ := offer.2.1 ((has_iff _ _).mpr has)
  obtain ⟨_, pat⟩ := offeredPsks_of now services eo (offer.2.2 o eo)
  obtain ⟨first, hfirst, idEq⟩ := Option.map_eq_some_iff.mp firstId
  have at0 : o.identities[0]? = some first := by
    rw [List.head?_eq_getElem?] at hfirst; exact hfirst
  have head : (senderPolicy w k cfg services now (some ch)).pskOrigins.head? =
      some (originAt now p) := by
    show ((offeredPsks w cfg now (some ch)).map (originAt now)).head? = _
    rw [List.head?_eq_getElem?, List.getElem?_map, pat 0, at0, Option.bind_some, idEq, byId]
    rfl
  have offered : Tls.OfferedPsksOf ch o := by
    obtain ⟨d, found, decd⟩ := eo
    exact ⟨d, found, (ext.sound .ch 41 d (.offeredPsks o) rfl decd).2.2⟩
  have pskIs := earlyPsk_of_offer eo firstId byId
  obtain ⟨info, suiteInfo, hashEq⟩ : ∃ info, k.suite p.suite = some info ∧ info.hash = p.hash := by
    obtain ⟨info, h, e⟩ := Option.map_eq_some_iff.mp hashS
    exact ⟨info, h, e⟩
  have suiteHash : Tls.suiteHash p.suite = some p.hash := by
    rw [services.suiteHash _ _ suiteInfo, hashEq]
  have infoIs := originAt_info now services.suiteHash (p := p) (fun _ => hashS)
  cases hx : p.external with
  | true =>
    have limitNone : (earlyPsk w cfg ch).bind limitOf = none := by rw [pskIs]; simp [limitOf, hx]
    rw [limitNone]
    refine ⟨p.identity, p.suite, p.alpn, has, originAt now p, o, first, head, offered,
      hfirst, by rw [originAt_identity, idEq], by rw [originAt_identity], ?_, ?_⟩
    · simp [originAt, hx, Tls.PskOrigin.EarlyParameters, positive]
    · rw [infoIs]
      exact ⟨_, rfl, suiteHash⟩
  | false =>
    have limitSome : (earlyPsk w cfg ch).bind limitOf = some (UInt32.ofNat p.earlyLimit) := by
      rw [pskIs]; simp [limitOf, hx]
    rw [limitSome]
    refine ⟨p.identity, p.suite, p.alpn, has, originAt now p, o, first, head, offered,
      hfirst, by rw [originAt_identity, idEq], by rw [originAt_identity], ?_, ?_⟩
    · simp only [originAt, hx, Bool.false_eq_true, ite_false, Tls.PskOrigin.EarlyParameters]
      refine ⟨trivial, trivial, UInt32.ofNat p.earlyLimit,
        ⟨Tls.u32 (UInt32.ofNat p.earlyLimit), ?_, trivial, ?_⟩, rfl⟩
      · simp [Tls.findExt, Tls.ExtType.earlyData]
      · simp [Tls.earlyDataNST, Tls.u32G]
    · rw [infoIs]
      exact ⟨_, rfl, suiteHash⟩

/-- Spec done check 2, the runtime relation. Every labeled run of the engine,
at every prefix, satisfies the protocol specification's `RuntimeTraceOk`
from its own role, for the client policy of its configuration
(`senderPolicy`, the policy `SentHello.clientHelloOk` uses) at any time
`now`. Every run has a labeling (`Run.labeled`) and every labeled step is
an engine step (`StepL.step`). -/
theorem LabeledRun.refines {w : Codec} {k : Crypto} {cfg : Config} (r : LabeledRun w k cfg)
    (pskLimits : PskLimits cfg) (n : Nat) (transportContinues : Bool) (now : Nat) :
    Tls.RuntimeTraceOk (fromServerOf cfg) transportContinues
      (senderPolicy w k cfg r.supported.records now (Tls.headHello (r.trace n))) (r.trace n) := by
  have agree := r.agree pskLimits n
  have offer := r.offer pskLimits n
  rw [Tls.runtimeTraceOk_iff]
  refine ⟨agree.facts.local_ _ _, ?_⟩
  cases head : Tls.headHello (r.trace n) with
  | none =>
    refine ⟨false, none, ?_, fun _ => rfl, fun h => (by cases h), ?_⟩
    · simp only [Bool.false_eq_true, false_iff, not_and, not_exists]
      intro _ ch h
      unfold Tls.headHello at head
      rw [head] at h
      cases h
    · exact agree.facts.wire false none (fun ch h => by rw [head] at h; cases h)
  | some ch =>
    refine ⟨(fixedBy w cfg ch).1, (fixedBy w cfg ch).2, ?_, ?_, ?_, ?_⟩
    · unfold fixedBy fromServerOf
      unfold Tls.headHello at head
      split
      · rename_i cond
        simp only [true_iff]
        exact ⟨by simp [cond.1], ch, head, cond.2⟩
      · rename_i cond
        simp only [Bool.false_eq_true, false_iff, not_and, not_exists]
        intro fs ch' h has
        rw [head] at h
        cases h
        apply cond
        refine ⟨?_, has⟩
        cases hs : cfg.side
        · rfl
        · simp [hs] at fs
    · unfold fixedBy; split <;> simp
    · intro early
      unfold fixedBy at early
      split at early
      · rename_i cond
        obtain ⟨identity, suite, alpn, ok⟩ :=
          EarlyOffer.earlyData r.supported (offer ch head cond.1) cond.2 now
        refine ⟨ch, identity, suite, alpn, by unfold Tls.headHello at head; exact head, ?_⟩
        unfold fixedBy
        simp only [cond, and_self, ite_true]
        exact ok
      · cases early
    · exact agree.facts.wire _ _ (fun ch' h => by rw [head] at h; cases h; rfl)

#print axioms LabeledRun.refines

/-- The hypotheses are met by the complete accepted client handshake of
`HandshakeExample`: it has a labeling, its configuration meets `PskLimits`,
and each prefix of its protocol trace satisfies `RuntimeTraceOk`. -/
theorem HandshakeExample.runtime_refines :
    ∃ r : LabeledRun HandshakeExample.codec HandshakeExample.crypto HandshakeExample.config,
      r.toRun = HandshakeExample.acceptedRun ∧
      ∀ n transportContinues now, Tls.RuntimeTraceOk (fromServerOf HandshakeExample.config)
        transportContinues
        (senderPolicy HandshakeExample.codec HandshakeExample.crypto HandshakeExample.config
          HandshakeExample.supported.records now (Tls.headHello (r.trace n)))
        (r.trace n) := by
  obtain ⟨r, hr⟩ := HandshakeExample.acceptedRun.labeled
  have limits : PskLimits HandshakeExample.config := fun p m => by
    simp [HandshakeExample.config] at m
  exact ⟨r, hr, fun n tc now => r.refines limits n tc now⟩

#print axioms HandshakeExample.runtime_refines

end

end TlsEngine
