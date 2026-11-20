import SshRefines.View

/-! # Whole steps of the translated engine are spec transitions

For each input proved here: from any state related to a spec state, the
translated `step` returns normally. When it returns an observation, the spec
has a `Transition` with that observation to a state the new translated state
is related to; when it returns none (the spec has no step), the state is
unchanged. The world's methods are taken at their contracts (`Laws`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

open RingProofs View

variable {B N M A W : Type}

/-- RFC 4253 sections 8.1-8.2: the prime of a fixed group (group one is Oakley
group two despite its SSH name). -/
def groupPrime : world.Group → Nat
  | .One => Ssh.oakleyGroup2Prime
  | .Fourteen => Ssh.oakleyGroup14Prime

/-- RFC 4253 sections 7.2, 8, RFC 8268 section 3: the hash a method names. -/
def hashAlg : world.HashAlg → Ssh.HashAlg
  | .Sha1 => .sha1
  | .Sha256 => .sha256

/-- The method of the translation as the spec's. -/
def kexMethod : world.Kex → SshSpec.Kex
  | .Group1Sha1 => .group1Sha1
  | .Group14Sha1 => .group14Sha1
  | .Group14Sha256 => .group14Sha256

/-- RFC 4253 section 8: the private exponent `y` of draw `draw` of this
connection, for the group order q = (p - 1) / 2. -/
def exponent (c : SshSpec.Config) (g : world.Group) (draw : Std.U64) : Nat :=
  c.crypto.exponent c.connection draw.val ((groupPrime g - 1) / 2)

/-- RFC 4253 sections 7.2 and 8: a hashed or signed field as the spec's; a
method name is a string. -/
def field (m : Model B N M A) : world.Field B N → SshSpec.Field
  | .Str b => .string (m.bytes b)
  | .Mpint n => .mpint (m.num n)
  | .Byte x => .byte (u8 x)
  | .Raw b => .raw (m.bytes b)
  | .Name x => .string (method x)

/-- A byte string fits in memory (owner decision 1: machine limits). -/
abbrev Fits (l : Ssh.Bytes) : Prop := l.length ≤ Usize.max

/-- The algorithm names of a negotiated record fit in memory. -/
def NegotiatedFits (n : Ssh.Negotiated) : Prop :=
  Fits n.kex ∧ Fits n.hostKey ∧ Fits n.encC2S ∧ Fits n.encS2C ∧ Fits n.macC2S ∧
    Fits n.macS2C ∧ Fits n.compC2S ∧ Fits n.compS2C

/-- What each method of the world, the account store and the byte type
computes: the configuration's function of the modeled arguments (the doc
comment of each method in `src/world.rs` names it), read through the model.
One field per method. A method that returns a byte string the configuration
computes from its arguments returns it whenever it fits in memory (`Fits`):
no buffer holds more, so the machine limits of owner decision 1 decide the
rest. -/
structure Laws (bi : world.Bytes B) (wi : world.World W B N M) (ai : world.Accounts A B)
    (m : Model B N M A) (c : SshSpec.Config) (w : W) : Prop where
  -- `Bytes`
  empty : ∃ e, bi.empty = ok e ∧ m.bytes e = []
  -- A clone is a second handle to the same value.
  cloneBytes : ∀ b, bi.corecloneCloneInst.clone b = ok b
  -- A byte value is read as a slice of its bytes: a buffer's length fits in
  -- memory (`bytes_fit`).
  asRef : ∀ b,
    ∃ sl, bi.coreconvertAsRefSelfSliceU8Inst.as_ref b = ok sl ∧ sl.val.map u8 = m.bytes b
  -- A range within the bytes (the trait's documented domain): a range-sharing
  -- byte type need not answer outside it.
  part : ∀ b (start stop : Std.Usize), start.val ≤ stop.val → stop.val ≤ (m.bytes b).length →
    ∃ p, bi.part b start stop = ok p ∧
      m.bytes p = ((m.bytes b).drop start.val).take (stop.val - start.val)
  -- `World`: identification and key exchange (RFC 4253 sections 4.2, 7, 8)
  identification : ∃ v, wi.identification w = ok v ∧ ident m v = c.identification
  identValid : ∀ v, wi.ident_valid w v = ok (c.codec.identificationValid (ident m v))
  identBody : ∀ v, Fits (c.codec.identificationBody (ident m v)) → ∃ b,
    wi.ident_body w v = ok b ∧ m.bytes b = c.codec.identificationBody (ident m v)
  offer : ∀ e : Std.U64, ∃ k, wi.offer w e = ok k ∧ kex m k = c.offer e.val
  cookie : ∀ i : Std.U64, ∃ b, wi.cookie w i = ok b ∧ m.bytes b = c.crypto.cookie c.connection i.val
  kexPayload : ∀ k, Fits (c.codec.kexPayload (kex m k)) → ∃ b,
    wi.kex_payload w k = ok b ∧ m.bytes b = c.codec.kexPayload (kex m k)
  hostKey : ∀ (e : Std.U64) alg, Fits (c.hostKey e.val (m.bytes alg)) → ∃ b,
    wi.host_key w e alg = ok b ∧ m.bytes b = c.hostKey e.val (m.bytes alg)
  dhPublic : ∀ g draw, ∃ x, wi.dh_public w g draw = ok x ∧
    m.num x = c.crypto.modPow 2 (exponent c g draw) (groupPrime g)
  dhShared : ∀ g draw e, ∃ x, wi.dh_shared w g draw e = ok x ∧
    m.num x = c.crypto.modPow (m.num e).toNat (exponent c g draw) (groupPrime g)
  -- RFC 8268 section 4.
  dhInRange : ∀ g x, wi.dh_in_range w g x =
    ok (decide (1 < m.num x ∧ m.num x < (groupPrime g : Int) - 1))
  hash : ∀ alg fs, ∃ b, wi.hash w alg fs = ok b ∧
    m.bytes b = c.crypto.hash (hashAlg alg) (fs.val.map (field m))
  sign : ∀ alg key h, Fits (c.crypto.sign (m.bytes alg) (m.bytes key) (m.bytes h)) → ∃ b,
    wi.sign w alg key h = ok b ∧ m.bytes b = c.crypto.sign (m.bytes alg) (m.bytes key) (m.bytes h)
  material : ∀ alg n k h sid, ∃ x, wi.material w alg n k h sid = ok x ∧
    m.material x = SshSpec.deriveMaterial c.crypto (hashAlg alg) (negotiated m n) (m.num k)
      (m.bytes h)
      (m.bytes sid)
  cloneNum : ∀ x, wi.clone_num w x = ok x
  cloneMaterial : ∀ x, wi.clone_material w x = ok x
  negotiated : ∀ x, NegotiatedFits (m.material x).negotiated → ∃ n,
    wi.negotiated w x = ok n ∧ negotiated m n = (m.material x).negotiated
  -- `World`: authentication (RFC 4252)
  verify : ∀ alg key fs sig, wi.verify w alg key fs sig =
    ok (c.crypto.verify (m.bytes alg) (m.bytes key) (fs.val.map (field m)) (m.bytes sig))
  serviceAvailable : ∀ s, wi.service_available w s = ok (c.serviceAvailable (m.bytes s))
  plans : ∀ user service, (c.plans (m.bytes user) (m.bytes service)).length ≤ Usize.max →
    (∀ p ∈ c.plans (m.bytes user) (m.bytes service), p.length ≤ Usize.max) → ∃ ps,
    wi.plans w user service = ok ps ∧
    ps.val.map (fun p => p.val.map method) = c.plans (m.bytes user) (m.bytes service)
  normalizeUser : ∀ u, Fits (c.normalizeUser (m.bytes u)) → ∃ b,
    wi.normalize_user w u = ok b ∧ m.bytes b = c.normalizeUser (m.bytes u)
  normalizePassword : ∀ p, Fits (c.normalizePassword (m.bytes p)) → ∃ b,
    wi.normalize_password w p = ok b ∧ m.bytes b = c.normalizePassword (m.bytes p)
  passwordAcceptable : ∀ p, wi.password_acceptable w p = ok (c.passwordAcceptable (m.bytes p))
  passwordChangeSupported : wi.password_change_supported w = ok c.passwordChangeSupported
  hostbasedSupported : wi.hostbased_supported w = ok c.hostbasedSupported
  hostKeyBelongs : ∀ alg key host, wi.host_key_belongs w alg key host =
    ok (c.hostKeyBelongs (m.bytes alg) (m.bytes key) (m.bytes host))
  hostLoginAllowed : ∀ user host client, wi.host_login_allowed w user host client =
    ok (c.hostLoginAllowed (m.bytes user) (m.bytes host) (m.bytes client))
  hostAddressMatches : ∀ host, wi.host_address_matches w host =
    ok (c.hostAddressMatches (m.bytes host))
  hostAddressCheckPossible : wi.host_address_check_possible w = ok c.hostAddressCheckPossible
  authAlgorithm : ∀ alg, wi.auth_algorithm w alg = ok (decide (m.bytes alg ∈ c.authAlgorithms))
  changePrompt : Fits c.changePrompt → ∃ b, wi.change_prompt w = ok b ∧ m.bytes b = c.changePrompt
  -- `World`: connection protocol (RFC 4254)
  -- RFC 4254 section 6.3.1: a fake cookie of the configuration's draw, when
  -- it fits in memory.
  fakeX11Cookie : ∀ i : Std.U64, Fits (c.crypto.fakeX11Cookie c.connection i.val) → ∃ b,
    wi.fake_x11_cookie w i = ok b ∧ m.bytes b = c.crypto.fakeX11Cookie c.connection i.val
  transportServicePermitted : ∀ s, wi.transport_service_permitted w s =
    ok (c.transportServicePermitted (m.bytes s))
  supportedChannel : ∀ k, wi.supported_channel w k = ok (c.supportedChannel (chanType m k))
  authorizeOpen : ∀ user k, wi.authorize_open w user k =
    ok (c.authorizeOpen (m.bytes user) (chanType m k))
  authorizeRequest : ∀ user r, wi.authorize_request w user r =
    ok (c.authorizeRequest (m.bytes user) (chanReq m r))
  -- RFC 4254 section 8: the modes of a pty-req, the unknown ones left out,
  -- in order (they fit by `Codec.terminalModes_length`).
  terminalModes : ∀ b, ∃ l, wi.terminal_modes w b = ok l ∧
    l.val.map mode = (c.codec.terminalModes (m.bytes b)).filter (fun x => c.knownTerminalMode x.1)
  -- RFC 4253 section 11.3, RFC 4251 section 9.2: a DEBUG text filtered for
  -- display, when the filtered text fits in memory (the filter may replace a
  -- control character with a longer safe sequence).
  filterDisplay : ∀ b, Fits (c.codec.filterDisplay (m.bytes b)) → ∃ b',
    wi.filter_display w b = ok b' ∧ m.bytes b' = c.codec.filterDisplay (m.bytes b)
  environmentAllowed : ∀ label, wi.environment_allowed w label =
    ok (c.environmentAllowed (m.bytes label))
  privilegesDropped : wi.privileges_dropped w = ok c.privilegesDropped
  signalsSupported : wi.signals_supported w = ok c.signalsSupported
  authorizeForward : ∀ user address port, wi.authorize_forward w user address port =
    ok (c.authorizeForward (m.bytes user) (Ssh.bindScope (m.bytes address)) (u32 port))
  listenerMatches : ∀ bound address, wi.listener_matches w bound address =
    ok (c.listenerMatches (Ssh.bindScope (m.bytes bound)) (m.bytes address))
  portAvailable : ∀ granted address port, wi.port_available w granted address port =
    ok (c.portAvailable (granted.val.map fun f => (Ssh.bindScope (m.bytes f.address), u32 f.port))
      (Ssh.bindScope (m.bytes address)) (u32 port))
  -- `World`: the codec's measurements (`Codec.messageSendValid`,
  -- `encodedSize`, `sendPayloadLimit`). A size reads as itself, saturated at
  -- the largest u64; a payload limit is below it.
  sendValid : ∀ x, wi.send_valid w x = ok (c.codec.messageSendValid (msg m x))
  encodedSize : ∀ x, ∃ n : Std.U64, wi.encoded_size w x = ok n ∧
    n.val = min (c.codec.encodedSize (msg m x)) (2 ^ 64 - 1)
  payloadLimit : ∀ k, ∃ n : Std.U64, wi.send_payload_limit w k = ok n ∧
    n.val = c.codec.sendPayloadLimit (k.map m.material) ∧ n.val < 2 ^ 64 - 1
  -- RFC 4254 section 7.1: the bound port as response data (four octets,
  -- `Codec.boundPortData_length`).
  boundPortData : ∀ port, ∃ b,
    wi.bound_port_data w port = ok b ∧ m.bytes b = c.codec.boundPortData (u32 port)
  parseBoundPort : ∀ data, ∃ r, wi.parse_bound_port w data = ok r ∧
    r.map u32 = c.codec.parseBoundPort (m.bytes data)
  -- `Accounts`: the store as `SshSpec.State.accounts` reads it (RFC 4252
  -- section 8: a password change records the new normalized password and
  -- clears expiry).
  known : ∀ a user, ai.known a user = ok (m.accounts a (m.bytes user)).isSome
  expired : ∀ a user, ai.expired a user =
    ok (((m.accounts a (m.bytes user)).map (·.expired)).getD false)
  privileged : ∀ a user, ai.privileged a user =
    ok (((m.accounts a (m.bytes user)).map (·.privileged)).getD false)
  passwordIs : ∀ a user password, ai.password_is a user password =
    ok (((m.accounts a (m.bytes user)).bind (·.password)) == some (m.bytes password))
  keyAuthorized : ∀ a user alg key, ai.key_authorized a user alg key =
    ok (((m.accounts a (m.bytes user)).map fun acc =>
      decide ((m.bytes alg, m.bytes key) ∈ acc.publicKeys)).getD false)
  setPassword : ∀ a user password, ∃ a', ai.set_password a user password = ok a' ∧
    m.accounts a' = fun u => if u = m.bytes user then
      (m.accounts a u).map fun acc => { acc with password := some (m.bytes password), expired := false }
      else m.accounts a u
/-- A translated observation as the spec's. -/
def observation (m : Model B N M A) (_c : SshSpec.Config) :
    step.Observation B N M → SshSpec.Observation
  | .None => .none
  | .Transport o => .transport (o.map (output m))
  | .Notice n => .notice (n.map (notice m))
  | .Refused => .refused

/-- A buffer's length fits in memory. -/
theorem bytes_fit {bi : world.Bytes B} {wi : world.World W B N M} {ai : world.Accounts A B}
    {m : Model B N M A}
    {c : SshSpec.Config} {w : W} (laws : Laws bi wi ai m c w) (b : B) :
    (m.bytes b).length ≤ Usize.max := by
  obtain ⟨sl, _, hv⟩ := laws.asRef b
  rw [← hv, List.length_map]
  exact sl.property

/-- The step of input `i` refines the spec's input `si` from every related
state: it returns normally. An observation is a spec transition to a
related state. No observation leaves the state as it was, and then the spec
has no step for `si` either: the engine waits only when the spec does. -/
def StepRefines (bi : world.Bytes B) (wi : world.World W B N M) (ai : world.Accounts A B)
    (m : Model B N M A) (c : SshSpec.Config) (i : step.Input B N) (si : SshSpec.Input)
    (s : engine.Ssh B W A N M) (a : SshSpec.State) : Prop :=
  ∃ o s', step.Ssh.step bi wi ai s i = ok (o, s') ∧
    match o with
    | some obs => ∃ a', SshSpec.Transition c a si (observation m c obs) a' ∧ Rel m c s' a' ∧
        s'.world = s.world
    | none => s' = s ∧ ¬ ∃ t, SshSpec.EngineStep c a si t

/-- A spec transition from a related state keeps the relation: the settings
are unchanged and the new spec state is reached in one more step. -/
theorem Rel.next {m : Model B N M A} {c : SshSpec.Config} {s s' : engine.Ssh B W A N M}
    {a : SshSpec.State} {si : SshSpec.Input} {o : SshSpec.Observation} (r : Rel m c s a)
    (wf : Wf s') (settings : s'.settings = s.settings)
    (tr : SshSpec.Transition c a si o (View.view m c s')) : Rel m c s' (View.view m c s') :=
  ⟨wf, by rw [settings]; exact r.agrees, by rw [settings]; exact r.limits,
    Relation.ReflTransGen.tail r.reach ⟨si, o, tr⟩, rfl⟩

/-- A taken step: the translated step's observation is a spec transition. -/
theorem taken {bi : world.Bytes B} {wi : world.World W B N M} {ai : world.Accounts A B}
    {m : Model B N M A} {c : SshSpec.Config} {i : step.Input B N} {si : SshSpec.Input}
    {s s' : engine.Ssh B W A N M} {a : SshSpec.State} {obs : step.Observation B N M}
    (r : Rel m c s a) (h : step.Ssh.step bi wi ai s i = ok (some obs, s')) (wf : Wf s')
    (settings : s'.settings = s.settings) (world : s'.world = s.world)
    (tr : SshSpec.Transition c a si (observation m c obs) (view m c s')) :
    StepRefines bi wi ai m c i si s a :=
  ⟨some obs, s', h, _, tr, r.next wf settings tr, world⟩

/-- A step not taken: the state is unchanged and the spec has no step. -/
theorem not_taken {bi : world.Bytes B} {wi : world.World W B N M} {ai : world.Accounts A B}
    {m : Model B N M A} {c : SshSpec.Config} {i : step.Input B N} {si : SshSpec.Input}
    {s : engine.Ssh B W A N M} {a : SshSpec.State}
    (h : step.Ssh.step bi wi ai s i = ok (none, s)) (no : ¬ ∃ t, SshSpec.EngineStep c a si t) :
    StepRefines bi wi ai m c i si s a :=
  ⟨none, s, h, rfl, no⟩

/-- A refused application command: the spec has no step, so its
transition is the refusal, and the state is unchanged. -/
theorem refused {bi : world.Bytes B} {wi : world.World W B N M} {ai : world.Accounts A B}
    {m : Model B N M A} {c : SshSpec.Config} {i : step.Input B N} {si : SshSpec.Input}
    {s : engine.Ssh B W A N M} {a : SshSpec.State} (valid : c.Valid) (r : Rel m c s a)
    (h : step.Ssh.step bi wi ai s i = ok (some .Refused, s))
    (application : SshSpec.applicationCommand si = true)
    (no : ¬ ∃ t, SshSpec.EngineStep c a si t) :
    StepRefines bi wi ai m c i si s a :=
  ⟨some .Refused, s, h, a, SshSpec.Transition.refused _ _ valid application no, r, rfl⟩

/-- An application command observes nothing when taken: only the two drains
observe a queue head. -/
theorem observe_application {a : SshSpec.State} {si : SshSpec.Input}
    (application : SshSpec.applicationCommand si = true) : SshSpec.observe a si = .none := by
  cases si <;> simp_all [SshSpec.applicationCommand, SshSpec.observe]

/-- RFC 4253 section 11.1, RFC 4254 sections 4-8: one skeleton for the
application commands. `guard` is the spec's premises for the command as one
Boolean over the view. When it is false the engine answers `Refused` with
the state unchanged and the spec has no step (`Transition.refused`); when it
is true the engine takes the step to a well-formed state whose view is the
spec's step. -/
theorem command_refines {bi : world.Bytes B} {wi : world.World W B N M}
    {ai : world.Accounts A B} {m : Model B N M A} {c : SshSpec.Config} {i : step.Input B N}
    {si : SshSpec.Input} {s : engine.Ssh B W A N M} {a : SshSpec.State} (valid : c.Valid)
    (r : Rel m c s a) (application : SshSpec.applicationCommand si = true) (guard : Bool)
    (refuse : guard = false → step.Ssh.step bi wi ai s i = ok (some .Refused, s))
    (exact : guard = false → ¬ ∃ t, SshSpec.EngineStep c a si t)
    (take : guard = true → ∃ s', step.Ssh.step bi wi ai s i = ok (some .None, s') ∧
        Wf s' ∧ s'.settings = s.settings ∧ s'.world = s.world ∧
        SshSpec.EngineStep c a si (View.view m c s')) :
    StepRefines bi wi ai m c i si s a := by
  cases guard
  · exact refused valid r (refuse rfl) application (exact rfl)
  · obtain ⟨s', h, wf, settings, world, step⟩ := take rfl
    have tr := SshSpec.Transition.step _ _ _ valid step
    rw [observe_application application] at tr
    exact taken r h wf settings world tr

/-- When the spec has no step for a peer or protocol input (not an
application command, not a drain), a refining step returns no observation
and leaves the state as it was. -/
theorem waits {bi : world.Bytes B} {wi : world.World W B N M} {ai : world.Accounts A B}
    {m : Model B N M A} {c : SshSpec.Config} {i : step.Input B N} {si : SshSpec.Input}
    {s : engine.Ssh B W A N M} {a : SshSpec.State} (h : StepRefines bi wi ai m c i si s a)
    (no : ¬ ∃ t, SshSpec.EngineStep c a si t)
    (notApplication : SshSpec.applicationCommand si = false)
    (notTransport : si ≠ .drainTransport) (notNotice : si ≠ .drainNotice) :
    step.Ssh.step bi wi ai s i = ok (none, s) := by
  obtain ⟨o, s', hs, ho⟩ := h
  cases o with
  | none => obtain ⟨rfl, _⟩ := ho; exact hs
  | some obs =>
    obtain ⟨a', tr, _⟩ := ho
    exfalso
    generalize observation m c obs = ob at tr
    cases tr with
    | step => exact no ⟨_, by assumption⟩
    | refused => simp_all
    | emptyTransport => exact notTransport rfl
    | emptyNotice => exact notNotice rfl
    | silentFailure => exact no ⟨_, by assumption⟩

/-- When the spec has no step for an application command, a refining step
that returns an observation returns `Refused`, through the spec's refusal
transition, and the spec state is unchanged. -/
theorem refuses {bi : world.Bytes B} {wi : world.World W B N M} {ai : world.Accounts A B}
    {m : Model B N M A} {c : SshSpec.Config} {i : step.Input B N} {si : SshSpec.Input}
    {s : engine.Ssh B W A N M} {a : SshSpec.State} (h : StepRefines bi wi ai m c i si s a)
    (no : ¬ ∃ t, SshSpec.EngineStep c a si t) (application : SshSpec.applicationCommand si = true)
    (returns : ∀ o s', step.Ssh.step bi wi ai s i = ok (o, s') → o.isSome) :
    ∃ s', step.Ssh.step bi wi ai s i = ok (some .Refused, s') ∧
      SshSpec.Transition c a si .refused a ∧ Rel m c s' a := by
  obtain ⟨o, s', hs, ho⟩ := h
  cases o with
  | none => exact absurd (returns _ _ hs) (by simp)
  | some obs =>
    obtain ⟨a', tr, r', _⟩ := ho
    have tr' := tr
    generalize hob : observation m c obs = ob at tr
    cases tr with
    | step => exact absurd ⟨_, by assumption⟩ no
    | silentFailure => exact absurd ⟨_, by assumption⟩ no
    | emptyTransport => simp [SshSpec.applicationCommand] at application
    | emptyNotice => simp [SshSpec.applicationCommand] at application
    | refused =>
      cases obs <;> simp [observation] at hob
      exact ⟨s', hs, tr', r'⟩


/-! ## Draining -/

theorem drainTransport_refines (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config) (valid : c.Valid)
    (s : engine.Ssh B W A N M) (a : SshSpec.State) (r : Rel m c s a) :
    StepRefines bi wi ai m c .DrainTransport .drainTransport s a := by
  have hv := r.view
  subst hv
  have wf := r.wf
  obtain ⟨r', hpop, hheld, hlen⟩ := pop_spec s.output (ringList s.output) wf.output
  refine taken (s' := { s with output := r' }) (obs := .Transport (ringList s.output).head?) r
    (by simp [step.Ssh.step, hpop])
    { wf with output := ringWf_of_holds hheld, caps := wf.caps.keep rfl hlen rfl rfl rfl rfl rfl rfl }
    rfl rfl ?_
  have tail : view m c { s with output := r' } =
      { view m c s with output := (view m c s).output.tail } := by
    simp [view, ringList_of_holds hheld, List.map_tail]
  cases hxs : ringList s.output with
  | nil =>
    have empty : (view m c s).output = [] := by simp [view, hxs]
    have same : view m c { s with output := r' } = view m c s := by
      simp [view, ringList_of_holds hheld, hxs]
    rw [same]
    simpa [observation] using SshSpec.Transition.emptyTransport _ valid empty
  | cons x rest =>
    have head : (view m c s).output = output m x :: rest.map (output m) := by
      simp [view, hxs]
    rw [tail]
    have := SshSpec.Transition.step _ .drainTransport _ valid
      (SshSpec.EngineStep.drainTransport _ (output m x) (rest.map (output m)) head)
    simpa [observation, SshSpec.observe, head] using this

theorem drainNotice_refines (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config) (valid : c.Valid)
    (s : engine.Ssh B W A N M) (a : SshSpec.State) (r : Rel m c s a) :
    StepRefines bi wi ai m c .DrainNotice .drainNotice s a := by
  have hv := r.view
  subst hv
  have wf := r.wf
  obtain ⟨r', hpop, hheld, hlen⟩ := pop_spec s.notices (ringList s.notices) wf.notices
  refine taken (s' := { s with notices := r' }) (obs := .Notice (ringList s.notices).head?) r
    (by simp [step.Ssh.step, hpop])
    { wf with notices := ringWf_of_holds hheld, caps := wf.caps.keep rfl rfl hlen rfl rfl rfl rfl rfl }
    rfl rfl ?_
  have tail : view m c { s with notices := r' } =
      { view m c s with notices := (view m c s).notices.tail } := by
    simp [view, ringList_of_holds hheld, List.map_tail]
  cases hxs : ringList s.notices with
  | nil =>
    have empty : (view m c s).notices = [] := by simp [view, hxs]
    have same : view m c { s with notices := r' } = view m c s := by
      simp [view, ringList_of_holds hheld, hxs]
    rw [same]
    simpa [observation] using SshSpec.Transition.emptyNotice _ valid empty
  | cons x rest =>
    have head : (view m c s).notices = notice m x :: rest.map (notice m) := by
      simp [view, hxs]
    rw [tail]
    have := SshSpec.Transition.step _ .drainNotice _ valid
      (SshSpec.EngineStep.drainNotice _ (notice m x) (rest.map (notice m)) head)
    simpa [observation, SshSpec.observe, head] using this

/-! ## Identification -/

/-- `output_room` is `SshSpec.outputRoom`. -/
theorem output_room_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (c : SshSpec.Config) (s : engine.Ssh B W A N M)
    (wf : Wf s) (ag : Agrees s.settings c) :
    step.Ssh.output_room bi wi ai s =
      ok (decide ((ringList s.output).length < c.outputLimit)) := by
  have hlen := wf.output.1
  simp only [step.Ssh.output_room, ring.Ring.impl.len, bind_ok, ag.outputLimit]
  congr 1
  simp only [decide_eq_decide, ← hlen]
  exact ⟨fun h => by scalar_tac, fun h => by scalar_tac⟩

/-- A ring shorter than a `usize` setting can take one more item. -/
theorem below_setting {n : Nat} {limit : Usize} (h : n < limit.val) : n < Usize.max := by
  have : limit.val ≤ Usize.max := by scalar_tac
  omega

theorem identify_refines (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config) (valid : c.Valid)
    (s : engine.Ssh B W A N M) (a : SshSpec.State) (r : Rel m c s a)
    (laws : Laws bi wi ai m c s.world) :
    StepRefines bi wi ai m c .Identify .identify s a := by
  have hv := r.view
  subst hv
  have wf := r.wf
  have ag := r.agrees
  have no : (s.closed = true ∨ s.identification_sent = true ∨
      ¬ (ringList s.output).length < c.outputLimit) →
      ¬ ∃ t, SshSpec.EngineStep c (view m c s) .identify t := by
    rintro h ⟨t, st⟩
    cases st with
    | identify live once room =>
      simp only [view] at live once
      simp only [SshSpec.outputRoom, view, List.length_map] at room
      rcases h with h | h | h <;> simp_all
  by_cases hc : s.closed
  · exact not_taken (by simp [step.Ssh.step, step.Ssh.on_identify, hc]) (no (Or.inl hc))
  by_cases hi : s.identification_sent
  · exact not_taken (by simp [step.Ssh.step, step.Ssh.on_identify, hc, hi])
      (no (Or.inr (Or.inl hi)))
  have room_eq := output_room_spec bi wi ai c s wf ag
  by_cases room : (ringList s.output).length < c.outputLimit
  · obtain ⟨v, hv, hvv⟩ := laws.identification
    have fits : (ringList s.output).length < s.output.slots.val.length := by
      have := wf.caps.output; rw [← ag.outputLimit] at this; omega
    obtain ⟨r', hpush, hheld, hlen⟩ := push_spec s.output (ringList s.output) wf.output
      (types.TransportOutput.Identification v) fits
    refine taken (s' := { s with identification_sent := true, output := r' }) (obs := .None) r
      (by simp [step.Ssh.step, step.Ssh.on_identify, hc, hi, room_eq, room, hv, hpush])
      { wf with output := ringWf_of_holds hheld,
                caps := wf.caps.keep rfl hlen rfl rfl rfl rfl rfl rfl } rfl rfl ?_
    have live : (view m c s).closed = false := by simpa [view] using hc
    have once : (view m c s).identificationSent = false := by simpa [view] using hi
    have room' : SshSpec.outputRoom c (view m c s) := by
      simpa [SshSpec.outputRoom, view] using room
    have st := SshSpec.Transition.step _ .identify _ valid
      (SshSpec.EngineStep.identify _ live once room')
    have after : view m c { s with identification_sent := true, output := r' } =
        { view m c s with identificationSent := true, output := (view m c s).output ++ [.identification c.identification] } := by
      simp [view, ringList_of_holds hheld, output, hvv]
    rw [after]
    simpa [observation, SshSpec.observe] using st
  · exact not_taken (by simp [step.Ssh.step, step.Ssh.on_identify, hc, hi, room_eq, room])
      (no (Or.inr (Or.inr room)))

end SshRefines
