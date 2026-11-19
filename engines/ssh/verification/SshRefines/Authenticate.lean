import SshRefines.AuthChecks

/-! # A user authentication request (RFC 4252 sections 5, 7-9)

`authenticate_spec`: `authenticate` is `SshSpec.authenticate` of the view.
The Rust takes it in three parts, each proved against its part of the spec:

- `begin_request_spec` (section 5): a request for another user or service
  starts over with no methods completed, and every request abandons a
  continuation (`resetAuth`).
- the service and account checks, in `authenticate_spec`;
- `authenticate_method_spec`: the method arm for a known account
  (`methodArm`), through the method checks of `SshRefines.AuthChecks`.

`authenticate_unfold` states `SshSpec.authenticate` through `resetAuth` and
`methodArm`, by cases on every method and account lookup.

Machine limits (owner decision 1), on the spec state and the request
(`AuthFits`): the plans of the requested user and service, the normalized
user name (when the service is available) and passwords, the change prompt
and the negotiated names fit in memory, and a success can record one more
method. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

open View

variable {B N M A W : Type}

/-- RFC 4252 section 5: the state once a request for `user` and `service`
is taken: another user or service starts over, and a continuation is
abandoned. -/
def resetAuth (a : SshSpec.State) (user service : Ssh.Bytes) : SshSpec.State :=
  { a with auth := if a.auth.user != user || a.auth.service != service then
      { a.auth with user, service, completed := [], continuation := false }
    else { a.auth with continuation := false } }

/-- RFC 4252 sections 5, 7-9: the method arm of `SshSpec.authenticate` for a
known account. -/
def methodArm (c : SshSpec.Config) (s : SshSpec.State) (user service : Ssh.Bytes)
    (account : SshSpec.Account) : Ssh.AuthMethod → SshSpec.State
  | .methodNone =>
      if SshSpec.authComplete c s.auth then SshSpec.authReply s .userauthSuccess
      else SshSpec.authResult c s (SshSpec.«name» "none") false
  | .publickeyQuery alg key =>
      if alg ∈ c.authAlgorithms && (alg, key) ∈ account.publicKeys then
        SshSpec.authReply s (.userauthPkOk alg key) true
      else SshSpec.authResult c s (SshSpec.«name» "publickey") false
  | .publickeySigned alg key sig =>
      SshSpec.authResult c s (SshSpec.«name» "publickey")
        (alg ∈ c.authAlgorithms && (alg, key) ∈ account.publicKeys &&
          c.crypto.verify alg key
            (SshSpec.publickeySignedData (s.sessionId.getD []) user service alg key) sig)
  | .password pw => passwordArm c s account pw
  | .passwordChange old new => passwordChangeArm c s (c.normalizeUser user) account old new
  | .hostbased alg key host clientUser sig =>
      SshSpec.authResult c s (SshSpec.«name» "hostbased")
        (c.hostbasedSupported && (alg ∈ c.authAlgorithms) &&
          c.hostKeyBelongs alg key host && c.hostLoginAllowed user host clientUser &&
          (!c.hostAddressCheckPossible || c.hostAddressMatches host) &&
          c.crypto.verify alg key
            (SshSpec.hostbasedSignedData (s.sessionId.getD []) user service alg key host
              clientUser) sig)
  | .other n f => SshSpec.authResult c s (SshSpec.methodName (.other n f)) false

/-- `SshSpec.authenticate` through `resetAuth` and `methodArm`. -/
theorem authenticate_unfold (c : SshSpec.Config) (a : SshSpec.State) (user service : Ssh.Bytes)
    (meth : Ssh.AuthMethod) :
    SshSpec.authenticate c a user service meth =
      if !c.serviceAvailable service then
        SshSpec.authResult c (resetAuth a user service) (SshSpec.methodName meth) false
      else match a.accounts (c.normalizeUser user) with
        | none => SshSpec.authResult c (resetAuth a user service) (SshSpec.methodName meth) false
        | some account => methodArm c (resetAuth a user service) user service account meth := by
  unfold SshSpec.authenticate
  dsimp only
  cases a.accounts (c.normalizeUser user) <;> cases meth <;> rfl


/-- The authentication record restarted for another user or service. -/
def restarted (au : engine.Authentication B) (user service : B) : engine.Authentication B := { au with user, service, completed := alloc.vec.Vec.new types.Method, continuation := false }

/-- RFC 4252 section 5: `begin_request` changes only the authentication
record, as `resetAuth` does. -/
theorem begin_request_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (laws : Laws bi wi ai m c s.world) (user service : B) :
    ∃ au : engine.Authentication B,
      auth.Ssh.begin_request bi wi ai s user service = ok { s with auth := au } ∧
      m.bytes au.user = m.bytes user ∧ m.bytes au.service = m.bytes service ∧
      au.completed.val.length ≤ s.auth.completed.val.length ∧
      view m c { s with auth := au } = resetAuth (view m c s) (m.bytes user) (m.bytes service) := by
  obtain ⟨a1, h1, v1⟩ := laws.asRef s.auth.user
  obtain ⟨a2, h2, v2⟩ := laws.asRef user
  obtain ⟨a3, h3, v3⟩ := laws.asRef s.auth.service
  obtain ⟨a4, h4, v4⟩ := laws.asRef service
  unfold auth.Ssh.begin_request
  simp only [h1, h2, h3, h4, bind_ok, names.same, slice_eq_spec, sliceBytes, v1, v2, v3, v4]
  by_cases hu : m.bytes s.auth.user = m.bytes user
  · by_cases hs : m.bytes s.auth.service = m.bytes service
    · refine ⟨{ s.auth with continuation := false }, by simp [hu, hs], hu, hs, le_refl _, ?_⟩
      simp [view, resetAuth, authentication, hu, hs]
    · refine ⟨restarted s.auth user service, by simp [hu, hs, laws.cloneBytes, restarted], rfl, rfl,
          by simp [alloc.vec.Vec.new, restarted], ?_⟩
      simp [view, resetAuth, authentication, hs, alloc.vec.Vec.new, restarted]
  · refine ⟨restarted s.auth user service, by simp [hu, laws.cloneBytes, restarted], rfl, rfl,
        by simp [alloc.vec.Vec.new, restarted], ?_⟩
    simp [view, resetAuth, authentication, hu, alloc.vec.Vec.new, restarted]

/-- The machine limits of a method arm (owner decision 1): those of a
password request, and the normalized passwords of the request. -/
structure MethodFits (m : Model B N M A) (c : SshSpec.Config) (s : engine.Ssh B W A N M)
    (method : types.AuthMethod B) : Prop extends PasswordFits m c s where
  password : ∀ pw, method = .Password pw → Fits (c.normalizePassword (m.bytes pw))
  change : ∀ old new, method = .PasswordChange old new →
    Fits (c.normalizePassword (m.bytes old)) ∧ Fits (c.normalizePassword (m.bytes new))

/-- RFC 4252 sections 5, 7-9: `authenticate_method` is `methodArm` of the
view, for the account of the normalized user `who`. -/
theorem authenticate_method_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (laws : Laws bi wi ai m c s.world)
    (room : (ringList s.ready).length < s.ready.slots.val.length)
    (who user service : B) (method : types.AuthMethod B) (fits : MethodFits m c s method)
    (account : SshSpec.Account) (held : m.accounts s.accounts (m.bytes who) = some account)
    (named : m.bytes who = c.normalizeUser (m.bytes user)) :
    ∃ s', auth.Ssh.authenticate_method bi wi ai s who user service method = ok s' ∧ Wf s' ∧
      Keeps s s' ∧
      view m c s' = methodArm c (view m c s) (m.bytes user) (m.bytes service) account
        (authMethod m method) := by
  have va : (view m c s).auth = authentication m s.auth := rfl
  have fail := fun (k : Option types.Method) (tried : Ssh.Bytes) =>
    auth_result_spec bi wi ai m c s wf laws fits.plans room k false tried (fun h => by cases h)
      (fun h => by cases h)
  have keyed : ∀ alg key : B, ai.key_authorized s.accounts who alg key =
      ok (decide ((m.bytes alg, m.bytes key) ∈ account.publicKeys)) := by
    intro alg key
    rw [laws.keyAuthorized, held]
    rfl
  cases method with
  | None =>
    unfold auth.Ssh.authenticate_method
    rw [auth_complete_spec bi wi ai m c s laws fits.plans, bind_ok]
    simp only [methodArm, authMethod, va]
    cases SshSpec.authComplete c (authentication m s.auth)
    · simpa using fail none (SshSpec.«name» "none")
    · obtain ⟨s', h, w, k, _, _, v⟩ := auth_reply_spec bi wi ai m c s wf room
        .UserauthSuccess false
      exact ⟨s', by simpa using h, w, k, by rw [v]; rfl⟩
  | PublickeyQuery alg blob =>
    unfold auth.Ssh.authenticate_method
    simp only [laws.authAlgorithm, bind_ok, keyed, methodArm, authMethod]
    by_cases ha : m.bytes alg ∈ c.authAlgorithms
    · by_cases hk : (m.bytes alg, m.bytes blob) ∈ account.publicKeys
      · obtain ⟨s', h, w, k, _, _, v⟩ := auth_reply_spec bi wi ai m c s wf room
          (.UserauthPkOk alg blob) true
        exact ⟨s', by simpa [ha, hk] using h, w, k, by rw [v]; simp [ha, hk, msg]⟩
      · simpa [ha, hk] using fail (some .Publickey) (SshSpec.«name» "publickey")
    · simpa [ha] using fail (some .Publickey) (SshSpec.«name» "publickey")
  | PublickeySigned alg key sig =>
    unfold auth.Ssh.authenticate_method
    dsimp only
    rw [publickey_ok_spec bi wi ai m c s laws who user service alg key sig, bind_ok, held]
    obtain ⟨s', h, w, k, v⟩ := auth_result_spec bi wi ai m c s wf laws fits.plans room
      (some .Publickey) _ (SshSpec.«name» "publickey") (fun _ => rfl) (fun _ => fits.grow)
    exact ⟨s', h, w, k, by rw [v]; simp [methodArm, authMethod]⟩
  | Password pw =>
    unfold auth.Ssh.authenticate_method
    obtain ⟨s', h, w, k, v⟩ := password_spec bi wi ai m c s wf laws room fits.toPasswordFits
      who pw account held (fits.password pw rfl)
    exact ⟨s', h, w, k, by rw [v]; rfl⟩
  | PasswordChange old new =>
    unfold auth.Ssh.authenticate_method
    obtain ⟨fo, fn⟩ := fits.change old new rfl
    obtain ⟨s', h, w, k, v⟩ := password_change_spec bi wi ai m c s wf laws room
      fits.toPasswordFits who old new account held fo fn
    exact ⟨s', h, w, k, by rw [v, named]; rfl⟩
  | Hostbased alg key host client sig =>
    unfold auth.Ssh.authenticate_method
    dsimp only
    rw [hostbased_ok_spec bi wi ai m c s laws user service alg key host client sig, bind_ok]
    obtain ⟨s', h, w, k, v⟩ := auth_result_spec bi wi ai m c s wf laws fits.plans room
      (some .Hostbased) _ (SshSpec.«name» "hostbased") (fun _ => rfl) (fun _ => fits.grow)
    exact ⟨s', h, w, k, by rw [v]; rfl⟩
  | Other label fields =>
    unfold auth.Ssh.authenticate_method
    obtain ⟨s', h, w, k, v⟩ := fail none (m.bytes label)
    exact ⟨s', h, w, k, by rw [v]; rfl⟩

/-- The machine limits of a USERAUTH_REQUEST (owner decision 1), on the
spec state and the request, each asked only where the Rust uses it. -/
structure AuthFits (m : Model B N M A) (c : SshSpec.Config) (s : engine.Ssh B W A N M)
    (request : types.AuthRequest B) : Prop where
  plans : PlansFit c (m.bytes request.user) (m.bytes request.service)
  grow : (authentication m s.auth).completed.length < Usize.max
  materials : MaterialsFit (view m c s)
  prompt : Fits c.changePrompt
  user : c.serviceAvailable (m.bytes request.service) = true →
    Fits (c.normalizeUser (m.bytes request.user))
  password : ∀ pw, request.method = .Password pw → Fits (c.normalizePassword (m.bytes pw))
  change : ∀ old new, request.method = .PasswordChange old new →
    Fits (c.normalizePassword (m.bytes old)) ∧ Fits (c.normalizePassword (m.bytes new))

/-- RFC 4252 sections 5, 7-9: `authenticate` is `SshSpec.authenticate` of
the view. -/
theorem authenticate_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (laws : Laws bi wi ai m c s.world)
    (room : (ringList s.ready).length < s.ready.slots.val.length)
    (request : types.AuthRequest B) (fits : AuthFits m c s request) :
    ∃ s', auth.Ssh.authenticate bi wi ai s request = ok s' ∧ Wf s' ∧ Keeps s s' ∧
      view m c s' = SshSpec.authenticate c (view m c s) (m.bytes request.user)
        (m.bytes request.service) (authMethod m request.method) := by
  obtain ⟨au, hb, hu, hs, hlen, hv⟩ := begin_request_spec bi wi ai m c s laws request.user
    request.service
  let s1 := { s with auth := au }
  have wf1 : Wf s1 := { wf with caps := wf.caps.keep rfl rfl rfl rfl rfl rfl rfl rfl }
  have k1 : Keeps s s1 := ⟨rfl, rfl⟩
  have fits1 : PlansFit c (m.bytes s1.auth.user) (m.bytes s1.auth.service) := by
    show PlansFit c (m.bytes au.user) (m.bytes au.service)
    rw [hu, hs]; exact fits.plans
  have grow1 : (authentication m s1.auth).completed.length < Usize.max := by
    have := fits.grow
    simp only [authentication, List.length_map] at this ⊢
    exact lt_of_le_of_lt hlen this
  unfold auth.Ssh.authenticate
  rw [hb, bind_ok, laws.serviceAvailable, authenticate_unfold, ← hv]
  cases hsa : c.serviceAvailable (m.bytes request.service)
  · obtain ⟨s', h, w, k, v⟩ := auth_result_spec bi wi ai m c s1 wf1 laws fits1 room none false
      (SshSpec.methodName (authMethod m request.method)) (fun h => by cases h)
      (fun h => by cases h)
    exact ⟨s', by simpa using h, w, k1.trans k, by rw [v]; rfl⟩
  · obtain ⟨who, hw, hwv⟩ := laws.normalizeUser request.user (fits.user hsa)
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hw, bind_ok, laws.known]
    have acc : (view m c s).accounts = m.accounts s.accounts := rfl
    rw [acc, ← hwv]
    cases hacc : m.accounts s.accounts (m.bytes who) with
    | none =>
      obtain ⟨s', h, w, k, v⟩ := auth_result_spec bi wi ai m c s1 wf1 laws fits1 room none false
        (SshSpec.methodName (authMethod m request.method)) (fun h => by cases h)
        (fun h => by cases h)
      exact ⟨s', by simpa [s1, hacc] using h, w, k1.trans k, by rw [v]⟩
    | some account =>
      have mfits : MethodFits m c s1 request.method :=
        ⟨⟨fits1, grow1, fits.materials, fits.prompt⟩, fits.password, fits.change⟩
      obtain ⟨s', h, w, k, v⟩ := authenticate_method_spec bi wi ai m c s1 wf1 laws room who
        request.user request.service request.method mfits account hacc hwv
      exact ⟨s', by simpa [s1, hacc] using h, w, k1.trans k, by rw [v]⟩

end SshRefines

#print axioms SshRefines.authenticate_unfold
#print axioms SshRefines.begin_request_spec
#print axioms SshRefines.authenticate_method_spec
#print axioms SshRefines.authenticate_spec
