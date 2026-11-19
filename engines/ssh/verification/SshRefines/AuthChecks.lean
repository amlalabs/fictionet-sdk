import SshRefines.AuthResult
import SshRefines.Dh

/-! # Method checks (RFC 4252 sections 7-9)

The checks `authenticate` runs for each method, against the arms of
`SshSpec.authenticate`:

- `publickey_ok_spec` (section 7): the algorithm is allowed, the key is
  authorized for the account, and the signature over
  `SshSpec.publickeySignedData` verifies.
- `hostbased_ok_spec` (section 9): hostbased is supported, the algorithm is
  allowed, the key belongs to the host, the host may log the user in, the
  address matches when it can be checked, and the signature over
  `SshSpec.hostbasedSignedData` verifies.
- `password_spec` and `password_change_spec` (section 8): the two password
  arms, with the account the normalized user names.

Machine limits (owner decision 1), on the spec state and the request: the
normalized passwords and the change prompt fit in memory, the plans fit
(`PlansFit`), the negotiated names fit (`MaterialsFit`), and a success can
record one more method. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

open View

variable {B N M A W : Type}

/-- The session identifier, or the empty string before the first exchange. -/
theorem session_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (laws : Laws bi wi ai m c s.world) :
    ∃ sid, auth.Ssh.session bi wi ai s = ok sid ∧
      m.bytes sid = (view m c s).sessionId.getD [] := by
  unfold auth.Ssh.session
  cases hs : s.session_id with
  | none =>
    obtain ⟨e, he, hev⟩ := laws.empty
    exact ⟨e, he, by simp [view, hs, hev]⟩
  | some x => exact ⟨x, by simp [laws.cloneBytes], by simp [view, hs]⟩

/-- RFC 4252 section 7: the publickey check of `SshSpec.authenticate`, for
the account of `who`. -/
theorem publickey_ok_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (laws : Laws bi wi ai m c s.world)
    (who user service alg key sig : B) :
    auth.Ssh.publickey_ok bi wi ai s who user service alg key sig =
      ok (decide (m.bytes alg ∈ c.authAlgorithms) &&
        ((m.accounts s.accounts (m.bytes who)).map fun acc =>
          decide ((m.bytes alg, m.bytes key) ∈ acc.publicKeys)).getD false &&
        c.crypto.verify (m.bytes alg) (m.bytes key)
          (SshSpec.publickeySignedData ((view m c s).sessionId.getD []) (m.bytes user)
            (m.bytes service) (m.bytes alg) (m.bytes key)) (m.bytes sig)) := by
  obtain ⟨t, ht, htv⟩ := session_spec bi wi ai m c s laws
  unfold auth.Ssh.publickey_ok
  rw [laws.authAlgorithm, bind_ok]
  by_cases ha : m.bytes alg ∈ c.authAlgorithms
  · simp only [ha, decide_true, ↓reduceIte, laws.keyAuthorized, bind_ok, Bool.true_and]
    split
    · rename_i hk
      rw [hk]
      simp only [Bool.true_and, ht, bind_ok, laws.cloneBytes, lift, laws.verify]
      congr 2
      simp [field, htv, SshSpec.publickeySignedData, method, u8]
    · rename_i hk
      simp only [Bool.not_eq_true] at hk
      rw [hk]
      rfl
  · simp [ha]

/-- RFC 4252 section 9: the hostbased check of `SshSpec.authenticate`. -/
theorem hostbased_ok_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (laws : Laws bi wi ai m c s.world)
    (user service alg key host client sig : B) :
    auth.Ssh.hostbased_ok bi wi ai s user service alg key host client sig =
      ok (c.hostbasedSupported && decide (m.bytes alg ∈ c.authAlgorithms) &&
        c.hostKeyBelongs (m.bytes alg) (m.bytes key) (m.bytes host) &&
        c.hostLoginAllowed (m.bytes user) (m.bytes host) (m.bytes client) &&
        (!c.hostAddressCheckPossible || c.hostAddressMatches (m.bytes host)) &&
        c.crypto.verify (m.bytes alg) (m.bytes key)
          (SshSpec.hostbasedSignedData ((view m c s).sessionId.getD []) (m.bytes user)
            (m.bytes service) (m.bytes alg) (m.bytes key) (m.bytes host) (m.bytes client))
          (m.bytes sig)) := by
  obtain ⟨t, ht, htv⟩ := session_spec bi wi ai m c s laws
  have signed : ∀ fs : Slice (world.Field B N),
      fs.val = [world.Field.Str t, world.Field.Byte 50#u8, world.Field.Str user,
        world.Field.Str service, world.Field.Name types.Method.Hostbased, world.Field.Str alg,
        world.Field.Str key, world.Field.Str host, world.Field.Str client] →
      fs.val.map (field m) = SshSpec.hostbasedSignedData ((view m c s).sessionId.getD [])
        (m.bytes user) (m.bytes service) (m.bytes alg) (m.bytes key) (m.bytes host)
        (m.bytes client) := by
    intro fs h
    simp [h, field, htv, SshSpec.hostbasedSignedData, method, u8]
  unfold auth.Ssh.hostbased_ok
  simp only [laws.hostbasedSupported, laws.authAlgorithm, laws.hostKeyBelongs,
    laws.hostLoginAllowed, laws.hostAddressCheckPossible, laws.hostAddressMatches, bind_ok]
  cases c.hostbasedSupported <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and,
    Bool.true_and]
  by_cases ha : m.bytes alg ∈ c.authAlgorithms <;> simp only [ha, decide_true, decide_false,
    Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.true_and]
  cases c.hostKeyBelongs (m.bytes alg) (m.bytes key) (m.bytes host) <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.true_and]
  cases c.hostLoginAllowed (m.bytes user) (m.bytes host) (m.bytes client) <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.true_and]
  cases c.hostAddressCheckPossible <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true, Bool.true_or,
      Bool.false_or, Bool.true_and]
  · simp only [ht, bind_ok, laws.cloneBytes, lift, laws.verify, signed _ (slice_make_val _ _ _)]
  · cases c.hostAddressMatches (m.bytes host) <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.true_and]
    simp only [ht, bind_ok, laws.cloneBytes, lift, laws.verify, signed _ (slice_make_val _ _ _)]

/-- What a password request needs besides the state: the account, and the
machine limits of the request. -/
structure PasswordFits (m : Model B N M A) (c : SshSpec.Config) (s : engine.Ssh B W A N M) :
    Prop where
  plans : PlansFit c (m.bytes s.auth.user) (m.bytes s.auth.service)
  grow : (authentication m s.auth).completed.length < Usize.max
  materials : MaterialsFit (view m c s)
  prompt : Fits c.changePrompt

/-- RFC 4252 section 8: the password arm of `SshSpec.authenticate`. -/
def passwordArm (c : SshSpec.Config) (s : SshSpec.State) (account : SshSpec.Account)
    (pw : Ssh.Bytes) : SshSpec.State :=
  if !SshSpec.passwordProtected s false || account.password != some (c.normalizePassword pw) then
    SshSpec.authResult c s (SshSpec.«name» "password") false
  else if account.expired then
    SshSpec.authReply s (.userauthPasswdChangereq c.changePrompt []) true
  else SshSpec.authResult c s (SshSpec.«name» "password") true

/-- RFC 4252 section 8: the password change arm of `SshSpec.authenticate`,
for the account of the normalized user `who`. -/
def passwordChangeArm (c : SshSpec.Config) (s : SshSpec.State) (who : Ssh.Bytes)
    (account : SshSpec.Account) (old new : Ssh.Bytes) : SshSpec.State :=
  if !c.passwordChangeSupported || !SshSpec.passwordProtected s true ||
      account.password != some (c.normalizePassword old) then
    SshSpec.authResult c s (SshSpec.«name» "password") false
  else if !c.passwordAcceptable (c.normalizePassword new) then
    SshSpec.authReply s (.userauthPasswdChangereq c.changePrompt []) true
  else
    SshSpec.authResult c { s with accounts := (fun u =>
      if u = who then some { account with password := some (c.normalizePassword new), expired := false }
      else s.accounts u) } (SshSpec.«name» "password") true

theorem password_named : (some types.Method.Password).map View.method =
    some (SshSpec.«name» "password") := rfl

/-- The change request of RFC 4252 section 8, with the configured prompt. -/
theorem changereq_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (laws : Laws bi wi ai m c s.world)
    (room : (ringList s.ready).length < s.ready.slots.val.length) (prompt : Fits c.changePrompt) :
    ∃ s', (do
        let prompt ← wi.change_prompt s.world
        let t ← bi.empty
        auth.Ssh.auth_reply bi wi ai s (types.Msg.UserauthPasswdChangereq prompt t) true) =
        ok s' ∧ Wf s' ∧ Keeps s s' ∧
      view m c s' = SshSpec.authReply (view m c s) (.userauthPasswdChangereq c.changePrompt []) true := by
  obtain ⟨p, hp, hpv⟩ := laws.changePrompt prompt
  obtain ⟨e, he, hev⟩ := laws.empty
  obtain ⟨s', h, w, k, _, _, v⟩ := auth_reply_spec bi wi ai m c s wf room
    (.UserauthPasswdChangereq p e) true
  exact ⟨s', by simp [hp, he, h], w, k, by rw [v]; simp [msg, hpv, hev]⟩

/-- RFC 4252 section 8: `password` is the password arm of
`SshSpec.authenticate` for the account of `who`. -/
theorem password_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (laws : Laws bi wi ai m c s.world)
    (room : (ringList s.ready).length < s.ready.slots.val.length)
    (fits : PasswordFits m c s) (who password : B) (account : SshSpec.Account)
    (held : m.accounts s.accounts (m.bytes who) = some account)
    (normal : Fits (c.normalizePassword (m.bytes password))) :
    ∃ s', auth.Ssh.password bi wi ai s who password = ok s' ∧ Wf s' ∧ Keeps s s' ∧
      view m c s' = passwordArm c (view m c s) account (m.bytes password) := by
  obtain ⟨n, hn, hnv⟩ := laws.normalizePassword password normal
  have prot := password_protected_spec bi wi ai m c s laws fits.materials false
  have fail := auth_result_spec bi wi ai m c s wf laws fits.plans room (some .Password) false
    (SshSpec.«name» "password") (fun h => by cases h) (fun h => by cases h)
  have win := auth_result_spec bi wi ai m c s wf laws fits.plans room (some .Password) true
    (SshSpec.«name» "password") (fun _ => password_named) (fun _ => fits.grow)
  have isPw : ai.password_is s.accounts who n =
      ok (account.password == some (c.normalizePassword (m.bytes password))) := by
    rw [laws.passwordIs, held, hnv]; rfl
  have isExp : ai.expired s.accounts who = ok account.expired := by
    rw [laws.expired, held]; rfl
  unfold auth.Ssh.password passwordArm
  simp only [hn, bind_ok, prot]
  cases hp : SshSpec.passwordProtected (view m c s) false
  · simpa [hp] using fail
  · simp only [↓reduceIte, isPw, bind_ok, Bool.not_true, Bool.false_or]
    cases hq : account.password == some (c.normalizePassword (m.bytes password))
    · have hq' : account.password ≠ some (c.normalizePassword (m.bytes password)) := by
        simpa using hq
      simpa [hp, hq'] using fail
    · simp only [↓reduceIte, isExp, bind_ok, bne, hq, Bool.not_true, Bool.false_eq_true]
      cases he : account.expired
      · simpa [hp, hq, he] using win
      · simpa [hp, hq, he] using changereq_spec bi wi ai m c s wf laws room fits.prompt

/-- RFC 4252 section 8: `password_change` is the password change arm of
`SshSpec.authenticate` for the account of `who`. -/
theorem password_change_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (laws : Laws bi wi ai m c s.world)
    (room : (ringList s.ready).length < s.ready.slots.val.length)
    (fits : PasswordFits m c s) (who old new : B) (account : SshSpec.Account)
    (held : m.accounts s.accounts (m.bytes who) = some account)
    (normalOld : Fits (c.normalizePassword (m.bytes old)))
    (normalNew : Fits (c.normalizePassword (m.bytes new))) :
    ∃ s', auth.Ssh.password_change bi wi ai s who old new = ok s' ∧ Wf s' ∧ Keeps s s' ∧
      view m c s' = passwordChangeArm c (view m c s) (m.bytes who) account (m.bytes old)
        (m.bytes new) := by
  obtain ⟨o, ho, hov⟩ := laws.normalizePassword old normalOld
  obtain ⟨n, hn, hnv⟩ := laws.normalizePassword new normalNew
  have prot := password_protected_spec bi wi ai m c s laws fits.materials true
  have fail := auth_result_spec bi wi ai m c s wf laws fits.plans room (some .Password) false
    (SshSpec.«name» "password") (fun h => by cases h) (fun h => by cases h)
  have isPw : ai.password_is s.accounts who o =
      ok (account.password == some (c.normalizePassword (m.bytes old))) := by
    rw [laws.passwordIs, held, hov]; rfl
  obtain ⟨a', ha', ha'v⟩ := laws.setPassword s.accounts who n
  unfold auth.Ssh.password_change passwordChangeArm
  simp only [ho, bind_ok, laws.passwordChangeSupported]
  cases hs : c.passwordChangeSupported
  · simpa [hs] using fail
  · simp only [↓reduceIte, prot, bind_ok, Bool.not_true, Bool.false_or]
    cases hp : SshSpec.passwordProtected (view m c s) true
    · simpa [hs, hp] using fail
    · simp only [↓reduceIte, isPw, bind_ok, Bool.not_true, Bool.false_or]
      cases hq : account.password == some (c.normalizePassword (m.bytes old))
      · have hq' : account.password ≠ some (c.normalizePassword (m.bytes old)) := by
          simpa using hq
        simpa [hs, hp, hq'] using fail
      · simp only [↓reduceIte, bne, hq, Bool.not_true, Bool.false_eq_true, hn, bind_ok,
          laws.passwordAcceptable, hnv]
        cases hacc : c.passwordAcceptable (c.normalizePassword (m.bytes new))
        · simpa [hs, hp, hq, hacc] using changereq_spec bi wi ai m c s wf laws room fits.prompt
        · -- The account's new password, then a success.
          let s1 := { s with accounts := a' }
          have wf1 : Wf s1 := { wf with caps := wf.caps.keep rfl rfl rfl rfl rfl rfl rfl rfl }
          have mf1 : MaterialsFit (view m c s1) := fits.materials
          have win := auth_result_spec bi wi ai m c s1 wf1 laws fits.plans room (some .Password)
            true (SshSpec.«name» "password") (fun _ => password_named) (fun _ => fits.grow)
          obtain ⟨s', h, w, k, v⟩ := win
          refine ⟨s', by simpa [ha'] using h, w, (⟨rfl, rfl⟩ : Keeps s s1).trans k, ?_⟩
          rw [v]
          simp only [Bool.not_true,
            Bool.false_eq_true, ↓reduceIte]
          congr 1
          simp only [view]
          congr 1
          rw [ha'v]
          funext u
          by_cases hu : u = m.bytes who
          · simp [hu, held, hnv]
          · simp [hu]

end SshRefines

#print axioms SshRefines.publickey_ok_spec
#print axioms SshRefines.hostbased_ok_spec
#print axioms SshRefines.password_spec
#print axioms SshRefines.password_change_spec
