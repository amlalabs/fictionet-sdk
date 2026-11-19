import SshRefines.Steps

/-! # The configuration's world

`worldOf c` is the translated `World` trait computed from an engine spec
configuration `c`: every method returns the configuration's function of its
modeled arguments (the doc comment of each method in `src/world.rs` names
that function). `accountsOf` is the account store as the spec keeps it
(`SshSpec.State.accounts`), changed only by a password change. Bytes are
`Octets`, byte lists that fit in memory, so a buffer reads as its own list
(`modelOf`).

Machine limits (owner decision 1, 2026-11-18): byte strings must fit in
memory. `Supported c` names the configuration constants every run reads
(the identification, the offers, the payload limit); a byte string the
configuration computes from a method's arguments is returned whenever it
fits (`Fits`, the premise of those fields of `Laws`). A string that does not
fit becomes the empty one, which no law speaks about. `laws_worldOf` gives
every field of `Laws` for every valid supported configuration, and the
example configuration is supported (`Run.config_supported`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines.World

open View

/-- Bytes that fit in memory. -/
abbrev Octets := { l : Ssh.Bytes // l.length ≤ Usize.max }

/-- A byte list as `Octets`; empty when it does not fit in memory. -/
def Octets.of (l : Ssh.Bytes) : Octets :=
  if h : l.length ≤ Usize.max then ⟨l, h⟩ else ⟨[], by simp⟩

theorem Octets.of_val {l : Ssh.Bytes} (h : l.length ≤ Usize.max) : (Octets.of l).val = l := by
  simp [Octets.of, h]

/-- A list as a vector, when it fits. -/
def vecOf {T : Type} (l : List T) : alloc.vec.Vec T :=
  if h : l.length ≤ Usize.max then alloc.vec.Vec.from l h else alloc.vec.Vec.new T

theorem vecOf_val {T : Type} {l : List T} (h : l.length ≤ Usize.max) : (vecOf l).val = l := by
  simp [vecOf, h]

def u8Of (x : UInt8) : Std.U8 := { bv := x.toBitVec }
def u32Of (x : UInt32) : Std.U32 := { bv := x.toBitVec }

theorem u8_u8Of (x : UInt8) : u8 (u8Of x) = x := rfl
theorem u32_u32Of (x : UInt32) : u32 (u32Of x) = x := rfl

/-- `Octets` as the translated `Bytes` trait: a value reads as its own bytes. -/
def octetsBytes : world.Bytes Octets where
  corecloneCloneInst := { clone := fun b => ok b }
  coreconvertAsRefSelfSliceU8Inst :=
    { as_ref := fun b => ok (Slice.from (b.val.map u8Of) (by simpa using b.property)) }
  empty := ok ⟨[], by simp⟩
  part := fun b start stop =>
    ok ⟨(b.val.drop start.val).take (stop.val - start.val), by
      have := b.property
      simp only [List.length_take, List.length_drop]
      omega⟩

/-- The account store a password change updates: RFC 4252 section 8 records
the new normalized password and clears expiry (`SshSpec` process). -/
abbrev Store := Ssh.Bytes → Option SshSpec.Account

/-- The meaning of the configuration world's values: bytes are themselves,
numbers and materials are the spec's, and the account store is itself. -/
def modelOf (_c : SshSpec.Config) : Model Octets Int SshSpec.Material Store :=
  ⟨Subtype.val, id, id, id⟩

def kexOf (k : Ssh.KexInit) : types.KexInit Octets :=
  { cookie := .of k.cookie, kex := vecOf (k.kexAlgs.map .of),
    host_key := vecOf (k.hostKeyAlgs.map .of), enc_c2s := vecOf (k.encC2S.map .of),
    enc_s2c := vecOf (k.encS2C.map .of), mac_c2s := vecOf (k.macC2S.map .of),
    mac_s2c := vecOf (k.macS2C.map .of), comp_c2s := vecOf (k.compC2S.map .of),
    comp_s2c := vecOf (k.compS2C.map .of), lang_c2s := vecOf (k.langC2S.map .of),
    lang_s2c := vecOf (k.langS2C.map .of), first_kex_follows := k.firstKexFollows,
    reserved := u32Of k.reserved }

def negotiatedOf (n : Ssh.Negotiated) : types.Negotiated Octets :=
  { kex := .of n.kex, host_key := .of n.hostKey, enc_c2s := .of n.encC2S,
    enc_s2c := .of n.encS2C, mac_c2s := .of n.macC2S, mac_s2c := .of n.macS2C,
    comp_c2s := .of n.compC2S, comp_s2c := .of n.compS2C }

/-- RFC 4252 sections 7-9: a plan method by its name. -/
def methodOf? (label : Ssh.Bytes) : Option types.Method :=
  if label = SshSpec.«name» "publickey" then some .Publickey
  else if label = SshSpec.«name» "password" then some .Password
  else if label = SshSpec.«name» "hostbased" then some .Hostbased
  else none

/-- The configured plans as vectors of methods. -/
def plansOf (plans : List (List Ssh.Bytes)) : Slice (alloc.vec.Vec types.Method) :=
  let vs := plans.map (fun p => vecOf (p.filterMap methodOf?))
  if h : vs.length ≤ Usize.max then Slice.from vs h else Slice.from [] (by simp)

/-- RFC 4252 sections 7-9: a valid configuration's plans name only the three
methods the engine implements (`Config.Valid`), so reading each name as a
method and back gives the plan. -/
theorem method_methodOf {x : Ssh.Bytes}
    (h : x = SshSpec.«name» "publickey" ∨ x = SshSpec.«name» "password" ∨
      x = SshSpec.«name» "hostbased") : (methodOf? x).map method = some x := by
  rcases h with rfl | rfl | rfl <;> decide

theorem filterMap_methodOf {p : List Ssh.Bytes}
    (h : ∀ x ∈ p, x = SshSpec.«name» "publickey" ∨ x = SshSpec.«name» "password" ∨
      x = SshSpec.«name» "hostbased") : (p.filterMap methodOf?).map method = p := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    have hx := method_methodOf (h x (by simp))
    rcases hm : methodOf? x with _ | y
    · rw [hm] at hx; cases hx
    · rw [hm] at hx
      simp only [List.filterMap_cons, hm, List.map_cons, ih (fun z hz => h z (by simp [hz]))]
      simpa using hx

theorem plansOf_spec {c : SshSpec.Config} (valid : c.Valid) {u s : Ssh.Bytes}
    (outer : (c.plans u s).length ≤ Usize.max) (inner : ∀ p ∈ c.plans u s, p.length ≤ Usize.max) :
    (plansOf (c.plans u s)).val.map (fun p => p.val.map method) = c.plans u s := by
  have names : ∀ p ∈ c.plans u s, ∀ x ∈ p, x = SshSpec.«name» "publickey" ∨
      x = SshSpec.«name» "password" ∨ x = SshSpec.«name» "hostbased" := by
    intro p hp x hx
    rcases (valid.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u s p hp).2 x hx with h | h | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have short : ((c.plans u s).map fun p => vecOf (p.filterMap methodOf?)).length ≤ Usize.max := by
    simpa using outer
  simp only [plansOf, short, ↓reduceDIte, Slice.from_val, List.map_map]
  conv => rhs; rw [← List.map_id (c.plans u s)]
  apply List.map_congr_left
  intro p hp
  simp only [Function.comp_apply, id]
  rw [vecOf_val (le_trans (List.length_filterMap_le _ _) (inner p hp))]
  exact filterMap_methodOf (names p hp)

/-- A size as a u64, saturated at the largest one. -/
def saturate (n : Nat) : Std.U64 := { bv := BitVec.ofNat 64 (min n (2 ^ 64 - 1)) }

theorem saturate_val (n : Nat) : (saturate n).val = min n (2 ^ 64 - 1) := by
  have : min n (2 ^ 64 - 1) < 2 ^ 64 := by omega
  simp only [saturate, UScalar.val]
  exact Nat.mod_eq_of_lt this

/-- The configuration's services as the translated `World` trait. Each
method is the configuration function its doc comment in `src/world.rs`
names. -/
noncomputable def worldOf (c : SshSpec.Config) : world.World Unit Octets Int SshSpec.Material where
  identification := fun _ => ok ⟨.of c.identification.proto, .of c.identification.software,
    c.identification.comments.map .of⟩
  ident_valid := fun _ v => ok (c.codec.identificationValid (ident (modelOf c) v))
  ident_body := fun _ v => ok (.of (c.codec.identificationBody (ident (modelOf c) v)))
  offer := fun _ e => ok (kexOf (c.offer e.val))
  cookie := fun _ i => ok (.of (c.crypto.cookie c.connection i.val))
  kex_payload := fun _ k => ok (.of (c.codec.kexPayload (kex (modelOf c) k)))
  host_key := fun _ e alg => ok (.of (c.hostKey e.val alg.val))
  dh_public := fun _ g draw => ok (c.crypto.modPow 2 (exponent c g draw) (groupPrime g))
  dh_shared := fun _ g draw e => ok (c.crypto.modPow e.toNat (exponent c g draw) (groupPrime g))
  dh_in_range := fun _ g x => ok (decide (1 < x ∧ x < (groupPrime g : Int) - 1))
  hash := fun _ fs => ok (.of (c.crypto.sha1 (fs.val.map (field (modelOf c)))))
  sign := fun _ alg key h => ok (.of (c.crypto.sign alg.val key.val h.val))
  material := fun _ n k h sid =>
    ok (SshSpec.deriveMaterial c.crypto (negotiated (modelOf c) n) k h.val sid.val)
  clone_num := fun _ n => ok n
  clone_material := fun _ x => ok x
  negotiated := fun _ x => ok (negotiatedOf x.negotiated)
  verify := fun _ alg key fs sig =>
    ok (c.crypto.verify alg.val key.val (fs.val.map (field (modelOf c))) sig.val)
  service_available := fun _ s => ok (c.serviceAvailable s.val)
  plans := fun _ user service => ok (plansOf (c.plans user.val service.val))
  normalize_user := fun _ u => ok (.of (c.normalizeUser u.val))
  normalize_password := fun _ p => ok (.of (c.normalizePassword p.val))
  password_acceptable := fun _ p => ok (c.passwordAcceptable p.val)
  password_change_supported := fun _ => ok c.passwordChangeSupported
  hostbased_supported := fun _ => ok c.hostbasedSupported
  host_key_belongs := fun _ alg key host => ok (c.hostKeyBelongs alg.val key.val host.val)
  host_login_allowed := fun _ user host client => ok (c.hostLoginAllowed user.val host.val client.val)
  host_address_matches := fun _ host => ok (c.hostAddressMatches host.val)
  host_address_check_possible := fun _ => ok c.hostAddressCheckPossible
  auth_algorithm := fun _ alg => ok (decide (alg.val ∈ c.authAlgorithms))
  change_prompt := fun _ => ok (.of c.changePrompt)
  fake_x11_cookie := fun _ i => ok (.of (c.crypto.fakeX11Cookie c.connection i.val))
  transport_service_permitted := fun _ s => ok (c.transportServicePermitted s.val)
  supported_channel := fun _ k => ok (c.supportedChannel (chanType (modelOf c) k))
  authorize_open := fun _ user k => ok (c.authorizeOpen user.val (chanType (modelOf c) k))
  authorize_request := fun _ user r => ok (c.authorizeRequest user.val (chanReq (modelOf c) r))
  terminal_modes := fun _ b => ok (vecOf (((c.codec.terminalModes b.val).filter
    (fun x => c.knownTerminalMode x.1)).map fun x => ⟨u8Of x.1, u32Of x.2⟩))
  filter_display := fun _ b => ok (.of (c.codec.filterDisplay b.val))
  environment_allowed := fun _ label => ok (c.environmentAllowed label.val)
  privileges_dropped := fun _ => ok c.privilegesDropped
  signals_supported := fun _ => ok c.signalsSupported
  authorize_forward := fun _ user address port =>
    ok (c.authorizeForward user.val (Ssh.bindScope address.val) (u32 port))
  listener_matches := fun _ bound address =>
    ok (c.listenerMatches (Ssh.bindScope bound.val) address.val)
  port_available := fun _ granted address port =>
    ok (c.portAvailable (granted.val.map fun f => (Ssh.bindScope f.address.val, u32 f.port))
      (Ssh.bindScope address.val) (u32 port))
  send_valid := fun _ x => ok (c.codec.messageSendValid (msg (modelOf c) x))
  encoded_size := fun _ x => ok (saturate (c.codec.encodedSize (msg (modelOf c) x)))
  send_payload_limit := fun _ k => ok (saturate (c.codec.sendPayloadLimit k))
  bound_port_data := fun _ port => ok (.of (c.codec.boundPortData (u32 port)))
  parse_bound_port := fun _ data => ok ((c.codec.parseBoundPort data.val).map u32Of)

/-- The account store as the translated `Accounts` trait (`src/world.rs`). -/
def accountsOf : world.Accounts Store Octets where
  known := fun a user => ok (a user.val).isSome
  expired := fun a user => ok (((a user.val).map (·.expired)).getD false)
  privileged := fun a user => ok (((a user.val).map (·.privileged)).getD false)
  password_is := fun a user password =>
    ok (((a user.val).bind (·.password)) == some password.val)
  key_authorized := fun a user alg key =>
    ok (((a user.val).map fun acc => decide ((alg.val, key.val) ∈ acc.publicKeys)).getD false)
  set_password := fun a user password => ok fun u =>
    if u = user.val then (a u).map fun acc => { acc with password := some password.val, expired := false }
    else a u

/-- RFC 4253 section 6.1 and owner decision 1 (machine limits): the byte
strings of the configuration that the proved steps read fit in memory, and
the payload limit is a u64 below its largest value. -/
structure Supported (c : SshSpec.Config) : Prop where
  identification : c.identification.proto.length ≤ Usize.max ∧
    c.identification.software.length ≤ Usize.max ∧
    ∀ x ∈ c.identification.comments, x.length ≤ Usize.max
  offer : ∀ e, ∀ l ∈ [(c.offer e).kexAlgs, (c.offer e).hostKeyAlgs, (c.offer e).encC2S,
      (c.offer e).encS2C, (c.offer e).macC2S, (c.offer e).macS2C, (c.offer e).compC2S,
      (c.offer e).compS2C, (c.offer e).langC2S, (c.offer e).langS2C],
    l.length ≤ Usize.max ∧ ∀ x ∈ l, x.length ≤ Usize.max
  offerCookie : ∀ e, (c.offer e).cookie.length ≤ Usize.max
  payloadLimit : ∀ k, c.codec.sendPayloadLimit k < 2 ^ 64 - 1
  /-- A DEBUG text that fits in memory still fits once filtered for display
  (RFC 4251 section 9.2 lets the filter replace a control character with a
  longer safe sequence). -/
  displayFits : ∀ b : Ssh.Bytes, b.length ≤ Usize.max →
    (c.codec.filterDisplay b).length ≤ Usize.max

theorem kex_kexOf {c : SshSpec.Config} (supported : Supported c) (e : Nat) :
    kex (modelOf c) (kexOf (c.offer e)) = c.offer e := by
  have lists := supported.offer e
  have fits : ∀ l ∈ [(c.offer e).kexAlgs, (c.offer e).hostKeyAlgs, (c.offer e).encC2S,
      (c.offer e).encS2C, (c.offer e).macC2S, (c.offer e).macS2C, (c.offer e).compC2S,
      (c.offer e).compS2C, (c.offer e).langC2S, (c.offer e).langS2C],
      ((vecOf (l.map Octets.of)).val.map Subtype.val) = l := by
    intro l member
    obtain ⟨length, each⟩ := lists l member
    rw [vecOf_val (by simpa using length), List.map_map]
    conv => rhs; rw [← List.map_id l]
    exact List.map_congr_left fun x hx => Octets.of_val (each x hx)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at fits
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := fits
  simp only [kex, kexOf, modelOf, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, u32_u32Of,
    Octets.of_val (supported.offerCookie e)]

/-- The configuration's world meets the laws of the proved steps, for every
valid configuration inside the machine limits. -/
theorem laws_worldOf (c : SshSpec.Config) (valid : c.Valid) (supported : Supported c) :
    Laws octetsBytes (worldOf c) accountsOf (modelOf c) c () where
  empty := ⟨_, rfl, rfl⟩
  identification := ⟨_, rfl, by
    obtain ⟨proto, software, comments⟩ := supported.identification
    simp only [ident, modelOf, Octets.of_val proto, Octets.of_val software, Option.map_map]
    rcases hc : c.identification.comments with _ | x
    · simp only [Option.map_none]; rw [← hc]
    · simp only [Option.map_some, Function.comp_apply,
        Octets.of_val (comments x (by simp [hc]))]
      rw [← hc]⟩
  identValid := fun _ => rfl
  identBody := fun _ fits => ⟨_, rfl, Octets.of_val fits⟩
  offer := fun e => ⟨_, rfl, kex_kexOf supported e.val⟩
  cookie := fun i => ⟨_, rfl, Octets.of_val (by
    have : (16 : Nat) ≤ Usize.max := by scalar_tac
    rw [valid.2.2.2.2.1 i.val]
    exact this)⟩
  kexPayload := fun _ fits => ⟨_, rfl, Octets.of_val fits⟩
  hostKey := fun _ _ fits => ⟨_, rfl, Octets.of_val fits⟩
  dhPublic := fun _ _ => ⟨_, rfl, rfl⟩
  dhShared := fun _ _ _ => ⟨_, rfl, rfl⟩
  dhInRange := fun _ _ => rfl
  hash := fun _ => ⟨_, rfl, Octets.of_val (by
    have : (20 : Nat) ≤ Usize.max := by scalar_tac
    rw [valid.2.2.2.2.2.2.1]
    exact this)⟩
  sign := fun _ _ _ fits => ⟨_, rfl, Octets.of_val fits⟩
  material := fun _ _ _ _ => ⟨_, rfl, rfl⟩
  cloneNum := fun _ => rfl
  negotiated := fun x fits => ⟨_, rfl, by
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := fits
    simp only [modelOf, id] at f1 f2 f3 f4 f5 f6 f7 f8 ⊢
    simp only [negotiated, negotiatedOf, Octets.of_val f1, Octets.of_val f2, Octets.of_val f3,
      Octets.of_val f4, Octets.of_val f5, Octets.of_val f6, Octets.of_val f7,
      Octets.of_val f8]⟩
  verify := fun _ _ _ _ => rfl
  serviceAvailable := fun _ => rfl
  plans := fun _ _ outer inner => ⟨_, rfl, plansOf_spec valid outer inner⟩
  normalizeUser := fun _ fits => ⟨_, rfl, Octets.of_val fits⟩
  normalizePassword := fun _ fits => ⟨_, rfl, Octets.of_val fits⟩
  passwordAcceptable := fun _ => rfl
  passwordChangeSupported := rfl
  hostbasedSupported := rfl
  hostKeyBelongs := fun _ _ _ => rfl
  hostLoginAllowed := fun _ _ _ => rfl
  hostAddressMatches := fun _ => rfl
  hostAddressCheckPossible := rfl
  authAlgorithm := fun _ => rfl
  changePrompt := fun fits => ⟨_, rfl, Octets.of_val fits⟩
  fakeX11Cookie := fun _ fits => ⟨_, rfl, Octets.of_val fits⟩
  transportServicePermitted := fun _ => rfl
  supportedChannel := fun _ => rfl
  authorizeOpen := fun _ _ => rfl
  authorizeRequest := fun _ _ => rfl
  terminalModes := fun b => ⟨_, rfl, by
    have short : (((c.codec.terminalModes b.val).filter (fun x => c.knownTerminalMode x.1)).map
        fun x => (⟨u8Of x.1, u32Of x.2⟩ : types.TerminalMode)).length ≤ Usize.max := by
      rw [List.length_map]
      exact le_trans (List.length_filter_le _ _)
        (le_trans (c.codec.terminalModes_length b.val) b.property)
    have same : (mode ∘ fun x : UInt8 × UInt32 => (⟨u8Of x.1, u32Of x.2⟩ : types.TerminalMode)) =
        id := funext fun _ => rfl
    rw [vecOf_val short, List.map_map, same, List.map_id]
    rfl⟩
  filterDisplay := fun b =>
    ⟨_, rfl, Octets.of_val (supported.displayFits b.val b.property)⟩
  environmentAllowed := fun _ => rfl
  privilegesDropped := rfl
  signalsSupported := rfl
  authorizeForward := fun _ _ _ => rfl
  listenerMatches := fun _ _ => rfl
  portAvailable := fun _ _ _ => rfl
  boundPortData := fun port => ⟨_, rfl, Octets.of_val (by
    rw [c.codec.boundPortData_length]; scalar_tac)⟩
  parseBoundPort := fun _ => ⟨_, rfl, by
    have same : u32 ∘ u32Of = id := funext u32_u32Of
    rw [Option.map_map, same, Option.map_id]
    rfl⟩
  part := fun _ _ _ _ _ => ⟨_, rfl, rfl⟩
  known := fun _ _ => rfl
  expired := fun _ _ => rfl
  privileged := fun _ _ => rfl
  passwordIs := fun _ _ _ => rfl
  keyAuthorized := fun _ _ _ _ => rfl
  setPassword := fun _ _ _ => ⟨_, rfl, rfl⟩
  cloneMaterial := fun _ => rfl
  cloneBytes := fun _ => rfl
  asRef := fun b => ⟨_, rfl, by rw [Slice.from_val, List.map_map]; exact List.map_id _⟩
  sendValid := fun _ => rfl
  encodedSize := fun _ => ⟨_, rfl, saturate_val _⟩
  payloadLimit := fun k => ⟨_, rfl, by
    have := supported.payloadLimit (k.map (modelOf c).material)
    rw [saturate_val]
    simp only [modelOf, Option.map_id, id_eq] at this ⊢
    omega, by
    have := supported.payloadLimit (k.map (modelOf c).material)
    rw [saturate_val]
    simp only [modelOf, Option.map_id, id_eq] at this ⊢
    omega⟩

end SshRefines.World

#print axioms SshRefines.World.laws_worldOf
