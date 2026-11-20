import SshWork.Tables

/-! # Check 5: transport receive (RFC 4253 sections 7-11)

Counted forms of the receive path: key exchange initiation and
negotiation, the strict KEX markers, the DH exchange with key derivation,
NEWKEYS, the dispatch of every received message and the rekey a receive
may start. The KEXINIT bound is linear in the bytes of the received
name-lists for a fixed local offer (`receiveKexinitW_work`); every other
received message costs a constant.

Key derivation (RFC 4253 section 7.2) is counted: each hash is one `Crypto`
call and appending its output costs its 20 or 32 bytes (`Config.Valid`
fixes the length of each hash); the loop count is the key length, which
the RFC's fixed algorithm tables bound by 32 bytes. -/

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace SshSpec.Counted

open Ssh SshSpec SshSpec.Channels

/-! ## Straight-line helpers

These are record updates and at most two queue appends; they are charged
the appends and one per field group they rewrite, read off the definition. -/

def stopW (s : State) (reason : UInt32) : State × Nat := (stop s reason, 5)
def emitW (s : State) (m : Message) : State × Nat := (emit s m, 3)
def disconnectW (s : State) (reason : UInt32) : State × Nat := (disconnect s reason, 8)
def beginExchangeW (c : Config) (s : State) : State × Nat := (beginExchange c s, 5)

/-! ## Key derivation (RFC 4253 section 7.2) -/

theorem hashLength_le (alg : Ssh.HashAlg) : hashLength alg ≤ 32 := by
  cases alg <;> decide

/-- One hash call and the append of its output per extension. -/
def extendKeyW (crypto : Crypto) (alg : Ssh.HashAlg) (k : Int) (h : Bytes) :
    Nat → Bytes → Bytes × Nat
  | 0, acc => (acc, 1)
  | n + 1, acc =>
    let more := crypto.hash alg [.mpint k, .raw h, .raw acc]
    let rest := extendKeyW crypto alg k h n (acc ++ more)
    (rest.1, rest.2 + more.length + 1)

theorem extendKeyW_value (crypto : Crypto) (alg : Ssh.HashAlg) (k : Int) (h : Bytes) (n : Nat)
    (acc : Bytes) : (extendKeyW crypto alg k h n acc).1 = extendKey crypto alg k h n acc := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih => simp only [extendKeyW, extendKey, ih]

theorem extendKeyW_work (crypto : Crypto)
    (sha : ∀ alg f, (crypto.hash alg f).length = hashLength alg) (alg : Ssh.HashAlg) (k : Int)
    (h : Bytes) (n : Nat) (acc : Bytes) : (extendKeyW crypto alg k h n acc).2 ≤ 33 * n + 1 := by
  induction n generalizing acc with
  | zero => simp [extendKeyW]
  | succ n ih =>
    have := ih (acc ++ crypto.hash alg [.mpint k, .raw h, .raw acc])
    have := hashLength_le alg
    simp only [extendKeyW, sha]
    omega

def deriveKeyW (crypto : Crypto) (alg : Ssh.HashAlg) (k : Int) (h sid : Bytes) (letter : UInt8)
    (n : Nat) : Bytes × Nat :=
  let first := crypto.hash alg [.mpint k, .raw h, .byte letter, .raw sid]
  let e := extendKeyW crypto alg k h n first
  (e.1.take n, e.2 + 2)

theorem deriveKeyW_value (crypto : Crypto) (alg : Ssh.HashAlg) (k : Int) (h sid : Bytes)
    (letter : UInt8) (n : Nat) :
    (deriveKeyW crypto alg k h sid letter n).1 = deriveKey crypto alg k h sid letter n := by
  simp only [deriveKeyW, deriveKey, extendKeyW_value]

theorem deriveKeyW_work (crypto : Crypto)
    (sha : ∀ alg f, (crypto.hash alg f).length = hashLength alg) (alg : Ssh.HashAlg) (k : Int)
    (h sid : Bytes) (letter : UInt8) (n : Nat) :
    (deriveKeyW crypto alg k h sid letter n).2 ≤ 33 * n + 3 := by
  have := extendKeyW_work crypto sha alg k h n
    (crypto.hash alg [.mpint k, .raw h, .byte letter, .raw sid])
  simp only [deriveKeyW]
  omega

def ivLength (a : Bytes) : Nat := ((Ssh.cipherAlgOf a).map Ssh.CipherAlg.ivLen).getD 0
def keyLength (a : Bytes) : Nat := ((Ssh.cipherAlgOf a).map Ssh.CipherAlg.keyLen).getD 0
def macLength (a : Bytes) : Nat := ((Ssh.macAlgOf a).map Ssh.MacAlg.keyLen).getD 0

theorem ivLength_le (a : Bytes) : ivLength a ≤ 16 := by
  unfold ivLength
  cases h : Ssh.cipherAlgOf a with
  | none => simp
  | some alg =>
    cases alg with
    | cbc b _ => cases b <;> simp [Ssh.CipherAlg.ivLen, Ssh.BlockAlg.blockLen]
    | _ => simp [Ssh.CipherAlg.ivLen]

/-- RFC 4253 section 6.3: every named cipher has a key of at most 32 bytes. -/
theorem keyLength_le (a : Bytes) : keyLength a ≤ 32 := by
  have choose (p : Prop) [Decidable p] (left right : Option Ssh.CipherAlg)
      (hl : ∀ x, left = some x → x.keyLen ≤ 32)
      (hr : ∀ x, right = some x → x.keyLen ≤ 32) :
      ∀ x, (if p then left else right) = some x → x.keyLen ≤ 32 := by
    intro x same
    split at same
    · exact hl x same
    · exact hr x same
  have bound : ∀ x, Ssh.cipherAlgOf a = some x → x.keyLen ≤ 32 := by
    unfold Ssh.cipherAlgOf
    repeat' apply choose
    all_goals intro x same
    all_goals cases same
    all_goals decide
  unfold keyLength
  cases h : Ssh.cipherAlgOf a with
  | none => simp
  | some x => simpa using bound x h

theorem macLength_le (a : Bytes) : macLength a ≤ 20 := by
  unfold macLength
  cases Ssh.macAlgOf a with
  | none => simp
  | some m => cases m <;> simp [Ssh.MacAlg.keyLen]

def deriveMaterialW (cr : Crypto) (alg : Ssh.HashAlg) (n : Negotiated) (k : Int) (h sid : Bytes) :
    Material × Nat :=
  let a := deriveKeyW cr alg k h sid 65 (ivLength n.encC2S)
  let c := deriveKeyW cr alg k h sid 67 (keyLength n.encC2S)
  let e := deriveKeyW cr alg k h sid 69 (macLength n.macC2S)
  let b := deriveKeyW cr alg k h sid 66 (ivLength n.encS2C)
  let d := deriveKeyW cr alg k h sid 68 (keyLength n.encS2C)
  let f := deriveKeyW cr alg k h sid 70 (macLength n.macS2C)
  (⟨n, ⟨a.1, c.1, e.1⟩, ⟨b.1, d.1, f.1⟩⟩, a.2 + b.2 + c.2 + d.2 + e.2 + f.2 + 1)

theorem deriveMaterialW_value (cr : Crypto) (alg : Ssh.HashAlg) (n : Negotiated) (k : Int)
    (h sid : Bytes) : (deriveMaterialW cr alg n k h sid).1 = deriveMaterial cr alg n k h sid := by
  simp only [deriveMaterialW, deriveMaterial, deriveKeyW_value, ivLength, keyLength, macLength]

/-- At most 6 derivations of at most 32 bytes: a constant. -/
theorem deriveMaterialW_work (cr : Crypto)
    (sha : ∀ alg f, (cr.hash alg f).length = hashLength alg) (alg : Ssh.HashAlg) (n : Negotiated)
    (k : Int) (h sid : Bytes) : (deriveMaterialW cr alg n k h sid).2 ≤ 4600 := by
  have := deriveKeyW_work cr sha alg k h sid 65 (ivLength n.encC2S)
  have := deriveKeyW_work cr sha alg k h sid 67 (keyLength n.encC2S)
  have := deriveKeyW_work cr sha alg k h sid 69 (macLength n.macC2S)
  have := deriveKeyW_work cr sha alg k h sid 66 (ivLength n.encS2C)
  have := deriveKeyW_work cr sha alg k h sid 68 (keyLength n.encS2C)
  have := deriveKeyW_work cr sha alg k h sid 70 (macLength n.macS2C)
  have := ivLength_le n.encC2S
  have := ivLength_le n.encS2C
  have := keyLength_le n.encC2S
  have := keyLength_le n.encS2C
  have := macLength_le n.macC2S
  have := macLength_le n.macS2C
  simp only [deriveMaterialW]
  omega

/-! ## The DH exchange (RFC 4253 section 8) -/

/-- RFC 4253 sections 8.1-8.2, RFC 9142 section 3.2.2: the method, by at most three
comparisons with fixed names. -/
def kexOfW (method : Bytes) : Option Kex × Nat :=
  let one := bytesEqW method («name» "diffie-hellman-group1-sha1")
  let fourteen := bytesEqW method («name» "diffie-hellman-group14-sha1")
  let wide := bytesEqW method («name» "diffie-hellman-group14-sha256")
  (kexOf method, one.2 + fourteen.2 + wide.2)

theorem kexOfW_value (method : Bytes) : (kexOfW method).1 = kexOf method := rfl

theorem kexOfW_work (method : Bytes) : (kexOfW method).2 ≤ 85 := by
  have := bytesEqW_le_right method («name» "diffie-hellman-group1-sha1")
  have := bytesEqW_le_right method («name» "diffie-hellman-group14-sha1")
  have := bytesEqW_le_right method («name» "diffie-hellman-group14-sha256")
  have l1 : («name» "diffie-hellman-group1-sha1").length = 26 := by decide
  have l14 : («name» "diffie-hellman-group14-sha1").length = 27 := by decide
  have l256 : («name» "diffie-hellman-group14-sha256").length = 29 := by decide
  simp only [kexOfW]
  omega

/-- The exchange: the method from the negotiated name, then the peer's e is checked
(RFC 4253 section 8), then the exponent and f, each one call, and f is checked. The
transcript fields are eight codec values, then one call each for K (the second modular
exponentiation), the hash and the signature, then key derivation and two appends. -/
def receiveDhW (c : Config) (s : State) (e : Int) : State × Nat :=
  match s.exchange with
  | none => (disconnect s 2, 9)
  | some x => match x.negotiated with
    | none => (disconnect s 2, 9)
    | some n =>
      if x.material.isSome || x.peer.isNone || x.pendingDh.isSome then (disconnect s 2, 9)
      else if !x.ownSent then ({ s with exchange := some { x with pendingDh := some e } }, 2)
      else if s.peerIdentification.isNone then (disconnect s 2, 9)
      else
        let g := kexOfW n.kex
        match g.1 with
        | none => (disconnect s 3, g.2 + 10)
        | some m =>
        let p := groupPrime m
        if e ≤ 1 || (p : Int) - 1 ≤ e then (disconnect s 3, g.2 + 10)
        else
          let q := (p - 1) / 2
          let y := c.crypto.exponent c.connection s.randomIndex q
          let f := c.crypto.modPow 2 y p
          if f ≤ 1 || p - 1 ≤ f then (disconnect s 3, g.2 + 12)
          else
            let k := c.crypto.modPow e.toNat y p
            let host := c.hostKey s.sendEpoch n.hostKey
            let h := c.crypto.hash m.hash (exchangeFields c s x host e f k)
            let sid := s.sessionId.getD h
            let dm := deriveMaterialW c.crypto m.hash n k h sid
            ({ s with
                sessionId := some sid
                randomIndex := s.randomIndex + 1
                exchange := some { x with material := some dm.1 }
                transportReady := s.transportReady ++
                  [.kexdhReply host f (c.crypto.sign n.hostKey host h), .newkeys] },
              g.2 + dm.2 + 24)

theorem receiveDhW_value (c : Config) (s : State) (e : Int) :
    (receiveDhW c s e).1 = receiveDh c s e := by
  unfold receiveDhW receiveDh
  rcases hx : s.exchange with _ | x
  · rfl
  · dsimp only
    rcases hn : x.negotiated with _ | n
    · rfl
    · dsimp only
      simp only [kexOfW_value, deriveMaterialW_value]
      split_ifs
      · rfl
      · rfl
      · rfl
      · rcases kexOf n.kex with _ | m
        · rfl
        · dsimp only
          split_ifs <;> rfl

theorem receiveDhW_work (c : Config) (sha : ∀ alg f, (c.crypto.hash alg f).length = hashLength alg)
    (s : State) (e : Int) : (receiveDhW c s e).2 ≤ 4709 := by
  unfold receiveDhW
  split
  · simp
  · split
    · simp
    · rename_i n _
      dsimp only
      have := kexOfW_work n.kex
      have := fun alg k h sid => deriveMaterialW_work c.crypto sha alg n k h sid
      split_ifs
      · simp
      · simp
      · simp
      · split
        · omega
        · split_ifs <;> simp only <;> grind

/-! ## KEXINIT (RFC 4253 sections 7.1, 9) -/

/-- The length of a name-list's first name. -/
def headLength (l : List Bytes) : Nat := (l.head?.map List.length).getD 0

theorem headLength_le (l : List Bytes) : headLength l ≤ names l := by
  cases l with
  | nil => simp [headLength]
  | cons a rest =>
    simp only [headLength, List.head?_cons, Option.map_some, Option.getD_some, names,
      List.map_cons, List.sum_cons]
    omega

/-- RFC 4253 sections 7 and 7.1: whether the client's guess is wrong, after a
negotiation that succeeded: the client's and the server's first kex and host
key names compared, each comparison charged the client name's full length. -/
def wrongGuessW (c s : KexInit) : Bool × Nat :=
  (wrongGuess c s, headLength c.kexAlgs + headLength c.hostKeyAlgs + 3)

theorem wrongGuessW_value (c s : KexInit) : (wrongGuessW c s).1 = wrongGuess c s := rfl

theorem wrongGuessW_work (c s : KexInit) :
    (wrongGuessW c s).2 ≤ kexinitNames c + 3 := by
  have := headLength_le c.kexAlgs
  have := headLength_le c.hostKeyAlgs
  have : names c.kexAlgs + names c.hostKeyAlgs ≤ kexinitNames c := by unfold kexinitNames; omega
  simp only [wrongGuessW]
  omega

/-- The local KEXINIT a received KEXINIT is negotiated against: the active
exchange's, or the fresh offer a new exchange would send. Its lists are
configuration (`Config.offer`). -/
def ownOffer (c : Config) (s : State) : KexInit :=
  match s.exchange with
  | some x => x.own
  | none => freshOffer c s

/-- What strict KEX and RFC 8308 read of the first KEXINITs: the two
marker pairs in the peer's and our kex_algorithms, and "ext-info-s" in ours. -/
def strictBound (own k : KexInit) : Nat := 44 * kexinitNames k + 56 * offerWidth own + 8

/-- Strict KEX section 3.1, RFC 8308 section 2.1: the markers of the first KEXINITs, each a
search of a kex_algorithms list for a fixed name. -/
def firstKexinitRefusedW (s : State) (peer : KexInit) : (Bool × State) × Nat :=
  (firstKexinitRefused s peer,
    if s.sessionId.isSome then 1 else
      match s.exchange with
      | none => 3
      | some x =>
        (memW Ssh.strictClient peer.kexAlgs).2 + (memW Ssh.strictServer x.own.kexAlgs).2 +
          (memW Ssh.strictClientV00 peer.kexAlgs).2 + (memW Ssh.strictServerV00 x.own.kexAlgs).2 +
          (memW («name» "ext-info-s") x.own.kexAlgs).2 + 3)

theorem firstKexinitRefusedW_work (s : State) (peer : KexInit) (own : KexInit)
    (hown : ∀ x, s.exchange = some x → x.own = own) :
    (firstKexinitRefusedW s peer).2 ≤ strictBound own peer := by
  unfold firstKexinitRefusedW strictBound
  dsimp only
  split
  · omega
  · split
    · omega
    · rename_i x hx
      rw [hown x hx]
      have a := memW_work Ssh.strictClient peer.kexAlgs
      have b := memW_work Ssh.strictServer own.kexAlgs
      have a' := memW_work Ssh.strictClientV00 peer.kexAlgs
      have b' := memW_work Ssh.strictServerV00 own.kexAlgs
      have e := memW_work («name» "ext-info-s") own.kexAlgs
      have l1 : Ssh.strictClient.length = 12 := by decide
      have l2 : Ssh.strictServer.length = 12 := by decide
      have l3 : Ssh.strictClientV00.length = 28 := by decide
      have l4 : Ssh.strictServerV00.length = 28 := by decide
      have l5 : («name» "ext-info-s").length = 10 := by decide
      have p : peer.kexAlgs.length ≤ kexinitNames peer := by
        have := length_le_names peer.kexAlgs
        unfold kexinitNames; omega
      have o : own.kexAlgs.length ≤ offerWidth own := by unfold offerWidth; omega
      rw [l1] at a; rw [l2] at b; rw [l3] at a'; rw [l4] at b'; rw [l5] at e
      have : (12 + 2) * peer.kexAlgs.length + (28 + 2) * peer.kexAlgs.length ≤
          44 * kexinitNames peer := by omega
      have : (12 + 2) * own.kexAlgs.length + (28 + 2) * own.kexAlgs.length +
          (10 + 2) * own.kexAlgs.length ≤ 56 * offerWidth own := by omega
      omega

def receiveKexinitW (c : Config) (s : State) (k : KexInit) (payload : Bytes) : State × Nat :=
  let b : State × Nat := if s.exchange.isNone then beginExchangeW c s else (s, 1)
  let first := firstKexinitRefusedW b.1 k
  let t := first.1.2
  if first.1.1 then (disconnect t 2, b.2 + first.2 + 9) else
  match t.exchange with
  | none => (disconnect t 3, b.2 + first.2 + 9)
  | some x =>
    if x.peer.isSome then (disconnect t 2, b.2 + first.2 + 9)
    else
      let ng := negotiateW k x.own
      match ng.1 with
      | none => (disconnect t 3, b.2 + first.2 + ng.2 + 9)
      | some n =>
        let g := wrongGuessW k x.own
        ({ t with
            exchange := some { x with
              peer := some k
              peerPayload := payload
              negotiated := some n
              skipNext := g.1 } },
          b.2 + first.2 + ng.2 + g.2 + 2)

theorem receiveKexinitW_value (c : Config) (s : State) (k : KexInit) (payload : Bytes) :
    (receiveKexinitW c s k payload).1 = receiveKexinit c s k payload := by
  have first : (if s.exchange.isNone then beginExchangeW c s else (s, 1)).1 =
      (if s.exchange.isNone then beginExchange c s else s) := by split <;> rfl
  unfold receiveKexinitW receiveKexinit firstKexinitRefusedW
  dsimp only
  rw [first]
  generalize (if s.exchange.isNone then beginExchange c s else s) = u
  generalize firstKexinitRefused u k = f
  obtain ⟨r, v⟩ := f
  dsimp only
  split
  · rfl
  rcases hx : v.exchange with _ | x
  · rfl
  · dsimp only
    by_cases hp : x.peer.isSome = true
    · simp only [hp, ite_true]
    · simp only [hp, Bool.false_eq_true, ite_false]
      have hv := negotiateW_value k x.own
      generalize negotiateW k x.own = r at hv ⊢
      obtain ⟨o, w⟩ := r
      simp only at hv
      subst hv
      rcases negotiate k x.own with _ | n <;> rfl

theorem ownOffer_begin (c : Config) (s : State) (idle : s.exchange.isNone = true) :
    (beginExchange c s).exchange = some { own := ownOffer c s } := by
  cases h : s.exchange with
  | none => simp [beginExchange, ownOffer, h]
  | some x => simp [h] at idle

/-- The strict KEX markers change no exchange. -/
theorem firstKexinitRefused_exchange (s : State) (peer : KexInit) :
    (firstKexinitRefused s peer).2.exchange = s.exchange := by
  unfold firstKexinitRefused firstKexinit
  split
  · rfl
  · dsimp only
    split <;> split <;> rfl

/-- RFC 4253 section 7.1: a received KEXINIT costs two negotiations against
our own offer, each linear in the bytes of its name-lists, and the search
for the strict KEX and RFC 8308 markers. -/
theorem receiveKexinitW_work (c : Config) (s : State) (k : KexInit) (payload : Bytes) :
    (receiveKexinitW c s k payload).2 ≤
      2 * negotiateBound (ownOffer c s) k + kexinitNames k + strictBound (ownOffer c s) k + 25 := by
  have first : (if s.exchange.isNone then beginExchangeW c s else (s, 1)).2 ≤ 5 := by
    split <;> simp [beginExchangeW]
  have own : ∀ x, (if s.exchange.isNone then beginExchangeW c s else (s, 1)).1.exchange = some x →
      x.own = ownOffer c s := by
    intro x hx
    by_cases idle : s.exchange.isNone = true
    · simp only [idle, ite_true, beginExchangeW] at hx
      rw [ownOffer_begin c s idle] at hx
      cases hx; rfl
    · simp only [idle, Bool.false_eq_true, ite_false] at hx
      simp [ownOffer, hx]
  unfold receiveKexinitW
  dsimp only
  generalize (if s.exchange.isNone then beginExchangeW c s else (s, 1)) = b at first own
  have strict := firstKexinitRefusedW_work b.1 k (ownOffer c s) own
  have own' : ∀ x, (firstKexinitRefusedW b.1 k).1.2.exchange = some x → x.own = ownOffer c s := by
    intro x hx
    simp only [firstKexinitRefusedW, firstKexinitRefused_exchange] at hx
    exact own x hx
  generalize firstKexinitRefusedW b.1 k = f at strict own'
  split
  · omega
  rcases hx : f.1.2.exchange with _ | x
  · dsimp only; omega
  · dsimp only
    have ho := own' x hx
    rw [← ho] at strict ⊢
    have ng := negotiateW_bound k x.own
    have wg := wrongGuessW_work k x.own
    split_ifs
    · omega
    · split <;> omega

/-! ## NEWKEYS (RFC 4253 section 7.3) -/

def receiveNewkeysW (s : State) : State × Nat := (receiveNewkeys s, 12)

/-! ## Receive dispatch (RFC 4253 sections 6.4, 7.1, 11) -/

def receiveMessageW (c : Config) (s : State) (p : Received) (seq : UInt32) (e : ExtInfo) :
    State × Nat :=
  match p.message with
  | .disconnect reason _ _ => let r := stopW s reason; (r.1, r.2 + 2)
  | .ignore _ | .unimplemented _ => (s, 2)
  | .debug always text _ =>
      if always then ({ s with notices := s.notices ++ [.display (c.codec.filterDisplay text)] }, 4)
      else (s, 2)
  | .kexinit k => let r := receiveKexinitW c s k p.payload; (r.1, r.2 + 2)
  | .kexdhInit e => let r := receiveDhW c s e; (r.1, r.2 + 2)
  | .newkeys => let r := receiveNewkeysW s; (r.1, r.2 + 2)
  | _ => ({ s with inbox := s.inbox ++ [⟨p, seq, mayReceiveService s, placeOf e p.message.number⟩] },
      6)

theorem receiveMessageW_value (c : Config) (s : State) (p : Received) (seq : UInt32)
    (e : ExtInfo) : (receiveMessageW c s p seq e).1 = receiveMessage c s p seq e := by
  unfold receiveMessageW receiveMessage
  cases p.message <;> simp only [stopW, receiveKexinitW_value, receiveDhW_value,
    receiveNewkeysW] <;> split_ifs <;> rfl

/-- Strict KEX section 3.2: the refusal test and the place of the packet are constants; a
packet that is not refused or skipped costs its dispatch. -/
def receivePacketW (c : Config) (s : State) (p : Received) : State × Nat :=
  (receivePacket c s p,
    if strictRefuses { s with receiveSequence := s.receiveSequence + 1 } p.message.number then 12
    else match s.exchange with
      | some x =>
        if x.skipNext then 6
        else (receiveMessageW c
          { s with receiveSequence := s.receiveSequence + 1, extInfo := extInfoAfter s.extInfo }
          p s.receiveSequence s.extInfo).2 + 4
      | none => (receiveMessageW c
          { s with receiveSequence := s.receiveSequence + 1, extInfo := extInfoAfter s.extInfo }
          p s.receiveSequence s.extInfo).2 + 4)

theorem receivePacketW_value (c : Config) (s : State) (p : Received) :
    (receivePacketW c s p).1 = receivePacket c s p := rfl

/-- RFC 4253 section 9, RFC 4344 section 3.1: the rekey test and, when it starts one, the
new exchange. -/
def rekeyOnReceiptW (c : Config) (s : State) : State × Nat :=
  (rekeyOnReceipt c s, 12)

def receiveW (c : Config) (s : State) (p : Received) : State × Nat :=
  let r := receivePacketW c s p
  let k := rekeyOnReceiptW c r.1
  (k.1, r.2 + k.2)

theorem receiveW_value (c : Config) (s : State) (p : Received) :
    (receiveW c s p).1 = receive c s p := rfl

/-- What a received message costs: KEXINIT is linear in its name-lists for
our own offer; every other message is a constant (the DH exchange counts
its key derivation, `receiveDhW_work`). -/
def receiveBound (c : Config) (s : State) (m : Message) : Nat :=
  match m with
  | .kexinit k =>
    2 * negotiateBound (ownOffer c s) k + kexinitNames k + strictBound (ownOffer c s) k + 45
  | _ => 4740

theorem ownOffer_receive (c : Config) (s : State) (e : ExtInfo) :
    ownOffer c { s with receiveSequence := s.receiveSequence + 1, extInfo := e } =
      ownOffer c s := by
  unfold ownOffer freshOffer; rfl

theorem receiveMessageW_work (c : Config)
    (sha : ∀ alg f, (c.crypto.hash alg f).length = hashLength alg) (s : State) (p : Received)
    (seq : UInt32) (e : ExtInfo) :
    (receiveMessageW c s p seq e).2 ≤ match p.message with
      | .kexinit k =>
        2 * negotiateBound (ownOffer c s) k + kexinitNames k + strictBound (ownOffer c s) k + 27
      | _ => 4711 := by
  unfold receiveMessageW
  cases hm : p.message <;> simp only [stopW, receiveNewkeysW] <;> (try split_ifs) <;>
    first
    | omega
    | (have := receiveDhW_work c sha s ‹_›; omega)
    | (have := receiveKexinitW_work c s ‹_› p.payload; omega)

theorem receiveW_work (c : Config) (sha : ∀ alg f, (c.crypto.hash alg f).length = hashLength alg)
    (s : State) (p : Received) : (receiveW c s p).2 ≤ receiveBound c s p.message := by
  have msg := receiveMessageW_work c sha
    { s with receiveSequence := s.receiveSequence + 1, extInfo := extInfoAfter s.extInfo } p
    s.receiveSequence s.extInfo
  rw [ownOffer_receive] at msg
  unfold receiveW receivePacketW rekeyOnReceiptW
  dsimp only
  generalize (receiveMessageW c
    { s with receiveSequence := s.receiveSequence + 1, extInfo := extInfoAfter s.extInfo }
    p s.receiveSequence s.extInfo).2 = w at msg ⊢
  cases hm : p.message <;> simp only [hm] at msg <;> simp only [receiveBound] <;>
    split <;> (try split) <;> (try split) <;> omega

#print axioms receiveW_value
#print axioms receiveW_work

end SshSpec.Counted
