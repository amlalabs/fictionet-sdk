import SshWork.Tables

/-! # Check 5: transport receive (RFC 4253 sections 7-11)

Counted forms of the receive path: key exchange initiation and
negotiation, the DH exchange with key derivation, NEWKEYS, and the
dispatch of every received message. The KEXINIT bound is linear in the
bytes of the received name-lists for a fixed local offer
(`receiveKexinitW_work`); every other received message costs a constant.

Key derivation (RFC 4253 section 7.2) is counted: each hash is one `Crypto`
call and appending its output costs its 20 bytes (`Config.Valid` fixes the
SHA-1 length); the loop count is the key length, which the RFC's fixed
algorithm tables bound by 32 bytes. -/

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

/-- One hash call and the append of its output per extension. -/
def extendKeyW (crypto : Crypto) (k : Int) (h : Bytes) : Nat → Bytes → Bytes × Nat
  | 0, acc => (acc, 1)
  | n + 1, acc =>
    let more := crypto.sha1 [.mpint k, .raw h, .raw acc]
    let rest := extendKeyW crypto k h n (acc ++ more)
    (rest.1, rest.2 + more.length + 1)

theorem extendKeyW_value (crypto : Crypto) (k : Int) (h : Bytes) (n : Nat) (acc : Bytes) :
    (extendKeyW crypto k h n acc).1 = extendKey crypto k h n acc := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih => simp only [extendKeyW, extendKey, ih]

theorem extendKeyW_work (crypto : Crypto) (sha : ∀ f, (crypto.sha1 f).length = 20) (k : Int)
    (h : Bytes) (n : Nat) (acc : Bytes) : (extendKeyW crypto k h n acc).2 ≤ 21 * n + 1 := by
  induction n generalizing acc with
  | zero => simp [extendKeyW]
  | succ n ih =>
    have := ih (acc ++ crypto.sha1 [.mpint k, .raw h, .raw acc])
    simp only [extendKeyW, sha]
    omega

def deriveKeyW (crypto : Crypto) (k : Int) (h sid : Bytes) (letter : UInt8) (n : Nat) :
    Bytes × Nat :=
  let first := crypto.sha1 [.mpint k, .raw h, .byte letter, .raw sid]
  let e := extendKeyW crypto k h n first
  (e.1.take n, e.2 + 2)

theorem deriveKeyW_value (crypto : Crypto) (k : Int) (h sid : Bytes) (letter : UInt8) (n : Nat) :
    (deriveKeyW crypto k h sid letter n).1 = deriveKey crypto k h sid letter n := by
  simp only [deriveKeyW, deriveKey, extendKeyW_value]

theorem deriveKeyW_work (crypto : Crypto) (sha : ∀ f, (crypto.sha1 f).length = 20) (k : Int)
    (h sid : Bytes) (letter : UInt8) (n : Nat) : (deriveKeyW crypto k h sid letter n).2 ≤ 21 * n + 3 := by
  have := extendKeyW_work crypto sha k h n (crypto.sha1 [.mpint k, .raw h, .byte letter, .raw sid])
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

def deriveMaterialW (cr : Crypto) (n : Negotiated) (k : Int) (h sid : Bytes) : Material × Nat :=
  let a := deriveKeyW cr k h sid 65 (ivLength n.encC2S)
  let c := deriveKeyW cr k h sid 67 (keyLength n.encC2S)
  let e := deriveKeyW cr k h sid 69 (macLength n.macC2S)
  let b := deriveKeyW cr k h sid 66 (ivLength n.encS2C)
  let d := deriveKeyW cr k h sid 68 (keyLength n.encS2C)
  let f := deriveKeyW cr k h sid 70 (macLength n.macS2C)
  (⟨n, ⟨a.1, c.1, e.1⟩, ⟨b.1, d.1, f.1⟩⟩, a.2 + b.2 + c.2 + d.2 + e.2 + f.2 + 1)

theorem deriveMaterialW_value (cr : Crypto) (n : Negotiated) (k : Int) (h sid : Bytes) :
    (deriveMaterialW cr n k h sid).1 = deriveMaterial cr n k h sid := by
  simp only [deriveMaterialW, deriveMaterial, deriveKeyW_value, ivLength, keyLength, macLength]

/-- At most 6 derivations of at most 32 bytes: a constant. -/
theorem deriveMaterialW_work (cr : Crypto) (sha : ∀ f, (cr.sha1 f).length = 20) (n : Negotiated)
    (k : Int) (h sid : Bytes) : (deriveMaterialW cr n k h sid).2 ≤ 2900 := by
  have := deriveKeyW_work cr sha k h sid 65 (ivLength n.encC2S)
  have := deriveKeyW_work cr sha k h sid 67 (keyLength n.encC2S)
  have := deriveKeyW_work cr sha k h sid 69 (macLength n.macC2S)
  have := deriveKeyW_work cr sha k h sid 66 (ivLength n.encS2C)
  have := deriveKeyW_work cr sha k h sid 68 (keyLength n.encS2C)
  have := deriveKeyW_work cr sha k h sid 70 (macLength n.macS2C)
  have := ivLength_le n.encC2S
  have := ivLength_le n.encS2C
  have := keyLength_le n.encC2S
  have := keyLength_le n.encS2C
  have := macLength_le n.macC2S
  have := macLength_le n.macS2C
  simp only [deriveMaterialW]
  omega

/-! ## The DH exchange (RFC 4253 section 8) -/

/-- RFC 4253 sections 8.1-8.2: the group, by one comparison with a fixed
name. -/
def groupPrimeW (method : Bytes) : Nat × Nat :=
  let e := bytesEqW method («name» "diffie-hellman-group1-sha1")
  (if e.1 then Ssh.oakleyGroup2Prime else Ssh.oakleyGroup14Prime, e.2)

theorem groupPrimeW_value (method : Bytes) : (groupPrimeW method).1 = groupPrime method := by
  simp only [groupPrimeW, bytesEqW_value, groupPrime]
  by_cases h : method = «name» "diffie-hellman-group1-sha1"
  · rw [decide_eq_true h, ite_eq_left h]; rfl
  · rw [decide_eq_false h, ite_eq_right h]; rfl

theorem groupPrimeW_work (method : Bytes) : (groupPrimeW method).2 ≤ 27 := by
  have := bytesEqW_le_right method («name» "diffie-hellman-group1-sha1")
  have len : («name» "diffie-hellman-group1-sha1").length = 26 := by decide
  simp only [groupPrimeW]
  omega

/-- The exchange: the peer's e is checked first (RFC 4253 section 8), then the
exponent and f, each one call, and f is checked. The transcript fields are eight codec
values, then one
call each for K (the second modular exponentiation), the hash and
the signature, then key derivation and two appends. -/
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
        let g := groupPrimeW n.kex
        let p := g.1
        if e ≤ 1 || (p : Int) - 1 ≤ e then (disconnect s 3, g.2 + 10)
        else
          let q := (p - 1) / 2
          let y := c.crypto.exponent c.connection s.randomIndex q
          let f := c.crypto.modPow 2 y p
          if f ≤ 1 || p - 1 ≤ f then (disconnect s 3, g.2 + 12)
          else
            let k := c.crypto.modPow e.toNat y p
            let host := c.hostKey s.sendEpoch n.hostKey
            let h := c.crypto.sha1 (exchangeFields c s x host e f k)
            let sid := s.sessionId.getD h
            let dm := deriveMaterialW c.crypto n k h sid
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
      simp only [groupPrimeW_value, deriveMaterialW_value]
      split_ifs <;> rfl

theorem receiveDhW_work (c : Config) (sha : ∀ f, (c.crypto.sha1 f).length = 20) (s : State)
    (e : Int) : (receiveDhW c s e).2 ≤ 2951 := by
  unfold receiveDhW
  split
  · simp
  · split
    · simp
    · rename_i n _
      dsimp only
      have := groupPrimeW_work n.kex
      have := fun k h sid => deriveMaterialW_work c.crypto sha n k h sid
      split_ifs <;> simp only <;> grind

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

/-- RFC 4253 section 7.1: whether the client's guess is wrong: a second
negotiation and the comparison of each first name with the chosen one,
charged its full length. -/
def wrongGuessW (c s : KexInit) : Bool × Nat :=
  let ng := negotiateW c s
  (wrongGuess c s, ng.2 + headLength c.kexAlgs + headLength c.hostKeyAlgs + 3)

theorem wrongGuessW_value (c s : KexInit) : (wrongGuessW c s).1 = wrongGuess c s := rfl

theorem wrongGuessW_work (c s : KexInit) :
    (wrongGuessW c s).2 ≤ negotiateBound s c + kexinitNames c + 3 := by
  have := negotiateW_bound c s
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

def receiveKexinitW (c : Config) (s : State) (k : KexInit) (payload : Bytes) : State × Nat :=
  let b : State × Nat := if s.exchange.isNone then beginExchangeW c s else (s, 1)
  let t := b.1
  match t.exchange with
  | none => (disconnect t 3, b.2 + 9)
  | some x =>
    if x.peer.isSome then (disconnect t 2, b.2 + 9)
    else
      let ng := negotiateW k x.own
      match ng.1 with
      | none => (disconnect t 3, b.2 + ng.2 + 9)
      | some n =>
        let g := wrongGuessW k x.own
        ({ t with
            exchange := some { x with
              peer := some k
              peerPayload := payload
              negotiated := some n
              skipNext := g.1 } },
          b.2 + ng.2 + g.2 + 2)

theorem receiveKexinitW_value (c : Config) (s : State) (k : KexInit) (payload : Bytes) :
    (receiveKexinitW c s k payload).1 = receiveKexinit c s k payload := by
  have first : (if s.exchange.isNone then beginExchangeW c s else (s, 1)).1 =
      (if s.exchange.isNone then beginExchange c s else s) := by split <;> rfl
  unfold receiveKexinitW receiveKexinit
  dsimp only
  rw [first]
  generalize (if s.exchange.isNone then beginExchange c s else s) = u
  rcases hx : u.exchange with _ | x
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

/-- RFC 4253 section 7.1: a received KEXINIT costs two negotiations against
our own offer, each linear in the bytes of its name-lists. -/
theorem receiveKexinitW_work (c : Config) (s : State) (k : KexInit) (payload : Bytes) :
    (receiveKexinitW c s k payload).2 ≤ 2 * negotiateBound (ownOffer c s) k + kexinitNames k + 20 := by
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
  rcases hx : b.1.exchange with _ | x
  · dsimp only; omega
  · dsimp only
    rw [← own x hx]
    have ng := negotiateW_bound k x.own
    have wg := wrongGuessW_work k x.own
    split_ifs
    · omega
    · split <;> omega

/-! ## NEWKEYS (RFC 4253 section 7.3) -/

def receiveNewkeysW (s : State) : State × Nat := (receiveNewkeys s, 9)

/-! ## Receive dispatch (RFC 4253 sections 6.4, 7.1, 11) -/

def receiveW (c : Config) (s : State) (p : Received) : State × Nat :=
  let seq := s.receiveSequence
  let s := { s with receiveSequence := s.receiveSequence + 1 }
  match s.exchange with
  | some x =>
    if x.skipNext then ({ s with exchange := some { x with skipNext := false } }, 3)
    else match p.message with
      | .disconnect reason _ _ => let r := stopW s reason; (r.1, r.2 + 2)
      | .ignore _ | .unimplemented _ => (s, 2)
      | .debug always text _ =>
          if always then ({ s with notices := s.notices ++ [.display (c.codec.filterDisplay text)] }, 4)
          else (s, 2)
      | .kexinit k => let r := receiveKexinitW c s k p.payload; (r.1, r.2 + 2)
      | .kexdhInit e => let r := receiveDhW c s e; (r.1, r.2 + 2)
      | .newkeys => let r := receiveNewkeysW s; (r.1, r.2 + 2)
      | _ => ({ s with inbox := s.inbox ++ [⟨p, seq, mayReceiveService s⟩] }, 4)
  | none => match p.message with
    | .disconnect reason _ _ => let r := stopW s reason; (r.1, r.2 + 2)
    | .ignore _ | .unimplemented _ => (s, 2)
    | .debug always text _ =>
        if always then ({ s with notices := s.notices ++ [.display (c.codec.filterDisplay text)] }, 4)
        else (s, 2)
    | .kexinit k => let r := receiveKexinitW c s k p.payload; (r.1, r.2 + 2)
    | .kexdhInit e => let r := receiveDhW c s e; (r.1, r.2 + 2)
    | .newkeys => let r := receiveNewkeysW s; (r.1, r.2 + 2)
    | _ => ({ s with inbox := s.inbox ++ [⟨p, seq, mayReceiveService s⟩] }, 4)

theorem receiveW_value (c : Config) (s : State) (p : Received) :
    (receiveW c s p).1 = receive c s p := by
  unfold receiveW SshSpec.receive
  dsimp only
  rcases hx : s.exchange with _ | x
  · cases p.message <;> simp only [stopW, receiveKexinitW_value, receiveDhW_value,
      receiveNewkeysW] <;> split_ifs <;> rfl
  · dsimp only
    split_ifs
    · rfl
    · cases p.message <;> simp only [stopW, receiveKexinitW_value, receiveDhW_value,
        receiveNewkeysW] <;> split_ifs <;> rfl

/-- What a received message costs: KEXINIT is linear in its name-lists for
our own offer; every other message is a constant (the DH exchange counts
its key derivation, `receiveDhW_work`). -/
def receiveBound (c : Config) (s : State) (m : Message) : Nat :=
  match m with
  | .kexinit k => 2 * negotiateBound (ownOffer c s) k + kexinitNames k + 22
  | _ => 2953

theorem ownOffer_receive (c : Config) (s : State) :
    ownOffer c { s with receiveSequence := s.receiveSequence + 1 } = ownOffer c s := by
  unfold ownOffer freshOffer; rfl

theorem receiveW_work (c : Config) (sha : ∀ f, (c.crypto.sha1 f).length = 20) (s : State)
    (p : Received) : (receiveW c s p).2 ≤ receiveBound c s p.message := by
  have dh := fun e => receiveDhW_work c sha { s with receiveSequence := s.receiveSequence + 1 } e
  have kex := fun k => receiveKexinitW_work c { s with receiveSequence := s.receiveSequence + 1 }
    k p.payload
  rw [ownOffer_receive] at kex
  have ge : 22 ≤ receiveBound c s p.message := by unfold receiveBound; split <;> omega
  unfold receiveW receiveBound at *
  dsimp only
  split
  · split_ifs
    · omega
    · cases hm : p.message <;> simp only [stopW, receiveNewkeysW] <;> (try split_ifs) <;>
        first | omega | (have := dh ‹_›; omega) | (have := kex ‹_›; omega)
  · cases hm : p.message <;> simp only [stopW, receiveNewkeysW] <;> (try split_ifs) <;>
      first | omega | (have := dh ‹_›; omega) | (have := kex ‹_›; omega)

#print axioms receiveW_value
#print axioms receiveW_work

end SshSpec.Counted
