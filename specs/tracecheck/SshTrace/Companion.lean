import SshTrace.Decide

/-! The first plaintext exchange of a connection whose key exchange method
is defined outside RFC 4253, for the methods current servers choose.

The protocol spec leaves these methods to companion specifications: in a
context with no RFC 4253 DH exchange, messages 30 to 49 decode as
`Msg.unrecognized`, and their content is the method's (`SshProtoSpec`, scope
notes). Everything the protocol spec does fix still applies here unchanged:
the identification lines, the initial packet framing and sequence numbers,
KEXINIT content and the key exchange window. Negotiation is RFC 4253 §7.1
with the capabilities of the companion names added: each companion method
signs the exchange hash with the host key, so it needs a signature-capable
host key algorithm.

The method messages are checked against their companion documents' wire
formats:

* curve25519-sha256 (RFC 8731 §3): SSH_MSG_KEX_ECDH_INIT `string Q_C` and
  SSH_MSG_KEX_ECDH_REPLY `string K_S, string Q_S, string signature`, the
  messages of RFC 5656 §4 and §7.1, with 32-octet X25519 public keys, whose length
  RFC 8731 §3 requires receivers to check.
* ecdh-sha2-nistp256/384/521 (RFC 5656 §4, §7.1): the same messages; Q_C
  and Q_S are elliptic curve points in SEC1 §2.3.3 form, uncompressed or,
  since RFC 5656 §3.1 lets point compression be used, compressed.
* sntrup761x25519-sha512 (draft-ietf-sshm-ntruprime-ssh): the same
  messages; Q_C is the 1158-octet sntrup761 public key followed by the
  32-octet X25519 key, Q_S the 1039-octet ciphertext followed by the
  32-octet X25519 key.
* mlkem768x25519-sha256 (draft-ietf-sshm-mlkem-hybrid-kex):
  SSH_MSG_KEX_HYBRID_INIT (30) and SSH_MSG_KEX_HYBRID_REPLY (31) with the
  same fields; C_INIT is the 1184-octet ML-KEM-768 encapsulation key followed
  by the 32-octet X25519 key, S_REPLY the 1088-octet ciphertext followed by
  the 32-octet X25519 key.
* diffie-hellman-group14-sha256 (RFC 8268 §3): the messages and value
  checks of RFC 4253 §8 over the 2048-bit MODP group (RFC 3526 §3), with
  SHA-256 as the hash.
* diffie-hellman-group-exchange-sha256 and -sha1 (RFC 4419 §3, §4): two
  messages a side instead of one. The client sends
  SSH_MSG_KEY_DH_GEX_REQUEST (34) `uint32 min, uint32 n, uint32 max`, the
  server SSH_MSG_KEX_DH_GEX_GROUP (31) `mpint p, mpint g`, the client
  SSH_MSG_KEX_DH_GEX_INIT (32) `mpint e`, and the server
  SSH_MSG_KEX_DH_GEX_REPLY (33) `string K_S, mpint f, string signature`, in
  that order. "Either side MUST NOT send or accept e or f values that are
  not in the range [1, p-1]." The group's size and primality are SHOULDs
  and are not checked.

K_S is checked against the negotiated host key algorithm: ssh-ed25519
(RFC 8709 §4, a 32-octet key; §6, a 64-octet signature),
ecdsa-sha2-nistp256/384/521 (RFC 5656 §3.1, §3.1.2), and rsa-sha2-256/512
(RFC 8332 §3: an "ssh-rsa" key and a signature named after the algorithm),
next to RFC 4253 §6.6's ssh-rsa and ssh-dss, and OpenSSH's certificate
host key algorithms (PROTOCOL.certkeys: K_S starts with the certificate
type; the signature is the certified key's). Signature verification needs
the exchange hash, which needs the shared secret, and is outside this
passive observation, as in `Relation.lean`. -/

namespace SshTrace
open Ssh

/-- No RFC 4253 DH exchange is in progress: 30 to 49 belong to the method. -/
def otherContext : Ctx := ⟨some .other, .other, none⟩

def otherMessages (packets : List Packet) : Except DecodeError (List (Side × Msg)) :=
  packets.mapM fun p => (p.side, ·) <$> decodeMsg otherContext (payload p.wire)

inductive Method where
  | x25519
  /-- An RFC 5656 curve, by the octet length of one coordinate. -/
  | ecdh (coordinate : Nat)
  | sntrup
  | mlkem
  | dh14
  /-- RFC 4419 group exchange. -/
  | gex
  deriving DecidableEq, Repr

def methodOf (kex : Bytes) : Option Method :=
  if kex = nm "curve25519-sha256" ∨ kex = nm "curve25519-sha256@libssh.org" then some .x25519
  else if kex = nm "ecdh-sha2-nistp256" then some (.ecdh 32)
  else if kex = nm "ecdh-sha2-nistp384" then some (.ecdh 48)
  else if kex = nm "ecdh-sha2-nistp521" then some (.ecdh 66)
  else if kex = nm "sntrup761x25519-sha512" ∨ kex = nm "sntrup761x25519-sha512@openssh.com" then
    some .sntrup
  else if kex = nm "mlkem768x25519-sha256" then some .mlkem
  else if kex = nm "diffie-hellman-group14-sha256" then some .dh14
  else if kex = nm "diffie-hellman-group-exchange-sha256" ∨
      kex = nm "diffie-hellman-group-exchange-sha1" then some .gex
  else none

/-- RFC 5656 §6.1 curve identifiers and their coordinate lengths. -/
def ecdsaCurves : List (Bytes × Nat) :=
  [(nm "nistp256", 32), (nm "nistp384", 48), (nm "nistp521", 66)]

/-- OpenSSH certificate host key algorithms (PROTOCOL.certkeys): the name
in KEXINIT, the certificate key type that starts K_S, and the algorithm
that names the signature (the certified key's own). -/
def certAlgs : List (Bytes × Bytes × Bytes) :=
  [(nm "ssh-ed25519-cert-v01@openssh.com", nm "ssh-ed25519-cert-v01@openssh.com", nm "ssh-ed25519"),
   (nm "rsa-sha2-256-cert-v01@openssh.com", nm "ssh-rsa-cert-v01@openssh.com", nm "rsa-sha2-256"),
   (nm "rsa-sha2-512-cert-v01@openssh.com", nm "ssh-rsa-cert-v01@openssh.com", nm "rsa-sha2-512"),
   (nm "ssh-rsa-cert-v01@openssh.com", nm "ssh-rsa-cert-v01@openssh.com", nm "ssh-rsa")] ++
  ecdsaCurves.map fun c =>
    (nm "ecdsa-sha2-" ++ c.1 ++ nm "-cert-v01@openssh.com",
     nm "ecdsa-sha2-" ++ c.1 ++ nm "-cert-v01@openssh.com", nm "ecdsa-sha2-" ++ c.1)

def certOf (alg : Bytes) : Option (Bytes × Bytes) :=
  (certAlgs.find? (fun a => a.1 == alg)).map (·.2)

/-- The algorithm that names the signature. -/
def sigAlgOf (alg : Bytes) : Bytes := ((certOf alg).map (·.2)).getD alg

/-- The public key format of a host key algorithm with a companion
definition: RFC 8332 §3 names "ssh-rsa" keys for rsa-sha2-256/512. -/
def keyFormatOf (alg : Bytes) : Option Bytes :=
  if alg = nm "ssh-ed25519" ∨ alg = nm "ssh-rsa" ∨ alg = nm "ssh-dss" then some alg
  else if alg = nm "rsa-sha2-256" ∨ alg = nm "rsa-sha2-512" then some (nm "ssh-rsa")
  else if ecdsaCurves.any (fun c => alg == nm "ecdsa-sha2-" ++ c.1) then some alg
  else (certOf alg).map (·.1)

/-- RFC 4253 §7.1 capabilities with the companion names added. Every method
above signs H with the host key; every host key algorithm above signs. -/
def companionCaps : AlgCaps where
  kexNeedsEnc := fun _ => false
  kexNeedsSig := fun n => rfcCaps.kexNeedsSig n || (methodOf n).isSome
  hostKeyEnc := fun _ => false
  hostKeySig := fun n => rfcCaps.hostKeySig n || (keyFormatOf n).isSome

/-- SEC1 §2.3.3: 04 then both coordinates, or 02 or 03 then x. -/
def ecPointOk (coordinate : Nat) (q : Bytes) : Bool :=
  (q.length == 1 + 2 * coordinate && q.head? == some 4) ||
  (q.length == 1 + coordinate && (q.head? == some 2 || q.head? == some 3))

def clientShareOk : Method → Bytes → Bool
  | .x25519, q => q.length == 32
  | .ecdh c, q => ecPointOk c q
  | .sntrup, q => q.length == 1158 + 32
  | .mlkem, q => q.length == 1184 + 32
  | .dh14, _ | .gex, _ => false

def serverShareOk : Method → Bytes → Bool
  | .x25519, q => q.length == 32
  | .ecdh c, q => ecPointOk c q
  | .sntrup, q => q.length == 1039 + 32
  | .mlkem, q => q.length == 1088 + 32
  | .dh14, _ | .gex, _ => false

def pOneStr : Parser Bytes := do let q ← pStr; pEnd; pure q
def pOneMpint : Parser Int := do let e ← pMpint; pEnd; pure e
def pStrs2 : Parser (Bytes × Bytes) := do let a ← pStr; let b ← pStr; pEnd; pure (a, b)
def pStrs3 : Parser (Bytes × Bytes × Bytes) := do
  let a ← pStr; let b ← pStr; let c ← pStr; pEnd; pure (a, b, c)
def pDhReply : Parser (Bytes × Int × Bytes) := do
  let k ← pStr; let f ← pMpint; let s ← pStr; pEnd; pure (k, f, s)
def pMpints2 : Parser (Int × Int) := do let r ← pMpint; let s ← pMpint; pEnd; pure (r, s)

/-- The body of SSH_MSG_KEX_ECDH_INIT, SSH_MSG_KEX_HYBRID_INIT or
SSH_MSG_KEXDH_INIT after the message number. -/
def initOk (m : Method) (body : Bytes) : Bool :=
  match m with
  | .dh14 =>
    match pOneMpint.run' body with
    | .ok e => dhValueOk group14 e
    | .error _ => false
  | _ =>
    match pOneStr.run' body with
    | .ok q => clientShareOk m q
    | .error _ => false

/-- K_S in the format of the negotiated host key algorithm. -/
def hostKeyOk (alg ks : Bytes) : Bool :=
  match keyFormatOf alg with
  | none => false
  | some fmt =>
    if (certOf alg).isSome then
      match pStr.run' ks with
      | .ok f => f == fmt
      | .error _ => false
    else if fmt = nm "ssh-rsa" then
      match decodeHostKey ks with | .ok (some (.rsa _ _)) => true | _ => false
    else if fmt = nm "ssh-dss" then
      match decodeHostKey ks with | .ok (some (.dss _ _ _ _)) => true | _ => false
    else if fmt = nm "ssh-ed25519" then
      match pStrs2.run' ks with
      | .ok (f, k) => f == fmt && k.length == 32
      | .error _ => false
    else
      match pStrs3.run' ks with
      | .ok (f, i, q) =>
        f == fmt && ecdsaCurves.any (fun c => c.1 == i && fmt == nm "ecdsa-sha2-" ++ i &&
          ecPointOk c.2 q)
      | .error _ => false

/-- The signature is named after the negotiated algorithm (RFC 4253 §6.6,
RFC 8332 §3, RFC 8709 §6, RFC 5656 §3.1.2) and its blob has that
algorithm's form. -/
def signatureOk (keyAlg sig : Bytes) : Bool :=
  let alg := sigAlgOf keyAlg
  match decodeSignature sig with
  | .ok s =>
    s.format == alg &&
    (if alg = nm "ssh-ed25519" then s.blob.length == 64
     else if ecdsaCurves.any (fun c => alg == nm "ecdsa-sha2-" ++ c.1) then
       (match pMpints2.run' s.blob with | .ok _ => true | .error _ => false)
     else true)
  | .error _ => false

/-- The body of the server's reply after the message number. -/
def replyOk (m : Method) (alg body : Bytes) : Bool :=
  match m with
  | .dh14 =>
    match pDhReply.run' body with
    | .ok (ks, f, sig) => dhValueOk group14 f && hostKeyOk alg ks && signatureOk alg sig
    | .error _ => false
  | _ =>
    match pStrs3.run' body with
    | .ok (ks, q, sig) => serverShareOk m q && hostKeyOk alg ks && signatureOk alg sig
    | .error _ => false

def methodOk (c s : KexInit) (init reply : Bytes) : Bool :=
  match (negotiate companionCaps c s).toOption with
  | none => false
  | some n =>
    match methodOf n.kex with
    | none => false
    | some m => initOk m init && replyOk m n.hostKey reply

def CompanionKex (c s : KexInit) (init reply : Bytes) : Prop :=
  MaySendIn otherContext .client (.kexinit c) ∧ MaySendIn otherContext .server (.kexinit s) ∧
  c.firstKexFollows = false ∧ s.firstKexFollows = false ∧
  methodOk c s init reply = true

/-- SSH_MSG_KEY_DH_GEX_REQUEST after the message number: min, n, max. -/
def pGexRequest : Parser (UInt32 × UInt32 × UInt32) := do
  let a ← pU32; let b ← pU32; let c ← pU32; pEnd; pure (a, b, c)

/-- RFC 4419 §3: "Either side MUST NOT send or accept e or f values that
are not in the range [1, p-1]." -/
def gexValueOk (p v : Int) : Bool := 1 ≤ v && v ≤ p - 1

/-- The bodies of the four group exchange messages after their numbers:
the request, the group `p || g`, the client's `e`, and `K_S || f || s`. -/
def gexOk (c s : KexInit) (request group init reply : Bytes) : Bool :=
  match (negotiate companionCaps c s).toOption with
  | none => false
  | some n =>
    match methodOf n.kex, pGexRequest.run' request, pMpints2.run' group, pOneMpint.run' init,
        pDhReply.run' reply with
    | some .gex, .ok _, .ok (p, _), .ok e, .ok (ks, f, sig) =>
      gexValueOk p e && gexValueOk p f && hostKeyOk n.hostKey ks && signatureOk n.hostKey sig
    | _, _, _, _, _ => false

def GexKex (c s : KexInit) (request group init reply : Bytes) : Prop :=
  MaySendIn otherContext .client (.kexinit c) ∧ MaySendIn otherContext .server (.kexinit s) ∧
  c.firstKexFollows = false ∧ s.firstKexFollows = false ∧
  gexOk c s request group init reply = true

def isMethodMsg (side : Side) (num : UInt8) : Side × Msg → Bool
  | (s, .unrecognized n _) => s == side && n == num
  | _ => false

def sideMsgs (side : Side) (ms : List (Side × Msg)) : List Msg :=
  (ms.filter (fun p => p.1 == side)).map Prod.snd

/-- Each side sends KEXINIT, its one method message and NEWKEYS; the
server's reply follows the client's init. For group exchange (RFC 4419 §3)
each side sends two method messages, which alternate: request, group,
init, reply. -/
def CompanionExchange (ms : List (Side × Msg)) : Prop :=
  match sideMsgs .client ms, sideMsgs .server ms with
  | [.kexinit c, .unrecognized i init, .newkeys], [.kexinit s, .unrecognized r reply, .newkeys] =>
    i = 30 ∧ r = 31 ∧
    ms.findIdx (isMethodMsg .client 30) < ms.findIdx (isMethodMsg .server 31) ∧
    CompanionKex c s init reply
  | [.kexinit c, .unrecognized q request, .unrecognized i init, .newkeys],
    [.kexinit s, .unrecognized g group, .unrecognized r reply, .newkeys] =>
    q = 34 ∧ g = 31 ∧ i = 32 ∧ r = 33 ∧
    ms.findIdx (isMethodMsg .client 34) < ms.findIdx (isMethodMsg .server 31) ∧
    ms.findIdx (isMethodMsg .server 31) < ms.findIdx (isMethodMsg .client 32) ∧
    ms.findIdx (isMethodMsg .client 32) < ms.findIdx (isMethodMsg .server 33) ∧
    GexKex c s request group init reply
  | _, _ => False

def CompanionConforms (c : Capture) : Prop :=
  ClientGreeting c.clientIdent ∧ ServerGreeting c.serverIdent ∧
  FramesConform 0 0 c.packets ∧
  match otherMessages c.packets with
  | .ok ms => CompanionExchange ms ∧ windows ms
  | .error _ => False

/-- A captured key exchange conforms under RFC 4253's own DH methods
(`Conforms`) or under a companion method (`CompanionConforms`). -/
def TraceConforms (c : Capture) : Prop := Conforms c ∨ CompanionConforms c

instance (c s : KexInit) (init reply : Bytes) : Decidable (CompanionKex c s init reply) := by
  unfold CompanionKex
  infer_instance

instance (c s : KexInit) (request group init reply : Bytes) :
    Decidable (GexKex c s request group init reply) := by
  unfold GexKex
  infer_instance

instance (ms : List (Side × Msg)) : Decidable (CompanionExchange ms) := by
  unfold CompanionExchange
  split <;> infer_instance

instance (c : Capture) : Decidable (CompanionConforms c) := by
  have hm : Decidable (match otherMessages c.packets with
      | .ok ms => CompanionExchange ms ∧ windows ms
      | .error _ => False) := by
    generalize otherMessages c.packets = result
    cases result <;> infer_instance
  exact inferInstanceAs (Decidable
    (ClientGreeting c.clientIdent ∧ ServerGreeting c.serverIdent ∧ FramesConform 0 0 c.packets ∧
      match otherMessages c.packets with
      | .ok ms => CompanionExchange ms ∧ windows ms
      | .error _ => False))

instance (c : Capture) : Decidable (TraceConforms c) := by
  unfold TraceConforms
  infer_instance

end SshTrace
