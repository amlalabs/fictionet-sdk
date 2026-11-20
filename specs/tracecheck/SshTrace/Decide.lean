import SshTrace.Relation

namespace SshTrace
open Ssh

private instance forSome {α : Type} (x : Option α) (P : α → Prop) [DecidablePred P] :
    Decidable (∀ y, x = some y → P y) :=
  match x with
  | none => isTrue (fun _ h => by cases h)
  | some y =>
    if h : P y then isTrue (fun _ hy => by cases hy; exact h)
    else isFalse (fun h' => h (h' y rfl))

private instance identValid (i : Ident) : Decidable i.SendValid :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ (∀ c, i.comments = some c → _) ∧ _))

instance (wire : Bytes) : Decidable (ClientGreeting wire) := by
  unfold ClientGreeting
  generalize recvClientIdent .strict wire = result
  split
  · unfold ClientGreetingSendValid
    infer_instance
  · infer_instance

private instance serverBare (i : Ident) (wire : Bytes) :
    Decidable (ServerGreetingSendValid [] i wire) :=
  inferInstanceAs (Decidable (
    (i.SendValid ∧ (∀ l ∈ ([] : List (Bytes × Bool)), ¬ startsWithSSH l.1 ∧ ¬ l.1.contains 10) ∧
      wire = identLine i) ∨
    (i.proto = nm "1.99" ∧ i.software.all versionChar = true ∧
      (∀ c, i.comments = some c → ¬ c.contains 0 ∧ ¬ c.contains 10) ∧
      ([] : List (Bytes × Bool)) = [] ∧
      (wire = identLine i ∨ wire = identBody i ++ [10]) ∧ wire.length ≤ 255)))

instance (wire : Bytes) : Decidable (ServerGreeting wire) := by
  unfold ServerGreeting
  generalize recvServerIdent .strict wire = result
  split <;> infer_instance

private def paddingSuffix (data wire : Bytes) : Bytes := wire.drop (5 + data.length)

theorem paddingSuffix_packet (data padding : Bytes) :
    paddingSuffix data (unencryptedPacket data padding) = padding := by
  let headerAndData := beNat 4 (1 + data.length + padding.length) ++ [UInt8.ofNat padding.length] ++ data
  have size : headerAndData.length = 5 + data.length := by
    simp [headerAndData, beNat]
    omega
  change (headerAndData ++ padding).drop (5 + data.length) = padding
  rw [← size, List.drop_left]

/-- The padding witness in the spec is exactly the bytes after the fixed
header and payload. There is no search over lists of padding bytes. -/
theorem sendPacket_iff (f : Framing) (limit seq : Nat) (data wire mac : Bytes) :
    SendPacket f limit seq data wire mac ↔
      let pad := paddingSuffix data wire
      4 ≤ pad.length ∧ pad.length ≤ 255 ∧
      (5 + data.length + pad.length) % f.align = 0 ∧
      max 16 f.blockSize ≤ 5 + data.length + pad.length ∧
      1 + data.length + pad.length < 2 ^ 32 ∧
      wire = unencryptedPacket data pad ∧
      mac = f.mac seq wire ∧ mac.length = f.macLen ∧ wire.length + mac.length ≤ limit := by
  constructor
  · rintro ⟨pad, a, b, c, d, e, h, g, j, k⟩
    have hp : paddingSuffix data wire = pad := h ▸ paddingSuffix_packet data pad
    dsimp only
    rw [hp]
    exact ⟨a, b, c, d, e, h, g, j, k⟩
  · intro h
    exact ⟨paddingSuffix data wire, h⟩

instance (f : Framing) (limit seq : Nat) (data wire mac : Bytes) :
    Decidable (SendPacket f limit seq data wire mac) :=
  let pad := paddingSuffix data wire
  letI : Decidable (4 ≤ pad.length ∧ pad.length ≤ 255 ∧
      (5 + data.length + pad.length) % f.align = 0 ∧
      max 16 f.blockSize ≤ 5 + data.length + pad.length ∧
      1 + data.length + pad.length < 2 ^ 32 ∧ wire = unencryptedPacket data pad ∧
      mac = f.mac seq wire ∧ mac.length = f.macLen ∧ wire.length + mac.length ≤ limit) :=
    inferInstance
  decidable_of_iff _ (sendPacket_iff f limit seq data wire mac).symm

instance (prior : Nat) (p : Packet) : Decidable (PacketConforms prior p) :=
  inferInstanceAs (Decidable (p.sequence = seqNo prior ∧
    SendPacket Framing.initial defaultPeerLimits.total p.sequence (payload p.wire) p.wire []))

instance (c s : Nat) (ps : List Packet) : Decidable (FramesConform c s ps) :=
  match ps with
  | [] => isTrue trivial
  | ⟨.client, seq, wire⟩ :: rest =>
    letI := instDecidableFramesConform (c + 1) s rest
    inferInstanceAs (Decidable (PacketConforms c ⟨.client, seq, wire⟩ ∧
      FramesConform (c + 1) s rest))
  | ⟨.server, seq, wire⟩ :: rest =>
    letI := instDecidableFramesConform c (s + 1) rest
    inferInstanceAs (Decidable (PacketConforms s ⟨.server, seq, wire⟩ ∧
      FramesConform c (s + 1) rest))

private instance (k : KexInit) : Decidable k.SendValid :=
  inferInstanceAs (Decidable (
    k.cookie.length = 16 ∧
    (∀ l ∈ [k.kexAlgs, k.hostKeyAlgs, k.encC2S, k.encS2C, k.macC2S, k.macS2C,
            k.compC2S, k.compS2C], l ≠ [] ∧ ∀ n ∈ l, validAlgName n = true) ∧
    (∀ l ∈ [k.langC2S, k.langS2C], ∀ n ∈ l, validLangTag n = true ∧ n ≠ []) ∧ k.reserved = 0))

instance (ctx : Ctx) (k : KexInit) (side : Side) : Decidable (MaySendIn ctx side (.kexinit k)) :=
  inferInstanceAs (Decidable (((senderOf (.kexinit k) = none ∨
    senderOf (.kexinit k) = some side) ∧ k.SendValid) ∧
    decodeMsg ctx (encodeMsg (.kexinit k)) = .ok (.kexinit k)))

private theorem rsaBlob_iff (key : Bytes) :
    PublicKeyBlobOk (nm "ssh-rsa") key ↔
      (match decodeHostKey key with | .ok (some (.rsa ..)) => True | _ => False) := by
  rw [PublicKeyBlobOk, ite_eq_right (show nm "ssh-rsa" ≠ nm "ssh-dss" by decide +kernel),
    ite_eq_left (Or.inl rfl)]
  cases decodeHostKey key with
  | error _ => simp
  | ok result =>
    cases result with
    | none => simp
    | some key =>
      cases key with
      | dss => simp
      | ed25519 => simp
      | rsa e n => exact ⟨fun _ => trivial, fun _ => ⟨e, n, rfl⟩⟩

private instance (key : Bytes) : Decidable (PublicKeyBlobOk (nm "ssh-rsa") key) :=
  letI : Decidable (match decodeHostKey key with | .ok (some (.rsa ..)) => True | _ => False) := by
    generalize decodeHostKey key = result
    split <;> infer_instance
  decidable_of_iff _ (rsaBlob_iff key).symm

private def negotiatedDh (n : Negotiated) (e : Int) (key : Bytes) (f : Int) (sig : Bytes) : Prop :=
  n.hostKey = nm "ssh-rsa" ∧ PublicKeyBlobOk n.hostKey key ∧
  (match decodeSignature sig with
   | .ok signature => signatureFormatMatches n.hostKey signature
   | .error _ => False) ∧
  (match dhGroupOf n.kex with
   | some g => dhValueOk g e = true ∧ dhValueOk g f = true
   | none => False)

private instance (n : Negotiated) (e : Int) (key : Bytes) (f : Int) (sig : Bytes) :
    Decidable (negotiatedDh n e key f sig) := by
  unfold negotiatedDh
  by_cases h : n.hostKey = nm "ssh-rsa"
  · rw [h]
    have hs : Decidable (match decodeSignature sig with
        | .ok signature => signatureFormatMatches (nm "ssh-rsa") signature
        | .error _ => False) := by
      generalize decodeSignature sig = result
      split
      · exact inferInstanceAs (Decidable (_ = _))
      · infer_instance
    have hg : Decidable (match dhGroupOf n.kex with
        | some g => dhValueOk g e = true ∧ dhValueOk g f = true
        | none => False) := by
      generalize dhGroupOf n.kex = result
      cases result <;> infer_instance
    infer_instance
  · exact isFalse (fun h' => h h'.1)

instance (c s : KexInit) (e : Int) (key : Bytes) (f : Int) (sig : Bytes) :
    Decidable (FixedDh c s e key f sig) := by
  have hn : Decidable (match (negotiate rfcCaps c s).toOption with
      | none => False
      | some n => negotiatedDh n e key f sig) := by
    generalize (negotiate rfcCaps c s).toOption = result
    cases result <;> infer_instance
  exact inferInstanceAs (Decidable (
    MaySendIn dhContext .client (.kexinit c) ∧ MaySendIn dhContext .server (.kexinit s) ∧
    c.firstKexFollows = false ∧ s.firstKexFollows = false ∧
    match (negotiate rfcCaps c s).toOption with
    | none => False
    | some n => negotiatedDh n e key f sig))

private instance (e : Int) (key : Bytes) (f : Int) (sig : Bytes) (a b : Side × Msg) :
    Decidable (KexPair e key f sig a b) := by
  unfold KexPair
  split <;> infer_instance

instance (ms : List (Side × Msg)) : Decidable (Exchange ms) := by
  unfold Exchange
  split <;> infer_instance

instance (ms : List (Side × Msg)) : Decidable (windows ms) := by
  unfold windows KexWindowOk BeforeFirstKexOk
  infer_instance

instance (c : Capture) : Decidable (Conforms c) := by
  have hm : Decidable (match messages c.packets with
      | .ok ms => Exchange ms ∧ windows ms
      | .error _ => False) := by
    generalize messages c.packets = result
    cases result <;> infer_instance
  exact inferInstanceAs (Decidable
    (ClientGreeting c.clientIdent ∧ ServerGreeting c.serverIdent ∧ FramesConform 0 0 c.packets ∧
      match messages c.packets with
      | .ok ms => Exchange ms ∧ windows ms
      | .error _ => False))

def check (c : Capture) : Bool := decide (Conforms c)

theorem check_sound {c : Capture} (h : check c = true) : Conforms c := of_decide_eq_true h

theorem check_complete {c : Capture} (h : Conforms c) : check c = true := decide_eq_true h

end SshTrace
