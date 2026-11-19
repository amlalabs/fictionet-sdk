import SshEngineSpec.Connection

/-! The first plaintext exchange of a fixed-group DH connection with no
guessed packet or server preamble. The bytes are TCP stream data through
each direction's first NEWKEYS. Packet ordinals are reconstructed per
direction since the SSH sequence number is implicit on the wire. -/

namespace SshTrace
open Ssh

structure Packet where
  side : Side
  sequence : Nat
  wire : Bytes
  deriving Repr

structure Capture where
  clientIdent : Bytes
  serverIdent : Bytes
  packets : List Packet

def dhContext : Ctx := ⟨some .dh, .other, none⟩

def payload (wire : Bytes) : Bytes :=
  (wire.drop 5).take (wire.length - 5 - (wire[4]?.getD 0).toNat)

def message (p : Packet) : Except DecodeError Msg :=
  decodeMsg dhContext (payload p.wire)

def ClientGreeting (wire : Bytes) : Prop :=
  match recvClientIdent .strict wire with
  | .ok (i, []) => ClientGreetingSendValid i wire
  | _ => False

def ServerGreeting (wire : Bytes) : Prop :=
  match recvServerIdent .strict wire with
  | .ok ([], i, []) => ServerGreetingSendValid [] i wire
  | _ => False

/-- RFC 4253 §§6, 6.1 and 6.4. The initial packet has no MAC and its
sequence number is determined by earlier packets from this sender. -/
def PacketConforms (prior : Nat) (p : Packet) : Prop :=
  p.sequence = seqNo prior ∧
  SendPacket Framing.initial defaultPeerLimits.total p.sequence (payload p.wire) p.wire []

def FramesConform (clientPrior serverPrior : Nat) : List Packet → Prop
  | [] => True
  | p :: rest =>
    match p.side with
    | .client => PacketConforms clientPrior p ∧ FramesConform (clientPrior + 1) serverPrior rest
    | .server => PacketConforms serverPrior p ∧ FramesConform clientPrior (serverPrior + 1) rest

def windows (ms : List (Side × Msg)) : Prop :=
  let client := (ms.filter (fun p => p.1 == .client)).map Prod.snd
  let server := (ms.filter (fun p => p.1 == .server)).map Prod.snd
  KexWindowOk client ∧ BeforeFirstKexOk client ∧ KexWindowOk server ∧ BeforeFirstKexOk server

/-- Sections 7 and 8, for the no-guess transcript. The RSA key and signature
formats are checked. The exchange hash and signature verification require
the ephemeral secret and are outside this passive observation. -/
def FixedDh (c s : KexInit) (e : Int) (key : Bytes) (f : Int) (sig : Bytes) : Prop :=
  let cs := (negotiate rfcCaps c s).toOption
  MaySendIn dhContext .client (.kexinit c) ∧ MaySendIn dhContext .server (.kexinit s) ∧
  c.firstKexFollows = false ∧ s.firstKexFollows = false ∧
  match cs with
  | none => False
  | some n =>
    n.hostKey = nm "ssh-rsa" ∧ PublicKeyBlobOk n.hostKey key ∧
    (match decodeSignature sig with
     | .ok signature => signatureFormatMatches n.hostKey signature
     | .error _ => False) ∧
    (match dhGroupOf n.kex with
     | some g => dhValueOk g e = true ∧ dhValueOk g f = true
     | none => False)

def KexPair (e : Int) (key : Bytes) (f : Int) (sig : Bytes) : Side × Msg → Side × Msg → Prop
  | (.client, .kexinit c), (.server, .kexinit s)
  | (.server, .kexinit s), (.client, .kexinit c) => FixedDh c s e key f sig
  | _, _ => False

def Exchange : List (Side × Msg) → Prop
  | a :: b :: (.client, .kexdhInit e) :: (.server, .kexdhReply key f sig) ::
      (fromA, .newkeys) :: (fromB, .newkeys) :: [] =>
    fromA ≠ fromB ∧ KexPair e key f sig a b
  | _ => False

def messages (packets : List Packet) : Except DecodeError (List (Side × Msg)) :=
  packets.mapM fun p => (p.side, ·) <$> message p

def Conforms (c : Capture) : Prop :=
  ClientGreeting c.clientIdent ∧ ServerGreeting c.serverIdent ∧
  FramesConform 0 0 c.packets ∧
  match messages c.packets with
  | .ok ms => Exchange ms ∧ windows ms
  | .error _ => False

end SshTrace
