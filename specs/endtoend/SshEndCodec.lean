import SshEndControls
import SshPacket
import SshIdent

/-! # The translated SSH codec on the control's octets

The Rust identification and binary-packet code (`protocols/ssh`:
`ident::ident_line`, `ident::recv_client_ident`, `ident::recv_server_ident`,
`packet::seal`, `packet::open`), as Aeneas translated it, run on the
control's octets:
* the identification writer writes both identification lines;
* the server-side reader reads the agent's first flight on each connection
  as the agent's identification, with its packets after it, as the spec
  reader does; the agent-side reader reads the server's octets as the
  server's identification, with no other lines before it;
* for every packet of the run sent in the clear (the key exchange: KEXINIT,
  KEXDH_INIT or KEXDH_REPLY, NEWKEYS), in both directions, the packet sealer,
  given the payload and the epoch's MAC, writes exactly the unencrypted
  packet and MAC the example adapter writes (least padding, RFC 4253 §6,
  §6.4), and the packet opener reads that packet back to its payload.

The MAC itself (`epochMac`) and the ciphers are crypto: the MAC instance
computes the epoch's MAC with the example's primitives, the named crypto
contract. -/

namespace EndToEnd.SecureShell.Codec
open Aeneas Aeneas.Std Result fictionet_proto_ssh
open SshSpec.Satisfiable

set_option maxHeartbeats 8000000

noncomputable section

abbrev Octets := List UInt8

def u8 (b : UInt8) : U8 := UScalar.ofNatCore b.toNat b.toNat_lt_size
def octet (b : U8) : UInt8 := UInt8.ofNat b.val

def sliceOf (data : Octets) (fits : data.length ≤ Usize.max) : Slice U8 :=
  Slice.from (data.map u8) (by simpa using fits)

def slice (bs : Octets) : Result (Slice U8) :=
  if fits : bs.length ≤ Usize.max then ok (sliceOf bs fits) else fail .maximumSizeExceeded

def usize (n : Nat) : Result Usize := UScalar.tryMk .Usize n

def spanBytes (bs : Octets) (s : fictionet_codec.parse.Span) : Octets :=
  (bs.take s.end.val).drop s.start.val

/-! ## Identification lines -/

/-- The translated writer's line for an identification without comments,
in a 255-octet buffer. -/
def writeIdent (v : Ssh.Ident) : Result (Option Octets) := do
  let p ← slice v.proto
  let s ← slice v.software
  let out ← slice (List.replicate 255 0)
  let (n, out) ← ident.ident_line p s none out
  match n with
  | some k => ok (some ((out.val.take k.val).map octet))
  | none => ok none

/-- The translated server-side reader: the identification's version and
software, and the octets after its line. -/
def readClientIdent (bs : Octets) : Result (Option (Octets × Octets × Octets)) := do
  let b ← slice bs
  let r ← ident.recv_client_ident .Strict b 0#usize
  match r with
  | .Ok (i, n) => ok (some (spanBytes bs i.proto, spanBytes bs i.software, bs.drop n.val))
  | .Err _ => ok none

/-- The translated agent-side reader: the octets of the lines before the
identification, the identification's version and software, and the octets
after its line. -/
def readServerIdent (bs : Octets) : Result (Option (Nat × Octets × Octets × Octets)) := do
  let b ← slice bs
  let r ← ident.recv_server_ident .Strict b
  match r with
  | .Ok (p, i, n) => ok (some (p.val, spanBytes bs i.proto, spanBytes bs i.software, bs.drop n.val))
  | .Err _ => ok none

/-! ## Packets -/

/-- The epoch's MAC, as the instance the packet code calls (RFC 4253 §6.4):
the named crypto contract, computed with the example's primitives. -/
def epochMac : packet.PacketMac Ssh.EpochState where
  sign s seq p _ := slice (s.mac.compute toyPrims s.macKey seq.val (p.val.map octet))
  check s seq p tag :=
    ok (decide (tag.val.map octet = s.mac.compute toyPrims s.macKey seq.val (p.val.map octet)))

def framingOf (s : Ssh.EpochState) : Result packet.Framing := do
  let b ← usize s.cipher.framingBlock
  let m ← usize s.mac.len
  ok ⟨b, m⟩

/-- The translated sealer on a payload at offset 5 with a zero padding pool:
the unencrypted packet and its MAC. -/
def sealPacket (s : Ssh.EpochState) (seq : Nat) (payload : Octets) : Result (Option (Octets × Octets)) := do
  let fr ← framingOf s
  let q ← UScalar.tryMk .U32 seq
  let pm ← usize Ssh.defaultPeerLimits.total
  let L ← usize payload.length
  let bytes ← slice (List.replicate 5 0 ++ payload ++ List.replicate 255 0)
  let tag ← slice (List.replicate s.mac.len 0)
  let (t, bytes, tag) ← packet.seal epochMac fr s pm q bytes L tag
  match t with
  | some t => ok (some ((bytes.val.take t.val).map octet, tag.val.map octet))
  | none => ok none

/-- The translated opener on an unencrypted packet and its MAC: the
payload. -/
def openPacket (s : Ssh.EpochState) (seq : Nat) (unenc mac : Octets) : Result (Option Octets) := do
  let fr ← framingOf s
  let q ← UScalar.tryMk .U32 seq
  let lim ← usize (unenc.length + mac.length)
  let bytes ← slice unenc
  let tag ← slice mac
  let r ← packet.open epochMac fr s lim q bytes tag
  match r with
  | some sp => ok (some (spanBytes unenc sp))
  | none => ok none

/-- The example adapter's packet for a payload in an epoch: its least-padded
unencrypted packet and its MAC (`Satisfiable.unencOf`, `EpochState.framing`). -/
def adapterPacket (s : Ssh.EpochState) (seq : Nat) (payload : Octets) : Octets × Octets :=
  (unencOf s payload, (s.framing toyPrims).mac seq (unencOf s payload))

/-- Each packet of one direction sent in the clear: its epoch state, sequence number and
payload, from the start of the connection. -/
def packetsOf (dir : Ssh.Dir) (pays : List Octets) : List (Ssh.EpochState × Nat × Octets) :=
  (List.range pays.length).filterMap fun i =>
    match (if Ssh.epochIdxExcept [] pays i = 0 then Ssh.epochAt toyPrims dir [] 0 else none), pays[i]? with
    | some s, some p => some (s, i, p)
    | _, _ => none

open _root_.EndToEnd.SecureShell.Control

/-- Every packet of the run sent before its direction's NEWKEYS took effect (in
the clear, with no MAC), both directions, both connections. -/
def runPackets : List (Ssh.EpochState × Nat × Octets) :=
  packetsOf .s2c (serverPayloads 0) ++ packetsOf .c2s (agentPayloads 0) ++
    packetsOf .s2c (serverPayloads 1) ++ packetsOf .c2s (agentPayloads 1)

/-- The agent's first flight: its identification line, KEXINIT and
KEXDH_INIT. -/
def firstFlight : Octets :=
  agentWire [Ssh.encodeMsg (.kexinit Runs.clientKex), Ssh.encodeMsg (.kexdhInit clientE)]

/-- The server's first flight: its identification line and KEXINIT. -/
def serverFirst : Octets :=
  Ssh.identLine config.identification ++
    encode (Ssh.epochAt toyPrims .s2c [kexOutput]) [Ssh.encodeMsg (.kexinit serverOffer)]

attribute [local cbv_opaque] Aeneas.Std.bind Result.ok Result.fail Result.match System.Platform.numBits
attribute [local cbv_eval] Result.match.ok Result.match.fail
attribute [local cbv_eval] bind_ok bind_fail

private theorem max_word : Usize.max = 2 ^ System.Platform.numBits - 1 := by
  simp [Usize.max, Usize.numBits]

attribute [local cbv_eval] max_word U32.max_eq U8.max_eq U16.max_eq U64.max_eq

private theorem isize_bits : IScalarTy.Isize.numBits = System.Platform.numBits := rfl
private theorem usize_bits : UScalarTy.Usize.numBits = System.Platform.numBits := rfl

private theorem iscalar_eq {ty : IScalarTy} (a b : IScalar ty) :
    (a = b) = (a.bv.toNat = b.bv.toNat) := by
  cases a; cases b
  simp [BitVec.toNat_inj]

attribute [local cbv_eval] isize_bits usize_bits iscalar_eq

open Lean Meta in
local cbv_simproc ↓ platformWidth (System.Platform.numBits) := fun e => do
  let lctx ← getLCtx
  for decl in lctx do
    let some (_, lhs, rhs) := decl.type.eq? | continue
    if ← isDefEq lhs e then return .step rhs decl.toExpr
  return .rfl

set_option maxRecDepth 16384 in
set_option cbv.maxSteps 40000000 in
/-- RFC 4253 §4.2: the translated writer writes both identification lines. -/
theorem translated_ident_lines :
    writeIdent config.identification = ok (some (Ssh.identLine config.identification)) ∧
    writeIdent Runs.clientIdent = ok (some (Ssh.identLine Runs.clientIdent)) := by
  rcases System.Platform.numBits_eq with width | width <;> refine ⟨?_, ?_⟩ <;> cbv

set_option maxRecDepth 16384 in
set_option cbv.maxSteps 40000000 in
/-- RFC 4253 §4.2: the translated readers read both identification lines
of the run as the spec readers do. -/
theorem translated_ident_reads :
    readClientIdent firstFlight = ok (some (Runs.clientIdent.proto, Runs.clientIdent.software,
      firstFlight.drop (Ssh.identLine Runs.clientIdent).length)) ∧
    readServerIdent serverFirst = ok (some (0, config.identification.proto,
      config.identification.software, serverFirst.drop (Ssh.identLine config.identification).length)) := by
  rcases System.Platform.numBits_eq with width | width <;> refine ⟨?_, ?_⟩ <;> cbv

set_option maxRecDepth 16384 in
set_option cbv.maxSteps 400000000 in
/-- RFC 4253 §6, §6.4: for every clear packet of the run, the translated sealer
writes the adapter's unencrypted packet and MAC, and the translated opener
reads it back to its payload. -/
theorem translated_packets :
    runPackets.map (fun x => sealPacket x.1 x.2.1 x.2.2) =
      runPackets.map (fun x => ok (some (adapterPacket x.1 x.2.1 x.2.2))) ∧
    runPackets.map (fun x => openPacket x.1 x.2.1 (adapterPacket x.1 x.2.1 x.2.2).1
        (adapterPacket x.1 x.2.1 x.2.2).2) =
      runPackets.map (fun x => ok (some x.2.2)) := by
  rcases System.Platform.numBits_eq with width | width <;> refine ⟨?_, ?_⟩ <;> cbv

theorem run_packets : runPackets.length = 12 := by decide +kernel

end

end EndToEnd.SecureShell.Codec
