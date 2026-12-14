import SshProtoSpec
import SshProtoSpec.Tail6

/-!
# SSH as deployed servers send it: the Observed layer

Some public SSH servers depart from an RFC 4253 requirement, and a client
that refuses them cannot reach them. This file names each departure as a
`Relaxation` and states the protocol spec's identification rules again with
exactly the named clause weakened. The protocol spec keeps every rule as the
RFC writes it and does not import this file. A client that must reach these
servers composes this layer. `OBSERVED.md` lists the servers and
the captured traces.

The only clause relaxed is the character set of 'softwareversion', so each
relation here reads it through `softwareChar allowed` and depends on the
allowed list through that test alone (`softwareChar_eq_nil`). With no
relaxation allowed each relation is the protocol spec's relation
(`parseIdentBody_nil`, `recvServerIdent_nil`, `sendValid_nil`,
`serverGreetingSendValid_nil`).
-/

namespace Ssh.Observed
open Ssh

/- RFC text (verbatim):
RFC 4253 4.2:
     Both the 'protoversion' and 'softwareversion' strings MUST consist of
     printable US-ASCII characters, with the exception of whitespace
     characters and the minus sign (-).  The 'softwareversion' string is
     primarily used to trigger compatibility extensions and to indicate
     the capabilities of an implementation.  The 'comments' string SHOULD
     contain additional information that might be useful in solving user
     problems.  As such, an example of a valid identification string is
-/
/-- A named departure from RFC 4253 seen on deployed servers. -/
inductive Relaxation where
  /-- RFC 4253 §4.2: "Both the 'protoversion' and 'softwareversion' strings
  MUST consist of printable US-ASCII characters, with the exception of
  whitespace characters and the minus sign (-)." Relaxed: 'softwareversion'
  may hold the minus sign. 'protoversion' stays as the RFC writes it, and
  a space still ends 'softwareversion'. Bitbucket ("SSH-2.0-conker_..."),
  GitLab.com ("SSH-2.0-GitLab-SSHD"), Gitee ("SSH-2.0-ssh-pilot-1.8.10")
  and Hugging Face ("SSH-2.0-Huggingface-SSHD"). -/
  | softwareVersionMinus
  deriving DecidableEq, Repr

/- States no RFC rule: the list of named departures. -/
/-- Every relaxation. -/
def Relaxation.all : List Relaxation := [.softwareVersionMinus]

/- RFC text (verbatim): the RFC 4253 4.2 paragraph above `Relaxation`; the
departure from it is named `softwareVersionMinus`. -/
/-- A 'softwareversion' character: `versionChar`, or the minus sign when
`softwareVersionMinus` is allowed. -/
def softwareChar (allowed : List Relaxation) (b : UInt8) : Bool :=
  versionChar b || (decide (Relaxation.softwareVersionMinus ∈ allowed) && b == 45)

/- States no RFC rule: with no relaxation the test is the protocol spec's. -/
theorem softwareChar_nil : softwareChar [] = versionChar := by
  funext b
  simp [softwareChar]

/- States no RFC rule: the test depends on the allowed list only through
`softwareVersionMinus`. -/
/-- Without `softwareVersionMinus` the test is the RFC's. -/
theorem softwareChar_eq_nil {allowed : List Relaxation}
    (h : Relaxation.softwareVersionMinus ∉ allowed) : softwareChar allowed = softwareChar [] := by
  funext b
  simp [softwareChar, h]

/- RFC text (verbatim):
RFC 4253 4.2:
        SSH-protoversion-softwareversion SP comments CR LF

RFC 4253 4.2:
     Since the protocol being defined in this set of documents is version
     2.0, the 'protoversion' MUST be "2.0".  The 'comments' string is
     OPTIONAL.  If the 'comments' string is included, a 'space' character
     (denoted above as SP, ASCII 32) MUST separate the 'softwareversion'
     and 'comments' strings.  The identification MUST be terminated by a
     single Carriage Return (CR) and a single Line Feed (LF) character
     (ASCII 13 and 10, respectively).  Implementers who wish to maintain
     compatibility with older, undocumented versions of this protocol may
     want to process the identification string without expecting the
     presence of the carriage return character for reasons described in
     Section 5 of this document.  The null character MUST NOT be sent.
     The maximum length of the string is 255 characters, including the
     Carriage Return and Line Feed.
-/
/-- `Ssh.parseIdentBody` with 'softwareversion' read by `sw`. -/
def parseIdentBodyWith (sw : UInt8 → Bool) (accepted : List Bytes) (l : Bytes) :
    Except IdentError Ident :=
  if l.contains 0 then .error .nullChar
  else
    let r := l.drop 4
    match splitOnByte 45 r with
    | [] => .error .malformed
    | [_] => .error .malformed
    | proto :: _ =>
      let afterProto := r.drop (proto.length + 1)
      let software := afterProto.takeWhile (· != 32)
      let tail := afterProto.drop software.length
      let comments := match tail with
        | [] => none
        | _ :: c => some c
      if !(proto.all versionChar && software.all sw) then .error .badChar
      else if !(accepted.contains proto) then .error (.versionNotSupported proto)
      else .ok ⟨proto, software, comments⟩

/- RFC text (verbatim): the RFC 4253 4.2 paragraphs above `parseIdentBodyWith`. -/
def parseIdentBody (allowed : List Relaxation) : List Bytes → Bytes → Except IdentError Ident :=
  parseIdentBodyWith (softwareChar allowed)

/- States no RFC rule: with no relaxation this is the protocol spec's parser. -/
theorem parseIdentBody_nil (accepted : List Bytes) (l : Bytes) :
    parseIdentBody [] accepted l = Ssh.parseIdentBody accepted l := by
  unfold parseIdentBody parseIdentBodyWith Ssh.parseIdentBody
  rw [softwareChar_nil]
  rfl

/- RFC text (verbatim):
RFC 4253 4.2:
     The server MAY send other lines of data before sending the version
     string.  Each line SHOULD be terminated by a Carriage Return and Line
     Feed.  Such lines MUST NOT begin with "SSH-", and SHOULD be encoded
     in ISO-10646 UTF-8 [RFC3629] (language is not specified).  Clients
     MUST be able to process such lines.  Such lines MAY be silently
     ignored, or MAY be displayed to the client user.  If they are
     displayed, control character filtering, as discussed in [SSH-ARCH],
     SHOULD be used.  The primary use of this feature is to allow TCP-
     wrappers to display an error message before disconnecting.
-/
/-- `Ssh.recvServerIdentAux` with the identification line read by
`parseIdentBodyWith sw`. -/
def recvServerIdentAuxWith (sw : UInt8 → Bool) (mode : IdentMode) :
    Nat → Bytes → Except IdentError (List Bytes × Ident × Bytes)
  | 0, _ => .error .incomplete
  | fuel + 1, s =>
    if startsWithSSH s then
      match takeIdentLine mode s with
      | .error e => .error e
      | .ok (body, rest') =>
        match parseIdentBodyWith sw clientAccepts body with
        | .ok i => .ok ([], i, rest')
        | .error e => .error e
    else
      match splitLine s with
      | none => .error .incomplete
      | some (l, rest) =>
        match recvServerIdentAuxWith sw mode fuel rest with
        | .ok (ls, i, r) => .ok ((if l.getLast? = some 13 then l.dropLast else l) :: ls, i, r)
        | .error e => .error e

/- RFC text (verbatim): the RFC 4253 4.2 paragraph above `recvServerIdentAuxWith`. -/
/-- `Ssh.recvServerIdent` with 'softwareversion' read by `softwareChar
allowed`. -/
def recvServerIdent (allowed : List Relaxation) (mode : IdentMode) (s : Bytes) :
    Except IdentError (List Bytes × Ident × Bytes) :=
  recvServerIdentAuxWith (softwareChar allowed) mode (s.length + 1) s

/- States no RFC rule: with no relaxation this is the protocol spec's reader. -/
theorem recvServerIdentAuxWith_nil (mode : IdentMode) (fuel : Nat) (s : Bytes) :
    recvServerIdentAuxWith (softwareChar []) mode fuel s = Ssh.recvServerIdentAux mode fuel s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    have hp := parseIdentBody_nil clientAccepts
    unfold parseIdentBody at hp
    simp only [recvServerIdentAuxWith, Ssh.recvServerIdentAux, hp, ih]
    all_goals rfl

/- States no RFC rule: with no relaxation this is the protocol spec's reader. -/
theorem recvServerIdent_nil (mode : IdentMode) (s : Bytes) :
    recvServerIdent [] mode s = Ssh.recvServerIdent mode s :=
  recvServerIdentAuxWith_nil mode _ s

/- RFC text (verbatim): the RFC 4253 4.2 paragraphs above `Relaxation` and
`parseIdentBodyWith`. -/
/-- `Ssh.Ident.SendValid` with 'softwareversion' read by `softwareChar
allowed`. -/
def SendValid (allowed : List Relaxation) (i : Ident) : Prop :=
  i.proto = nm "2.0" ∧ i.software.all (softwareChar allowed) ∧
  (∀ c, i.comments = some c → ¬ c.contains 0 ∧ ¬ c.contains 10) ∧
  (identLine i).length ≤ 255

/- States no RFC rule: with no relaxation this is the protocol spec's rule. -/
theorem sendValid_nil (i : Ident) : SendValid [] i ↔ i.SendValid := by
  simp only [SendValid, Ident.SendValid, softwareChar_nil]

/- RFC text (verbatim):
RFC 4253 4.2:
     The server MAY send other lines of data before sending the version
     string.  Each line SHOULD be terminated by a Carriage Return and Line
     Feed.  Such lines MUST NOT begin with "SSH-", and SHOULD be encoded
     in ISO-10646 UTF-8 [RFC3629] (language is not specified).  Clients
     MUST be able to process such lines.  Such lines MAY be silently
     ignored, or MAY be displayed to the client user.  If they are
     displayed, control character filtering, as discussed in [SSH-ARCH],
     SHOULD be used.  The primary use of this feature is to allow TCP-
     wrappers to display an error message before disconnecting.

RFC 4253 5.1:
     Server implementations MAY support a configurable compatibility flag
     that enables compatibility with old versions.  When this flag is on,
     the server SHOULD identify its 'protoversion' as "1.99".  Clients
     using protocol 2.0 MUST be able to identify this as identical to
     "2.0".  In this mode, the server SHOULD NOT send the Carriage Return
     character (ASCII 13) after the identification string.

RFC 4253 5.1:
     In the compatibility mode, the server SHOULD NOT send any further
     data after sending its identification string until it has received an
     identification string from the client.  The server can then determine
     whether the client is using an old protocol, and can revert to the
     old protocol if required.  In the compatibility mode, the server MUST
     NOT send additional data before the identification string.
-/
/-- `Ssh.ServerGreetingSendValid` with 'softwareversion' read by
`softwareChar allowed`. -/
def ServerGreetingSendValid (allowed : List Relaxation) (pre : List (Bytes × Bool)) (i : Ident)
    (wire : Bytes) : Prop :=
  (SendValid allowed i ∧ (∀ l ∈ pre, ¬ startsWithSSH l.1 ∧ ¬ l.1.contains 10) ∧
    wire = (pre.map (fun (l, crlf) => l ++ (if crlf then [13, 10] else [10]))).flatten ++
      identLine i) ∨
  (i.proto = nm "1.99" ∧ i.software.all (softwareChar allowed) = true ∧
    (∀ c, i.comments = some c → ¬ c.contains 0 ∧ ¬ c.contains 10) ∧
    pre = [] ∧ (wire = identLine i ∨ wire = identBody i ++ [10]) ∧ wire.length ≤ 255)

/- States no RFC rule: with no relaxation this is the protocol spec's rule. -/
theorem serverGreetingSendValid_nil (pre : List (Bytes × Bool)) (i : Ident) (wire : Bytes) :
    ServerGreetingSendValid [] pre i wire ↔ Ssh.ServerGreetingSendValid pre i wire := by
  simp only [ServerGreetingSendValid, Ssh.ServerGreetingSendValid, sendValid_nil,
    softwareChar_nil]

end Ssh.Observed
