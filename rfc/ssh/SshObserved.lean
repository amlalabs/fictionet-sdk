import SshProtoSpec

/-!
# SSH as deployed servers send it: the Observed layer

Some public SSH servers depart from an RFC 4253 requirement, and a client
that refuses them cannot reach them. This file names each departure as a
`Relaxation` and states the protocol spec's identification rules again with
exactly the named clause weakened. The protocol spec keeps every rule as the
RFC writes it, and the engine core stays strict: neither the protocol spec,
the engine spec nor the engine imports this file. A client lane that must
reach these servers composes this layer. `OBSERVED.md` lists the servers and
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

/-- Every relaxation. -/
def Relaxation.all : List Relaxation := [.softwareVersionMinus]

/-- A 'softwareversion' character: `versionChar`, or the minus sign when
`softwareVersionMinus` is allowed. -/
def softwareChar (allowed : List Relaxation) (b : UInt8) : Bool :=
  versionChar b || (decide (Relaxation.softwareVersionMinus ∈ allowed) && b == 45)

theorem softwareChar_nil : softwareChar [] = versionChar := by
  funext b
  simp [softwareChar]

/-- Without `softwareVersionMinus` the test is the RFC's. -/
theorem softwareChar_eq_nil {allowed : List Relaxation}
    (h : Relaxation.softwareVersionMinus ∉ allowed) : softwareChar allowed = softwareChar [] := by
  funext b
  simp [softwareChar, h]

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

def parseIdentBody (allowed : List Relaxation) : List Bytes → Bytes → Except IdentError Ident :=
  parseIdentBodyWith (softwareChar allowed)

theorem parseIdentBody_nil (accepted : List Bytes) (l : Bytes) :
    parseIdentBody [] accepted l = Ssh.parseIdentBody accepted l := by
  unfold parseIdentBody parseIdentBodyWith Ssh.parseIdentBody
  rw [softwareChar_nil]
  rfl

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

/-- `Ssh.recvServerIdent` with 'softwareversion' read by `softwareChar
allowed`. -/
def recvServerIdent (allowed : List Relaxation) (mode : IdentMode) (s : Bytes) :
    Except IdentError (List Bytes × Ident × Bytes) :=
  recvServerIdentAuxWith (softwareChar allowed) mode (s.length + 1) s

theorem recvServerIdentAuxWith_nil (mode : IdentMode) (fuel : Nat) (s : Bytes) :
    recvServerIdentAuxWith (softwareChar []) mode fuel s = Ssh.recvServerIdentAux mode fuel s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    have hp := parseIdentBody_nil clientAccepts
    unfold parseIdentBody at hp
    simp only [recvServerIdentAuxWith, Ssh.recvServerIdentAux, hp, ih]
    all_goals rfl

theorem recvServerIdent_nil (mode : IdentMode) (s : Bytes) :
    recvServerIdent [] mode s = Ssh.recvServerIdent mode s :=
  recvServerIdentAuxWith_nil mode _ s

/-- `Ssh.Ident.SendValid` with 'softwareversion' read by `softwareChar
allowed`. -/
def SendValid (allowed : List Relaxation) (i : Ident) : Prop :=
  i.proto = nm "2.0" ∧ i.software.all (softwareChar allowed) ∧
  (∀ c, i.comments = some c → ¬ c.contains 0 ∧ ¬ c.contains 10) ∧
  (identLine i).length ≤ 255

theorem sendValid_nil (i : Ident) : SendValid [] i ↔ i.SendValid := by
  simp only [SendValid, Ident.SendValid, softwareChar_nil]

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

theorem serverGreetingSendValid_nil (pre : List (Bytes × Bool)) (i : Ident) (wire : Bytes) :
    ServerGreetingSendValid [] pre i wire ↔ Ssh.ServerGreetingSendValid pre i wire := by
  simp only [ServerGreetingSendValid, Ssh.ServerGreetingSendValid, sendValid_nil,
    softwareChar_nil]

end Ssh.Observed
