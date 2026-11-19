import SshTrace.Companion

/-! The first part of `Conforms` or `CompanionConforms` a capture fails, as
text, for reading rejections. Each step decides the same proposition the
relation states, in the relation's order. -/

namespace SshTrace
open Ssh

def text (b : Bytes) : String := String.ofList (b.map fun x => Char.ofNat x.toNat)

/-- The index (in relay order) of the first packet whose framing or
sequence number fails. -/
def firstBadFrame (cn sn : Nat) : List Packet → Nat → Option Nat
  | [], _ => none
  | p :: rest, i =>
    match p.side with
    | .client => if decide (PacketConforms cn p) then firstBadFrame (cn + 1) sn rest (i + 1) else some i
    | .server => if decide (PacketConforms sn p) then firstBadFrame cn (sn + 1) rest (i + 1) else some i

/-- What in a KEXINIT breaks `KexInit.SendValid`. -/
def kexinitFaults (k : KexInit) : List String :=
  (if k.cookie.length = 16 then [] else ["cookie length"]) ++
  ([k.kexAlgs, k.hostKeyAlgs, k.encC2S, k.encS2C, k.macC2S, k.macS2C, k.compC2S,
    k.compS2C].flatMap fun l =>
      (if l = [] then ["empty algorithm list"] else []) ++
      (l.filter (fun n => !validAlgName n)).map fun n => s!"algorithm name {text n}") ++
  ([k.langC2S, k.langS2C].flatMap fun l =>
    (l.filter (fun n => !(validLangTag n && !n.isEmpty))).map fun n => s!"language tag {text n}") ++
  (if k.reserved = 0 then [] else ["reserved field"])

def kexinitDiagnosis (side : String) (ctx : Ctx) (sd : Side) (k : KexInit) : Option String :=
  if decide (MaySendIn ctx sd (.kexinit k)) then none
  else some s!"{side} KEXINIT: {kexinitFaults k}"

def shape (ms : List (Side × Msg)) : String :=
  s!"client {(sideMsgs .client ms).map msgNum}, server {(sideMsgs .server ms).map msgNum}"

def identDetail (r : Except IdentError (List Bytes × Ident × Bytes)) : String :=
  match r with
  | .ok (pre, i, rest) =>
    let comments := (i.comments.map text).getD "none"
    s!"{pre.length} preamble lines, {rest.length} bytes after; protocol {text i.proto}, " ++
    s!"software {text i.software} (version characters only: {i.software.all versionChar}), " ++
    s!"comments {comments}, length {(identLine i).length}"
  | .error e => s!"does not parse: {repr e}"

def diagnoseFront (c : Capture) : Option String :=
  if !decide (ClientGreeting c.clientIdent) then
    some s!"client identification line: {identDetail ((recvClientIdent .strict c.clientIdent).map fun (i, r) => ([], i, r))}"
  else if !decide (ServerGreeting c.serverIdent) then
    some s!"server identification line: {identDetail (recvServerIdent .strict c.serverIdent)}"
  else (firstBadFrame 0 0 c.packets 0).map fun i => s!"packet {i}: framing or sequence number"

def replyFaults (m : Method) (alg body : Bytes) : String :=
  match m with
  | .dh14 =>
    match pDhReply.run' body with
    | .ok (ks, f, sig) =>
      s!"f in range {dhValueOk group14 f}, host key {hostKeyOk alg ks}, signature {signatureOk alg sig}"
    | .error e => s!"reply does not parse: {repr e}"
  | _ =>
    match pStrs3.run' body with
    | .ok (ks, q, sig) =>
      s!"share {serverShareOk m q} ({q.length} octets), host key {hostKeyOk alg ks}, signature {signatureOk alg sig}"
    | .error e => s!"reply does not parse: {repr e}"

/-- Why a group exchange (RFC 4419) fails `GexKex`. -/
def gexFaults (ck sk : KexInit) (request group init reply : Bytes) : String :=
  match kexinitDiagnosis "client" otherContext .client ck,
      kexinitDiagnosis "server" otherContext .server sk with
  | some d, _ | none, some d => d
  | none, none =>
    if ck.firstKexFollows || sk.firstKexFollows then "first_kex_packet_follows is set"
    else match negotiate companionCaps ck sk with
    | .error f => s!"negotiation fails: {repr f}"
    | .ok n =>
      match methodOf n.kex, pGexRequest.run' request, pMpints2.run' group, pOneMpint.run' init,
          pDhReply.run' reply with
      | some .gex, .ok _, .ok (p, _), .ok e, .ok (ks, f, sig) =>
        s!"e in [1, p-1] {gexValueOk p e}, f in [1, p-1] {gexValueOk p f}, " ++
        s!"host key {hostKeyOk n.hostKey ks}, signature {signatureOk n.hostKey sig}, " ++
        "or the messages out of order"
      | some .gex, _, _, _, _ => "a group exchange message does not parse"
      | _, _, _, _, _ => s!"negotiated {text n.kex}, not a group exchange method"

def diagnoseCompanion (c : Capture) : String :=
  match diagnoseFront c with
  | some d => d
  | none =>
    match otherMessages c.packets with
    | .error e => s!"payload does not decode: {repr e}"
    | .ok ms =>
      match sideMsgs .client ms, sideMsgs .server ms with
      | [.kexinit ck, .unrecognized i init, .newkeys], [.kexinit sk, .unrecognized r reply, .newkeys] =>
        if !(i == 30 && r == 31) then s!"method message numbers {i}, {r}"
        else if !decide (ms.findIdx (isMethodMsg .client 30) < ms.findIdx (isMethodMsg .server 31)) then
          "the reply precedes the init"
        else match kexinitDiagnosis "client" otherContext .client ck,
            kexinitDiagnosis "server" otherContext .server sk with
        | some d, _ | none, some d => d
        | none, none =>
          if ck.firstKexFollows || sk.firstKexFollows then "first_kex_packet_follows is set"
          else match negotiate companionCaps ck sk with
          | .error f => s!"negotiation fails: {repr f}"
          | .ok n =>
            match methodOf n.kex with
            | none => s!"negotiated {text n.kex}, a method outside the companion set"
            | some m =>
              if !initOk m init then s!"{text n.kex} init body"
              else if !replyOk m n.hostKey reply then
                s!"{text n.kex} reply with {text n.hostKey}: {replyFaults m n.hostKey reply}"
              else if !decide (windows ms) then "key exchange window"
              else "conforms"
      | [.kexinit ck, .unrecognized q request, .unrecognized i init, .newkeys],
        [.kexinit sk, .unrecognized g group, .unrecognized r reply, .newkeys] =>
        if !(q == 34 && g == 31 && i == 32 && r == 33) then
          s!"group exchange message numbers {q}, {g}, {i}, {r}"
        else if !decide (CompanionExchange ms) then
          s!"group exchange: {gexFaults ck sk request group init reply}"
        else if !decide (windows ms) then "key exchange window"
        else "conforms"
      | _, _ => s!"message sequence: {shape ms}"

def diagnoseDh (c : Capture) : String :=
  match diagnoseFront c with
  | some d => d
  | none =>
    match messages c.packets with
    | .error e => s!"payload does not decode: {repr e}"
    | .ok ms =>
      if decide (Exchange ms ∧ windows ms) then "conforms"
      else if !decide (windows ms) then "key exchange window"
      else match ms with
        | a :: b :: (.client, .kexdhInit e) :: (.server, .kexdhReply key f sig) :: _ =>
          match a, b with
          | (.client, .kexinit ck), (.server, .kexinit sk)
          | (.server, .kexinit sk), (.client, .kexinit ck) =>
            match kexinitDiagnosis "client" dhContext .client ck,
                kexinitDiagnosis "server" dhContext .server sk with
            | some d, _ | none, some d => d
            | none, none =>
              match negotiate rfcCaps ck sk with
              | .error f => s!"negotiation fails: {repr f}"
              | .ok n =>
                s!"negotiated {text n.kex} with {text n.hostKey}; FixedDh {decide (FixedDh ck sk e key f sig)}"
          | _, _ => s!"message sequence: {shape ms}"
        | _ => s!"message sequence: {shape ms}"

/-- Both readings; a capture conforms when either does. -/
def diagnose (c : Capture) : String :=
  s!"companion: {diagnoseCompanion c} | RFC 4253 DH: {diagnoseDh c}"

end SshTrace
