import SshDoNothing

/-! # The SSH spec is satisfiable: a whole session from the client's side

A client connection that does everything a session does: it sends its
identification line and KEXINIT, runs the Diffie-Hellman key exchange
"diffie-hellman-group14-sha256" (RFC 4253 §8, RFC 9142, the method RFC 9142
makes mandatory) with an "ssh-ed25519" host key (RFC 8709), checks the
server's signature on the exchange hash, switches keys with NEWKEYS (§7.3),
requests the "ssh-userauth" service (§10), authenticates (RFC 4252), opens a
session channel (RFC 4254 §5.1), sends and receives data on it (§5.2), closes
it (§5.3) and then closes the connection. It meets `ConnOk` with the bytes it
sent and read, and the party that runs it meets `PartyLive`. Wherever the
client reads, it can read any message of RFC 4253 §11 instead (`AnyTimeOk`);
it then handles that message as §11 says and closes the connection
(`AnyTime.withNoise`).

The hash (SHA-256) and the signature check (Ed25519) are the shared crypto
specification's, as the spec fixes them. The server's host key is the key of
RFC 8032 §7.1 test 1, and it signs the exchange hash with Ed25519
(`witnessSign`). The random draws are those of any `Prims` whose KEXINIT
cookie draws are 16 bytes and whose DH exponent draws are 0 (so x = 2, which
RFC 4253 §8 allows: 1 < x < q); `PrimsOk` states this together with the
signature check on this session's exchange hash, and `witnessPrims_ok` shows
it holds for `witnessPrims` (16 zero bytes per cookie), the check computed in
the kernel. The negotiated cipher, MAC and compression are "none" (RFC 4253
§6.2-§6.4 define them; they are OPTIONAL). -/

namespace Ssh
namespace Witness

open DirectionProps

/-! ## The session -/

def identC : Ident := ⟨nm "2.0", nm "client", none⟩
def identS : Ident := ⟨nm "2.0", nm "server", none⟩

def kexName : Bytes := nm "diffie-hellman-group14-sha256"
def hkName : Bytes := nm "ssh-ed25519"
def noneName : Bytes := nm "none"

/-- The client's KEXINIT: its cookie is the connection's first cookie draw. -/
def kiC (P : Prims) : KexInit :=
  ⟨P.randomCookie 0 0, [kexName], [hkName], [noneName], [noneName], [noneName], [noneName],
    [noneName], [noneName], [], [], false, 0⟩

/-- The server's KEXINIT: its cookie is the server connection's first cookie
draw. -/
def kiS (P : Prims) : KexInit :=
  ⟨P.randomCookie 1 0, [kexName], [hkName], [noneName], [noneName], [noneName], [noneName],
    [noneName], [noneName], [], [], false, 0⟩

/-- The server's Ed25519 public key (32 octets): the public key of RFC 8032
§7.1 test 1 (`CryptoSpec.ed25519Test1Pub`), and its host key blob K_S. -/
def pk : Bytes :=
  [0xd7, 0x5a, 0x98, 0x01, 0x82, 0xb1, 0x0a, 0xb7, 0xd5, 0x4b, 0xfe, 0xd3, 0xc9, 0x64, 0x07, 0x3a,
   0x0e, 0xe1, 0x72, 0xf3, 0xda, 0xa6, 0x23, 0x25, 0xaf, 0x02, 0x1a, 0x68, 0xf7, 0x07, 0x51, 0x1a]
def kS : Bytes := encStr hkName ++ encStr pk

/-- RFC 4253 §8: the client's x = 2, so e = 2^2 mod p = 4; the server's
y = 1, so f = 2. -/
def eC : Int := 4
def fS : Int := 2
/-- K = f^x mod p = e^y mod p. -/
def kShared : Int := 4

/-- H = hash(V_C || V_S || I_C || I_S || K_S || e || f || K), SHA-256. -/
def exHash (P : Prims) : Bytes :=
  exchangeHash (HashAlg.run .sha256) identC identS (encodeMsg (.kexinit (kiC P))) (encodeMsg (.kexinit (kiS P))) kS eC fS kShared

/-- The server's signature on H. -/
def sigOf (P : Prims) (sign : Bytes → Bytes) : Bytes := encSignature ⟨hkName, sign (exHash P)⟩

def user : Bytes := nm "user"
def hello : Bytes := nm "hello"
def win : UInt32 := 1048576
def maxPkt : UInt32 := 16384

/-- The client's local trace. -/
def run (P : Prims) (sign : Bytes → Bytes) : Trace :=
  [.send (.kexinit (kiC P)),
   .recv 0 (.kexinit (kiS P)) .processed,
   .send (.kexdhInit eC),
   .recv 1 (.kexdhReply kS fS (sigOf P sign)) .processed,
   .send .newkeys,
   .recv 2 .newkeys .processed,
   .send (.serviceRequest serviceUserauth),
   .recv 3 (.serviceAccept serviceUserauth) .processed,
   .send (.userauthRequest user serviceConnection .methodNone),
   .recv 4 .userauthSuccess .processed,
   .send (.channelOpen 0 win maxPkt .session),
   .recv 5 (.channelOpenConfirmation 0 7 win maxPkt []) .processed,
   .send (.channelData 7 hello),
   .recv 6 (.channelData 0 hello) .processed,
   .send (.channelClose 7),
   .recv 7 (.channelClose 0) .processed,
   .closed]

/-- What the client sent and received, in order. -/
def sentList (P : Prims) : List Msg :=
  [.kexinit (kiC P), .kexdhInit eC, .newkeys, .serviceRequest serviceUserauth,
   .userauthRequest user serviceConnection .methodNone, .channelOpen 0 win maxPkt .session,
   .channelData 7 hello, .channelClose 7]

def recvList (P : Prims) (sign : Bytes → Bytes) : List Msg :=
  [.kexinit (kiS P), .kexdhReply kS fS (sigOf P sign), .newkeys, .serviceAccept serviceUserauth,
   .userauthSuccess, .channelOpenConfirmation 0 7 win maxPkt [], .channelData 0 hello, .channelClose 0]

def conn (P : Prims) (sign : Bytes → Bytes) : Conn where
  side := .client
  ownIdent := identC
  peerIdent := identS
  hostKeys := fun _ => none
  hostKeyTrusted := fun k => k == kS
  secrets := [2]
  trace := run P sign
  recvPayloads := (recvList P sign).map encodeMsg

theorem sentMsgs_run (P : Prims) (sign : Bytes → Bytes) : sentMsgs (run P sign) = sentList P := rfl

theorem recvMsgs_run (P : Prims) (sign : Bytes → Bytes) : recvMsgs (run P sign) = recvList P sign := rfl

theorem negotiate_ok : negotiate rfcCaps (kiC P) (kiS P) =
    .ok ⟨kexName, hkName, noneName, noneName, noneName, noneName, noneName, noneName⟩ := by
  rfl

/-! ## Facts about the trace -/

/-- Case analysis over the seventeen positions of the trace. -/
macro "idx_cases " i:ident : tactic =>
  `(tactic| rcases $i:ident with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|$i:ident)

theorem strict_off (P : Prims) (sign : Bytes → Bytes) : strictAt .client (run P sign) = .off := rfl

theorem capabilities_ok (P : Prims) (sign : Bytes → Bytes) :
    CapabilitiesOk ⟨fun _ => true, fun _ => true, fun _ => true, fun _ => true, fun _ => true, fun _ => true⟩
      (run P sign) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro ki _
  simp

theorem kexWindow_ok (P : Prims) (sign : Bytes → Bytes) : KexWindowOk (sentMsgs (run P sign)) := rfl

theorem beforeFirstKex_ok (P : Prims) (sign : Bytes → Bytes) : BeforeFirstKexOk (sentMsgs (run P sign)) := rfl

/-- The events of the trace, one by one. -/
theorem run_get (P : Prims) (sign : Bytes → Bytes) (i : Nat) (e : Ev) (h : (run P sign)[i]? = some e) :
    i < 17 ∧ e = (run P sign)[i]?.getD .closed := by
  have hl : i < (run P sign).length := by
    rcases Nat.lt_or_ge i (run P sign).length with hi | hi
    · exact hi
    · rw [List.getElem?_eq_none hi] at h; cases h
  refine ⟨hl, ?_⟩
  rw [h]; rfl

theorem disconnect_ok (P : Prims) (sign : Bytes → Bytes) : DisconnectRule (run P sign) := by
  constructor
  · intro i hi
    have : i < 17 := by
      rcases Nat.lt_or_ge i 17 with h | h
      · exact h
      · simp [isClosingAt, isDisconnectSendAt, List.getElem?_eq_none (show (run P sign).length ≤ i from h)] at hi
    idx_cases i <;> simp_all [isClosingAt, isDisconnectSendAt, run, isDisconnectMsg]
    omega
  · intro i s m h hi hd
    obtain ⟨hl, he⟩ := run_get P sign i _ hi
    idx_cases i <;> simp_all [run, isDisconnectMsg]
    omega

theorem authKeyBlobs_ok (P : Prims) (sign : Bytes → Bytes) : AuthKeyBlobsSendOk (run P sign) := by
  intro m hm
  rw [sentMsgs_run] at hm
  simp only [sentList, List.mem_cons, List.mem_nil_iff, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial

theorem indicator_ok (P : Prims) (sign : Bytes → Bytes) : IndicatorRoleOk .client (run P sign) := by
  intro ki hki
  rw [sentMsgs_run] at hki
  simp only [sentList, List.mem_cons, List.mem_nil_iff, or_false] at hki
  rcases hki with h | h | h | h | h | h | h | h <;> cases h
  show extInfoIndicator .server ∉ [kexName]
  decide

theorem extInfoSend_ok (P : Prims) (sign : Bytes → Bytes) : ExtInfoSendOk .client (run P sign) := by
  intro j body h
  obtain ⟨hl, he⟩ := run_get P sign j _ h
  idx_cases j <;> simp [run] at he

theorem strictSend_ok (P : Prims) (sign : Bytes → Bytes) : StrictSendOk .client (run P sign) := by
  intro h; rw [strict_off] at h; cases h

/-! ## The key exchange, as the trace records it -/

def neg : Negotiated := ⟨kexName, hkName, noneName, noneName, noneName, noneName, noneName, noneName⟩

theorem ownWindow_run (P : Prims) (sign : Bytes → Bytes) : ownWindow (run P sign) 0 = some (0, 4) := rfl
theorem peerWindow_run (P : Prims) (sign : Bytes → Bytes) : peerWindow (run P sign) 0 = some (1, 5) := rfl
theorem pairKnownAt_run (P : Prims) (sign : Bytes → Bytes) : pairKnownAt (run P sign) 0 = some 1 := rfl
theorem kexPair_run (P : Prims) (sign : Bytes → Bytes) :
    kexPairMsgs .client (run P sign) 0 = some (kiC P, (kiS P)) := rfl
theorem negAt_run (P : Prims) (sign : Bytes → Bytes) : negAt .client (run P sign) 0 = some (.ok neg) := rfl

theorem dhGroup_neg : dhGroupOf neg.kex = some group14Sha256 := rfl

/-- What the key exchange produced: K = 64 and H. -/
def kexOut (P : Prims) : KexOutput := ⟨neg, kShared, exHash P⟩

theorem kexOutputAt_run (P : Prims) (sign : Bytes → Bytes) :
    (conn P sign).kexOutputAt P 0 = some (kexOut P) := rfl

theorem kexOutputs_run (P : Prims) (sign : Bytes → Bytes) :
    (conn P sign).kexOutputs P = [kexOut P] := rfl

/-- The epoch after the key exchange: cipher, MAC and compression "none". -/
def epoch1 : EpochState := ⟨.none, .none, .none, [], [], []⟩

theorem epochAt_one (P : Prims) (dir : Dir) : epochAt dir [kexOut P] 1 = some epoch1 := by
  cases dir <;> rfl

theorem epoch1_framing (P : Prims) : epoch1.framing P = noneFraming := by
  simp [EpochState.framing, epoch1, noneFraming, CipherAlg.framingBlock, MacAlg.len, MacAlg.compute]

/-! ## The two directions on the wire -/

/-- A payload a packet carries under `noneFraming` with the default limits. -/
theorem payload_ok (b : Bool) (p : Bytes) (hne : p ≠ []) (hl : p.length ≤ 32768) :
    (b = true ∨ p ≠ []) ∧ p.length ≤ 32768 ∧ ∀ seq, SendPacket noneFraming 35000 seq p (packetOf p) [] :=
  ⟨Or.inr hne, hl, fun seq => sendPacket_packetOf 35000 seq p hne (by omega) (by decide)⟩

theorem recv_payload_ok (p : Bytes) (hne : p ≠ []) (hl : p.length ≤ 32768) :
    (true = true ∨ p ≠ []) ∧ p.length ≤ 32768 ∧
      ∀ seq, RecvPacketForm noneFraming 35000 seq p (packetOf p) [] :=
  ⟨Or.inl rfl, hl, fun seq => recvPacketForm_of_sendPacket (sendPacket_packetOf 35000 seq p hne (by omega) (by decide))⟩

theorem kexinit_length (P : Prims) (hc : (P.randomCookie 0 0).length = 16) :
    (encodeMsg (.kexinit (kiC P))).length ≤ 32768 := by
  simp only [encodeMsg, encKexInit, kiC, List.length_append, hc, WireProps.encNameList_length,
    WireProps.encBool_length, WireProps.encU32_length, List.length_singleton]
  decide

theorem kexinitS_length (P : Prims) (hc : (P.randomCookie 1 0).length = 16) :
    (encodeMsg (.kexinit (kiS P))).length ≤ 32768 := by
  simp only [encodeMsg, encKexInit, kiS, hc, List.length_append,
    WireProps.encNameList_length, WireProps.encBool_length, WireProps.encU32_length,
    List.length_singleton]
  decide

theorem reply_length (P : Prims) (sign : Bytes → Bytes) (hs : ∀ d, (sign d).length = 64) :
    (encodeMsg (.kexdhReply kS fS (sigOf P sign))).length ≤ 32768 := by
  simp only [encodeMsg, sigOf, encSignature, List.length_append, WireProps.encStr_length,
    WireProps.encMpint_length, hs, List.length_singleton]
  decide

def sendPayloads (P : Prims) : List Bytes := (sentList P).map encodeMsg
def recvPayloads (P : Prims) (sign : Bytes → Bytes) : List Bytes := (recvList P sign).map encodeMsg

def sendWire (P : Prims) : Bytes := ((sendPayloads P).map packetOf).flatten
def recvWire (P : Prims) (sign : Bytes → Bytes) : Bytes := ((recvPayloads P sign).map packetOf).flatten

theorem sendPayloads_split (P : Prims) : sendPayloads P =
    [encodeMsg (.kexinit (kiC P)), encodeMsg (.kexdhInit eC)] ++ [21] ::
      [encodeMsg (.serviceRequest serviceUserauth),
       encodeMsg (.userauthRequest user serviceConnection .methodNone),
       encodeMsg (.channelOpen 0 win maxPkt .session), encodeMsg (.channelData 7 hello),
       encodeMsg (.channelClose 7)] := rfl

theorem recvPayloads_split (P : Prims) (sign : Bytes → Bytes) : recvPayloads P sign =
    [encodeMsg (.kexinit (kiS P)), encodeMsg (.kexdhReply kS fS (sigOf P sign))] ++ [21] ::
      [encodeMsg (.serviceAccept serviceUserauth), encodeMsg .userauthSuccess,
       encodeMsg (.channelOpenConfirmation 0 7 win maxPkt []), encodeMsg (.channelData 0 hello),
       encodeMsg (.channelClose 0)] := rfl

theorem sendDirection_ok (P : Prims) (hc : (P.randomCookie 0 0).length = 16) :
    SendDirectionOk P .c2s [kexOut P] ⟨32768, 35000⟩ (sendPayloads P) (sendWire P) .off := by
  unfold SendDirectionOk sendWire
  rw [sendPayloads_split]
  apply directionWire_oneKex SendPacket P .c2s [kexOut P] _ _ _ false epoch1 (epochAt_one P .c2s)
    (epoch1_framing P) rfl rfl
  · intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl <;> simp [encodeMsg]
  · intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp [encodeMsg]
  · intro p hp
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact payload_ok _ _ (by simp [encodeMsg]) (kexinit_length P hc)
    all_goals exact payload_ok _ _ (by simp [encodeMsg]) (by decide)

theorem recvDirection_wire (P : Prims) (sign : Bytes → Bytes) (hs : ∀ d, (sign d).length = 64)
    (hc : (P.randomCookie 1 0).length = 16) :
    DirectionWire RecvPacketForm P .s2c [kexOut P] defaultPeerLimits (recvPayloads P sign)
      (recvWire P sign) [] true .off := by
  unfold recvWire
  rw [recvPayloads_split]
  apply directionWire_oneKex RecvPacketForm P .s2c [kexOut P] _ _ _ true epoch1 (epochAt_one P .s2c)
    (epoch1_framing P) rfl rfl
  · intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl <;> simp [encodeMsg]
  · intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp [encodeMsg]
  · intro p hp
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact recv_payload_ok _ (by simp [encodeMsg]) (kexinitS_length P hc)
    · exact recv_payload_ok _ (by simp [encodeMsg]) (reply_length P sign hs)
    all_goals exact recv_payload_ok _ (by simp [encodeMsg]) (by decide)

/-! ## What the client sends, and how it reads what it receives -/

theorem kiC_valid (P : Prims) (hc : (P.randomCookie 0 0).length = 16) : (kiC P).SendValid := by
  refine ⟨hc, ?_, ?_, rfl⟩
  · intro l hl
    simp only [kiC, List.mem_cons, List.mem_nil_iff, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro l hl
    simp only [kiC, List.mem_cons, List.mem_nil_iff, or_false] at hl
    rcases hl with rfl | rfl <;> simp

theorem kiS_valid (P : Prims) (hc : (P.randomCookie 1 0).length = 16) : (kiS P).SendValid := by
  refine ⟨hc, ?_, ?_, rfl⟩
  · intro l hl
    simp only [kiS, List.mem_cons, List.mem_nil_iff, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro l hl
    simp only [kiS, List.mem_cons, List.mem_nil_iff, or_false] at hl
    rcases hl with rfl | rfl <;> simp

theorem small_length (m : Msg) (h : (encodeMsg m).length ≤ 32768) : (encodeMsg m).length < 2 ^ 32 := by
  omega

theorem maySend_ok (P : Prims) (sign : Bytes → Bytes) (hc : (P.randomCookie 0 0).length = 16) :
    MaySendTraceOk .client (run P sign) := by
  intro j m h
  obtain ⟨hl, he⟩ := run_get P sign j _ h
  idx_cases j <;> simp only [run, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
    Ev.send.injEq, reduceCtorEq] at he
  all_goals first | omega | subst he
  · exact WireProps.maySendIn_of_sendValid _ _ _ (Or.inl rfl) (kiC_valid P hc) trivial
      (small_length _ (kexinit_length P hc))
  · exact WireProps.maySendIn_of_sendValid _ _ _ (Or.inr rfl) trivial rfl (by decide)
  · exact WireProps.maySendIn_of_sendValid _ _ _ (Or.inl rfl) trivial trivial (by decide)
  · exact WireProps.maySendIn_of_sendValid _ _ _ (Or.inr rfl) (by show validAlgName _ = true; decide)
      trivial (by decide)
  · exact WireProps.maySendIn_of_sendValid _ _ _ (Or.inr rfl)
      (by show validUtf8 _ = true ∧ validAlgName _ = true ∧ True; exact ⟨by decide, by decide, trivial⟩)
      trivial (by decide)
  · exact WireProps.maySendIn_of_sendValid _ _ _ (Or.inl rfl) trivial trivial (by decide)
  · exact WireProps.maySendIn_of_sendValid _ _ _ (Or.inl rfl) trivial trivial (by decide)
  · exact WireProps.maySendIn_of_sendValid _ _ _ (Or.inl rfl) trivial trivial (by decide)

theorem recvPositions_kexinit_run (P : Prims) (sign : Bytes → Bytes) :
    recvPositions (run P sign) isKexinitMsg = [1] := rfl

theorem sendPositions_kexinit_run (P : Prims) (sign : Bytes → Bytes) :
    sendPositions (run P sign) isKexinitMsg = [0] := rfl

theorem peerWindow_succ (P : Prims) (sign : Bytes → Bytes) (k : Nat) :
    peerWindow (run P sign) (k + 1) = none := by
  simp [peerWindow, recvPositions_kexinit_run]

theorem ownWindow_succ (P : Prims) (sign : Bytes → Bytes) (k : Nat) :
    ownWindow (run P sign) (k + 1) = none := by
  simp [ownWindow, sendPositions_kexinit_run]

/-- No KEXINIT in the run announces a guessed packet, so no packet is
discarded as a wrong guess. -/
theorem wrongGuessAt_run (P : Prims) (sign : Bytes → Bytes) (j : Nat) :
    wrongGuessAt .client (run P sign) j = false := by
  unfold wrongGuessAt
  rw [List.any_eq_false]
  intro k _
  rcases k with _ | k
  · rw [peerWindow_run, show peerKexinit (run P sign) 0 = some (0, (kiS P)) from rfl, kexPair_run]
    simp [kiS]
  · rw [peerWindow_succ]; simp

theorem recvEvents_run (P : Prims) (sign : Bytes → Bytes) :
    ((indexed (run P sign)).filterMap (fun (i, e) => match e with
      | .recv s m _ => some (i, s, m)
      | _ => none)) =
    [(1, 0, .kexinit (kiS P)), (3, 1, .kexdhReply kS fS (sigOf P sign)), (5, 2, .newkeys),
     (7, 3, .serviceAccept serviceUserauth), (9, 4, .userauthSuccess),
     (11, 5, .channelOpenConfirmation 0 7 win maxPkt []), (13, 6, .channelData 0 hello),
     (15, 7, .channelClose 0)] := rfl

theorem sigOf_length (P : Prims) (sign : Bytes → Bytes) (hs : ∀ d, (sign d).length = 64) :
    (sigOf P sign).length = 83 := by
  simp [sigOf, encSignature, WireProps.encStr_length, hs, hkName, nm]

theorem recvMatches_ok (P : Prims) (sign : Bytes → Bytes) (hs : ∀ d, (sign d).length = 64)
    (hc : (P.randomCookie 1 0).length = 16) :
    RecvMatches (conn P sign) := by
  unfold RecvMatches
  refine ⟨?_, Or.inl rfl⟩
  intro k i sq m hk
  simp only [conn] at hk ⊢
  replace hk : ([(1, 0, .kexinit (kiS P)), (3, 1, .kexdhReply kS fS (sigOf P sign)), (5, 2, .newkeys),
     (7, 3, .serviceAccept serviceUserauth), (9, 4, .userauthSuccess),
     (11, 5, .channelOpenConfirmation 0 7 win maxPkt []), (13, 6, .channelData 0 hello),
     (15, 7, .channelClose 0)] : List (Nat × Nat × Msg))[k]? = some (i, sq, m) := hk
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k <;> simp only [List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq, List.getElem?_nil, reduceCtorEq] at hk
  all_goals obtain ⟨rfl, rfl, rfl⟩ := hk
  all_goals refine ⟨rfl, _, rfl, ?_⟩
  all_goals simp only [wrongGuessAt_run, Bool.false_eq_true, ↓reduceIte]
  · exact WireProps.decode_encode _ _ (kiS_valid P hc) trivial (small_length _ (kexinitS_length P hc))
  · exact WireProps.decode_encode _ _ trivial rfl (small_length _ (reply_length P sign hs))
  all_goals first
    | exact WireProps.decode_encode _ _ trivial trivial (by decide)
    | exact WireProps.decode_encode _ _ (by show validAlgName _ = true; decide) trivial (by decide)

/-! ## The server's signature, and how the client accepts the reply -/

/-- What the witness needs of the primitives: 16-byte cookie draws for the
client's connection (randomness 0) and the server's (randomness 1), the DH
exponent draws 0 (x = 2 for the client, y = 1 for the server), signatures of
64 octets, and an Ed25519 signature on this session's exchange hash that
verifies under the server's key `pk` with either group equation of RFC 8032
§5.1.7 (as `SignatureSendOk` asks of the signer). -/
structure PrimsOk (P : Prims) (sign : Bytes → Bytes) : Prop where
  cookie : (P.randomCookie 0 0).length = 16
  draw : P.randomBelow 0 0 0 (group14Sha256.q - 2) = 0
  cookieS : (P.randomCookie 1 0).length = 16
  drawS : P.randomBelow 1 0 0 (group14Sha256.q - 1) = 0
  sigLen : ∀ d, (sign d).length = 64
  verify : ∀ cofactored, CryptoSpec.ed25519Verify cofactored (toWire pk) (toWire (exHash P))
    (toWire (sign (exHash P))) = true

theorem decodeSignature_enc (f b : Bytes) (hf : f.length < 2 ^ 32) (hb : b.length < 2 ^ 32) :
    decodeSignature (encSignature ⟨f, b⟩) = .ok ⟨f, b⟩ := by
  simp only [decodeSignature, encSignature, StateT.run', bind, StateT.bind, WireProps.pStr_enc _ _ hf,
    WireProps.pStr_enc' _ hb, Except.bind, WireProps.pEnd_ok, pure, StateT.pure, Except.pure,
    Functor.map, Except.map]

theorem decodeHostKey_kS : decodeHostKey kS = .ok (some (.ed25519 pk)) := by decide

/-- The server's signature on H verifies whichever group equation the
verifier checks (`SignatureSendOk`). -/
theorem signature_sendOk (P : Prims) (sign : Bytes → Bytes) (h : PrimsOk P sign) :
    SignatureSendOk P hkName kS (sigOf P sign) (exHash P) := by
  intro c25519 c448
  unfold SignatureVerifies
  rw [WireProps.ite_neg' (by decide), WireProps.ite_neg' (by decide), WireProps.ite_neg' (by decide),
    WireProps.ite_neg' (by decide), WireProps.ite_neg' (by decide), WireProps.ite_pos' (c := hkName = nm "ssh-ed25519") rfl]
  refine ⟨pk, ⟨hkName, sign (exHash P)⟩, decodeHostKey_kS, rfl, ?_, rfl, h.sigLen _, h.verify c25519⟩
  exact decodeSignature_enc _ _ (by decide) (by rw [h.sigLen]; decide)

theorem signature_verifies (P : Prims) (sign : Bytes → Bytes) (h : PrimsOk P sign) :
    SignatureVerifies P hkName kS (sigOf P sign) (exHash P) :=
  signature_sendOk P sign h P.ed25519Cofactored P.ed448Cofactored

theorem clientAccepts_reply (P : Prims) (sign : Bytes → Bytes) (h : PrimsOk P sign) :
    ClientAcceptsAt P (conn P sign) 3 kS fS (sigOf P sign) := by
  refine ⟨0, kiC P, (kiS P), neg, group14Sha256, 2, encodeMsg (.kexinit (kiC P)), encodeMsg (.kexinit (kiS P)),
    2, eC, rfl, rfl, rfl, rfl, rfl, rfl, ?_, by decide, ?_⟩
  · show (2, eC) ∈ [(2, eC)]
    simp
  refine ⟨by decide, by simp [conn], ?_⟩
  exact signature_verifies P sign h

/-! ## How the client handles what it receives -/

theorem noStrictViolation (P : Prims) (sign : Bytes → Bytes) (i : Nat) (m : Msg) :
    ¬ StrictViolation .client (run P sign) i m := by
  intro h; have := h.1; rw [strict_off] at this; cases this

/-- A message that is not IGNORE, not unrecognized and not a key exchange
method message may be processed by the client. -/
theorem plain_processable (P : Prims) (sign : Bytes → Bytes) (i : Nat) (m : Msg)
    (h1 : ∀ d, m ≠ .ignore d) (h2 : isUnrec m = false)
    (h3 : ∀ e, m ≠ .kexdhInit e) (h4 : ∀ a b c, m ≠ .kexdhReply a b c)
    (h5 : ∀ q, m ≠ .kexEcdhInit q) (h6 : ∀ a b c, m ≠ .kexEcdhReply a b c)
    (h7 : ∀ e, m ≠ .kexGexInit e) (h8 : ∀ a b c, m ≠ .kexGexReply a b c) :
    ¬ MustNotProcess P (conn P sign) i m := by
  rintro (⟨d, hd⟩ | ⟨hu, -⟩ | hw | hd | he | hg | ⟨-, a, b, c, hm, -⟩ | ⟨-, a, b, c, hm, -⟩ |
    ⟨-, a, b, c, hm, -⟩ | ⟨hs, -⟩)
  · exact h1 d hd
  · rw [h2] at hu; cases hu
  · simp [conn, wrongGuessAt_run] at hw
  · cases m <;> simp_all [DhValueBad]
  · cases m <;> simp_all [EcdhValueBad]
  · cases m <;> simp_all [GexValueBad]
  · exact h8 a b c hm
  · exact h4 a b c hm
  · exact h6 a b c hm
  · cases hs

theorem handling_ok (P : Prims) (sign : Bytes → Bytes) (h : PrimsOk P sign) :
    HandlingOk P (conn P sign) := by
  intro i s m hh hi
  refine ⟨fun hv => absurd hv (noStrictViolation P sign i m), ?_⟩
  obtain ⟨hl, he⟩ := run_get P sign i _ hi
  idx_cases i <;> simp only [run, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
    Ev.recv.injEq, reduceCtorEq] at he
  all_goals first | omega | obtain ⟨rfl, rfl, rfl⟩ := he
  all_goals dsimp only
  -- the KEXDH_REPLY: its f is in range and the client accepts it
  case succ.succ.succ.zero =>
    rintro (⟨d, hd⟩ | ⟨hu, -⟩ | hw | hd | he | hg | ⟨-, a, b, c, hm, -⟩ | ⟨-, a, b, c, hm, hna⟩ |
      ⟨-, a, b, c, hm, -⟩ | ⟨hs, -⟩)
    · cases hd
    · cases hu
    · simp [conn, wrongGuessAt_run] at hw
    · obtain ⟨G, hG, hbad⟩ := hd
      have : recvGroupAt (conn P sign).side (conn P sign).trace (0 + 1 + 1 + 1) = some group14Sha256 := rfl
      rw [this] at hG; cases hG
      revert hbad; decide
    · exact he.elim
    · exact hg.elim
    · cases hm
    · cases hm
      exact hna (clientAccepts_reply P sign h)
    · cases hm
    · cases hs
  all_goals (apply plain_processable <;> first | rfl | (intros; simp))

/-! ## The key exchange rules -/

theorem kexPair_succ (P : Prims) (sign : Bytes → Bytes) (k : Nat) :
    kexPairMsgs .client (run P sign) (k + 1) = none := by
  have : ownKexinit (run P sign) (k + 1) = none := by
    simp [ownKexinit, show (sentMsgs (run P sign)).filterMap kexinitOf = [kiC P] from rfl]
  simp [kexPairMsgs, this]

/-- The only exchange is exchange 0, and it negotiated `neg`. -/
theorem kexPair_eq (P : Prims) (sign : Bytes → Bytes) (k : Nat) (kc ks : KexInit)
    (h : kexPairMsgs .client (run P sign) k = some (kc, ks)) : k = 0 ∧ kc = kiC P ∧ ks = (kiS P) := by
  rcases k with _ | k
  · rw [kexPair_run] at h; cases h; exact ⟨rfl, rfl, rfl⟩
  · rw [kexPair_succ] at h; cases h

theorem ownGuess_ok (P : Prims) (sign : Bytes → Bytes) (k : Nat) : OwnGuessOk .client (run P sign) k := by
  intro w ko hw hko
  rcases k with _ | k
  · rw [ownWindow_run] at hw; cases hw
    have : ko = kiC P := by
      have h2 : ownKexinit (run P sign) 0 = some (kiC P) := rfl
      rw [h2] at hko; cases hko; rfl
    subst this
    simp only [kiC, Bool.false_eq_true, ↓reduceIte]
    intro j m h1 h2 hj hk
    refine ⟨1, by rw [peerWindow_run]; rfl, ?_⟩
    obtain ⟨hl, he⟩ := run_get P sign j _ hj
    have : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with rfl | rfl | rfl
    · simp [run] at he
    · decide
    · simp [run] at he
  · rw [ownWindow_succ] at hw; cases hw

theorem peerGuess_ok (P : Prims) (sign : Bytes → Bytes) (k : Nat) : PeerGuessOk .client (run P sign) k := by
  intro w sq kp cs i m h hw hk hc hf
  rcases k with _ | k
  · have h2 : peerKexinit (run P sign) 0 = some (0, (kiS P)) := rfl
    rw [h2] at hk; cases hk; cases hf
  · rw [peerWindow_succ] at hw; cases hw

theorem negFail_ok (P : Prims) (sign : Bytes → Bytes) (k : Nat) : NegotiationFailOk .client (run P sign) k := by
  intro p f _ hn
  rcases k with _ | k
  · rw [negAt_run] at hn; cases hn
  · simp [negAt, kexPair_succ] at hn

theorem ecdh_ok (P : Prims) (sign : Bytes → Bytes) (k : Nat) : EcdhExchangeOk P (conn P sign) k := by
  intro kc ks n C hk hn hC
  obtain ⟨rfl, rfl, rfl⟩ := kexPair_eq P sign k kc ks hk
  rw [negotiate_ok] at hn; cases hn; cases hC

theorem gex_ok (P : Prims) (sign : Bytes → Bytes) (k : Nat) : GexExchangeOk P (conn P sign) k := by
  intro kc ks n hash hk hn hh
  obtain ⟨rfl, rfl, rfl⟩ := kexPair_eq P sign k kc ks hk
  rw [negotiate_ok] at hn; cases hn; cases hh

theorem processedReplies_run (P : Prims) (sign : Bytes → Bytes) :
    processedRepliesIn (run P sign) (1, 5) = [(3, kS, fS, sigOf P sign)] := rfl

theorem effectiveInits_run (P : Prims) (sign : Bytes → Bytes) :
    effectiveInits .client (run P sign) 0 = [(2, eC)] := rfl

theorem dh_ok (P : Prims) (sign : Bytes → Bytes) (h : PrimsOk P sign) (k : Nat) :
    DhExchangeOk P (conn P sign) k := by
  intro kc ks n G hk hn hG
  obtain ⟨rfl, rfl, rfl⟩ := kexPair_eq P sign k kc ks hk
  rw [negotiate_ok] at hn; cases hn
  cases hG
  refine ⟨2, encodeMsg (.kexinit (kiC P)), encodeMsg (.kexinit (kiS P)), (0, 4), (1, 5), rfl, rfl, rfl, rfl, ?_⟩
  simp only [conn]
  rw [effectiveInits_run, processedReplies_run]
  refine ⟨by decide, ?_, by simp, ?_, ?_⟩
  · intro j e hje
    simp only [List.mem_singleton, Prod.mk.injEq] at hje
    obtain ⟨rfl, rfl⟩ := hje
    exact ⟨⟨by decide, by decide, by decide, by decide⟩, Or.inl (by decide)⟩
  · intro i a b c hm
    simp only [List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
    exact clientAccepts_reply P sign h
  · intro j hj
    have : (sendPositions (run P sign) isNewkeysMsg)[0]? = some 4 := rfl
    rw [this] at hj; cases hj
    exact ⟨(3, kS, fS, sigOf P sign), by simp, by simp⟩

theorem randomness_ok (P : Prims) (sign : Bytes → Bytes) (h : PrimsOk P sign) :
    RandomnessOk P (conn P sign) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k ki hk
    rcases k with _ | k
    · have : ownKexinit (conn P sign).trace 0 = some (kiC P) := rfl
      rw [this] at hk; cases hk; rfl
    · have : ownKexinit (conn P sign).trace (k + 1) = none := by
        simp [conn, ownKexinit, show (sentMsgs (run P sign)).filterMap kexinitOf = [kiC P] from rfl]
      rw [this] at hk; cases hk
  · intro k n G hn hG
    rcases k with _ | k
    · have : negAt (conn P sign).side (conn P sign).trace 0 = some (.ok neg) := rfl
      rw [this] at hn; cases hn; cases hG
      left
      show some 2 = some (2 + P.randomBelow 0 0 0 (group14Sha256.q - 2))
      rw [h.draw]
    · simp [conn, negAt, kexPair_succ] at hn
  · intro k ki w j m G hk _ hf
    rcases k with _ | k
    · have : ownKexinit (conn P sign).trace 0 = some (kiC P) := rfl
      rw [this] at hk; cases hk; cases hf
    · have : ownKexinit (conn P sign).trace (k + 1) = none := by
        simp [conn, ownKexinit, show (sentMsgs (run P sign)).filterMap kexinitOf = [kiC P] from rfl]
      rw [this] at hk; cases hk
  · intro k n C hn hC
    rcases k with _ | k
    · have : negAt (conn P sign).side (conn P sign).trace 0 = some (.ok neg) := rfl
      rw [this] at hn; cases hn; cases hC
    · simp [conn, negAt, kexPair_succ] at hn
  · intro k ki w j m C hk _ hf
    rcases k with _ | k
    · have : ownKexinit (conn P sign).trace 0 = some (kiC P) := rfl
      rw [this] at hk; cases hk; cases hf
    · have : ownKexinit (conn P sign).trace (k + 1) = none := by
        simp [conn, ownKexinit, show (sentMsgs (run P sign)).filterMap kexinitOf = [kiC P] from rfl]
      rw [this] at hk; cases hk
  · intro k n hash w p g hn hh
    rcases k with _ | k
    · have : negAt (conn P sign).side (conn P sign).trace 0 = some (.ok neg) := rfl
      rw [this] at hn; cases hn; cases hh
    · simp [conn, negAt, kexPair_succ] at hn

theorem newkeysReady_ok (P : Prims) (sign : Bytes → Bytes) : NewkeysReady P (conn P sign) := by
  intro j hj
  obtain ⟨hl, he⟩ := run_get P sign j _ hj
  idx_cases j <;> simp only [run, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
    Ev.send.injEq, reduceCtorEq] at he
  all_goals try omega
  exact ⟨neg, rfl, fun _ => ⟨kexOut P, rfl⟩⟩

theorem kexOrder_ok (P : Prims) (sign : Bytes → Bytes) : KexOrderOk (run P sign) := by
  intro k w i s m h hw h1 _ _ _
  rcases k with _ | k
  · rw [peerWindow_run] at hw; cases hw
    exact ⟨0, 4, ownWindow_run P sign, by simp at h1; omega⟩
  · rw [peerWindow_succ] at hw; cases hw

theorem unimplemented_ok (P : Prims) (sign : Bytes → Bytes) : UnimplementedTraceOk .client (run P sign) := by
  intro n hn
  have : unimplementedSent (sentMsgs ((run P sign).take n)) = [] := by
    have hl : n ≤ 17 := hn
    have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨
        n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl <;> rfl
  rw [this]
  exact List.nil_prefix

theorem serviceUse_ok (P : Prims) (sign : Bytes → Bytes) : ServiceUseTraceOk .client (run P sign) := by
  intro i m h
  obtain ⟨hl, he⟩ := run_get P sign i _ h
  idx_cases i <;> simp only [run, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
    Ev.send.injEq, reduceCtorEq] at he
  all_goals first | omega | subst he
  all_goals refine ⟨fun hr => ?_, fun hr => ?_⟩
  all_goals first
    | (simp [msgNum, encodeMsg] at hr; done)
    | (simp [sentMsgs, run])

theorem clientAuth_ok (P : Prims) (sign : Bytes → Bytes) : ClientAuthTraceOk (fun _ => false) (run P sign) := by
  intro k i j _ hj
  have : authRequestSendPositions (run P sign) = [8] := rfl
  rw [this] at hj
  simp at hj

theorem clientAuthSig_ok (P : Prims) (sign : Bytes → Bytes) (sid : Bytes) :
    ClientAuthSigOk P sid (run P sign) := by
  intro m hm
  rw [sentMsgs_run] at hm
  simp only [sentList, List.mem_cons, List.mem_nil_iff, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial

/-! ## The channel -/

/-- The session channel: the client's number 0, the server's 7, confirmed at
position 11. -/
def chanW : ChanInfo := ⟨0, 7, 11, win, maxPkt, win, maxPkt⟩

theorem channelAt_run (P : Prims) (sign : Bytes → Bytes) : ChannelAt (run P sign) chanW :=
  Or.inl ⟨10, .session, 5, .processed, [], by decide, rfl, by
    intro i' w' m' ty' h1 h2; simp only [chanW] at h2; omega, rfl, rfl⟩

theorem run_recv_confirm (P : Prims) (sign : Bytes → Bytes) (b sq : Nat) (c pc w mp : UInt32) (d : Bytes)
    (h : Handling) (hb : (run P sign)[b]? = some (Ev.recv sq (.channelOpenConfirmation c pc w mp d) h)) :
    b = 11 ∧ c = 0 ∧ pc = 7 ∧ w = win ∧ mp = maxPkt := by
  obtain ⟨hl, he⟩ := run_get P sign _ _ hb
  idx_cases b <;> simp [run] at he
  exact ⟨rfl, by simp_all, by simp_all, by simp_all, by simp_all⟩

theorem run_send_open (P : Prims) (sign : Bytes → Bytes) (i : Nat) (c w mp : UInt32) (ty : ChanType)
    (hi : (run P sign)[i]? = some (Ev.send (.channelOpen c w mp ty))) :
    i = 10 ∧ c = 0 ∧ w = win ∧ mp = maxPkt ∧ ty = .session := by
  obtain ⟨hl, he⟩ := run_get P sign _ _ hi
  idx_cases i <;> simp [run] at he
  exact ⟨rfl, by simp_all, by simp_all, by simp_all, by simp_all⟩

theorem run_no_send_confirm (P : Prims) (sign : Bytes → Bytes) (b : Nat) (r c w mp : UInt32) (d : Bytes)
    (hb : (run P sign)[b]? = some (Ev.send (.channelOpenConfirmation r c w mp d))) : False := by
  obtain ⟨hl, he⟩ := run_get P sign _ _ hb
  idx_cases b <;> simp [run] at he

theorem channelAt_eq (P : Prims) (sign : Bytes → Bytes) (ci : ChanInfo) (h : ChannelAt (run P sign) ci) :
    ci = chanW := by
  rcases h with ⟨i, ty, s, hh, d, hib, hi, -, hb, -⟩ | ⟨i, ty, s, hh, d, hib, -, -, -, hb⟩
  · obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ := run_recv_confirm P sign _ _ _ _ _ _ _ _ hb
    obtain ⟨-, -, hi3, hi4, -⟩ := run_send_open P sign _ _ _ _ _ hi
    obtain ⟨c, pc, b, sw, pm, ow, om⟩ := ci
    simp only at hb1 hb2 hb3 hb4 hb5 hi3 hi4
    subst hb1 hb2 hb3 hb4 hb5 hi3 hi4
    rfl
  · exact (run_no_send_confirm P sign _ _ _ _ _ _ hb).elim

theorem chanLife_run (P : Prims) (sign : Bytes → Bytes) :
    chanLife (run P sign) 0 7 11 =
      [.send (.channelData 7 hello), .recv 6 (.channelData 0 hello) .processed, .send (.channelClose 7),
       .recv 7 (.channelClose 0) .processed] := rfl

theorem lifeEnd_run (P : Prims) (sign : Bytes → Bytes) : lifeEnd (run P sign) chanW = 16 := rfl

theorem chanOpenAt_iff (P : Prims) (sign : Bytes → Bytes) (ci : ChanInfo) (j : Nat) :
    ChanOpenAt (run P sign) ci j ↔ ci = chanW ∧ 11 < j ∧ j < 16 := by
  constructor
  · rintro ⟨hc, h1, h2⟩
    have := channelAt_eq P sign ci hc
    subst this
    rw [lifeEnd_run] at h2
    exact ⟨rfl, h1, h2⟩
  · rintro ⟨rfl, h1, h2⟩
    exact ⟨channelAt_run P sign, h1, by rw [lifeEnd_run]; exact h2⟩

theorem mem_untilClosed (c pc : UInt32) (a b : Bool) (l : List Ev) (e : Ev)
    (h : e ∈ untilClosed c pc a b l) : e ∈ l := by
  induction l generalizing a b with
  | nil => simp [untilClosed] at h
  | cons x xs ih =>
    have key : ∀ (cond : Bool) (y : List Ev), e ∈ (if cond = true then [x] else x :: y) → e = x ∨ e ∈ y := by
      intro cond y hm; cases cond <;> simp_all
    simp only [untilClosed] at h
    rcases key _ _ h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih _ _ h)

/-- Every message the client sends is one of `sentList`. -/
theorem sent_sub (P : Prims) (sign : Bytes → Bytes) (es : List Ev) (h : ∀ e ∈ es, e ∈ run P sign) :
    ∀ m ∈ sentMsgs es, m ∈ sentList P := by
  intro m hm
  simp only [sentMsgs, List.mem_filterMap] at hm
  obtain ⟨e, he, hem⟩ := hm
  have := h e he
  split at hem
  · cases hem
    rename_i m' 
    rw [← sentMsgs_run P sign]
    simp only [sentMsgs, List.mem_filterMap]
    exact ⟨_, this, rfl⟩
  · cases hem

theorem mem_take_run (P : Prims) (sign : Bytes → Bytes) (n : Nat) : ∀ e ∈ (run P sign).take n, e ∈ run P sign :=
  fun _ h => List.mem_of_mem_take h

theorem mem_chanLife (P : Prims) (sign : Bytes → Bytes) (n : Nat) (c pc : UInt32) (b : Nat) :
    ∀ e ∈ chanLife ((run P sign).take n) c pc b, e ∈ run P sign := by
  intro e h
  exact List.mem_of_mem_take (List.mem_of_mem_drop (mem_untilClosed _ _ _ _ _ _ h))

theorem chanRepliesIn_nil (P : Prims) (sign : Bytes → Bytes) (es : List Ev) (h : ∀ e ∈ es, e ∈ run P sign)
    (pc : UInt32) : chanRepliesIn es pc = [] := by
  unfold chanRepliesIn
  rw [List.filter_eq_nil_iff]
  intro m hm
  have := sent_sub P sign es h m hm
  simp only [sentList, List.mem_cons, List.mem_nil_iff, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem globalReplies_nil (P : Prims) (sign : Bytes → Bytes) (es : List Ev) (h : ∀ e ∈ es, e ∈ run P sign) :
    globalReplies (sentMsgs es) = [] := by
  unfold globalReplies
  rw [List.filter_eq_nil_iff]
  intro m hm
  have := sent_sub P sign es h m hm
  simp only [sentList, List.mem_cons, List.mem_nil_iff, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem globalReplies_ok (P : Prims) (sign : Bytes → Bytes) :
    GlobalRepliesTraceOk (fun _ => false) (run P sign) := by
  intro n _
  rw [GlobalRepliesOk, globalReplies_nil P sign _ (mem_take_run P sign n)]
  exact ⟨Nat.zero_le _, fun i r m _ hm => by simp at hm⟩

theorem chanReplies_ok (P : Prims) (sign : Bytes → Bytes) :
    ChanRepliesTraceOk (fun _ => false) (run P sign) := by
  intro ci _ n _ _
  rw [ChanRepliesOk, chanRepliesIn_nil P sign _ (mem_chanLife P sign n _ _ _)]
  exact ⟨Nat.zero_le _, fun i q m _ hm => by simp [chanReplies] at hm⟩

theorem openReplies_ok (P : Prims) (sign : Bytes → Bytes) :
    OpenRepliesTraceOk (fun _ => false) (run P sign) := by
  intro j m r h ho _
  obtain ⟨hl, he⟩ := run_get P sign j _ h
  idx_cases j <;> simp only [run, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
    Ev.send.injEq, reduceCtorEq] at he
  all_goals first | omega | (subst he; simp [isOpenReply] at ho)

theorem chanSend_ok (P : Prims) (sign : Bytes → Bytes) : ChanSendOk (run P sign) := by
  intro j m r h hr ho
  obtain ⟨hl, he⟩ := run_get P sign j _ h
  idx_cases j <;> simp only [run, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
    Ev.send.injEq, reduceCtorEq] at he
  all_goals first | omega | subst he
  all_goals try (simp [chanRecipient] at hr; done)
  · simp only [chanRecipient, Option.some.injEq] at hr; subst hr
    refine ⟨chanW, (chanOpenAt_iff P sign _ _).mpr ⟨rfl, by decide, by decide⟩, rfl, fun _ => ?_, ?_⟩
    · refine ⟨by simp [sendWindowAt, lifeBefore, run, chanW, win, dataLen, hello, nm], by decide, ?_⟩
      intro e he; simp [lifeBefore, run, chanW] at he
    · intro k hk; cases hk
  · simp only [chanRecipient, Option.some.injEq] at hr; subst hr
    refine ⟨chanW, (chanOpenAt_iff P sign _ _).mpr ⟨rfl, by decide, by decide⟩, rfl, fun hd => ?_, ?_⟩
    · simp [isDataMsg] at hd
    · intro k hk; cases hk

theorem chanNumber_ok (P : Prims) (sign : Bytes → Bytes) : ChanNumberOk (run P sign) := by
  intro j m c h hc
  obtain ⟨hl, he⟩ := run_get P sign j _ h
  idx_cases j <;> simp only [run, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
    Ev.send.injEq, reduceCtorEq] at he
  all_goals first | omega | subst he
  all_goals try (simp [localNumberOf] at hc; done)
  refine ⟨fun ci hci => ?_, ?_⟩
  · have := (chanOpenAt_iff P sign _ _).mp hci; omega
  · rintro ⟨i, w, mp, ty, hi, hie, -⟩
    obtain ⟨hl2, he2⟩ := run_get P sign i _ hie
    idx_cases i <;> simp only [run, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
      Ev.send.injEq, reduceCtorEq] at he2
    all_goals omega

/-! ## Maximum packet sizes, outcomes and the rest -/

/-- RFC 4254 §5.2: under an epoch with no cipher, MAC or compression, a
channel maximum of `mp` with 13 + mp within the payload limit is carried by
packets within the total limit. -/
theorem maxPacketAdvert_none (P : Prims) (s : EpochState) (hs : s.framing P = noneFraming)
    (hz : s.comp = .none) (mp : Nat) (hmp : 13 + mp ≤ 32768) :
    MaxPacketAdvertOk P defaultPeerLimits s mp := by
  refine ⟨hmp, ?_⟩
  intro inputs outputs _ recipient code data hd m hm
  have hlen : (encodeMsg m).length ≤ 13 + mp := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl <;>
      simp [encodeMsg, WireProps.encU32_length, WireProps.encStr_length] <;> omega
  refine ⟨encodeMsg m, packetOf (encodeMsg m), [], by rw [hz]; rfl, ?_⟩
  rw [hs]
  exact sendPacket_packetOf _ _ _ (by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl <;> simp [encodeMsg]) (by simp [defaultPeerLimits]; omega)
    (by simp [defaultPeerLimits])

theorem recvNewkeys_take (P : Prims) (sign : Bytes → Bytes) (j : Nat) (hj : 6 ≤ j) :
    (recvPositions ((conn P sign).trace.take j) isNewkeysMsg).length = 1 := by
  have : j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨
      j = 16 ∨ 17 ≤ j := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
  all_goals try rfl
  rw [List.take_of_length_le (by simp [conn, run]; omega)]
  rfl

theorem maxPacket_ok (P : Prims) (sign : Bytes → Bytes) :
    MaxPacketAdvertTraceOk P [kexOut P] defaultPeerLimits (conn P sign) := by
  have hadv : MaxPacketAdvertOk P defaultPeerLimits epoch1 maxPkt.toNat :=
    maxPacketAdvert_none P epoch1 (epoch1_framing P) rfl _ (by decide)
  constructor
  · intro j m mp h ha
    obtain ⟨hl, he⟩ := run_get P sign j _ h
    idx_cases j <;> simp only [run, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
      Ev.send.injEq, reduceCtorEq] at he
    all_goals first | omega | subst he
    all_goals try (simp [advertisedMax] at ha; done)
    simp only [advertisedMax, Option.some.injEq] at ha
    subst ha
    refine ⟨epoch1, ?_, hadv⟩
    dsimp only
    rw [recvNewkeys_take P sign 10 (by decide)]
    exact epochAt_one P _
  · intro ci hc j s hb _ _ hs
    have := channelAt_eq P sign ci hc
    subst this
    dsimp only at hs
    rw [recvNewkeys_take P sign j (by simp [chanW] at hb; omega), epochAt_one] at hs
    cases hs
    exact hadv

theorem channelOutcomes_ok (P : Prims) (sign : Bytes → Bytes) :
    ChannelOutcomesOk (fun _ => false) (fun _ => false) (run P sign) [] :=
  ⟨rfl, fun i ok h => by simp at h⟩

theorem programOutcomes_ok (P : Prims) (sign : Bytes → Bytes) : ProgramOutcomesOk (run P sign) [] := by
  intro ci _; simp

theorem terminal_ok (P : Prims) (sign : Bytes → Bytes) :
    TerminalTraceOk (run P sign) [] (fun _ _ => (none, none)) := by
  intro ci _ i _ _
  split <;> simp

theorem globalOutcomes_ok (P : Prims) (sign : Bytes → Bytes) :
    GlobalOutcomesOk (fun _ => false) (fun _ _ _ => false) (run P sign) [] :=
  ⟨rfl, fun o h => by simp at h⟩

theorem forwardSend_ok (P : Prims) (sign : Bytes → Bytes) : ForwardSendOk (fun _ => []) (run P sign) [] := by
  intro j c w mp a p oa op h
  obtain ⟨-, -, -, -, hty⟩ := run_send_open P sign _ _ _ _ _ h
  cases hty

theorem x11Send_ok (P : Prims) (sign : Bytes → Bytes) : X11SendOk (run P sign) [] [] :=
  ⟨rfl, fun j i h => by simp at h⟩

/-- Under strict KEX off, packets have distinct sequence numbers while fewer
than 2^32 have been sent. -/
theorem seqNoWrap_small (payloads : List Bytes) (h : payloads.length ≤ 2 ^ 32) :
    SeqNoWrapOk .off [] payloads := by
  intro i j hij hj _
  simp only [seqAt, seqNo]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem discarded_nil (P : Prims) (sign : Bytes → Bytes) : (conn P sign).discardedPackets = [] := by
  unfold Conn.discardedPackets
  rw [List.filterMap_eq_nil_iff]
  rintro ⟨i, e⟩ _
  simp only [conn, wrongGuessAt_run]
  split <;> simp

theorem identC_valid : identC.SendValid := by
  refine ⟨rfl, by decide, ?_, by decide⟩
  intro c h; cases h
theorem identS_valid : identS.SendValid := by
  refine ⟨rfl, by decide, ?_, by decide⟩
  intro c h; cases h

theorem recvStopped_run (P : Prims) (sign : Bytes → Bytes) : RecvStopped (conn P sign) :=
  Or.inl ⟨16, rfl⟩

/-! ## The whole connection -/

/-- The client's environment: the primitives, the mandatory capabilities and
those it advertises, the default limits, strict reading of identification
lines. -/
def envC (P : Prims) (A : AuthPolicy) : Env where
  P := P
  auth := A
  capabilities := ⟨fun _ => true, fun _ => true, fun _ => true, fun _ => true, fun _ => true, fun _ => true⟩
  ownLimits := defaultPeerLimits
  peerIndicated := none
  identMode := .strict
  services := fun _ _ => false
  globalSupported := fun _ => false
  chanSupported := fun _ => false
  knownChanType := fun _ => false
  multiStep := fun _ => false

/-- The bytes the client sent and read: its identification line and its
packets, the server's identification line and its packets. -/
def sentBytes (P : Prims) : Bytes := identLine identC ++ sendWire P
def readBytes (P : Prims) (sign : Bytes → Bytes) : Bytes := identLine identS ++ recvWire P sign

/-- The whole session meets `ConnOk`. -/
theorem client_connOk (P : Prims) (sign : Bytes → Bytes) (A : AuthPolicy) (h : PrimsOk P sign) :
    ConnOk (envC P A) (conn P sign) (sentBytes P) (readBytes P sign) := by
  unfold ConnOk
  dsimp only
  have hk : (conn P sign).kexOutputs (envC P A).P = [kexOut P] := kexOutputs_run P sign
  rw [hk]
  refine ⟨identLine identC, sendWire P, recvWire P sign, rfl, ⟨identC_valid, rfl⟩, ?_, ?_, ⟨by simp [envC, defaultPeerLimits], by simp [envC, defaultPeerLimits]⟩,
    recvMatches_ok P sign h.sigLen h.cookieS, capabilities_ok P sign, maySend_ok P sign h.cookie,
    authKeyBlobs_ok P sign, kexWindow_ok P sign, beforeFirstKex_ok P sign, disconnect_ok P sign,
    handling_ok P sign h, unimplemented_ok P sign, kexOrder_ok P sign,
    fun k => ⟨ownGuess_ok P sign k, peerGuess_ok P sign k, negFail_ok P sign k, dh_ok P sign h k,
      ecdh_ok P sign k, gex_ok P sign k⟩,
    randomness_ok P sign h, newkeysReady_ok P sign, (fun hs => by cases hs), ?_, ?_,
    Or.inl (recvStopped_run P sign), serviceUse_ok P sign, (fun hs => by cases hs),
    fun _ => ⟨clientAuth_ok P sign, clientAuthSig_ok P sign _⟩,
    globalReplies_ok P sign, chanReplies_ok P sign, openReplies_ok P sign, chanSend_ok P sign,
    chanNumber_ok P sign, maxPacket_ok P sign, channelOutcomes_ok P sign, programOutcomes_ok P sign,
    terminal_ok P sign, globalOutcomes_ok P sign, forwardSend_ok P sign, x11Send_ok P sign,
    seqNoWrap_small _ (by simp [conn, sentMsgs_run, sentList]), ?_, strictSend_ok P sign, extInfoSend_ok P sign,
    indicator_ok P sign, (fun hs => by cases hs)⟩
  · show PeerIdentOk .client .strict (identLine identS ++ recvWire P sign) identS (recvWire P sign)
    simp only [PeerIdentOk, WireProps.recvServerIdent_identLine _ _ _ identS_valid]
    simp
  · intro hw
    simp [recvWire, recvPayloads, recvList, packetOf, unencryptedPacket] at hw
  · exact sendDirection_ok P h.cookie
  · rw [discarded_nil]
    exact ⟨recvWire P sign, [], by simp, recvDirection_wire P sign h.sigLen h.cookieS⟩
  · rw [discarded_nil]
    exact seqNoWrap_small _ (by simp [conn, recvList])

/-! ## The party that runs the session -/

/-- The client before the other messages of RFC 4253 §11: its traces are the
prefixes of the session, and it waits for input exactly where the next event
of the session is a message it receives. -/
def clientBase (P : Prims) (sign : Bytes → Bytes) : Party where
  traces := (· <+: run P sign)
  blocks := fun t => ∃ n s m h, t = (run P sign).take n ∧ (run P sign)[n]? = some (Ev.recv s m h)

theorem prefix_take (t l : Trace) (h : t <+: l) : t = l.take t.length :=
  List.prefix_iff_eq_take.mp h

theorem run_take_succ (P : Prims) (sign : Bytes → Bytes) (n : Nat) (e : Ev)
    (h : (run P sign)[n]? = some e) : (run P sign).take n ++ [e] = (run P sign).take (n + 1) := by
  have hl : n < (run P sign).length := by
    rcases Nat.lt_or_ge n (run P sign).length with h1 | h1
    · exact h1
    · rw [List.getElem?_eq_none h1] at h; cases h
  have he : (run P sign)[n] = e := by
    rw [List.getElem?_eq_getElem hl] at h; exact Option.some.inj h
  rw [← he, List.take_concat_get']

theorem clientBase_wf (P : Prims) (sign : Bytes → Bytes) : (clientBase P sign).Wf := by
  constructor
  · rintro t ⟨n, s, m, h, rfl, hn⟩
    refine ⟨List.take_prefix _ _, s, m, h, ?_⟩
    show _ <+: _
    rw [run_take_succ P sign n _ hn]
    exact List.take_prefix _ _
  · intro t ht hopen
    have heq := prefix_take t _ ht
    have hlen : t.length ≤ 17 := ht.length_le
    generalize hn : t.length = n at heq hlen
    subst heq
    rcases Nat.lt_or_ge n 17 with hl | hl
    · have hget : (run P sign)[n]? = some ((run P sign)[n]'hl) := List.getElem?_eq_getElem hl
      have hs := run_take_succ P sign n _ hget
      generalize (run P sign)[n]'hl = e at hget hs
      cases e with
      | send m => exact Or.inr (Or.inl ⟨m, by show _ <+: _; rw [hs]; exact List.take_prefix _ _⟩)
      | recv s m h => exact Or.inl ⟨n, s, m, h, rfl, hget⟩
      | closed => exact Or.inr (Or.inr (by show _ <+: _; rw [hs]; exact List.take_prefix _ _))
    · have : n = 17 := by omega
      subst this
      exfalso
      have := hopen Ev.closed (by simp [run])
      exact this

theorem clientBase_noRun (P : Prims) (sign : Bytes → Bytes) (r : Nat → Ev) : ¬ Run (clientBase P sign) r := by
  intro hr
  have := (hr 18).length_le
  simp [runPrefix, run] at this

/-- An obligation the client meets wherever it waits holds for it. -/
theorem clientBase_obliged (P : Prims) (sign : Bytes → Bytes) (o : Obligation)
    (h : ∀ n s m hh, (run P sign)[n]? = some (Ev.recv s m hh) → ∀ i, o.owed ((run P sign).take n) i →
      o.met ((run P sign).take n) i) :
    Obliged (clientBase P sign) o := by
  constructor
  · rintro t ⟨⟨n, s, m, hh, rfl, hn⟩, -⟩ i hi
    exact h n s m hh hn i hi
  · intro r hr; exact absurd hr (clientBase_noRun P sign r)

theorem take_get (P : Prims) (sign : Bytes → Bytes) (n i : Nat) (e : Ev)
    (h : ((run P sign).take n)[i]? = some e) : (run P sign)[i]? = some e := by
  rw [List.getElem?_take] at h
  split at h
  · exact h
  · cases h

/-- The positions where the client waits: before each message it receives. -/
theorem wait_positions (P : Prims) (sign : Bytes → Bytes) (n s : Nat) (m : Msg) (hh : Handling)
    (h : (run P sign)[n]? = some (Ev.recv s m hh)) :
    n = 1 ∨ n = 3 ∨ n = 5 ∨ n = 7 ∨ n = 9 ∨ n = 11 ∨ n = 13 ∨ n = 15 := by
  obtain ⟨hl, he⟩ := run_get P sign _ _ h
  idx_cases n <;> simp [run] at he <;> omega

theorem sendKexinit_take (P : Prims) (sign : Bytes → Bytes) (n : Nat) :
    (sendPositions ((run P sign).take n) isKexinitMsg).length ≤ 1 := by
  rcases Nat.lt_or_ge n 17 with hl | hl
  · idx_cases n <;> simp [sendPositions, indexed, indexedFrom, run, isKexinitMsg]
  · rw [List.take_of_length_le (by simp [run]; omega), sendPositions_kexinit_run]; simp

/-- An event of a prefix is an event of the session. -/
theorem prefix_event (P : Prims) (sign : Bytes → Bytes) (n i : Nat) (e : Ev)
    (h : ((run P sign).take n)[i]? = some e) : i < 17 ∧ e = (run P sign)[i]?.getD .closed :=
  run_get P sign i e (take_get P sign n i e h)

theorem filterMap_take_prefix {α β : Type} (f : α → Option β) (l : List α) (n : Nat) :
    (l.take n).filterMap f <+: l.filterMap f := by
  conv => rhs; rw [← List.take_append_drop n l]
  rw [List.filterMap_append]
  exact List.prefix_append _ _

theorem getElem?_of_prefix {α : Type} {l₁ l₂ : List α} (h : l₁ <+: l₂) {k : Nat} {x : α}
    (hk : l₁[k]? = some x) : l₂[k]? = some x := by
  obtain ⟨t, rfl⟩ := h
  rw [List.getElem?_append_left]
  · exact hk
  · rcases Nat.lt_or_ge k l₁.length with h1 | h1
    · exact h1
    · rw [List.getElem?_eq_none h1] at hk; cases hk

theorem ownKexinit_take (P : Prims) (sign : Bytes → Bytes) (n k : Nat) (ki : KexInit)
    (h : ownKexinit ((run P sign).take n) k = some ki) : k = 0 ∧ ki = kiC P := by
  unfold ownKexinit sentMsgs at h
  have hp := filterMap_take_prefix (fun e => match e with | Ev.send m => some m | _ => none) (run P sign) n
  have h2 := getElem?_of_prefix (List.IsPrefix.filterMap kexinitOf hp) h
  have : ((run P sign).filterMap (fun e => match e with | Ev.send m => some m | _ => none)).filterMap
      kexinitOf = [kiC P] := rfl
  rw [this] at h2
  rcases k with _ | k
  · simp at h2; exact ⟨rfl, h2.symm⟩
  · simp at h2

theorem peerKexinit_take (P : Prims) (sign : Bytes → Bytes) (n k sq : Nat) (ki : KexInit)
    (h : peerKexinit ((run P sign).take n) k = some (sq, ki)) : k = 0 ∧ sq = 0 ∧ ki = (kiS P) := by
  unfold peerKexinit recvSeqMsgs at h
  have hp := filterMap_take_prefix (fun e => match e with | Ev.recv s m _ => some (s, m) | _ => none)
    (run P sign) n
  have h2 := getElem?_of_prefix (List.IsPrefix.filterMap
    (fun (p : Nat × Msg) => (kexinitOf p.2).map (fun ki => (p.1, ki))) hp) h
  have : ((run P sign).filterMap (fun e => match e with | Ev.recv s m _ => some (s, m) | _ => none)).filterMap
      (fun (p : Nat × Msg) => (kexinitOf p.2).map (fun ki => (p.1, ki))) = [(0, (kiS P))] := rfl
  rw [this] at h2
  rcases k with _ | k
  · simp at h2; exact ⟨rfl, h2.1, h2.2.symm⟩
  · simp at h2

theorem negAt_take (P : Prims) (sign : Bytes → Bytes) (n k : Nat) (r : Except NegotiationFailure Negotiated)
    (h : negAt .client ((run P sign).take n) k = some r) : k = 0 ∧ r = .ok neg := by
  unfold negAt kexPairMsgs at h
  cases ho : ownKexinit ((run P sign).take n) k with
  | none => simp [ho] at h
  | some ki =>
    cases hp : peerKexinit ((run P sign).take n) k with
    | none => simp [ho, hp] at h
    | some pq =>
      obtain ⟨sq, kp⟩ := pq
      obtain ⟨rfl, rfl⟩ := ownKexinit_take P sign n k ki ho
      obtain ⟨-, -, rfl⟩ := peerKexinit_take P sign n 0 sq kp hp
      simp [ho, hp] at h
      exact ⟨rfl, by rw [← h, negotiate_ok]; rfl⟩

theorem mem_indexedFrom_get {α : Type} (k : Nat) (l : List α) (i : Nat) (a : α)
    (h : (i, a) ∈ indexedFrom k l) : k ≤ i ∧ l[i - k]? = some a := by
  induction l generalizing k with
  | nil => simp [indexedFrom] at h
  | cons x xs ih =>
    simp only [indexedFrom, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · simp
    · obtain ⟨h1, h2⟩ := ih (k + 1) h
      refine ⟨by omega, ?_⟩
      rw [show i - k = (i - (k + 1)) + 1 by omega, List.getElem?_cons_succ]
      exact h2

theorem mem_indexed_get {α : Type} (l : List α) (i : Nat) (a : α) (h : (i, a) ∈ indexed l) :
    l[i]? = some a := by
  have := (mem_indexedFrom_get 0 l i a h).2
  simpa using this

theorem indexedFrom_take {α : Type} (k : Nat) (l : List α) (n : Nat) :
    indexedFrom k (l.take n) = (indexedFrom k l).take n := by
  induction l generalizing k n with
  | nil => simp [indexedFrom]
  | cons x xs ih =>
    rcases n with _ | n
    · simp [indexedFrom]
    · simp [indexedFrom, ih]

theorem recvPositions_take (P : Prims) (sign : Bytes → Bytes) (n : Nat) (p : Msg → Bool) :
    recvPositions ((run P sign).take n) p <+: recvPositions (run P sign) p := by
  unfold recvPositions indexed
  rw [indexedFrom_take]
  exact filterMap_take_prefix _ _ _

theorem peerWindow_take (P : Prims) (sign : Bytes → Bytes) (n k : Nat) (w : Nat × Nat)
    (h : peerWindow ((run P sign).take n) k = some w) : k = 0 := by
  unfold peerWindow at h
  cases hk : (recvPositions ((run P sign).take n) isKexinitMsg)[k]? with
  | none => rw [hk] at h; cases h
  | some x =>
    have := getElem?_of_prefix (recvPositions_take P sign n isKexinitMsg) hk
    rw [recvPositions_kexinit_run] at this
    rcases k with _ | k
    · rfl
    · simp at this

/-- A KEXDH_REPLY, ECDH reply or group exchange event the client processed in a
prefix is the KEXDH_REPLY at position 3. -/
theorem dhDone_take (P : Prims) (sign : Bytes → Bytes) (n i k : Nat)
    (h : dhDoneAt .client ((run P sign).take n) i k) : k = 0 ∧ i = 3 ∧ 3 < n := by
  obtain ⟨w, hw, hr⟩ := h
  refine ⟨peerWindow_take P sign n k w hw, ?_⟩
  have key : ∀ e, ((run P sign).take n)[i]? = some e →
      (∀ s ks f sg, e = Ev.recv s (.kexdhReply ks f sg) .processed → i = 3 ∧ 3 < n) ∧
      (∀ s ks q sg, e = Ev.recv s (.kexEcdhReply ks q sg) .processed → False) ∧
      (∀ s ks f sg, e = Ev.recv s (.kexGexReply ks f sg) .processed → False) := by
    intro e he
    have hin : i < n := by
      rcases Nat.lt_or_ge i n with h1 | h1
      · exact h1
      · rw [List.getElem?_eq_none (by simp; omega)] at he; cases he
    obtain ⟨hl, he'⟩ := prefix_event P sign _ _ _ he
    refine ⟨fun s ks f sg he2 => ?_, fun s ks q sg he2 => ?_, fun s ks f sg he2 => ?_⟩ <;> subst he2 <;>
      idx_cases i <;> simp [run] at he'
    all_goals omega
  rcases hr with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
  all_goals
    simp only [processedRepliesIn, processedEcdhRepliesIn, processedGexRepliesIn, List.mem_filterMap] at hr
    obtain ⟨⟨j, e⟩, hm, hf⟩ := hr
    have hget := mem_indexed_get _ _ _ hm
    rcases e with _ | ⟨s, m, hh⟩ | _ <;> try (simp at hf; done)
    rcases hh with _ | _ | _ <;> try (simp at hf; done)
    cases m <;> try (simp at hf; done)
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hf
    obtain ⟨-, hf⟩ := hf
    subst hf
  · exact (key _ hget).1 _ _ _ _ rfl
  · exact ((key _ hget).2.1 _ _ _ _ rfl).elim
  · exact ((key _ hget).2.2 _ _ _ _ rfl).elim

/-- The obligations of `PartyLive`, met by the session's client. -/
theorem clientBase_obliged_all (P : Prims) (sign : Bytes → Bytes) (A : AuthPolicy) :
    Obliged (clientBase P sign) initialKexinitObligation ∧
    Obliged (clientBase P sign) (unimplementedObligation .client) ∧ Obliged (clientBase P sign) kexinitObligation ∧
    Obliged (clientBase P sign) guessedPacketObligation ∧
    Obliged (clientBase P sign) (negotiationObligation .client) ∧ Obliged (clientBase P sign) (dhInitObligation .client) ∧
    Obliged (clientBase P sign) (authGateObligation .client) ∧ Obliged (clientBase P sign) strictKexObligation ∧
    Obliged (clientBase P sign) (dhReplyObligation .client) ∧ Obliged (clientBase P sign) (newkeysObligation .client) ∧
    Obliged (clientBase P sign) (gexGroupObligation .client) ∧ Obliged (clientBase P sign) (gexInitObligation .client) ∧
    Obliged (clientBase P sign) (serviceObligation .client) ∧ Obliged (clientBase P sign) (authObligation .client P A) ∧
    Obliged (clientBase P sign) globalObligation ∧ Obliged (clientBase P sign) openObligation ∧
    Obliged (clientBase P sign) chanRequestObligation ∧ Obliged (clientBase P sign) closeObligation ∧
    Obliged (clientBase P sign) exitStatusObligation := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals apply clientBase_obliged
  all_goals intro n s m hh hn i hi
  -- initialKexinitObligation: the KEXINIT went first
  · have : 1 ≤ n := by
      rcases wait_positions P sign _ _ _ _ hn with h | h | h | h | h | h | h | h <;> omega
    show sendPositions _ _ ≠ []
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [run, List.take_succ_cons]
    simp [sendPositions, indexed, indexedFrom, isKexinitMsg]
  -- unimplementedObligation: nothing unrecognized arrives
  · obtain ⟨s', n', b, he, -⟩ := hi
    obtain ⟨hl, he'⟩ := prefix_event P sign _ _ _ he
    idx_cases i <;> simp [run] at he'
  -- kexinitObligation: the peer's KEXINIT came after this party's
  · obtain ⟨s', k, he, hle⟩ := hi
    have hin : i < n := by
      rcases Nat.lt_or_ge i n with h1 | h1
      · exact h1
      · rw [List.getElem?_eq_none (by simp; omega)] at he; cases he
    obtain ⟨hl, he'⟩ := prefix_event P sign _ _ _ he
    idx_cases i <;> simp [run] at he'
    rw [List.take_take, Nat.min_eq_left (by omega)] at hle
    simp [sendPositions, recvPositions, indexed, indexedFrom, run, isKexinitMsg] at hle
  -- guessedPacketObligation: no guess is announced
  · obtain ⟨ki, he, hf⟩ := hi
    obtain ⟨hl, he'⟩ := prefix_event P sign _ _ _ he
    idx_cases i <;> simp [run] at he'
    subst he'; cases hf
  -- negotiationObligation: negotiation succeeds
  · obtain ⟨k, f, -, hneg⟩ := hi
    obtain ⟨-, hr⟩ := negAt_take P sign _ _ _ hneg
    cases hr
  -- dhInitObligation: KEXDH_INIT follows the KEXINITs
  · obtain ⟨-, k, ng, hp, hneg, -⟩ := hi
    obtain ⟨rfl, -⟩ := negAt_take P sign _ _ _ hneg
    refine ⟨0, hp, Or.inl ?_⟩
    rcases wait_positions P sign _ _ _ _ hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hp (by rw [show pairKnownAt ((run P sign).take 1) 0 = none from rfl]; simp)
    all_goals
      first
      | rw [show effectiveInits .client ((run P sign).take 3) 0 = [(2, eC)] from rfl]; simp
      | rw [show effectiveInits .client ((run P sign).take 5) 0 = [(2, eC)] from rfl]; simp
      | rw [show effectiveInits .client ((run P sign).take 7) 0 = [(2, eC)] from rfl]; simp
      | rw [show effectiveInits .client ((run P sign).take 9) 0 = [(2, eC)] from rfl]; simp
      | rw [show effectiveInits .client ((run P sign).take 11) 0 = [(2, eC)] from rfl]; simp
      | rw [show effectiveInits .client ((run P sign).take 13) 0 = [(2, eC)] from rfl]; simp
      | rw [show effectiveInits .client ((run P sign).take 15) 0 = [(2, eC)] from rfl]; simp
  -- authGateObligation: a server's
  · exact absurd hi.1 (by decide)
  -- strictKexObligation: nothing is refused
  · obtain ⟨s', m', he⟩ := hi
    obtain ⟨hl, he'⟩ := prefix_event P sign _ _ _ he
    idx_cases i <;> simp [run] at he'
  -- dhReplyObligation: a server's
  · exact absurd hi.1 (by decide)
  -- newkeysObligation: NEWKEYS follows the processed KEXDH_REPLY
  · intro k hd
    obtain ⟨rfl, rfl, h3⟩ := dhDone_take P sign n i k hd
    rcases wait_positions P sign _ _ _ _ hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try omega
    · rw [show sendPositions ((run P sign).take 5) isNewkeysMsg = [4] from rfl]; simp
    · rw [show sendPositions ((run P sign).take 7) isNewkeysMsg = [4] from rfl]; simp
    · rw [show sendPositions ((run P sign).take 9) isNewkeysMsg = [4] from rfl]; simp
    · rw [show sendPositions ((run P sign).take 11) isNewkeysMsg = [4] from rfl]; simp
    · rw [show sendPositions ((run P sign).take 13) isNewkeysMsg = [4] from rfl]; simp
    · rw [show sendPositions ((run P sign).take 15) isNewkeysMsg = [4] from rfl]; simp
  -- gexGroupObligation: a server's
  · exact absurd hi.1 (by decide)
  -- gexInitObligation: no group exchange
  · obtain ⟨-, k, w, p, g, -, hm⟩ := hi
    simp only [processedGexGroupsIn, List.mem_filterMap] at hm
    obtain ⟨⟨j, e⟩, hm, hf⟩ := hm
    have hget := mem_indexed_get _ _ _ hm
    obtain ⟨hl, he'⟩ := prefix_event P sign _ _ _ hget
    rcases e with _ | ⟨s, m, hh⟩ | _ <;> try (simp at hf; done)
    rcases hh with _ | _ | _ <;> try (simp at hf; done)
    cases m <;> try (simp at hf; done)
    idx_cases j <;> simp [run] at he'
  -- serviceObligation, authObligation: a server's
  · exact absurd hi.1 (by decide)
  · exact absurd hi.1 (by decide)
  -- globalObligation: no global request arrives
  · obtain ⟨s', r, he⟩ := hi
    obtain ⟨hl, he'⟩ := prefix_event P sign _ _ _ he
    idx_cases i <;> simp [run] at he'
  -- openObligation: no CHANNEL_OPEN arrives
  · obtain ⟨s', r, w, mp, ty, he⟩ := hi
    obtain ⟨hl, he'⟩ := prefix_event P sign _ _ _ he
    idx_cases i <;> simp [run] at he'
  -- chanRequestObligation: no channel request arrives
  · obtain ⟨ci, s', q, -, he⟩ := hi
    obtain ⟨hl, he'⟩ := prefix_event P sign _ _ _ he
    idx_cases i <;> simp [run] at he'
  -- closeObligation: the CHANNEL_CLOSE arrives last, after this party's own
  · obtain ⟨ci, s', -, he⟩ := hi
    have hin : i < n := by
      rcases Nat.lt_or_ge i n with h1 | h1
      · exact h1
      · rw [List.getElem?_eq_none (by simp; omega)] at he; cases he
    obtain ⟨hl, he'⟩ := prefix_event P sign _ _ _ he
    have hn15 : n ≤ 15 := by
      rcases wait_positions P sign _ _ _ _ hn with h | h | h | h | h | h | h | h <;> omega
    idx_cases i <;> simp [run] at he'
    all_goals omega
  -- exitStatusObligation: no exit status is sent
  · obtain ⟨ci, st, -, -, he⟩ := hi
    obtain ⟨hl, he'⟩ := prefix_event P sign _ _ _ he
    idx_cases i <;> simp [run] at he'

theorem clientBase_prefixClosed (P : Prims) (sign : Bytes → Bytes) : AnyTime.PrefixClosed (clientBase P sign) :=
  fun t u h => (List.prefix_append t u).trans h

/-- The client: the session's client, which also reads every message of RFC
4253 §11 wherever it reads, handles it as §11 says, and then closes the
connection (`AnyTime.withNoise`). -/
def clientParty (P : Prims) (sign : Bytes → Bytes) : Party := AnyTime.withNoise .client (clientBase P sign)

theorem clientParty_live (P : Prims) (sign : Bytes → Bytes) (A : AuthPolicy) :
    PartyLive .client P A (clientParty P sign) := by
  have pc := clientBase_prefixClosed P sign
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18⟩ :=
    clientBase_obliged_all P sign A
  have ob := fun o => AnyTime.withNoise_obliged (side := .client) pc o
  exact ⟨AnyTime.withNoise_wf pc (clientBase_wf P sign),
    AnyTime.withNoise_inFlight pc (fun t ht => by
      rw [prefix_take t _ ht]; exact sendKexinit_take P sign t.length),
    ob _ o0, ob _ o1, ob _ o2, ob _ o3, ob _ o4, ob _ o5, ob _ o6, ob _ o7, ob _ o8, ob _ o9, ob _ o10,
    ob _ o11, ob _ o12, ob _ o13, ob _ o14, ob _ o15, ob _ o16, ob _ o17, ob _ o18,
    AnyTime.withNoise_anyTime pc⟩

/-! ## Satisfiable -/

/-- The session does the work of a session: key exchange to NEWKEYS in both
directions, the service request accepted, authentication succeeded, a channel
opened, data sent and delivered both ways, the channel closed, the connection
closed. -/
theorem session_does_work (P : Prims) (sign : Bytes → Bytes) :
    Ev.send (.kexdhInit eC) ∈ run P sign ∧ Ev.recv 1 (.kexdhReply kS fS (sigOf P sign)) .processed ∈ run P sign ∧
    Ev.send .newkeys ∈ run P sign ∧ Ev.recv 2 .newkeys .processed ∈ run P sign ∧
    Ev.recv 3 (.serviceAccept serviceUserauth) .processed ∈ run P sign ∧
    Ev.recv 4 .userauthSuccess .processed ∈ run P sign ∧
    Ev.recv 5 (.channelOpenConfirmation 0 7 win maxPkt []) .processed ∈ run P sign ∧
    Ev.send (.channelData 7 hello) ∈ run P sign ∧ Ev.recv 6 (.channelData 0 hello) .processed ∈ run P sign ∧
    Ev.send (.channelClose 7) ∈ run P sign ∧ Ev.recv 7 (.channelClose 0) .processed ∈ run P sign ∧
    Ev.closed ∈ run P sign := by
  simp [run]

/-- The client side of the session meets the whole spec: `ConnOk` for the
connection with the bytes it sent and read, and `PartyLive` for the party
that runs it, whose traces include the session. -/
theorem client_satisfies (P : Prims) (sign : Bytes → Bytes) (A : AuthPolicy) (h : PrimsOk P sign) :
    ConnOk (envC P A) (conn P sign) (sentBytes P) (readBytes P sign) ∧
    PartyLive .client P A (clientParty P sign) ∧ (clientParty P sign).traces (conn P sign).trace :=
  ⟨client_connOk P sign A h, clientParty_live P sign A, Or.inl (List.prefix_refl _)⟩

/-- The server's signature: Ed25519 (RFC 8032 §5.1.6) with the private key of
RFC 8032 §7.1 test 1, whose public key is `pk`. -/
def witnessSign (d : Bytes) : Bytes := ofWire (CryptoSpec.ed25519Sign CryptoSpec.ed25519Test1Priv (toWire d))

/-- The random draws and the remaining parameters with which the witness runs:
16 zero bytes for each cookie, 0 for each draw below a bound. The witness
uses no other parameter. -/
def witnessPrims : Prims where
  randomCookie := fun _ _ => List.replicate 16 0
  randomBelow := fun _ _ _ _ => 0
  blockEnc := fun _ _ b => b
  blockDec := fun _ _ b => b
  arcfourStream := fun _ n => List.replicate n 0
  md5 := fun _ => List.replicate 16 0
  zlibOk := fun _ _ i o => o = i
  dssVerify := fun _ _ _ _ _ _ _ => false
  ed25519Cofactored := false
  ed448Cofactored := false
  ecdhOrder := fun _ => 0
  ecdhPublicOk := fun _ _ _ => false
  ecdhPointValid := fun _ _ => false
  ecdhShared := fun _ _ _ => none
  pgpVerify := fun _ _ _ _ => false
  otherSigVerify := fun _ _ _ _ => false

theorem witnessSign_length (d : Bytes) : (witnessSign d).length = 64 := by
  simp [witnessSign, ofWire, CryptoSpec.ed25519Sign, CryptoSpec.length_edEncode]

/-- The server's signature on this session's exchange hash H (SHA-256 of the
transcript) verifies under `pk` with either group equation of RFC 8032
§5.1.7, computed in the kernel. -/
theorem witness_verifies (cofactored : Bool) :
    CryptoSpec.ed25519Verify cofactored (toWire pk) (toWire (exHash witnessPrims))
      (toWire (witnessSign (exHash witnessPrims))) = true := by
  cases cofactored <;> decide +kernel

theorem witnessPrims_ok : PrimsOk witnessPrims witnessSign :=
  ⟨rfl, rfl, rfl, rfl, witnessSign_length, witness_verifies⟩

/-- An account policy: the one user exists, the connection service exists,
and that user needs no authentication method ("none" succeeds, RFC 4252 §5.2). -/
def policy : AuthPolicy where
  userExists := fun u => u == user
  serviceExists := fun s => s == serviceConnection
  enough := fun _ _ _ => true
  keyAuthorized := fun _ _ _ => false
  supportsPkAlg := fun a => a == nm "ssh-dss"
  passwordCorrect := fun _ _ => false
  passwordExpired := fun _ => false
  newPasswordAcceptable := fun _ _ => false
  hostbasedAuthorized := fun _ _ _ _ _ => false
  supportsOther := fun _ => false
  canFlush := true

/-- The SSH spec is satisfiable by a whole session: there are primitives, an
environment, a connection with the bytes it sent and read, and a party, such
that the connection meets `ConnOk` and the party meets `PartyLive` and can
produce the connection's trace, in which data is delivered. -/
theorem satisfiable : ∃ (E : Env) (c : Conn) (sentB readB : Bytes) (T : Party),
    ConnOk E c sentB readB ∧ PartyLive c.side E.P E.auth T ∧ T.traces c.trace ∧
    Ev.recv 6 (.channelData 0 hello) .processed ∈ c.trace :=
  ⟨envC witnessPrims policy, conn witnessPrims witnessSign, sentBytes witnessPrims, readBytes witnessPrims witnessSign,
    clientParty witnessPrims witnessSign,
    (client_satisfies witnessPrims witnessSign policy witnessPrims_ok).1,
    (client_satisfies witnessPrims witnessSign policy witnessPrims_ok).2.1,
    (client_satisfies witnessPrims witnessSign policy witnessPrims_ok).2.2,
    (session_does_work witnessPrims witnessSign).2.2.2.2.2.2.2.2.1⟩

end Witness
end Ssh
