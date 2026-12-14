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


end Witness
end Ssh
