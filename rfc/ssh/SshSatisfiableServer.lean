import SshSatisfiable

/-! # The SSH spec is satisfiable: the same session from the server's side

The server end of the session of `SshSatisfiable`: it sends its
identification line and KEXINIT, processes the client's KEXINIT and
KEXDH_INIT, answers with KEXDH_REPLY signed with its Ed25519 host key (it also
holds the ssh-dss key RFC 4251 §4.1 requires), exchanges NEWKEYS, accepts the
"ssh-userauth" service, lets the user in with "none" (its policy needs no
method, RFC 4252 §5.2), confirms the session channel, receives and sends
data, answers CLOSE with CLOSE, and closes the connection. It meets `ConnOk`,
the party that runs it meets `PartyLive`, and the bytes it sends are the bytes
the client reads and the other way round (`ends_meet`). -/

namespace Ssh
namespace WitnessServer

open DirectionProps Witness

/-- An ssh-dss host key blob (RFC 4253 §6.6): p, q, g, y. -/
def dssBlob : Bytes := encStr (nm "ssh-dss") ++ encMpint 23 ++ encMpint 11 ++ encMpint 4 ++ encMpint 8

def hostKeysS : Bytes → Option Bytes := fun a =>
  if a = hkName then some kS else if a = nm "ssh-dss" then some dssBlob else none

/-- The server's local trace. -/
def srun (P : Prims) (sign : Bytes → Bytes) : Trace :=
  [.send (.kexinit (kiS P)),
   .recv 0 (.kexinit (kiC P)) .processed,
   .recv 1 (.kexdhInit eC) .processed,
   .send (.kexdhReply kS fS (sigOf P sign)),
   .send .newkeys,
   .recv 2 .newkeys .processed,
   .recv 3 (.serviceRequest serviceUserauth) .processed,
   .send (.serviceAccept serviceUserauth),
   .recv 4 (.userauthRequest user serviceConnection .methodNone) .processed,
   .send .userauthSuccess,
   .recv 5 (.channelOpen 0 win maxPkt .session) .processed,
   .send (.channelOpenConfirmation 0 7 win maxPkt []),
   .recv 6 (.channelData 7 hello) .processed,
   .send (.channelData 0 hello),
   .recv 7 (.channelClose 7) .processed,
   .send (.channelClose 0),
   .closed]

def sconn (P : Prims) (sign : Bytes → Bytes) : Conn where
  side := .server
  ownIdent := identS
  peerIdent := identC
  hostKeys := hostKeysS
  hostKeyTrusted := fun _ => false
  secrets := [1]
  trace := srun P sign
  recvPayloads := sendPayloads P
  randomness := 1

theorem sentMsgs_srun (P : Prims) (sign : Bytes → Bytes) : sentMsgs (srun P sign) = recvList P sign := rfl

theorem srun_get (P : Prims) (sign : Bytes → Bytes) (i : Nat) (e : Ev) (h : (srun P sign)[i]? = some e) :
    i < 17 ∧ e = (srun P sign)[i]?.getD .closed := by
  have hl : i < (srun P sign).length := by
    rcases Nat.lt_or_ge i (srun P sign).length with hi | hi
    · exact hi
    · rw [List.getElem?_eq_none hi] at h; cases h
  refine ⟨hl, ?_⟩
  rw [h]; rfl

theorem strict_off (P : Prims) (sign : Bytes → Bytes) : strictAt .server (srun P sign) = .off := rfl

theorem negotiate_ok' (P : Prims) : negotiate rfcCaps (kiC P) (kiS P) = .ok neg := rfl

theorem ownWindow_srun (P : Prims) (sign : Bytes → Bytes) : ownWindow (srun P sign) 0 = some (0, 4) := rfl
theorem peerWindow_srun (P : Prims) (sign : Bytes → Bytes) : peerWindow (srun P sign) 0 = some (1, 5) := rfl
theorem kexPair_srun (P : Prims) (sign : Bytes → Bytes) :
    kexPairMsgs .server (srun P sign) 0 = some (kiC P, kiS P) := rfl
theorem negAt_srun (P : Prims) (sign : Bytes → Bytes) : negAt .server (srun P sign) 0 = some (.ok neg) := rfl

theorem recvPositions_kexinit_srun (P : Prims) (sign : Bytes → Bytes) :
    recvPositions (srun P sign) isKexinitMsg = [1] := rfl
theorem sendPositions_kexinit_srun (P : Prims) (sign : Bytes → Bytes) :
    sendPositions (srun P sign) isKexinitMsg = [0] := rfl

theorem peerWindow_succ (P : Prims) (sign : Bytes → Bytes) (k : Nat) :
    peerWindow (srun P sign) (k + 1) = none := by
  simp [peerWindow, recvPositions_kexinit_srun]

theorem ownWindow_succ (P : Prims) (sign : Bytes → Bytes) (k : Nat) :
    ownWindow (srun P sign) (k + 1) = none := by
  simp [ownWindow, sendPositions_kexinit_srun]

theorem kexPair_succ (P : Prims) (sign : Bytes → Bytes) (k : Nat) :
    kexPairMsgs .server (srun P sign) (k + 1) = none := by
  have : ownKexinit (srun P sign) (k + 1) = none := by
    simp [ownKexinit, show (sentMsgs (srun P sign)).filterMap kexinitOf = [kiS P] from rfl]
  simp [kexPairMsgs, this]

theorem kexPair_eq (P : Prims) (sign : Bytes → Bytes) (k : Nat) (kc ks : KexInit)
    (h : kexPairMsgs .server (srun P sign) k = some (kc, ks)) : k = 0 ∧ kc = kiC P ∧ ks = kiS P := by
  rcases k with _ | k
  · rw [kexPair_srun] at h; cases h; exact ⟨rfl, rfl, rfl⟩
  · rw [kexPair_succ] at h; cases h

theorem wrongGuessAt_srun (P : Prims) (sign : Bytes → Bytes) (j : Nat) :
    wrongGuessAt .server (srun P sign) j = false := by
  unfold wrongGuessAt
  rw [List.any_eq_false]
  intro k _
  rcases k with _ | k
  · rw [peerWindow_srun, show peerKexinit (srun P sign) 0 = some (0, kiC P) from rfl, kexPair_srun]
    simp [kiC]
  · rw [peerWindow_succ]; simp

theorem kexOutputs_srun (P : Prims) (sign : Bytes → Bytes) :
    (sconn P sign).kexOutputs P = [kexOut P] := rfl

theorem discarded_nil (P : Prims) (sign : Bytes → Bytes) : (sconn P sign).discardedPackets = [] := by
  unfold Conn.discardedPackets
  rw [List.filterMap_eq_nil_iff]
  rintro ⟨i, e⟩ _
  simp only [sconn, wrongGuessAt_srun]
  split <;> simp

/-! ## The two directions -/

/-- The server sends what the client receives, and receives what it sends. -/
theorem sendDirection_ok (P : Prims) (sign : Bytes → Bytes) (h : PrimsOk P sign) :
    SendDirectionOk P .s2c [kexOut P] ⟨32768, 35000⟩ (recvPayloads P sign) (recvWire P sign) .off := by
  unfold SendDirectionOk recvWire
  rw [recvPayloads_split]
  apply directionWire_oneKex SendPacket P .s2c [kexOut P] _ _ _ false epoch1 (epochAt_one P .s2c)
    (epoch1_framing P) rfl rfl
  · intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl <;> simp [encodeMsg]
  · intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp [encodeMsg]
  · intro p hp
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact payload_ok _ _ (by simp [encodeMsg]) (kexinitS_length P h.cookieS)
    · exact payload_ok _ _ (by simp [encodeMsg]) (reply_length P sign h.sigLen)
    all_goals exact payload_ok _ _ (by simp [encodeMsg]) (by decide)

theorem recvDirection_wire (P : Prims) (h : (P.randomCookie 0 0).length = 16) :
    DirectionWire RecvPacketForm P .c2s [kexOut P] defaultPeerLimits (sendPayloads P)
      (sendWire P) [] true .off := by
  unfold sendWire
  rw [sendPayloads_split]
  apply directionWire_oneKex RecvPacketForm P .c2s [kexOut P] _ _ _ true epoch1 (epochAt_one P .c2s)
    (epoch1_framing P) rfl rfl
  · intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl <;> simp [encodeMsg]
  · intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp [encodeMsg]
  · intro p hp
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact recv_payload_ok _ (by simp [encodeMsg]) (kexinit_length P h)
    all_goals exact recv_payload_ok _ (by simp [encodeMsg]) (by decide)

/-! ## What the server sends, and how it reads and handles what it receives -/

theorem maySend_ok (P : Prims) (sign : Bytes → Bytes) (h : PrimsOk P sign) :
    MaySendTraceOk .server (srun P sign) := by
  intro j m hj
  obtain ⟨hl, he⟩ := srun_get P sign j _ hj
  idx_cases j <;> simp only [srun, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
    Ev.send.injEq, reduceCtorEq] at he
  all_goals first | omega | subst he
  · exact WireProps.maySendIn_of_sendValid _ _ _ (Or.inl rfl) (kiS_valid P h.cookieS) trivial
      (small_length _ (kexinitS_length P h.cookieS))
  · exact WireProps.maySendIn_of_sendValid _ _ _ (Or.inr rfl) trivial rfl
      (small_length _ (reply_length P sign h.sigLen))
  · exact WireProps.maySendIn_of_sendValid _ _ _ (Or.inl rfl) trivial trivial (by decide)
  · exact WireProps.maySendIn_of_sendValid _ _ _ (Or.inr rfl) (by show validAlgName _ = true; decide)
      trivial (by decide)
  · exact WireProps.maySendIn_of_sendValid _ _ _ (Or.inr rfl) trivial trivial (by decide)
  · exact WireProps.maySendIn_of_sendValid _ _ _ (Or.inl rfl) trivial trivial (by decide)
  · exact WireProps.maySendIn_of_sendValid _ _ _ (Or.inl rfl) trivial trivial (by decide)
  · exact WireProps.maySendIn_of_sendValid _ _ _ (Or.inl rfl) trivial trivial (by decide)

theorem recvMatches_ok (P : Prims) (sign : Bytes → Bytes) (h : PrimsOk P sign) : RecvMatches (sconn P sign) := by
  unfold RecvMatches
  refine ⟨?_, Or.inl rfl⟩
  intro k i sq m hk
  simp only [sconn] at hk ⊢
  replace hk : ([(1, 0, .kexinit (kiC P)), (2, 1, .kexdhInit eC), (5, 2, .newkeys),
     (6, 3, .serviceRequest serviceUserauth), (8, 4, .userauthRequest user serviceConnection .methodNone),
     (10, 5, .channelOpen 0 win maxPkt .session), (12, 6, .channelData 7 hello),
     (14, 7, .channelClose 7)] : List (Nat × Nat × Msg))[k]? = some (i, sq, m) := hk
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k <;> simp only [List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq, List.getElem?_nil, reduceCtorEq] at hk
  all_goals obtain ⟨rfl, rfl, rfl⟩ := hk
  all_goals refine ⟨rfl, _, rfl, ?_⟩
  all_goals simp only [wrongGuessAt_srun, Bool.false_eq_true, ↓reduceIte]
  · exact WireProps.decode_encode _ _ (kiC_valid P h.cookie) trivial (small_length _ (kexinit_length P h.cookie))
  · exact WireProps.decode_encode _ _ trivial rfl (by decide)
  · exact WireProps.decode_encode _ _ trivial trivial (by decide)
  · exact WireProps.decode_encode _ _ (by show validAlgName _ = true; decide) trivial (by decide)
  · exact WireProps.decode_encode _ _
      (by show validUtf8 _ = true ∧ validAlgName _ = true ∧ True; exact ⟨by decide, by decide, trivial⟩)
      trivial (by decide)
  · exact WireProps.decode_encode _ _ trivial trivial (by decide)
  · exact WireProps.decode_encode _ _ trivial trivial (by decide)
  · exact WireProps.decode_encode _ _ trivial trivial (by decide)

theorem successRequestPos_srun (P : Prims) (sign : Bytes → Bytes) : successRequestPos (srun P sign) = some 8 := rfl

theorem noStrictViolation (P : Prims) (sign : Bytes → Bytes) (i : Nat) (m : Msg) :
    ¬ StrictViolation (sconn P sign).side (sconn P sign).trace i m := by
  intro h
  have := h.1
  rw [show strictAt (sconn P sign).side (sconn P sign).trace = .off from rfl] at this
  cases this

theorem handling_ok (P : Prims) (sign : Bytes → Bytes) : HandlingOk P (sconn P sign) := by
  intro i s m hh hi
  refine ⟨fun hv => absurd hv (noStrictViolation P sign i m), ?_⟩
  obtain ⟨hl, he⟩ := srun_get P sign i _ hi
  idx_cases i <;> simp only [srun, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
    Ev.recv.injEq, reduceCtorEq] at he
  all_goals first | omega | obtain ⟨rfl, rfl, rfl⟩ := he
  all_goals dsimp only
  all_goals rintro (⟨d, hig⟩ | ⟨hu, -⟩ | hw | hdh | hec | hgx | ⟨hc1, -⟩ | ⟨hc2, -⟩ | ⟨hc3, -⟩ | ⟨-, h80, hbs⟩)
  all_goals try (cases hig)
  all_goals try (cases hu)
  all_goals try (simp [sconn, wrongGuessAt_srun] at hw)
  all_goals try (exact hec.elim)
  all_goals try (exact hgx.elim)
  all_goals try (cases hc1)
  all_goals try (cases hc2)
  all_goals try (cases hc3)
  -- a DH value out of range, or a message numbered 80 or more before authentication: neither happens
  all_goals try (exact hdh.elim)
  all_goals try
    (obtain ⟨G, hG, hbad⟩ := hdh
     have : recvGroupAt (sconn P sign).side (sconn P sign).trace (0 + 1 + 1) = some group14Sha256 := rfl
     rw [this] at hG; cases hG; revert hbad; decide)
  all_goals try (simp [msgNum, encodeMsg] at h80)
  all_goals (obtain ⟨-, hq⟩ := hbs; simp only [sconn, successRequestPos_srun] at hq; omega)

theorem ownKexinit_succ (P : Prims) (sign : Bytes → Bytes) (k : Nat) :
    ownKexinit (sconn P sign).trace (k + 1) = none := by
  simp [sconn, ownKexinit, show (sentMsgs (srun P sign)).filterMap kexinitOf = [kiS P] from rfl]

theorem ownGuess_ok (P : Prims) (sign : Bytes → Bytes) (k : Nat) : OwnGuessOk .server (srun P sign) k := by
  intro w ko hw hko
  rcases k with _ | k
  · rw [ownWindow_srun] at hw; cases hw
    have : ko = kiS P := by
      have h2 : ownKexinit (srun P sign) 0 = some (kiS P) := rfl
      rw [h2] at hko; cases hko; rfl
    subst this
    simp only [kiS, Bool.false_eq_true, ↓reduceIte]
    intro j m h1 h2 hj hk
    refine ⟨1, by rw [peerWindow_srun]; rfl, ?_⟩
    obtain ⟨hl, he⟩ := srun_get P sign j _ hj
    have : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with rfl | rfl | rfl
    · simp [srun] at he
    · simp [srun] at he
    · decide
  · rw [ownWindow_succ] at hw; cases hw

theorem peerGuess_ok (P : Prims) (sign : Bytes → Bytes) (k : Nat) : PeerGuessOk .server (srun P sign) k := by
  intro w sq kp cs i m h hw hk hc hf
  rcases k with _ | k
  · have h2 : peerKexinit (srun P sign) 0 = some (0, kiC P) := rfl
    rw [h2] at hk; cases hk; cases hf
  · rw [peerWindow_succ] at hw; cases hw

theorem negFail_ok (P : Prims) (sign : Bytes → Bytes) (k : Nat) : NegotiationFailOk .server (srun P sign) k := by
  intro p f _ hn
  rcases k with _ | k
  · rw [negAt_srun] at hn; cases hn
  · simp [negAt, kexPair_succ] at hn

theorem ecdh_ok (P : Prims) (sign : Bytes → Bytes) (k : Nat) : EcdhExchangeOk P (sconn P sign) k := by
  intro kc ks n C hk hn hC
  obtain ⟨rfl, rfl, rfl⟩ := kexPair_eq P sign k kc ks hk
  rw [negotiate_ok'] at hn; cases hn; cases hC

theorem gex_ok (P : Prims) (sign : Bytes → Bytes) (k : Nat) : GexExchangeOk P (sconn P sign) k := by
  intro kc ks n hash hk hn hh
  obtain ⟨rfl, rfl, rfl⟩ := kexPair_eq P sign k kc ks hk
  rw [negotiate_ok'] at hn; cases hn; cases hh

/-- RFC 4253 §8 step 2: the server's reply: K_S, f = 2^1 mod p, and its
signature on H. -/
theorem serverReply_ok (P : Prims) (sign : Bytes → Bytes) (h : PrimsOk P sign) :
    ServerKexdhReplyOk P group14Sha256 identC identS (encodeMsg (.kexinit (kiC P))) (encodeMsg (.kexinit (kiS P)))
      hkName kS eC 1 (.kexdhReply kS fS (sigOf P sign)) := by
  refine ⟨rfl, ?_, kShared, ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩, ?_⟩
  · intro hr; exfalso; revert hr; decide
  · exact signature_sendOk P sign h

theorem dh_ok (P : Prims) (sign : Bytes → Bytes) (h : PrimsOk P sign) (k : Nat) :
    DhExchangeOk P (sconn P sign) k := by
  intro kc ks n G hk hn hG
  obtain ⟨rfl, rfl, rfl⟩ := kexPair_eq P sign k kc ks hk
  rw [negotiate_ok'] at hn; cases hn
  cases hG
  refine ⟨1, encodeMsg (.kexinit (kiC P)), encodeMsg (.kexinit (kiS P)), (0, 4), (1, 5), rfl, rfl, rfl, rfl, ?_⟩
  simp only [sconn]
  rw [show processedInitsIn (srun P sign) (1, 5) = [(2, eC)] from rfl,
    show sentRepliesIn .server (srun P sign) 0 = [(3, kS, fS, sigOf P sign)] from rfl]
  refine ⟨by decide, ?_, by simp, ?_, ?_⟩
  · intro i e he
    simp only [List.mem_singleton, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    decide
  · intro j a b c hm
    simp only [List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
    exact ⟨2, eC, kS, by simp, by decide, rfl, serverReply_ok P sign h⟩
  · intro j hj
    have : (sendPositions (srun P sign) isNewkeysMsg)[0]? = some 4 := rfl
    rw [this] at hj; cases hj
    exact ⟨(3, kS, fS, sigOf P sign), by simp, by simp⟩

theorem randomness_ok (P : Prims) (sign : Bytes → Bytes) (h : PrimsOk P sign) :
    RandomnessOk P (sconn P sign) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k ki hk
    rcases k with _ | k
    · have : ownKexinit (sconn P sign).trace 0 = some (kiS P) := rfl
      rw [this] at hk; cases hk; rfl
    · rw [ownKexinit_succ] at hk; cases hk
  · intro k n G hn hG
    rcases k with _ | k
    · have : negAt (sconn P sign).side (sconn P sign).trace 0 = some (.ok neg) := rfl
      rw [this] at hn; cases hn; cases hG
      left
      show some 1 = some (1 + P.randomBelow 1 0 0 (group14Sha256.q - 1))
      rw [h.drawS]
    · simp [sconn, negAt, kexPair_succ] at hn
  · intro k ki w j m G hk _ hf
    rcases k with _ | k
    · have : ownKexinit (sconn P sign).trace 0 = some (kiS P) := rfl
      rw [this] at hk; cases hk; cases hf
    · rw [ownKexinit_succ] at hk; cases hk
  · intro k n C hn hC
    rcases k with _ | k
    · have : negAt (sconn P sign).side (sconn P sign).trace 0 = some (.ok neg) := rfl
      rw [this] at hn; cases hn; cases hC
    · simp [sconn, negAt, kexPair_succ] at hn
  · intro k ki w j m C hk _ hf
    rcases k with _ | k
    · have : ownKexinit (sconn P sign).trace 0 = some (kiS P) := rfl
      rw [this] at hk; cases hk; cases hf
    · rw [ownKexinit_succ] at hk; cases hk
  · intro k n hash w p g hn hh
    rcases k with _ | k
    · have : negAt (sconn P sign).side (sconn P sign).trace 0 = some (.ok neg) := rfl
      rw [this] at hn; cases hn; cases hh
    · simp [sconn, negAt, kexPair_succ] at hn

theorem newkeysReady_ok (P : Prims) (sign : Bytes → Bytes) : NewkeysReady P (sconn P sign) := by
  intro j hj
  obtain ⟨hl, he⟩ := srun_get P sign j _ hj
  idx_cases j <;> simp only [srun, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
    Ev.send.injEq, reduceCtorEq] at he
  all_goals try omega
  exact ⟨neg, rfl, fun _ => ⟨kexOut P, rfl⟩⟩

theorem kexOrder_ok (P : Prims) (sign : Bytes → Bytes) : KexOrderOk (srun P sign) := by
  intro k w i s m h hw h1 _ _ _
  rcases k with _ | k
  · rw [peerWindow_srun] at hw; cases hw
    exact ⟨0, 4, ownWindow_srun P sign, by simp at h1; omega⟩
  · rw [peerWindow_succ] at hw; cases hw

theorem unimplemented_ok (P : Prims) (sign : Bytes → Bytes) : UnimplementedTraceOk .server (srun P sign) := by
  intro n hn
  have : unimplementedSent (sentMsgs ((srun P sign).take n)) = [] := by
    have hl : n ≤ 17 := hn
    have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨
        n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl <;> rfl
  rw [this]
  exact List.nil_prefix

/-! ## The server's own rules -/

/-- The server's environment: its account policy, the "ssh-userauth"
service, and the "session" channel type. -/
def envS (P : Prims) : Env where
  P := P
  auth := policy
  capabilities := ⟨fun _ => true, fun _ => true, fun _ => true, fun _ => true, fun _ => true, fun _ => true⟩
  ownLimits := defaultPeerLimits
  peerIndicated := none
  identMode := .strict
  services := fun _ n => n == serviceUserauth
  globalSupported := fun _ => false
  chanSupported := fun _ => false
  knownChanType := fun n => n == nm "session"
  multiStep := fun _ => false

theorem authReqs_srun (P : Prims) (sign : Bytes → Bytes) :
    authRequestsRecv (srun P sign) = [(8, user, serviceConnection, .methodNone)] := rfl

theorem authFinals_srun (P : Prims) (sign : Bytes → Bytes) :
    authFinalsSent (srun P sign) = [(9, .userauthSuccess)] := rfl

/-- RFC 4252 §5.2: the user needs no method, so "none" succeeds. -/
theorem none_succeeds (Pr : Prims) (sid : Bytes) :
    MethodReplyAllowed Pr policy sid [] user serviceConnection .methodNone .userauthSuccess := by
  refine ⟨fun _ => ⟨by decide, by decide⟩, ?_⟩
  show (if _ then _ else _)
  rw [WireProps.ite_pos' ⟨⟨by decide, by decide⟩, rfl⟩]

theorem serverAuth_with (Pr : Prims) (P : Prims) (sign : Bytes → Bytes) (sid : Bytes) (n : Nat) (hn : 10 ≤ n) :
    ServerAuthTraceWith Pr policy sid ((srun P sign).take n) [.reply 9 .userauthSuccess] := by
  have hreq : authRequestsRecv ((srun P sign).take n) = [(8, user, serviceConnection, .methodNone)] := by
    have : n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ 17 ≤ n := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
    all_goals try rfl
    rw [List.take_of_length_le (by simp [srun]; omega)]; rfl
  have hfin : authFinalsSent ((srun P sign).take n) = [(9, .userauthSuccess)] := by
    have : n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ 17 ≤ n := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
    all_goals try rfl
    rw [List.take_of_length_le (by simp [srun]; omega)]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hreq]; simp
  · rw [hfin]; rfl
  · intro k p m hk
    rcases k with _ | k
    · simp only [List.getElem?_cons_zero, Option.some.injEq, AuthOutcome.reply.injEq] at hk
      obtain ⟨rfl, rfl⟩ := hk
      rw [hreq]
      exact ⟨8, user, serviceConnection, .methodNone, rfl, by decide, fun q' u' s' a' h => by simp at h⟩
    · simp at hk
  · intro k hk; rcases k with _ | k <;> simp at hk
  · intro k hk; rcases k with _ | k <;> simp at hk
  · rw [hreq]
    refine ⟨⟨some (user, serviceConnection), [methodName .methodNone], true⟩, ?_, trivial⟩
    refine ⟨by decide, ?_⟩
    simp only [AuthState.start, Bool.false_eq_true, ↓reduceIte]
    refine ⟨none_succeeds Pr sid, ?_⟩
    simp

theorem serverAuth_ok (P : Prims) (sign : Bytes → Bytes) (sid : Bytes) :
    ServerAuthTraceOk P policy sid (srun P sign) := by
  refine ⟨[.reply 9 .userauthSuccess], ?_⟩
  have := serverAuth_with P P sign sid 17 (by decide)
  rwa [List.take_of_length_le (by simp [srun])] at this

theorem authGate_ok (P : Prims) (sign : Bytes → Bytes) :
    ServerAuthGateOk (srun P sign) (wrongGuessAt .server (srun P sign)) := by
  intro i s m h hi _ h80
  obtain ⟨hl, he⟩ := srun_get P sign i _ hi
  idx_cases i <;> simp only [srun, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
    Ev.recv.injEq, reduceCtorEq] at he
  all_goals first | omega | obtain ⟨rfl, rfl, rfl⟩ := he
  all_goals simp only [successRequestPos_srun]
  all_goals first
    | (simp [msgNum, encodeMsg] at h80; done)
    | simp

theorem banner_ok (P : Prims) (sign : Bytes → Bytes) : BannerTraceOk (srun P sign) := by
  intro j ms l h
  obtain ⟨hl, he⟩ := srun_get P sign j _ h
  idx_cases j <;> simp [srun] at he

theorem service_ok (P : Prims) (sign : Bytes → Bytes) : ServiceTraceOk (envS P).services (srun P sign) := by
  refine ⟨?_, ?_⟩
  · intro j nme h
    obtain ⟨hl, he⟩ := srun_get P sign j _ h
    idx_cases j <;> simp only [srun, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
      Ev.send.injEq, reduceCtorEq, Msg.serviceAccept.injEq] at he
    all_goals try omega
    subst he
    exact ⟨6, rfl, by decide, rfl⟩
  · intro k i nme hk hs
    have hreq : serviceRequestsRecv (srun P sign) = [(6, serviceUserauth)] := rfl
    rw [hreq] at hk
    rcases k with _ | k
    · simp at hk; obtain ⟨rfl, rfl⟩ := hk; exact absurd hs (by simp [envS])
    · simp at hk

theorem sigAlgs_ok (P : Prims) (sign : Bytes → Bytes) : ServerSigAlgsOk policy (srun P sign) := by
  intro j body exts value h
  obtain ⟨hl, he⟩ := srun_get P sign j _ h
  idx_cases j <;> simp [srun] at he

theorem publickey_ok : PublickeySupportedOk policy := rfl

theorem password_ok (P : Prims) : PasswordConvertedOk (envS P) := by
  intro u pw
  simp [envS, policy]

theorem dssBlob_ok : PublicKeyBlobOk (nm "ssh-dss") dssBlob := by
  unfold PublicKeyBlobOk
  rw [WireProps.ite_pos' rfl]
  exact ⟨23, 11, 4, 8, by decide⟩

theorem kS_ok : PublicKeyBlobOk hkName kS := by
  unfold PublicKeyBlobOk
  rw [WireProps.ite_neg' (by decide), WireProps.ite_neg' (by decide),
    WireProps.ite_pos' (c := hkName = nm "ssh-ed25519") rfl]
  exact ⟨pk, decodeHostKey_kS, rfl⟩

theorem hostKeyOffers_ok (P : Prims) (sign : Bytes → Bytes) : HostKeyOffersOk (sconn P sign) := by
  intro _ ki hki alg halg
  rw [show sentMsgs (sconn P sign).trace = recvList P sign from rfl] at hki
  simp only [recvList, List.mem_cons, List.mem_nil_iff, or_false] at hki
  rcases hki with h | h | h | h | h | h | h | h <;> cases h
  simp only [kiS, List.mem_singleton] at halg
  subst halg
  exact ⟨kS, rfl, kS_ok⟩

theorem hostKeysHeld_ok (P : Prims) (sign : Bytes → Bytes) : HostKeysHeldOk (sconn P sign) :=
  fun _ _ => ⟨dssBlob, by simp [sconn, hostKeysS]; decide, dssBlob_ok⟩

/-! ## Sending rules, the channel, and the rest -/

theorem capabilities_ok (P : Prims) (sign : Bytes → Bytes) :
    CapabilitiesOk ⟨fun _ => true, fun _ => true, fun _ => true, fun _ => true, fun _ => true, fun _ => true⟩
      (srun P sign) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro ki _
  simp

theorem kexWindow_ok (P : Prims) (sign : Bytes → Bytes) : KexWindowOk (sentMsgs (srun P sign)) := rfl
theorem beforeFirstKex_ok (P : Prims) (sign : Bytes → Bytes) : BeforeFirstKexOk (sentMsgs (srun P sign)) := rfl

theorem disconnect_ok (P : Prims) (sign : Bytes → Bytes) : DisconnectRule (srun P sign) := by
  constructor
  · intro i hi
    have : i < 17 := by
      rcases Nat.lt_or_ge i 17 with h | h
      · exact h
      · simp [isClosingAt, isDisconnectSendAt, List.getElem?_eq_none (show (srun P sign).length ≤ i from h)] at hi
    idx_cases i <;> simp_all [isClosingAt, isDisconnectSendAt, srun, isDisconnectMsg]
    omega
  · intro i s m h hi hd
    obtain ⟨hl, he⟩ := srun_get P sign i _ hi
    idx_cases i <;> simp_all [srun, isDisconnectMsg]
    omega

theorem authKeyBlobs_ok (P : Prims) (sign : Bytes → Bytes) : AuthKeyBlobsSendOk (srun P sign) := by
  intro m hm
  rw [sentMsgs_srun] at hm
  simp only [recvList, List.mem_cons, List.mem_nil_iff, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial

theorem indicator_ok (P : Prims) (sign : Bytes → Bytes) : IndicatorRoleOk .server (srun P sign) := by
  intro ki hki
  rw [sentMsgs_srun] at hki
  simp only [recvList, List.mem_cons, List.mem_nil_iff, or_false] at hki
  rcases hki with h | h | h | h | h | h | h | h <;> cases h
  show extInfoIndicator .client ∉ [kexName]
  decide

theorem extInfoSend_ok (P : Prims) (sign : Bytes → Bytes) : ExtInfoSendOk .server (srun P sign) := by
  intro j body h
  obtain ⟨hl, he⟩ := srun_get P sign j _ h
  idx_cases j <;> simp [srun] at he

theorem strictSend_ok (P : Prims) (sign : Bytes → Bytes) : StrictSendOk .server (srun P sign) := by
  intro h; rw [strict_off] at h; cases h

theorem serviceUse_ok (P : Prims) (sign : Bytes → Bytes) : ServiceUseTraceOk .server (srun P sign) := by
  intro i m h
  obtain ⟨hl, he⟩ := srun_get P sign i _ h
  idx_cases i <;> simp only [srun, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
    Ev.send.injEq, reduceCtorEq] at he
  all_goals first | omega | subst he
  all_goals refine ⟨fun hr => ?_, fun hr => ?_⟩
  all_goals first
    | (simp [msgNum, encodeMsg] at hr; done)
    | (simp [sentMsgs, srun]; done)
    | (simp only [reduceCtorEq, ↓reduceIte]
       right
       exact ⟨8, 4, user, .methodNone, .processed, rfl, rfl⟩)

/-- The session channel as the server sees it: its number 7, the client's 0,
confirmed at position 11. -/
def chanS : ChanInfo := ⟨7, 0, 11, win, maxPkt, win, maxPkt⟩

theorem srun_recv_open (P : Prims) (sign : Bytes → Bytes) (i sq : Nat) (c w mp : UInt32) (ty : ChanType)
    (h : Handling) (hi : (srun P sign)[i]? = some (Ev.recv sq (.channelOpen c w mp ty) h)) :
    i = 10 ∧ c = 0 ∧ w = win ∧ mp = maxPkt := by
  obtain ⟨hl, he⟩ := srun_get P sign _ _ hi
  idx_cases i <;> simp [srun] at he
  exact ⟨rfl, by simp_all, by simp_all, by simp_all⟩

theorem srun_send_confirm (P : Prims) (sign : Bytes → Bytes) (b : Nat) (r c w mp : UInt32) (d : Bytes)
    (hb : (srun P sign)[b]? = some (Ev.send (.channelOpenConfirmation r c w mp d))) :
    b = 11 ∧ r = 0 ∧ c = 7 ∧ w = win ∧ mp = maxPkt := by
  obtain ⟨hl, he⟩ := srun_get P sign _ _ hb
  idx_cases b <;> simp [srun] at he
  exact ⟨rfl, by simp_all, by simp_all, by simp_all, by simp_all⟩

theorem srun_no_recv_confirm (P : Prims) (sign : Bytes → Bytes) (b sq : Nat) (r c w mp : UInt32) (d : Bytes)
    (h : Handling) (hb : (srun P sign)[b]? = some (Ev.recv sq (.channelOpenConfirmation r c w mp d) h)) : False := by
  obtain ⟨hl, he⟩ := srun_get P sign _ _ hb
  idx_cases b <;> simp [srun] at he

theorem channelAt_srun (P : Prims) (sign : Bytes → Bytes) : ChannelAt (srun P sign) chanS :=
  Or.inr ⟨10, .session, 5, .processed, [], by decide, rfl, rfl, by
    intro i' s' w' m' ty' h' h1 h2; simp only [chanS] at h2; omega, rfl⟩

theorem channelAt_eq (P : Prims) (sign : Bytes → Bytes) (ci : ChanInfo) (h : ChannelAt (srun P sign) ci) :
    ci = chanS := by
  rcases h with ⟨i, ty, s, hh, d, hib, hi, -, hb, -⟩ | ⟨i, ty, s, hh, d, hib, hi, -, -, hb⟩
  · exact (srun_no_recv_confirm P sign _ _ _ _ _ _ _ _ hb).elim
  · obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ := srun_send_confirm P sign _ _ _ _ _ _ hb
    obtain ⟨-, -, hi3, hi4⟩ := srun_recv_open P sign _ _ _ _ _ _ _ hi
    obtain ⟨c, pc, b, sw, pm, ow, om⟩ := ci
    simp only at hb1 hb2 hb3 hb4 hb5 hi3 hi4
    subst hb1 hb2 hb3 hb4 hb5 hi3 hi4
    rfl

theorem lifeEnd_srun (P : Prims) (sign : Bytes → Bytes) : lifeEnd (srun P sign) chanS = 16 := rfl

theorem chanOpenAt_iff (P : Prims) (sign : Bytes → Bytes) (ci : ChanInfo) (j : Nat) :
    ChanOpenAt (srun P sign) ci j ↔ ci = chanS ∧ 11 < j ∧ j < 16 := by
  constructor
  · rintro ⟨hc, h1, h2⟩
    have := channelAt_eq P sign ci hc
    subst this
    rw [lifeEnd_srun] at h2
    exact ⟨rfl, h1, h2⟩
  · rintro ⟨rfl, h1, h2⟩
    exact ⟨channelAt_srun P sign, h1, by rw [lifeEnd_srun]; exact h2⟩

theorem sent_sub (P : Prims) (sign : Bytes → Bytes) (es : List Ev) (h : ∀ e ∈ es, e ∈ srun P sign) :
    ∀ m ∈ sentMsgs es, m ∈ recvList P sign := by
  intro m hm
  simp only [sentMsgs, List.mem_filterMap] at hm
  obtain ⟨e, he, hem⟩ := hm
  have := h e he
  split at hem
  · cases hem
    rw [← sentMsgs_srun P sign]
    simp only [sentMsgs, List.mem_filterMap]
    exact ⟨_, this, rfl⟩
  · cases hem

theorem mem_chanLife (P : Prims) (sign : Bytes → Bytes) (n : Nat) (c pc : UInt32) (b : Nat) :
    ∀ e ∈ chanLife ((srun P sign).take n) c pc b, e ∈ srun P sign := by
  intro e h
  exact List.mem_of_mem_take (List.mem_of_mem_drop (mem_untilClosed _ _ _ _ _ _ h))

theorem globalReplies_ok (P : Prims) (sign : Bytes → Bytes) :
    GlobalRepliesTraceOk (fun _ => false) (srun P sign) := by
  intro n _
  have : globalReplies (sentMsgs ((srun P sign).take n)) = [] := by
    unfold globalReplies
    rw [List.filter_eq_nil_iff]
    intro m hm
    have := sent_sub P sign _ (fun _ h => List.mem_of_mem_take h) m hm
    simp only [recvList, List.mem_cons, List.mem_nil_iff, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  rw [GlobalRepliesOk, this]
  exact ⟨Nat.zero_le _, fun i r m _ hm => by simp at hm⟩

theorem chanReplies_ok (P : Prims) (sign : Bytes → Bytes) :
    ChanRepliesTraceOk (fun _ => false) (srun P sign) := by
  intro ci _ n _ _
  have : chanRepliesIn (chanLife ((srun P sign).take n) ci.c ci.pc ci.b) ci.pc = [] := by
    unfold chanRepliesIn
    rw [List.filter_eq_nil_iff]
    intro m hm
    have := sent_sub P sign _ (mem_chanLife P sign n _ _ _) m hm
    simp only [recvList, List.mem_cons, List.mem_nil_iff, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  rw [ChanRepliesOk, this]
  exact ⟨Nat.zero_le _, fun i q m _ hm => by simp [chanReplies] at hm⟩

theorem openReplies_ok (P : Prims) (sign : Bytes → Bytes) :
    OpenRepliesTraceOk (envS P).knownChanType (srun P sign) := by
  intro j m r h ho hr
  obtain ⟨hl, he⟩ := srun_get P sign j _ h
  idx_cases j <;> simp only [srun, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
    Ev.send.injEq, reduceCtorEq] at he
  all_goals first | omega | (subst he; simp [isOpenReply] at ho; done) | subst he
  simp only [chanRecipient, Option.some.injEq] at hr
  subst hr
  refine ⟨10, 5, win, maxPkt, .session, by decide, rfl, ?_, ?_⟩
  · intro k m' h1 h2; omega
  · exact ⟨rfl, rfl, rfl, trivial⟩

theorem chanSend_ok (P : Prims) (sign : Bytes → Bytes) : ChanSendOk (srun P sign) := by
  intro j m r h hr ho
  obtain ⟨hl, he⟩ := srun_get P sign j _ h
  idx_cases j <;> simp only [srun, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
    Ev.send.injEq, reduceCtorEq] at he
  all_goals first | omega | subst he
  all_goals try (simp [chanRecipient] at hr; done)
  all_goals try (simp [isOpenReply] at ho; done)
  · simp only [chanRecipient, Option.some.injEq] at hr; subst hr
    refine ⟨chanS, (chanOpenAt_iff P sign _ _).mpr ⟨rfl, by decide, by decide⟩, rfl, fun _ => ?_, ?_⟩
    · refine ⟨by simp [sendWindowAt, lifeBefore, srun, chanS, win, dataLen, hello, nm], by decide, ?_⟩
      intro e he; simp [lifeBefore, srun, chanS] at he; subst he; simp
    · intro k hk; cases hk
  · simp only [chanRecipient, Option.some.injEq] at hr; subst hr
    refine ⟨chanS, (chanOpenAt_iff P sign _ _).mpr ⟨rfl, by decide, by decide⟩, rfl, fun hd => ?_, ?_⟩
    · simp [isDataMsg] at hd
    · intro k hk; cases hk

theorem chanNumber_ok (P : Prims) (sign : Bytes → Bytes) : ChanNumberOk (srun P sign) := by
  intro j m c h hc
  obtain ⟨hl, he⟩ := srun_get P sign j _ h
  idx_cases j <;> simp only [srun, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
    Ev.send.injEq, reduceCtorEq] at he
  all_goals first | omega | subst he
  all_goals try (simp [localNumberOf] at hc; done)
  refine ⟨fun ci hci => ?_, ?_⟩
  · have := (chanOpenAt_iff P sign _ _).mp hci; omega
  · rintro ⟨i, w, mp, ty, hi, hie, -⟩
    obtain ⟨hl2, he2⟩ := srun_get P sign i _ hie
    idx_cases i <;> simp [srun] at he2

theorem recvNewkeys_take (P : Prims) (sign : Bytes → Bytes) (j : Nat) (hj : 6 ≤ j) :
    (recvPositions ((sconn P sign).trace.take j) isNewkeysMsg).length = 1 := by
  have : j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨
      j = 16 ∨ 17 ≤ j := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
  all_goals try rfl
  rw [List.take_of_length_le (by simp [sconn, srun]; omega)]
  rfl

theorem maxPacket_ok (P : Prims) (sign : Bytes → Bytes) :
    MaxPacketAdvertTraceOk P [kexOut P] defaultPeerLimits (sconn P sign) := by
  have hadv : MaxPacketAdvertOk P defaultPeerLimits epoch1 maxPkt.toNat :=
    maxPacketAdvert_none P epoch1 (epoch1_framing P) rfl _ (by decide)
  constructor
  · intro j m mp h ha
    obtain ⟨hl, he⟩ := srun_get P sign j _ h
    idx_cases j <;> simp only [srun, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
      Ev.send.injEq, reduceCtorEq] at he
    all_goals first | omega | subst he
    all_goals try (simp [advertisedMax] at ha; done)
    simp only [advertisedMax, Option.some.injEq] at ha
    subst ha
    refine ⟨epoch1, ?_, hadv⟩
    dsimp only
    rw [recvNewkeys_take P sign 11 (by decide)]
    exact epochAt_one P _
  · intro ci hc j s hb _ _ hs
    have := channelAt_eq P sign ci hc
    subst this
    dsimp only at hs
    rw [recvNewkeys_take P sign j (by simp [chanS] at hb; omega), epochAt_one] at hs
    cases hs
    exact hadv

theorem channelOutcomes_ok (P : Prims) (sign : Bytes → Bytes) :
    ChannelOutcomesOk (fun _ => false) (fun _ => false) (srun P sign) [] :=
  ⟨rfl, fun i ok h => by simp at h⟩

theorem programOutcomes_ok (P : Prims) (sign : Bytes → Bytes) : ProgramOutcomesOk (srun P sign) [] := by
  intro ci _; simp

theorem terminal_ok (P : Prims) (sign : Bytes → Bytes) :
    TerminalTraceOk (srun P sign) [] (fun _ _ => (none, none)) := by
  intro ci _ i _ _
  split <;> simp

theorem globalOutcomes_ok (P : Prims) (sign : Bytes → Bytes) :
    GlobalOutcomesOk (fun _ => false) (fun _ _ _ => false) (srun P sign) [] :=
  ⟨rfl, fun o h => by simp at h⟩

theorem forwardSend_ok (P : Prims) (sign : Bytes → Bytes) : ForwardSendOk (fun _ => []) (srun P sign) [] := by
  intro j c w mp a p oa op h
  obtain ⟨hl, he⟩ := srun_get P sign j _ h
  idx_cases j <;> simp [srun] at he

theorem x11Send_ok (P : Prims) (sign : Bytes → Bytes) : X11SendOk (srun P sign) [] [] :=
  ⟨rfl, fun j i h => by simp at h⟩

/-! ## The whole connection -/

theorem server_connOk (P : Prims) (sign : Bytes → Bytes) (h : PrimsOk P sign) :
    ConnOk (envS P) (sconn P sign) (readBytes P sign) (sentBytes P) := by
  unfold ConnOk
  dsimp only
  have hk : (sconn P sign).kexOutputs (envS P).P = [kexOut P] := kexOutputs_srun P sign
  rw [hk]
  refine ⟨identLine identS, recvWire P sign, sendWire P, rfl, ⟨[], Or.inl ⟨identS_valid, by simp, by simp [sconn]⟩⟩,
    ?_, ?_, ⟨by simp [envS, defaultPeerLimits], by simp [envS, defaultPeerLimits]⟩,
    recvMatches_ok P sign h, capabilities_ok P sign, maySend_ok P sign h,
    authKeyBlobs_ok P sign, kexWindow_ok P sign, beforeFirstKex_ok P sign, disconnect_ok P sign,
    handling_ok P sign, unimplemented_ok P sign, kexOrder_ok P sign,
    fun k => ⟨ownGuess_ok P sign k, peerGuess_ok P sign k, negFail_ok P sign k, dh_ok P sign h k,
      ecdh_ok P sign k, gex_ok P sign k⟩,
    randomness_ok P sign h, newkeysReady_ok P sign, hostKeyOffers_ok P sign, ?_, ?_,
    Or.inl (Or.inl ⟨16, rfl⟩), serviceUse_ok P sign,
    fun _ => ⟨serverAuth_ok P sign _, authGate_ok P sign, banner_ok P sign, service_ok P sign,
      sigAlgs_ok P sign, publickey_ok, password_ok P⟩,
    (fun hs => by cases hs),
    globalReplies_ok P sign, chanReplies_ok P sign, openReplies_ok P sign, chanSend_ok P sign,
    chanNumber_ok P sign, maxPacket_ok P sign, channelOutcomes_ok P sign, programOutcomes_ok P sign,
    terminal_ok P sign, globalOutcomes_ok P sign, forwardSend_ok P sign, x11Send_ok P sign,
    seqNoWrap_small _ (by simp [sconn, sentMsgs_srun, recvList]), ?_, strictSend_ok P sign,
    extInfoSend_ok P sign, indicator_ok P sign, hostKeysHeld_ok P sign⟩
  · show PeerIdentOk .server .strict (identLine identC ++ sendWire P) identC (sendWire P)
    simp only [PeerIdentOk, WireProps.recvClientIdent_identLine _ _ _ identC_valid]
    simp
  · intro hw
    simp [sendWire, sendPayloads, sentList, packetOf, unencryptedPacket] at hw
  · exact sendDirection_ok P sign h
  · rw [discarded_nil]
    exact ⟨sendWire P, [], by simp, recvDirection_wire P h.cookie⟩
  · rw [discarded_nil]
    exact seqNoWrap_small _ (by simp [sconn, sendPayloads, sentList])

/-- The two ends meet: what the server sends is what the client reads, and
what the client sends is what the server reads; the bytes in each direction
carry exactly the messages the other side records receiving. -/
theorem ends_meet (P : Prims) (sign : Bytes → Bytes) :
    (sentMsgs (sconn P sign).trace).map encodeMsg = (conn P sign).recvPayloads ∧
    (sentMsgs (conn P sign).trace).map encodeMsg = (sconn P sign).recvPayloads ∧
    recvMsgs (sconn P sign).trace = sentMsgs (conn P sign).trace ∧
    recvMsgs (conn P sign).trace = sentMsgs (sconn P sign).trace :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## The party that runs the server side -/

def serverBase (P : Prims) (sign : Bytes → Bytes) : Party where
  traces := (· <+: srun P sign)
  blocks := fun t => ∃ n s m h, t = (srun P sign).take n ∧ (srun P sign)[n]? = some (Ev.recv s m h)

theorem srun_take_succ (P : Prims) (sign : Bytes → Bytes) (n : Nat) (e : Ev)
    (h : (srun P sign)[n]? = some e) : (srun P sign).take n ++ [e] = (srun P sign).take (n + 1) := by
  have hl : n < (srun P sign).length := by
    rcases Nat.lt_or_ge n (srun P sign).length with h1 | h1
    · exact h1
    · rw [List.getElem?_eq_none h1] at h; cases h
  have he : (srun P sign)[n] = e := by
    rw [List.getElem?_eq_getElem hl] at h; exact Option.some.inj h
  rw [← he, List.take_concat_get']

theorem serverBase_wf (P : Prims) (sign : Bytes → Bytes) : (serverBase P sign).Wf := by
  constructor
  · rintro t ⟨n, s, m, h, rfl, hn⟩
    refine ⟨List.take_prefix _ _, s, m, h, ?_⟩
    show _ <+: _
    rw [srun_take_succ P sign n _ hn]
    exact List.take_prefix _ _
  · intro t ht hopen
    have heq := prefix_take t _ ht
    have hlen : t.length ≤ 17 := ht.length_le
    generalize hn : t.length = n at heq hlen
    subst heq
    rcases Nat.lt_or_ge n 17 with hl | hl
    · have hget : (srun P sign)[n]? = some ((srun P sign)[n]'hl) := List.getElem?_eq_getElem hl
      have hs := srun_take_succ P sign n _ hget
      generalize (srun P sign)[n]'hl = e at hget hs
      cases e with
      | send m => exact Or.inr (Or.inl ⟨m, by show _ <+: _; rw [hs]; exact List.take_prefix _ _⟩)
      | recv s m h => exact Or.inl ⟨n, s, m, h, rfl, hget⟩
      | closed => exact Or.inr (Or.inr (by show _ <+: _; rw [hs]; exact List.take_prefix _ _))
    · have : n = 17 := by omega
      subst this
      exfalso
      exact hopen Ev.closed (by simp [srun])

theorem serverBase_noRun (P : Prims) (sign : Bytes → Bytes) (r : Nat → Ev) : ¬ Run (serverBase P sign) r := by
  intro hr
  have := (hr 18).length_le
  simp [runPrefix, srun] at this

theorem serverBase_obliged (P : Prims) (sign : Bytes → Bytes) (o : Obligation)
    (h : ∀ n s m hh, (srun P sign)[n]? = some (Ev.recv s m hh) → ∀ i, o.owed ((srun P sign).take n) i →
      o.met ((srun P sign).take n) i) :
    Obliged (serverBase P sign) o := by
  constructor
  · rintro t ⟨⟨n, s, m, hh, rfl, hn⟩, -⟩ i hi
    exact h n s m hh hn i hi
  · intro r hr; exact absurd hr (serverBase_noRun P sign r)

theorem prefix_event (P : Prims) (sign : Bytes → Bytes) (n i : Nat) (e : Ev)
    (h : ((srun P sign).take n)[i]? = some e) : i < n ∧ i < 17 ∧ e = (srun P sign)[i]?.getD .closed := by
  have hin : i < n := by
    rcases Nat.lt_or_ge i n with h1 | h1
    · exact h1
    · rw [List.getElem?_eq_none (by simp; omega)] at h; cases h
  rw [List.getElem?_take, WireProps.ite_pos' hin] at h
  exact ⟨hin, srun_get P sign i e h⟩

theorem wait_positions (P : Prims) (sign : Bytes → Bytes) (n s : Nat) (m : Msg) (hh : Handling)
    (h : (srun P sign)[n]? = some (Ev.recv s m hh)) :
    n = 1 ∨ n = 2 ∨ n = 5 ∨ n = 6 ∨ n = 8 ∨ n = 10 ∨ n = 12 ∨ n = 14 := by
  obtain ⟨hl, he⟩ := srun_get P sign _ _ h
  idx_cases n <;> simp [srun] at he <;> omega

theorem ownKexinit_take (P : Prims) (sign : Bytes → Bytes) (n k : Nat) (ki : KexInit)
    (h : ownKexinit ((srun P sign).take n) k = some ki) : k = 0 ∧ ki = kiS P := by
  unfold ownKexinit sentMsgs at h
  have hp := filterMap_take_prefix (fun e => match e with | Ev.send m => some m | _ => none) (srun P sign) n
  have h2 := getElem?_of_prefix (List.IsPrefix.filterMap kexinitOf hp) h
  have : ((srun P sign).filterMap (fun e => match e with | Ev.send m => some m | _ => none)).filterMap
      kexinitOf = [kiS P] := rfl
  rw [this] at h2
  rcases k with _ | k
  · simp at h2; exact ⟨rfl, h2.symm⟩
  · simp at h2

/-- The server sends no guessed packet, so every message it sent in its
window counts. -/
theorem methodSentIn_take (P : Prims) (sign : Bytes → Bytes) (n k : Nat) :
    methodSentIn .server ((srun P sign).take n) k =
      match ownWindow ((srun P sign).take n) k with
      | some w => sentIn ((srun P sign).take n) w
      | none => [] := by
  have hg : ownGuessWrong .server ((srun P sign).take n) k = false := by
    unfold ownGuessWrong
    split
    · rename_i ko c s ho hp
      obtain ⟨-, rfl⟩ := ownKexinit_take P sign n k ko ho
      rfl
    · rfl
  unfold methodSentIn
  rw [hg]
  rfl

theorem peerKexinit_take (P : Prims) (sign : Bytes → Bytes) (n k sq : Nat) (ki : KexInit)
    (h : peerKexinit ((srun P sign).take n) k = some (sq, ki)) : k = 0 ∧ ki = kiC P := by
  unfold peerKexinit recvSeqMsgs at h
  have hp := filterMap_take_prefix (fun e => match e with | Ev.recv s m _ => some (s, m) | _ => none)
    (srun P sign) n
  have h2 := getElem?_of_prefix (List.IsPrefix.filterMap
    (fun (p : Nat × Msg) => (kexinitOf p.2).map (fun ki => (p.1, ki))) hp) h
  have : ((srun P sign).filterMap (fun e => match e with | Ev.recv s m _ => some (s, m) | _ => none)).filterMap
      (fun (p : Nat × Msg) => (kexinitOf p.2).map (fun ki => (p.1, ki))) = [(0, kiC P)] := rfl
  rw [this] at h2
  rcases k with _ | k
  · simp at h2; exact ⟨rfl, h2.2.symm⟩
  · simp at h2

theorem negAt_take (P : Prims) (sign : Bytes → Bytes) (n k : Nat) (r : Except NegotiationFailure Negotiated)
    (h : negAt .server ((srun P sign).take n) k = some r) : k = 0 ∧ r = .ok neg := by
  unfold negAt kexPairMsgs at h
  cases ho : ownKexinit ((srun P sign).take n) k with
  | none => simp [ho] at h
  | some ki =>
    cases hp : peerKexinit ((srun P sign).take n) k with
    | none => simp [ho, hp] at h
    | some pq =>
      obtain ⟨sq, kp⟩ := pq
      obtain ⟨rfl, rfl⟩ := ownKexinit_take P sign n k ki ho
      obtain ⟨-, rfl⟩ := peerKexinit_take P sign n 0 sq kp hp
      simp [ho, hp] at h
      exact ⟨rfl, by rw [← h, negotiate_ok']⟩

theorem recvPositions_take' (P : Prims) (sign : Bytes → Bytes) (n : Nat) (p : Msg → Bool) :
    recvPositions ((srun P sign).take n) p <+: recvPositions (srun P sign) p := by
  unfold recvPositions indexed
  rw [indexedFrom_take]
  exact filterMap_take_prefix _ _ _

theorem sendPositions_take (P : Prims) (sign : Bytes → Bytes) (n : Nat) (p : Msg → Bool) :
    sendPositions ((srun P sign).take n) p <+: sendPositions (srun P sign) p := by
  unfold sendPositions indexed
  rw [indexedFrom_take]
  exact filterMap_take_prefix _ _ _

theorem ownWindow_take (P : Prims) (sign : Bytes → Bytes) (n k : Nat) (w : Nat × Nat)
    (h : ownWindow ((srun P sign).take n) k = some w) : k = 0 := by
  unfold ownWindow at h
  cases hk : (sendPositions ((srun P sign).take n) isKexinitMsg)[k]? with
  | none => rw [hk] at h; cases h
  | some x =>
    have := getElem?_of_prefix (sendPositions_take P sign n isKexinitMsg) hk
    rw [sendPositions_kexinit_srun] at this
    rcases k with _ | k
    · rfl
    · simp at this

/-- Membership in a filterMap over the indexed trace gives the event. -/
theorem indexed_event (t : Trace) {β : Type} (f : Nat × Ev → Option β) (b : β) (h : b ∈ (indexed t).filterMap f) :
    ∃ i e, t[i]? = some e ∧ f (i, e) = some b := by
  rw [List.mem_filterMap] at h
  obtain ⟨⟨i, e⟩, hm, hf⟩ := h
  exact ⟨i, e, mem_indexed_get _ _ _ hm, hf⟩

theorem sendKexinit_take (P : Prims) (sign : Bytes → Bytes) (n : Nat) :
    (sendPositions ((srun P sign).take n) isKexinitMsg).length ≤ 1 := by
  have := (sendPositions_take P sign n isKexinitMsg).length_le
  rw [sendPositions_kexinit_srun] at this
  simpa using this

/-- From an obligation's trigger event, the position and message: the
event at `i` of a prefix is the session's event at `i`. -/
theorem trig (P : Prims) (sign : Bytes → Bytes) (n i : Nat) (e : Ev)
    (h : ((srun P sign).take n)[i]? = some e) : i < n ∧ (srun P sign)[i]? = some e := by
  obtain ⟨hin, -, -⟩ := prefix_event P sign n i e h
  refine ⟨hin, ?_⟩
  rw [List.getElem?_take, WireProps.ite_pos' hin] at h
  exact h

theorem sobl0 (P : Prims) (sign : Bytes → Bytes) : Obliged (serverBase P sign) (initialKexinitObligation) := by
  -- initialKexinitObligation: the KEXINIT went first
  apply serverBase_obliged
  intro n s m hh hn i hi
  have : 1 ≤ n := by
    rcases wait_positions P sign _ _ _ _ hn with h | h | h | h | h | h | h | h <;> omega
  show sendPositions _ _ ≠ []
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [srun, List.take_succ_cons]
  simp [sendPositions, indexed, indexedFrom, isKexinitMsg]

theorem sobl1 (P : Prims) (sign : Bytes → Bytes) : Obliged (serverBase P sign) (unimplementedObligation .server) := by
  -- unimplementedObligation
  apply serverBase_obliged
  intro n s m hh hn i hi
  obtain ⟨s', n', b, he, -⟩ := hi
  obtain ⟨-, he'⟩ := trig P sign _ _ _ he
  obtain ⟨hl, he''⟩ := srun_get P sign _ _ he'
  idx_cases i <;> simp [srun] at he''

theorem sobl2 (P : Prims) (sign : Bytes → Bytes) : Obliged (serverBase P sign) (kexinitObligation) := by
  -- kexinitObligation: the client's KEXINIT came after the server's
  apply serverBase_obliged
  intro n s m hh hn i hi
  obtain ⟨s', k, he, hle⟩ := hi
  obtain ⟨hin, he'⟩ := trig P sign _ _ _ he
  obtain ⟨hl, he''⟩ := srun_get P sign _ _ he'
  idx_cases i <;> simp [srun] at he''
  rw [List.take_take, Nat.min_eq_left (by omega)] at hle
  simp [sendPositions, recvPositions, indexed, indexedFrom, srun, isKexinitMsg] at hle

theorem sobl3 (P : Prims) (sign : Bytes → Bytes) : Obliged (serverBase P sign) (guessedPacketObligation) := by
  -- guessedPacketObligation
  apply serverBase_obliged
  intro n s m hh hn i hi
  obtain ⟨ki, he, hf⟩ := hi
  obtain ⟨-, he'⟩ := trig P sign _ _ _ he
  obtain ⟨hl, he''⟩ := srun_get P sign _ _ he'
  idx_cases i <;> simp [srun] at he''
  subst he''; cases hf

theorem sobl4 (P : Prims) (sign : Bytes → Bytes) : Obliged (serverBase P sign) (negotiationObligation .server) := by
  -- negotiationObligation
  apply serverBase_obliged
  intro n s m hh hn i hi
  obtain ⟨k, f, -, hneg⟩ := hi
  obtain ⟨-, hr⟩ := negAt_take P sign _ _ _ hneg
  cases hr

theorem sobl5 (P : Prims) (sign : Bytes → Bytes) : Obliged (serverBase P sign) (dhInitObligation .server) := by
  -- dhInitObligation: the client's
  apply serverBase_obliged
  intro n s m hh hn i hi
  exact absurd hi.1 (by decide)

theorem sobl6 (P : Prims) (sign : Bytes → Bytes) : Obliged (serverBase P sign) (authGateObligation .server) := by
  -- authGateObligation: nothing is refused
  apply serverBase_obliged
  intro n s m hh hn i hi
  obtain ⟨-, s', m', he⟩ := hi
  obtain ⟨-, he'⟩ := trig P sign _ _ _ he
  obtain ⟨hl, he''⟩ := srun_get P sign _ _ he'
  idx_cases i <;> simp [srun] at he''

theorem sobl7 (P : Prims) (sign : Bytes → Bytes) : Obliged (serverBase P sign) (strictKexObligation) := by
  -- strictKexObligation: nothing is refused
  apply serverBase_obliged
  intro n s m hh hn i hi
  obtain ⟨s', m', he⟩ := hi
  obtain ⟨-, he'⟩ := trig P sign _ _ _ he
  obtain ⟨hl, he''⟩ := srun_get P sign _ _ he'
  idx_cases i <;> simp [srun] at he''

theorem sobl8 (P : Prims) (sign : Bytes → Bytes) : Obliged (serverBase P sign) (dhReplyObligation .server) := by
  -- dhReplyObligation: KEXDH_REPLY follows the processed KEXDH_INIT
  apply serverBase_obliged
  intro n s m hh hn i hi
  obtain ⟨-, k, w, hw, hinit⟩ := hi
  have hk0 : k = 0 := by
    unfold peerWindow at hw
    cases hk : (recvPositions ((srun P sign).take n) isKexinitMsg)[k]? with
    | none => rw [hk] at hw; cases hw
    | some x =>
      have := getElem?_of_prefix (recvPositions_take' P sign n isKexinitMsg) hk
      rw [recvPositions_kexinit_srun] at this
      rcases k with _ | k
      · rfl
      · simp at this
  subst hk0
  -- the trigger is the KEXDH_INIT at 2, so the server has waited past it
  have h2 : i = 2 ∧ 2 < n := by
    rcases hinit with ⟨e, he⟩ | ⟨q, he⟩ | ⟨e, he⟩
    all_goals
      obtain ⟨j, ev, hj, hf⟩ := indexed_event _ _ _ he
      obtain ⟨hin, hj'⟩ := trig P sign _ _ _ hj
      obtain ⟨hl, he''⟩ := srun_get P sign _ _ hj'
      rcases ev with _ | ⟨s0, m0, h0⟩ | _ <;> try (simp at hf; done)
      rcases h0 with _ | _ | _ <;> try (simp at hf; done)
      cases m0 <;> try (simp at hf; done)
      simp only [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨-, rfl, -⟩ := hf
      idx_cases j <;> simp [srun] at he''
    exact ⟨rfl, hin⟩
  obtain ⟨rfl, h2n⟩ := h2
  rcases wait_positions P sign _ _ _ _ hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try omega
  all_goals
    simp [peerWindow, recvPositions, indexed, indexedFrom, srun, isKexinitMsg, isNewkeysMsg] at hw
    subst hw
    refine ⟨0, _, (0, 4), rfl, rfl, Or.inl ⟨⟨eC, ?_⟩, ?_⟩⟩
    · simp [processedInitsIn, recvPositions, indexed, indexedFrom, srun, isNewkeysMsg]
    · rw [sentRepliesIn, methodSentIn_take]
      simp [ownWindow, sendPositions, isKexinitMsg, isNewkeysMsg, sentIn, indexed, indexedFrom, srun]

theorem sobl9 (P : Prims) (sign : Bytes → Bytes) : Obliged (serverBase P sign) (newkeysObligation .server) := by
  -- newkeysObligation: NEWKEYS follows the sent KEXDH_REPLY
  apply serverBase_obliged
  intro n s m hh hn i hi k hd
  obtain ⟨w, hw, hr⟩ := hd
  have hk0 := ownWindow_take P sign n k w hw
  subst hk0
  have h3 : i = 3 ∧ 3 < n := by
    rcases hr with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    all_goals
      simp only [sentRepliesIn, sentEcdhRepliesIn, sentGexRepliesIn] at hr
      obtain ⟨⟨j, m0⟩, hm, hf⟩ := List.mem_filterMap.mp hr
      simp only [methodSentIn_take, hw, sentIn] at hm
      obtain ⟨⟨j', ev⟩, hm', hf'⟩ := List.mem_filterMap.mp hm
      have hj := mem_indexed_get _ _ _ hm'
      obtain ⟨hin, hj'⟩ := trig P sign _ _ _ hj
      obtain ⟨hl, he''⟩ := srun_get P sign _ _ hj'
      rcases ev with ⟨m1⟩ | _ | _ <;> try (simp at hf'; done)
      simp only [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at hf'
      obtain ⟨-, hjj, hmm⟩ := hf'
      rw [← hmm] at hf
      cases m1 <;> try (simp at hf; done)
      simp only [Option.some.injEq] at hf
      subst hf
      subst hjj
      show j' = 3 ∧ 3 < n
      idx_cases j' <;> simp [srun] at he''
      all_goals exact ⟨rfl, hin⟩
  obtain ⟨rfl, h3n⟩ := h3
  rcases wait_positions P sign _ _ _ _ hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try omega
  all_goals simp [sendPositions, indexed, indexedFrom, srun, isNewkeysMsg]

theorem sobl10 (P : Prims) (sign : Bytes → Bytes) : Obliged (serverBase P sign) (gexGroupObligation .server) := by
  -- gexGroupObligation: no group exchange
  apply serverBase_obliged
  intro n s m hh hn i hi
  obtain ⟨-, k, w, r, -, hm⟩ := hi
  obtain ⟨j, ev, hj, hf⟩ := indexed_event _ _ _ hm
  obtain ⟨hin, hj'⟩ := trig P sign _ _ _ hj
  obtain ⟨hl, he''⟩ := srun_get P sign _ _ hj'
  rcases ev with _ | ⟨s0, m0, h0⟩ | _ <;> try (simp at hf; done)
  rcases h0 with _ | _ | _ <;> try (simp at hf; done)
  cases m0 <;> try (simp at hf; done)
  all_goals idx_cases j <;> simp [srun] at he''

theorem sobl11 (P : Prims) (sign : Bytes → Bytes) : Obliged (serverBase P sign) (gexInitObligation .server) := by
  -- gexInitObligation: the client's
  apply serverBase_obliged
  intro n s m hh hn i hi
  exact absurd hi.1 (by decide)

theorem sobl12 (P : Prims) (sign : Bytes → Bytes) : Obliged (serverBase P sign) (serviceObligation .server) := by
  -- serviceObligation: SERVICE_ACCEPT follows the request
  apply serverBase_obliged
  intro n s m hh hn i hi
  obtain ⟨-, nm0, hm⟩ := hi
  obtain ⟨j, ev, hj, hf⟩ := indexed_event _ _ _ hm
  obtain ⟨hin, hj'⟩ := trig P sign _ _ _ hj
  obtain ⟨hl, he''⟩ := srun_get P sign _ _ hj'
  rcases ev with _ | ⟨s0, m0, h0⟩ | _ <;> try (simp at hf; done)
  rcases h0 with _ | _ | _ <;> try (simp at hf; done)
  cases m0 <;> try (simp at hf; done)
  simp only [Option.some.injEq, Prod.mk.injEq] at hf
  obtain ⟨rfl, rfl⟩ := hf
  idx_cases j <;> simp [srun] at he''
  obtain ⟨-, rfl⟩ := he''
  rcases wait_positions P sign _ _ _ _ hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try omega
  all_goals exact ⟨0, serviceUserauth, by simp [serviceRequestsRecv, indexed, indexedFrom, srun],
    by simp [serviceAcceptsOf, sentMsgs, srun]⟩

theorem authReqs_take (P : Prims) (sign : Bytes → Bytes) (n : Nat) :
    authRequestsRecv ((srun P sign).take n) <+: [(8, user, serviceConnection, .methodNone)] := by
  rw [← authReqs_srun P sign]
  unfold authRequestsRecv indexed
  rw [indexedFrom_take]
  exact filterMap_take_prefix _ _ _

theorem sobl13 (P : Prims) (sign : Bytes → Bytes) : Obliged (serverBase P sign) (authObligation .server P policy) := by
  apply serverBase_obliged
  intro n s m hh hn i hi
  obtain ⟨-, u, sv, a, hm⟩ := hi
  have hpre := authReqs_take P sign n
  have hmem := hpre.subset hm
  simp only [List.mem_singleton, Prod.mk.injEq] at hmem
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hmem
  have hne : authRequestsRecv ((srun P sign).take n) ≠ [] := List.ne_nil_of_mem hm
  have hlen : authRequestsRecv ((srun P sign).take n) = [(8, user, serviceConnection, .methodNone)] := by
    obtain ⟨t, ht⟩ := hpre
    cases h1 : authRequestsRecv ((srun P sign).take n) with
    | nil => exact absurd h1 hne
    | cons x xs =>
      rw [h1] at ht
      simp at ht
      rw [ht.1, ht.2.1]
  have h10 : 10 ≤ n := by
    rcases wait_positions P sign _ _ _ _ hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | omega | (exfalso; revert hlen; simp [authRequestsRecv, indexed, indexedFrom, srun])
  refine ⟨[], [.reply 9 .userauthSuccess], 0, user, serviceConnection, .methodNone,
    serverAuth_with P P sign [] n h10, by rw [hlen]; rfl, by simp⟩

theorem sobl14 (P : Prims) (sign : Bytes → Bytes) : Obliged (serverBase P sign) (globalObligation) := by
  -- globalObligation: no global request
  apply serverBase_obliged
  intro n s m hh hn i hi
  obtain ⟨s', r, he⟩ := hi
  obtain ⟨-, he'⟩ := trig P sign _ _ _ he
  obtain ⟨hl, he''⟩ := srun_get P sign _ _ he'
  idx_cases i <;> simp [srun] at he''

theorem sobl15 (P : Prims) (sign : Bytes → Bytes) : Obliged (serverBase P sign) (openObligation) := by
  -- openObligation: OPEN_CONFIRMATION follows the CHANNEL_OPEN
  apply serverBase_obliged
  intro n s m hh hn i hi
  obtain ⟨s', r, w, mp, ty, he⟩ := hi
  obtain ⟨hin, he'⟩ := trig P sign _ _ _ he
  obtain ⟨hl, he''⟩ := srun_get P sign _ _ he'
  idx_cases i <;> simp [srun] at he''
  obtain ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, -⟩ := he''
  rcases wait_positions P sign _ _ _ _ hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try omega
  all_goals exact ⟨5, 0, win, maxPkt, .session, 11, .channelOpenConfirmation 0 7 win maxPkt [], rfl,
    by decide, rfl, rfl, rfl⟩

theorem sobl16 (P : Prims) (sign : Bytes → Bytes) : Obliged (serverBase P sign) (chanRequestObligation) := by
  -- chanRequestObligation: no channel request
  apply serverBase_obliged
  intro n s m hh hn i hi
  obtain ⟨ci, s', q, -, he⟩ := hi
  obtain ⟨-, he'⟩ := trig P sign _ _ _ he
  obtain ⟨hl, he''⟩ := srun_get P sign _ _ he'
  idx_cases i <;> simp [srun] at he''

theorem sobl17 (P : Prims) (sign : Bytes → Bytes) : Obliged (serverBase P sign) (closeObligation) := by
  -- closeObligation: the CLOSE arrives last
  apply serverBase_obliged
  intro n s m hh hn i hi
  obtain ⟨ci, s', -, he⟩ := hi
  obtain ⟨hin, he'⟩ := trig P sign _ _ _ he
  obtain ⟨hl, he''⟩ := srun_get P sign _ _ he'
  have hn14 : n ≤ 14 := by
    rcases wait_positions P sign _ _ _ _ hn with h | h | h | h | h | h | h | h <;> omega
  idx_cases i <;> simp [srun] at he''
  all_goals omega

theorem sobl18 (P : Prims) (sign : Bytes → Bytes) : Obliged (serverBase P sign) (exitStatusObligation) := by
  -- exitStatusObligation: no exit status
  apply serverBase_obliged
  intro n s m hh hn i hi
  obtain ⟨ci, st, -, -, he⟩ := hi
  obtain ⟨-, he'⟩ := trig P sign _ _ _ he
  obtain ⟨hl, he''⟩ := srun_get P sign _ _ he'
  idx_cases i <;> simp [srun] at he''

theorem serverBase_prefixClosed (P : Prims) (sign : Bytes → Bytes) : AnyTime.PrefixClosed (serverBase P sign) :=
  fun t u h => (List.prefix_append t u).trans h

/-- The server: the session's server, which also reads every message of RFC
4253 §11 wherever it reads, handles it as §11 says, and then closes the
connection (`AnyTime.withNoise`). -/
def serverParty (P : Prims) (sign : Bytes → Bytes) : Party := AnyTime.withNoise .server (serverBase P sign)

theorem serverParty_live (P : Prims) (sign : Bytes → Bytes) :
    PartyLive .server P policy (serverParty P sign) := by
  have pc := serverBase_prefixClosed P sign
  have ob := fun o => AnyTime.withNoise_obliged (side := .server) pc o
  refine ⟨AnyTime.withNoise_wf pc (serverBase_wf P sign),
    AnyTime.withNoise_inFlight pc (fun t ht => by
      rw [prefix_take t _ ht]; exact sendKexinit_take P sign t.length), ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, AnyTime.withNoise_anyTime pc⟩
  all_goals apply ob
  exacts [sobl0 P sign, sobl1 P sign, sobl2 P sign, sobl3 P sign, sobl4 P sign, sobl5 P sign, sobl6 P sign, sobl7 P sign, sobl8 P sign, sobl9 P sign, sobl10 P sign, sobl11 P sign, sobl12 P sign, sobl13 P sign, sobl14 P sign, sobl15 P sign, sobl16 P sign, sobl17 P sign, sobl18 P sign]

/-! ## Both ends -/

theorem server_satisfies (P : Prims) (sign : Bytes → Bytes) (h : PrimsOk P sign) :
    ConnOk (envS P) (sconn P sign) (readBytes P sign) (sentBytes P) ∧
    PartyLive .server P policy (serverParty P sign) ∧ (serverParty P sign).traces (sconn P sign).trace :=
  ⟨server_connOk P sign h, serverParty_live P sign, Or.inl (List.prefix_refl _)⟩

/-- One SSH connection, both ends: the client meets `ConnOk` and `PartyLive`
with the bytes it sent and read, the server meets them with the same bytes the
other way round, and each side receives exactly the messages the other sent. -/
theorem session_satisfiable (P : Prims) (sign : Bytes → Bytes) (h : PrimsOk P sign) :
    ConnOk (envC P policy) (conn P sign) (sentBytes P) (readBytes P sign) ∧
    PartyLive .client P policy (clientParty P sign) ∧
    ConnOk (envS P) (sconn P sign) (readBytes P sign) (sentBytes P) ∧
    PartyLive .server P policy (serverParty P sign) ∧
    recvMsgs (sconn P sign).trace = sentMsgs (conn P sign).trace ∧
    recvMsgs (conn P sign).trace = sentMsgs (sconn P sign).trace :=
  ⟨client_connOk P sign policy h, clientParty_live P sign policy, server_connOk P sign h,
    serverParty_live P sign, (ends_meet P sign).2.2.1, (ends_meet P sign).2.2.2⟩

/-- With the witness primitives: real SHA-256 and Ed25519, 16 zero bytes per cookie. -/
theorem session_satisfiable_witness :
    ConnOk (envC witnessPrims policy) (conn witnessPrims witnessSign) (sentBytes witnessPrims) (readBytes witnessPrims witnessSign) ∧
    PartyLive .client witnessPrims policy (clientParty witnessPrims witnessSign) ∧
    ConnOk (envS witnessPrims) (sconn witnessPrims witnessSign) (readBytes witnessPrims witnessSign) (sentBytes witnessPrims) ∧
    PartyLive .server witnessPrims policy (serverParty witnessPrims witnessSign) ∧
    recvMsgs (sconn witnessPrims witnessSign).trace = sentMsgs (conn witnessPrims witnessSign).trace ∧
    recvMsgs (conn witnessPrims witnessSign).trace = sentMsgs (sconn witnessPrims witnessSign).trace :=
  session_satisfiable witnessPrims witnessSign witnessPrims_ok

end WitnessServer
end Ssh
