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


end WitnessServer
end Ssh
