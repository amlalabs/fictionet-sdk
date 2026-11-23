import SshHandshake

/-! # Liveness: a client that trusts the server's host key completes the key exchange

`dh_kex_completes` leaves open that the client refuses the server's
KEXDH_REPLY, which RFC 4253 §8 step 3 allows: "C verifies that K_S really is
the host key for S (e.g., using certificates or a local database)". Here the
client trusts the server's host keys, and that case goes away
(`dh_kex_completes_trusted`): after a finite time each side has sent NEWKEYS
and processed the other side's NEWKEYS, or a party has closed the
connection, or the first exchange negotiated no DH group method.

The client accepts a reply when K_S is trusted, f is in range and the
signature verifies on H = hash(V_C || V_S || I_C || I_S || K_S || e || f ||
K) as the client computes it. The server signed H as it computes it
(`ServerKexdhReplyOk`). The two agree when the two ends see the same
identification lines and KEXINIT payloads, the same e and f, and the same K.
So this theorem runs on the connection as it is below the messages (`Linked`,
RFC 4253 §4: a binary-transparent transport): at moments as late as one
likes, the payloads each side received are the encodings of the messages the
other side sent, in order (RFC 4253 §6), and each side's record of the
other's identification line is the line the other sent (§4.2). The two ends
use the same primitives up to the verifier's choice of the Ed25519 and Ed448
group equations (RFC 8032 §5.1.7, §5.2.7), which each end makes for itself:
the server's signature verifies under either (`SignatureSendOk`).

K agrees because (g^y mod p)^x mod p = (g^x mod p)^y mod p (`shared_agree`).

`Witness.trusted_premise_holds`: the witness session meets the premise. -/

namespace Ssh
namespace Handshake

open Liveness

/-! ## The connection below the messages -/

/-- RFC 4253 §8 step 3, "C verifies that K_S really is the host key for S":
the client trusts the host key the server holds for each host key algorithm
the client offers in a KEXINIT. -/
def TrustsHostKeys (cC cS : Conn) : Prop :=
  ∀ ki alg k, Msg.kexinit ki ∈ sentMsgs cC.trace → alg ∈ ki.hostKeyAlgs → cS.hostKeys alg = some k →
    cC.hostKeyTrusted k = true

/-- At moments as late as one likes, the client's and the server's
connections meet `ConnOk` (`Conforms`), each side's received payloads are the
encodings of the messages the other side sent, in order (RFC 4253 §4: "SSH
works over any 8-bit clean, binary-transparent transport"; §6: each packet
carries one payload), each side's record of the other's identification line
is the line the other sent (§4.2), and the two connections are related by
`R`. -/
def Linked (EC ES : Env) (R : Conn → Conn → Prop) {C S : Party} (x : Exec C S) : Prop :=
  ∀ n, ∃ m, n ≤ m ∧ ∃ cC cS sbC rbC sbS rbS,
    cC.side = .client ∧ cC.trace = x.client.tr m ∧ ConnOk EC cC sbC rbC ∧
    cS.side = .server ∧ cS.trace = x.server.tr m ∧ ConnOk ES cS sbS rbS ∧
    cC.recvPayloads <+: (sentMsgs cS.trace).map encodeMsg ∧
    cS.recvPayloads <+: (sentMsgs cC.trace).map encodeMsg ∧
    cC.peerIdent = cS.ownIdent ∧ cS.peerIdent = cC.ownIdent ∧ R cC cS

theorem Linked.client {EC ES : Env} {R : Conn → Conn → Prop} {C S : Party} {x : Exec C S}
    (h : Linked EC ES R x) : Conforms .client EC x.client := fun n => by
  obtain ⟨m, hm, cC, -, sbC, rbC, -, -, h1, h2, h3, -⟩ := h n
  exact ⟨m, hm, cC, sbC, rbC, h1, h2, h3⟩

theorem Linked.server {EC ES : Env} {R : Conn → Conn → Prop} {C S : Party} {x : Exec C S}
    (h : Linked EC ES R x) : Conforms .server ES x.server := fun n => by
  obtain ⟨m, hm, -, cS, -, -, sbS, rbS, -, -, -, h1, h2, h3, -⟩ := h n
  exact ⟨m, hm, cS, sbS, rbS, h1, h2, h3⟩

/-! ## The order of events across the connection -/

/-- A send at position p in one moment of a behaviour lies in the trace of
any moment at which more messages have been sent than before p. -/
theorem send_pos_lt {T : Party} (b : Behaviour T) {n n' p : Nat} {msg : Msg}
    (hp : (b.tr n)[p]? = some (.send msg))
    (hc : (sentMsgs ((b.tr n).take p)).length < (sentMsgs (b.tr n')).length) : p < (b.tr n').length := by
  have hpn := lt_of_getElem?_some hp
  rcases le_total n n' with hle | hle
  · exact lt_of_lt_of_le hpn (b.length_mono hle)
  · by_contra hlt
    have hp' := b.prefix_of_le hle
    have heq := List.prefix_iff_eq_take.mp hp'
    have hpre : b.tr n' <+: (b.tr n).take p := by
      conv_lhs => rw [heq]
      rw [show (b.tr n).take (b.tr n').length = ((b.tr n).take p).take (b.tr n').length by
        rw [List.take_take, Nat.min_eq_left (by omega)]]
      exact List.take_prefix _ _
    have := (sentMsgs_prefix hpre).length_le
    omega

/-- Two moments of a behaviour that both have position p agree before it. -/
theorem take_agree {T : Party} (b : Behaviour T) {n n' p : Nat} {e e' : Ev}
    (hp : (b.tr n)[p]? = some e) (hp' : (b.tr n')[p]? = some e') : (b.tr n').take p = (b.tr n).take p := by
  rcases le_total n n' with hle | hle
  · exact take_prefix_getElem? (b.prefix_of_le hle) hp
  · exact (take_prefix_getElem? (b.prefix_of_le hle) hp').symm

/-- A receive at position p in one moment of a behaviour is counted at any
moment whose trace has position p. -/
theorem recv_count_le {T : Party} (b : Behaviour T) {n n' p : Nat} {s : Nat} {msg : Msg} {hh : Handling}
    (hp : (b.tr n)[p]? = some (.recv s msg hh)) (hp' : p < (b.tr n').length) :
    (recvMsgs ((b.tr n).take p)).length + 1 ≤ (recvMsgs (b.tr n')).length := by
  have hpn := lt_of_getElem?_some hp
  have hget : (b.tr n')[p]? = some (.recv s msg hh) := by
    rw [← hp]; exact (b.get_agree hpn hp').symm
  rw [← take_agree b hp hget]
  have := recv_at hget
  have := (List.getElem?_eq_some_iff.mp this).1
  omega

/-- RFC 4253 §8 across the connection: the KEXDH_REPLY that answers a
KEXDH_INIT is received after that KEXDH_INIT was sent. Party `a` sent `mj` at
`j`; `b` received it at `i2`, and later sent `mr` at `jr`; `a` received `mr`
at `i`. Then `j < i`: when `a` first had position i, `b` had sent `mr`, so it
had received `mj`, so `a` had sent it. -/
theorem reply_after_init {A B : Party} (a : Behaviour A) (b : Behaviour B) (hab : Stream a b) (hba : Stream b a)
    {m1 j m2 i2 s2 m3 jr m i s : Nat} {mj mr : Msg} {hh2 hh : Handling}
    (hj : (a.tr m1)[j]? = some (.send mj))
    (hi2 : (b.tr m2)[i2]? = some (.recv s2 mj hh2))
    (hv2 : recvMsgs ((b.tr m2).take i2) = sentMsgs ((a.tr m1).take j))
    (hjr : (b.tr m3)[jr]? = some (.send mr)) (hlt : i2 < jr)
    (hi : (a.tr m)[i]? = some (.recv s mr hh))
    (hv : recvMsgs ((a.tr m).take i) = sentMsgs ((b.tr m3).take jr)) : j < i := by
  have him := lt_of_getElem?_some hi
  -- the moment at which a's trace first has position i
  obtain ⟨k0, -, -, hk0⟩ := a.attain 0 m (i + 1) (by rw [a.zero]; simp) (by rw [Nat.zero_add]; omega)
  -- a has received there one more message than b had sent before jr
  have hra := recv_count_le a hi (show i < (a.tr k0).length by omega)
  rw [hv] at hra
  have hS1 := (hba k0).length_le
  -- so b's trace there has position jr, hence position i2
  have hjr0 := send_pos_lt b hjr (show (sentMsgs ((b.tr m3).take jr)).length < (sentMsgs (b.tr k0)).length by omega)
  have hrb := recv_count_le b hi2 (show i2 < (b.tr k0).length by omega)
  rw [hv2] at hrb
  have hS2 := (hab k0).length_le
  -- so a's trace there has position j
  have hj0 := send_pos_lt a hj (show (sentMsgs ((a.tr m1).take j)).length < (sentMsgs (a.tr k0)).length by omega)
  rcases Nat.lt_or_ge j i with h | h
  · exact h
  · exfalso
    have hji : j = i := by omega
    subst hji
    have := a.get_agree (lt_of_getElem?_some hj) him
    rw [hj, hi] at this
    cases this

/-! ## Traces cut at a receive -/

theorem sendPositions_take {t : Trace} {p : Msg → Bool} {k x i : Nat} (h : (sendPositions t p)[k]? = some x)
    (hx : x < i) : (sendPositions (t.take i) p)[k]? = some x := by
  rw [sendPositions_get] at h ⊢
  obtain ⟨⟨m, hm, hpm⟩, hc⟩ := h
  refine ⟨⟨m, by rw [List.getElem?_take_of_lt hx]; exact hm, hpm⟩, ?_⟩
  rw [List.take_take, Nat.min_eq_left hx.le]
  exact hc

/-- The client's KEXDH_INIT of the first exchange, sent before position i,
counts in the trace cut at i. -/
theorem effectiveInits_take {t : Trace} {j i : Nat} {e : Int} (h : (j, e) ∈ effectiveInits .client t 0)
    (hji : j < i) (hk : (kexPairMsgs .client (t.take i) 0).isSome = true) :
    (j, e) ∈ effectiveInits .client (t.take i) 0 := by
  rw [mem_effectiveInits] at h ⊢
  obtain ⟨⟨a, b⟩, hw, hs, hg⟩ := (mem_methodSentIn _ _ _ _ _).mp h
  obtain ⟨hj, haj, hjb⟩ := (mem_sentIn _ _ _ _).mp hs
  simp only at haj hjb
  have hwa : (sendPositions t isKexinitMsg)[0]? = some a := by
    unfold ownWindow at hw
    cases ha : (sendPositions t isKexinitMsg)[0]? with
    | none => rw [ha] at hw; cases hw
    | some a' => rw [ha] at hw; simp at hw; rw [hw.1]
  have hb : ((sendPositions t isNewkeysMsg)[0]?).getD t.length = b := by
    unfold ownWindow at hw; rw [hwa] at hw; simp at hw; exact hw
  obtain ⟨b', hb'⟩ : ∃ b', b' = ((sendPositions (t.take i) isNewkeysMsg)[0]?).getD (t.take i).length := ⟨_, rfl⟩
  have hw' : ownWindow (t.take i) 0 = some (a, b') := by
    unfold ownWindow; rw [sendPositions_take hwa (by omega), hb']; rfl
  have hjb' : j < b' := by
    cases hn : (sendPositions (t.take i) isNewkeysMsg)[0]? with
    | none =>
      rw [hb', hn]
      simp only [Option.getD_none, List.length_take]
      have := lt_of_getElem?_some hj
      omega
    | some y =>
      have := sendPositions_get_prefix (List.take_prefix i t) _ hn
      rw [this] at hb
      simp only [Option.getD_some] at hb
      rw [hb', hn]
      simp only [Option.getD_some]
      omega
  refine (mem_methodSentIn _ _ _ _ _).mpr ⟨(a, b'), hw',
    (mem_sentIn _ _ _ _).mpr ⟨by rw [List.getElem?_take_of_lt hji]; exact hj, haj, hjb'⟩, ?_⟩
  intro hg'
  have hne := hg (by rw [ownGuessWrong_prefix (List.take_prefix i t) .client hk]; exact hg')
  cases hn : nextSend (t.take i) a with
  | none => simp
  | some r =>
    rw [nextSend_prefix (List.take_prefix i t) hn] at hne
    simpa using hne

/-- Both first KEXINITs are in the trace cut at i when this party's was sent
before i and the peer's was received before i. -/
theorem kexPair_take {t : Trace} {i aC : Nat} {kc ks : KexInit}
    (hpair : kexPairMsgs .client t 0 = some (kc, ks)) (ha : (sendPositions t isKexinitMsg)[0]? = some aC)
    (hka : t[aC]? = some (.send (.kexinit kc))) (hai : aC < i)
    (hk1 : 1 ≤ ((recvMsgs (t.take i)).filter isKexinitMsg).length) :
    kexPairMsgs .client (t.take i) 0 = some (kc, ks) := by
  rcases kexPairMsgs_take .client t i 0 with h | h
  · exfalso
    unfold kexPairMsgs at h
    have ho : ownKexinit (t.take i) 0 = some kc :=
      ownKexinit_of_first (sendPositions_take ha hai) (by rw [List.getElem?_take_of_lt hai]; exact hka)
    rw [ho] at h
    obtain ⟨m, hm, hkm⟩ := pos_of_count hk1
    have hm' : m ∈ (recvSeqMsgs (t.take i)).map Prod.snd := by rw [recvSeqMsgs_snd]; exact hm
    obtain ⟨⟨s', m'⟩, hsm, rfl⟩ := List.mem_map.mp hm'
    cases m' <;> simp [isKexinitMsg] at hkm
    rename_i k
    cases hp : peerKexinit (t.take i) 0 with
    | some q => rw [hp] at h; simp at h
    | none =>
      unfold peerKexinit at hp
      rw [List.getElem?_eq_none_iff] at hp
      have hnil := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hp)
      rw [List.filterMap_eq_nil_iff] at hnil
      have := hnil _ hsm
      simp [kexinitOf] at this
  · rw [h, hpair]

/-! ## The payloads of the KEXINITs -/

theorem peerKexinit_event {t : Trace} {sq : Nat} {kp : KexInit} (h : peerKexinit t 0 = some (sq, kp)) :
    ∃ (p : Nat) (hh : Handling), t[p]? = some (Ev.recv sq (.kexinit kp) hh) := by
  unfold peerKexinit at h
  have hm := List.mem_of_getElem? h
  obtain ⟨⟨s, m⟩, hsm, hf⟩ := List.mem_filterMap.mp hm
  cases m <;> simp [kexinitOf] at hf
  obtain ⟨rfl, rfl⟩ := hf
  unfold recvSeqMsgs at hsm
  obtain ⟨e, he, hfe⟩ := List.mem_filterMap.mp hsm
  cases e <;> simp at hfe
  obtain ⟨rfl, rfl⟩ := hfe
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp he
  exact ⟨p, _, hp⟩

/-- The payload of the peer's first KEXINIT, as this party received it, is
the encoding of the KEXINIT the peer sent, when the received payloads are the
encodings of the messages the peer sent. -/
theorem recvPayload_kexinit {c : Conn} (hR : RecvMatches c) {sender : List Msg}
    (hlink : c.recvPayloads <+: sender.map encodeMsg) (hst : recvMsgs c.trace <+: sender)
    {sq : Nat} {kp : KexInit} (h : peerKexinit c.trace 0 = some (sq, kp)) :
    c.recvPayloads[sq]? = some (encodeMsg (.kexinit kp)) := by
  obtain ⟨p, hh, hp⟩ := peerKexinit_event h
  have he := evs_at (fun (i, e) => match e with
    | .recv s m _ => some (i, s, m)
    | _ => none) (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) c.trace p sq _ hh hp
  obtain ⟨hs, q, hq, -⟩ := hR.1 _ p sq _ he
  have hr := recv_at hp
  rw [← hs] at hr hq
  have hs' : sender[sq]? = some (.kexinit kp) := Witness.getElem?_of_prefix hst hr
  have hq' : (sender.map encodeMsg)[sq]? = some q := Witness.getElem?_of_prefix hlink hq
  rw [List.getElem?_map, hs'] at hq'
  rw [hq]
  simp only [Option.map_some, Option.some.injEq] at hq'
  rw [hq']

theorem kexPayloads_linked {c : Conn} (hR : RecvMatches c) {sender : List Msg}
    (hlink : c.recvPayloads <+: sender.map encodeMsg) (hst : recvMsgs c.trace <+: sender)
    {ko kp : KexInit} {sq : Nat} (ho : ownKexinit c.trace 0 = some ko) (hp : peerKexinit c.trace 0 = some (sq, kp)) :
    c.kexPayloads 0 = some (if c.side = .client then (encodeMsg (.kexinit ko), encodeMsg (.kexinit kp))
      else (encodeMsg (.kexinit kp), encodeMsg (.kexinit ko))) := by
  unfold Conn.kexPayloads
  simp [ho, hp, recvPayload_kexinit hR hlink hst hp]

/-! ## The shared secret and the host key algorithm -/

/-- RFC 4253 §8: K = f^x mod p at the client and e^y mod p at the server
agree, for e = g^x mod p and f = g^y mod p. -/
theorem shared_agree (G : DhGroup) (x y : Nat) :
    ClientSharedSecret G x ((G.g ^ y % G.p : Nat) : Int) =
      ((((G.g ^ x % G.p : Nat) : Int).toNat ^ y % G.p : Nat) : Int) := by
  unfold ClientSharedSecret
  simp only [Int.toNat_natCast]
  rw [← Nat.pow_mod, ← Nat.pow_mod, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]

/-- RFC 4253 §7.1: the negotiated host key algorithm is one the client
offered. -/
theorem negotiate_hostKey_mem {caps : AlgCaps} {c s : KexInit} {n : Negotiated}
    (h : negotiate caps c s = .ok n) : n.hostKey ∈ c.hostKeyAlgs := by
  unfold negotiate at h
  cases h1 : chooseKex caps c s with
  | none => simp [h1, bind, Except.bind] at h
  | some kex =>
    cases h3 : chooseHostKey caps kex c s with
    | none =>
      by_cases h2 : isExtInfoIndicator kex = true <;> simp [h1, h2, h3, bind, Except.bind] at h
    | some hk =>
      have hm : hk ∈ c.hostKeyAlgs := List.mem_of_find?_eq_some h3
      by_cases h2 : isExtInfoIndicator kex = true <;> simp [h1, h2, h3, bind, Except.bind] at h
      repeat' split at h
      all_goals try (cases h; done)
      cases h
      exact hm

theorem eq_of_mem_of_length_le_one {α : Type} {l : List α} {a b : α} (hl : l.length ≤ 1) (ha : a ∈ l)
    (hb : b ∈ l) : a = b := by
  match l, hl with
  | [x], _ => simp at ha hb; rw [ha, hb]

/-! ## The refused reply was acceptable -/

/-- With the connection `Linked` and the client trusting the server's host
keys, the client cannot refuse the server's first KEXDH_REPLY as a failed key
exchange: everything RFC 4253 §8 step 3 checks holds (`ClientAcceptsAt`), and
`HandlingOk` allows that refusal only where it does not. -/
theorem first_reply_accepted {C S : Party} {EC ES : Env} (x : Exec C S)
    (hL : Linked EC ES TrustsHostKeys x) (hP : ∃ c25519 c448, EC.P = { ES.P with ed25519Cofactored := c25519, ed448Cofactored := c448 }) {m : Nat} (hR : FirstReplyRefused x m) : False := by
  obtain ⟨N, kc, ks, aC, aS, n0, G, m1, j, e, m2, i2, s2, m3, jr, kS, f, g, i, s, hF, hneg, hG, hm1, hje, hm2,
    hi2, hn02, hk12, hv2, hm3, hr, hm, hi, hv⟩ := hR
  obtain ⟨M, hM, cC, cS, sbC, rbC, sbS, rbS, hsC, htrC, hokC, hsS, htrS, hokS, hlC, hlS, hidC, hidS, htrust⟩ :=
    hL m
  have hFM := hF.later (show N ≤ M by omega)
  -- the server's KEXDH_REPLY at jr and the client's KEXDH_INIT at j, in their senders' windows
  have hmsgR := (mem_sentRepliesIn _ _ _ _ _ _ _).mp hr
  obtain ⟨w, hw, hsR, -⟩ := (mem_methodSentIn _ _ _ _ _).mp hmsgR
  obtain ⟨hjr, hwjr, hjrw⟩ := (mem_sentIn _ _ _ _).mp hsR
  have hmsgI := (mem_effectiveInits _ _ _ _ _).mp hje
  obtain ⟨wc, hwc, hsI, -⟩ := (mem_methodSentIn _ _ _ _ _).mp hmsgI
  obtain ⟨hj, hwcj, -⟩ := (mem_sentIn _ _ _ _).mp hsI
  have hwc1 : wc.1 = aC := ownWindow_fst hwc (hF.later hm1).1
  obtain ⟨hn0r, hk1r, -⟩ := sent_in_window x.server hL.server m3 jr _ hjr w hw hwjr hjrw
  obtain ⟨hRC, -, -, hHC, hkC⟩ := connOk_parts hokC
  obtain ⟨hRS, -, -, -, hkS⟩ := connOk_parts hokS
  have hpairS : kexPairMsgs .server cS.trace 0 = some (kc, ks) := by rw [htrS]; exact hFM.pairS
  have hpairC : kexPairMsgs .client cC.trace 0 = some (kc, ks) := by rw [htrC]; exact hFM.pairC
  -- the server's step 2 (`DhExchangeOk`): its reply answers the one KEXDH_INIT it processed
  obtain ⟨y, iC', iS', ow, pw, -, hpayS, -, hpwS, hmatchS⟩ := (hkS 0).2 kc ks n0 G (by rw [hsS]; exact hpairS) hneg hG
  rw [hsS] at hmatchS
  obtain ⟨hinitsLe, -, -, hreps, -⟩ := hmatchS
  have hrM : (jr, kS, f, g) ∈ sentRepliesIn .server cS.trace 0 := by
    rw [htrS, mem_sentRepliesIn]
    exact methodSentIn_prefix (x.server.prefix_of_le (show m3 ≤ M by omega)) _
      (by rw [(hF.later (show N ≤ m3 by omega)).pairS]; rfl) hmsgR
  obtain ⟨i0, e0, kS0, hi0, hi0jr, hhk, hrok⟩ := hreps jr kS f g hrM
  obtain ⟨rfl, -, K, hsdh, hsig⟩ := hrok
  have hi2M : cS.trace[i2]? = some (.recv s2 (.kexdhInit e) .processed) := by
    rw [htrS]; exact prefix_getElem? (x.server.prefix_of_le (show m2 ≤ M by omega)) hi2
  have hv2M : recvMsgs (cS.trace.take i2) = recvMsgs ((x.server.tr m2).take i2) := by
    rw [htrS, take_prefix_getElem? (x.server.prefix_of_le (show m2 ≤ M by omega)) hi2]
  obtain ⟨p0, b0, hpw0, hp0, hb0⟩ := peer_window_covers cS.trace i2 s2 _ _ hi2M rfl
    (by rw [hv2M]; exact hn02) (by rw [hv2M]; omega)
  rw [hpwS] at hpw0
  cases hpw0
  have hin2 : (i2, e) ∈ processedInitsIn cS.trace (p0, b0) :=
    (mem_processedInitsIn _ _ _ _).mpr ⟨⟨s2, hi2M⟩, hp0, hb0⟩
  have he0 := eq_of_mem_of_length_le_one hinitsLe hi0 hin2
  simp only [Prod.mk.injEq] at he0
  obtain ⟨hi02, he02⟩ := he0
  subst i0
  subst e0
  -- RFC 4253 §8: the reply came after the init (`reply_after_init`)
  have hji : j < i := reply_after_init x.client x.server x.toServer x.toClient hj hi2 hv2 hjr hi0jr hi hv
  -- the refusal, at a conforming moment
  have pcM := x.client.prefix_of_le (show m ≤ M by omega)
  have hiM : cC.trace[i]? = some (.recv s (.kexdhReply kS f g) (.refused .kexFailed)) := by
    rw [htrC]; exact prefix_getElem? pcM hi
  have hvM : recvMsgs (cC.trace.take i) = sentMsgs ((x.server.tr m3).take jr) := by
    rw [htrC, take_prefix_getElem? pcM hi]; exact hv
  obtain ⟨-, hh⟩ := hHC i s _ _ hiM
  obtain ⟨-, hrej⟩ := hh
  have hnacc : ¬ ClientAcceptsAt EC.P cC i kS f g := by
    rcases hrej with ⟨ks', f', g', heq, hna⟩ | ⟨_, _, _, heq, _⟩ | ⟨_, _, _, heq, _⟩
    · cases heq; exact hna
    · cases heq
    · cases heq
  apply hnacc
  -- the client's step 1 (`DhExchangeOk`): its x, with e = g^x mod p
  have hdC := (hkC 0).2 kc ks n0 G (by rw [hsC]; exact hpairC) hneg hG
  obtain ⟨xc, iC, iS, owc, pwc, hxc, hpayC, howc, hpwc, hmatchC⟩ := hdC
  rw [hsC] at hmatchC
  obtain ⟨-, hinitsC, -⟩ := hmatchC
  have hjeM : (j, e) ∈ effectiveInits .client cC.trace 0 := by
    rw [htrC, mem_effectiveInits]
    exact methodSentIn_prefix (x.client.prefix_of_le (show m1 ≤ M by omega)) _
      (by rw [(hF.later hm1).pairC]; rfl) hmsgI
  obtain ⟨hcdh, -⟩ := hinitsC j e hjeM
  -- I_C and I_S, the same at both ends
  have hstC : recvMsgs cC.trace <+: sentMsgs cS.trace := by rw [htrC, htrS]; exact x.toClient M
  have hstS : recvMsgs cS.trace <+: sentMsgs cC.trace := by rw [htrC, htrS]; exact x.toServer M
  obtain ⟨sqC, hpkS⟩ := hFM.2.2.2.2.1
  obtain ⟨sqS, hpkC⟩ := hFM.2.2.2.2.2
  have hoC : ownKexinit cC.trace 0 = some kc := by rw [htrC]; exact ownKexinit_of_first hFM.1 hFM.2.1
  have hoS : ownKexinit cS.trace 0 = some ks := by rw [htrS]; exact ownKexinit_of_first hFM.2.2.1 hFM.2.2.2.1
  have hPC := kexPayloads_linked hRC hlC hstC hoC (by rw [htrC]; exact hpkC)
  have hPS := kexPayloads_linked hRS hlS hstS hoS (by rw [htrS]; exact hpkS)
  rw [hsC] at hPC
  rw [hsS] at hPS
  rw [WireProps.ite_pos' rfl] at hPC
  rw [WireProps.ite_neg' (by decide)] at hPS
  rw [hPC] at hpayC
  rw [hPS] at hpayS
  simp only [Option.some.injEq, Prod.mk.injEq] at hpayC hpayS
  obtain ⟨rfl, rfl⟩ := hpayC
  obtain ⟨rfl, rfl⟩ := hpayS
  -- the client's view of the first exchange at i
  have hpairT : kexPairMsgs .client (cC.trace.take i) 0 = some (kc, ks) := by
    refine kexPair_take hpairC (by rw [htrC]; exact hFM.1) (by rw [htrC]; exact hFM.2.1) (by omega) ?_
    rw [hvM]; omega
  refine ⟨0, kc, ks, n0, G, xc, _, _, j, e, ?_, by rw [hsC]; exact hpairT, hneg, hG, hxc, hPC,
    effectiveInits_take hjeM hji (by rw [hpairT]; rfl), hji, hsdh.2.2.2.2.1, ?_, ?_⟩
  · -- no NEWKEYS received before i
    rw [recvPositions_length, hvM]; exact hn0r
  · -- K_S: the server's host key for the negotiated algorithm, which the client offered
    exact htrust kc n0.hostKey kS (mem_sentMsgs.mpr (List.mem_of_getElem? (by rw [htrC]; exact hFM.2.1)))
      (negotiate_hostKey_mem hneg) hhk
  · -- the signature on H, which both ends compute alike
    have hvC : cC.vC = cS.vC := by
      unfold Conn.vC; rw [hsC, hsS, WireProps.ite_pos' rfl, WireProps.ite_neg' (by decide)]; exact hidS.symm
    have hvS : cC.vS = cS.vS := by
      unfold Conn.vS; rw [hsC, hsS, WireProps.ite_pos' rfl, WireProps.ite_neg' (by decide)]; exact hidC
    have hK : ClientSharedSecret G xc f = K := by
      obtain ⟨-, -, -, hf, -, hKdef⟩ := hsdh
      obtain ⟨-, -, he, -⟩ := hcdh
      rw [hf, hKdef, he]
      exact shared_agree G xc y
    obtain ⟨c25519, c448, hP⟩ := hP
    rw [hP, hvC, hvS, hK]
    exact hsig c25519 c448

/-! ## The key exchange completes -/

/-- RFC 4253 §7.3, "Key exchange ends by each side sending an
SSH_MSG_NEWKEYS message", for the first key exchange of a conforming client
and a conforming server over one connection under the RFCs' fairness, when
the connection delivers what was sent (`Linked`), the client trusts the
server's host keys for the algorithms it offers (`TrustsHostKeys`, RFC 4253
§8 step 3) and both ends use the same primitives: after a finite time each
side has sent NEWKEYS and processed the other side's NEWKEYS; or a party has
closed the connection (RFC 4253 §11.1); or the first exchange negotiated no
Diffie-Hellman group method of RFC 4253 §8. Using the same primitives still
leaves each end its own choice of the RFC 8032 group equation. The client's refusal of the
KEXDH_REPLY, an outcome of `dh_kex_completes`, does not occur. -/
theorem dh_kex_completes_trusted {C S : Party} {PC PS : Prims} {AC AS : AuthPolicy} {EC ES : Env}
    (x : Exec C S) (hf : x.Fair) (hC : PartyLive .client PC AC C) (hS : PartyLive .server PS AS S)
    (hL : Linked EC ES TrustsHostKeys x) (hP : ∃ c25519 c448, EC.P = { ES.P with ed25519Cofactored := c25519, ed448Cofactored := c448 }) :
    ∃ m,
      (Ev.send .newkeys ∈ x.client.tr m ∧ Ev.send .newkeys ∈ x.server.tr m ∧
        (∃ s, Ev.recv s .newkeys .processed ∈ x.client.tr m) ∧
        (∃ s, Ev.recv s .newkeys .processed ∈ x.server.tr m)) ∨
      ¬ NoDisconnect (x.client.tr m) ∨ ¬ NoDisconnect (x.server.tr m) ∨
      (∃ kc ks, ownKexinit (x.client.tr m) 0 = some kc ∧ ownKexinit (x.server.tr m) 0 = some ks ∧
        ∀ n, negotiate rfcCaps kc ks = .ok n → dhGroupOf n.kex = none) := by
  obtain ⟨m, h⟩ := dh_kex_core x hf hC hS hL.client hL.server
  refine ⟨m, ?_⟩
  rcases h with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact (first_reply_accepted x hL hP h).elim
  · exact Or.inr (Or.inr (Or.inr h))

/-! ## The premise can hold: the witness session -/

namespace Witness

open Ssh.Witness Ssh.WitnessServer Ssh.Liveness.Witness

/-- The witness client offers only "ssh-ed25519" and trusts the server's
Ed25519 key. -/
theorem trusts (P : Prims) (sign : Bytes → Bytes) : TrustsHostKeys (conn P sign) (sconn P sign) := by
  intro ki alg k hki halg hk
  change Msg.kexinit ki ∈ sentList P at hki
  simp only [sentList, List.mem_cons, reduceCtorEq, Msg.kexinit.injEq, List.mem_nil_iff, or_false] at hki
  subst hki
  simp only [kiC, List.mem_cons, List.mem_nil_iff, or_false] at halg
  subst halg
  change hostKeysS hkName = some k at hk
  simp only [hostKeysS, ↓reduceIte, Option.some.injEq] at hk
  subst hk
  show (kS == kS) = true
  exact beq_self_eq_true kS

/-- In the witness execution the connection delivers what was sent: each
side's payloads are the encodings of the other side's messages and each side
records the other's identification line. -/
theorem linked (P : Prims) (sign : Bytes → Bytes) (h : PrimsOk P sign) :
    Linked (envC P policy) (envS P) TrustsHostKeys (exec P sign) := fun n =>
  ⟨max n 34, Nat.le_max_left _ _, conn P sign, sconn P sign, sentBytes P, readBytes P sign, readBytes P sign,
    sentBytes P, rfl, (client_full P sign (Nat.le_max_right _ _)).symm, client_connOk P sign policy h, rfl,
    (server_full P sign (Nat.le_max_right _ _)).symm, server_connOk P sign h,
    by rw [(ends_meet P sign).1], by rw [(ends_meet P sign).2.1], rfl, rfl, trusts P sign⟩

/-- The premise of `dh_kex_completes_trusted` can hold: the witness client
and server meet `PartyLive`, run the whole session as a fair execution over
a `Linked` connection, the client trusts the server's host key, and both use
the same primitives. `Handshake.Witness.completes_open` shows that this
execution completes the key exchange with the connection open. -/
theorem trusted_premise_holds :
    PartyLive .client witnessPrims policy (clientParty witnessPrims witnessSign) ∧
    PartyLive .server witnessPrims policy (serverParty witnessPrims witnessSign) ∧
    (exec witnessPrims witnessSign).Fair ∧
    Linked (envC witnessPrims policy) (envS witnessPrims) TrustsHostKeys (exec witnessPrims witnessSign) ∧
    ∃ c25519 c448, (envC witnessPrims policy).P =
      { (envS witnessPrims).P with ed25519Cofactored := c25519, ed448Cofactored := c448 } :=
  ⟨(fair_exec witnessPrims witnessSign).1, (fair_exec witnessPrims witnessSign).2.1,
    (fair_exec witnessPrims witnessSign).2.2, linked witnessPrims witnessSign witnessPrims_ok,
    false, false, rfl⟩

end Witness

end Handshake
end Ssh
