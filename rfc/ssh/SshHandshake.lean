import SshHandshake.Part2

namespace Ssh
namespace Handshake

open Liveness

/-! ## The first KEXINITs -/

theorem first_send_pos {t : Trace} (h : ∃ ki, Ev.send (.kexinit ki) ∈ t) :
    ∃ a k, (sendPositions t isKexinitMsg)[0]? = some a ∧ t[a]? = some (.send (.kexinit k)) := by
  obtain ⟨ki, hki⟩ := h
  have hpos : 0 < (sendPositions t isKexinitMsg).length := by
    rw [sendPositions_length]
    have : Msg.kexinit ki ∈ (sentMsgs t).filter isKexinitMsg :=
      List.mem_filter.mpr ⟨mem_sentMsgs.mpr hki, rfl⟩
    exact List.length_pos_of_mem this
  obtain ⟨a, ha⟩ : ∃ a, (sendPositions t isKexinitMsg)[0]? = some a :=
    ⟨_, List.getElem?_eq_getElem hpos⟩
  obtain ⟨⟨m, hm, hk⟩, -⟩ := (sendPositions_get t isKexinitMsg 0 a).mp ha
  cases m with
  | kexinit k => exact ⟨a, k, ha, hm⟩
  | _ => cases hk

/-- What both parties know once their first KEXINITs have crossed: each
side's first KEXINIT, at its first KEXINIT position, and the peer's first
KEXINIT received. -/
def Firsts {C S : Party} (x : Exec C S) (n : Nat) (kc ks : KexInit) (aC aS : Nat) : Prop :=
  (sendPositions (x.client.tr n) isKexinitMsg)[0]? = some aC ∧
  (x.client.tr n)[aC]? = some (.send (.kexinit kc)) ∧
  (sendPositions (x.server.tr n) isKexinitMsg)[0]? = some aS ∧
  (x.server.tr n)[aS]? = some (.send (.kexinit ks)) ∧
  (∃ s, peerKexinit (x.server.tr n) 0 = some (s, kc)) ∧
  (∃ s, peerKexinit (x.client.tr n) 0 = some (s, ks))

theorem Firsts.later {C S : Party} {x : Exec C S} {n n' : Nat} {kc ks : KexInit} {aC aS : Nat}
    (h : Firsts x n kc ks aC aS) (hn : n ≤ n') : Firsts x n' kc ks aC aS := by
  obtain ⟨h1, h2, h3, h4, ⟨s1, h5⟩, ⟨s2, h6⟩⟩ := h
  have pc := x.client.prefix_of_le hn
  have ps := x.server.prefix_of_le hn
  exact ⟨sendPositions_get_prefix pc _ h1, prefix_getElem? pc h2, sendPositions_get_prefix ps _ h3,
    prefix_getElem? ps h4, ⟨s1, peerKexinit_prefix ps h5⟩, ⟨s2, peerKexinit_prefix pc h6⟩⟩

theorem Firsts.pairC {C S : Party} {x : Exec C S} {n : Nat} {kc ks : KexInit} {aC aS : Nat}
    (h : Firsts x n kc ks aC aS) : kexPairMsgs .client (x.client.tr n) 0 = some (kc, ks) := by
  obtain ⟨h1, h2, -, -, -, ⟨s2, h6⟩⟩ := h
  unfold kexPairMsgs
  rw [ownKexinit_of_first h1 h2, h6]
  rfl

theorem Firsts.pairS {C S : Party} {x : Exec C S} {n : Nat} {kc ks : KexInit} {aC aS : Nat}
    (h : Firsts x n kc ks aC aS) : kexPairMsgs .server (x.server.tr n) 0 = some (kc, ks) := by
  obtain ⟨-, -, h3, h4, ⟨s1, h5⟩, -⟩ := h
  unfold kexPairMsgs
  rw [ownKexinit_of_first h3 h4, h5]
  rfl

/-- RFC 4253 §4.2, §7.1: after a finite time both first KEXINITs have been
sent and received, or a party has closed the connection. -/
theorem firsts {C S : Party} {PC PS : Prims} {AC AS : AuthPolicy} (x : Exec C S) (hf : x.Fair)
    (hC : PartyLive .client PC AC C) (hS : PartyLive .server PS AS S) :
    ∃ N, (¬ NoDisconnect (x.client.tr N) ∨ ¬ NoDisconnect (x.server.tr N)) ∨
      ∃ kc ks aC aS, Firsts x N kc ks aC aS := by
  obtain ⟨nC, hC1⟩ := kexinit_sent x.client hC hf.clientActs
  obtain ⟨nS, hS1⟩ := kexinit_sent x.server hS hf.serverActs
  rcases hC1 with hC1 | hc
  swap
  · exact ⟨nC, Or.inl (Or.inl hc)⟩
  rcases hS1 with hS1 | hc
  swap
  · exact ⟨nS, Or.inl (Or.inr hc)⟩
  obtain ⟨aC, kc, haC, hkC⟩ := first_send_pos hC1
  obtain ⟨aS, ks, haS, hkS⟩ := first_send_pos hS1
  obtain ⟨k1, hk1, hr1⟩ := deliver x.client x.server x.toServer hf.deliversToServer nC aC _ hkC
  rcases hr1 with hc | ⟨i1, s1, h1, hi1, hv1⟩
  · exact ⟨k1, Or.inl (Or.inr hc)⟩
  obtain ⟨k2, hk2, hr2⟩ := deliver x.server x.client x.toClient hf.deliversToClient nS aS _ hkS
  rcases hr2 with hc | ⟨i2, s2, h2, hi2, hv2⟩
  · exact ⟨k2, Or.inl (Or.inl hc)⟩
  have hp1 : peerKexinit (x.server.tr k1) 0 = some (s1, kc) := by
    refine peerKexinit_of_first hi1 ?_
    rw [hv1]; exact ((sendPositions_get _ _ 0 aC).mp haC).2
  have hp2 : peerKexinit (x.client.tr k2) 0 = some (s2, ks) := by
    refine peerKexinit_of_first hi2 ?_
    rw [hv2]; exact ((sendPositions_get _ _ 0 aS).mp haS).2
  let N := max (max nC nS) (max k1 k2)
  have l1 : nC ≤ N := by omega
  have l2 : nS ≤ N := by omega
  have l3 : k1 ≤ N := by omega
  have l4 : k2 ≤ N := by omega
  refine ⟨N, Or.inr ⟨kc, ks, aC, aS, ?_⟩⟩
  have pc := x.client.prefix_of_le l1
  have ps := x.server.prefix_of_le l2
  exact ⟨sendPositions_get_prefix pc _ haC, prefix_getElem? pc hkC, sendPositions_get_prefix ps _ haS,
    prefix_getElem? ps hkS, ⟨s1, peerKexinit_prefix (x.server.prefix_of_le l3) hp1⟩,
    ⟨s2, peerKexinit_prefix (x.client.prefix_of_le l4) hp2⟩⟩

/-! ## The negotiated method seen at a receive -/

theorem peerKexinit_pos {t : Trace} {x : Nat × KexInit} (h : peerKexinit t 0 = some x) :
    ∃ p, (recvPositions t isKexinitMsg)[0]? = some p := by
  have hpos : 0 < (recvPositions t isKexinitMsg).length := by
    rw [recvPositions_length]
    unfold peerKexinit at h
    have hm := List.mem_of_getElem? h
    obtain ⟨⟨s, m⟩, hm, hf⟩ := List.mem_filterMap.mp hm
    have hm' : m ∈ recvMsgs t := by
      rw [← recvSeqMsgs_snd]; exact List.mem_map.mpr ⟨(s, m), hm, rfl⟩
    have hk : isKexinitMsg m = true := by
      cases m <;> first | rfl | (simp [kexinitOf] at hf)
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hm', hk⟩)
  exact ⟨_, List.getElem?_eq_getElem hpos⟩

theorem kexPairMsgs_take (side : Side) (t : Trace) (i k : Nat) :
    kexPairMsgs side (t.take i) k = none ∨ kexPairMsgs side (t.take i) k = kexPairMsgs side t k := by
  cases h : kexPairMsgs side (t.take i) k with
  | none => exact Or.inl rfl
  | some p => exact Or.inr (kexPairMsgs_prefix (List.take_prefix i t) side h).symm

/-- With no NEWKEYS received before position i, the exchange the peer is in
there is the first one, and its method is the negotiated one or not yet
known. -/
theorem recv_negAt {side : Side} {t : Trace} {i : Nat} {kc ks : KexInit} {n0 : Negotiated}
    (hp : kexPairMsgs side t 0 = some (kc, ks)) (hneg : negotiate rfcCaps kc ks = .ok n0)
    (h0 : (recvPositions (t.take i) isNewkeysMsg).length = 0) :
    negAt side (t.take i) (recvPositions (t.take i) isNewkeysMsg).length = none ∨
      negAt side (t.take i) (recvPositions (t.take i) isNewkeysMsg).length = some (.ok n0) := by
  rw [h0]
  unfold negAt
  rcases kexPairMsgs_take side t i 0 with h | h
  · rw [h]; exact Or.inl rfl
  · rw [h, hp]; exact Or.inr (show some (negotiate rfcCaps kc ks) = _ by rw [hneg])

theorem recvGroupAt_dh {side : Side} {t : Trace} {i : Nat} {kc ks : KexInit} {n0 : Negotiated} {G : DhGroup}
    (hp : kexPairMsgs side t 0 = some (kc, ks)) (hneg : negotiate rfcCaps kc ks = .ok n0)
    (hG : dhGroupOf n0.kex = some G) (h0 : (recvPositions (t.take i) isNewkeysMsg).length = 0)
    (G' : DhGroup) (h : recvGroupAt side t i = some G') : G' = G := by
  unfold recvGroupAt at h
  rcases recv_negAt hp hneg h0 with h1 | h1 <;> rw [h1] at h
  · cases h
  · simp only at h; rw [hG] at h; exact (Option.some.inj h).symm

theorem recvCtx_kex_dh {side : Side} {t : Trace} {i : Nat} {kc ks : KexInit} {n0 : Negotiated} {G : DhGroup}
    (hp : kexPairMsgs side t 0 = some (kc, ks)) (hneg : negotiate rfcCaps kc ks = .ok n0)
    (hG : dhGroupOf n0.kex = some G) (h0 : (recvPositions (t.take i) isNewkeysMsg).length = 0) :
    (recvCtxAt side t i).kex = none ∨ (recvCtxAt side t i).kex = some .dh := by
  unfold recvCtxAt
  dsimp only
  split
  · rcases recv_negAt hp hneg h0 with h1 | h1 <;> rw [h1]
    · exact Or.inl rfl
    · right
      simp [kexCtxOf, kexKind, hG]
  · exact Or.inl rfl

/-- In a DH exchange the server cannot receive a KEX_ECDH_INIT or a group
exchange request from the client: no payload decodes as one there, so the
server closes the connection. -/
theorem foreign_init_closes {C S : Party} {EC ES : Env} (x : Exec C S) (hf : x.Fair)
    (hCc : Conforms .client EC x.client) (hSc : Conforms .server ES x.server)
    {N : Nat} {kc ks : KexInit} {aC aS : Nat} (hF : Firsts x N kc ks aC aS)
    {n0 : Negotiated} {G : DhGroup} (hneg : negotiate rfcCaps kc ks = .ok n0) (hG : dhGroupOf n0.kex = some G)
    (m1 j : Nat) (hm1 : N ≤ m1) (msg : Msg) (hmsg : (j, msg) ∈ methodSentIn .client (x.client.tr m1) 0)
    (hk : (∃ q, msg = .kexEcdhInit q) ∨ (∃ n, msg = .kexGexRequestOld n) ∨ (∃ a n b, msg = .kexGexRequest a n b)) :
    ∃ k, m1 ≤ k ∧ ¬ NoDisconnect (x.server.tr k) := by
  obtain ⟨w, hw, hs, -⟩ := (mem_methodSentIn _ _ _ _ _).mp hmsg
  obtain ⟨hj, hwj, hje⟩ := (mem_sentIn _ _ _ _).mp hs
  obtain ⟨m1', hm1', c1, sb1, rb1, hside1, htr1, hok1⟩ := hCc m1
  obtain ⟨-, hMay1, hKW1, -, -⟩ := connOk_parts hok1
  have pc := x.client.prefix_of_le hm1'
  obtain ⟨e', hw', hee⟩ := ownWindow_prefix pc (show ownWindow (x.client.tr m1) 0 = some (w.1, w.2) from hw)
  have h21 : ∀ (y : Nat) (m : Msg), (x.client.tr m1')[y]? = some (Ev.send m) → msgNum m = 21 →
      isNewkeysMsg m = true := fun y m hy h' => by
    have := hMay1 y m (by rw [htr1]; exact hy)
    exact newkeys_of_msgNum _ m this.2 h'
  obtain ⟨hn0, hk1⟩ := sender_window (x.client.tr m1') (htr1 ▸ hKW1) h21 w.1 e' hw' j hwj (by omega)
  rw [take_prefix_getElem? pc hj] at hn0 hk1
  obtain ⟨k, hk', hr⟩ := deliver x.client x.server x.toServer hf.deliversToServer m1 j msg hj
  rcases hr with hc | ⟨i, s, hh, hi, hv⟩
  · exact ⟨k, hk', hc⟩
  exfalso
  obtain ⟨k2, hk2, c2, sb2, rb2, hside2, htr2, hok2⟩ := hSc k
  obtain ⟨hR2, -, -, -, -⟩ := connOk_parts hok2
  have ps := x.server.prefix_of_le hk2
  have hi2 : c2.trace[i]? = some (.recv s msg hh) := by rw [htr2]; exact prefix_getElem? ps hi
  have hv2 : recvMsgs (c2.trace.take i) = sentMsgs ((x.client.tr m1).take j) := by
    rw [htr2, take_prefix_getElem? ps hi]; exact hv
  obtain ⟨-, h0⟩ := recv_view c2.trace i (by rw [hv2]; exact hn0) (by rw [hv2]; exact hk1)
  have hp2 : kexPairMsgs .server c2.trace 0 = some (kc, ks) := by
    rw [htr2]; exact (hF.later (show N ≤ k2 by omega)).pairS
  obtain ⟨p, hp⟩ := recv_payload c2 hR2 i s msg hh hi2
  rcases hp with ⟨-, hu⟩ | ⟨-, hd⟩
  · rcases hk with ⟨q, rfl⟩ | ⟨n, rfl⟩ | ⟨a, n, b, rfl⟩ <;> cases hu
  · have hflat : MessageWireProps.Flat msg := by
      rcases hk with ⟨q, rfl⟩ | ⟨n, rfl⟩ | ⟨a, n, b, rfl⟩ <;> trivial
    have hpe := MessageWireProps.decode_exact _ p msg hd hflat
    rw [hpe] at hd
    have hctx := kex_ctx_of_decode _ msg hd
    rw [recvPayloadCtxAt_kex, hside2] at hctx
    rcases recvCtx_kex_dh hp2 hneg hG h0 with hx | hx
    · rcases hk with ⟨q, rfl⟩ | hgx
      · rw [hctx.1 ⟨q, rfl⟩] at hx; cases hx
      · rw [hctx.2 hgx] at hx; cases hx
    · rcases hk with ⟨q, rfl⟩ | hgx
      · rw [hctx.1 ⟨q, rfl⟩] at hx; cases hx
      · rw [hctx.2 hgx] at hx; cases hx

/-! ## The client's KEXDH_INIT -/

theorem negAt_of_pair {side : Side} {t : Trace} {kc ks : KexInit} (h : kexPairMsgs side t 0 = some (kc, ks)) :
    negAt side t 0 = some (negotiate rfcCaps kc ks) := by
  unfold negAt; rw [h]; rfl

/-- RFC 4253 §8 step 1: once a DH group method is negotiated, the client
sends a KEXDH_INIT that counts, or the connection is closed. -/
theorem client_init {C S : Party} {PC : Prims} {AC : AuthPolicy} {EC ES : Env}
    (x : Exec C S) (hf : x.Fair) (hC : PartyLive .client PC AC C)
    (hCc : Conforms .client EC x.client) (hSc : Conforms .server ES x.server)
    {N : Nat} {kc ks : KexInit} {aC aS : Nat} (hF : Firsts x N kc ks aC aS)
    {n0 : Negotiated} {G : DhGroup} (hneg : negotiate rfcCaps kc ks = .ok n0) (hG : dhGroupOf n0.kex = some G) :
    ∃ m, N ≤ m ∧ ((¬ NoDisconnect (x.client.tr m) ∨ ¬ NoDisconnect (x.server.tr m)) ∨
      ∃ j e, (j, e) ∈ effectiveInits .client (x.client.tr m) 0) := by
  have hO : Obliged C (dhInitObligation .client) := by
    obtain ⟨-, -, -, -, -, -, -, hO, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hC; exact hO
  have hF' := hF
  obtain ⟨h1, -, -, -, -, ⟨s2, h6⟩⟩ := hF'
  obtain ⟨p, hp⟩ := peerKexinit_pos h6
  have hpk : ∃ i0, pairKnownAt (x.client.tr N) 0 = some i0 := by
    unfold pairKnownAt ownWindow peerWindow
    rw [h1, hp]
    exact ⟨_, rfl⟩
  obtain ⟨i0, hi0⟩ := hpk
  have hstay : ∀ m, N ≤ m → (dhInitObligation .client).owed (x.client.tr m) i0 := by
    intro m hm
    refine ⟨rfl, 0, n0, pairKnownAt_prefix (x.client.prefix_of_le hm) hi0, ?_, Or.inl (by simp [hG])⟩
    rw [negAt_of_pair (hF.later hm).pairC, hneg]
  obtain ⟨m1, hm1, hr⟩ := discharged_along x.client _ hO hf.clientActs N i0 hstay
  rcases hr with ⟨k, hk, hl⟩ | hc
  swap
  · exact ⟨m1, hm1, Or.inl (Or.inl hc)⟩
  have hk0 : k = 0 := pairKnownAt_index hk (pairKnownAt_prefix (x.client.prefix_of_le hm1) hi0)
  subst hk0
  rcases hl with hl | hl | hl
  · obtain ⟨⟨j, e⟩, hje⟩ := List.exists_mem_of_ne_nil _ hl
    exact ⟨m1, hm1, Or.inr ⟨j, e, hje⟩⟩
  · obtain ⟨⟨j, q⟩, hjq⟩ := List.exists_mem_of_ne_nil _ hl
    unfold effectiveEcdhInits ecdhInitsOf at hjq
    obtain ⟨⟨j', msg⟩, hmsg, hf'⟩ := List.mem_filterMap.mp hjq
    cases msg <;> simp at hf'
    obtain ⟨rfl, rfl⟩ := hf'
    obtain ⟨k, hk, hc⟩ := foreign_init_closes x hf hCc hSc hF hneg hG m1 j' hm1 _ hmsg (Or.inl ⟨_, rfl⟩)
    exact ⟨k, hm1.trans hk, Or.inl (Or.inr hc)⟩
  · obtain ⟨⟨j, r⟩, hjr⟩ := List.exists_mem_of_ne_nil _ hl
    unfold effectiveGexRequests gexRequestsOf at hjr
    obtain ⟨⟨j', msg⟩, hmsg, hf'⟩ := List.mem_filterMap.mp hjr
    cases msg <;> simp at hf'
    · obtain ⟨rfl, -⟩ := hf'
      obtain ⟨k, hk, hc⟩ := foreign_init_closes x hf hCc hSc hF hneg hG m1 j' hm1 _ hmsg
        (Or.inr (Or.inl ⟨_, rfl⟩))
      exact ⟨k, hm1.trans hk, Or.inl (Or.inr hc)⟩
    · obtain ⟨rfl, -⟩ := hf'
      obtain ⟨k, hk, hc⟩ := foreign_init_closes x hf hCc hSc hF hneg hG m1 j' hm1 _ hmsg
        (Or.inr (Or.inr ⟨_, _, _, rfl⟩))
      exact ⟨k, hm1.trans hk, Or.inl (Or.inr hc)⟩

/-! ## The server processes the KEXDH_INIT -/

theorem ownWindow_fst {t : Trace} {w : Nat × Nat} {a : Nat} (hw : ownWindow t 0 = some w)
    (ha : (sendPositions t isKexinitMsg)[0]? = some a) : w.1 = a := by
  unfold ownWindow at hw; rw [ha] at hw; simp at hw; rw [← hw]

theorem ownGuessWrong_eq {side : Side} {t : Trace} {ko kc ks : KexInit}
    (ho : ownKexinit t 0 = some ko) (hp : kexPairMsgs side t 0 = some (kc, ks)) :
    ownGuessWrong side t 0 = (ko.firstKexFollows && guessWrong rfcCaps kc ks) := by
  unfold ownGuessWrong; rw [ho, hp]

/-- The facts a sender's message in its first window gives the receiver:
what was sent before it holds no NEWKEYS and one KEXINIT. -/
theorem sent_in_window {T : Party} {side : Side} {E : Env} (b : Behaviour T) (hc : Conforms side E b)
    (m1 j : Nat) (msg : Msg) (hj : (b.tr m1)[j]? = some (.send msg)) (w : Nat × Nat)
    (hw : ownWindow (b.tr m1) 0 = some w) (hwj : w.1 < j) (hje : j < w.2) :
    ((sentMsgs ((b.tr m1).take j)).filter isNewkeysMsg).length = 0 ∧
      ((sentMsgs ((b.tr m1).take j)).filter isKexinitMsg).length = 1 ∧
      ∃ m1', m1 ≤ m1' ∧ ∃ c sb rb, c.side = side ∧ c.trace = b.tr m1' ∧ ConnOk E c sb rb := by
  obtain ⟨m1', hm1', c1, sb1, rb1, hside1, htr1, hok1⟩ := hc m1
  obtain ⟨-, hMay1, hKW1, -, -⟩ := connOk_parts hok1
  have pc := b.prefix_of_le hm1'
  obtain ⟨e', hw', hee⟩ := ownWindow_prefix pc (show ownWindow (b.tr m1) 0 = some (w.1, w.2) from hw)
  have h21 : ∀ (y : Nat) (m : Msg), (b.tr m1')[y]? = some (Ev.send m) → msgNum m = 21 →
      isNewkeysMsg m = true := fun y m hy h' => by
    have := hMay1 y m (by rw [htr1]; exact hy)
    exact newkeys_of_msgNum _ m this.2 h'
  obtain ⟨hn0, hk1⟩ := sender_window (b.tr m1') (htr1 ▸ hKW1) h21 w.1 e' hw' j hwj (by omega)
  rw [take_prefix_getElem? pc hj] at hn0 hk1
  exact ⟨hn0, hk1, m1', hm1', c1, sb1, rb1, hside1, htr1, hok1⟩

/-- A message a conforming party sent keeps the content rules (`MaySend`). -/
theorem sent_valid {T : Party} {side : Side} {E : Env} (b : Behaviour T) {m1 m1' : Nat} (hm : m1 ≤ m1')
    {c : Conn} {sb rb : Bytes} (hside : c.side = side) (htr : c.trace = b.tr m1') (hok : ConnOk E c sb rb)
    {j : Nat} {msg : Msg} (hj : (b.tr m1)[j]? = some (.send msg)) : MaySend side msg := by
  obtain ⟨-, hMay, -, -, -⟩ := connOk_parts hok
  have := hMay j msg (by rw [htr]; exact prefix_getElem? (b.prefix_of_le hm) hj)
  rw [hside] at this
  exact this.1

/-- RFC 4253 §8 step 2: the server processes the client's KEXDH_INIT, or a
party closes the connection. -/
theorem server_init {C S : Party} {PS : Prims} {AS : AuthPolicy} {EC ES : Env}
    (x : Exec C S) (hf : x.Fair) (hS : PartyLive .server PS AS S)
    (hCc : Conforms .client EC x.client) (hSc : Conforms .server ES x.server)
    {N : Nat} {kc ks : KexInit} {aC aS : Nat} (hF : Firsts x N kc ks aC aS)
    {n0 : Negotiated} {G : DhGroup} (hneg : negotiate rfcCaps kc ks = .ok n0) (hG : dhGroupOf n0.kex = some G)
    (m1 j : Nat) (hm1 : N ≤ m1) (e : Int) (hje : (j, e) ∈ effectiveInits .client (x.client.tr m1) 0) :
    ∃ m, m1 ≤ m ∧ ((¬ NoDisconnect (x.client.tr m) ∨ ¬ NoDisconnect (x.server.tr m)) ∨
      ∃ i s, (x.server.tr m)[i]? = some (.recv s (.kexdhInit e) .processed) ∧
        ((recvMsgs ((x.server.tr m).take i)).filter isNewkeysMsg).length = 0 ∧
        ((recvMsgs ((x.server.tr m).take i)).filter isKexinitMsg).length = 1 ∧
        recvMsgs ((x.server.tr m).take i) = sentMsgs ((x.client.tr m1).take j)) := by
  have hF1 := hF.later hm1
  have hmsg := (mem_effectiveInits _ _ _ _ _).mp hje
  obtain ⟨w, hw, hs, hgw⟩ := (mem_methodSentIn _ _ _ _ _).mp hmsg
  obtain ⟨hj, hwj, hjw⟩ := (mem_sentIn _ _ _ _).mp hs
  have hw1 : w.1 = aC := ownWindow_fst hw hF1.1
  obtain ⟨hn0, hk1, m1', hm1', c1, sb1, rb1, hside1, htr1, hok1⟩ :=
    sent_in_window x.client hCc m1 j _ hj w hw hwj hjw
  have hsv := (sent_valid x.client hm1' hside1 htr1 hok1 hj).2
  -- RFC 4253 §8: the client's e is in range
  have hdvok : dhValueOk G e = true := by
    obtain ⟨-, -, -, -, hk⟩ := connOk_parts hok1
    have hdh := (hk 0).2 kc ks n0 G (by rw [hside1, htr1]; exact (hF1.later hm1').pairC) hneg hG
    obtain ⟨x0, iC, iS, ow, pw, -, -, -, -, hmatch⟩ := hdh
    rw [hside1] at hmatch
    obtain ⟨-, hinits, -⟩ := hmatch
    have hin : (j, e) ∈ effectiveInits .client c1.trace 0 := by
      rw [htr1, mem_effectiveInits]
      exact methodSentIn_prefix (x.client.prefix_of_le hm1') _ (by rw [hF1.pairC]; rfl) hmsg
    exact (hinits j e hin).1.2.2.2
  obtain ⟨k, hk, hr⟩ := deliver_handle x.client x.server x.toServer hf.deliversToServer hS hf.serverActs hSc
    m1 j _ hj (Or.inl ⟨e, rfl⟩) (Or.inr rfl) hn0 hk1 hsv
    (fun k i s hh hk hi hv => by
      have hFk := hF1.later hk
      refine wrongGuess_false .server _ _ aC j i s _ hh hF1.1 hj (by omega) hv hi hk1 ?_
      intro sq kp c s' hp hc hfk hgw' hns
      obtain ⟨-, -, -, -, ⟨s1, hp1⟩, -⟩ := id hFk
      rw [hp1] at hp; simp at hp; obtain ⟨-, rfl⟩ := hp
      rw [hFk.pairS] at hc; simp at hc; obtain ⟨rfl, rfl⟩ := hc
      have hog : ownGuessWrong .client (x.client.tr m1) 0 = true := by
        rw [ownGuessWrong_eq (ownKexinit_of_first hF1.1 hF1.2.1) hF1.pairC, hfk, hgw']; rfl
      have := hgw hog
      rw [hw1, hns] at this
      exact this rfl)
    (fun k i s hh hk hi hv hbad => by
      obtain ⟨G', hG', hbad'⟩ := hbad
      obtain ⟨-, h0⟩ := recv_view _ i (by rw [hv]; exact hn0) (by rw [hv]; exact hk1)
      rw [recvGroupAt_dh (hF1.later hk).pairS hneg hG h0 G' hG', hdvok] at hbad'
      cases hbad')
  rcases hr with hc | ⟨i, s, hi, hv⟩ | ⟨hcl, -⟩
  · exact ⟨k, hk, Or.inl (Or.inr hc)⟩
  · exact ⟨k, hk, Or.inr ⟨i, s, hi, by rw [hv]; exact hn0, by rw [hv]; exact hk1, hv⟩⟩
  · cases hcl

/-! ## The server's KEXDH_REPLY and NEWKEYS -/

theorem mem_processedEcdhInitsIn {t : Trace} {w : Nat × Nat} {i : Nat} {q : Bytes}
    (h : (i, q) ∈ processedEcdhInitsIn t w) : ∃ s, t[i]? = some (.recv s (.kexEcdhInit q) .processed) := by
  unfold processedEcdhInitsIn at h
  obtain ⟨⟨i', ev⟩, hm, hf⟩ := List.mem_filterMap.mp h
  rw [mem_indexed_iff] at hm
  rcases ev with _ | ⟨s0, m0, h0⟩ | _ <;> try (simp at hf; done)
  rcases h0 with _ | _ | _ <;> try (simp at hf; done)
  cases m0 <;> try (simp at hf; done)
  simp only [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at hf
  obtain ⟨-, rfl, rfl⟩ := hf
  exact ⟨s0, hm⟩

theorem mem_processedGexInitsIn {t : Trace} {w : Nat × Nat} {i : Nat} {e : Int}
    (h : (i, e) ∈ processedGexInitsIn t w) : ∃ s, t[i]? = some (.recv s (.kexGexInit e) .processed) := by
  unfold processedGexInitsIn at h
  obtain ⟨⟨i', ev⟩, hm, hf⟩ := List.mem_filterMap.mp h
  rw [mem_indexed_iff] at hm
  rcases ev with _ | ⟨s0, m0, h0⟩ | _ <;> try (simp at hf; done)
  rcases h0 with _ | _ | _ <;> try (simp at hf; done)
  cases m0 <;> try (simp at hf; done)
  simp only [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at hf
  obtain ⟨-, rfl, rfl⟩ := hf
  exact ⟨s0, hm⟩

/-- The receive at i, after one KEXINIT and no NEWKEYS received, as the
receiver's trace grows: still there, with the same messages before it. -/
theorem recv_later {T : Party} (b : Behaviour T) {n m i s : Nat} {msg : Msg} {hh : Handling} (hnm : n ≤ m)
    (hi : (b.tr n)[i]? = some (.recv s msg hh)) :
    (b.tr m)[i]? = some (.recv s msg hh) ∧ recvMsgs ((b.tr m).take i) = recvMsgs ((b.tr n).take i) := by
  have hp := b.prefix_of_le hnm
  exact ⟨prefix_getElem? hp hi, by rw [take_prefix_getElem? hp hi]⟩

/-- RFC 4253 §8 step 2: the server that processed the KEXDH_INIT sends its
KEXDH_REPLY in the first exchange, or closes the connection. -/
theorem server_reply {S : Party} {PS : Prims} {AS : AuthPolicy} (b : Behaviour S)
    (hS : PartyLive .server PS AS S) (fair : b.Acts) (m2 i s : Nat) (e : Int)
    (hi : (b.tr m2)[i]? = some (.recv s (.kexdhInit e) .processed))
    (hn0 : ((recvMsgs ((b.tr m2).take i)).filter isNewkeysMsg).length = 0)
    (hk1 : ((recvMsgs ((b.tr m2).take i)).filter isKexinitMsg).length = 1) :
    ∃ m3, m2 ≤ m3 ∧ (¬ NoDisconnect (b.tr m3) ∨
      ∃ jr kS f g, (jr, kS, f, g) ∈ sentRepliesIn .server (b.tr m3) 0) := by
  have hO : Obliged S (dhReplyObligation .server) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hO, -, -, -, -, -, -, -, -, -, -⟩ := hS; exact hO
  have hstay : ∀ m, m2 ≤ m → (dhReplyObligation .server).owed (b.tr m) i := by
    intro m hm
    obtain ⟨hi', hv'⟩ := recv_later b hm hi
    obtain ⟨p0, b0, hw, hp0, hb0⟩ := peer_window_covers (b.tr m) i s _ _ hi' rfl
      (by rw [hv']; exact hn0) (by rw [hv']; omega)
    exact ⟨rfl, 0, (p0, b0), hw, Or.inl ⟨e, (mem_processedInitsIn _ _ _ _).mpr ⟨⟨s, hi'⟩, hp0, hb0⟩⟩⟩
  obtain ⟨m3, hm3, hr⟩ := discharged_along b _ hO fair m2 i hstay
  refine ⟨m3, hm3, ?_⟩
  rcases hr with ⟨k, w, ow, hw, -, h⟩ | hc
  swap
  · exact Or.inl hc
  obtain ⟨hi3, hv3⟩ := recv_later b hm3 hi
  rcases h with ⟨⟨e', he'⟩, hne⟩ | ⟨⟨q, hq⟩, -⟩ | ⟨⟨e', he'⟩, -⟩
  · obtain ⟨-, hwi, -⟩ := (mem_processedInitsIn _ _ _ _).mp he'
    have hk0 := peer_window_index (b.tr m3) k w.1 w.2 i hw hwi (by rw [hv3]; omega)
    subst hk0
    obtain ⟨⟨jr, kS, f, g⟩, hr⟩ := List.exists_mem_of_ne_nil _ hne
    exact Or.inr ⟨jr, kS, f, g, hr⟩
  · obtain ⟨s', hs'⟩ := mem_processedEcdhInitsIn hq
    rw [hi3] at hs'; simp at hs'
  · obtain ⟨s', hs'⟩ := mem_processedGexInitsIn he'
    rw [hi3] at hs'; simp at hs'

/-- RFC 4253 §7.3: a party that has done its part of DH exchange 0 sends
NEWKEYS, or closes the connection. -/
theorem sends_newkeys {T : Party} {side : Side} {P : Prims} {A : AuthPolicy} (b : Behaviour T)
    (hT : PartyLive side P A T) (fair : b.Acts) (n i : Nat)
    (hdone : ∀ m, n ≤ m → dhDoneAt side (b.tr m) i 0) :
    ∃ m, n ≤ m ∧ (¬ NoDisconnect (b.tr m) ∨ ∃ jn, (sendPositions (b.tr m) isNewkeysMsg)[0]? = some jn) := by
  have hO : Obliged T (newkeysObligation side) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hO, -, -, -, -, -, -, -, -, -⟩ := hT; exact hO
  obtain ⟨m, hm, hr⟩ := discharged_along b _ hO fair n i (fun m hm => ⟨0, hdone m hm⟩)
  refine ⟨m, hm, ?_⟩
  rcases hr with hmet | hc
  · have := hmet 0 (hdone m hm)
    exact Or.inr ⟨_, List.getElem?_eq_getElem this⟩
  · exact Or.inl hc

theorem server_newkeys {C S : Party} {PS : Prims} {AS : AuthPolicy} (x : Exec C S)
    (hS : PartyLive .server PS AS S) (fair : x.server.Acts)
    {N : Nat} {kc ks : KexInit} {aC aS : Nat} (hF : Firsts x N kc ks aC aS)
    (m3 jr : Nat) (hm3 : N ≤ m3) (kS : Bytes) (f : Int) (g : Bytes)
    (hr : (jr, kS, f, g) ∈ sentRepliesIn .server (x.server.tr m3) 0) :
    ∃ m, m3 ≤ m ∧ (¬ NoDisconnect (x.server.tr m) ∨
      ∃ jn, (sendPositions (x.server.tr m) isNewkeysMsg)[0]? = some jn) := by
  refine sends_newkeys x.server hS fair m3 jr (fun m hm => ?_)
  have hmem := methodSentIn_prefix (x.server.prefix_of_le hm) .server
    (by rw [(hF.later hm3).pairS]; rfl) ((mem_sentRepliesIn _ _ _ _ _ _ _).mp hr)
  obtain ⟨w, hw, -, -⟩ := (mem_methodSentIn _ _ _ _ _).mp hmem
  exact ⟨w, hw, Or.inl ⟨(jr, kS, f, g), (mem_sentRepliesIn _ _ _ _ _ _ _).mpr hmem, rfl⟩⟩

/-! ## The client processes the KEXDH_REPLY -/

/-- RFC 4253 §8 step 3: the client processes the server's KEXDH_REPLY, or
refuses it because it does not accept K_S or the signature, or a party
closes the connection. -/
theorem client_reply {C S : Party} {PC : Prims} {AC : AuthPolicy} {EC ES : Env}
    (x : Exec C S) (hf : x.Fair) (hC : PartyLive .client PC AC C)
    (hCc : Conforms .client EC x.client) (hSc : Conforms .server ES x.server)
    {N : Nat} {kc ks : KexInit} {aC aS : Nat} (hF : Firsts x N kc ks aC aS)
    {n0 : Negotiated} {G : DhGroup} (hneg : negotiate rfcCaps kc ks = .ok n0) (hG : dhGroupOf n0.kex = some G)
    (m3 jr : Nat) (hm3 : N ≤ m3) (kS : Bytes) (f : Int) (g : Bytes)
    (hr : (jr, kS, f, g) ∈ sentRepliesIn .server (x.server.tr m3) 0) :
    ∃ m, m3 ≤ m ∧ ((¬ NoDisconnect (x.client.tr m) ∨ ¬ NoDisconnect (x.server.tr m)) ∨
      (∃ i s, (x.client.tr m)[i]? = some (.recv s (.kexdhReply kS f g) (.refused .kexFailed)) ∧
        recvMsgs ((x.client.tr m).take i) = sentMsgs ((x.server.tr m3).take jr)) ∨
      ∃ i s, (x.client.tr m)[i]? = some (.recv s (.kexdhReply kS f g) .processed) ∧
        ((recvMsgs ((x.client.tr m).take i)).filter isNewkeysMsg).length = 0 ∧
        ((recvMsgs ((x.client.tr m).take i)).filter isKexinitMsg).length = 1) := by
  have hF3 := hF.later hm3
  have hmsg := (mem_sentRepliesIn _ _ _ _ _ _ _).mp hr
  obtain ⟨w, hw, hs, hgw⟩ := (mem_methodSentIn _ _ _ _ _).mp hmsg
  obtain ⟨hj, hwj, hjw⟩ := (mem_sentIn _ _ _ _).mp hs
  have hw1 : w.1 = aS := ownWindow_fst hw hF3.2.2.1
  obtain ⟨hn0, hk1, m3', hm3', c3, sb3, rb3, hside3, htr3, hok3⟩ :=
    sent_in_window x.server hSc m3 jr _ hj w hw hwj hjw
  have hsv := (sent_valid x.server hm3' hside3 htr3 hok3 hj).2
  -- RFC 4253 §8: the server's f is in range
  have hdvok : dhValueOk G f = true := by
    obtain ⟨-, -, -, -, hk⟩ := connOk_parts hok3
    have hdh := (hk 0).2 kc ks n0 G (by rw [hside3, htr3]; exact (hF3.later hm3').pairS) hneg hG
    obtain ⟨y, iC, iS, ow, pw, -, -, -, -, hmatch⟩ := hdh
    rw [hside3] at hmatch
    obtain ⟨-, -, -, hrep, -⟩ := hmatch
    have hin : (jr, kS, f, g) ∈ sentRepliesIn .server c3.trace 0 := by
      rw [htr3, mem_sentRepliesIn]
      exact methodSentIn_prefix (x.server.prefix_of_le hm3') _ (by rw [hF3.pairS]; rfl) hmsg
    obtain ⟨i0, e0, kS0, hi0, hlt, hhk, hrok⟩ := hrep jr kS f g hin
    obtain ⟨-, -, K, hsdh, -⟩ := hrok
    exact hsdh.2.2.2.2.1
  obtain ⟨k, hk, hres⟩ := deliver_handle x.server x.client x.toClient hf.deliversToClient hC hf.clientActs hCc
    m3 jr _ hj (Or.inr (Or.inl ⟨kS, f, g, rfl⟩)) (Or.inr rfl) hn0 hk1 hsv
    (fun k i s hh hk hi hv => by
      have hFk := hF3.later hk
      refine wrongGuess_false .client _ _ aS jr i s _ hh hF3.2.2.1 hj (by omega) hv hi hk1 ?_
      intro sq kp c s' hp hc hfk hgw' hns
      obtain ⟨-, -, -, -, -, ⟨s2, hp2⟩⟩ := id hFk
      rw [hp2] at hp; simp at hp; obtain ⟨-, rfl⟩ := hp
      rw [hFk.pairC] at hc; simp at hc; obtain ⟨rfl, rfl⟩ := hc
      have hog : ownGuessWrong .server (x.server.tr m3) 0 = true := by
        rw [ownGuessWrong_eq (ownKexinit_of_first hF3.2.2.1 hF3.2.2.2.1) hF3.pairS, hfk, hgw']; rfl
      have := hgw hog
      rw [hw1, hns] at this
      exact this rfl)
    (fun k i s hh hk hi hv hbad => by
      obtain ⟨G', hG', hbad'⟩ := hbad
      obtain ⟨-, h0⟩ := recv_view _ i (by rw [hv]; exact hn0) (by rw [hv]; exact hk1)
      rw [recvGroupAt_dh (hF3.later hk).pairC hneg hG h0 G' hG', hdvok] at hbad'
      cases hbad')
  refine ⟨k, hk, ?_⟩
  rcases hres with hc | ⟨i, s, hi, hv⟩ | ⟨-, ⟨i, s, hi, hv⟩, -⟩
  · exact Or.inl (Or.inl hc)
  · exact Or.inr (Or.inr ⟨i, s, hi, by rw [hv]; exact hn0, by rw [hv]; exact hk1⟩)
  · exact Or.inr (Or.inl ⟨i, s, hi, hv⟩)

/-- RFC 4253 §7.3: the client that processed the KEXDH_REPLY sends NEWKEYS,
or closes the connection. -/
theorem client_newkeys {C : Party} {PC : Prims} {AC : AuthPolicy} (b : Behaviour C)
    (hC : PartyLive .client PC AC C) (fair : b.Acts) (m5 i s : Nat) (kS : Bytes) (f : Int) (g : Bytes)
    (hi : (b.tr m5)[i]? = some (.recv s (.kexdhReply kS f g) .processed))
    (hn0 : ((recvMsgs ((b.tr m5).take i)).filter isNewkeysMsg).length = 0)
    (hk1 : ((recvMsgs ((b.tr m5).take i)).filter isKexinitMsg).length = 1) :
    ∃ m, m5 ≤ m ∧ (¬ NoDisconnect (b.tr m) ∨ ∃ jn, (sendPositions (b.tr m) isNewkeysMsg)[0]? = some jn) := by
  refine sends_newkeys b hC fair m5 i (fun m hm => ?_)
  obtain ⟨hi', hv'⟩ := recv_later b hm hi
  obtain ⟨p0, b0, hw, hp0, hb0⟩ := peer_window_covers (b.tr m) i s _ _ hi' rfl
    (by rw [hv']; exact hn0) (by rw [hv']; omega)
  exact ⟨(p0, b0), hw, Or.inl ⟨(i, kS, f, g),
    (mem_processedRepliesIn _ _ _ _ _ _).mpr ⟨⟨s, hi'⟩, hp0, hb0⟩, rfl⟩⟩

/-! ## NEWKEYS crosses -/

theorem not_guess_newkeys (side : Side) (pref : Option Bytes) : ¬ GuessPacketOk side pref .newkeys := by
  unfold GuessPacketOk
  split
  · rintro ⟨-, x, e, h, -⟩; cases h
  · rintro ⟨-, q, h⟩; cases h
  · split
    · rintro ⟨-, ⟨n, h⟩ | ⟨a, n, b, h⟩⟩ <;> cases h
    · simp [msgNum_newkeys, isKexMethodSpecific]

/-- A conforming sender's first NEWKEYS: what it sent before holds no NEWKEYS
and one KEXINIT. -/
theorem first_newkeys {T : Party} {side : Side} {E : Env} (b : Behaviour T) (hc : Conforms side E b)
    (m jn : Nat) (hjn : (sendPositions (b.tr m) isNewkeysMsg)[0]? = some jn) :
    (b.tr m)[jn]? = some (.send .newkeys) ∧
      ((sentMsgs ((b.tr m).take jn)).filter isNewkeysMsg).length = 0 ∧
      ((sentMsgs ((b.tr m).take jn)).filter isKexinitMsg).length = 1 ∧
      ∃ m', m ≤ m' ∧ ∃ c sb rb, c.side = side ∧ c.trace = b.tr m' ∧ ConnOk E c sb rb := by
  obtain ⟨⟨mn, hmn, hkn⟩, hc0⟩ := (sendPositions_get _ _ 0 jn).mp hjn
  have hmn' : mn = .newkeys := by cases mn <;> first | rfl | cases hkn
  subst hmn'
  obtain ⟨m', hm', c, sb, rb, hside, htr, hok⟩ := hc m
  obtain ⟨-, hMay, hKW, -, -⟩ := connOk_parts hok
  have hp := b.prefix_of_le hm'
  have hj' : (b.tr m')[jn]? = some (.send .newkeys) := prefix_getElem? hp hmn
  have htake := take_prefix_getElem? hp hmn
  obtain ⟨R, hsplit⟩ : ∃ R, sentMsgs (b.tr m') = sentMsgs ((b.tr m').take jn) ++ .newkeys :: R := by
    obtain ⟨A, B, hAB, hA⟩ := split_at hj'
    refine ⟨sentMsgs B, ?_⟩
    rw [hAB, List.take_left' hA, sentMsgs_append, sentMsgs_send]
  have hKW' : kexWindowOk false (sentMsgs ((b.tr m').take jn) ++ .newkeys :: R) = true := by
    rw [← hsplit, ← htr]; exact hKW
  have hmem : ∀ x ∈ sentMsgs ((b.tr m').take jn), ∃ y : Nat, (b.tr m')[y]? = some (Ev.send x) := by
    intro x hx
    obtain ⟨y, hy⟩ := List.mem_iff_getElem?.mp (mem_sentMsgs.mp hx)
    exact ⟨y, prefix_getElem? (List.take_prefix _ _) hy⟩
  have h20 : ∀ x ∈ sentMsgs ((b.tr m').take jn), msgNum x = 20 → isKexinitMsg x = true := by
    intro x hx h'
    obtain ⟨y, hy⟩ := hmem x hx
    exact kexinit_of_msgNum _ x (hMay y x (by rw [htr]; exact hy)).2 h'
  have h21 : ∀ x ∈ sentMsgs ((b.tr m').take jn), msgNum x = 21 → isNewkeysMsg x = true := by
    intro x hx h'
    obtain ⟨y, hy⟩ := hmem x hx
    exact newkeys_of_msgNum _ x (hMay y x (by rw [htr]; exact hy)).2 h'
  have hge := kexinit_before_newkeys _ _ hKW' h20
  have hle := kexinit_count false _ (kexWindowOk_append_left _ _ _ hKW')
    (filter_length_eq_zero (by rw [htake]; exact hc0)) h21
  rw [htake] at hge hle
  exact ⟨hmn, hc0, by simp at hle; omega, m', hm', c, sb, rb, hside, htr, hok⟩

/-- A NEWKEYS a conforming party sent as its first reaches a conforming peer,
which processes it, or a party closes the connection. -/
theorem newkeys_crosses {TA TB : Party} {sideA sideB : Side} {PB : Prims} {AB : AuthPolicy} {EA EB : Env}
    (a : Behaviour TA) (b : Behaviour TB) (hs : Stream a b) (hd : Delivers a b)
    (hB : PartyLive sideB PB AB TB) (fairB : b.Acts) (hAc : Conforms sideA EA a) (hBc : Conforms sideB EB b)
    (n0 : Nat) (aA : Nat) (kA : KexInit) (haA : (sendPositions (a.tr n0) isKexinitMsg)[0]? = some aA)
    (hkA : (a.tr n0)[aA]? = some (.send (.kexinit kA)))
    (hpeer : ∀ k, n0 ≤ k → ∃ s kB, peerKexinit (b.tr k) 0 = some (s, kA) ∧
      kexPairMsgs sideB (b.tr k) 0 = some kB ∧ kexPairMsgs sideA (a.tr n0) 0 = some kB)
    (m jn : Nat) (hm : n0 ≤ m) (hjn : (sendPositions (a.tr m) isNewkeysMsg)[0]? = some jn) :
    ∃ k, m ≤ k ∧ (¬ NoDisconnect (b.tr k) ∨
      ∃ (i s : Nat), (b.tr k)[i]? = some (Ev.recv s .newkeys .processed)) := by
  obtain ⟨hj, hn0, hk1, m', hm', c, sb, rb, hside, htr, hok⟩ := first_newkeys a hAc m jn hjn
  have hsv := (sent_valid a hm' hside htr hok hj).2
  have haA' := sendPositions_get_prefix (a.prefix_of_le hm) _ haA
  have haj : aA < jn := by
    obtain ⟨-, hc0⟩ := (sendPositions_get _ _ 0 aA).mp haA'
    rcases Nat.lt_or_ge aA jn with h | h
    · exact h
    · have := sent_count_mono_p (a.tr m) isKexinitMsg h; omega
  obtain ⟨k, hk, hres⟩ := deliver_handle a b hs hd hB fairB hBc m jn _ hj (Or.inr (Or.inr rfl)) (Or.inl rfl)
    hn0 hk1 hsv
    (fun k i s hh hk hi hv => by
      refine wrongGuess_false sideB _ _ aA jn i s _ hh haA' hj haj hv hi hk1 ?_
      intro sq kp c' s' hp hc' hfk hgw' hns
      obtain ⟨s1, kB, hp1, hcB, hcA⟩ := hpeer k (by omega)
      rw [hp1] at hp; simp at hp; obtain ⟨-, rfl⟩ := hp
      -- RFC 4253 §7.1: the packet after a KEXINIT with first_kex_packet_follows is DISCONNECT or a guess
      obtain ⟨-, -, -, -, hk⟩ := connOk_parts hok
      have hog := (hk 0).1
      have hpm := a.prefix_of_le hm
      have hpm' := a.prefix_of_le hm'
      obtain ⟨w, hw⟩ : ∃ w, ownWindow c.trace 0 = some w := by
        unfold ownWindow; rw [htr, sendPositions_get_prefix hpm' _ haA']; exact ⟨_, rfl⟩
      have hw1 : w.1 = aA := by
        rw [htr] at hw; exact ownWindow_fst hw (sendPositions_get_prefix hpm' _ haA')
      have hown : ownKexinit c.trace 0 = some kA := by
        rw [htr]; exact ownKexinit_of_first (sendPositions_get_prefix (hpm.trans hpm') _ haA)
          (prefix_getElem? (hpm.trans hpm') hkA)
      have hguess := hog w kA hw hown
      rw [hfk] at hguess
      simp only [↓reduceIte] at hguess
      have hns' : nextSend c.trace w.1 = some (jn, .newkeys) := by
        rw [hw1, htr]; exact nextSend_prefix hpm' hns
      rcases hguess jn .newkeys hns' with h | h
      · cases h
      · rw [hside] at h; exact not_guess_newkeys _ _ h)
    (fun _ _ _ _ _ _ _ h => h)
  refine ⟨k, hk, ?_⟩
  rcases hres with hc | ⟨i, s, hi, -⟩ | ⟨-, -, k', f', g', h⟩
  · exact Or.inl hc
  · exact Or.inr ⟨i, s, hi⟩
  · cases h

/-! ## The key exchange completes -/

theorem send_of_first {t : Trace} {jn : Nat} (h : (sendPositions t isNewkeysMsg)[0]? = some jn) :
    Ev.send .newkeys ∈ t := by
  obtain ⟨⟨mn, hmn, hkn⟩, -⟩ := (sendPositions_get _ _ 0 jn).mp h
  have : mn = .newkeys := by cases mn <;> first | rfl | cases hkn
  subst this
  exact List.mem_of_getElem? hmn

/-- The client refused, as a failed key exchange (RFC 4253 §8 step 3), the
KEXDH_REPLY the server sent in the first exchange, in answer to the
KEXDH_INIT the client sent there: the two first KEXINITs `kc` and `ks` (with
DH group `G` negotiated), the client's KEXDH_INIT `e` at position `j`, the
server's processing of it at `i2`, the server's KEXDH_REPLY at `jr`, and the
client's refusal of it at `i`, each with what the receiver had received
before it. -/
def FirstReplyRefused {C S : Party} (x : Exec C S) (m : Nat) : Prop :=
  ∃ N kc ks aC aS n0 G m1 j e m2 i2 s2 m3 jr kS f g i s,
    Firsts x N kc ks aC aS ∧ negotiate rfcCaps kc ks = .ok n0 ∧ dhGroupOf n0.kex = some G ∧
    N ≤ m1 ∧ (j, e) ∈ effectiveInits .client (x.client.tr m1) 0 ∧
    m1 ≤ m2 ∧ (x.server.tr m2)[i2]? = some (.recv s2 (.kexdhInit e) .processed) ∧
    ((recvMsgs ((x.server.tr m2).take i2)).filter isNewkeysMsg).length = 0 ∧
    ((recvMsgs ((x.server.tr m2).take i2)).filter isKexinitMsg).length = 1 ∧
    recvMsgs ((x.server.tr m2).take i2) = sentMsgs ((x.client.tr m1).take j) ∧
    m2 ≤ m3 ∧ (jr, kS, f, g) ∈ sentRepliesIn .server (x.server.tr m3) 0 ∧
    m3 ≤ m ∧ (x.client.tr m)[i]? = some (.recv s (.kexdhReply kS f g) (.refused .kexFailed)) ∧
    recvMsgs ((x.client.tr m).take i) = sentMsgs ((x.server.tr m3).take jr)

/-- `dh_kex_completes`, with the client's refusal stated in full
(`FirstReplyRefused`). -/
theorem dh_kex_core {C S : Party} {PC PS : Prims} {AC AS : AuthPolicy} {EC ES : Env}
    (x : Exec C S) (hf : x.Fair) (hC : PartyLive .client PC AC C) (hS : PartyLive .server PS AS S)
    (hCc : Conforms .client EC x.client) (hSc : Conforms .server ES x.server) :
    ∃ m,
      (Ev.send .newkeys ∈ x.client.tr m ∧ Ev.send .newkeys ∈ x.server.tr m ∧
        (∃ s, Ev.recv s .newkeys .processed ∈ x.client.tr m) ∧
        (∃ s, Ev.recv s .newkeys .processed ∈ x.server.tr m)) ∨
      ¬ NoDisconnect (x.client.tr m) ∨ ¬ NoDisconnect (x.server.tr m) ∨
      FirstReplyRefused x m ∨
      (∃ kc ks, ownKexinit (x.client.tr m) 0 = some kc ∧ ownKexinit (x.server.tr m) 0 = some ks ∧
        ∀ n, negotiate rfcCaps kc ks = .ok n → dhGroupOf n.kex = none) := by
  obtain ⟨N, hN⟩ := firsts x hf hC hS
  rcases hN with (hc | hc) | ⟨kc, ks, aC, aS, hF⟩
  · exact ⟨N, Or.inr (Or.inl hc)⟩
  · exact ⟨N, Or.inr (Or.inr (Or.inl hc))⟩
  by_cases hdh : ∃ n0 G, negotiate rfcCaps kc ks = .ok n0 ∧ dhGroupOf n0.kex = some G
  swap
  · refine ⟨N, Or.inr (Or.inr (Or.inr (Or.inr ⟨kc, ks, ownKexinit_of_first hF.1 hF.2.1,
      ownKexinit_of_first hF.2.2.1 hF.2.2.2.1, fun n hn => ?_⟩)))⟩
    cases hg : dhGroupOf n.kex with
    | none => rfl
    | some G => exact absurd ⟨n, G, hn, hg⟩ hdh
  obtain ⟨n0, G, hneg, hG⟩ := hdh
  -- RFC 4253 §8 step 1: the client's KEXDH_INIT
  obtain ⟨m1, hm1, h1⟩ := client_init x hf hC hCc hSc hF hneg hG
  rcases h1 with (hc | hc) | ⟨j, e, hje⟩
  · exact ⟨m1, Or.inr (Or.inl hc)⟩
  · exact ⟨m1, Or.inr (Or.inr (Or.inl hc))⟩
  -- step 2: the server processes it and answers
  obtain ⟨m2, hm2, h2⟩ := server_init x hf hS hCc hSc hF hneg hG m1 j hm1 e hje
  rcases h2 with (hc | hc) | ⟨i, s, hi, hn0, hk1, hv2⟩
  · exact ⟨m2, Or.inr (Or.inl hc)⟩
  · exact ⟨m2, Or.inr (Or.inr (Or.inl hc))⟩
  obtain ⟨m3, hm3, h3⟩ := server_reply x.server hS hf.serverActs m2 i s e hi hn0 hk1
  rcases h3 with hc | ⟨jr, kS, f, g, hr⟩
  · exact ⟨m3, Or.inr (Or.inr (Or.inl hc))⟩
  have hN3 : N ≤ m3 := by omega
  -- §7.3: the server's NEWKEYS
  obtain ⟨m4, hm4, h4⟩ := server_newkeys x hS hf.serverActs hF m3 jr hN3 kS f g hr
  rcases h4 with hc | ⟨jn, hjn⟩
  · exact ⟨m4, Or.inr (Or.inr (Or.inl hc))⟩
  -- step 3: the client processes the reply
  obtain ⟨m5, hm5, h5⟩ := client_reply x hf hC hCc hSc hF hneg hG m3 jr hN3 kS f g hr
  rcases h5 with (hc | hc) | ⟨i', s', hi', hv'⟩ | ⟨i', s', hi', hn0', hk1'⟩
  · exact ⟨m5, Or.inr (Or.inl hc)⟩
  · exact ⟨m5, Or.inr (Or.inr (Or.inl hc))⟩
  · exact ⟨m5, Or.inr (Or.inr (Or.inr (Or.inl ⟨N, kc, ks, aC, aS, n0, G, m1, j, e, m2, i, s, m3, jr, kS, f,
      g, i', s', hF, hneg, hG, hm1, hje, hm2, hi, hn0, hk1, hv2, hm3, hr, hm5, hi', hv'⟩)))⟩
  -- §7.3: the client's NEWKEYS
  obtain ⟨m6, hm6, h6⟩ := client_newkeys x.client hC hf.clientActs m5 i' s' kS f g hi' hn0' hk1'
  rcases h6 with hc | ⟨jc, hjc⟩
  · exact ⟨m6, Or.inr (Or.inl hc)⟩
  -- each NEWKEYS reaches the other side, which processes it
  obtain ⟨m7, hm7, h7⟩ := newkeys_crosses x.client x.server x.toServer hf.deliversToServer hS hf.serverActs
    hCc hSc N aC kc hF.1 hF.2.1
    (fun k hk => by
      obtain ⟨-, -, -, -, ⟨s1, hp1⟩, -⟩ := hF.later hk
      exact ⟨s1, (kc, ks), hp1, (hF.later hk).pairS, hF.pairC⟩)
    m6 jc (by omega) hjc
  rcases h7 with hc | ⟨i7, s7, hi7⟩
  · exact ⟨m7, Or.inr (Or.inr (Or.inl hc))⟩
  obtain ⟨m8, hm8, h8⟩ := newkeys_crosses x.server x.client x.toClient hf.deliversToClient hC hf.clientActs
    hSc hCc N aS ks hF.2.2.1 hF.2.2.2.1
    (fun k hk => by
      obtain ⟨-, -, -, -, -, ⟨s2, hp2⟩⟩ := hF.later hk
      exact ⟨s2, (kc, ks), hp2, (hF.later hk).pairC, hF.pairS⟩)
    m4 jn (by omega) hjn
  rcases h8 with hc | ⟨i8, s8, hi8⟩
  · exact ⟨m8, Or.inr (Or.inl hc)⟩
  -- all four, at the latest of these moments
  let M := max (max m4 m6) (max m7 m8)
  refine ⟨M, Or.inl ⟨?_, ?_, ⟨s8, ?_⟩, ⟨s7, ?_⟩⟩⟩
  · exact (x.client.prefix_of_le (show m6 ≤ M by omega)).subset (send_of_first hjc)
  · exact (x.server.prefix_of_le (show m4 ≤ M by omega)).subset (send_of_first hjn)
  · exact (x.client.prefix_of_le (show m8 ≤ M by omega)).subset (List.mem_of_getElem? hi8)
  · exact (x.server.prefix_of_le (show m7 ≤ M by omega)).subset (List.mem_of_getElem? hi7)

/-- RFC 4253 §7.3, "Key exchange ends by each side sending an
SSH_MSG_NEWKEYS message", for the first key exchange of a conforming client
and a conforming server over one connection under the RFCs' fairness: after
a finite time each side has sent NEWKEYS and processed the other side's
NEWKEYS; or a party has closed the connection (RFC 4253 §11.1); or the
client did not accept the server's host key or signature and refused the
KEXDH_REPLY (RFC 4253 §8 step 3: "C verifies that K_S really is the host key
for S"); or the first exchange negotiated no Diffie-Hellman group method of
RFC 4253 §8 (this theorem covers those methods). -/
theorem dh_kex_completes {C S : Party} {PC PS : Prims} {AC AS : AuthPolicy} {EC ES : Env}
    (x : Exec C S) (hf : x.Fair) (hC : PartyLive .client PC AC C) (hS : PartyLive .server PS AS S)
    (hCc : Conforms .client EC x.client) (hSc : Conforms .server ES x.server) :
    ∃ m,
      (Ev.send .newkeys ∈ x.client.tr m ∧ Ev.send .newkeys ∈ x.server.tr m ∧
        (∃ s, Ev.recv s .newkeys .processed ∈ x.client.tr m) ∧
        (∃ s, Ev.recv s .newkeys .processed ∈ x.server.tr m)) ∨
      ¬ NoDisconnect (x.client.tr m) ∨ ¬ NoDisconnect (x.server.tr m) ∨
      (∃ s k f g, Ev.recv s (.kexdhReply k f g) (.refused .kexFailed) ∈ x.client.tr m) ∨
      (∃ kc ks, ownKexinit (x.client.tr m) 0 = some kc ∧ ownKexinit (x.server.tr m) 0 = some ks ∧
        ∀ n, negotiate rfcCaps kc ks = .ok n → dhGroupOf n.kex = none) := by
  obtain ⟨m, h⟩ := dh_kex_core x hf hC hS hCc hSc
  refine ⟨m, ?_⟩
  rcases h with h | h | h | ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, kS, f, g, i, s, -, -, -, -, -, -, -, -, -, -,
      -, -, -, hi, -⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨s, kS, f, g, List.mem_of_getElem? hi⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

/-! ## The premise can hold: the witness session -/

namespace Witness

open Ssh.Witness Ssh.WitnessServer Ssh.Liveness.Witness

theorem client_conforms (P : Prims) (sign : Bytes → Bytes) (A : AuthPolicy) (h : PrimsOk P sign) :
    Conforms .client (envC P A) (Liveness.Witness.client P sign) := fun n =>
  ⟨max n 34, Nat.le_max_left _ _, conn P sign, sentBytes P, readBytes P sign, rfl,
    (client_full P sign (Nat.le_max_right _ _)).symm, client_connOk P sign A h⟩

theorem server_conforms (P : Prims) (sign : Bytes → Bytes) (h : PrimsOk P sign) :
    Conforms .server (envS P) (Liveness.Witness.server P sign) := fun n =>
  ⟨max n 34, Nat.le_max_left _ _, sconn P sign, readBytes P sign, sentBytes P, rfl,
    (server_full P sign (Nat.le_max_right _ _)).symm, server_connOk P sign h⟩

/-- The premise of `dh_kex_completes` can hold: the witness client and server
meet `PartyLive`, run the whole session as a fair execution, and their
connections meet `ConnOk`. -/
theorem premise_holds :
    PartyLive .client witnessPrims policy (clientParty witnessPrims witnessSign) ∧
    PartyLive .server witnessPrims policy (serverParty witnessPrims witnessSign) ∧
    (exec witnessPrims witnessSign).Fair ∧
    Conforms .client (envC witnessPrims policy) (exec witnessPrims witnessSign).client ∧
    Conforms .server (envS witnessPrims) (exec witnessPrims witnessSign).server :=
  ⟨(fair_exec witnessPrims witnessSign).1, (fair_exec witnessPrims witnessSign).2.1,
    (fair_exec witnessPrims witnessSign).2.2,
    client_conforms witnessPrims witnessSign policy witnessPrims_ok,
    server_conforms witnessPrims witnessSign witnessPrims_ok⟩

/-- In that execution the key exchange completes while the connection is
open: the conclusion of `dh_kex_completes` holds by its first case, not by a
close, a refusal or another method. After twelve steps each side has sent
NEWKEYS and processed the other's. -/
theorem completes_open (P : Prims) (sign : Bytes → Bytes) :
    (Ev.send .newkeys ∈ (exec P sign).client.tr 12 ∧ Ev.send .newkeys ∈ (exec P sign).server.tr 12 ∧
      Ev.recv 2 .newkeys .processed ∈ (exec P sign).client.tr 12 ∧
      Ev.recv 2 .newkeys .processed ∈ (exec P sign).server.tr 12) ∧
    NoDisconnect ((exec P sign).client.tr 12) ∧ NoDisconnect ((exec P sign).server.tr 12) := by
  have hc : (exec P sign).client.tr 12 = (run P sign).take 6 := rfl
  have hs : (exec P sign).server.tr 12 = (srun P sign).take 6 := rfl
  rw [hc, hs]
  refine ⟨⟨by simp [run], by simp [srun], by simp [run], by simp [srun]⟩, ?_, ?_⟩
  · intro e he
    simp [run] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro e he
    simp [srun] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end Witness

end Handshake
end Ssh
