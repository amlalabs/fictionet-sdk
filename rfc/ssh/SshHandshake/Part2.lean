import SshHandshake.Part1

namespace Ssh
namespace Handshake

open Liveness

/-! ## The packet after the peer's KEXINIT -/

/-- When the receiver at position i had received exactly what the sender had
sent before position j, with one KEXINIT among it, and i is the next packet
after the receiver's k-th received KEXINIT, then k = 0 and j is the sender's
next send after its first KEXINIT. -/
theorem guess_index (tS tR : Trace) (a j i s : Nat) (mj : Msg) (hh : Handling)
    (ha : (sendPositions tS isKexinitMsg)[0]? = some a) (hj : tS[j]? = some (.send mj)) (haj : a < j)
    (hview : recvMsgs (tR.take i) = sentMsgs (tS.take j)) (hi : tR[i]? = some (.recv s mj hh))
    (hk1 : ((sentMsgs (tS.take j)).filter isKexinitMsg).length = 1)
    (k : Nat) (w : Nat × Nat) (hw : peerWindow tR k = some w)
    (hn : (nextRecv tR w.1).map (·.1) = some i) :
    k = 0 ∧ nextSend tS a = some (j, mj) := by
  unfold peerWindow at hw
  cases hx : (recvPositions tR isKexinitMsg)[k]? with
  | none => rw [hx] at hw; cases hw
  | some x =>
    rw [hx] at hw
    simp only [Option.map_some, Option.some.injEq] at hw
    subst hw
    simp only at hn
    obtain ⟨⟨sx, mx, hx', hmx, hkx⟩, hcx⟩ := (recvPositions_get tR isKexinitMsg k x).mp hx
    cases hnr : nextRecv tR x with
    | none => rw [hnr] at hn; cases hn
    | some r =>
      obtain ⟨i', m', h'⟩ := r
      rw [hnr] at hn
      simp at hn
      subst hn
      have hidx := nextRecv_index hnr
      obtain ⟨hxi, -, -⟩ := (nextRecv_iff tR x i' m' h').mp hnr
      -- the KEXINIT at x is among what was received before i'
      have hcount := recv_count_mono_p tR isKexinitMsg (show x + 1 ≤ i' by omega)
      rw [recv_count_at hmx, hview] at hcount
      simp [List.filter_append, hkx, hcx, hk1] at hcount
      have hk0 : k = 0 := by omega
      subst hk0
      refine ⟨rfl, ?_⟩
      obtain ⟨⟨ka, hka, hkk⟩, hca⟩ := (sendPositions_get tS isKexinitMsg 0 a).mp ha
      -- both first KEXINITs sit at one index of the list sent before j
      have hpre1 : recvMsgs (tR.take x) ++ [mx] <+: sentMsgs (tS.take j) := by
        rw [← recv_count_at hmx, ← hview]
        rw [show tR.take (x + 1) = (tR.take i').take (x + 1) by
          rw [List.take_take, Nat.min_eq_left (by omega)]]
        exact recvMsgs_take_prefix _ _
      have hpre2 : sentMsgs (tS.take a) ++ [ka] <+: sentMsgs (tS.take j) := by
        rw [← sent_count_at hka]
        rw [show tS.take (a + 1) = (tS.take j).take (a + 1) by
          rw [List.take_take, Nat.min_eq_left (by omega)]]
        exact sentMsgs_take_prefix _ _
      have heq := first_kexinit_unique hpre1 hpre2 hkx hkk (filter_length_eq_zero hcx)
        (filter_length_eq_zero hca)
      apply nextSend_of_index hka hj
      rw [← hview, hidx, recv_count_at hmx]
      simp
      omega

/-- The packet at position i is not the packet after a wrong guess
(`wrongGuessAt`), when it is not the sender's next send after its first
KEXINIT or the guess was right. -/
theorem wrongGuess_false (side : Side) (tS tR : Trace) (a j i s : Nat) (mj : Msg) (hh : Handling)
    (ha : (sendPositions tS isKexinitMsg)[0]? = some a) (hj : tS[j]? = some (.send mj)) (haj : a < j)
    (hview : recvMsgs (tR.take i) = sentMsgs (tS.take j)) (hi : tR[i]? = some (.recv s mj hh))
    (hk1 : ((sentMsgs (tS.take j)).filter isKexinitMsg).length = 1)
    (hg : ∀ sq kp c s', peerKexinit tR 0 = some (sq, kp) → kexPairMsgs side tR 0 = some (c, s') →
      kp.firstKexFollows = true → guessWrong rfcCaps c s' = true → nextSend tS a ≠ some (j, mj)) :
    wrongGuessAt side tR i = false := by
  unfold wrongGuessAt
  rw [List.any_eq_false]
  intro k _
  split
  · rename_i w sq kp c s' hw hp hc
    cases hf : kp.firstKexFollows
    · simp
    cases hgw : guessWrong rfcCaps c s'
    · simp
    cases hn : (nextRecv tR w.1).map (·.1) == some i
    · simp
    exfalso
    have hn' : (nextRecv tR w.1).map (·.1) = some i := by simpa using hn
    obtain ⟨rfl, hns⟩ := guess_index tS tR a j i s mj hh ha hj haj hview hi hk1 k w hw hn'
    exact hg sq kp c s' hp hc hf hgw hns
  · simp

/-! ## How a conforming receiver handles the key exchange messages -/

/-- A conforming receiver handles a KEXDH_INIT, a KEXDH_REPLY or a NEWKEYS
that the peer may send there (its role allows it, the peer is in its key
exchange window), that is not the packet after a wrong guess, that keeps
the sender's content rules and whose DH value is in range: it processes it,
or refuses it for strict KEX (strict KEX §3.2), or, the client only, refuses
it because the key exchange failed (RFC 4253 §8 step 3). -/
theorem handled (P : Prims) (c : Conn) (hH : HandlingOk P c) (i s : Nat) (m : Msg) (hh : Handling)
    (hev : c.trace[i]? = some (.recv s m hh))
    (hm : (∃ e, m = .kexdhInit e) ∨ (∃ k f g, m = .kexdhReply k f g) ∨ m = .newkeys)
    (hsend : senderOf m = none ∨ senderOf m = some (otherSide c.side))
    (hwin : peerInKexWindow c.trace i = true) (hng : wrongGuessAt c.side c.trace i = false)
    (hsv : m.SendValid) (hdv : ¬ DhValueBad c.side c.trace i m) :
    hh = .processed ∨ hh = .refused .strictKex ∨
      (c.side = .client ∧ hh = .refused .kexFailed ∧ ∃ k f g, m = .kexdhReply k f g) := by
  obtain ⟨-, hcase⟩ := hH i s m hh hev
  have hnum : msgNum m = 30 ∨ msgNum m = 31 ∨ msgNum m = 21 := by
    rcases hm with ⟨e, rfl⟩ | ⟨k, f, g, rfl⟩ | rfl
    · exact Or.inl (msgNum_kexdhInit e)
    · exact Or.inr (Or.inl (msgNum_kexdhReply k f g))
    · exact Or.inr (Or.inr msgNum_newkeys)
  have hunrec : isUnrec m = false := by rcases hm with ⟨e, rfl⟩ | ⟨k, f, g, rfl⟩ | rfl <;> rfl
  cases hh with
  | processed => exact Or.inl rfl
  | ignored =>
    exfalso
    rcases hcase with ⟨d, rfl⟩ | ⟨a, ms, l, rfl⟩ | hu | hw | ⟨ci, r, w, q, -, -, -, rfl, -⟩ |
        ⟨-, ⟨u, sv, a, rfl⟩, -⟩ | ⟨hd, -⟩
    · simp at hm
    · simp at hm
    · rw [hunrec] at hu; cases hu
    · rw [hng] at hw; cases hw
    · simp at hm
    · simp at hm
    · rcases hm with ⟨e, rfl⟩ | ⟨k, f, g, rfl⟩ | rfl <;> cases hd
  | refused r =>
    cases r with
    | strictKex => exact Or.inr (Or.inl rfl)
    | kexFailed =>
      obtain ⟨hc, hr⟩ := hcase
      refine Or.inr (Or.inr ⟨hc, rfl, ?_⟩)
      rcases hr with ⟨k, f, g, rfl, -⟩ | ⟨k, q, g, rfl, -⟩ | ⟨k, f, g, rfl, -⟩
      · exact ⟨k, f, g, rfl⟩
      · rcases hm with ⟨e, h⟩ | ⟨k', f', g', h⟩ | h <;> cases h
      · rcases hm with ⟨e, h⟩ | ⟨k', f', g', h⟩ | h <;> cases h
    | kexWindow =>
      exfalso
      obtain ⟨-, hk, -⟩ := hcase
      rcases hnum with h | h | h <;> rw [h] at hk <;> cases hk
    | beforeAuth =>
      exfalso
      obtain ⟨-, hk, -⟩ := hcase
      omega
    | content =>
      exfalso
      rcases hcase with ⟨hn, -⟩ | ⟨-, n, body, e, rfl, -⟩
      · exact hn hsv
      · cases hunrec
    | dhValue =>
      exfalso
      rcases hcase with hd | hd | hd
      · exact hdv hd
      · rcases hm with ⟨e, rfl⟩ | ⟨k, f, g, rfl⟩ | rfl <;> simp [EcdhValueBad] at hd
      · rcases hm with ⟨e, rfl⟩ | ⟨k, f, g, rfl⟩ | rfl <;> simp [GexValueBad] at hd
    | outOfState =>
      exfalso
      obtain ⟨hpc, -⟩ := hcase
      apply hpc
      refine ⟨hsend, ?_⟩
      rcases hm with ⟨e, rfl⟩ | ⟨k, f, g, rfl⟩ | rfl <;> exact hwin

/-! ## Membership in the trace accessors -/

theorem mem_indexedFrom_iff {α : Type} (k : Nat) (l : List α) (i : Nat) (x : α) :
    (i, x) ∈ indexedFrom k l ↔ k ≤ i ∧ l[i - k]? = some x := by
  induction l generalizing k with
  | nil => simp [indexedFrom]
  | cons y l ih =>
    simp only [indexedFrom, List.mem_cons, Prod.mk.injEq, ih]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨h1, h2⟩)
      · simp
      · refine ⟨by omega, ?_⟩
        rw [show i - k = (i - (k + 1)) + 1 by omega, List.getElem?_cons_succ]
        exact h2
    · rintro ⟨h1, h2⟩
      rcases Nat.eq_or_lt_of_le h1 with rfl | h1
      · left; simp at h2; exact ⟨rfl, h2.symm⟩
      · right
        refine ⟨by omega, ?_⟩
        rw [show i - k = (i - (k + 1)) + 1 by omega, List.getElem?_cons_succ] at h2
        exact h2

theorem mem_indexed_iff {α : Type} (l : List α) (i : Nat) (x : α) : (i, x) ∈ indexed l ↔ l[i]? = some x := by
  unfold indexed; rw [mem_indexedFrom_iff]; simp

theorem mem_processedInitsIn (t : Trace) (w : Nat × Nat) (i : Nat) (e : Int) :
    (i, e) ∈ processedInitsIn t w ↔
      (∃ s, t[i]? = some (.recv s (.kexdhInit e) .processed)) ∧ w.1 < i ∧ i < w.2 := by
  unfold processedInitsIn
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨i', ev⟩, hm, hf⟩
    rw [mem_indexed_iff] at hm
    rcases ev with _ | ⟨s0, m0, h0⟩ | _ <;> try (simp at hf; done)
    rcases h0 with _ | _ | _ <;> try (simp at hf; done)
    cases m0 <;> try (simp at hf; done)
    simp only [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at hf
    obtain ⟨⟨h1, h2⟩, rfl, rfl⟩ := hf
    exact ⟨⟨s0, hm⟩, h1, h2⟩
  · rintro ⟨⟨s, hs⟩, h1, h2⟩
    exact ⟨(i, .recv s (.kexdhInit e) .processed), (mem_indexed_iff _ _ _).mpr hs, by simp [h1, h2]⟩

theorem mem_processedRepliesIn (t : Trace) (w : Nat × Nat) (i : Nat) (k : Bytes) (f : Int) (g : Bytes) :
    (i, k, f, g) ∈ processedRepliesIn t w ↔
      (∃ s, t[i]? = some (.recv s (.kexdhReply k f g) .processed)) ∧ w.1 < i ∧ i < w.2 := by
  unfold processedRepliesIn
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨i', ev⟩, hm, hf⟩
    rw [mem_indexed_iff] at hm
    rcases ev with _ | ⟨s0, m0, h0⟩ | _ <;> try (simp at hf; done)
    rcases h0 with _ | _ | _ <;> try (simp at hf; done)
    cases m0 <;> try (simp at hf; done)
    simp only [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at hf
    obtain ⟨⟨h1, h2⟩, rfl, rfl, rfl, rfl⟩ := hf
    exact ⟨⟨s0, hm⟩, h1, h2⟩
  · rintro ⟨⟨s, hs⟩, h1, h2⟩
    exact ⟨(i, .recv s (.kexdhReply k f g) .processed), (mem_indexed_iff _ _ _).mpr hs, by simp [h1, h2]⟩

theorem mem_sentIn (t : Trace) (w : Nat × Nat) (j : Nat) (m : Msg) :
    (j, m) ∈ sentIn t w ↔ t[j]? = some (.send m) ∧ w.1 < j ∧ j < w.2 := by
  unfold sentIn
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨i', ev⟩, hm, hf⟩
    rw [mem_indexed_iff] at hm
    cases ev with
    | send m' =>
      simp only at hf
      split at hf
      · simp at hf; obtain ⟨rfl, rfl⟩ := hf
        exact ⟨hm, by assumption⟩
      · cases hf
    | recv => simp at hf
    | closed => simp at hf
  · rintro ⟨hs, h1, h2⟩
    exact ⟨(j, .send m), (mem_indexed_iff _ _ _).mpr hs, by simp [h1, h2]⟩

theorem mem_methodSentIn (side : Side) (t : Trace) (k j : Nat) (m : Msg) :
    (j, m) ∈ methodSentIn side t k ↔ ∃ w, ownWindow t k = some w ∧ (j, m) ∈ sentIn t w ∧
      (ownGuessWrong side t k = true → (nextSend t w.1).map (·.1) ≠ some j) := by
  unfold methodSentIn
  cases hw : ownWindow t k with
  | none => simp
  | some w =>
    simp only [Option.some.injEq, exists_eq_left']
    cases hg : ownGuessWrong side t k
    · simp
    · simp only [↓reduceIte, List.mem_filter, forall_const]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun h => ?_⟩
        rw [h] at h2; simp at h2
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        cases hn : (nextSend t w.1).map (·.1) with
        | none => rfl
        | some x =>
          have : x ≠ j := fun h => h2 (by rw [hn, h])
          simp [Ne.symm this]

theorem mem_effectiveInits (side : Side) (t : Trace) (k j : Nat) (e : Int) :
    (j, e) ∈ effectiveInits side t k ↔ (j, .kexdhInit e) ∈ methodSentIn side t k := by
  unfold effectiveInits kexdhInitsOf
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨j', m'⟩, hm, hf⟩
    cases m' <;> simp at hf
    obtain ⟨rfl, rfl⟩ := hf
    exact hm
  · intro h
    exact ⟨_, h, rfl⟩

theorem mem_sentRepliesIn (side : Side) (t : Trace) (k' j : Nat) (k : Bytes) (f : Int) (g : Bytes) :
    (j, k, f, g) ∈ sentRepliesIn side t k' ↔ (j, .kexdhReply k f g) ∈ methodSentIn side t k' := by
  unfold sentRepliesIn
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨j', m'⟩, hm, hf⟩
    cases m' <;> simp at hf
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hf
    exact hm
  · intro h
    exact ⟨_, h, rfl⟩

/-! ## What stays as a trace grows -/

theorem ownKexinit_prefix {t t' : Trace} (hp : t <+: t') {k : Nat} {x : KexInit}
    (h : ownKexinit t k = some x) : ownKexinit t' k = some x :=
  Witness.getElem?_of_prefix ((sentMsgs_prefix hp).filterMap kexinitOf) h

theorem recvSeqMsgs_prefix {t t' : Trace} (hp : t <+: t') : recvSeqMsgs t <+: recvSeqMsgs t' := by
  obtain ⟨u, rfl⟩ := hp
  simp only [recvSeqMsgs, List.filterMap_append]
  exact List.prefix_append _ _

theorem peerKexinit_prefix {t t' : Trace} (hp : t <+: t') {k : Nat} {x : Nat × KexInit}
    (h : peerKexinit t k = some x) : peerKexinit t' k = some x :=
  Witness.getElem?_of_prefix ((recvSeqMsgs_prefix hp).filterMap _) h

theorem kexPairMsgs_prefix {t t' : Trace} (hp : t <+: t') (side : Side) {k : Nat} {x : KexInit × KexInit}
    (h : kexPairMsgs side t k = some x) : kexPairMsgs side t' k = some x := by
  unfold kexPairMsgs at h ⊢
  cases ho : ownKexinit t k with
  | none => rw [ho] at h; cases h
  | some o =>
    cases hq : peerKexinit t k with
    | none => rw [ho, hq] at h; cases h
    | some q =>
      rw [ownKexinit_prefix hp ho, peerKexinit_prefix hp hq]
      rw [ho, hq] at h
      exact h

theorem ownGuessWrong_prefix {t t' : Trace} (hp : t <+: t') (side : Side) {k : Nat}
    (h : (kexPairMsgs side t k).isSome = true) : ownGuessWrong side t' k = ownGuessWrong side t k := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h
  have ho : (ownKexinit t k).isSome = true := by
    unfold kexPairMsgs at hx
    cases ho : ownKexinit t k with
    | none => rw [ho] at hx; cases hx
    | some _ => rfl
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp ho
  unfold ownGuessWrong
  rw [ownKexinit_prefix hp ho, kexPairMsgs_prefix hp side hx, ho, hx]

theorem sendPositions_get_prefix {t t' : Trace} (hp : t <+: t') (p : Msg → Bool) {k x : Nat}
    (h : (sendPositions t p)[k]? = some x) : (sendPositions t' p)[k]? = some x :=
  Witness.getElem?_of_prefix (sendPositions_prefix hp p) h

theorem recvPositions_get_prefix {t t' : Trace} (hp : t <+: t') (p : Msg → Bool) {k x : Nat}
    (h : (recvPositions t p)[k]? = some x) : (recvPositions t' p)[k]? = some x :=
  Witness.getElem?_of_prefix (recvPositions_prefix hp p) h

/-- A position that is not the k-th send with p in a trace, and lies past
its end, is not the k-th in an extension either: the k-th of the extension
lies at or past the end of the trace. -/
theorem sendPositions_none_prefix {t t' : Trace} (hp : t <+: t') (p : Msg → Bool) {k x : Nat}
    (h : (sendPositions t p)[k]? = none) (h' : (sendPositions t' p)[k]? = some x) : t.length ≤ x := by
  rcases Nat.lt_or_ge x t.length with hx | hx
  · exfalso
    obtain ⟨⟨m, hm, hpm⟩, hc⟩ := (sendPositions_get t' p k x).mp h'
    have hm' : t[x]? = some (.send m) := by
      obtain ⟨u, rfl⟩ := hp; rwa [List.getElem?_append_left hx] at hm
    have hc' : ((sentMsgs (t.take x)).filter p).length = k := by
      obtain ⟨u, rfl⟩ := hp; rwa [List.take_append_of_le_length (by omega)] at hc
    have := (sendPositions_get t p k x).mpr ⟨⟨m, hm', hpm⟩, hc'⟩
    rw [h] at this; cases this
  · exact hx

theorem recvPositions_none_prefix {t t' : Trace} (hp : t <+: t') (p : Msg → Bool) {k x : Nat}
    (h : (recvPositions t p)[k]? = none) (h' : (recvPositions t' p)[k]? = some x) : t.length ≤ x := by
  rcases Nat.lt_or_ge x t.length with hx | hx
  · exfalso
    obtain ⟨⟨s, m, hh, hm, hpm⟩, hc⟩ := (recvPositions_get t' p k x).mp h'
    have hm' : t[x]? = some (.recv s m hh) := by
      obtain ⟨u, rfl⟩ := hp; rwa [List.getElem?_append_left hx] at hm
    have hc' : ((recvMsgs (t.take x)).filter p).length = k := by
      obtain ⟨u, rfl⟩ := hp; rwa [List.take_append_of_le_length (by omega)] at hc
    have := (recvPositions_get t p k x).mpr ⟨⟨s, m, hh, hm', hpm⟩, hc'⟩
    rw [h] at this; cases this
  · exact hx

theorem ownWindow_prefix {t t' : Trace} (hp : t <+: t') {k a e : Nat} (h : ownWindow t k = some (a, e)) :
    ∃ e', ownWindow t' k = some (a, e') ∧ e ≤ e' := by
  unfold ownWindow at h ⊢
  cases ha : (sendPositions t isKexinitMsg)[k]? with
  | none => rw [ha] at h; cases h
  | some a' =>
    rw [ha] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [sendPositions_get_prefix hp _ ha]
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and, exists_eq_left']
    cases hn : (sendPositions t isNewkeysMsg)[k]? with
    | some x => rw [sendPositions_get_prefix hp _ hn]; simp
    | none =>
      simp only [Option.getD_none]
      cases hn' : (sendPositions t' isNewkeysMsg)[k]? with
      | none => simp; exact hp.length_le
      | some x => simpa using sendPositions_none_prefix hp _ hn hn'

theorem peerWindow_prefix {t t' : Trace} (hp : t <+: t') {k a e : Nat} (h : peerWindow t k = some (a, e)) :
    ∃ e', peerWindow t' k = some (a, e') ∧ e ≤ e' := by
  unfold peerWindow at h ⊢
  cases ha : (recvPositions t isKexinitMsg)[k]? with
  | none => rw [ha] at h; cases h
  | some a' =>
    rw [ha] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [recvPositions_get_prefix hp _ ha]
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and, exists_eq_left']
    cases hn : (recvPositions t isNewkeysMsg)[k]? with
    | some x => rw [recvPositions_get_prefix hp _ hn]; simp
    | none =>
      simp only [Option.getD_none]
      cases hn' : (recvPositions t' isNewkeysMsg)[k]? with
      | none => simp; exact hp.length_le
      | some x => simpa using recvPositions_none_prefix hp _ hn hn'

theorem pairKnownAt_prefix {t t' : Trace} (hp : t <+: t') {k i : Nat} (h : pairKnownAt t k = some i) :
    pairKnownAt t' k = some i := by
  unfold pairKnownAt at h ⊢
  cases ho : ownWindow t k with
  | none => rw [ho] at h; cases h
  | some o =>
    cases hq : peerWindow t k with
    | none => rw [ho, hq] at h; cases h
    | some q =>
      obtain ⟨e', he', -⟩ := ownWindow_prefix hp ho
      obtain ⟨f', hf', -⟩ := peerWindow_prefix hp hq
      rw [ho, hq] at h
      rw [he', hf']
      exact h

theorem nextSend_prefix {t t' : Trace} (hp : t <+: t') {j i : Nat} {m : Msg} (h : nextSend t j = some (i, m)) :
    nextSend t' j = some (i, m) := by
  obtain ⟨h1, h2, h3⟩ := (nextSend_iff t j i m).mp h
  have hi := lt_of_getElem?_some h2
  obtain ⟨u, rfl⟩ := hp
  refine (nextSend_iff _ j i m).mpr ⟨h1, by rw [List.getElem?_append_left hi]; exact h2, fun y m' hy hyi => ?_⟩
  rw [List.getElem?_append_left (by omega)]
  exact h3 y m' hy hyi

theorem methodSentIn_prefix {t t' : Trace} (hp : t <+: t') (side : Side) {k j : Nat} {m : Msg}
    (hk : (kexPairMsgs side t k).isSome = true) (h : (j, m) ∈ methodSentIn side t k) :
    (j, m) ∈ methodSentIn side t' k := by
  obtain ⟨⟨a, e⟩, hw, hs, hg⟩ := (mem_methodSentIn side t k j m).mp h
  obtain ⟨hj, haj, hje⟩ := (mem_sentIn t _ j m).mp hs
  obtain ⟨e', hw', hee⟩ := ownWindow_prefix hp hw
  refine (mem_methodSentIn side t' k j m).mpr ⟨(a, e'), hw', ?_, ?_⟩
  · refine (mem_sentIn t' _ j m).mpr ⟨?_, haj, by simp at hje ⊢; omega⟩
    exact Witness.getElem?_of_prefix hp hj
  · intro hg'
    rw [ownGuessWrong_prefix hp side hk] at hg'
    have hne := hg hg'
    cases hn : nextSend t a with
    | none =>
      exfalso
      exact (nextSend_none t a).mp hn j m haj hj
    | some r =>
      rw [hn] at hne
      simp only at hne ⊢
      rw [nextSend_prefix hp hn]
      exact hne

/-! ## Windows that cover a position -/

theorem pos_of_count {l : List Msg} {p : Msg → Bool} (h : 1 ≤ (l.filter p).length) : ∃ m ∈ l, p m = true := by
  cases hl : l.filter p with
  | nil => rw [hl] at h; simp at h
  | cons x _ =>
    have : x ∈ l.filter p := by rw [hl]; simp
    exact ⟨x, (List.mem_filter.mp this).1, (List.mem_filter.mp this).2⟩

/-- A receive after one received KEXINIT and before any received NEWKEYS lies
in the peer's window of the first key exchange. -/
theorem peer_window_covers (t : Trace) (i s : Nat) (m : Msg) (hh : Handling)
    (hi : t[i]? = some (.recv s m hh)) (hm : isNewkeysMsg m = false)
    (hn : ((recvMsgs (t.take i)).filter isNewkeysMsg).length = 0)
    (hk : 1 ≤ ((recvMsgs (t.take i)).filter isKexinitMsg).length) :
    ∃ p0 b, peerWindow t 0 = some (p0, b) ∧ p0 < i ∧ i < b := by
  have hlen : 0 < (recvPositions t isKexinitMsg).length := by
    rw [recvPositions_length]
    have := ((recvMsgs_take_prefix t i).filter isKexinitMsg).length_le
    omega
  obtain ⟨p0, hp0⟩ : ∃ p0, (recvPositions t isKexinitMsg)[0]? = some p0 :=
    ⟨_, List.getElem?_eq_getElem hlen⟩
  obtain ⟨-, hc0⟩ := (recvPositions_get t isKexinitMsg 0 p0).mp hp0
  have hpi : p0 < i := by
    rcases Nat.lt_or_ge p0 i with h | h
    · exact h
    · have := recv_count_mono_p t isKexinitMsg h; omega
  unfold peerWindow
  rw [hp0]
  refine ⟨p0, _, rfl, hpi, ?_⟩
  cases hx : (recvPositions t isNewkeysMsg)[0]? with
  | none => simpa using lt_of_getElem?_some hi
  | some x =>
    simp only [Option.getD_some]
    obtain ⟨⟨sx, mx, hhx, hmx, hkx⟩, -⟩ := (recvPositions_get t isNewkeysMsg 0 x).mp hx
    rcases Nat.lt_trichotomy x i with h | h | h
    · have h1 := recv_count_mono_p t isNewkeysMsg (show x + 1 ≤ i by omega)
      rw [recv_count_at hmx] at h1
      simp [List.filter_append, hkx] at h1
      omega
    · subst h; rw [hi] at hmx; simp at hmx; obtain ⟨-, rfl, -⟩ := hmx; rw [hm] at hkx; cases hkx
    · exact h

/-- A send after one sent KEXINIT and before any sent NEWKEYS lies in the
sender's own window of the first key exchange. -/
theorem own_window_covers (t : Trace) (j : Nat) (m : Msg)
    (hj : t[j]? = some (.send m)) (hm : isNewkeysMsg m = false)
    (hn : ((sentMsgs (t.take j)).filter isNewkeysMsg).length = 0)
    (hk : 1 ≤ ((sentMsgs (t.take j)).filter isKexinitMsg).length) :
    ∃ a e, ownWindow t 0 = some (a, e) ∧ a < j ∧ j < e := by
  have hlen : 0 < (sendPositions t isKexinitMsg).length := by
    rw [sendPositions_length]
    have := ((sentMsgs_take_prefix t j).filter isKexinitMsg).length_le
    omega
  obtain ⟨a, ha⟩ : ∃ a, (sendPositions t isKexinitMsg)[0]? = some a :=
    ⟨_, List.getElem?_eq_getElem hlen⟩
  obtain ⟨-, hc0⟩ := (sendPositions_get t isKexinitMsg 0 a).mp ha
  have haj : a < j := by
    rcases Nat.lt_or_ge a j with h | h
    · exact h
    · have := sent_count_mono_p t isKexinitMsg h; omega
  unfold ownWindow
  rw [ha]
  refine ⟨a, _, rfl, haj, ?_⟩
  cases hx : (sendPositions t isNewkeysMsg)[0]? with
  | none => simpa using lt_of_getElem?_some hj
  | some x =>
    simp only [Option.getD_some]
    obtain ⟨⟨mx, hmx, hkx⟩, -⟩ := (sendPositions_get t isNewkeysMsg 0 x).mp hx
    rcases Nat.lt_trichotomy x j with h | h | h
    · have h1 := sent_count_mono_p t isNewkeysMsg (show x + 1 ≤ j by omega)
      rw [sent_count_at hmx] at h1
      simp [List.filter_append, hkx] at h1
      omega
    · subst h; rw [hj] at hmx; simp at hmx; subst hmx; rw [hm] at hkx; cases hkx
    · exact h

/-- A peer window that starts before a position with at most one KEXINIT
received before it is the window of the first key exchange. -/
theorem peer_window_index (t : Trace) (k x y i : Nat) (hw : peerWindow t k = some (x, y)) (hxi : x < i)
    (h1 : ((recvMsgs (t.take i)).filter isKexinitMsg).length ≤ 1) : k = 0 := by
  unfold peerWindow at hw
  cases hx : (recvPositions t isKexinitMsg)[k]? with
  | none => rw [hx] at hw; cases hw
  | some x' =>
    rw [hx] at hw
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, -⟩ := hw
    obtain ⟨⟨s, m, hh, hm, hk⟩, hc⟩ := (recvPositions_get t isKexinitMsg k x').mp hx
    have := recv_count_mono_p t isKexinitMsg (show x' + 1 ≤ i by omega)
    rw [recv_count_at hm] at this
    simp [List.filter_append, hk, hc] at this
    omega

theorem sendPositions_lt {t : Trace} {p : Msg → Bool} {k x x0 : Nat} (hk : 0 < k)
    (h : (sendPositions t p)[k]? = some x) (h0 : (sendPositions t p)[0]? = some x0) : x0 < x := by
  obtain ⟨⟨m, hm, hpm⟩, hc⟩ := (sendPositions_get t p k x).mp h
  obtain ⟨⟨m0, hm0, hpm0⟩, hc0⟩ := (sendPositions_get t p 0 x0).mp h0
  rcases Nat.lt_or_ge x0 x with h' | h'
  · exact h'
  · have := sent_count_mono_p t p h'; omega

theorem recvPositions_lt {t : Trace} {p : Msg → Bool} {k x x0 : Nat} (hk : 0 < k)
    (h : (recvPositions t p)[k]? = some x) (h0 : (recvPositions t p)[0]? = some x0) : x0 < x := by
  obtain ⟨⟨s, m, hh, hm, hpm⟩, hc⟩ := (recvPositions_get t p k x).mp h
  obtain ⟨⟨s0, m0, hh0, hm0, hpm0⟩, hc0⟩ := (recvPositions_get t p 0 x0).mp h0
  rcases Nat.lt_or_ge x0 x with h' | h'
  · exact h'
  · have := recv_count_mono_p t p h'; omega

/-- Both KEXINITs of exchange k are known later than those of exchange 0. -/
theorem pairKnownAt_index {t : Trace} {k i : Nat} (h : pairKnownAt t k = some i) (h0 : pairKnownAt t 0 = some i) :
    k = 0 := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · exact hk
  exfalso
  unfold pairKnownAt ownWindow peerWindow at h h0
  cases a0 : (sendPositions t isKexinitMsg)[0]? <;> cases b0 : (recvPositions t isKexinitMsg)[0]? <;>
    cases ak : (sendPositions t isKexinitMsg)[k]? <;> cases bk : (recvPositions t isKexinitMsg)[k]? <;>
    simp_all
  rename_i x0 y0 xk yk
  have := sendPositions_lt hk ak a0
  have := recvPositions_lt hk bk b0
  omega

/-! ## What a payload's decoding says about its context -/

theorem kexinit_of_msgNum (ctx : Ctx) (m : Msg) (hd : decodeMsg ctx (encodeMsg m) = .ok m)
    (hn : msgNum m = 20) : isKexinitMsg m = true := by
  cases m with
  | kexinit k => rfl
  | unrecognized n b =>
    have hn' : n = 20 := by
      simp [msgNum, encodeMsg] at hn
      exact MessageWireProps.u8 hn
    subst hn'
    exfalso
    simp only [encodeMsg, List.singleton_append] at hd
    rw [WireProps.decodeMsg_cons, MessageWireProps.run'_ok] at hd
    obtain ⟨r, hd⟩ := hd
    rw [show pBody ctx 20 = (do
      let cookie ← pTake 16
      let kex ← pNameList; let hk ← pNameList
      let ec ← pNameList; let es ← pNameList
      let mc ← pNameList; let ms ← pNameList
      let cc ← pNameList; let cs ← pNameList
      let lc ← pNameList; let ls ← pNameList
      let f ← pBool; let r ← pU32; pEnd
      pure (Msg.kexinit ⟨cookie, kex, hk, ec, es, mc, ms, cc, cs, lc, ls, f, r⟩)) from rfl] at hd
    simp only [MessageWireProps.bind_ok, MessageWireProps.pure_ok] at hd
    simp at hd
  | _ => simp [msgNum, encodeMsg] at hn

/-- A KEX_ECDH_INIT decodes as itself only in an ECDH exchange (RFC 5656
§7.1), and a group exchange request only in a group exchange (RFC 4419
§5). -/
theorem kex_ctx_of_decode (ctx : Ctx) (m : Msg) (hd : decodeMsg ctx (encodeMsg m) = .ok m) :
    ((∃ q, m = .kexEcdhInit q) → ctx.kex = some .ecdh) ∧
    ((∃ n, m = .kexGexRequestOld n) ∨ (∃ a n b, m = .kexGexRequest a n b) → ctx.kex = some .gex) := by
  obtain ⟨kex, auth, ct⟩ := ctx
  constructor
  · rintro ⟨q, rfl⟩
    simp only [encodeMsg, List.singleton_append] at hd
    rw [WireProps.decodeMsg_cons, MessageWireProps.run'_ok] at hd
    obtain ⟨r, hd⟩ := hd
    rcases kex with _ | k
    · rw [show pBody ⟨none, auth, ct⟩ 30 = (do let r ← pRest; pure (Msg.unrecognized 30 r)) from rfl] at hd
      simp only [MessageWireProps.bind_ok, MessageWireProps.pure_ok] at hd
      simp at hd
    · cases k
      · rw [show pBody ⟨some .dh, auth, ct⟩ 30 = (do let e ← pMpint; pEnd; pure (Msg.kexdhInit e))
          from rfl] at hd
        simp only [MessageWireProps.bind_ok, MessageWireProps.pure_ok] at hd
        simp at hd
      · rfl
      · rw [show pBody ⟨some .gex, auth, ct⟩ 30 = (do let m ← pU32; pEnd; pure (Msg.kexGexRequestOld m))
          from rfl] at hd
        simp only [MessageWireProps.bind_ok, MessageWireProps.pure_ok] at hd
        simp at hd
      · rw [show pBody ⟨some .other, auth, ct⟩ 30 = (do let r ← pRest; pure (Msg.unrecognized 30 r))
          from rfl] at hd
        simp only [MessageWireProps.bind_ok, MessageWireProps.pure_ok] at hd
        simp at hd
  · rintro (⟨n, rfl⟩ | ⟨a, n, b, rfl⟩)
    · simp only [encodeMsg, List.singleton_append] at hd
      rw [WireProps.decodeMsg_cons, MessageWireProps.run'_ok] at hd
      obtain ⟨r, hd⟩ := hd
      rcases kex with _ | k
      · rw [show pBody ⟨none, auth, ct⟩ 30 = (do let r ← pRest; pure (Msg.unrecognized 30 r)) from rfl] at hd
        simp only [MessageWireProps.bind_ok, MessageWireProps.pure_ok] at hd
        simp at hd
      · cases k
        · rw [show pBody ⟨some .dh, auth, ct⟩ 30 = (do let e ← pMpint; pEnd; pure (Msg.kexdhInit e))
            from rfl] at hd
          simp only [MessageWireProps.bind_ok, MessageWireProps.pure_ok] at hd
          simp at hd
        · rw [show pBody ⟨some .ecdh, auth, ct⟩ 30 = (do let q ← pStr; pEnd; pure (Msg.kexEcdhInit q))
            from rfl] at hd
          simp only [MessageWireProps.bind_ok, MessageWireProps.pure_ok] at hd
          simp at hd
        · rfl
        · rw [show pBody ⟨some .other, auth, ct⟩ 30 = (do let r ← pRest; pure (Msg.unrecognized 30 r))
            from rfl] at hd
          simp only [MessageWireProps.bind_ok, MessageWireProps.pure_ok] at hd
          simp at hd
    · simp only [encodeMsg, List.append_assoc, List.cons_append] at hd
      rw [WireProps.decodeMsg_cons, MessageWireProps.run'_ok] at hd
      obtain ⟨r, hd⟩ := hd
      by_cases hg : kex = some .gex
      · exact hg
      · exfalso
        rw [show pBody ⟨kex, auth, ct⟩ 34 = (if kex = some .gex then do
            let a ← pU32; let m ← pU32; let b ← pU32; pEnd; pure (Msg.kexGexRequest a m b)
          else do let r ← pRest; pure (Msg.unrecognized 34 r)) from rfl] at hd
        rw [ite_eq_right_of_eq_false _ _ (eq_false hg)] at hd
        simp only [MessageWireProps.bind_ok, MessageWireProps.pure_ok] at hd
        simp at hd

/-! ## The payloads behind the receive events -/

theorem indexedFrom_append {α : Type} (k : Nat) (A B : List α) :
    indexedFrom k (A ++ B) = indexedFrom k A ++ indexedFrom (k + A.length) B := by
  induction A generalizing k with
  | nil => simp [indexedFrom]
  | cons x A ih => simp [indexedFrom, ih]; congr 1; omega

theorem evs_length (f : Nat × Ev → Option (Nat × Nat × Msg))
    (hf : ∀ i s m h, f (i, .recv s m h) = some (i, s, m)) (hs : ∀ i m, f (i, .send m) = none)
    (hc : ∀ i, f (i, .closed) = none) (k : Nat) (A : Trace) :
    ((indexedFrom k A).filterMap f).length = (recvMsgs A).length := by
  induction A generalizing k with
  | nil => rfl
  | cons e A ih =>
    cases e with
    | send m => simp [indexedFrom, hs, ih, recvMsgs_send]
    | closed => simp [indexedFrom, hc, ih, recvMsgs_closed]
    | recv s m h => simp [indexedFrom, hf, ih, recvMsgs_recv]

theorem evs_at (f : Nat × Ev → Option (Nat × Nat × Msg))
    (hf : ∀ i s m h, f (i, .recv s m h) = some (i, s, m)) (hs : ∀ i m, f (i, .send m) = none)
    (hc : ∀ i, f (i, .closed) = none) (t : Trace) (i s : Nat) (m : Msg) (hh : Handling)
    (hi : t[i]? = some (.recv s m hh)) :
    ((indexed t).filterMap f)[(recvMsgs (t.take i)).length]? = some (i, s, m) := by
  obtain ⟨A, B, rfl, rfl⟩ := split_at hi
  rw [List.take_left' rfl]
  unfold indexed
  rw [indexedFrom_append, List.filterMap_append, List.getElem?_append_right
    (by rw [evs_length f hf hs hc])]
  rw [evs_length f hf hs hc]
  simp [indexedFrom, hf]

/-- A receive event's message is the decoding, in its context, of the
payload received there, or, at the packet after a wrong guess, that payload
as an unrecognized message (`RecvMatches`). -/
theorem recv_payload (c : Conn) (hR : RecvMatches c) (i s : Nat) (m : Msg) (hh : Handling)
    (hi : c.trace[i]? = some (.recv s m hh)) :
    ∃ p, (wrongGuessAt c.side c.trace i = true ∧ m = .unrecognized (p.headD 0) p.tail) ∨
      (wrongGuessAt c.side c.trace i = false ∧ decodeMsg (recvPayloadCtxAt c.side c.trace i p) p = .ok m) := by
  have he := evs_at (fun (i, e) => match e with
    | .recv s m _ => some (i, s, m)
    | _ => none) (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) c.trace i s m hh hi
  obtain ⟨-, p, -, hp⟩ := hR.1 _ i s m he
  refine ⟨p, ?_⟩
  cases hw : wrongGuessAt c.side c.trace i
  · rw [hw] at hp; exact Or.inr ⟨rfl, hp⟩
  · rw [hw] at hp; exact Or.inl ⟨rfl, hp⟩

theorem recvPayloadCtxAt_kex (side : Side) (t : Trace) (i : Nat) (p : Bytes) :
    (recvPayloadCtxAt side t i p).kex = (recvCtxAt side t i).kex := by
  unfold recvPayloadCtxAt
  split
  · split <;> rfl
  · rfl

/-! ## The sender's first NEWKEYS follows its first KEXINIT -/

/-- RFC 4253 §7.3: NEWKEYS is sent only inside a key exchange window, so a
sender that keeps the window rule, and whose messages numbered 20 are
KEXINITs, has sent a KEXINIT before any NEWKEYS. -/
theorem kexinit_before_newkeys (A B : List Msg) (h : kexWindowOk false (A ++ .newkeys :: B) = true)
    (h20 : ∀ m ∈ A, msgNum m = 20 → isKexinitMsg m = true) : 1 ≤ (A.filter isKexinitMsg).length := by
  induction A with
  | nil => simp [kexWindowOk, msgNum_newkeys] at h
  | cons m A ih =>
    simp only [List.cons_append, kexWindowOk] at h
    by_cases hm : msgNum m = 20
    · have := h20 m (by simp) hm
      simp [this]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hm)] at h
      simp only [Bool.and_eq_true] at h
      have := ih h.2 (fun x hx => h20 x (by simp [hx]))
      rw [List.filter_cons]
      split
      · simp
      · exact this

/-! ## Conforming parties -/

/-- A party's connection in an execution meets `ConnOk` at moments as late
as one likes. -/
def Conforms (side : Side) (E : Env) {T : Party} (b : Behaviour T) : Prop :=
  ∀ n, ∃ m, n ≤ m ∧ ∃ c sb rb, c.side = side ∧ c.trace = b.tr m ∧ ConnOk E c sb rb

/-- The parts of `ConnOk` the key exchange runs on. -/
theorem connOk_parts {E : Env} {c : Conn} {sb rb : Bytes} (h : ConnOk E c sb rb) :
    RecvMatches c ∧ MaySendTraceOk c.side c.trace ∧ KexWindowOk (sentMsgs c.trace) ∧ HandlingOk E.P c ∧
      ∀ k, OwnGuessOk c.side c.trace k ∧ DhExchangeOk E.P c k := by
  unfold ConnOk at h
  obtain ⟨_, _, _, -, -, -, -, -, h6, -, h8, -, h10, -, -, h13, -, -, h16, -⟩ := h
  exact ⟨h6, h8, h10, h13, fun k => ⟨(h16 k).1, (h16 k).2.2.2.1⟩⟩

/-- An obligation owed from a moment on is met after a finite time, or the
connection closes. -/
theorem discharged_along {T : Party} (b : Behaviour T) (o : Obligation) (hO : Obliged T o) (fair : b.Acts)
    (n i : Nat) (hstay : ∀ m, n ≤ m → o.owed (b.tr m) i) :
    ∃ m, n ≤ m ∧ (o.met (b.tr m) i ∨ ¬ NoDisconnect (b.tr m)) := by
  rcases b.discharges o hO fair with ⟨N, hN, hfin⟩ | h
  · refine ⟨max n N, Nat.le_max_left _ _, ?_⟩
    rw [hN _ (Nat.le_max_right _ _)]
    have ho := hstay (max n N) (Nat.le_max_left _ _)
    rw [hN _ (Nat.le_max_right _ _)] at ho
    rcases hfin with hc | ⟨-, hmet⟩
    · exact Or.inr hc
    · exact Or.inl (hmet i ho)
  · exact h n i (hstay n le_rfl)

theorem closing_closed {t : Trace} {j : Nat} (h : isClosingAt t j = true) : ¬ NoDisconnect t := by
  intro hn
  unfold isClosingAt isDisconnectSendAt at h
  cases hj : t[j]? with
  | none => rw [hj] at h; simp at h
  | some e =>
    rw [hj] at h
    have he := hn e (List.mem_of_getElem? hj)
    cases e with
    | send m => cases m <;> simp_all [isDisconnectMsg]
    | recv => simp at h
    | closed => exact he

/-- Strict KEX §3.2: a conforming party that refused a message for strict
KEX closes the connection after a finite time. -/
theorem strict_refusal_closes {T : Party} {side : Side} {P : Prims} {A : AuthPolicy} (b : Behaviour T)
    (hT : PartyLive side P A T) (fair : b.Acts) (n i s : Nat) (m : Msg)
    (h : (b.tr n)[i]? = some (.recv s m (.refused .strictKex))) :
    ∃ k, n ≤ k ∧ ¬ NoDisconnect (b.tr k) := by
  have hO : Obliged T strictKexObligation := by
    obtain ⟨-, -, -, -, -, -, -, -, -, hO, -, -, -, -, -, -, -, -, -, -, -⟩ := hT; exact hO
  obtain ⟨k, hk, hr⟩ := discharged_along b strictKexObligation hO fair n i
    (fun k hk => ⟨s, m, prefix_getElem? (b.prefix_of_le hk) h⟩)
  rcases hr with ⟨j, -, hj⟩ | hc
  · exact ⟨k, hk, closing_closed hj⟩
  · exact ⟨k, hk, hc⟩

/-! ## First KEXINITs -/

theorem ownKexinit_of_first {t : Trace} {a : Nat} {ka : KexInit}
    (ha : (sendPositions t isKexinitMsg)[0]? = some a) (hk : t[a]? = some (.send (.kexinit ka))) :
    ownKexinit t 0 = some ka := by
  obtain ⟨-, hc⟩ := (sendPositions_get t isKexinitMsg 0 a).mp ha
  obtain ⟨A, B, rfl, rfl⟩ := split_at hk
  rw [List.take_left' rfl] at hc
  have h0 := filter_length_eq_zero hc
  unfold ownKexinit
  rw [sentMsgs_append, sentMsgs_send, List.filterMap_append]
  have : (sentMsgs A).filterMap kexinitOf = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro m hm
    have := h0 m hm
    cases m <;> simp_all [isKexinitMsg, kexinitOf]
  rw [this]
  rfl

theorem recvSeqMsgs_snd (t : Trace) : (recvSeqMsgs t).map Prod.snd = recvMsgs t := by
  induction t with
  | nil => rfl
  | cons e t ih => cases e <;> simp_all [recvSeqMsgs, recvMsgs]

theorem peerKexinit_of_first {t : Trace} {i s : Nat} {kp : KexInit} {hh : Handling}
    (hi : t[i]? = some (.recv s (.kexinit kp) hh))
    (h0 : ((recvMsgs (t.take i)).filter isKexinitMsg).length = 0) : peerKexinit t 0 = some (s, kp) := by
  obtain ⟨A, B, rfl, rfl⟩ := split_at hi
  rw [List.take_left' rfl] at h0
  have hz := filter_length_eq_zero h0
  unfold peerKexinit
  have hA : recvSeqMsgs (A ++ .recv s (.kexinit kp) hh :: B) =
      recvSeqMsgs A ++ (s, .kexinit kp) :: recvSeqMsgs B := by
    simp [recvSeqMsgs, List.filterMap_append]
  rw [hA, List.filterMap_append]
  have : (recvSeqMsgs A).filterMap (fun (p : Nat × Msg) => (kexinitOf p.2).map (fun ki => (p.1, ki))) = [] := by
    rw [List.filterMap_eq_nil_iff]
    rintro ⟨s', m⟩ hm
    have hm' : m ∈ recvMsgs A := by
      rw [← recvSeqMsgs_snd]; exact List.mem_map.mpr ⟨(s', m), hm, rfl⟩
    have := hz m hm'
    cases m <;> simp_all [isKexinitMsg, kexinitOf]
  rw [this]
  rfl

/-! ## Delivery to a conforming receiver -/

/-- A KEXDH_INIT, KEXDH_REPLY or NEWKEYS that a sender sent in its first
window, after its KEXINIT and before any NEWKEYS, reaches a conforming
receiver, which processes it; unless a party closes the connection, or the
receiver is the client and refuses a KEXDH_REPLY because the key exchange
failed (RFC 4253 §8 step 3). The receiver's own conditions, that the packet
is not the one after a wrong guess and that its DH value is in range, are
premises at the receiver. -/
theorem deliver_handle {TA TB : Party} {sideB : Side} {PB : Prims} {AB : AuthPolicy} {EB : Env}
    (a : Behaviour TA) (b : Behaviour TB) (hs : Stream a b) (hd : Delivers a b)
    (hB : PartyLive sideB PB AB TB) (fairB : b.Acts) (hBc : Conforms sideB EB b)
    (n j : Nat) (m : Msg) (hj : (a.tr n)[j]? = some (.send m))
    (hm : (∃ e, m = .kexdhInit e) ∨ (∃ k f g, m = .kexdhReply k f g) ∨ m = .newkeys)
    (hsend : senderOf m = none ∨ senderOf m = some (otherSide sideB))
    (hn0 : ((sentMsgs ((a.tr n).take j)).filter isNewkeysMsg).length = 0)
    (hk1 : ((sentMsgs ((a.tr n).take j)).filter isKexinitMsg).length = 1)
    (hsv : m.SendValid)
    (hng : ∀ k i s hh, n ≤ k → (b.tr k)[i]? = some (.recv s m hh) →
      recvMsgs ((b.tr k).take i) = sentMsgs ((a.tr n).take j) → wrongGuessAt sideB (b.tr k) i = false)
    (hdv : ∀ k i s hh, n ≤ k → (b.tr k)[i]? = some (.recv s m hh) →
      recvMsgs ((b.tr k).take i) = sentMsgs ((a.tr n).take j) → ¬ DhValueBad sideB (b.tr k) i m) :
    ∃ k, n ≤ k ∧ (¬ NoDisconnect (b.tr k) ∨
      (∃ i s, (b.tr k)[i]? = some (.recv s m .processed) ∧
        recvMsgs ((b.tr k).take i) = sentMsgs ((a.tr n).take j)) ∨
      (sideB = .client ∧ (∃ i s, (b.tr k)[i]? = some (.recv s m (.refused .kexFailed)) ∧
        recvMsgs ((b.tr k).take i) = sentMsgs ((a.tr n).take j)) ∧
        ∃ k f g, m = .kexdhReply k f g)) := by
  obtain ⟨k, hk, hr⟩ := deliver a b hs hd n j m hj
  rcases hr with hc | ⟨i, s, hh, hi, hv⟩
  · exact ⟨k, hk, Or.inl hc⟩
  obtain ⟨k', hk', c, sb, rb, hside, htr, hok⟩ := hBc k
  obtain ⟨-, -, -, hH, -⟩ := connOk_parts hok
  have hpre := b.prefix_of_le hk'
  have hi' : (b.tr k')[i]? = some (.recv s m hh) := prefix_getElem? hpre hi
  have hv' : recvMsgs ((b.tr k').take i) = sentMsgs ((a.tr n).take j) := by
    rw [take_prefix_getElem? hpre hi]; exact hv
  have hnk := hk.trans hk'
  obtain ⟨hwin, -⟩ := recv_view (b.tr k') i (by rw [hv']; exact hn0) (by rw [hv']; exact hk1)
  have hc' : c.trace[i]? = some (.recv s m hh) := by rw [htr]; exact hi'
  have hres := handled EB.P c hH i s m hh hc' hm (by rw [hside]; exact hsend) (by rw [htr]; exact hwin)
    (by rw [hside, htr]; exact hng k' i s hh hnk hi' hv') hsv (by rw [hside, htr]; exact hdv k' i s hh hnk hi' hv')
  rcases hres with rfl | rfl | ⟨hcl, rfl, hrep⟩
  · exact ⟨k', hnk, Or.inr (Or.inl ⟨i, s, hi', hv'⟩)⟩
  · obtain ⟨k'', hk'', hc⟩ := strict_refusal_closes b hB fairB k' i s m hi'
    exact ⟨k'', hnk.trans hk'', Or.inl hc⟩
  · exact ⟨k', hnk, Or.inr (Or.inr ⟨by rw [← hside]; exact hcl, ⟨i, s, hi', hv'⟩, hrep⟩)⟩


end Handshake
end Ssh
