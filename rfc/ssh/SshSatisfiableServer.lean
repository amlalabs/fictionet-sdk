import SshSatisfiableServer.Session

namespace Ssh
namespace WitnessServer

open DirectionProps Witness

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
