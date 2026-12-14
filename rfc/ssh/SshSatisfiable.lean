import SshSatisfiable.Session

namespace Ssh
namespace Witness

open DirectionProps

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
