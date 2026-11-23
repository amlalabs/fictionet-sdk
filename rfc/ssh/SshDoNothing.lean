import SshDirection
import SshAnyTime

/-! # The do-nothing party, against the SSH spec by itself

A party that sends nothing after its identification line and waits, reading
and ignoring IGNOREs (RFC 4253 §11.2), and closing the connection after any
other message of RFC 4253 §11 (`AnyTime.withNoise`), met every rule of
`PartyLive` except one: no rule made it begin the key exchange.
RFC 4253 §4.2 says "Key exchange will begin immediately after sending this
identifier". And RFC 4253 §7.1: "Key exchange begins by each side sending"
its KEXINIT;
`initialKexinitObligation` states it, and the do-nothing party fails it
(`silentParty_not_live`). `silentParty_meets_the_rest` shows it meets every
other part of `PartyLive`, so before that obligation it was conforming.

For every other MUST-respond rule, a party that receives the message that
calls for the response and then waits without sending it fails the rule
(`waits_after_*`). The safety statement `ConnOk` alone allows doing nothing
(`silentConn_ok`); progress is `PartyLive`'s. -/

namespace Ssh
namespace DoNothing

/-! ## Traces of IGNOREs -/

/-- A trace in which the party only receives IGNORE messages and ignores them. -/
def Silent (t : Trace) : Prop := ∀ e ∈ t, ∃ s d, e = Ev.recv s (.ignore d) .ignored

/-- The do-nothing party before the other messages of RFC 4253 §11: after its
identification it sends nothing, and it waits at every point. -/
def silentBase : Party where
  traces := Silent
  blocks := Silent

theorem mem_indexedFrom {α : Type} (k : Nat) (l : List α) (i : Nat) (a : α)
    (h : (i, a) ∈ indexedFrom k l) : a ∈ l := by
  induction l generalizing k with
  | nil => simp [indexedFrom] at h
  | cons x xs ih =>
    simp only [indexedFrom, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨-, rfl⟩ | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih _ h)

theorem mem_indexed {α : Type} (l : List α) (i : Nat) (a : α) (h : (i, a) ∈ indexed l) : a ∈ l :=
  mem_indexedFrom 0 l i a h

theorem silent_get {t : Trace} (h : Silent t) {i : Nat} {e : Ev} (he : t[i]? = some e) :
    ∃ s d, e = Ev.recv s (.ignore d) .ignored :=
  h e (List.mem_of_getElem? he)

theorem silent_sendPositions {t : Trace} (h : Silent t) (p : Msg → Bool) : sendPositions t p = [] := by
  unfold sendPositions
  rw [List.filterMap_eq_nil_iff]
  rintro ⟨i, e⟩ hm
  obtain ⟨s, d, rfl⟩ := h e (mem_indexed t i e hm)
  rfl

theorem silent_recvPositions_kexinit {t : Trace} (h : Silent t) : recvPositions t isKexinitMsg = [] := by
  unfold recvPositions
  rw [List.filterMap_eq_nil_iff]
  rintro ⟨i, e⟩ hm
  obtain ⟨s, d, rfl⟩ := h e (mem_indexed t i e hm)
  rfl

theorem silent_ownWindow {t : Trace} (h : Silent t) (k : Nat) : ownWindow t k = none := by
  simp [ownWindow, silent_sendPositions h]

theorem silent_peerWindow {t : Trace} (h : Silent t) (k : Nat) : peerWindow t k = none := by
  simp [peerWindow, silent_recvPositions_kexinit h]

theorem silent_pairKnownAt {t : Trace} (h : Silent t) (k : Nat) : pairKnownAt t k = none := by
  simp [pairKnownAt, silent_ownWindow h]

theorem silent_serviceRequestsRecv {t : Trace} (h : Silent t) : serviceRequestsRecv t = [] := by
  unfold serviceRequestsRecv
  rw [List.filterMap_eq_nil_iff]
  rintro ⟨i, e⟩ hm
  obtain ⟨s, d, rfl⟩ := h e (mem_indexed t i e hm)
  rfl

theorem silent_authRequestsRecv {t : Trace} (h : Silent t) : authRequestsRecv t = [] := by
  unfold authRequestsRecv
  rw [List.filterMap_eq_nil_iff]
  rintro ⟨i, e⟩ hm
  obtain ⟨s, d, rfl⟩ := h e (mem_indexed t i e hm)
  rfl

theorem silent_noChannel {t : Trace} (h : Silent t) (ci : ChanInfo) : ¬ ChannelAt t ci := by
  rintro (⟨i, ty, s, hh, d, -, hi, -⟩ | ⟨i, ty, s, hh, d, -, -, -, -, hb⟩)
  · obtain ⟨s', d', e⟩ := silent_get h hi; cases e
  · obtain ⟨s', d', e⟩ := silent_get h hb; cases e

theorem silent_nil : Silent [] := by intro e he; simp at he

theorem silentBase_wf : silentBase.Wf := by
  constructor
  · intro t ht
    refine ⟨ht, 0, .ignore [], .ignored, ?_⟩
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact ht e he
    · simp at he; exact ⟨0, [], he⟩
  · intro t ht _
    exact Or.inl ht

/-- An obligation that no silent trace incurs holds for the silent party. -/
theorem silent_obliged (o : Obligation) (h : ∀ t, Silent t → ∀ i, ¬ o.owed t i) :
    Obliged silentBase o := by
  constructor
  · rintro t ⟨ht, -⟩ i hi
    exact absurd hi (h t ht i)
  · intro r hr n i hi
    exact absurd hi (h _ (hr n) i)

/-! ## The finding: before `initialKexinitObligation`, the do-nothing party conformed -/

/-- Before the other messages of RFC 4253 §11, the do-nothing party meets every
part of `PartyLive` other than `initialKexinitObligation` and `AnyTimeOk`: it
is well formed, it is never in a key re-exchange, and it never receives a
message that calls for a response. -/
theorem silentBase_meets_the_rest (side : Side) (P : Prims) (A : AuthPolicy) :
    silentBase.Wf ∧ InFlightOk side silentBase ∧
    Obliged silentBase (unimplementedObligation side) ∧ Obliged silentBase kexinitObligation ∧
    Obliged silentBase guessedPacketObligation ∧
    Obliged silentBase (negotiationObligation side) ∧ Obliged silentBase (dhInitObligation side) ∧
    Obliged silentBase (authGateObligation side) ∧ Obliged silentBase strictKexObligation ∧
    Obliged silentBase (dhReplyObligation side) ∧ Obliged silentBase (newkeysObligation side) ∧
    Obliged silentBase (gexGroupObligation side) ∧ Obliged silentBase (gexInitObligation side) ∧
    Obliged silentBase (serviceObligation side) ∧ Obliged silentBase (authObligation side P A) ∧
    Obliged silentBase globalObligation ∧ Obliged silentBase openObligation ∧
    Obliged silentBase chanRequestObligation ∧ Obliged silentBase closeObligation ∧
    Obliged silentBase exitStatusObligation := by
  refine ⟨silentBase_wf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t m ht _ _ hk
    rw [silent_sendPositions ht] at hk
    simp at hk
  all_goals apply silent_obliged
  all_goals intro t ht i hi
  · obtain ⟨s, n, b, he, -⟩ := hi
    obtain ⟨_, _, e⟩ := silent_get ht he; cases e
  · obtain ⟨s, k, he, -⟩ := hi
    obtain ⟨_, _, e⟩ := silent_get ht he; cases e
  · obtain ⟨ki, he, -⟩ := hi
    obtain ⟨_, _, e⟩ := silent_get ht he; cases e
  · obtain ⟨k, f, hp, -⟩ := hi
    rw [silent_pairKnownAt ht] at hp; cases hp
  · obtain ⟨-, k, n, hp, -⟩ := hi
    rw [silent_pairKnownAt ht] at hp; cases hp
  · obtain ⟨-, s, m, he⟩ := hi
    obtain ⟨_, _, e⟩ := silent_get ht he; cases e
  · obtain ⟨s, m, he⟩ := hi
    obtain ⟨_, _, e⟩ := silent_get ht he; cases e
  · obtain ⟨-, k, w, hw, -⟩ := hi
    rw [silent_peerWindow ht] at hw; cases hw
  · obtain ⟨k, hd⟩ := hi
    cases side with
    | client =>
      obtain ⟨w, hw, -⟩ := hd
      rw [silent_peerWindow ht] at hw; cases hw
    | server =>
      obtain ⟨w, hw, -⟩ := hd
      rw [silent_ownWindow ht] at hw; cases hw
  · obtain ⟨-, k, w, r, hw, -⟩ := hi
    rw [silent_peerWindow ht] at hw; cases hw
  · obtain ⟨-, k, w, p, g, hw, -⟩ := hi
    rw [silent_peerWindow ht] at hw; cases hw
  · obtain ⟨-, n, hn⟩ := hi
    rw [silent_serviceRequestsRecv ht] at hn; cases hn
  · obtain ⟨-, u, s, a, hn⟩ := hi
    rw [silent_authRequestsRecv ht] at hn; cases hn
  · obtain ⟨s, r, he⟩ := hi
    obtain ⟨_, _, e⟩ := silent_get ht he; cases e
  · obtain ⟨s, r, w, mp, ty, he⟩ := hi
    obtain ⟨_, _, e⟩ := silent_get ht he; cases e
  · obtain ⟨ci, s, q, ⟨hc, -⟩, -⟩ := hi
    exact silent_noChannel ht ci hc
  · obtain ⟨ci, s, ⟨hc, -⟩, -⟩ := hi
    exact silent_noChannel ht ci hc
  · obtain ⟨ci, st, ⟨hc, -⟩, -⟩ := hi
    exact silent_noChannel ht ci hc

theorem silent_prefixClosed : AnyTime.PrefixClosed silentBase :=
  fun _ _ h e he => h e (List.mem_append_left _ he)

/-- The do-nothing party: `silentBase`, which also reads every other message of
RFC 4253 §11 wherever it reads, handles it, and then closes the connection. -/
def silentParty (side : Side) : Party := AnyTime.withNoise side silentBase

/-- The do-nothing party meets every part of `PartyLive` other than
`initialKexinitObligation`. -/
theorem silentParty_meets_the_rest (side : Side) (P : Prims) (A : AuthPolicy) :
    (silentParty side).Wf ∧ InFlightOk side (silentParty side) ∧
    Obliged (silentParty side) (unimplementedObligation side) ∧ Obliged (silentParty side) kexinitObligation ∧
    Obliged (silentParty side) guessedPacketObligation ∧
    Obliged (silentParty side) (negotiationObligation side) ∧ Obliged (silentParty side) (dhInitObligation side) ∧
    Obliged (silentParty side) (authGateObligation side) ∧ Obliged (silentParty side) strictKexObligation ∧
    Obliged (silentParty side) (dhReplyObligation side) ∧ Obliged (silentParty side) (newkeysObligation side) ∧
    Obliged (silentParty side) (gexGroupObligation side) ∧ Obliged (silentParty side) (gexInitObligation side) ∧
    Obliged (silentParty side) (serviceObligation side) ∧ Obliged (silentParty side) (authObligation side P A) ∧
    Obliged (silentParty side) globalObligation ∧ Obliged (silentParty side) openObligation ∧
    Obliged (silentParty side) chanRequestObligation ∧ Obliged (silentParty side) closeObligation ∧
    Obliged (silentParty side) exitStatusObligation ∧ AnyTimeOk (silentParty side) := by
  obtain ⟨hwf, -, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18⟩ :=
    silentBase_meets_the_rest side P A
  have ob := fun o => AnyTime.withNoise_obliged (side := side) silent_prefixClosed o
  exact ⟨AnyTime.withNoise_wf silent_prefixClosed hwf,
    AnyTime.withNoise_inFlight silent_prefixClosed (fun t ht => by simp [silent_sendPositions ht]),
    ob _ o1, ob _ o2, ob _ o3, ob _ o4, ob _ o5, ob _ o6, ob _ o7, ob _ o8, ob _ o9, ob _ o10, ob _ o11,
    ob _ o12, ob _ o13, ob _ o14, ob _ o15, ob _ o16, ob _ o17, ob _ o18,
    AnyTime.withNoise_anyTime silent_prefixClosed⟩

/-- With `initialKexinitObligation`, the do-nothing party is not conforming:
it waits at the start without having sent its KEXINIT (RFC 4253 §4.2, §7.1). -/
theorem silentParty_not_live (side : Side) (P : Prims) (A : AuthPolicy) :
    ¬ PartyLive side P A (silentParty side) := by
  rintro ⟨-, -, hinit, -⟩
  have := hinit.1 [] ⟨silent_nil, by intro e he; simp at he⟩ 0 rfl
  exact this (silent_sendPositions silent_nil isKexinitMsg)

/-! ## Waiting after the message that calls for a response -/

/-- A party that has produced the trace `t` and waits there. -/
def waitsAt (t : Trace) : Party where
  traces := (· <+: t)
  blocks := (· = t)

/-- A party that waits with an obligation owed and not met fails it. -/
theorem waitsAt_fails (t : Trace) (o : Obligation) (i : Nat) (hopen : NoDisconnect t)
    (howed : o.owed t i) (hmet : ¬ o.met t i) : ¬ Obliged (waitsAt t) o :=
  fun h => hmet (h.1 t ⟨rfl, hopen⟩ i howed)

/-- A client's KEXINIT: group14-sha256 with ssh-ed25519, aes128-ctr,
hmac-sha1 and no compression. -/
def kiC : KexInit :=
  ⟨List.replicate 16 0, [nm "diffie-hellman-group14-sha256"], [nm "ssh-ed25519"],
    [nm "aes128-ctr"], [nm "aes128-ctr"], [nm "hmac-sha1"], [nm "hmac-sha1"],
    [nm "none"], [nm "none"], [], [], false, 0⟩

/-- A server's KEXINIT with the same algorithms. -/
def kiS : KexInit := { kiC with cookie := List.replicate 16 1 }

/-- A server's KEXINIT with no cipher in common with `kiC`. -/
def kiNoCipher : KexInit := { kiS with encC2S := [nm "3des-cbc"], encS2C := [nm "3des-cbc"] }

/-- A server's KEXINIT for group exchange. -/
def kiGex : KexInit := { kiS with kexAlgs := [nm "diffie-hellman-group-exchange-sha256"] }

/-- A client's KEXINIT for group exchange. -/
def kiGexC : KexInit := { kiC with kexAlgs := [nm "diffie-hellman-group-exchange-sha256"] }

/-- A computable check of `NoDisconnect`. -/
def noDisc (t : Trace) : Bool :=
  t.all (fun e => match e with
    | .send m => !isDisconnectMsg m
    | .recv _ m _ => !isDisconnectMsg m
    | .closed => false)

theorem noDisc_ok (t : Trace) (h : noDisc t = true) : NoDisconnect t := by
  intro e he
  have := List.all_eq_true.mp h e he
  cases e <;> simp_all

/-- RFC 4253 §11.4: a party that received an unrecognized message and waits
without UNIMPLEMENTED fails `unimplementedObligation`. -/
theorem waits_after_unrecognized :
    ¬ Obliged (waitsAt [.send (.kexinit kiC), .recv 0 (.unrecognized 10 []) .ignored])
      (unimplementedObligation .client) := by
  apply waitsAt_fails _ _ 1 (noDisc_ok _ (by decide))
  · exact ⟨0, 10, [], rfl, by decide, by decide⟩
  · rintro ⟨s, n, b, h, k, -, hk, hs⟩
    rcases k with _ | _ | k <;> simp at hk hs

/-- RFC 4253 §9: a party that received a KEXINIT and waits without its own
fails `kexinitObligation`. -/
theorem waits_after_kexinit :
    ¬ Obliged (waitsAt [.recv 0 (.kexinit kiS) .processed]) kexinitObligation := by
  apply waitsAt_fails _ _ 0 (noDisc_ok _ (by decide))
  · exact ⟨0, kiS, rfl, by decide⟩
  · simp [kexinitObligation, sendPositions, recvPositions, indexed, indexedFrom, isKexinitMsg]

/-- RFC 4253 §7.1: a party that set first_kex_packet_follows and waits
without the guessed packet fails `guessedPacketObligation`. -/
theorem waits_after_guess :
    ¬ Obliged (waitsAt [.send (.kexinit { kiC with firstKexFollows := true })]) guessedPacketObligation := by
  apply waitsAt_fails _ _ 0 (noDisc_ok _ (by decide))
  · exact ⟨_, rfl, rfl⟩
  · simp [guessedPacketObligation, nextSend, indexed, indexedFrom]

/-- RFC 4253 §7.1: a party whose negotiation failed and waits without
disconnecting fails `negotiationObligation`. -/
theorem waits_after_negotiation_failure :
    ¬ Obliged (waitsAt [.send (.kexinit kiC), .recv 0 (.kexinit kiNoCipher) .processed])
      (negotiationObligation .client) := by
  apply waitsAt_fails _ _ 1 (noDisc_ok _ (by decide))
  · exact ⟨0, .encC2S, by decide, by decide⟩
  · rintro ⟨j, hj, hc⟩
    rcases j with _ | _ | j <;> simp_all [isClosingAt, isDisconnectSendAt]

/-- RFC 4253 §8 step 1: a client that negotiated a DH method and waits
without KEXDH_INIT fails `dhInitObligation`. -/
theorem waits_after_dh_negotiated :
    ¬ Obliged (waitsAt [.send (.kexinit kiC), .recv 0 (.kexinit kiS) .processed])
      (dhInitObligation .client) := by
  apply waitsAt_fails _ _ 1 (noDisc_ok _ (by decide))
  · exact ⟨rfl, 0, _, by decide, rfl, Or.inl (by decide)⟩
  · rintro ⟨k, hk, h⟩
    have hk0 : k = 0 := by
      rcases k with _ | k
      · rfl
      · simp [pairKnownAt, ownWindow, sendPositions, indexed, indexedFrom, isKexinitMsg] at hk
    subst hk0
    revert h; decide

/-- RFC 4252 §6: a server that refused a message numbered 80 or higher before
authentication and waits without disconnecting fails `authGateObligation`. -/
theorem waits_after_beforeAuth :
    ¬ Obliged (waitsAt [.recv 0 (.globalRequest false (.other (nm "x@example.com") [])) (.refused .beforeAuth)])
      (authGateObligation .server) := by
  apply waitsAt_fails _ _ 0 (noDisc_ok _ (by decide))
  · exact ⟨rfl, 0, _, rfl⟩
  · rintro ⟨j, hj, hc⟩
    rcases j with _ | j <;> simp_all [isClosingAt, isDisconnectSendAt]

/-- Strict KEX §3.2: a party that refused a message under strict KEX and
waits without terminating fails `strictKexObligation`. -/
theorem waits_after_strictKex :
    ¬ Obliged (waitsAt [.recv 0 (.ignore []) (.refused .strictKex)]) strictKexObligation := by
  apply waitsAt_fails _ _ 0 (noDisc_ok _ (by decide))
  · exact ⟨0, _, rfl⟩
  · rintro ⟨j, hj, hc⟩
    rcases j with _ | j <;> simp_all [isClosingAt, isDisconnectSendAt]

/-- RFC 4253 §8 step 2: a server that processed a KEXDH_INIT and waits without
KEXDH_REPLY fails `dhReplyObligation`. -/
theorem waits_after_kexdhInit :
    ¬ Obliged (waitsAt [.send (.kexinit kiS), .recv 0 (.kexinit kiC) .processed,
        .recv 1 (.kexdhInit 4) .processed]) (dhReplyObligation .server) := by
  apply waitsAt_fails _ _ 2 (noDisc_ok _ (by decide))
  · exact ⟨rfl, 0, (1, 3), by decide, Or.inl ⟨4, by decide⟩⟩
  · rintro ⟨k, w, ow, hw, how, h⟩
    rcases k with _ | k
    · simp only [ownWindow, peerWindow, sendPositions, recvPositions, indexed, indexedFrom,
        isKexinitMsg, isNewkeysMsg] at hw how
      simp at hw how
      subst hw; subst how
      simp [sentRepliesIn, sentEcdhRepliesIn, sentGexRepliesIn, methodSentIn, ownWindow, sendPositions,
        isKexinitMsg, isNewkeysMsg, sentIn, indexed, indexedFrom] at h
    · simp [peerWindow, recvPositions, indexed, indexedFrom, isKexinitMsg] at hw

/-- RFC 4253 §7.3: a client that processed the KEXDH_REPLY and waits without
NEWKEYS fails `newkeysObligation`. -/
theorem waits_after_kexdhReply :
    ¬ Obliged (waitsAt [.send (.kexinit kiC), .recv 0 (.kexinit kiS) .processed,
        .send (.kexdhInit 4), .recv 1 (.kexdhReply [] 2 []) .processed]) (newkeysObligation .client) := by
  apply waitsAt_fails _ _ 3 (noDisc_ok _ (by decide))
  · exact ⟨0, (1, 4), by decide, Or.inl ⟨(3, [], 2, []), by decide, rfl⟩⟩
  · intro h
    have := h 0 ⟨(1, 4), by decide, Or.inl ⟨(3, [], 2, []), by decide, rfl⟩⟩
    revert this; decide

/-- RFC 4419 §3 step 2: a server that processed a group exchange request and
waits without the group fails `gexGroupObligation`. -/
theorem waits_after_gexRequest :
    ¬ Obliged (waitsAt [.send (.kexinit kiGex), .recv 0 (.kexinit kiGexC) .processed,
        .recv 1 (.kexGexRequest 2048 3072 8192) .processed]) (gexGroupObligation .server) := by
  apply waitsAt_fails _ _ 2 (noDisc_ok _ (by decide))
  · exact ⟨rfl, 0, (1, 3), .sized 2048 3072 8192, by decide, by decide⟩
  · rintro ⟨k, w, r, ow, hw, hr, how, h⟩
    rcases k with _ | k
    · simp only [ownWindow, peerWindow, sendPositions, recvPositions, indexed, indexedFrom,
        isKexinitMsg, isNewkeysMsg] at hw how
      simp at hw how
      subst hw; subst how
      revert h; decide
    · simp [peerWindow, recvPositions, indexed, indexedFrom, isKexinitMsg] at hw

/-- RFC 4419 §3 step 3: a client that processed the group and waits without
its "e" fails `gexInitObligation`. -/
theorem waits_after_gexGroup :
    ¬ Obliged (waitsAt [.send (.kexinit kiGexC), .recv 0 (.kexinit kiGex) .processed,
        .send (.kexGexRequest 2048 3072 8192), .recv 1 (.kexGexGroup 23 5) .processed])
      (gexInitObligation .client) := by
  apply waitsAt_fails _ _ 3 (noDisc_ok _ (by decide))
  · exact ⟨rfl, 0, (1, 4), 23, 5, by decide, by decide⟩
  · rintro ⟨k, w, p, g, hw, hm, h⟩
    rcases k with _ | k
    · revert h; decide
    · simp [peerWindow, recvPositions, indexed, indexedFrom, isKexinitMsg] at hw

/-- RFC 4253 §10: a server that processed a SERVICE_REQUEST and waits without
SERVICE_ACCEPT or disconnecting fails `serviceObligation`. -/
theorem waits_after_serviceRequest :
    ¬ Obliged (waitsAt [.recv 0 (.serviceRequest serviceUserauth) .processed])
      (serviceObligation .server) := by
  apply waitsAt_fails _ _ 0 (noDisc_ok _ (by decide))
  · exact ⟨rfl, serviceUserauth, by decide⟩
  · rintro ⟨k, n, hk, hl⟩
    simp [serviceAcceptsOf, sentMsgs] at hl

/-- RFC 4252 §5: a server that received an authentication request and waits
without an outcome fails `authObligation`. -/
theorem waits_after_userauthRequest (Pr : Prims) (A : AuthPolicy) :
    ¬ Obliged (waitsAt [.recv 0 (.userauthRequest (nm "user") serviceConnection .methodNone) .processed])
      (authObligation .server Pr A) := by
  apply waitsAt_fails _ _ 0 (noDisc_ok _ (by decide))
  · exact ⟨rfl, nm "user", serviceConnection, .methodNone, by decide⟩
  · rintro ⟨sid, outs, k, u, s, a, hw, hk, hlt⟩
    obtain ⟨hle, hrep, -, habort, hdisc, hsteps⟩ := hw
    have hreqs : authRequestsRecv [.recv 0 (.userauthRequest (nm "user") serviceConnection .methodNone)
        .processed] = [(0, nm "user", serviceConnection, .methodNone)] := by decide
    rw [hreqs] at hle hk habort hdisc hsteps
    have hk0 : k = 0 := by rcases k with _ | k <;> simp_all
    subst hk0
    obtain ⟨o, rest, rfl⟩ : ∃ o rest, outs = o :: rest := by
      cases outs with
      | nil => simp at hlt
      | cons o rest => exact ⟨o, rest, rfl⟩
    cases o with
    | reply p m =>
      simp [authFinalsSent, indexed, indexedFrom, AuthOutcome.replyAt] at hrep
    | aborted =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h2, _⟩ := habort 0 rfl
      simp at h2
    | disconnected =>
      obtain ⟨-, _, _, _, _, -, ⟨j, hj, hc⟩, -⟩ := hdisc 0 rfl
      rcases j with _ | j <;> simp_all [isClosingAt, isDisconnectSendAt]
    | ignored =>
      obtain ⟨st', hst, -⟩ := hsteps
      simp [ServerAuthStep, AuthState.start] at hst

/-- RFC 4254 §4: a party that processed a want-reply global request and waits
without the reply fails `globalObligation`. -/
theorem waits_after_globalRequest :
    ¬ Obliged (waitsAt [.recv 0 (.globalRequest true (.tcpipForward [] 8080)) .processed])
      globalObligation := by
  apply waitsAt_fails _ _ 0 (noDisc_ok _ (by decide))
  · exact ⟨0, _, rfl⟩
  · simp [globalObligation, wantReplyGlobals, globalReplies, processedMsgs, sentMsgs]

/-- RFC 4254 §5.1: a party that processed a CHANNEL_OPEN and waits without
OPEN_CONFIRMATION or OPEN_FAILURE fails `openObligation`. -/
theorem waits_after_channelOpen :
    ¬ Obliged (waitsAt [.recv 0 (.channelOpen 7 1000 1000 .session) .processed]) openObligation := by
  apply waitsAt_fails _ _ 0 (noDisc_ok _ (by decide))
  · exact ⟨0, 7, 1000, 1000, .session, rfl⟩
  · rintro ⟨s, r, w, mp, ty, j, m, -, hj, hm, -⟩
    rcases j with _ | j <;> simp at hj hm

/-- The channel of the next three checks: this party opened channel 0, the peer
confirmed it as its channel 5. -/
def chan : ChanInfo := ⟨0, 5, 1, 1000, 1000, 1000, 1000⟩

/-- The trace in which this party opened channel 0 and the peer confirmed it. -/
def opened : Trace :=
  [.send (.channelOpen 0 1000 1000 .session), .recv 0 (.channelOpenConfirmation 0 5 1000 1000 []) .processed]

theorem chan_at (t : Trace) : ChannelAt (opened ++ t) chan :=
  Or.inl ⟨0, .session, 0, .processed, [], by decide, rfl, by
    intro i' w' m' ty' h1 h2; simp only [chan] at h2; omega, rfl, rfl⟩

/-- RFC 4254 §5.4: a party that processed a want-reply channel request and
waits without the reply fails `chanRequestObligation`. -/
theorem waits_after_channelRequest :
    ¬ Obliged (waitsAt (opened ++ [.recv 1 (.channelRequest 0 true .shell) .processed]))
      chanRequestObligation := by
  apply waitsAt_fails _ _ 2 (noDisc_ok _ (by decide))
  · exact ⟨chan, 1, .shell, ⟨chan_at _, by decide, by decide⟩, rfl⟩
  · intro h
    have := h chan ⟨chan_at _, by decide, by decide⟩
    revert this; decide

/-- RFC 4254 §5.3: a party that processed CHANNEL_CLOSE and waits without its
own fails `closeObligation`. -/
theorem waits_after_channelClose :
    ¬ Obliged (waitsAt (opened ++ [.recv 1 (.channelClose 0) .processed])) closeObligation := by
  apply waitsAt_fails _ _ 2 (noDisc_ok _ (by decide))
  · exact ⟨chan, 1, ⟨chan_at _, by decide, by decide⟩, rfl⟩
  · intro h
    obtain ⟨j, h1, h2, h3⟩ := h chan ⟨chan_at _, by decide, by decide⟩
    rcases j with _ | _ | _ | j <;> simp_all [opened, chan]

/-- RFC 4254 §6.10: a party that returned an exit status and waits without
closing the channel fails `exitStatusObligation`. -/
theorem waits_after_exitStatus :
    ¬ Obliged (waitsAt (opened ++ [.send (.channelRequest 5 false (.exitStatus 0))]))
      exitStatusObligation := by
  apply waitsAt_fails _ _ 2 (noDisc_ok _ (by decide))
  · exact ⟨chan, 0, ⟨chan_at _, by decide, by decide⟩, by decide, rfl⟩
  · intro h
    obtain ⟨j, h1, h2, h3⟩ := h chan 0 ⟨chan_at _, by decide, by decide⟩ rfl
    rcases j with _ | _ | _ | j <;> simp_all [opened, chan]

/-! ## The safety statement allows doing nothing -/

/-- An identification line: "SSH-2.0-example". -/
def ident : Ident := ⟨nm "2.0", nm "example", none⟩

/-- A client that sent its identification line, read the server's, and has
done nothing since. -/
def silentConn : Conn where
  side := .client
  ownIdent := ident
  peerIdent := ident
  hostKeys := fun _ => none
  hostKeyTrusted := fun _ => false
  secrets := []
  trace := []
  recvPayloads := []

/-- An environment with the mandatory capabilities and default limits. -/
def env (P : Prims) (A : AuthPolicy) : Env where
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

/-- `ConnOk` holds for the do-nothing client: the safety statement alone does
not require any progress (that is `PartyLive`'s job). -/
theorem silentConn_ok (P : Prims) (A : AuthPolicy) :
    ConnOk (env P A) silentConn (identLine ident) (identLine ident) := by
  unfold ConnOk
  refine ⟨identLine ident, [], [], by simp, ?_⟩
  dsimp only [silentConn, env]
  repeat' apply And.intro
  all_goals try (simp only [sentMsgs, processedMsgs, List.filterMap_nil]; done)
  all_goals try (intros; simp_all; done)
  all_goals try decide
  all_goals try (simp [MaySendTraceOk, AuthKeyBlobsSendOk, KexWindowOk, BeforeFirstKexOk, HandlingOk,
    UnimplementedTraceOk, KexOrderOk, OwnGuessOk, PeerGuessOk, NegotiationFailOk, DhExchangeOk,
    EcdhExchangeOk, GexExchangeOk, NewkeysReady, HostKeyOffersOk, RecvStopped, ServiceUseTraceOk,
    GlobalRepliesTraceOk, ChanRepliesTraceOk, OpenRepliesTraceOk, ChanSendOk, ChanNumberOk,
    ProgramOutcomesOk, TerminalTraceOk, ForwardSendOk, StrictSendOk, ExtInfoSendOk, IndicatorRoleOk,
    HostKeysHeldOk, SeqNoWrapOk, sentMsgs, kexWindowOk, beforeFirstKexOk, ownWindow,
    peerWindow, sendPositions, recvPositions, indexed, indexedFrom, kexPairMsgs, ownKexinit,
    peerKexinit, negAt, pairKnownAt, recvSeqMsgs]; done)
  all_goals try (intro i h; simp [isClosingAt, isDisconnectSendAt] at h; done)
  all_goals try (intro n hn; simp at hn; subst hn; simp [unimplementedSent, unimplementedOwedSeqs, sentMsgs,
    indexed, indexedFrom]; done)
  all_goals try (intro n hn; simp at hn; subst hn; simp [GlobalRepliesOk, wantReplyGlobals, globalReplies,
    processedMsgs, sentMsgs])
  all_goals try (intro ci hc; simp [ChannelAt] at hc)
  all_goals try (intro _; simp [ClientAuthTraceOk, ClientAuthSigOk, authRequestSendPositions, sentMsgs,
    indexed, indexedFrom])
  · exact DirectionProps.directionWire_nil _ _ _ _ _ _ _ _
  · exact ⟨[], [], rfl, DirectionProps.directionWire_nil _ _ _ _ _ _ _ _⟩
  · right
    intro payloads used rest hw hd
    have hu : used = [] := (List.append_eq_nil_iff.mp hw.symm).1
    subst hu
    rw [DirectionProps.directionWire_empty SendPacket (fun _ _ _ _ _ _ h => DirectionProps.sendPacket_ne_nil h) hd]

end DoNothing
end Ssh
