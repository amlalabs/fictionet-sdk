import MptcpProtocolRules

set_option autoImplicit false

/-!
# Every MPTCP reaction rule has an allowed reaction, and inaction is not one

For each rule of `MptcpProtocolRules` that says what a host does on an
input (a handshake packet, a join packet, a checksum or mapping problem, a
fast close, an MP_FAIL, an ACK without Data ACK, the end of the
connection), a `_total` theorem gives, for every input, a reaction the rule
allows, built from the RFC's own required action: the host is never stuck.
Where the RFC requires an action, a `_acts` theorem shows that the
do-nothing reaction (no option, no reply, no RST, no state kept) does not
meet the rule.
-/

namespace MptcpSpec.Reactions

open MptcpSpec

/-- The options of a RST that carries the reason the RFC names, or none
after fallback (`RstReasonOk`). -/
def rstFor (fallenBack : Bool) (reason : TcpRstReason) : List MptcpOption :=
  if fallenBack then [] else [.tcpRst false reason]

theorem rstFor_ok (fallenBack : Bool) (reason : TcpRstReason) :
    RstReasonOk fallenBack reason (rstFor fallenBack reason) := by
  unfold RstReasonOk rstFor
  cases fallenBack <;> simp

/-- A bare ACK: a segment with no MPTCP option. -/
def bareAck : Reply := .segment ⟨false, true, false⟩ []

/-! ## The first-subflow handshake (§3.1) -/

theorem synAckAnswers_facts {syn sa : Capable} (h : synAckAnswers syn sa = true) :
    (∃ kb, sa.synAckKey? = some kb) ∧ sa.version = 1 ∧ sa.crypto = 1 := by
  unfold synAckAnswers at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨Option.isSome_iff_exists.1 h.1.1.1.1.2, h.1.1.1.2, h.1.2⟩

/-- The third packet the initiator sends: MP_CAPABLE with both keys, the
checksum decision in A, with the data parameters iff it carries data
(§3.1). -/
def thirdPacket (keyA : UInt64) (syn sa : Capable) (kb : UInt64) (carriesData : Bool) : Capable :=
  let f : FlagsV1 := { checksumRequired := checksumsUsed syn sa, crypto := 1 }
  if carriesData then .ackDataV1 f keyA kb 1 (if checksumsUsed syn sa then some 0 else none)
  else .ackV1 f keyA kb

/-- The initiator always has a third packet the rules allow (§3.1). -/
theorem initiatorAck_total (p : HostPolicy) (keyA : UInt64) (syn : Capable) (synAck : Option Capable)
    (carriesData : Bool) : ∃ ack, InitiatorAck p keyA syn synAck carriesData ack := by
  cases synAck with
  | none => exact ⟨none, rfl⟩
  | some sa =>
    by_cases hv : synAckAnswers syn sa = false
    · exact ⟨none, by simp [InitiatorAck, hv]⟩
    by_cases hc : sa.checksumRequired = true ∧ p.acceptsChecksum = false
    · exact ⟨none, by simp [InitiatorAck, hv, hc]⟩
    have hv' : synAckAnswers syn sa = true := by simpa using hv
    obtain ⟨⟨kb, hkb⟩, hver, hcr⟩ := synAckAnswers_facts hv'
    refine ⟨some (thirdPacket keyA syn sa kb carriesData), ?_⟩
    simp only [InitiatorAck, hv, hc, ↓reduceIte]
    refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hver]; cases carriesData <;> rfl
    · rw [hcr]; cases carriesData <;> rfl
    · rw [hkb]; cases carriesData <;> rfl
    · cases carriesData <;> rfl
    · cases carriesData
      · rfl
      · refine ⟨rfl, ?_⟩
        cases checksumsUsed syn sa <;> simp

/-- "If A does not immediately have data to send, it MUST include the
MP_CAPABLE on the first ACK" (§3.1): the initiator that leaves it out, when
the SYN/ACK is a valid answer it accepts, does not meet the rule. -/
theorem initiatorAck_acts {p : HostPolicy} {keyA : UInt64} {syn sa : Capable} {cd : Bool}
    (h : InitiatorAck p keyA syn (some sa) cd none) (hv : synAckAnswers syn sa = true)
    (hc : ¬ (sa.checksumRequired = true ∧ p.acceptsChecksum = false)) : False := by
  simp only [InitiatorAck, hv, hc, Bool.true_eq_false, ↓reduceIte] at h
  obtain ⟨a, ha, -⟩ := h
  cases ha

/-- A's first data repeats the MP_CAPABLE of the first ACK with the data
parameters (§3.1); doing so meets the rule, and sending the data without it
does not. -/
theorem initiatorFirstData_total (third : Capable) (dataAckFromB : Bool) (seg : SegmentView) :
    ∃ opts, InitiatorFirstDataOk third dataAckFromB seg opts := by
  cases third
  case ackV1 f ka kb =>
    refine ⟨[.capable (.ackDataV1 f ka kb 1 (if f.checksumRequired then some 0 else none))], ?_⟩
    intro _ _ _
    exact ⟨1, if f.checksumRequired then some 0 else none, by simp,
      by cases f.checksumRequired <;> rfl⟩
  all_goals exact ⟨[], trivial⟩

theorem initiatorFirstData_acts {f : FlagsV1} {ka kb : UInt64} {seg : SegmentView}
    (h : InitiatorFirstDataOk (.ackV1 f ka kb) false seg []) (hp : seg.payload ≠ [])
    (hs : seg.relSeq = 1) : False := by
  obtain ⟨_, _, hm, -⟩ := h rfl hp hs
  cases hm

/-! ## MP_JOIN (§3.2) -/

/-- B always has a reply to a SYN with MP_JOIN, when its token table names
the connections it knows: a SYN/ACK with MP_JOIN and HMAC-B for a known
token it accepts, a RST otherwise (§3.2, §3.8). -/
theorem responderJoinReply_total (known : List UInt32) (keysFor : UInt32 → Option JoinKeys)
    (hk : ∀ tok, tok ∈ known ↔ ∃ k, keysFor tok = some k ∧ token k.keyB = tok)
    (syn : MptcpOption) (accept fallenBack : Bool) (nonceB : UInt32) :
    ∃ reply, ResponderJoinReply known keysFor syn reply accept fallenBack := by
  cases syn
  case joinSyn b aid tok nA =>
    by_cases hacc : tok ∈ known ∧ accept = true
    · obtain ⟨k, hkf, htok⟩ := (hk tok).1 hacc.1
      refine ⟨.segment ⟨true, true, false⟩
        [.joinSynAck b aid (joinSynAckHmac k.keyB k.keyA nonceB nA) nonceB], hk, ?_⟩
      simp only [hacc, and_self, ↓reduceIte]
      refine Or.inr ?_
      simp only [hkf]
      exact ⟨htok, by simp, by simp, by simp, ⟨_, List.mem_singleton_self _, rfl⟩⟩
    · by_cases hkn : tok ∈ known
      · have ha : accept = false := by cases accept <;> simp_all
        refine ⟨.rst (rstFor fallenBack .adminProhibited), hk, ?_⟩
        simp only [hkn, ha, true_and, Bool.false_eq_true, ↓reduceIte]
        exact rstFor_ok fallenBack .adminProhibited
      · refine ⟨.rst (rstFor fallenBack .unspecified), hk, ?_⟩
        simp only [hkn, false_and, ↓reduceIte]
        exact ⟨.unspecified, rstFor_ok fallenBack .unspecified⟩
  all_goals exact ⟨bareAck, hk, trivial⟩

/-- A SYN with MP_JOIN is answered: a bare ACK with no MP_JOIN is not a
reply the rules allow (§3.2). -/
theorem responderJoinReply_acts {known : List UInt32} {keysFor : UInt32 → Option JoinKeys}
    {b : Bool} {aid : UInt8} {tok nA : UInt32} {accept fallenBack : Bool}
    (h : ResponderJoinReply known keysFor (.joinSyn b aid tok nA) bareAck accept fallenBack) : False := by
  obtain ⟨-, h⟩ := h
  simp only [bareAck] at h
  split_ifs at h with hc
  · rcases h with h | h
    · exact h
    · split at h
      · rename_i f opts k heq _
        cases heq
        exact absurd h.2.1 (by decide)
      · exact h

/-- A always has a reaction to the SYN/ACK of its MP_JOIN SYN: the ACK with
HMAC-A when the SYN/ACK carries MP_JOIN with the expected HMAC-B, a RST
otherwise (§3.2, §3.8). -/
theorem initiatorJoinAck_total (k : JoinKeys) (nonceA : UInt32) (opts : List MptcpOption)
    (fallenBack : Bool) : ∃ reply payload, InitiatorJoinAck k nonceA opts reply payload fallenBack := by
  unfold InitiatorJoinAck
  split
  · rename_i b aid h nB _
    split
    · exact ⟨.segment ⟨false, true, false⟩ [.joinAck (joinAckHmac k.keyA k.keyB nonceA nB)], [],
        rfl, rfl, rfl, rfl, .joinAck (joinAckHmac k.keyA k.keyB nonceA nB), List.mem_singleton_self _, rfl⟩
    · exact ⟨.rst (rstFor fallenBack .mptcpSpecific), [], rstFor_ok _ _⟩
  · exact ⟨.rst (rstFor fallenBack .mptcpSpecific), [], rstFor_ok _ _⟩

/-- A answers B's SYN/ACK: a bare ACK without MP_JOIN is not a reaction the
rules allow (§3.2: "Host A sends an ACK containing an MP_JOIN option"). -/
theorem initiatorJoinAck_acts {k : JoinKeys} {nonceA : UInt32} {opts : List MptcpOption}
    {payload : Bytes} {fallenBack : Bool}
    (h : InitiatorJoinAck k nonceA opts bareAck payload fallenBack) : False := by
  unfold InitiatorJoinAck bareAck at h
  split at h
  · split at h
    · obtain ⟨-, -, -, -, x, hx, -⟩ := h
      cases hx
    · exact h
  · exact h

/-- B always has a reaction to the third packet: a TCP ACK when it carries
MP_JOIN with the expected HMAC-A, a RST otherwise (§3.2, §3.8). -/
theorem responderJoinFinal_total (k : JoinKeys) (nA nB : UInt32) (opts : List MptcpOption)
    (fallenBack : Bool) : ∃ reply, ResponderJoinFinal k nA nB opts reply fallenBack := by
  by_cases h : ∃ o ∈ opts, joinAckOk k nA nB o
  · exact ⟨.segment ⟨false, true, false⟩ [], fun _ => ⟨rfl, rfl, rfl⟩, fun hn => absurd h hn⟩
  · exact ⟨.rst (rstFor fallenBack .mptcpSpecific), fun hy => absurd hy h, fun _ => rstFor_ok _ _⟩

/-- "receipt of this packet MUST trigger a regular TCP ACK in response"
(§3.2): a segment that does not acknowledge is not a reaction the rules
allow to a valid third packet. -/
theorem responderJoinFinal_acts {k : JoinKeys} {nA nB : UInt32} {opts : List MptcpOption}
    {f : SegFlags} {o : List MptcpOption} {fallenBack : Bool}
    (h : ResponderJoinFinal k nA nB opts (.segment f o) fallenBack)
    (hv : ∃ x ∈ opts, joinAckOk k nA nB x) (hf : f.ack = false) : False := by
  have := (h.1 hv).1
  rw [hf] at this
  cases this

/-- When A's retransmission timer for the third packet expires, A can
always send it again (§3.2: the third packet "MUST be retransmitted if
this ACK is not received"). -/
theorem preEstablishedTimeout_total (k : JoinKeys) (nA nB : UInt32) (r2Ms elapsedMs : Nat) :
    ∃ action payload, PreEstablishedTimeoutOk k nA nB action payload r2Ms elapsedMs :=
  ⟨.segment ⟨false, true, false⟩ [.joinAck (joinAckHmac k.keyA k.keyB nA nB)], [],
    rfl, rfl, rfl, rfl, .joinAck (joinAckHmac k.keyA k.keyB nA nB), List.mem_singleton_self _, rfl⟩

/-- A bare ACK without MP_JOIN is not the retransmitted third packet, and a
RST before R2 is not allowed (§3.2, RFC 9293 §3.8.3). -/
theorem preEstablishedTimeout_acts {k : JoinKeys} {nA nB : UInt32} {payload : Bytes}
    {r2Ms elapsedMs : Nat} (h : PreEstablishedTimeoutOk k nA nB bareAck payload r2Ms elapsedMs) :
    False := by
  obtain ⟨-, -, -, -, x, hx, -⟩ := h
  cases hx

/-! ## Checksums and mappings (§3.3, §3.3.1, §3.7) -/

/-- A subflow whose checksum presence breaks the negotiation can always be
closed with a RST (§3.3), and the host that does nothing does not meet the
rule. -/
theorem replyToChecksumPresence_total (negotiated : Bool) (m : Mapping) (fallenBack : Bool) :
    ∃ reply, ReplyToChecksumPresence negotiated m reply fallenBack :=
  ⟨some (.rst (rstFor fallenBack .mptcpSpecific)), fun _ => ⟨_, rfl, rstFor_ok _ _⟩⟩

theorem replyToChecksumPresence_acts {negotiated : Bool} {m : Mapping} {fallenBack : Bool}
    (h : ReplyToChecksumPresence negotiated m none fallenBack)
    (hp : checksumPresenceOk negotiated m = false) : False := by
  obtain ⟨_, he, -⟩ := h hp
  cases he

/-- A subflow with a receive window of unmapped data can always be closed
with a RST and its unmapped data dropped (§3.3.1, §3.7). -/
theorem noMappingReply_total (unmapped window : Nat) (fallenBack : Bool) :
    ∃ reply kept, NoMappingReply unmapped window reply kept fallenBack :=
  ⟨some (.rst (rstFor fallenBack .middleboxInterference)), false,
    fun _ => ⟨rfl, _, rfl, rstFor_ok _ _⟩⟩

theorem noMappingReply_acts {unmapped window : Nat} {kept fallenBack : Bool}
    (h : NoMappingReply unmapped window none kept fallenBack) (hw : window ≤ unmapped) : False := by
  obtain ⟨-, _, he, -⟩ := h hw
  cases he

/-- A checksum failure can always be answered with a RST carrying MP_FAIL
(§3.7); a reply without MP_FAIL does not meet the rule. -/
theorem checksumFailureReply_total (single : Bool) (dsn : UInt64) :
    ∃ reply, ChecksumFailureReply single dsn reply := ⟨.rst [.fail dsn], by simp [ChecksumFailureReply]⟩

theorem checksumFailureReply_acts {single : Bool} {dsn : UInt64}
    (h : ChecksumFailureReply single dsn bareAck) : False := by
  obtain ⟨-, -, -, hm⟩ := h
  cases hm

/-! ## MP_FASTCLOSE (§3.5) -/

/-- A host can always close the connection fast: Option R, a RST with
MP_FASTCLOSE on every subflow. -/
theorem fastCloseSend_total (peerKey : UInt64) (subflows : List Nat) :
    ∃ plan, FastCloseSendOk peerKey subflows plan :=
  ⟨fun _ => .rst [.fastClose peerKey], Or.inr fun _ _ => ⟨_, rfl, by simp⟩⟩

/-- B always has a reaction to an MP_FASTCLOSE: it closes and resets the
subflows (§3.5); the host that stays open does not meet the rule. -/
theorem fastCloseReceive_total (ownKey : UInt64) (subflows : List Nat) (on : Nat) (received : Reply) :
    ∃ resp closes, FastCloseReceiveOk ownKey subflows on received resp closes := by
  refine ⟨fun _ => some (.rst []), true, ?_⟩
  cases received with
  | segment f opts => exact fun _ => ⟨rfl, ⟨_, rfl⟩, fun _ _ => ⟨_, rfl⟩⟩
  | rst opts => exact fun _ => ⟨rfl, fun _ _ _ => ⟨_, rfl⟩⟩

theorem fastCloseReceive_acts {ownKey : UInt64} {subflows : List Nat} {on : Nat} {opts : List MptcpOption}
    {resp : Nat → Option Reply} (h : FastCloseReceiveOk ownKey subflows on (.rst opts) resp false)
    (hm : MptcpOption.fastClose ownKey ∈ opts) : False := by
  have := (h hm).1
  cases this

/-- After sending MP_FASTCLOSE on an ACK (Option A), A can always act when
its timer expires: retransmit below the limit, a RST at it (§3.5). -/
theorem fastCloseTimeout_total (peerKey : UInt64) (retransmissions limit : Nat) :
    ∃ action, FastCloseTimeoutOk peerKey retransmissions limit action := by
  by_cases h : retransmissions < limit
  · exact ⟨.segment ⟨false, true, false⟩ [.fastClose peerKey], h, rfl, rfl, rfl, by simp⟩
  · exact ⟨.rst [.fastClose peerKey], by omega, by simp⟩

/-! ## MP_FAIL and fallback (§3.7) -/

/-- The final infinite mapping (§3.7). -/
def infiniteDss : MptcpOption := .dss { mapping := some ⟨.long 0, 0, 0, none⟩ }

theorem infiniteDss_isInfinite : isInfiniteMapping infiniteDss := ⟨_, rfl, rfl⟩

/-- The receiver of an MP_FAIL can always answer it as the RFC requires: an
MP_FAIL with the infinite mapping on the first new packet, then no MPTCP
option (§3.7). -/
theorem mustAnswerFail_total (received : Reply) (state : FallbackView) (reverted : Bool) :
    ∃ after, MustAnswerFail received state after reverted := by
  cases received with
  | rst opts => exact ⟨[], trivial⟩
  | segment f opts =>
    cases reverted
    · refine ⟨[[.fail 0, infiniteDss]], fun _ => ⟨[[.fail 0, infiniteDss]], [], by simp, ?_, ?_, ?_, ?_⟩⟩
      · exact ⟨_, List.mem_singleton_self _, 0, by simp⟩
      · intro o ho
        simp only [List.mem_singleton] at ho
        subst ho
        refine ⟨by simp, fun x hx => ?_⟩
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl
        · exact Or.inl ⟨0, rfl⟩
        · exact Or.inr (Or.inl infiniteDss_isInfinite)
      · intro _
        exact ⟨_, [], rfl, infiniteDss, by simp, infiniteDss_isInfinite⟩
      · intro o ho; cases ho
    · exact ⟨[], fun _ => fun o ho => by cases ho⟩

/-- "the receiver of an MP_FAIL MUST also respond with an MP_FAIL in the
reverse direction" (§3.7): a host that has not reverted and sends nothing
does not meet the rule. -/
theorem mustAnswerFail_acts {f : SegFlags} {opts : List MptcpOption} {state : FallbackView}
    (h : MustAnswerFail (.segment f opts) state [] false) (hf : ∃ d, MptcpOption.fail d ∈ opts) :
    False := by
  obtain ⟨pre, post, he, ⟨o, ho, -⟩, -⟩ := h hf
  have : pre = [] := (List.append_eq_nil_iff.1 he.symm).1
  subst this
  cases ho

/-- An ACK for data without a Data ACK always has an allowed reaction
(§3.7). -/
theorem reactToAckWithoutDataAck_total (dataAckSeen isJoin others fallenBack : Bool) :
    ∃ r after, ReactToAckWithoutDataAck dataAckSeen isJoin others r after fallenBack := by
  unfold ReactToAckWithoutDataAck
  by_cases h1 : dataAckSeen = true
  · exact ⟨none, [], by simp [h1]⟩
  by_cases h2 : isJoin = true
  · exact ⟨some (.resetSubflow (rstFor fallenBack .middleboxInterference)), [],
      by simp only [h1, h2, ↓reduceIte, Bool.false_eq_true]; exact rstFor_ok _ _⟩
  by_cases h3 : others = false
  · exact ⟨some (.fallBack infiniteDss), [],
      by simp only [h1, h2, h3, ↓reduceIte, Bool.false_eq_true]
         exact ⟨infiniteDss_isInfinite, fun o ho => by cases ho⟩⟩
  · exact ⟨none, [], by simp [h1, h2, h3]⟩

/-- On an MP_JOIN subflow, an ACK for data without a Data ACK before any
Data ACK "MUST close the subflow with a RST" (§3.7): no reaction does not
meet the rule. -/
theorem reactToAckWithoutDataAck_acts {after : List (List MptcpOption)} {others fallenBack : Bool}
    (h : ReactToAckWithoutDataAck false true others none after fallenBack) : False := by
  simp [ReactToAckWithoutDataAck] at h

/-- A rejected MP_CAPABLE always has a reaction the RFCs allow (§3.1; RFC
6824 §3.1). -/
theorem capableErrorReaction_total (ctx : SegFlags) (e : DecodeError) :
    ∃ r, CapableErrorReaction ctx e r := by
  cases e
  case capableExtensibility v => exact ⟨if v = 0 then .ignoreSegment else .ignoreOption, fun _ => rfl⟩
  case capableNoCrypto => exact ⟨.ignoreOption, rfl⟩
  all_goals exact ⟨.ignoreOption, trivial⟩

/-! ## Closing (§3.3.3, §3.5) -/

/-- Whether a connection is closed can always be decided as the RFC says
(§3.3.3, §3.5), and a connection kept open after both DATA_FINs were
acknowledged does not meet the rule. -/
theorem connectionClosed_total (v : CloseView) : ∃ closed, ConnectionClosedOk v closed := by
  refine ⟨(v.ownDataFinAcked && v.peerDataFinAcked) || v.fastCloseReceived, ?_, ?_, ?_⟩
  · rintro ⟨h1, h2⟩; simp [h1, h2]
  · intro h; simp [h]
  · intro h
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))

theorem connectionClosed_acts {v : CloseView} (h : ConnectionClosedOk v false)
    (h1 : v.ownDataFinAcked = true) (h2 : v.peerDataFinAcked = true) : False := by
  have := h.1 ⟨h1, h2⟩
  cases this

/-- After its DATA_FIN is acknowledged a host can always close every
remaining subflow (§3.3.3), and one that keeps a subflow without a plan
does not meet the rule. -/
theorem closesAll_total (remaining : List Nat) (queued : Nat → Bool) :
    ∃ plan, ClosesAllAfterDataFinAck remaining queued plan :=
  ⟨fun _ => some .fin, fun _ _ => ⟨.fin, rfl, trivial⟩⟩

theorem closesAll_acts {s : Nat} {remaining : List Nat} {queued : Nat → Bool}
    (h : ClosesAllAfterDataFinAck remaining queued (fun _ => none)) (hs : s ∈ remaining) : False := by
  obtain ⟨_, he, -⟩ := h s hs
  cases he

/-! ## Obligations to keep state (§3.3.5, §3.3.6) -/

theorem keepsOriginal_acts {acked failed : Bool} (h : KeepsOriginalRetransmission acked failed false)
    (ha : acked = false) (hf : failed = false) : False := by
  have := h ha hf
  cases this

theorem subflowWindows_total (subflows : List Nat) (advertised : Nat → Nat) :
    SubflowWindowsStored subflows advertised advertised := fun _ _ => rfl

theorem subflowWindows_acts {s : Nat} {subflows : List Nat} {advertised : Nat → Nat}
    (h : SubflowWindowsStored subflows advertised (fun _ => 0)) (hs : s ∈ subflows)
    (ha : advertised s ≠ 0) : False := ha (h s hs).symm

#print axioms initiatorAck_total
#print axioms responderJoinReply_total
#print axioms mustAnswerFail_total

end MptcpSpec.Reactions
