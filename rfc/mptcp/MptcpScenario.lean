import MptcpReactions

set_option autoImplicit false

/-!
# One MPTCP connection that meets the rules at once

A connection between host A (the initiator) and host B, with values chosen
once and used by every rule: the first subflow's MP_CAPABLE handshake
(version 1, HMAC-SHA256, no checksums), A's first data with the MP_CAPABLE
data parameters, B's Data ACK, a second subflow joined with MP_JOIN and its
HMACs, B's ADD_ADDR with its HMAC and A's echo, a DATA_FIN that closes the
connection, and the TCP checks, windows and buffers on the way. Every
statement below is a rule of `MptcpProtocolRules` (or of the wire
specification) instantiated with this connection's values, and the
connection does the work: it negotiates, sends and maps data, acknowledges
it, joins a subflow, advertises an address and closes. The theorems
`handshake`, `dataTransfer`, `join`, `address`, `close`, `fastClose` (the
other way to end the connection), `tcpChecks` and `moreRules` state the
rules for these values; `mptcp_satisfiable` collects the rules that make a
host act in each part. The rules a host meets by reacting to a failure
(fallback, MP_FAIL, checksum failures, missing mappings) are in
`MptcpReactions`, each with a reaction for every input.

The keys, tokens, IDSNs and HMACs are those of RFC 8684 §3.1 and §3.2
(`token`, `idsn`, `joinSynAckHmac`, `joinAckHmac`, `addAddrHmac`), kept as
expressions: every rule compares them with the same expression, so no hash
is evaluated.
-/

namespace MptcpSpec.Scenario

open MptcpSpec MptcpSpec.Reactions

set_option maxRecDepth 100000

def keyA : UInt64 := 0x0102030405060708
def keyB : UInt64 := 0x1112131415161718

/-- Both hosts: version 1, HMAC-SHA256, no checksums required (the
administrator's choice, §3.1), but checksums accepted if the peer asks. -/
def policy : HostPolicy := ⟨[1], fun _ => 1, true, true⟩

def fl : FlagsV1 := { checksumRequired := false, crypto := 1 }

def syn : Capable := .synV1 1 fl
def synAck : Capable := .synAckV1 fl keyB
def ack : Capable := .ackV1 fl keyA keyB

/-! ## The first subflow (§3.1) -/

theorem handshake :
    keyUniqueAcross [] keyA ∧ keyUniqueAcross [] keyB ∧
      tokenUniqueAcross [] keyA ∧ tokenUniqueAcross [] keyB ∧
      statelessServerReply [] keyB false (some synAck) ∧
      InitiatorSyn policy syn ∧ ResponderReply policy (some syn) (some synAck) ∧
      InitiatorAck policy keyA syn (some synAck) false (some ack) ∧
      handshakeOutcome (some syn) (some synAck) (some ack) = .mptcp 1 false keyA keyB ∧
      ReceivedChecksumRequirementOk policy syn false ∧
      ReceivedChecksumRequirementOk policy synAck false ∧
      ReceivedChecksumRequirementOk policy ack false ∧
      CapableSendOk .firstSyn [.capable syn] ∧ CapableSendOk .firstSynAck [.capable synAck] ∧
      CapableSendOk .firstAck [.capable ack] ∧
      CapableReceiveOk .firstSyn [.capable syn] syn true ∧
      CapableReceiveOk .firstSynAck [.capable synAck] synAck true ∧
      CapableReceiveOk .firstAck [.capable ack] ack true ∧
      responderAcceptsAck keyB ack ∧ echoMismatch keyB ack = false ∧
      StopMptcpWhenCompromised (echoMismatch keyB ack) false false [] ∧
      NoMptcpAfterRegularHandshake (handshakeOutcome (some syn) (some synAck) (some ack)) [] ∧
      mayOpenSubflowTo fl.noNewSubflowsToSource true := by
  refine ⟨by simp [keyUniqueAcross], by simp [keyUniqueAcross], by simp [tokenUniqueAcross],
    by simp [tokenUniqueAcross], by simp [statelessServerReply], ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ⟨keyA, rfl⟩, ?_, ?_, ?_, ?_⟩
  · refine ⟨trivial, by decide, ?_, by decide, by decide, rfl⟩
    intro v hv
    simp only [policy, List.mem_singleton] at hv
    subst hv
    decide
  · exact ⟨by decide, by decide, by decide, fun _ => rfl, rfl⟩
  · simp only [InitiatorAck, show synAckAnswers syn synAck = true by decide,
      show ¬ (synAck.checksumRequired = true ∧ policy.acceptsChecksum = false) by decide,
      Bool.true_eq_false, ↓reduceIte]
    exact ⟨ack, rfl, rfl, rfl, rfl, rfl, trivial⟩
  · decide
  all_goals first
    | (intro h; exact absurd h (by decide))
    | (intro c hc; simp only [List.mem_singleton, MptcpOption.capable.injEq] at hc; subst hc
       exact ⟨rfl, by simp [MptcpOption.isJoin]⟩)
    | (intro _; exact ⟨by simp, rfl, by simp [MptcpOption.isJoin]⟩)
    | (simp [echoMismatch, ack, Capable.ackKeys?])

/-! ## A's first data and B's Data ACK (§3.1, §3.3) -/

/-- A's first data: two octets at subflow sequence number 1. -/
def seg1 : SegmentView := ⟨⟨false, true, false⟩, 1, [0x41, 0x42]⟩

/-- The MP_CAPABLE with data parameters that carries the first data. -/
def firstData : Capable := .ackDataV1 fl keyA keyB 2 none

/-- The mapping the data parameters declare: DSN IDSN-A + 1, SSN 1, two
octets. -/
def m1 : Mapping := ⟨.long (idsn keyA + 1), 1, 2, none⟩

def d1 : Declared := Declared.ofMapping (idsn keyA + 1) m1 false 1

/-- B's Data ACK for the two octets: the DSN after them. -/
def dataAck1 : MptcpOption := .dss { dataAck := some (.long (dsnAt (idsn keyA) 3)) }

theorem dsnAt_one (x : UInt64) : dsnAt x 1 = x + 1 := by
  unfold dsnAt
  rw [UInt64.ofNat_add, UInt64.ofNat_toNat]
  rfl

theorem dataTransfer :
    InitiatorFirstDataOk ack false seg1 [.capable firstData] ∧
      CapableSendOk .firstData [.capable firstData] ∧
      CapableDataSenderOk false seg1 [0x41, 0x42] firstData ∧
      capableDataMapping keyA firstData = some m1 ∧
      MappingSenderOk false seg1 false m1 (idsn keyA + 1) [0x41, 0x42] ∧
      MappingCarriesStream (idsn keyA) [0x41, 0x42] (idsn keyA + 1) m1 false [0x41, 0x42] 1 ∧
      MappingRequiredUntilDataAck false seg1 [.capable firstData] ∧
      DataCoveredByMapping [d1] false seg1 ∧ MappingUnchanged [] d1 ∧
      DataAckValue (idsn keyA) (fun k => k ≤ 2) (dsnAt (idsn keyA) 3) ∧
      AcceptOctetOk true true true ∧ RightEdgeOk 1 1000 3 1000 ∧
      UsesRcvWndOk [dataAck1] true ∧ SendBufferSizeOk 8192 4096 ∧
      SubflowWindowsStored [1] (fun _ => 1000) (fun _ => 1000) ∧
      MayFree false ⟨true, [1], fun _ => true, fun _ => false⟩ true ∧
      KeepsOriginalRetransmission false false true ∧
      DupAckCongestionOk false [dataAck1] false ∧ SignalDupAcksOk [false, true, false] ∧
      UnmappedDataAckedOk true false true ∧ FirstDataDelivered [0x41] (some 0x41) ∧
      mayStartSubflows true := by
  have hm : capableDataMapping keyA firstData = some m1 := by
    simp [capableDataMapping, firstData, m1]
  have hms : MappingSenderOk false seg1 false m1 (idsn keyA + 1) [0x41, 0x42] := by
    refine ⟨rfl, rfl, fun _ => rfl, ?_⟩
    simp only [m1, show ((2 : UInt16) = 0) = False by decide, ↓reduceIte]
    refine ⟨by decide, by simp [seg1], fun _ => ⟨0, by simp [seg1], by decide⟩, ?_, ?_⟩
    · intro i hi
      simp only [seg1, List.length_cons, List.length_nil] at hi
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl <;> decide
    · intro cs h; cases h
  have h1 : InitiatorFirstDataOk ack false seg1 [.capable firstData] :=
    fun _ _ _ => ⟨2, none, by simp [firstData], rfl⟩
  have h2 : CapableSendOk .firstData [.capable firstData] := by
    intro c hc
    simp only [List.mem_singleton, MptcpOption.capable.injEq] at hc
    subst hc
    exact ⟨rfl, by simp [MptcpOption.isJoin]⟩
  have h3 : CapableDataSenderOk false seg1 [0x41, 0x42] firstData := ⟨by decide, m1, hm, hms⟩
  have h4 : MappingCarriesStream (idsn keyA) [0x41, 0x42] (idsn keyA + 1) m1 false [0x41, 0x42] 1 :=
    fun _ => ⟨dsnAt_one _, le_refl _, rfl, rfl, fun h => absurd h (by decide)⟩
  have h5 : MappingRequiredUntilDataAck false seg1 [.capable firstData] :=
    fun _ _ => Or.inr ⟨fl, keyA, keyB, 2, none, by simp [firstData]⟩
  have h6 : DataCoveredByMapping [d1] false seg1 := by
    intro _ i hi
    refine ⟨d1, by simp, rfl, by decide, ?_⟩
    simp only [seg1, List.length_cons, List.length_nil] at hi
    simp only [Declared.covers, d1, Declared.ofMapping, Declared.subflowLen, m1, seg1]
    simp
    omega
  have h7 : MappingUnchanged [] d1 := ⟨rfl, (fun _ h => by cases h), (fun _ _ h => by cases h)⟩
  have h8 : DataAckValue (idsn keyA) (fun k => k ≤ 2) (dsnAt (idsn keyA) 3) :=
    ⟨3, by decide, rfl, fun k hk => by omega, by omega⟩
  have h9 : UsesRcvWndOk [dataAck1] true :=
    fun _ => ⟨{ dataAck := some (.long (dsnAt (idsn keyA) 3)) }, _, by simp [dataAck1], rfl⟩
  have h10 : SignalDupAcksOk [false, true, false] := by
    intro i ha hb
    match i with
    | 0 => simp at ha
    | 1 => simp at hb
    | k + 2 => simp at hb
  have h11 : DupAckCongestionOk false [dataAck1] false := fun h => absurd h (by decide)
  exact ⟨h1, h2, h3, hm, hms, h4, h5, h6, h7, h8, fun _ => ⟨rfl, rfl⟩, by unfold RightEdgeOk; omega, h9,
    by unfold SendBufferSizeOk; omega, fun _ _ => rfl, fun _ => ⟨fun _ => rfl, fun _ _ => Or.inl rfl⟩,
    fun _ _ => rfl, h11, h10, fun _ _ => rfl, fun _ h => by simpa using h, rfl⟩

/-! ## A second subflow (§3.2) -/

def addrA1 : IpAddr := .v4 [192, 0, 2, 1]
def addrA2 : IpAddr := .v4 [192, 0, 2, 11]
def addrB1 : IpAddr := .v4 [198, 51, 100, 1]
def addrB2 : IpAddr := .v4 [198, 51, 100, 2]

def jk : JoinKeys := ⟨keyA, keyB⟩
def nonceA : UInt32 := 7
def nonceB : UInt32 := 9

/-- A's SYN from its second address, Address ID 1, with B's token. -/
def joinSynO : MptcpOption := .joinSyn false 1 (token keyB) nonceA
/-- B's SYN/ACK from its first address (Address ID 0) with HMAC-B. -/
def joinSynAckO : MptcpOption := .joinSynAck false 0 (joinSynAckHmac keyB keyA nonceB nonceA) nonceB
/-- A's ACK with HMAC-A. -/
def joinAckO : MptcpOption := .joinAck (joinAckHmac keyA keyB nonceA nonceB)

def knownTokens : List UInt32 := [token keyB]
def keysFor (t : UInt32) : Option JoinKeys := if t = token keyB then some jk else none

def tuple2 : SubflowTuple := ⟨addrB1, addrA2, 443, 40000⟩

theorem keysFor_ok : ∀ tok, tok ∈ knownTokens ↔ ∃ k, keysFor tok = some k ∧ token k.keyB = tok := by
  intro tok
  constructor
  · intro h
    simp only [knownTokens, List.mem_singleton] at h
    subst h
    exact ⟨jk, by simp [keysFor], rfl⟩
  · rintro ⟨k, hk, ht⟩
    unfold keysFor at hk
    split at hk
    · rename_i h; simp [knownTokens, h]
    · cases hk

theorem join :
    JoinDemultiplexed [jk] joinSynO (some jk) ∧ joinSynOk jk joinSynO ∧
      joinAddrIdOk (initialAddrTable addrA1) addrA2 joinSynO ∧
      ResponderJoinReply knownTokens keysFor joinSynO (.segment ⟨true, true, false⟩ [joinSynAckO]) true false ∧
      joinSynAckOk jk nonceA joinSynAckO ∧
      joinAddrIdOk (initialAddrTable addrB1) addrB1 joinSynAckO ∧
      InitiatorJoinAck jk nonceA [joinSynAckO] (.segment ⟨false, true, false⟩ [joinAckO]) [] false ∧
      joinAckOk jk nonceA nonceB joinAckO ∧
      ResponderJoinFinal jk nonceA nonceB [joinAckO] (.segment ⟨false, true, false⟩ []) false ∧
      PreEstablishedSendOk .preEstablished [] ∧
      PreEstablishedTimeoutOk jk nonceA nonceB (.segment ⟨false, true, false⟩ [joinAckO]) [] 100000 3000 ∧
      joinInitiatorStep .preEstablished true = .established ∧
      EstablishedDemultiplexed [(tuple2, token keyB)] tuple2 (some (token keyB)) := by
  have hsa : joinSynAckOk jk nonceA joinSynAckO := rfl
  have hack : joinAckOk jk nonceA nonceB joinAckO := rfl
  refine ⟨⟨by simp, rfl⟩, rfl, ?_, ⟨keysFor_ok, ?_⟩, hsa, ?_, ?_, hack, ?_, fun _ => rfl,
    ⟨rfl, rfl, rfl, rfl, joinAckO, by simp, hack⟩, rfl, ⟨by simp, fun u hu => by simpa using hu⟩⟩
  · intro a ha; simp [initialAddrTable, addrA1] at ha
  · simp only [joinSynO, knownTokens, List.mem_singleton, and_self, ↓reduceIte]
    refine Or.inr ?_
    simp only [keysFor, ↓reduceIte]
    refine ⟨rfl, ?_, ?_, ?_, joinSynAckO, by simp, hsa⟩ <;> trivial
  · intro a ha; simp [initialAddrTable] at ha; simp [ha]
  · unfold InitiatorJoinAck
    split
    · rename_i b aid h nB heq
      simp only [joinSynAckO, List.find?_cons, Option.some.injEq,
        MptcpOption.joinSynAck.injEq] at heq
      obtain ⟨-, -, rfl, rfl⟩ := heq
      split_ifs with hh
      · exact ⟨rfl, rfl, rfl, rfl, joinAckO, by simp, hack⟩
      · exact absurd rfl hh
    · rename_i hno
      exact absurd (by simp [joinSynAckO]) (hno false 0 (joinSynAckHmac keyB keyA nonceB nonceA) nonceB)
  · exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun h => absurd ⟨joinAckO, by simp, hack⟩ h⟩

/-! ## B advertises its second address (§3.4.1) -/

def addB : AddAddr :=
  { addrId := 3, addr := addrB2, port := none, echo := false,
    truncHmac := some (addAddrHmac keyB keyA 3 addrB2 none) }

/-- What A received from B's addresses, accepted: the SYN/ACK and the
ADD_ADDR. -/
def receivedByA : List (IpAddr × Bool × MptcpOption) :=
  [(addrB1, true, joinSynAckO), (addrB1, true, .addAddr addB)]

theorem address :
    addAddrSenderOk keyB keyA addB ∧ addAddrIdOk (initialAddrTable addrB1) addB ∧
      AddAddrReceive keyB keyA addB (.acceptAndEcho (addAddrEcho addB)) ∧
      PeerAddrTableStored addrB1 receivedByA (peerAddrTable addrB1 receivedByA) ∧
      (peerAddrTable addrB1 receivedByA).map Prod.fst = [3, 0, 0] ∧
      AddAddrConnectPortOk addB 443 443 ∧ RetryAfterFailureOk false true := by
  refine ⟨fun _ => rfl, fun _ a ha => ?_, ⟨rfl, rfl, rfl⟩, ⟨?_, fun _ h => h⟩, ?_, rfl, (fun h => by cases h)⟩
  · simp [initialAddrTable, addB] at ha
  · intro e he
    simp [peerJoinTable, receivedByA, peerAddrTable, joinSynAckO, AddrTable.afterReceived,
      initialAddrTable, addB] at he ⊢
    simp_all
  · simp [peerAddrTable, receivedByA, joinSynAckO, AddrTable.afterReceived, initialAddrTable, addB]

/-! ## The DATA_FIN and the end of the connection (§3.3.3) -/

/-- A's DATA_FIN after its two octets: offset 3, not attached to data. -/
def finM : Mapping := ⟨.long (dsnAt (idsn keyA) 3), 0, 1, none⟩
def segFin : SegmentView := ⟨⟨false, true, false⟩, 3, []⟩

theorem close :
    MappingSenderOk false segFin true finM (dsnAt (idsn keyA) 3) [] ∧
      dssSenderFinOk { mapping := some finM, dataFin := true } ∧
      DataFinDsnFixed [(dsnAt (idsn keyA) 3, finM)] ∧
      MappingCarriesStream (idsn keyA) [0x41, 0x42] (dsnAt (idsn keyA) 3) finM true [] 3 ∧
      DataFinAckOk (idsn keyA) (fun k => k ≤ 3) 3 (dsnAt (idsn keyA) 4) 4 ∧
      MayCloseAllSubflows [] true ∧ CombineFinOk [1, 2] 1 (fun _ => false) true true ∧
      ClosesAllAfterDataFinAck [1, 2] (fun _ => false) (fun _ => some .fin) ∧
      CloseFunctioningOk true [] false .fin ∧
      ConnectionClosedOk ⟨true, true, false, false, false, false, false, false⟩ true ∧
      RstReasonOk false .mptcpSpecific [.tcpRst false .mptcpSpecific] := by
  refine ⟨⟨rfl, rfl, fun _ => rfl, ?_⟩, (fun _ => ⟨finM, rfl, by decide⟩), (fun _ ha _ hb => by
      simp at ha hb; rw [ha, hb]),
    (fun _ => ⟨rfl, by decide, rfl, rfl, fun _ => rfl⟩), ⟨rfl, fun _ k hk => hk⟩, (fun _ => Or.inl rfl),
    (fun _ _ _ _ _ => rfl), (fun _ _ => ⟨.fin, rfl, trivial⟩), trivial,
    ⟨(fun _ => rfl), (fun h => by cases h), (fun _ => Or.inl ⟨rfl, rfl⟩)⟩, ⟨false, by simp⟩⟩
  simp only [finM, show ((1 : UInt16) = 0) = False by decide, ↓reduceIte]
  refine ⟨rfl, (fun _ => ⟨?_, ?_, ?_⟩), (fun h => absurd rfl h), (fun i hi => absurd hi (by simp [segFin])),
    (fun cs h => by cases h)⟩ <;> trivial

/-! ## A fast close instead (§3.5) -/

theorem fastClose :
    FastCloseSendOk keyB [1, 2] (fun _ => .rst [.fastClose keyB]) ∧
      fastCloseSenderOk keyB ⟨false, false, true⟩ (.fastClose keyB) ∧
      fastCloseValid keyB (.fastClose keyB) ∧
      FastCloseReceiveOk keyB [1, 2] 1 (.rst [.fastClose keyB]) (fun _ => some (.rst [])) true ∧
      NoDataAfterFastClose true false false ∧
      ConnectionClosedOk ⟨false, false, true, true, false, false, false, false⟩ true :=
  ⟨Or.inr fun _ _ => ⟨_, rfl, by simp⟩, ⟨rfl, rfl, Or.inr rfl⟩, rfl,
    fun _ => ⟨rfl, fun _ _ _ => ⟨_, rfl⟩⟩, fun _ => rfl,
    ⟨(fun h => by cases h.1), (fun h => by cases h), (fun _ => Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))⟩⟩

/-! ## The TCP checks before MPTCP signals are processed (§3) -/

/-- An ESTABLISHED subflow that has sent 100 octets and expects octet 500:
the segment B sends next passes TCP's checks, so its MPTCP options may be
acted on. -/
def view : TcpView := ⟨.synchronized, 1000, 1100, 500, 4096, 4096⟩
def nextSeg : TcpSegment := ⟨⟨false, true, false⟩, 500, 1100, 2⟩

theorem tcpChecks : tcpValid view nextSeg = true ∧ ProcessSignalsOk view nextSeg true :=
  ⟨by decide, fun _ => by decide⟩

/-- The rules of RFC 8684 are satisfiable at once by one connection that
negotiates MPTCP, sends and maps data, acknowledges it, joins a second
subflow, advertises an address, and closes with a DATA_FIN (or, instead,
with MP_FASTCLOSE), each rule applied to that connection's values. -/
theorem mptcp_satisfiable :
    (keyUniqueAcross [] keyA ∧ InitiatorSyn policy syn ∧ ResponderReply policy (some syn) (some synAck) ∧
      InitiatorAck policy keyA syn (some synAck) false (some ack) ∧
      handshakeOutcome (some syn) (some synAck) (some ack) = .mptcp 1 false keyA keyB) ∧
    (InitiatorFirstDataOk ack false seg1 [.capable firstData] ∧
      MappingSenderOk false seg1 false m1 (idsn keyA + 1) [0x41, 0x42] ∧
      DataAckValue (idsn keyA) (fun k => k ≤ 2) (dsnAt (idsn keyA) 3)) ∧
    (ResponderJoinReply knownTokens keysFor joinSynO (.segment ⟨true, true, false⟩ [joinSynAckO]) true false ∧
      InitiatorJoinAck jk nonceA [joinSynAckO] (.segment ⟨false, true, false⟩ [joinAckO]) [] false ∧
      ResponderJoinFinal jk nonceA nonceB [joinAckO] (.segment ⟨false, true, false⟩ []) false) ∧
    AddAddrReceive keyB keyA addB (.acceptAndEcho (addAddrEcho addB)) ∧
    ConnectionClosedOk ⟨true, true, false, false, false, false, false, false⟩ true ∧
    ConnectionClosedOk ⟨false, false, true, true, false, false, false, false⟩ true ∧
    ProcessSignalsOk view nextSeg true :=
  ⟨⟨handshake.1, handshake.2.2.2.2.2.1, handshake.2.2.2.2.2.2.1, handshake.2.2.2.2.2.2.2.1,
      handshake.2.2.2.2.2.2.2.2.1⟩,
    ⟨dataTransfer.1, dataTransfer.2.2.2.2.1, dataTransfer.2.2.2.2.2.2.2.2.2.1⟩,
    ⟨join.2.2.2.1, join.2.2.2.2.2.2.1, join.2.2.2.2.2.2.2.2.1⟩,
    address.2.2.1, close.2.2.2.2.2.2.2.2.2.1, fastClose.2.2.2.2.2, tcpChecks.2⟩

#print axioms handshake
#print axioms dataTransfer
#print axioms join
#print axioms address
#print axioms close
#print axioms mptcp_satisfiable

/-! ## The same connection against the remaining sending and receiving rules -/

/-- The rules on widths, windows, sanity checks, priorities, bottlenecks
and addresses, for the data of `dataTransfer` and the subflows of `join`:
A sent its octets with a 64-bit DSN, B answers with a 64-bit Data ACK; the
connection moves far less than 2^32 octets per MSL; B accepts the data in
window and the subflow sanity test holds; A frees nothing on subflow ACKs
alone; both subflows are regular (not backup) and take no more than a
single-path flow at the shared bottleneck; no Urgent data; B's REMOVE_ADDR
never comes, so nothing is closed for it. -/
theorem moreRules :
    DataAckWidthOk (fun k => decide (1 ≤ k ∧ k ≤ 2)) 1 3 (.long (dsnAt (idsn keyA) 3))
        (some { mapping := some m1 }) ∧
      WideWhenWrapRisk 1000000 { dataAck := some (.long (dsnAt (idsn keyA) 3)) } ∧
      SubflowSanityOk 1 1 1 1 true ∧ DataAckInferenceOk false .dataAck ∧
      OutOfWindowReplyOk false [dataAck1] ∧ SendInWindowOk [1001] 1 1000 3 3 3 [] ∧
      BackupUseOk [1, 2] (fun _ => false) (fun _ => true) 2 ∧
      SharedBottleneckOk [()] (fun _ => 50) (fun _ => 100) ∧ UrgentOk [d1] false 0 ∧
      BoundApplicationOk false [[dataAck1]] ∧ ReestablishAfterRstOk none true ∧
      RemoveAddrCloseOk true false ∧ RemovalAnnouncedOk [3] [] [] ∧
      RemoveAddrKeepaliveOk false false false ∧ RemoveAddrRstOk false true none ∧
      NewPortJoinOk none addB true false ∧ tcpRstSenderOk ⟨false, false, true⟩ (.tcpRst false .unspecified) ∧
      failSenderOk ⟨false, true, false⟩ 0 dataAck1 :=
  ⟨fun _ => rfl, (fun h => absurd h (by decide)), (fun _ => by omega), (fun h => by cases h),
    (fun h => by cases h), ⟨Or.inl (le_refl _), ⟨1001, by simp, by omega⟩, by decide⟩,
    (fun h => by cases h), (fun _ _ => by simp), (fun h => by cases h), (fun h => by cases h),
    (fun _ h => by cases h), (fun h => by cases h), (fun _ _ h => by cases h), (fun h => by cases h),
    (fun h => by cases h), (fun _ _ _ h => by cases h), rfl, trivial⟩

#print axioms moreRules

/-! ## The same first data, when a middlebox strips the options (§3.7) -/

/-- The final infinite mapping A sends: from the first data octet (subflow
position 1, DSN IDSN-A + 1) onward. -/
def mInf : Mapping := ⟨.long (idsn keyA + 1), 1, 0, none⟩
def finalInf : MptcpOption := .dss { mapping := some mInf }

/-- A later data segment on the first subflow, without options. -/
def seg2 : SegmentView := ⟨⟨false, true, false⟩, 3, [0x43]⟩

/-- If, after A's first data, an ACK for it arrives without a Data ACK
before any other subflow exists, A falls back: one final infinite mapping
that starts at the data the first mapping bound, then data on the one
subflow with no MPTCP option, no Data ACKs, and its send buffer cleared by
subflow ACKs (§3.7, §3.3.2). -/
theorem fallback :
    ReactToAckWithoutDataAck false false false (some (.fallBack finalInf)) [[]] false ∧
      InfiniteMappingOk false [d1] .noDataAck (idsn keyA + 1) mInf 1 ∧
      NoDataAckAfterInfinite [[]] ∧ SingleSendingSubflow [1] ∧
      InfiniteFallbackOk 1 [(1, seg2, [])] ∧ NoOptionsAfterFallback [[]] ∧
      MayFree true ⟨false, [1], fun _ => true, fun _ => false⟩ true ∧
      DataAckInferenceOk true .subflowAck := by
  refine ⟨?_, ?_, (fun _ h d hd => by simp at h; subst h; cases hd), (fun _ ha _ hb => by
      simp at ha hb; rw [ha, hb]), (fun _ h => by simp at h; subst h; exact ⟨fun _ => rfl, rfl⟩),
    (fun _ h => by simp at h; exact h), (fun _ => ⟨(fun h => by cases h), (fun _ _ => Or.inl rfl)⟩),
    (fun _ => rfl)⟩
  · simp only [ReactToAckWithoutDataAck, Bool.false_eq_true, ↓reduceIte]
    exact ⟨⟨mInf, rfl, rfl⟩, fun _ h => by simp at h; exact h⟩
  · refine ⟨rfl, rfl, rfl, (fun h hh => by simp at hh; subst hh; rfl), (fun cs h => by cases h), rfl,
      (fun _ => rfl), ?_, trivial⟩
    intro h hh _ _
    simp at hh
    subst hh
    simp [d1, Declared.ofMapping]

#print axioms fallback

end MptcpSpec.Scenario
