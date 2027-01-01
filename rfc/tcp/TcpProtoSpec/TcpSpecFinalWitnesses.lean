import TcpProtoSpec.KeepAliveAbortRstWitnesses
import TcpProtoSpec.TcpSweepCcWitnesses
import TcpProtoSpec.TcpSweepWitnesses

/-!
# SWS avoidance, SMSS, broadcast, throttle, Packet Too Big, MSS: witnesses

One section per rule. Each negative witness is a log the RFC forbids and
the rule rejects; each positive witness is the nearest log the RFC allows,
which the rule accepts.

* RFC 9293 §3.8.6.2.1 (MUST-38) and §3.7.1 (MUST-16): MMS_S is the IP
  layer's (`pathLimit`, `mmsSFor`), never a size the segment reports
  (`SenderSwsOk`, `effSndMssNow`, `SendOk`).
* RFC 9293 §3.8.6.2.2 (MUST-39): RCV.BUFF is configured and RCV.USER
  is read from the stream (`ReceiverSwsOk`, `LocalConfig.rcvBuff`,
  `rcvUserNow`).
* RFC 5681 §2: SMSS is at most what the path lets the sender transmit
  (`CongestionRecordsOk`, `smssCap`).
* RFC 1122 §4.2.5, RFC 9293 §3.9.2.3: a segment to a broadcast or
  multicast address is silently discarded (`ClosedOk`, `ListenOk`).
* RFC 5961 §7: the throttle may be host-wide (`ChallengeThrottleOk`,
  `RxDecision.hostThrottled`, `HostCalls.HostChallengeThrottleOk`).
* RFC 1191 §6.4: an immediate retransmission in response to a Packet
  Too Big (`RetransmitTimingOk`).
* RFC 9293 §3.7.1 (SHLD-5): the receive MSS the stack chose
  (`MssOfferedOk`, `LocalConfig.rcvMss`).

CUBIC is in `TcpSweepCcWitnesses` (`coldaudit_row6_*`).
-/

namespace TcpProtoSpec.TcpSpecFinalWitnesses

open TcpProtoSpec TcpProtoSpec.Decide TcpProtoSpec.TcpAuditR3Witnesses

private theorem inRange32_some {lo : UInt32} {n : Nat} {y : UInt32}
    (h : inRange32 lo n y = true) : ∃ k < n, y = lo + UInt32.ofNat k := by
  unfold inRange32 at h
  rw [Option.any_eq_true] at h
  obtain ⟨d, hd, hlt⟩ := h
  refine ⟨d, of_decide_eq_true hlt, ?_⟩
  unfold SerialArithmetic.distance at hd
  split at hd
  · cases hd
    have hlo : lo.toNat < 4294967296 := lo.toNat_lt
    have hy : y.toNat < 4294967296 := y.toNat_lt
    have hm : SerialArithmetic.modulus SerialArithmetic.tcpBits = 4294967296 := rfl
    rw [hm]
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_add, UInt32.toNat_ofNat']
    have h2 : (2 : Nat) ^ 32 = 4294967296 := rfl
    rw [h2]
    omega
  · cases hd

private theorem forall_occupies (s : Segment) (P : UInt32 → Prop)
    (h : ∀ k < s.segLen, P (s.header.seq + UInt32.ofNat k)) :
    ∀ y, occupies s y = true → P y := by
  intro y hy
  obtain ⟨k, hk, rfl⟩ := inRange32_some hy
  exact h k hk

private theorem not_outstanding_of_eq (st : SndState) (h : st.una = st.nxt) (y : UInt32) :
    outstanding st y = false := by
  unfold outstanding
  rw [h, UInt32.sub_self]
  cases st.iss.isSome
  · rfl
  · show inRange32 st.nxt (0 : UInt32).toNat y = false
    cases h' : inRange32 st.nxt (0 : UInt32).toNat y
    · rfl
    · obtain ⟨k, hk, _⟩ := inRange32_some h'
      simp at hk

private theorem not_outstanding_of_none (st : SndState) (h : st.iss = none) (y : UInt32) :
    outstanding st y = false := by
  simp [outstanding, h]

private theorem retransmits_none (a : Agreed) (p : List Event) (s : Segment)
    (h : (sndState a p).iss = none ∨ (sndState a p).una = (sndState a p).nxt) (y : UInt32) :
    retransmits a p s y = false := by
  unfold retransmits
  rcases h with h | h
  · rw [not_outstanding_of_none _ h]; simp
  · rw [not_outstanding_of_eq _ h]; simp

private theorem prefixesAux_append {α : Type} (acc l : List α) (e : α) :
    prefixesAux acc (l ++ [e]) = prefixesAux acc l ++ [(acc ++ l, e)] := by
  induction l generalizing acc with
  | nil => simp [prefixesAux]
  | cons x r ih => simp [prefixesAux, ih]

private theorem mem_prefixes_last {α : Type} (l : List α) (e : α) :
    (l, e) ∈ prefixes (l ++ [e]) := by
  simp [prefixes, prefixesAux_append]


/-! ## Sender SWS avoidance reads MMS_S from the IP layer -/

namespace SenderSws

/-- The peer offers MSS 10: SendMSS 10. -/
def swsAgreed : Agreed := { TcpAuditR3Witnesses.agreed with sendMss := 10 }
def swsPeer : Rx := mkRx 10 5000 1001 fSynAck 0 (opts := [.mss 10])
/-- A window update that leaves one octet of usable window
(SND.UNA + SND.WND - SND.NXT = 1); the largest window seen stays 65535. -/
def oneOctetWindow : Rx := mkRx 12 5001 1001 fAck 5001 (window := 1)

/-- Nagle off, 30 octets queued, a one-octet window. -/
def swsBase : List (Entry Unit) :=
  [.user 0 (.setNagle false),
   .sent openSyn sMore,
   .received swsPeer rMore,
   .sent synAckAck sMore,
   .user 11 (.send (List.replicate 30 7) false false),
   .received oneOctetWindow rMore]

/-- One octet into the one-octet window at `t`. -/
def oneOctet (t : Nat) : Tx := mkTx t 1001 5001 fAck (data := [7])

def swsTrace (t : Nat) : List (Entry Unit) := swsBase ++ [.sent (oneOctet t) sMore]

/-- Eff.snd.MSS is the connection's: min(SendMSS + 20, MMS_S) - 20 with
MMS_S the IP layer's 1500 (`exWireConfig.initialPathLimit`), so 10. -/
theorem coldaudit_row1_eff_snd_mss :
    effSndMssNow exWireConfig net swsAgreed swsBase (oneOctet 13) sMore = 10 := by
  decide +kernel

/-- RFC 9293 §3.8.6.2.1, MUST-38: "if a maximum-sized
segment can be sent, i.e., if: min(D,U) >= Eff.snd.MSS". With D = 30,
U = 1 and Eff.snd.MSS 10 none of rules (1) to (3) holds and the override timeout has not
passed, so the one-octet segment is rejected. A self-reported MMS_S of 21
would make Eff.snd.MSS 1; MMS_S is not a value the segment carries. -/
theorem coldaudit_row1_self_reported_mmss_rejected :
    ¬ SenderSwsOk exWireConfig ecfg net swsAgreed (swsTrace 13) := by
  intro h
  have := h (swsBase, .sent (oneOctet 13) sMore) (mem_prefixes_last _ _)
  revert this
  decide +kernel

/-- RFC 9293 §3.8.6.2.1 rule (4), "or if the override timeout occurs": the
same octet 200 ms after the data was queued is accepted. -/
theorem rfc9293_3_8_6_2_1_override_accepted :
    SenderSwsOk exWireConfig ecfg net swsAgreed (swsTrace 211) := by
  intro pe member
  simp only [swsTrace, swsBase, prefixes, prefixesAux, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | trivial | (dsimp only; decide +kernel)

/-- RFC 1122 §3.3.3: "A host that does not implement local fragmentation
MUST ensure that the transport layer (for TCP) ... obtains MMS_S from the IP
layer and does not send a datagram exceeding MMS_S in size." A segment of 41
octets on a connection whose MMS_S is 40, without PAWS, is rejected
(MUST-16 with MMS_S from the IP layer). -/
theorem rfc1122_3_3_3_segment_beyond_mmss_rejected :
    ¬ SendOk net { exWireConfig with initialPathLimit := 40 } agreed []
      { mkTx 1 1000 0 fSyn with bytes := List.replicate 41 0 } := by
  intro h
  have := h.2.2.2.2.1
  revert this
  decide +kernel

end SenderSws

/-! ## Receiver SWS avoidance reads RCV.BUFF and RCV.USER from the log -/

namespace ReceiverSws

/-- RCV.BUFF is 20 octets. -/
def rcvCfg : LocalConfig := { exWireConfig with rcvBuff := 20 }

/-- The handshake ACK offers the whole buffer. -/
def hsAck : Tx := mkTx 11 1001 5001 fAck (window := 20)
/-- The peer fills 19 octets. -/
def fill : Rx := mkRx 12 5001 1001 fAck 5001 (data := List.replicate 19 3)
/-- The ACK keeps the right edge at 5021: window 1. -/
def keepEdge : Tx := mkTx 13 1001 5020 fAck (window := 1)

def rcvBase : List (Entry Unit) :=
  [.sent openSyn sMore, .received peerSynAck rMore, .sent hsAck sMore,
   .received fill rMore, .sent keepEdge sMore]

/-- The user reads `n` octets. -/
def readN (n : Nat) : Entry Unit := .user 14 (.receive (List.replicate n 3))

/-- A window update offering `w` octets from RCV.NXT 5020. -/
def update (w : UInt16) : Tx := mkTx 15 1001 5020 fAck (window := w)

def rcvTrace (n : Nat) (w : UInt16) : List (Entry Unit) :=
  rcvBase ++ [readN n, .sent (update w) sMore]

/-- RCV.USER is the octets received less those RECEIVE returned: 19, then
18 after one octet is read. -/
theorem coldaudit_row2_rcv_user :
    rcvUserNow agreed rcvBase = 19 ∧ rcvUserNow agreed (rcvBase ++ [readN 1]) = 18 := by
  decide +kernel

/-- RFC 9293 §3.8.6.2.2, MUST-39: "keep RCV.NXT+RCV.WND
fixed until the reduction satisfies: RCV.BUFF - RCV.USER - RCV.WND >= min(
Fr * RCV.BUFF, Eff.snd.MSS )". Buffer 20, 18 unread, the edge kept by a
one-octet window: the reduction is 1 < min(10, 1460), so moving the edge by
one octet is rejected. Neither RCV.BUFF nor RCV.USER is a value the
segment carries. -/
theorem coldaudit_row2_self_reported_buffer_rejected :
    ¬ ReceiverSwsOk rcvCfg ecfg net agreed (rcvTrace 1 2) := by
  intro h
  have := h (rcvBase ++ [readN 1], .sent (update 2) sMore) (by
    show _ ∈ prefixes ((rcvBase ++ [readN 1]) ++ [.sent (update 2) sMore])
    exact mem_prefixes_last _ _)
  revert this
  decide +kernel

/-- RFC 9293 §3.8.6.2.2: "When the inequality is satisfied, RCV.WND is set to
RCV.BUFF-RCV.USER." Once the user has read 12 octets (7 unread) the
reduction is 12 ≥ 10 and the window 13 is accepted. -/
theorem rfc9293_3_8_6_2_2_update_accepted :
    ReceiverSwsOk rcvCfg ecfg net agreed (rcvTrace 12 13) := by
  intro pe member
  simp only [rcvTrace, rcvBase, prefixes, prefixesAux, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | trivial | (dsimp only; decide +kernel)

/-- RFC 9293 §3.8.6.2.2: when it moves, the window is RCV.BUFF - RCV.USER;
offering 14 with 7 unread is rejected. -/
theorem rfc9293_3_8_6_2_2_update_size_rejected :
    ¬ ReceiverSwsOk rcvCfg ecfg net agreed (rcvTrace 12 14) := by
  intro h
  have := h (rcvBase ++ [readN 12], .sent (update 14) sMore) (by
    show _ ∈ prefixes ((rcvBase ++ [readN 12]) ++ [.sent (update 14) sMore])
    exact mem_prefixes_last _ _)
  revert this
  decide +kernel

end ReceiverSws

/-! ## SMSS is at most what the path lets the sender transmit -/

namespace Smss

/-- Timestamps and PAWS agreed; the peer offers MSS 8960. -/
def tsAgreed : Agreed :=
  { sendMss := 8960, rcvShift := 0, sndShift := 0, tsOk := true, pawsEnabled := true }
/-- MMS_S is 1480 (an Ethernet path). -/
def pathCfg : LocalConfig := { exWireConfig with initialPathLimit := 1480 }

def tsSyn : Tx := mkTx 1 1000 0 fSyn (opts := [.timestamps 1 0])
def tsPeer : Rx := mkRx 10 5000 1001 fSynAck 0 (opts := [.mss 8960, .timestamps 7 1])
def tsAck : Tx := mkTx 11 1001 5001 fAck (opts := [.timestamps 11 7])

def tsBase : List (Entry Unit) := [.sent tsSyn sMore, .received tsPeer rMore, .sent tsAck sMore]

/-- The largest segment the sender can transmit: min(8960 + 20, 1480) - 20
- 12 (the Timestamps option on every segment) = 1448. -/
theorem coldaudit_row3_smss_cap : smssCap pathCfg net tsAgreed tsBase = 1448 := by
  decide +kernel

def record (smss : Nat) : CongestionVars := { cwnd := 4 * smss, ssthresh := 65535, smss := smss }

/-- RFC 5681 §2 ("The SMSS is the size of the largest
segment that the sender can transmit"): a record of SMSS 8960,
the peer's MSS, on a 1480-octet path is rejected. -/
theorem coldaudit_row3_smss_above_path_rejected :
    ¬ CongestionRecordsOk pathCfg rtoStd net tsAgreed (tsBase ++ [.congestion 11 (record 8960)]) := by
  intro h
  have := (h.1 (tsBase, .congestion 11 (record 8960)) (mem_prefixes_last _ _)).2.1
  revert this
  decide +kernel

/-- RFC 5681 §2: the record of SMSS 1448 meets the cap. -/
theorem rfc5681_2_smss_at_path_accepted :
    (record 1448).smss ≤ smssCap pathCfg net tsAgreed tsBase := by
  decide +kernel

/-- A path-MTU reduction to 1280 octets, then data. -/
def dropped : List (Entry Unit) :=
  tsBase ++ [.congestion 11 (record 1448), .wire (.pathMtuReduced 12 1280)]

def smallData : Tx := mkTx 13 1001 5001 fAck (data := [1]) (opts := [.timestamps 13 7])

/-- The cap after the reduction: min(8980, 1280) - 32 = 1248. -/
theorem rfc1191_6_4_cap_after_drop : smssCap pathCfg net tsAgreed dropped = 1248 := by
  decide +kernel

/-- RFC 1191 §6.4 describes updating PMTU-derived values after a path
MTU change. Under the SMSS definition of RFC 5681 §2, when the path drops
below the recorded SMSS,
data sent with no new congestion record is rejected. -/
theorem rfc1191_6_4_stale_smss_rejected :
    ¬ CongestionRecordsOk pathCfg rtoStd net tsAgreed (dropped ++ [.sent smallData sMore]) := by
  intro h
  obtain ⟨k, t', c, hik, hkj, hk⟩ :=
    h.2.2.2 4 12 1280 rfl (record 1448) rfl (by decide +kernel) 5 smallData sMore (by omega) rfl
      (by decide +kernel) (by decide)
  omega

end Smss

/-! ## A segment to a broadcast or multicast address is silently discarded -/

namespace Broadcast

/-- An <ACK> addressed to a broadcast address, with no TCB for it. -/
def bcastAck : Arrival :=
  { segment := mkSeg rp lp 5000 1001 fAck, broadcastDestination := true }

def rst : Segment := mkSeg lp rp 1001 0 fRst

/-- RFC 1122 §4.2.5 summarizes the requirement to silently discard
broadcast and multicast segments. RFC 9293 §3.9.2.3 applies it to all
incoming segments. In CLOSED, dropping the broadcast <ACK> is accepted
and a reset is rejected. -/
theorem coldaudit_row4_closed_broadcast_ack :
    ClosedOk bcastAck none ∧ ¬ ClosedOk bcastAck (some rst) := by
  unfold ClosedOk
  simp [discardsBroadcast, bcastAck]

/-- The same in LISTEN: ignored, never answered with a reset. -/
theorem coldaudit_row4_listen_broadcast_ack :
    ListenOk 1480 false bcastAck .ignore ∧ ¬ ListenOk 1480 false bcastAck (.reply rst) := by
  refine ⟨Or.inr (Or.inl rfl), ?_⟩
  intro h
  exact absurd h.2.1 (by decide)

/-- The same <ACK> to a unicast address still gets its reset in CLOSED
(RFC 9293 §3.10.7.1). -/
theorem rfc9293_3_10_7_1_unicast_ack_reset :
    ¬ ClosedOk { bcastAck with broadcastDestination := false } none := by
  unfold ClosedOk
  simp [discardsSyn, discardsBroadcast, bcastAck, mkSeg, Flags.ofNat, fAck]
  decide

private def ackPair : Lookup.Pair AddressesRoutes.Address :=
  ⟨⟨addr1, lp⟩, ⟨addr2, rp⟩⟩

private def connected : Lookup.Records AddressesRoutes.Address :=
  ⟨[ackPair], []⟩

/-- A broadcast ACK is discarded even when its socket pair matches a TCB. -/
theorem broadcast_ack_bypasses_existing_connection :
    discardsSyn bcastAck = false ∧
    Lookup.Dispatch connected ackPair bcastAck .ignored ∧
    ¬ Lookup.Dispatch connected ackPair bcastAck (.tcb ackPair) := by
  refine ⟨by decide, Lookup.dispatch_discard_group _ _ _ rfl, ?_⟩
  intro admitted
  exact absurd admitted.1 (by decide)

/-- Switching the destination facts to unicast admits the same ACK. -/
theorem unicast_ack_reaches_existing_connection :
    let unicast := { bcastAck with broadcastDestination := false }
    Lookup.Dispatch connected ackPair unicast (.tcb ackPair) ∧
    ¬ Lookup.Dispatch connected ackPair unicast .ignored := by
  refine ⟨⟨by decide, rfl, by simp [connected]⟩, ?_⟩
  intro discarded
  exact absurd (show Lookup.discardsIngress _ = true from discarded) (by decide)

end Broadcast

/-! ## The challenge ACK throttle may be host-wide -/

namespace Throttle

open TcpSweepWitnesses

/-- An in-window <RST> whose challenge ACK is withheld for the host's limit. -/
def hostRst (hostThrottled : Bool) : Rx :=
  let r := rx (seg 2006 0 fRst) 2001 500 .dropSilent true
  { r with d := { r.d with hostThrottled := hostThrottled } }

def loneHostRst (h : Bool) : List (Entry Unit) := opened ++ [.received (hostRst h) rMore]

/-- A host with a limit of one challenge ACK per second across connections. -/
def hostCfg : LocalConfig := { cfg5961 with hostChallengeLimit := some (1, 1000) }

/-- RFC 5961 §7 ("The system administrator can configure
the number of challenge ACKs that can be sent out in a given interval"): on
a host with a host-wide limit, a connection that has sent no challenge ACK
in the interval may withhold one for the host's limit; the host rule
(`HostCalls.HostChallengeThrottleOk`) checks the host's count. -/
theorem coldaudit_row7_host_limit_withholding_accepted :
    ChallengeThrottleOk hostCfg (ecfgLimit 1) ag (loneHostRst true) := by
  intro i x m h
  have hlt := (List.getElem?_eq_some_iff.1 h).1
  simp only [loneHostRst, opened, List.length_append, List.length_cons, List.length_nil] at hlt
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with hi | hi | hi | hi <;>
    subst hi <;> simp only [loneHostRst, opened, List.cons_append, List.nil_append,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, reduceCtorEq,
      Entry.received.injEq] at h
  · obtain ⟨rfl, rfl⟩ := h; decide +kernel
  · obtain ⟨rfl, rfl⟩ := h; decide +kernel

/-- RFC 5961 §3.2 step 3 ("TCP MUST send an acknowledgment (challenge
ACK)"): a host with no host-wide limit gives no host flag to withhold under;
the weaker direction stays closed. -/
theorem coldaudit_row7_host_flag_without_host_limit_rejected :
    ¬ ChallengeThrottleOk cfg5961 (ecfgLimit 1) ag (loneHostRst true) := by
  intro h
  have := (h 3 _ _ rfl).1 rfl
  revert this
  decide +kernel

/-- Without the host flag, the connection's own count governs as before: no
challenge ACK of this connection in the interval, so withholding is
rejected. -/
theorem rfc5961_7_connection_count_still_governs :
    ¬ ChallengeThrottleOk hostCfg (ecfgLimit 1) ag (loneHostRst false) := by
  intro h
  have := (h 3 _ _ rfl).2 rfl
  revert this
  decide +kernel

end Throttle

/-! ## An immediate retransmission in response to a Packet Too Big -/

namespace Ptb

/-- A 100-octet segment (120 octets on the wire). -/
def big : Tx := { mkTx 12 1001 5001 fAck (data := List.replicate 100 1) with bytes := List.replicate 120 0 }
/-- Its first 60 octets again (80 octets on the wire). -/
def small (t : Nat) : Tx :=
  { mkTx t 1001 5001 fAck (data := List.replicate 60 1) with bytes := List.replicate 80 0 }

def ptbBase : List (Entry Unit) :=
  [.sent openSyn sMore, .received peerSynAck rMore, .sent synAckAck sMore, .sent big sMore]

/-- A Packet Too Big for this connection: the path now carries 80 octets. -/
def ptbAt (t : Nat) : Entry Unit := .wire (.pathMtuReduced t 80)

/-- The retransmission at once, in the response to the notification. -/
def onPtb : List (Entry Unit) := ptbBase ++ [ptbAt 13, .sent (small 13) sMore]

/-- RFC 1191 §6.4 ("the retransmission could be done in
immediate response to a notification that the Path MTU has changed, but
only for the specific connection specified by the Datagram Too Big
message"): the 100-octet segment's data resent at once in a segment that
fits the new path is accepted, long before one RTO. -/
theorem coldaudit_row8_ptb_immediate_retransmit_accepted :
    RetransmitTimingOk rtoStd agreed onPtb := by
  have hpre : prefixes onPtb =
      [([], .sent openSyn sMore),
       (onPtb.take 1, .received peerSynAck rMore),
       (onPtb.take 2, .sent synAckAck sMore),
       (onPtb.take 3, .sent big sMore),
       (onPtb.take 4, ptbAt 13),
       (onPtb.take 5, .sent (small 13) sMore)] := rfl
  unfold RetransmitTimingOk
  rw [hpre]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨?_, trivial, ?_, ?_, trivial, ?_⟩
  · intro _ y hy; rw [retransmits_none _ _ _ (by decide +kernel) y] at hy; cases hy
  · intro _ y hy; rw [retransmits_none _ _ _ (by decide +kernel) y] at hy; cases hy
  · intro _ y hy; rw [retransmits_none _ _ _ (by decide +kernel) y] at hy; cases hy
  · intro _ y hy
    obtain ⟨_, hocc, _⟩ := (retransmits_eq_true_iff _ _ _ _).mp hy
    have hsz := forall_occupies (small 13).seg
      (fun y => (lastTxOf agreed (onPtb.take 5) y).map
        (fun s => s.bytes.length + s.loc.ipOptionSize) = some 120)
      (by decide +kernel) y hocc
    obtain ⟨s, hs, hlen⟩ := Option.map_eq_some_iff.1 hsz
    exact Or.inr (Or.inr (Or.inl ⟨4, 13, 80, rfl, by decide +kernel, s, hs, by omega⟩))

/-- RFC 1191 §6.4: "One MUST not retransmit in response to every Datagram
Too Big message ... the TCP layer must be able to recognize when a Datagram
Too Big notification actually decreases the PMTU that it has already used
to send a datagram on the given connection". A second notification of the
same size, after the data already went out at that size, allows no second
immediate retransmission. -/
theorem rfc1191_6_4_repeat_ptb_retransmit_rejected :
    ¬ RetransmitTimingOk rtoStd agreed (onPtb ++ [ptbAt 14, .sent (small 14) sMore]) := by
  intro h
  have := h (onPtb ++ [ptbAt 14], .sent (small 14) sMore) (by
    show _ ∈ prefixes ((onPtb ++ [ptbAt 14]) ++ [.sent (small 14) sMore])
    exact mem_prefixes_last _ _)
  rcases this (by decide +kernel) 1001 (by decide +kernel) with
    ⟨hep, _⟩ | ⟨t0, r0, hls, hle, _⟩ | ⟨j, t, n, hj, _, s, hs, hlt⟩ | ⟨hsa, _⟩ | ⟨hsr, _⟩ | ⟨gk, gt, _, hgk, _⟩
  · exact absurd hep (by decide +kernel)
  · have hls' : lastSend rtoStd agreed (onPtb ++ [ptbAt 14]) 1001 = some (13, 1000) := by
      decide +kernel
    rw [hls'] at hls
    cases hls
    revert hle
    decide +kernel
  · have hsz : (lastTxOf agreed (onPtb ++ [ptbAt 14]) 1001).map
        (fun s => s.bytes.length + s.loc.ipOptionSize) = some 80 := by decide +kernel
    rw [hs] at hsz
    simp only [Option.map_some, Option.some.injEq] at hsz
    have hjlt : j < 7 := (List.getElem?_eq_some_iff.1 hj).1
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only [onPtb, ptbBase, ptbAt] at hj)
    all_goals first | (cases hj; omega) | cases hj
  · exact absurd hsa (by decide +kernel)
  · exact absurd hsr (by decide +kernel)
  · exact absurd hgk (getElem?_ne_timerExpired (by decide +kernel) _ _)

/-- An arrival between the notification and the resend takes it
outside the immediate response described in RFC 1191 §6.4. RFC 6298 §5
applies, so the resend before one RTO is rejected. -/
theorem rfc6298_5_late_ptb_retransmit_rejected :
    ¬ RetransmitTimingOk rtoStd agreed
      (ptbBase ++ [ptbAt 13, .received (mkRx 14 5001 1001 fAck 5001) rMore, .sent (small 15) sMore]) := by
  intro h
  have := h (ptbBase ++ [ptbAt 13, .received (mkRx 14 5001 1001 fAck 5001) rMore], .sent (small 15) sMore)
    (by
      show _ ∈ prefixes ((ptbBase ++ [ptbAt 13, .received (mkRx 14 5001 1001 fAck 5001) rMore]) ++
        [.sent (small 15) sMore])
      exact mem_prefixes_last _ _)
  rcases this (by decide +kernel) 1001 (by decide +kernel) with
    ⟨hep, _⟩ | ⟨t0, r0, hls, hle, _⟩ | ⟨j, t, n, hj, hresp, _⟩ | ⟨hsa, _⟩ | ⟨hsr, _⟩ | ⟨gk, gt, _, hgk, _⟩
  · exact absurd hep (by decide +kernel)
  · have hls' : lastSend rtoStd agreed
        (ptbBase ++ [ptbAt 13, .received (mkRx 14 5001 1001 fAck 5001) rMore]) 1001 =
          some (12, 1000) := by decide +kernel
    rw [hls'] at hls
    cases hls
    revert hle
    decide +kernel
  · have hjlt : j < 6 := (List.getElem?_eq_some_iff.1 hj).1
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only [ptbBase, ptbAt] at hj)
    all_goals first | (cases hj; revert hresp; decide +kernel) | cases hj
  · exact absurd hsa (by decide +kernel)
  · exact absurd hsr (by decide +kernel)
  · exact absurd hgk (getElem?_ne_timerExpired (by decide +kernel) _ _)

/-- A second 100-octet segment right after `big` (120 octets on the wire). -/
def big2 (t : Nat) : Tx :=
  { mkTx t 1101 5001 fAck (data := List.replicate 100 2) with bytes := List.replicate 120 0 }
/-- The remaining 40 octets of `big` after `small` (60 octets on the wire). -/
def smallTail (t : Nat) : Tx :=
  { mkTx t 1061 5001 fAck (data := List.replicate 40 1) with bytes := List.replicate 60 0 }
/-- The first 60 octets of `big2` (80 octets on the wire). -/
def small2 (t : Nat) : Tx :=
  { mkTx t 1101 5001 fAck (data := List.replicate 60 2) with bytes := List.replicate 80 0 }
/-- An ignored ICMP Fragmentation Needed notice for `big2`. -/
def ignoredIcmp (t : Nat) : Entry Unit := .icmp t (mkIcmp false 3 4 (some 1101))

/-- Multi-packet delayed path-MTU retry across an intervening partial ACK,
window update, and ignored ICMP notice. -/
def delayedPtbMulti : List (Entry Unit) :=
  ptbBase ++ [
    .sent (big2 12) sMore,
    ptbAt 13,
    .sent (small 13) sMore,
    .received (mkRx 14 5001 1061 fAck 1000) rMore,
    .received (mkRx 14 5001 1061 fAck 5000) rMore,
    ignoredIcmp 14,
    .sent (smallTail 15) sMore,
    .sent (small2 15) sMore
  ]

/-- With `delayedPathMtuRetry := true`, retransmitting the remaining oversized
packets after an intervening partial ACK, window update, and ignored ICMP
notice satisfies `RetransmitTimingOkFor` (RFC 1191 §6.4). -/
theorem delayed_pmtu_retry_across_inputs_accepted :
    RetransmitTimingOkFor rtoStd agreed delayedPtbMulti true := by
  have hpre : prefixes delayedPtbMulti =
      [([], .sent openSyn sMore),
       (delayedPtbMulti.take 1, .received peerSynAck rMore),
       (delayedPtbMulti.take 2, .sent synAckAck sMore),
       (delayedPtbMulti.take 3, .sent big sMore),
       (delayedPtbMulti.take 4, .sent (big2 12) sMore),
       (delayedPtbMulti.take 5, ptbAt 13),
       (delayedPtbMulti.take 6, .sent (small 13) sMore),
       (delayedPtbMulti.take 7, .received (mkRx 14 5001 1061 fAck 1000) rMore),
       (delayedPtbMulti.take 8, .received (mkRx 14 5001 1061 fAck 5000) rMore),
       (delayedPtbMulti.take 9, ignoredIcmp 14),
       (delayedPtbMulti.take 10, .sent (smallTail 15) sMore),
       (delayedPtbMulti.take 11, .sent (small2 15) sMore)] := rfl
  unfold RetransmitTimingOkFor
  rw [hpre]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨?_, trivial, ?_, ?_, ?_, trivial, ?_, trivial, trivial, trivial, ?_, ?_⟩
  · intro _ y hy; rw [retransmits_none _ _ _ (by decide +kernel) y] at hy; cases hy
  · intro _ y hy; rw [retransmits_none _ _ _ (by decide +kernel) y] at hy; cases hy
  · intro _ y hy; rw [retransmits_none _ _ _ (by decide +kernel) y] at hy; cases hy
  · intro _ y hy
    obtain ⟨_, hocc, outstandingNow⟩ := (retransmits_eq_true_iff _ _ _ _).mp hy
    have hno := forall_occupies (big2 12).seg
      (fun y => outstanding (sndState agreed (proj (delayedPtbMulti.take 4))) y = false)
      (by decide +kernel) y hocc
    rw [hno] at outstandingNow
    cases outstandingNow
  · intro _ y hy
    obtain ⟨_, hocc, _⟩ := (retransmits_eq_true_iff _ _ _ _).mp hy
    have hout := forall_occupies (small 13).seg
      (fun y => outstanding (sndState agreed (proj (delayedPtbMulti.take 5))) y = true)
      (by decide +kernel) y hocc
    have hsz := forall_occupies (small 13).seg
      (fun y => (lastTxOf agreed (delayedPtbMulti.take 5) y).map
        (fun s => s.bytes.length + s.loc.ipOptionSize) = some 120)
      (by decide +kernel) y hocc
    obtain ⟨s, hs, hlen⟩ := Option.map_eq_some_iff.1 hsz
    refine Or.inr (Or.inr (Or.inl ⟨5, 13, 80, rfl,
      ⟨hout, s, hs, by omega⟩, Or.inl (by decide +kernel), ?_⟩))
    intro k _ _ hlo hhi
    have prefixLength : (delayedPtbMulti.take 6).length = 6 := rfl
    omega
  · intro _ y hy
    obtain ⟨_, hocc, _⟩ := (retransmits_eq_true_iff _ _ _ _).mp hy
    have hout := forall_occupies (smallTail 15).seg
      (fun y => outstanding (sndState agreed (proj ((delayedPtbMulti.take 10).take 5))) y = true)
      (by decide +kernel) y hocc
    have hsz := forall_occupies (smallTail 15).seg
      (fun y => (lastTxOf agreed ((delayedPtbMulti.take 10).take 5) y).map
        (fun s => s.bytes.length + s.loc.ipOptionSize) = some 120)
      (by decide +kernel) y hocc
    obtain ⟨s, hs, hlen⟩ := Option.map_eq_some_iff.1 hsz
    have hno6 := forall_occupies (smallTail 15).seg
      (fun y => occupies (small 13).seg y = false)
      (by decide +kernel) y hocc
    have hlen10 : (delayedPtbMulti.take 10).length = 10 := rfl
    refine Or.inr (Or.inr (Or.inl ⟨5, 13, 80, rfl, ⟨hout, s, hs, by omega⟩, Or.inr ⟨by omega, ?_⟩, ?_⟩))
    · intro k t' n' hlo hhi hk
      rcases (show k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 by omega) with rfl | rfl | rfl | rfl <;>
        (dsimp only [delayedPtbMulti, ptbBase, ptbAt, ignoredIcmp] at hk; cases hk)
    · intro k z m hlo hhi hk _
      rcases (show k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 by omega) with rfl | rfl | rfl | rfl <;>
        (dsimp only [delayedPtbMulti, ptbBase, ptbAt, ignoredIcmp] at hk)
      · cases hk; exact hno6
      · cases hk
      · cases hk
      · cases hk
  · intro _ y hy
    obtain ⟨_, hocc, _⟩ := (retransmits_eq_true_iff _ _ _ _).mp hy
    have hout := forall_occupies (small2 15).seg
      (fun y => outstanding (sndState agreed (proj ((delayedPtbMulti.take 11).take 5))) y = true)
      (by decide +kernel) y hocc
    have hsz := forall_occupies (small2 15).seg
      (fun y => (lastTxOf agreed ((delayedPtbMulti.take 11).take 5) y).map
        (fun s => s.bytes.length + s.loc.ipOptionSize) = some 120)
      (by decide +kernel) y hocc
    obtain ⟨s, hs, hlen⟩ := Option.map_eq_some_iff.1 hsz
    have hno6 := forall_occupies (small2 15).seg
      (fun y => occupies (small 13).seg y = false)
      (by decide +kernel) y hocc
    have hno10 := forall_occupies (small2 15).seg
      (fun y => occupies (smallTail 15).seg y = false)
      (by decide +kernel) y hocc
    have hlen11 : (delayedPtbMulti.take 11).length = 11 := rfl
    refine Or.inr (Or.inr (Or.inl ⟨5, 13, 80, rfl, ⟨hout, s, hs, by omega⟩, Or.inr ⟨by omega, ?_⟩, ?_⟩))
    · intro k t' n' hlo hhi hk
      rcases (show k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 by omega) with
        rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only [delayedPtbMulti, ptbBase, ptbAt, ignoredIcmp] at hk; cases hk)
    · intro k z m hlo hhi hk _
      rcases (show k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 by omega) with
        rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only [delayedPtbMulti, ptbBase, ptbAt, ignoredIcmp] at hk)
      · cases hk; exact hno6
      · cases hk
      · cases hk
      · cases hk
      · cases hk; exact hno10

/-- The standalone/default profile (`delayedPathMtuRetry := false`) rejects
the delayed multi-packet retry after intervening inputs. -/
theorem delayed_pmtu_retry_rejected_by_default_profile :
    ¬ RetransmitTimingOkFor rtoStd agreed delayedPtbMulti false := by
  intro h
  have hpre : prefixes delayedPtbMulti =
      [([], .sent openSyn sMore),
       (delayedPtbMulti.take 1, .received peerSynAck rMore),
       (delayedPtbMulti.take 2, .sent synAckAck sMore),
       (delayedPtbMulti.take 3, .sent big sMore),
       (delayedPtbMulti.take 4, .sent (big2 12) sMore),
       (delayedPtbMulti.take 5, ptbAt 13),
       (delayedPtbMulti.take 6, .sent (small 13) sMore),
       (delayedPtbMulti.take 7, .received (mkRx 14 5001 1061 fAck 1000) rMore),
       (delayedPtbMulti.take 8, .received (mkRx 14 5001 1061 fAck 5000) rMore),
       (delayedPtbMulti.take 9, ignoredIcmp 14),
       (delayedPtbMulti.take 10, .sent (smallTail 15) sMore),
       (delayedPtbMulti.take 11, .sent (small2 15) sMore)] := rfl
  have := h (delayedPtbMulti.take 10, .sent (smallTail 15) sMore) (by rw [hpre]; simp)
  rcases this (by decide +kernel) 1061 (by decide +kernel) with
    ⟨hep, _⟩ | ⟨t0, r0, hls, hle, _⟩ | ⟨j, t, n, hj, hresp, _⟩ | ⟨hsa, _⟩ | ⟨hsr, _⟩ | ⟨gk, gt, _, hgk, _⟩
  · exact absurd hep (by decide +kernel)
  · have hls' : lastSend rtoStd agreed (delayedPtbMulti.take 10) 1061 = some (12, 1000) := by
      decide +kernel
    rw [hls'] at hls; cases hls; revert hle; decide +kernel
  · have hjlt : j < 10 := (List.getElem?_eq_some_iff.1 hj).1
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [delayedPtbMulti, ptbBase, ptbAt, ignoredIcmp] at hj)
    all_goals first | (cases hj; revert hresp; decide +kernel) | cases hj
  · exact absurd hsa (by decide +kernel)
  · exact absurd hsr (by decide +kernel)
  · exact absurd hgk (getElem?_ne_timerExpired (by decide +kernel) _ _)

/-- Even with `delayedPathMtuRetry := true`, an intervening `.pathMtuConfirmed`
closes the earlier reduction cut. -/
theorem delayed_pmtu_retry_after_confirmation_rejected :
    ¬ RetransmitTimingOkFor rtoStd agreed
      (ptbBase ++ [ptbAt 13, .wire (.pathMtuConfirmed 14 1480), .sent (small 15) sMore]) true := by
  intro h
  have := h (ptbBase ++ [ptbAt 13, .wire (.pathMtuConfirmed 14 1480)], .sent (small 15) sMore) (by
    show _ ∈ prefixes ((ptbBase ++ [ptbAt 13, .wire (.pathMtuConfirmed 14 1480)]) ++ [.sent (small 15) sMore])
    exact mem_prefixes_last _ _)
  rcases this (by decide +kernel) 1001 (by decide +kernel) with
    ⟨hep, _⟩ | ⟨t0, r0, hls, hle, _⟩ | ⟨j, t, n, hj, hbranch⟩ | ⟨hsa, _⟩ | ⟨hsr, _⟩ | ⟨gk, gt, _, hgk, _⟩
  · exact absurd hep (by decide +kernel)
  · have hls' : lastSend rtoStd agreed (ptbBase ++ [ptbAt 13, .wire (.pathMtuConfirmed 14 1480)]) 1001 =
        some (12, 1000) := by decide +kernel
    rw [hls'] at hls; cases hls; revert hle; decide +kernel
  · have hjlt : j < 6 := (List.getElem?_eq_some_iff.1 hj).1
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only [ptbBase, ptbAt] at hj)
    all_goals try cases hj
    obtain ⟨_, timing, _⟩ := hbranch
    rcases timing with hresp | ⟨_, hnoc⟩
    · revert hresp; decide +kernel
    · exact hnoc 5 14 1480 (by omega) (by decide +kernel) rfl
  · exact absurd hsa (by decide +kernel)
  · exact absurd hsr (by decide +kernel)
  · exact absurd hgk (getElem?_ne_timerExpired (by decide +kernel) _ _)

/-- A position already repaired after the cut cannot use it again, even
while still in the immediate response to the same reduction. -/
theorem delayed_pmtu_retry_already_repaired_rejected :
    inResponse onPtb 4 6 = true ∧
    ¬ RetransmitTimingOkFor rtoStd agreed (onPtb ++ [.sent (small 15) sMore]) true := by
  refine ⟨by decide +kernel, ?_⟩
  intro h
  have timing := h (onPtb, .sent (small 15) sMore) (mem_prefixes_last _ _)
  rcases timing (by decide +kernel) 1001 (by decide +kernel) with
    ⟨hep, _⟩ | ⟨t0, r0, hls, hle, _⟩ | ⟨j, t, n, hj, _, _, noRepair⟩ | ⟨hsa, _⟩ | ⟨hsr, _⟩ | ⟨gk, gt, _, hgk, _⟩
  · exact absurd hep (by decide +kernel)
  · have sentAt : lastSend rtoStd agreed onPtb 1001 = some (13, 1000) := by decide +kernel
    rw [sentAt] at hls; cases hls; revert hle; decide +kernel
  · have hjlt : j < 6 := (List.getElem?_eq_some_iff.1 hj).1
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only [onPtb, ptbBase, ptbAt] at hj)
    all_goals try cases hj
    have hocc := noRepair 5 (small 13) sMore (by omega) (by decide +kernel) rfl (by decide +kernel)
    revert hocc; decide +kernel
  · exact absurd hsa (by decide +kernel)
  · exact absurd hsr (by decide +kernel)
  · exact absurd hgk (getElem?_ne_timerExpired (by decide +kernel) _ _)

/-- Even with `delayedPathMtuRetry := true`, data first sent after a cut cannot
use that earlier cut to justify a retransmission before one RTO. -/
theorem delayed_pmtu_retry_data_sent_after_cut_rejected :
    ¬ RetransmitTimingOkFor rtoStd agreed
      (ptbBase ++ [ptbAt 13, .sent (big2 13) sMore, ignoredIcmp 14, .sent (small2 15) sMore]) true := by
  intro h
  have := h (ptbBase ++ [ptbAt 13, .sent (big2 13) sMore, ignoredIcmp 14], .sent (small2 15) sMore) (by
    show _ ∈ prefixes ((ptbBase ++ [ptbAt 13, .sent (big2 13) sMore, ignoredIcmp 14]) ++ [.sent (small2 15) sMore])
    exact mem_prefixes_last _ _)
  rcases this (by decide +kernel) 1101 (by decide +kernel) with
    ⟨hep, _⟩ | ⟨t0, r0, hls, hle, _⟩ | ⟨j, t, n, hj, hbranch⟩ | ⟨hsa, _⟩ | ⟨hsr, _⟩ | ⟨gk, gt, _, hgk, _⟩
  · exact absurd hep (by decide +kernel)
  · have hls' : lastSend rtoStd agreed (ptbBase ++ [ptbAt 13, .sent (big2 13) sMore, ignoredIcmp 14]) 1101 =
        some (13, 1000) := by decide +kernel
    rw [hls'] at hls; cases hls; revert hle; decide +kernel
  · have hjlt : j < 7 := (List.getElem?_eq_some_iff.1 hj).1
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only [ptbBase, ptbAt, ignoredIcmp] at hj)
    all_goals try cases hj
    obtain ⟨cut, _⟩ := hbranch
    have hout := cut.outstandingAtCut
    revert hout; decide +kernel
  · exact absurd hsa (by decide +kernel)
  · exact absurd hsr (by decide +kernel)
  · exact absurd hgk (getElem?_ne_timerExpired (by decide +kernel) _ _)

/-- An immediate response cannot use a reduction cut for a position first
sent after that cut. -/
theorem immediate_pmtu_retry_data_sent_after_cut_rejected :
    inResponse (ptbBase ++ [ptbAt 13, .sent (big2 13) sMore]) 4 6 = true ∧
    ¬ RetransmitTimingOkFor rtoStd agreed
      (ptbBase ++ [ptbAt 13, .sent (big2 13) sMore, .sent (small2 15) sMore]) true := by
  refine ⟨by decide +kernel, ?_⟩
  intro h
  let beforeRetry := ptbBase ++ [ptbAt 13, .sent (big2 13) sMore]
  have timing := h (beforeRetry, .sent (small2 15) sMore) (by
    show _ ∈ prefixes (beforeRetry ++ [.sent (small2 15) sMore])
    exact mem_prefixes_last _ _)
  rcases timing (by decide +kernel) 1101 (by decide +kernel) with
    ⟨hep, _⟩ | ⟨t0, r0, hls, hle, _⟩ | ⟨j, t, n, hj, cut, _⟩ | ⟨hsa, _⟩ | ⟨hsr, _⟩ | ⟨gk, gt, _, hgk, _⟩
  · exact absurd hep (by decide +kernel)
  · have sentAt : lastSend rtoStd agreed beforeRetry 1101 = some (13, 1000) := by
      decide +kernel
    rw [sentAt] at hls; cases hls; revert hle; decide +kernel
  · have hjlt : j < 6 := (List.getElem?_eq_some_iff.1 hj).1
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only [beforeRetry, ptbBase, ptbAt] at hj)
    all_goals try cases hj
    have hout := cut.outstandingAtCut
    revert hout; decide +kernel
  · exact absurd hsa (by decide +kernel)
  · exact absurd hsr (by decide +kernel)
  · exact absurd hgk (getElem?_ne_timerExpired (by decide +kernel) _ _)

end Ptb

/-! ## SHLD-5 reads the receive MSS the stack chose -/

namespace MssOffered

open TcpSweepWitnesses

def synNoMss : Tx := tx (seg 1000 0 fSyn)

/-- RFC 9293 §3.7.1 ("TCP implementations SHOULD send an
MSS Option in every SYN segment when its receive MSS differs from the
default 536 for IPv4"): MMS_R 1480, but the stack chose a receive MSS of
536, so a SYN with no MSS option is accepted (the old rule read MMS_R - 20
and rejected it). -/
theorem coldaudit_row10_default_receive_mss_accepted :
    MssOfferedOk .v4 { exWireConfig with mmsR := 1480, rcvMss := some 536 } synNoMss := by
  intro _ h
  exact absurd rfl h

/-- RFC 9293 §3.7.1 (SHLD-5): a stack whose receive MSS is 1460 (here the
MMS_R - 20 it chose by default) omits the option: rejected. -/
theorem rfc9293_3_7_1_receive_mss_1460_needs_option :
    ¬ MssOfferedOk .v4 { exWireConfig with mmsR := 1480 } synNoMss := by
  intro h
  exact absurd (h rfl (by decide)) (by decide)

end MssOffered

/-! ## Clock-driven ISN and the override timeout

* RFC 9293 §3.4.1 MUST-8: "clock-driven selection of initial sequence
  numbers" binds the ISS of a fresh connection (`IsnClockDrivenOk`).
* RFC 9293 §3.8.6.2.1 MUST-38: the override timeout is 0.1 to 1.0 s
  (`EndpointConfig.Valid`). -/

namespace IsnClock

/-- An active OPEN at `opened` and its SYN; `exWireConfig` makes M(1) + F(conn) = 1000. -/
def freshSyn (opened : Nat) (iss : UInt32) : List (Entry Unit) :=
  [.user opened (.openActive none false none), .sent (mkTx opened iss 0 fSyn) sMore]

/-- RFC 9293 §3.4.1 (MUST-8): ISS = M(t) + F(conn) on a fresh
connection is accepted. -/
theorem rfc9293_3_4_1_isn_from_clock_accepted :
    IsnClockDrivenOk net exWireConfig agreed (freshSyn 1 1000) false := by
  refine .of_time 1000 ?_
  simp only [freshSyn, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨trivial, by decide +kernel⟩

/-- RFC 9293 §3.4.1 (MUST-8): the number of 1 ms on a connection opened at 10 s, which the clock had before the OPEN, is rejected. -/
theorem rfc9293_3_4_1_isn_before_open_rejected :
    ¬ IsnClockDrivenOk net exWireConfig agreed (freshSyn 10000 1000) false := fun h =>
  absurd ((h rfl ((freshSyn 10000 1000).take 1, .sent (mkTx 10000 1000 0 fSyn) sMore) (by simp [freshSyn, prefixes, prefixesAux])).near
    (fun _ => rfl) (by decide +kernel) (by decide +kernel)) (by decide +kernel)

/-- RFC 9293 §3.4.1 (MUST-8): a fresh connection whose SYN
carries ISS 0, not the clock's value, is rejected. -/
theorem rfc9293_3_4_1_isn_zero_rejected :
    ¬ IsnClockDrivenOk net exWireConfig agreed (freshSyn 1 0) false := by
  intro h
  have shown := h rfl ((freshSyn 1 0).take 1, .sent (mkTx 1 0 0 fSyn) sMore) (by
    simp [freshSyn, prefixes, prefixesAux])
  exact absurd (shown.near (fun _ => rfl) (by decide +kernel) (by decide +kernel)) (by decide +kernel)

/-- A deferred first SYN retains the clock used at selection. The send
clock alone cannot justify its sequence number, and selection cannot follow
transmission. -/
theorem deferred_syn_uses_recorded_selection_clock :
    let deferred := { exWireSend with t := 5000, isnChosenAt := some (1000 * exWireSend.t) }
    IsnFormulaOk exNet exWireConfig exWireAgreed [] deferred ∧
    ¬ IsnFormulaOk exNet exWireConfig exWireAgreed [] { deferred with isnChosenAt := none } ∧
    ¬ IsnFormulaOk exNet exWireConfig exWireAgreed [] { deferred with t := 0 } := by
  dsimp only
  unfold IsnFormulaOk
  decide +kernel

/-- RFC 9293 §3.6.1 (MAY-2): a connection reopened from TIME-WAIT keeps the
MAY-2 rule, an ISS larger than the old connection's (`ReopenIsnOk`), and is
not held to the clock. -/
theorem rfc9293_3_6_1_reopen_larger_isn_accepted :
    IsnClockDrivenOk net exWireConfig agreed (freshSyn 1 5000) true ∧
    ReopenIsnOk agreed [.sent openSyn, .received peerSynAck, .sent synAckAck] 5000 := by
  exact ⟨fun h => (by cases h), by unfold ReopenIsnOk; decide +kernel⟩

end IsnClock

namespace Override

/-- RFC 9293 §3.8.6.2.1 (MUST-38): "The override timeout should
be in the range 0.1 - 1.0 seconds"; a configuration with 0 ms, which makes
rule (4) always hold, is not valid. -/
theorem rfc9293_3_8_6_2_1_override_zero_invalid : ¬ ({ ecfg with overrideMs := 0 }).Valid := by
  intro h
  unfold EndpointConfig.Valid at h
  simp at h

/-- The 200 ms override of the shared fixtures is in the range. -/
theorem rfc9293_3_8_6_2_1_override_200_in_range :
    100 ≤ ecfg.overrideMs ∧ ecfg.overrideMs ≤ 1000 := by decide

end Override

end TcpProtoSpec.TcpSpecFinalWitnesses
