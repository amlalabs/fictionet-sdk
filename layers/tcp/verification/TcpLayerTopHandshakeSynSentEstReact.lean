import TcpLayerTopHandshakeSynSentEstArrive
import TcpLayerTopHandshakeSynSentEstArriveRecords
import TcpLayerTopRowsInvPlus
import TcpLayerTopDataGeneralGoReactInputs
import TcpLayerTopDataGeneralGoAckObs
import TcpLayerTopDataGeneralGoAckSeq
import TcpLayerTopTimersRtoSpecs
import TcpLayerTopHandshakeSynSentAgreedRttRules

/-! # SYN-SENT `<SYN,ACK>` to ESTABLISHED: the SYN-SENT row facts from the row records

`synSentFacts_of_records`: the `SynSentFacts` and `RowSackCong` that
`TcpLayerTopHandshakeSynSentEstArrive.SynSentFactsOk` names, for a SYN-SENT
row, from its row records against its record's last log
(`TcpLayerTopRowsInvPlus.RowRecords`): the `SynSentFresh` clause of the row
reads (what OPEN zeroes and SYN-SENT never sets, the FIN marker off and no
data octets sent), the loss-recovery facts with the RTT estimator's
containment (`rto_est_sync`, RFC 6298 section 2), and the SACK scoreboard.
`synSentFacts_of_rowsInvPlus` reads the records off `RowsInvPlus`.

`synAck_smss_le_cap`: the SMSS cap input of `SynAckReactOk`. The native
SMSS after the `<SYN,ACK>` is its effective send MSS (`send_mss_for`,
RFC 9293 section 3.7.1: SendMSS from the `<SYN,ACK>`'s MSS option, this end's
MSS and the learned path, less the Timestamps option when it is agreed), and
the spec's cap after the arrival reads the same SendMSS (the `<SYN,ACK>` is
the peer's SYN), the path limit the row's path facts tie to the learned path
(`RowPathCong.path_sync`), the Timestamps option only when agreed, and no
source route (RFC 5681 section 2).

`synAck_rtt_off`: the RTT inputs of `SynAckReactOk` when the `<SYN,ACK>`
does not agree Timestamps (`stampedBy c seg = false`, RFC 7323 section 3.2).
`syn_acked` then samples by Karn's algorithm (RFC 6298 section 3): when
Karn's marker is on, SEG.ACK reaches it and it was set no later than now,
the sample is the time since our SYN, sent once (`RowMatchesInc.karn_sync`,
`karn_sample_history`); otherwise there is no sample, and Karn's algorithm
rules one out (`RttSamplingPossible` fails): a marker that is off leaves a
later retransmission, loss or RTO expiry after every once-sent segment still
outstanding (`karn_sync`, with Timestamps off on the SYN-SENT row), and
neither an RTT sample nor a loss precedes the `<SYN,ACK>`.

`synAck_rtt_on`: the same when the `<SYN,ACK>` agrees Timestamps. The
decision carries the native sample (`synAckSample`: TSval(now) less the TSecr,
when that age is below 2^31, RFC 7323 section 4.1), the native estimator
observes it (`synAck_sample_on`), and the log's RTT entry is the decision's
own sample. With no sample the TSecr is 2^31 or more before the clock, so an
echo of a TSval sent less than 2^31 ms before (`synAck_echo`: the TSval of a
segment this end sent is its clock at the send plus the row's offset, read
through `ack_timestamp_elapsed`) is ruled out and none is owed. `synAck_rtt`
takes both branches.

<<<<<<< HEAD
`synAck_bare_react` (and `synAckReactOk`, the named `SynAckReactOk`): the
reactions of a `<SYN,ACK>`, bare or with text, with the SYN-SENT row facts
read off the row records (`RowRecords`: Timestamps off from `SynSentFresh`,
the learned path from `RowPathCong`).
=======
`synAck_bare_react` (and `synAckReactOk`, the named `SynAckReactOk`) and
`arrive_synSent_synAck_bare_records`: the reactions of a `<SYN,ACK>`, bare or
with text, and the bare arrival, with the SYN-SENT row facts read off the row
records (`RowRecords`: Timestamps off from `SynSentFresh`, the learned path
from `RowPathCong`).
>>>>>>> 09d19984df
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynSentEstReact

open TcpLayerTopHandshakeSynSentEstArrive (SynSentFacts)

/-- The SYN-SENT row facts of a SYN-SENT row from its row records. -/
theorem synSentFacts_of_records {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : TcpLayerTopRowsInvPlus.RowRecords lwE row inc) (state : row.state = .SynSent) :
    SynSentFacts row inc ∧ TcpLayerTopRowSack.RowSackCong lwE row inc := by
  obtain ⟨recovery, reads, _, sack⟩ := h
  have four : HasFourTuple row.state := by rw [state]; trivial
  have fresh := reads.syn_sent state
  refine ⟨?_, sack⟩
  exact
    { ack_far := fresh.ack_far
      unacked_zero := fresh.unacked_zero
      urgent_clear := fresh.urgent_clear
      no_owed := fresh.no_owed
      ts_bytes_small := fresh.ts_bytes_small
      ts_bytes_at_le := fresh.ts_bytes_at_le
      prev_loss_zero := fresh.prev_loss_zero
      ece_clear := fresh.ece_clear
      hold_clear := fresh.hold_clear
      early_far := fresh.early_far
      recovery := recovery
      contains := recovery.rto_est_sync four
      bytes_zero := fresh.bytes_zero
      stamps_off := fresh.stamps_off }

/-- The same, for a live SYN-SENT row of a `RowsInvPlus` host, against its
record's last log. -/
theorem synSentFacts_of_rowsInvPlus {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (H : TcpLayerTopRowsInvPlus.RowsInvPlus mem laws config key s cs l)
    {at_ : Usize} {row : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    (slot : SlotSome mem s at_ row) (state : row.state = .SynSent)
    (list : cs (slotRecordId at_ row) = init ++ [inc]) :
    SynSentFacts row inc ∧ TcpLayerTopRowSack.RowSackCong (runsLaw laws) row inc :=
  synSentFacts_of_records ((H.2 at_ row slot).last inc (by rw [list]; simp)) state

/-- `SynSentFactsOk` holds: the named row facts at the witness are its row
records' (`synSentFacts_of_rowsInvPlus`). -/
theorem synSentFactsOk_of_records : TcpLayerTopHandshakeSynSentEstArrive.SynSentFactsOk :=
  fun _ _ _ records slot state _ list _ =>
    have rr := (records _ _ slot).last _ (by rw [list]; simp)
    let supplied := synSentFacts_of_records rr state
    ⟨supplied.1, supplied.2, rr⟩

/-- The SMSS of the ESTABLISHED row a bare `<SYN,ACK>` leaves is within the
spec's cap after the arrival and its RTT entry (RFC 5681 section 2). -/
theorem synAck_smss_le_cap {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c after : conn.Conn Bf Rn} {inc : Inc Msg}
    (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    {a' : Agreed} {x : Rx} {m : RecvMore} {rtt : Option Nat}
    {mss : Option U16} {ws : Option U8} {sack : fictionet_proto_tcp.segment.Permitted}
    {seg : arrive.Seg} {shift : U8} {ack irs nxt ours smss : U64} {cg' : congestion.Congestion}
    {rtt' : fictionet_core.rtt.Tcp} {kact : Bool}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hst : c.state = .SynSent)
    (hp : TcpLayerTopRowPath.RowPathCong c inc)
    (hroute : returnRoutes (entries inc.log) = [] ∧ userRoute (entries inc.log) = none)
    (hnet : network inc.pair = some net)
    (hps : peerSyn inc.proto = none)
    (h : TcpLayerTopHandshakeSynSentEstFacts.SynAckRowFacts bR bM eR eM c mss ws sack seg shift ack
      irs nxt ours smss cg' rtt' kact after)
    (ha : a' = TcpLayerTopHandshakeSynSentEstFields.synAckSpecAgreed c mss ws shift seg)
    (hsyn : x.seg.isSyn = true) (hact : x.d.action = .process)
    (hrr : x.arrival.returnRoute = none) :
    after.congestion.mss.val ≤ smssCap (tcpLocalConfigOf rb key) net a'
      ((entries inc.log ++ [.received x m]) ++
        (match rtt with | none => [] | some r => [.rtt x.t r])) := by
  have four : HasFourTuple c.state := by rw [hst]; trivial
  have live : c.state ≠ .TimeWait := by rw [hst]; nofun
  -- the native SMSS
  have hmssA : after.incarnation.congestion.mss = smss := by
    obtain ⟨_, _, h3⟩ := TcpLayerTopHandshakeSynSentEstFields.opened_fields h.opened
    rw [h.congestion]
    cases c.incarnation.congestion.recovery <;> exact h3
  have hval := TcpLayerTier1.send_mss_for_val bR bM eR eM c mss seg.stamps.isSome smss h.send_mss
  -- the RTT entry keeps the cap
  have hcap_rtt : smssCap (tcpLocalConfigOf rb key) net a'
      ((entries inc.log ++ [.received x m]) ++
        (match rtt with | none => [] | some r => [.rtt x.t r])) =
      smssCap (tcpLocalConfigOf rb key) net a' (entries inc.log ++ [.received x m]) := by
    cases rtt with
    | none => rw [List.append_nil]
    | some r => exact TcpLayerTopDataGeneralGoReactInputs.smssCap_snoc_rtt _ _ _ _ _ _
  rw [hcap_rtt]
  -- the log after the arrival
  have hproj : proj (entries inc.log ++ [.received x m]) = inc.proto ++ [.received x] := by
    simp [proj, List.filterMap_append, Entry.event?]; rfl
  have hrxs : rxs (inc.proto ++ [.received x]) = rxs inc.proto ++ [x] := by
    simp [rxs, List.filterMap_append, Event.rx?]
  have hpeer : (peerSyn (inc.proto ++ [.received x])).isSome = true := by
    have hps' := hps
    unfold peerSyn at hps' ⊢
    rw [hrxs, List.find?_append, hps']
    simp [hsyn, hact]
  have hsend : sendMssNow net.version a' (inc.proto ++ [.received x]) = a'.sendMss := by
    unfold sendMssNow; simp [hpeer]
  have hpath : ∀ cfg, pathLimit cfg (inc.proto ++ [.received x]) = pathLimit cfg inc.proto := by
    intro cfg
    apply TcpLayerTopRowPath.pathLimit_append_quiet
    intro e he t n
    simp only [List.mem_singleton] at he
    subst he
    refine ⟨?_, ?_⟩ <;> intro h <;> cases h
  have hlast {α : Type} (f : UserCall → Option α) :
      lastCall (entries inc.log ++ [.received x m]) f = lastCall (entries inc.log) f := by
    simp [lastCall, List.reverse_append]
  have hroutes : returnRoutes (entries inc.log ++ [.received x m]) = [] := by
    have h0 := hroute.1
    unfold returnRoutes at h0 ⊢
    rw [List.filterMap_append, h0]
    simp [hrr]
  have hfloor : routeOptionFloor net (entries inc.log ++ [.received x m]) = 0 := by
    have hu : userRoute (entries inc.log ++ [.received x m]) = none := by
      unfold userRoute; rw [hlast]; exact hroute.2
    simp [routeOptionFloor, hu, hroutes]
  -- the Timestamps option counts in the cap only when agreed
  have hts : (if tsOkNow a' (inc.proto ++ [.received x]) then 12 else 0) ≤
      (if TcpLayerUser.connSynTimestampOffer c && seg.stamps.isSome
        then 12 else 0) := by
    by_cases ht : tsOkNow a' (inc.proto ++ [.received x]) = true
    · have hok : a'.tsOk = true := by
        unfold tsOkNow at ht
        simp only [Bool.and_eq_true] at ht
        exact ht.1.1.2
      rw [ha] at hok
      simp only [TcpLayerTopHandshakeSynSentEstFields.synAckSpecAgreed,
        TcpLayerTopHandshakeSynSentEstFacts.stampedBy] at hok
      rw [hok]
      split <;> simp
    · simp [ht]
  -- the path limit against the learned path
  have hpair := hm.pair_eq four
  have hver : net.version = TcpLayerTopRowPath.rowIpVersion c := by
    rw [← hpair] at hnet
    unfold TcpLayerTopRowPath.rowIpVersion
    unfold endsToPair at hnet
    cases hn : c.ends.network <;> simp only [hn, network, Option.some.injEq] at hnet <;>
      subst hnet <;> rfl
  have hsync := hp.path_sync four live rb key
  have hnil := TcpLayerTopRowPath.cfgPath_nil rb key (TcpLayerTopRowPath.rowIpVersion c)
  unfold TcpLayerTopRowPath.cfgPath at hsync hnil
  have hown : TcpLayerTier1.ownMss c.ends.network + 20 =
        pathLimit ((tcpLocalConfigOf rb key).pathVersion (TcpLayerTopRowPath.rowIpVersion c)) [] ∧
      20 < pathLimit ((tcpLocalConfigOf rb key).pathVersion (TcpLayerTopRowPath.rowIpVersion c)) [] := by
    rw [hnil]
    unfold TcpLayerTopRowPath.rowIpVersion
    cases c.ends.network
    · exact ⟨by simp only [TcpLayerTier1.ownMss, conn.MSS_V4]; rfl, show (20 : Nat) < 1480 by decide⟩
    · exact ⟨by simp only [TcpLayerTier1.ownMss, conn.MSS_V6]; rfl, show (20 : Nat) < 1240 by decide⟩
  have hval' : smss.val = min (min (TcpLayerTier1.peerSendMss c.ends.network mss)
      (TcpLayerTier1.ownMss c.ends.network)) c.send_cold.path_mss.val -
      (if TcpLayerUser.connSynTimestampOffer c && seg.stamps.isSome then 12 else 0) := hval
  have hmss' : after.congestion.mss.val = smss.val := by
    show after.incarnation.congestion.mss.val = smss.val
    rw [hmssA]
  rw [hmss', hval']
  unfold smssCap effSndMss
  rw [hproj, hsend, hpath, hfloor]
  rw [← hver] at hsync hown
  subst ha
  show _ ≤ min (TcpLayerTier1.peerSendMss c.ends.network mss + 20) _ - _ - 0
  unfold fixedHeaderLen at hsync ⊢
  generalize (if tsOkNow (TcpLayerTopHandshakeSynSentEstFields.synAckSpecAgreed c mss ws shift seg)
    (inc.proto ++ [.received x]) then 12 else 0) = ts at hts ⊢
  generalize (if TcpLayerUser.connSynTimestampOffer c && seg.stamps.isSome then 12 else 0) = o
    at hts ⊢
  generalize pathLimit ((tcpLocalConfigOf rb key).pathVersion net.version) inc.proto = L at hsync ⊢
  generalize pathLimit ((tcpLocalConfigOf rb key).pathVersion net.version) [] = L0 at hsync hown
  generalize TcpLayerTier1.ownMss c.ends.network = own at hown ⊢
  generalize TcpLayerTier1.peerSendMss c.ends.network mss = P
  generalize c.send_cold.path_mss.val = pm at hsync ⊢
  omega

section RttOff

open TcpLayerTopHandshakeSynSentAgreedBase (NoProc)
open TcpLayerTopHandshakeSynSentEstFacts (stampedBy)

variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c after : conn.Conn Bf Rn} {inc : Inc Msg}

/-- Karn's selection on the SYN-SENT row: the marker is on, SEG.ACK reaches it,
and it was set no later than now (`ackRttSample`'s Timestamps-off branch). -/
def KarnSelected (c : conn.Conn Bf Rn) (ack : U64) : Prop :=
  c.incarnation.karn.active = true ∧ c.incarnation.karn.seq.val ≤ ack.val ∧
    c.incarnation.karn.sent_at.val ≤ c.now.val

/-- The native estimator after a `<SYN,ACK>` that does not agree Timestamps:
the data-phase estimator observed with Karn's sample when Karn selects one
(RFC 6298 sections 2 and 3), unchanged otherwise. -/
theorem synAck_sample_off
    {mss : Option U16} {ws : Option U8} {sack : fictionet_proto_tcp.segment.Permitted}
    {seg : arrive.Seg} {shift : U8} {ack irs nxt ours smss : U64} {cg' : congestion.Congestion}
    {rtt' dataRtt : fictionet_core.rtt.Tcp} {kact : Bool}
    (h : TcpLayerTopHandshakeSynSentEstFacts.SynAckRowFacts bR bM eR eM c mss ws sack seg shift ack
      irs nxt ours smss cg' rtt' kact after)
    (hdata : fictionet_core.rtt.Tcp.begin_data c.incarnation.rtt = ok dataRtt)
    (valid : (RttProofs.config c.incarnation.rtt_config).Valid)
    (bounded : (RttProofs.tcp c.incarnation.rtt).Bounded)
    (hoff : stampedBy c seg = false) :
    (KarnSelected c ack →
      RttProofs.tcp after.incarnation.rtt = RttSpec.FiniteTcp.observe
        ⟨RttProofs.config c.incarnation.rtt_config, valid⟩ (RttProofs.tcp dataRtt)
        (RttProofs.sample
          { sent_at := c.incarnation.karn.sent_at, acknowledged_at := c.now,
            retransmitted := false, timestamp_disambiguated := false })) ∧
    (¬ KarnSelected c ack → after.incarnation.rtt = dataRtt) := by
  obtain ⟨pre, kact', run, preRtt, preCfg, preNow, preStamps, preSeq, preSent, preAct, -⟩ :=
    h.sample_run
  have preOff : pre.incarnation.agreed.stamps = .Off := by rw [preStamps, hoff]; rfl
  have preAct' : pre.incarnation.karn.active = c.incarnation.karn.active := by
    rw [preAct, hoff]; simp
  have preRtt' : pre.incarnation.rtt = dataRtt := preRtt dataRtt hdata
  have validP : (RttProofs.config pre.incarnation.rtt_config).Valid := by rw [preCfg]; exact valid
  have dataB : (RttProofs.tcp dataRtt).Bounded := by
    obtain ⟨rtt1, hbd1, hbdv⟩ :=
      TcpLayerAcceptable.ok_of_spec (RttProofs.tcp_begin_data_spec c.incarnation.rtt)
    rw [hbd1] at hdata
    obtain rfl := TcpLayerArrive.ok_inj hdata
    rw [hbdv]
    exact RttSpec.FiniteTcp.beginData_bounded (RttProofs.tcp c.incarnation.rtt) bounded
  have preB : (RttProofs.tcp pre.incarnation.rtt).Bounded := by rw [preRtt']; exact dataB
  obtain ⟨r2, k2, run2, -, -, -, obs⟩ :=
    TcpLayerTopCloseArriveAckSpec.sample_from_ack_observation_spec bR bM eR eM pre seg.stamps ack
      validP preB
  rw [run2] at run
  have hr2 : r2 = after.incarnation.rtt :=
    congrArg (fun r : conn.Conn Bf Rn => r.incarnation.rtt) (TcpLayerArrive.ok_inj run)
  obtain ⟨tv, htv, -⟩ := TcpLayerTopCloseSpec.tx_tsval_spec bR bM eR eM pre
  have o := obs tv htv
  unfold TcpLayerTopCloseArriveAckSpec.ackRttSample at o
  rw [preOff] at o
  dsimp only at o
  have hsel : KarnSelected c ack ↔ (pre.incarnation.karn.active = true ∧
      pre.incarnation.karn.seq.val ≤ ack.val ∧ pre.incarnation.karn.sent_at.val ≤ pre.now.val) := by
    unfold KarnSelected; rw [preAct', preSeq, preSent, preNow]
  have cfgEq : ∀ (S : RttSpec.FiniteTcp.State) (O : RttSpec.Tcp.Sample),
      RttSpec.FiniteTcp.observe ⟨RttProofs.config pre.incarnation.rtt_config, validP⟩ S O =
        RttSpec.FiniteTcp.observe ⟨RttProofs.config c.incarnation.rtt_config, valid⟩ S O := by
    intro S O
    have key : ∀ k (hk : k = c.incarnation.rtt_config) (v : (RttProofs.config k).Valid),
        RttSpec.FiniteTcp.observe ⟨RttProofs.config k, v⟩ S O =
          RttSpec.FiniteTcp.observe ⟨RttProofs.config c.incarnation.rtt_config, valid⟩ S O := by
      intro k hk v
      subst hk
      rfl
    exact key _ preCfg validP
  constructor
  · intro sel
    have selP := hsel.mp sel
    simp only [selP, and_self, ↓reduceIte] at o
    rw [preRtt', preSent, preNow] at o
    exact (congrArg RttProofs.tcp hr2.symm).trans (o.trans (cfgEq _ _))
  · intro sel
    have selP : ¬ (pre.incarnation.karn.active = true ∧ pre.incarnation.karn.seq.val ≤ ack.val ∧
        pre.incarnation.karn.sent_at.val ≤ pre.now.val) := fun hp => sel (hsel.mpr hp)
    simp only [selP, ↓reduceIte] at o
    exact hr2.symm.trans (o.trans preRtt')

/-- The send variables of the SYN-SENT log after a `<SYN,ACK>` that
acknowledges our SYN, under any agreement: SND.UNA is SEG.ACK. -/
theorem synAck_una_any (hm : RowMatchesInc lwB lwE l nm c inc) (hst : c.state = .SynSent)
    (sent : c.send.iss.val < c.send.max.val) (maxBound : c.send.max.val ≤ c.send.iss.val + 1)
    (una : c.send.una = c.send.iss) (noProc : NoProc inc.proto) {x : Rx} {ack : U64}
    (hact : x.d.action = .process) (hackf : x.seg.header.flags.ack = true)
    (hackw : x.seg.header.ack = UInt32.ofNat ack.val)
    (hackv : ack.val = c.send.iss.val + 1) (b : Agreed) :
    (sndState b (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val := by
  have hs := TcpLayerTopHandshakeSynSentEstFields.synSentSnd_of_match hm hst sent maxBound una
  rw [TcpLayerTopHandshakeSynSentEstLog.sndState_synAck (a := inc.agreed) (a' := b) noProc hact
    hackf (by rw [hs.iss, hs.una]) hs.synAcked (by rw [hs.nxt, hs.una])
    (by rw [hackw, hs.una, hackv, TcpLayerTopHandshakeSynSentEstFields.ofNat_succ])]
  dsimp only
  rw [hs.una, hackv, TcpLayerTopHandshakeSynSentEstFields.ofNat_succ]

/-- With Karn's sample selected, the log's Karn witness of it under the
`<SYN,ACK>`'s agreement: SEG.ACK acknowledges new data, and the sample is the
time since our SYN, sent once and now acknowledged (RFC 6298 section 3). -/
theorem synAck_karn_witness (hm : RowMatchesInc lwB lwE l nm c inc) (hst : c.state = .SynSent)
    (sent : c.send.iss.val < c.send.max.val) (maxBound : c.send.max.val ≤ c.send.iss.val + 1)
    (una : c.send.una = c.send.iss) (noProc : NoProc inc.proto) {a' : Agreed} {x : Rx} {ack : U64}
    (hact : x.d.action = .process) (hackf : x.seg.header.flags.ack = true)
    (hackw : x.seg.header.ack = UInt32.ofNat ack.val)
    (hackv : ack.val = c.send.iss.val + 1) (htime : x.t = c.now.val)
    (sel : KarnSelected c ack) :
    acksNew a' (proj (entries inc.log)) x = true ∧
    ∃ i s n, i < (entries inc.log).length ∧ (entries inc.log)[i]? = some (.sent s n) ∧
      streamSend a' (proj ((entries inc.log).take i)) s.seg = true ∧
      (∃ y, occupies s.seg y = true ∧ outstanding (sndState a' (proj (entries inc.log))) y = true ∧
        lt32 y (sndState a' (proj (entries inc.log) ++ [.received x])).una = true) ∧
      c.now.val - c.incarnation.karn.sent_at.val = x.t - s.t ∧
      sentOnce a' (entries inc.log) i s := by
  have four : HasFourTuple c.state := by rw [hst]; trivial
  have noProcE : NoProc (proj (entries inc.log)) := noProc
  have hunaEq : c.send.una.val = c.send.iss.val := congrArg UScalar.val una
  have hunaB := synAck_una_any hm hst sent maxBound una noProc hact hackf hackw hackv
  have hackMax : ack.val ≤ c.send.max.val := by omega
  obtain ⟨hacksI, i, s, n, hi, hget, hss, ⟨y, hocc, hout, hlt⟩, hdt, honce⟩ :=
    TcpLayerTopDataGeneralGoAckObs.karn_sample_history (ack := ack.val) hm four sel.1
      (by omega) (by omega) sel.2.1 hackMax (hunaB inc.agreed) htime
  refine ⟨(TcpLayerTopHandshakeSynSentAgreedRttFns.acksNew_noProc inc.agreed a' noProc
      x).symm.trans hacksI, i, s, n, hi, hget,
    (TcpLayerTopHandshakeSynSentAgreedRttRules.take_streamSend inc.agreed a'
      (tr := entries inc.log) noProcE i s.seg).symm.trans hss,
    ⟨y, hocc, ?_, ?_⟩, hdt,
    (TcpLayerTopHandshakeSynSentAgreedRttRules.sentOnce_noProc inc.agreed a' noProcE i s).mp
      honce⟩
  · have e := TcpLayerTopHandshakeSynSentAgreedBase.sndState_agreed_noProc inc.agreed a' _ noProc
    exact (congrArg (fun st => outstanding st y) e).symm.trans hout
  · have e : (sndState a' (inc.proto ++ [.received x])).una =
        (sndState inc.agreed (inc.proto ++ [.received x])).una :=
      (hunaB a').trans (hunaB inc.agreed).symm
    exact (congrArg (fun u => lt32 y u) e).trans hlt

/-- Without a selected Karn sample and with Timestamps off on the SYN-SENT row,
Karn's algorithm allows no sample for any once-sent segment the `<SYN,ACK>`
covers (RFC 6298 section 3): `RttSamplingPossible` fails. -/
theorem synAck_karn_none (hm : RowMatchesInc lwB lwE l nm c inc) (hst : c.state = .SynSent)
    (sent : c.send.iss.val < c.send.max.val) (maxBound : c.send.max.val ≤ c.send.iss.val + 1)
    (una : c.send.una = c.send.iss) (stampsOff : c.agreed.stamps = .Off)
    (noProc : NoProc inc.proto)
    {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    (htr : EndpointTraceUntimed cfgOf secret net 0 tcpEndpointConfig inc.agreed (entries inc.log)
      inc.start.isReopened)
    {a' : Agreed} {x : Rx} {m : RecvMore} {ack : U64}
    (hts : ∀ q, tsOkNow a' q = false)
    (hackv : ack.val = c.send.iss.val + 1) (htime : x.t = c.now.val)
    (ht : ∀ e ∈ entries inc.log, e.time ≤ x.t)
    (sel : ¬ KarnSelected c ack) :
    ∀ i s n, i < (entries inc.log).length → (entries inc.log)[i]? = some (.sent s n) →
      streamSend a' (proj ((entries inc.log).take i)) s.seg = true →
      sentOnce a' (entries inc.log) i s →
      RttSamplingPossible a' (entries inc.log ++ [.received x m]) i (entries inc.log).length →
      ¬ (∃ y, occupies s.seg y = true ∧
        outstanding (sndState a' (proj (entries inc.log))) y = true ∧
        lt32 y (sndState a' (proj (entries inc.log) ++ [.received x])).una = true) := by
  have four : HasFourTuple c.state := by rw [hst]; trivial
  have hs := TcpLayerTopHandshakeSynSentEstFields.synSentSnd_of_match hm hst sent maxBound una
  have noProcE : NoProc (proj (entries inc.log)) := noProc
  have hunaEq : c.send.una.val = c.send.iss.val := congrArg UScalar.val una
  intro i s n hi hget hss honce hsamp hcov
  obtain ⟨y, hocc, hout, -⟩ := hcov
  have hssI : streamSend inc.agreed (proj ((entries inc.log).take i)) s.seg = true :=
    (TcpLayerTopHandshakeSynSentAgreedRttRules.take_streamSend inc.agreed a'
      (tr := entries inc.log) noProcE i s.seg).trans hss
  have honceI : sentOnce inc.agreed (entries inc.log) i s :=
    (TcpLayerTopHandshakeSynSentAgreedRttRules.sentOnce_noProc inc.agreed a' noProcE i s).mpr
      honce
  have houtI : outstanding (sndState inc.agreed inc.proto) y = true := by
    have e := TcpLayerTopHandshakeSynSentAgreedBase.sndState_agreed_noProc inc.agreed a' _ noProc
    exact (congrArg (fun st => outstanding st y) e).trans hout
  obtain ⟨yN, hyl, hyu, hyeq⟩ := TcpLayerTopDataGeneralGoAckSeq.outstanding_nat _
    c.send.iss.val (c.send.iss.val + 1) y hs.una
    (by rw [hs.nxt, TcpLayerTopHandshakeSynSentEstFields.ofNat_succ]) (by omega) (by omega) houtI
  have hoccN : occupies s.seg (UInt32.ofNat yN) = true := by rw [hyeq]; exact hocc
  obtain ⟨-, gap, -⟩ := hsamp.1 (hts _)
  by_cases hka : c.karn.active = true
  · obtain ⟨-, hk2, i0, s0, n0, -, hget0, ht0, -, -, -⟩ := (hm.karn_sync four).1 hka
    have hle := ht _ (List.mem_of_getElem? hget0)
    simp only [Entry.time] at hle
    exact sel ⟨hka, by show c.karn.seq.val ≤ ack.val; omega,
      by show c.karn.sent_at.val ≤ c.now.val; omega⟩
  · have hkf : c.karn.active = false := by simpa using hka
    rcases (hm.karn_sync four).2 stampsOff hkf i s n hi hget hssI honceI yN (by omega)
        (by omega) hoccN with ⟨k, t, r, -, -, hkr⟩ | ⟨k, e, hik, hk, hke, hmatch⟩
    · exact TcpLayerTopTimersTickRto.no_rtt_before_syn_ack inc.agreed (entries inc.log)
        htr.2.2.2.2.2.2.2.2.1 hs.synAcked t r (List.mem_of_getElem? hkr)
    · have hg := gap k e hik hk (by rw [List.getElem?_append_left hk]; exact hke)
      cases e <;> first
        | exact hg
        | exact (hmatch : False).elim
        | (rename_i z _
           obtain ⟨y', hy'⟩ := hmatch
           have hg' := hg y'
           rw [List.take_append_of_le_length (Nat.le_of_lt hk)] at hg'
           rw [TcpLayerTopHandshakeSynSentAgreedRttRules.take_retransmits inc.agreed a' noProcE k
             z.seg y'] at hy'
           rw [hy'] at hg'
           cases hg')

/-- The RTT inputs of `SynAckReactOk` for a `<SYN,ACK>` that does not agree
Timestamps: the RTT value of the burst, the native estimator after it
(`synAck_sample_off`), its Karn witness in the log (`synAck_karn_witness`),
and with no sample, no once-sent segment the ACK covers for which Karn's
algorithm allows one (`synAck_karn_none`, RFC 6298 section 3). -/
theorem synAck_rtt_off
    {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {a' : Agreed} {x : Rx} {m : RecvMore}
    {mss : Option U16} {ws : Option U8} {sack : fictionet_proto_tcp.segment.Permitted}
    {seg : arrive.Seg} {shift : U8} {ack irs nxt ours smss : U64} {cg' : congestion.Congestion}
    {rtt' dataRtt : fictionet_core.rtt.Tcp} {kact : Bool}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hst : c.state = .SynSent)
    (sent : c.send.iss.val < c.send.max.val) (maxBound : c.send.max.val ≤ c.send.iss.val + 1)
    (una : c.send.una = c.send.iss) (stampsOff : c.agreed.stamps = .Off)
    (noProc : NoProc inc.proto)
    (htr : EndpointTraceUntimed cfgOf secret net 0 tcpEndpointConfig inc.agreed (entries inc.log)
      inc.start.isReopened)
    (good : ((ack <= c.send.iss) || (ack > c.send.max)) = false)
    (h : TcpLayerTopHandshakeSynSentEstFacts.SynAckRowFacts bR bM eR eM c mss ws sack seg shift ack
      irs nxt ours smss cg' rtt' kact after)
    (hdata : fictionet_core.rtt.Tcp.begin_data c.incarnation.rtt = ok dataRtt)
    (valid : (RttProofs.config c.incarnation.rtt_config).Valid)
    (bounded : (RttProofs.tcp c.incarnation.rtt).Bounded)
    (hoff : stampedBy c seg = false)
    (ha : a' = TcpLayerTopHandshakeSynSentEstFields.synAckSpecAgreed c mss ws shift seg)
    (hact : x.d.action = .process) (hackf : x.seg.header.flags.ack = true)
    (hackw : x.seg.header.ack = UInt32.ofNat ack.val) (htime : x.t = c.now.val)
    (ht : ∀ e ∈ entries inc.log, e.time ≤ x.t) :
    ∃ rtt : Option Nat,
      ((rtt = none ∧ after.rtt = dataRtt) ∨
        ∃ (r : Nat) (obs : RttSpec.Tcp.Sample)
          (valid : (RttProofs.config c.incarnation.rtt_config).Valid),
          rtt = some r ∧ obs.Eligible ∧ obs.acknowledgedAt - obs.sentAt = r ∧
          RttProofs.tcp after.rtt = RttSpec.FiniteTcp.observe
            ⟨RttProofs.config c.incarnation.rtt_config, valid⟩ (RttProofs.tcp dataRtt) obs) ∧
      (∀ r, rtt = some r →
        let tr := entries inc.log
        acksNew a' (proj tr) x = true ∧
        ((∃ i s n, i < tr.length ∧ tr[i]? = some (.sent s n) ∧
            streamSend a' (proj (tr.take i)) s.seg = true ∧
            (∃ y, occupies s.seg y = true ∧ outstanding (sndState a' (proj tr)) y = true ∧
              lt32 y (sndState a' (proj tr ++ [.received x])).una = true) ∧
            r = x.t - s.t ∧ sentOnce a' tr i s) ∨
         (tsOkNow a' (proj tr ++ [.received x]) = true ∧
          ∃ ticks, x.d.rttSampleTicks = some ticks ∧ ticks.toNat < 2147483648 ∧
            r = ticks.toNat))) ∧
      (rtt = none →
        let tr := entries inc.log
        ∀ i s n, i < tr.length → tr[i]? = some (.sent s n) →
          streamSend a' (proj (tr.take i)) s.seg = true → sentOnce a' tr i s →
          RttSamplingPossible a' (tr ++ [.received x m]) i tr.length →
          ¬ (∃ y, occupies s.seg y = true ∧ outstanding (sndState a' (proj tr)) y = true ∧
            lt32 y (sndState a' (proj tr ++ [.received x])).una = true)) := by
  have hgood := good
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hgood
  have hissAck : c.send.iss.val < ack.val := Nat.lt_of_not_le hgood.1
  have hackMax : ack.val ≤ c.send.max.val := Nat.le_of_not_lt hgood.2
  have hackv : ack.val = c.send.iss.val + 1 := by omega
  have hts : ∀ q, tsOkNow a' q = false := by
    intro q
    subst ha
    simp [tsOkNow, TcpLayerTopHandshakeSynSentEstFields.synAckSpecAgreed, hoff]
  obtain ⟨hsome, hnone⟩ := synAck_sample_off h hdata valid bounded hoff
  by_cases sel : KarnSelected c ack
  · refine ⟨some (c.now.val - c.incarnation.karn.sent_at.val),
      Or.inr ⟨c.now.val - c.incarnation.karn.sent_at.val,
        RttProofs.sample
          { sent_at := c.incarnation.karn.sent_at, acknowledged_at := c.now,
            retransmitted := false, timestamp_disambiguated := false },
        valid, rfl, ⟨sel.2.2, Or.inl rfl⟩, rfl, hsome sel⟩, fun r hr => ?_, fun hn => by cases hn⟩
    obtain rfl := (Option.some.inj hr).symm
    obtain ⟨hacks, i, s, n, hi, hget, hss, hcov, hdt, honce⟩ :=
      synAck_karn_witness (a' := a') hm hst sent maxBound una noProc hact hackf hackw hackv htime sel
    exact ⟨hacks, Or.inl ⟨i, s, n, hi, hget, hss, hcov, hdt, honce⟩⟩
  · exact ⟨none, Or.inl ⟨rfl, hnone sel⟩, fun r hr => (by cases hr),
      fun _ => synAck_karn_none hm hst sent maxBound una stampsOff noProc htr hts hackv htime ht sel⟩

end RttOff

section RttOn

open TcpLayerTopHandshakeSynSentAgreedBase (NoProc)
open TcpLayerTopHandshakeSynSentEstFacts (stampedBy)
open TcpLayerTopHandshakeSynSentEstArrive (synAckSample)

variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c after : conn.Conn Bf Rn} {inc : Inc Msg}

/-- The native estimator after a `<SYN,ACK>` that agrees Timestamps: the
data-phase estimator observed with the timestamp sample when `synAckSample`
takes one (the TSval `tv` less the TSecr, RFC 7323 section 4.1, RFC 6298
section 2), unchanged otherwise. -/
theorem synAck_sample_on
    {mss : Option U16} {ws : Option U8} {sack : fictionet_proto_tcp.segment.Permitted}
    {seg : arrive.Seg} {shift : U8} {ack irs nxt ours smss : U64} {cg' : congestion.Congestion}
    {rtt' dataRtt : fictionet_core.rtt.Tcp} {kact : Bool} {tv : U32}
    (h : TcpLayerTopHandshakeSynSentEstFacts.SynAckRowFacts bR bM eR eM c mss ws sack seg shift ack
      irs nxt ours smss cg' rtt' kact after)
    (hdata : fictionet_core.rtt.Tcp.begin_data c.incarnation.rtt = ok dataRtt)
    (valid : (RttProofs.config c.incarnation.rtt_config).Valid)
    (bounded : (RttProofs.tcp c.incarnation.rtt).Bounded)
    (hon : stampedBy c seg = true)
    (htv : conn.Conn.tx_tsval bR bM eR eM c = ok tv) :
    (∀ v echo, seg.stamps = some (v, echo) →
      (core.num.U32.wrapping_sub tv echo).val < 2147483648 →
      RttProofs.tcp after.incarnation.rtt = RttSpec.FiniteTcp.observe
        ⟨RttProofs.config c.incarnation.rtt_config, valid⟩ (RttProofs.tcp dataRtt)
        (RttProofs.sample
          { sent_at := 0#u64,
            acknowledged_at := core.convert.num.FromU64U32.from (core.num.U32.wrapping_sub tv echo),
            retransmitted := false, timestamp_disambiguated := true })) ∧
    (synAckSample c seg tv = none → after.incarnation.rtt = dataRtt) := by
  obtain ⟨pre, kact', run, preRtt, preCfg, preNow, preStamps, -, -, -, preCold⟩ := h.sample_run
  have preOn : pre.incarnation.agreed.stamps = .On := by rw [preStamps, hon]; rfl
  have preRtt' : pre.incarnation.rtt = dataRtt := preRtt dataRtt hdata
  have validP : (RttProofs.config pre.incarnation.rtt_config).Valid := by rw [preCfg]; exact valid
  have dataB : (RttProofs.tcp dataRtt).Bounded := by
    obtain ⟨rtt1, hbd1, hbdv⟩ :=
      TcpLayerAcceptable.ok_of_spec (RttProofs.tcp_begin_data_spec c.incarnation.rtt)
    rw [hbd1] at hdata
    obtain rfl := TcpLayerArrive.ok_inj hdata
    rw [hbdv]
    exact RttSpec.FiniteTcp.beginData_bounded (RttProofs.tcp c.incarnation.rtt) bounded
  have preB : (RttProofs.tcp pre.incarnation.rtt).Bounded := by rw [preRtt']; exact dataB
  obtain ⟨r2, k2, run2, -, -, -, obs⟩ :=
    TcpLayerTopCloseArriveAckSpec.sample_from_ack_observation_spec bR bM eR eM pre seg.stamps ack
      validP preB
  rw [run2] at run
  have hr2 : r2 = after.incarnation.rtt :=
    congrArg (fun r : conn.Conn Bf Rn => r.incarnation.rtt) (TcpLayerArrive.ok_inj run)
  -- the TSval on `pre` is the one on `c`: same clock, same offset
  obtain ⟨tvp, htvp, encp⟩ := TcpLayerTopCloseSpec.tx_tsval_spec bR bM eR eM pre
  obtain ⟨tvc, htvc, encc⟩ := TcpLayerTopCloseSpec.tx_tsval_spec bR bM eR eM c
  rw [htv] at htvc
  have etv : tv = tvc := TcpLayerArrive.ok_inj htvc
  rw [← etv] at encc
  have same : tvp = tv := by
    have hp : pre.send_cold.ts_offset = c.send_cold.ts_offset := by
      show pre.incarnation.send_cold.ts_offset = c.incarnation.send_cold.ts_offset
      rw [preCold]
    rw [preNow, hp, ← encc] at encp
    apply UScalar.eq_of_val_eq
    have e := congrArg UInt32.toNat encp
    have b1 : tvp.val < 4294967296 := tvp.hBounds
    have b2 : tv.val < 4294967296 := tv.hBounds
    rw [UInt32.toNat_ofNat_of_lt' b1, UInt32.toNat_ofNat_of_lt' b2] at e
    exact e
  rw [same] at htvp
  have o := obs tv htvp
  unfold TcpLayerTopCloseArriveAckSpec.ackRttSample at o
  rw [preOn] at o
  dsimp only at o
  have cfgEq : ∀ (S : RttSpec.FiniteTcp.State) (O : RttSpec.Tcp.Sample),
      RttSpec.FiniteTcp.observe ⟨RttProofs.config pre.incarnation.rtt_config, validP⟩ S O =
        RttSpec.FiniteTcp.observe ⟨RttProofs.config c.incarnation.rtt_config, valid⟩ S O := by
    intro S O
    have key : ∀ k (hk : k = c.incarnation.rtt_config) (v : (RttProofs.config k).Valid),
        RttSpec.FiniteTcp.observe ⟨RttProofs.config k, v⟩ S O =
          RttSpec.FiniteTcp.observe ⟨RttProofs.config c.incarnation.rtt_config, valid⟩ S O := by
      intro k hk v
      subst hk
      rfl
    exact key _ preCfg validP
  constructor
  · intro v echo hst hlt
    rw [hst] at o
    dsimp only at o
    simp only [hlt, ↓reduceIte] at o
    rw [preRtt'] at o
    exact (congrArg RttProofs.tcp hr2.symm).trans (o.trans (cfgEq _ _))
  · intro hnone
    unfold synAckSample at hnone
    simp only [hon, ↓reduceIte] at hnone
    cases hst : seg.stamps with
    | none =>
      rw [hst] at o
      exact hr2.symm.trans (o.trans preRtt')
    | some q =>
      obtain ⟨v, echo⟩ := q
      rw [hst] at hnone o
      dsimp only at hnone o
      by_cases hlt : (core.num.U32.wrapping_sub tv echo).val < 2147483648
      · simp only [hlt, ↓reduceIte] at hnone
        cases hnone
      · simp only [hlt, ↓reduceIte] at o
        exact hr2.symm.trans (o.trans preRtt')

/-- The RTT inputs of `SynAckBareReact` for a `<SYN,ACK>` that agrees
Timestamps (`stampedBy c seg = true`, RFC 7323 section 3.2): with a sample
(`synAckSample`), the native estimator observes the TSval less the TSecr and
the log's RTT entry is the decision's own sample, the age below 2^31 (RFC 7323
section 4.1); with none, the native estimator stays as `begin_data` leaves it,
and the TSecr echoes no TSval this end sent less than 2^31 ms before
(`hecho`, read through `ack_timestamp_elapsed`), so no sample is owed. -/
theorem synAck_rtt_on
    {a' : Agreed} {x : Rx} {m : RecvMore}
    {mss : Option U16} {ws : Option U8} {sack : fictionet_proto_tcp.segment.Permitted}
    {seg : arrive.Seg} {shift : U8} {ack irs nxt ours smss : U64} {cg' : congestion.Congestion}
    {rtt' dataRtt : fictionet_core.rtt.Tcp} {kact : Bool} {tv : U32}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hst : c.state = .SynSent)
    (sent : c.send.iss.val < c.send.max.val) (maxBound : c.send.max.val ≤ c.send.iss.val + 1)
    (una : c.send.una = c.send.iss) (noProc : NoProc inc.proto)
    (good : ((ack <= c.send.iss) || (ack > c.send.max)) = false)
    (h : TcpLayerTopHandshakeSynSentEstFacts.SynAckRowFacts bR bM eR eM c mss ws sack seg shift ack
      irs nxt ours smss cg' rtt' kact after)
    (hdata : fictionet_core.rtt.Tcp.begin_data c.incarnation.rtt = ok dataRtt)
    (valid : (RttProofs.config c.incarnation.rtt_config).Valid)
    (bounded : (RttProofs.tcp c.incarnation.rtt).Bounded)
    (hon : stampedBy c seg = true)
    (hact : x.d.action = .process) (hackf : x.seg.header.flags.ack = true)
    (hackw : x.seg.header.ack = UInt32.ofNat ack.val)
    (htv : conn.Conn.tx_tsval bR bM eR eM c = ok tv)
    (hsamp : x.d.rttSampleTicks = synAckSample c seg tv)
    (htsOk : tsOkNow a' (inc.proto ++ [.received x]) = stampedBy c seg)
    (hecho : ∀ v echo, seg.stamps = some (v, echo) →
      TsEchoRecent (entries inc.log ++ [.received x m]) (entries inc.log).length →
      ∃ ts, ts ≤ c.now.val ∧ c.now.val - ts < 2147483648 ∧
        UInt32.ofNat echo.val = UInt32.ofNat ts + UInt32.ofNat c.send_cold.ts_offset.val) :
    ∃ rtt : Option Nat,
      ((rtt = none ∧ after.rtt = dataRtt) ∨
        ∃ (r : Nat) (obs : RttSpec.Tcp.Sample)
          (valid : (RttProofs.config c.incarnation.rtt_config).Valid),
          rtt = some r ∧ obs.Eligible ∧ obs.acknowledgedAt - obs.sentAt = r ∧
          RttProofs.tcp after.rtt = RttSpec.FiniteTcp.observe
            ⟨RttProofs.config c.incarnation.rtt_config, valid⟩ (RttProofs.tcp dataRtt) obs) ∧
      (∀ r, rtt = some r →
        let tr := entries inc.log
        acksNew a' (proj tr) x = true ∧
        ((∃ i s n, i < tr.length ∧ tr[i]? = some (.sent s n) ∧
            streamSend a' (proj (tr.take i)) s.seg = true ∧
            (∃ y, occupies s.seg y = true ∧ outstanding (sndState a' (proj tr)) y = true ∧
              lt32 y (sndState a' (proj tr ++ [.received x])).una = true) ∧
            r = x.t - s.t ∧ sentOnce a' tr i s) ∨
         (tsOkNow a' (proj tr ++ [.received x]) = true ∧
          ∃ ticks, x.d.rttSampleTicks = some ticks ∧ ticks.toNat < 2147483648 ∧
            r = ticks.toNat))) ∧
      (rtt = none →
        let tr := entries inc.log
        ∀ i s n, i < tr.length → tr[i]? = some (.sent s n) →
          streamSend a' (proj (tr.take i)) s.seg = true → sentOnce a' tr i s →
          RttSamplingPossible a' (tr ++ [.received x m]) i tr.length →
          ¬ (∃ y, occupies s.seg y = true ∧ outstanding (sndState a' (proj tr)) y = true ∧
            lt32 y (sndState a' (proj tr ++ [.received x])).una = true)) := by
  have hgood := good
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hgood
  have hissAck : c.send.iss.val < ack.val := Nat.lt_of_not_le hgood.1
  have hackMax : ack.val ≤ c.send.max.val := Nat.le_of_not_lt hgood.2
  have hackv : ack.val = c.send.iss.val + 1 := by omega
  have hs := TcpLayerTopHandshakeSynSentEstFields.synSentSnd_of_match hm hst sent maxBound una
  have hacks : acksNew a' (proj (entries inc.log)) x = true :=
    TcpLayerTopHandshakeSynSentEstBurst.synAck_acksNew (p := inc.proto) inc.agreed a' noProc hact
      hackf
      (by rw [hs.iss, hs.una]) (by rw [hs.nxt, hs.una])
      (by rw [hackw, hs.una, hackv, TcpLayerTopHandshakeSynSentEstFields.ofNat_succ])
  have hts : tsOkNow a' (proj (entries inc.log) ++ [.received x]) = true := htsOk.trans hon
  obtain ⟨hsome, hnone⟩ := synAck_sample_on h hdata valid bounded hon htv
  have hstamps : seg.stamps.isSome = true := by
    unfold stampedBy at hon
    simp only [Bool.and_eq_true] at hon
    exact hon.2
  obtain ⟨⟨v, echo⟩, hst'⟩ := Option.isSome_iff_exists.mp hstamps
  by_cases hlt : (core.num.U32.wrapping_sub tv echo).val < 2147483648
  · have hticks : x.d.rttSampleTicks =
        some (UInt32.ofNat (core.num.U32.wrapping_sub tv echo).val) := by
      rw [hsamp]
      unfold synAckSample
      simp only [hon, hst', hlt, ↓reduceIte]
    have hval : (UInt32.ofNat (core.num.U32.wrapping_sub tv echo).val).toNat =
        (core.num.U32.wrapping_sub tv echo).val := by
      rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hlt (by decide))]
    refine ⟨some (core.num.U32.wrapping_sub tv echo).val,
      Or.inr ⟨(core.num.U32.wrapping_sub tv echo).val,
        RttProofs.sample
          { sent_at := 0#u64,
            acknowledged_at := core.convert.num.FromU64U32.from (core.num.U32.wrapping_sub tv echo),
            retransmitted := false, timestamp_disambiguated := true },
        valid, rfl, ⟨Nat.zero_le _, Or.inl rfl⟩, ?_, hsome v echo hst' hlt⟩,
      fun r hr => ?_, fun hn => by cases hn⟩
    · change (core.num.U32.wrapping_sub tv echo).val - 0 = _
      rw [Nat.sub_zero]
    · obtain rfl := (Option.some.inj hr).symm
      exact ⟨hacks, Or.inr ⟨hts, _, hticks, by rw [hval]; exact hlt, hval.symm⟩⟩
  · have hnoS : synAckSample c seg tv = none := by
      unfold synAckSample
      simp only [hon, hst', hlt, ↓reduceIte]
    refine ⟨none, Or.inl ⟨rfl, hnone hnoS⟩, fun r hr => (by cases hr), fun _ => ?_⟩
    dsimp only
    intro _ _ _ _ _ _ _ hposs _
    have htake : (entries inc.log ++ [Entry.received x m]).take ((entries inc.log).length + 1) =
        entries inc.log ++ [Entry.received x m] :=
      List.take_of_length_le (by simp)
    have hproj : proj (entries inc.log ++ [Entry.received x m]) = inc.proto ++ [Event.received x] := by
      simp [proj, List.filterMap_append, Entry.event?]; rfl
    have hts1 : tsOkNow a' (proj ((entries inc.log ++ [Entry.received x m]).take
        ((entries inc.log).length + 1))) = true := by
      rw [htake, hproj]
      exact htsOk.trans hon
    obtain ⟨ts, hle, hage, henc⟩ := hecho v echo hst' (hposs.2 hts1)
    have elapsed := TcpLayerTopCloseArriveAckSpec.ack_timestamp_elapsed bR bM eR eM c htv henc hle
    apply hlt
    rw [elapsed, Nat.mod_eq_of_lt (by omega)]
    exact hage

/-- The RTT inputs of `SynAckBareReact` for every `<SYN,ACK>`: `synAck_rtt_off`
when it does not agree Timestamps (`stampsOff` from the SYN-SENT row's
records), `synAck_rtt_on` when it does. -/
theorem synAck_rtt
    {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {a' : Agreed} {x : Rx} {m : RecvMore}
    {mss : Option U16} {ws : Option U8} {sack : fictionet_proto_tcp.segment.Permitted}
    {seg : arrive.Seg} {shift : U8} {ack irs nxt ours smss : U64} {cg' : congestion.Congestion}
    {rtt' dataRtt : fictionet_core.rtt.Tcp} {kact : Bool} {tv : U32}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hst : c.state = .SynSent)
    (sent : c.send.iss.val < c.send.max.val) (maxBound : c.send.max.val ≤ c.send.iss.val + 1)
    (una : c.send.una = c.send.iss) (stampsOff : c.agreed.stamps = .Off)
    (noProc : NoProc inc.proto)
    (htr : EndpointTraceUntimed cfgOf secret net 0 tcpEndpointConfig inc.agreed (entries inc.log)
      inc.start.isReopened)
    (good : ((ack <= c.send.iss) || (ack > c.send.max)) = false)
    (h : TcpLayerTopHandshakeSynSentEstFacts.SynAckRowFacts bR bM eR eM c mss ws sack seg shift ack
      irs nxt ours smss cg' rtt' kact after)
    (hdata : fictionet_core.rtt.Tcp.begin_data c.incarnation.rtt = ok dataRtt)
    (valid : (RttProofs.config c.incarnation.rtt_config).Valid)
    (bounded : (RttProofs.tcp c.incarnation.rtt).Bounded)
    (ha : a' = TcpLayerTopHandshakeSynSentEstFields.synAckSpecAgreed c mss ws shift seg)
    (hact : x.d.action = .process) (hackf : x.seg.header.flags.ack = true)
    (hackw : x.seg.header.ack = UInt32.ofNat ack.val) (htime : x.t = c.now.val)
    (ht : ∀ e ∈ entries inc.log, e.time ≤ x.t)
    (htv : conn.Conn.tx_tsval bR bM eR eM c = ok tv)
    (hsamp : x.d.rttSampleTicks = synAckSample c seg tv)
    (htsOk : tsOkNow a' (inc.proto ++ [.received x]) = stampedBy c seg)
    (hecho : stampedBy c seg = true → ∀ v echo, seg.stamps = some (v, echo) →
      TsEchoRecent (entries inc.log ++ [.received x m]) (entries inc.log).length →
      ∃ ts, ts ≤ c.now.val ∧ c.now.val - ts < 2147483648 ∧
        UInt32.ofNat echo.val = UInt32.ofNat ts + UInt32.ofNat c.send_cold.ts_offset.val) :
    ∃ rtt : Option Nat,
      ((rtt = none ∧ after.rtt = dataRtt) ∨
        ∃ (r : Nat) (obs : RttSpec.Tcp.Sample)
          (valid : (RttProofs.config c.incarnation.rtt_config).Valid),
          rtt = some r ∧ obs.Eligible ∧ obs.acknowledgedAt - obs.sentAt = r ∧
          RttProofs.tcp after.rtt = RttSpec.FiniteTcp.observe
            ⟨RttProofs.config c.incarnation.rtt_config, valid⟩ (RttProofs.tcp dataRtt) obs) ∧
      (∀ r, rtt = some r →
        let tr := entries inc.log
        acksNew a' (proj tr) x = true ∧
        ((∃ i s n, i < tr.length ∧ tr[i]? = some (.sent s n) ∧
            streamSend a' (proj (tr.take i)) s.seg = true ∧
            (∃ y, occupies s.seg y = true ∧ outstanding (sndState a' (proj tr)) y = true ∧
              lt32 y (sndState a' (proj tr ++ [.received x])).una = true) ∧
            r = x.t - s.t ∧ sentOnce a' tr i s) ∨
         (tsOkNow a' (proj tr ++ [.received x]) = true ∧
          ∃ ticks, x.d.rttSampleTicks = some ticks ∧ ticks.toNat < 2147483648 ∧
            r = ticks.toNat))) ∧
      (rtt = none →
        let tr := entries inc.log
        ∀ i s n, i < tr.length → tr[i]? = some (.sent s n) →
          streamSend a' (proj (tr.take i)) s.seg = true → sentOnce a' tr i s →
          RttSamplingPossible a' (tr ++ [.received x m]) i tr.length →
          ¬ (∃ y, occupies s.seg y = true ∧ outstanding (sndState a' (proj tr)) y = true ∧
            lt32 y (sndState a' (proj tr ++ [.received x])).una = true)) := by
  cases hon : stampedBy c seg
  · exact synAck_rtt_off hm hst sent maxBound una stampsOff noProc htr good h hdata valid bounded
      hon ha hact hackf hackw htime ht
  · exact synAck_rtt_on hm hst sent maxBound una noProc good h hdata valid bounded hon hact hackf
      hackw htv hsamp htsOk (hecho hon)

end RttOn

section BareRecords

open TcpLayerTopHandshakeSynSentAgreedBase (NoProc)
open TcpLayerTopHandshakeSynSentEstFacts (stampedBy)
open TcpLayerTopHandshakeSynSentEstArrive (synAckSample SynAckBareReact)
<<<<<<< HEAD
open TcpLayerTopRowsInvPlus (RowRecords)
=======
open TcpLayerTopRowsInvPlus (RowRecords TcpTopInvPlus)
>>>>>>> 09d19984df

/-- **The echo of a bare `<SYN,ACK>` the RTT rules count as recent**
(`TsEchoRecent`, RFC 7323 sections 4.1 and 5.4): the TSecr of its first
TSopt is the first TSval of a segment other than a reset this end sent less
than 2^31 ms before the arrival, which is the timestamp clock at that send
(`sent_tsval_clock`): the time of the send plus the row's offset
(`ts_offset_sync`), the segment carrying the connection's ports. -/
theorem synAck_echo {B E : Type} {rb : Usize} {key : Std.Array U8 32#usize} {net : Network}
    {c : conn.Conn B E} {inc : Inc Msg} {x : Rx} {m : RecvMore} {seg : arrive.Seg}
    {v echo : U32}
    (htr : EndpointTraceUntimed (tcpLocalConfigOf rb) key net 0 tcpEndpointConfig inc.agreed
      (entries inc.log) inc.start.isReopened)
    (offset : c.send_cold.ts_offset.val =
      tcpTsOffset key net x.seg.header.dstPort x.seg.header.srcPort % 4294967296)
    (ports : ConnectionPortsOk (inc.proto ++ [.received x]))
    (hst : seg.stamps = some (v, echo))
    (htsHead : x.seg.tsValues.head? =
      seg.stamps.map (fun p => (UInt32.ofNat p.1.val, UInt32.ofNat p.2.val)))
    (htime : x.t = c.now.val)
    (recent : TsEchoRecent (entries inc.log ++ [.received x m]) (entries inc.log).length) :
    ∃ ts, ts ≤ c.now.val ∧ c.now.val - ts < 2147483648 ∧
      UInt32.ofNat echo.val = UInt32.ofNat ts + UInt32.ofNat c.send_cold.ts_offset.val := by
  obtain ⟨x', m', hj, q, hq, k, s, n, hkj, hk, hsrst, hle, hage, w, hw, hecho⟩ := recent
  have same : x' = x := by
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hj
    simp only [List.getElem?_cons_zero, Option.some.injEq, Entry.received.injEq] at hj
    exact hj.1.symm
  rw [same] at hq hle hage
  rw [List.getElem?_append_left hkj] at hk
  have head : q = (UInt32.ofNat v.val, UInt32.ofNat echo.val) := by
    rw [htsHead, hst] at hq
    simpa using hq.symm
  have sentClock := TcpLayerTopDataGeneralGoRttInputs.sent_tsval_clock htr hk hsrst
    (List.mem_of_head? hw)
  have sentPorts : (s.seg.header.srcPort, s.seg.header.dstPort) =
      (x.seg.header.dstPort, x.seg.header.srcPort) := by
    have hent : Entry.sent s n ∈ entries inc.log := List.mem_of_getElem? hk
    have hs : (s.seg.header.srcPort, s.seg.header.dstPort) ∈
        (inc.proto ++ [Event.received x]).filterMap (fun (e : Event) => match e with
          | .sent t => some (t.seg.header.srcPort, t.seg.header.dstPort)
          | .received r => some (r.seg.header.dstPort, r.seg.header.srcPort)
          | _ => none) := by
      rw [List.mem_filterMap]
      refine ⟨.sent s, List.mem_append_left _ ?_, rfl⟩
      show Event.sent s ∈ (entries inc.log).filterMap Entry.event?
      rw [List.mem_filterMap]
      exact ⟨_, hent, rfl⟩
    have hx : (x.seg.header.dstPort, x.seg.header.srcPort) ∈
        (inc.proto ++ [Event.received x]).filterMap (fun (e : Event) => match e with
          | .sent t => some (t.seg.header.srcPort, t.seg.header.dstPort)
          | .received r => some (r.seg.header.dstPort, r.seg.header.srcPort)
          | _ => none) := by
      rw [List.mem_filterMap]
      exact ⟨.received x, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
    exact ports _ hs _ hx
  obtain ⟨srcEq, dstEq⟩ := Prod.mk.inj sentPorts
  rw [srcEq, dstEq] at sentClock
  have h2 : (2 : Nat) ^ 32 = 4294967296 := by decide
  have echoBound : echo.val < 4294967296 := echo.hBounds
  have offBound : c.send_cold.ts_offset.val < 4294967296 := by rw [offset]; omega
  have echoNat : echo.val =
      (tcpTsOffset key net x.seg.header.dstPort x.seg.header.srcPort + s.t) % 4294967296 := by
    have h1 : w.1 = q.2 := hecho
    rw [head, sentClock] at h1
    have h := congrArg UInt32.toNat h1
    simp only [LocalConfig.tsValue, tcpLocalConfigOf, Nat.zero_add, id_eq,
      UInt32.toNat_ofNat'] at h
    rw [h2] at h
    omega
  refine ⟨s.t, by omega, by omega, ?_⟩
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' echoBound, UInt32.toNat_ofNat',
    UInt32.toNat_ofNat_of_lt' offBound, h2, echoNat, offset]
  omega

/-- `SynAckBareReact` from the SYN-SENT row's records against its record's
last log: the RTT inputs by `synAck_rtt` (Timestamps off from the row reads'
`SynSentFresh`) and the SMSS cap by `synAck_smss_le_cap` (the learned path
from `RowPathCong`). -/
theorem synAck_bare_react {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize} :
    SynAckBareReact mem laws config key (fun r inc => RowRecords (runsLaw laws) r inc) := by
  intro _ _ c _ _ net _ _ m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ records hm hst sent maxBound una _ noProc htr hnet hroute _ _ good hf valid
    bounded hdata ha hact hackf hsyn hrr hackw htime htsHead htv hsamp htsOk ht offset ports
  have stampsOff : c.agreed.stamps = .Off := (records.2.1.syn_sent hst).stamps_off
  obtain ⟨rtt, hobs, hsome, hnone⟩ :=
    synAck_rtt (m := m) hm hst sent maxBound una stampsOff noProc htr good hf hdata valid bounded
      ha hact hackf hackw htime ht htv hsamp htsOk
      (fun _ _ _ hst' recent => synAck_echo htr offset ports hst' htsHead htime recent)
  exact ⟨rtt, hobs, hsome, hnone,
    synAck_smss_le_cap config.receive_bytes key net hm hst records.2.2.1 hroute hnet
      (TcpLayerTopHandshakeSynSentAgreedBase.peerSyn_none_of_noProc noProc) hf ha hsyn hact hrr⟩

/-- **`SynAckReactOk`**: `synAck_bare_react` for every memory. -/
theorem synAckReactOk : TcpLayerTopHandshakeSynSentEstArrive.SynAckReactOk :=
  synAck_bare_react

<<<<<<< HEAD
end BareRecords

#print axioms synSentFactsOk_of_records
=======
/-- **The bare `<SYN,ACK>` arrival from the row records.**
`TcpLayerTopHandshakeSynSentEstArrive.arrive_synSent_synAck_bare_of` with the
SYN-SENT row facts and the reactions read off the carried row records. -/
theorem arrive_synSent_synAck_bare_records {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} {at_ : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (H : TcpTopInvPlus mem laws config key s l h)
    (target : TcpLayerTopAssembly.TargetsRow mem s b at_ row hasFin)
    (state : row.state = .SynSent) (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR))
    (controls : ∀ {proto dg src dst net bytes decoded},
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      TcpLayerTopHandshakeSynSentEstArrive.SynSentSynAckBareGuard mem row decoded bytes) :
    TcpLayerTopAssembly.ArriveObl mem laws config key s l h now b :=
  TcpLayerTopHandshakeSynSentEstArrive.arrive_synSent_synAck_bare H target state sent quiet
    controls synSentFactsOk_of_records synAckReactOk

end BareRecords
>>>>>>> 09d19984df

end TcpLayerTopHandshakeSynSentEstReact

#print axioms TcpLayerTopHandshakeSynSentEstReact.synSentFacts_of_records
#print axioms TcpLayerTopHandshakeSynSentEstReact.synSentFacts_of_rowsInvPlus
#print axioms TcpLayerTopHandshakeSynSentEstReact.synSentFactsOk_of_records
#print axioms TcpLayerTopHandshakeSynSentEstReact.synAck_smss_le_cap
#print axioms TcpLayerTopHandshakeSynSentEstReact.synAck_sample_off
#print axioms TcpLayerTopHandshakeSynSentEstReact.synAck_una_any
#print axioms TcpLayerTopHandshakeSynSentEstReact.synAck_karn_witness
#print axioms TcpLayerTopHandshakeSynSentEstReact.synAck_karn_none
#print axioms TcpLayerTopHandshakeSynSentEstReact.synAck_rtt_off
#print axioms TcpLayerTopHandshakeSynSentEstReact.synAck_sample_on
#print axioms TcpLayerTopHandshakeSynSentEstReact.synAck_rtt_on
#print axioms TcpLayerTopHandshakeSynSentEstReact.synAck_rtt
#print axioms TcpLayerTopHandshakeSynSentEstReact.synAck_echo
#print axioms TcpLayerTopHandshakeSynSentEstReact.synAck_bare_react
#print axioms TcpLayerTopHandshakeSynSentEstReact.synAckReactOk
<<<<<<< HEAD
=======
#print axioms TcpLayerTopHandshakeSynSentEstReact.arrive_synSent_synAck_bare_records
>>>>>>> 09d19984df
