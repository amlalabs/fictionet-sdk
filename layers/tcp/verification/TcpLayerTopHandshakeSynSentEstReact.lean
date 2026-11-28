import TcpLayerTopHandshakeSynSentEstArrive
import TcpLayerTopRowsInvPlus
import TcpLayerTopDataGeneralGoReactInputs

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
      bytes_zero := fresh.bytes_zero }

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
  fun _ _ rows records slot state _ list _ => synSentFacts_of_rowsInvPlus ⟨rows, records⟩ slot state list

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

#print axioms synSentFactsOk_of_records

end TcpLayerTopHandshakeSynSentEstReact

#print axioms TcpLayerTopHandshakeSynSentEstReact.synSentFacts_of_records
#print axioms TcpLayerTopHandshakeSynSentEstReact.synSentFacts_of_rowsInvPlus
#print axioms TcpLayerTopHandshakeSynSentEstReact.synAck_smss_le_cap
