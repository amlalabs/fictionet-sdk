import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Handshake.EstRxTrace.AnyAbortCallEstBurst
import TcpLayer.Lemmas.Handshake.PreEstRxTrace.ValidTraceUntimedSnocRx
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Cong.Fns
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Event.Common
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Ok
import TcpLayer.Lemmas.Handshake.SynSent.Est.Facts.ArmIdleResult
import TcpLayer.Lemmas.Handshake.SynSent.Est.Facts.SynAckOfferedRowFacts
import TcpLayer.Lemmas.Handshake.SynSent.Est.Fields.SynAckRxUrgentFloor
import TcpLayer.Lemmas.Handshake.SynSent.Est.Kept
import TcpLayer.Lemmas.Handshake.SynSent.Est.Row.TakeGeneralSynSentSynAckBare
import TcpLayer.Lemmas.PeerWsOffered
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Conn.Constants

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopFrame
open TcpLayerTopHandshakeSynSentAgreedBase (NoProc noProc_snoc_received)
open TcpLayerTopHandshakeSynSentEstKept (synAckInc synAckInc_proto synAckInc_agreed
  synAckInc_entries)
open TcpLayerTopHandshakeSynSentEstLog

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentEstFields

section
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- The send facts of `owed_sync`'s `.ackData` arm on the row a `<SYN,ACK>` establishes: SEG.ACK is
ISS + 1 = SND.MAX, SND.UNA moves to it and SND.NXT is raised to it (`arrive_syn_sent`), and the
resend owed in SYN-SENT, none, is kept. -/
theorem synAck_send_arm {c row : conn.Conn Bf Rn} {mss : Option U16} {ws : Option U8}
    {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {shift : U8}
    {ack irs nxt ours smss : U64} {cgN : congestion.Congestion} {rttN : fictionet_core.rtt.Tcp}
    {kact : Bool}
    (h : TcpLayerTopHandshakeSynSentEstFacts.SynAckRowFacts bR bM eR eM c mss ws sack seg shift ack
      irs nxt ours smss cgN rttN kact row)
    (good : ((ack <= c.incarnation.send.iss) || (ack > c.incarnation.send.max)) = false)
    (hsent : c.send.iss.val < c.send.max.val) (hmax1 : c.send.max.val ≤ c.send.iss.val + 1)
    (hres0 : c.incarnation.resend = conn.Resend.No) (hnext0 : c.send.next.val ≤ c.send.max.val) :
    row.send.next = row.send.max ∧ row.send.una = row.send.max ∧
      row.incarnation.resend = conn.Resend.No ∧ row.send.iss.val < row.send.una.val := by
  have hgood := good
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hgood
  have h1 : c.send.iss.val < ack.val := Nat.lt_of_not_le hgood.1
  have h2 : ack.val ≤ c.send.max.val := Nat.le_of_not_lt hgood.2
  have hackmax : ack = c.send.max := UScalar.eq_of_val_eq (by omega)
  have hackv := congrArg UScalar.val hackmax
  have hsend := h.send
  have huna : row.send.una = ack := by show row.incarnation.send.una = ack; rw [hsend]
  have hmx : row.send.max = c.send.max := by
    show row.incarnation.send.max = c.incarnation.send.max; rw [hsend]
  have hiss : row.send.iss = c.send.iss := by
    show row.incarnation.send.iss = c.incarnation.send.iss; rw [hsend]
  have hnx : row.send.next =
      (if c.incarnation.send.next < ack then ack else c.incarnation.send.next) := by
    show row.incarnation.send.next = _; rw [hsend]
  refine ⟨?_, by rw [huna, hmx, hackmax], h.resend.trans hres0, by rw [hiss, huna]; exact h1⟩
  rw [hnx, hmx]
  split
  · exact hackmax
  · rename_i hge
    have hge' : ¬ c.incarnation.send.next.val < ack.val := hge
    have hn' : c.incarnation.send.next.val ≤ c.incarnation.send.max.val := hnext0
    have hav : ack.val = c.incarnation.send.max.val := hackv
    show c.incarnation.send.next = c.incarnation.send.max
    exact UScalar.eq_of_val_eq (by omega)

end

section
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- `agreed_scaling_sync`: scaling is on exactly when the `<SYN,ACK>`, the one
peer SYN, carries Window Scale (RFC 7323 section 2.2; we always offer it). -/
theorem synAck_agreed_scaling_sync {lwB : PoolProofs.Lawful bR bM}
    {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg} {a' : Agreed}
    {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars} {urg : Option Nat}
    {c : conn.Conn Bf Rn} {mss : Option U16} {ws : Option U8}
    {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {shift : U8}
    {ack irs nxt ours smss : U64} {cg' : congestion.Congestion}
    {rtt' : fictionet_core.rtt.Tcp} {kact : Bool} {row : conn.Conn Bf Rn}
    (h : TcpLayerTopHandshakeSynSentEstFacts.SynAckRowFacts bR bM eR eM c mss ws sack seg shift ack
      irs nxt ours smss cg' rtt' kact row)
    (hnp : NoProc inc.proto) (hact : x.d.action = .process) (hsyn : x.seg.isSyn = true)
    (hws : OptionChoice x.seg.wsValues (ws.map (·.val)))
    (hts : seg.stamps.isSome = true → x.seg.tsValues ≠ []) :
    Fld.agreed_scaling_sync.holds deviceMtu lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
  simp only [Fld.holds, synAckInc_proto]
  intro _ _
  rw [TcpLayerTopHandshakeSynSentAgreedOk.peerSyns_snoc_syn hnp hact hsyn]
  refine ⟨?_, fun hon => ?_, fun hst => ?_⟩
  rotate_left
  · change row.incarnation.agreed.scaling = conn.Scaling.On at hon
    rw [h.agreed, (synAckAgreed_fields _ _ _).2.2.2.1] at hon
    cases hw : ws with
    | none => rw [hw] at hon; cases hon
    | some sh =>
      rw [hw] at hws
      refine ⟨x.seg, List.mem_singleton_self _,
        fun s h => (List.mem_singleton.mp (List.mem_of_find?_eq_some h)).symm, sh.val, hws, ?_⟩
      change row.incarnation.agreed.send_shift.val = _
      rw [h.agreed, (synAckAgreed_fields _ _ _).2.1]
      show (TcpLayerTopHandshakeSynSentEstFacts.agreeWs ws shift).1.val = _
      rw [hw]
      unfold TcpLayerTopHandshakeSynSentEstFacts.agreeWs effectiveShift
      dsimp only
      split
      · rename_i hgt
        have : (14 : Nat) < sh.val := hgt
        have h14 : (14#u8 : U8).val = 14 := rfl
        rw [h14]; simp [maxShift]; omega
      · rename_i hle
        have : ¬ (14 : Nat) < sh.val := hle
        simp [maxShift]; omega
  · change row.incarnation.agreed.stamps = conn.Stamps.On at hst
    rw [h.agreed, (synAckAgreed_fields _ _ _).2.2.2.2] at hst
    have hsb : TcpLayerTopHandshakeSynSentEstFacts.stampedBy c seg = true := by
      cases hb : TcpLayerTopHandshakeSynSentEstFacts.stampedBy c seg
      · rw [hb] at hst; cases hst
      · rfl
    unfold TcpLayerTopHandshakeSynSentEstFacts.stampedBy at hsb
    have hne := hts (Bool.and_eq_true _ _ |>.mp hsb).2
    cases hv : x.seg.tsValues with
    | nil => exact absurd hv hne
    | cons _ _ => simp [hv]
  show row.incarnation.agreed.scaling = conn.Scaling.On ↔ _
  rw [h.agreed, (synAckAgreed_fields _ _ _).2.2.2.1]
  cases hw : ws with
  | none =>
    rw [hw] at hws
    have hv : x.seg.wsValues = [] := hws
    simp [TcpLayerTopHandshakeSynSentEstFacts.agreeWs, hv,
      TcpLayerTopPeerWsOffered.peerWsOffered_singleton]
  | some sh =>
    rw [hw] at hws
    have hv : sh.val ∈ x.seg.wsValues := hws
    have hne : x.seg.wsValues.isEmpty = false := by
      cases hvs : x.seg.wsValues with
      | nil => rw [hvs] at hv; cases hv
      | cons _ _ => rfl
    simp [TcpLayerTopHandshakeSynSentEstFacts.agreeWs, hne,
      TcpLayerTopPeerWsOffered.peerWsOffered_singleton]

/-- The effective send MSS `agree` sets is at most SendMSS capped by this
end's MSS, less the Timestamps option when it is on (RFC 9293 section 3.7.1:
Eff.snd.MSS = min(SendMSS + 20, MMS_S) - TCPhdrsize - IPoptionsize). -/
theorem synAck_smss_le {c : conn.Conn Bf Rn} {mss : Option U16} {ws : Option U8}
    {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {shift : U8}
    {ack irs nxt ours smss : U64} {cg' : congestion.Congestion}
    {rtt' : fictionet_core.rtt.Tcp} {kact : Bool} {row : conn.Conn Bf Rn}
    (h : TcpLayerTopHandshakeSynSentEstFacts.SynAckRowFacts bR bM eR eM c mss ws sack seg shift ack
      irs nxt ours smss cg' rtt' kact row)
    (hrm : c.incarnation.agreed.receive_mss = TcpEffect.deviceMss c.incarnation.ends.network deviceMtu) :
    smss.val ≤
      min (synAckSpecAgreed c mss ws shift seg).sendMss
        (TcpEffect.deviceMss row.incarnation.ends.network deviceMtu).val -
      (match row.incarnation.agreed.stamps with | .On => 12 | .Off => 0) := by
  have hv := TcpLayerTier1.send_mss_for_val bR bM eR eM c mss _ smss h.send_mss
  have hstp : row.incarnation.agreed.stamps =
      (if TcpLayerTopHandshakeSynSentEstFacts.stampedBy c seg then .On else .Off) := by
    rw [h.agreed]; exact (synAckAgreed_fields _ _ _).2.2.2.2
  have hends : row.incarnation.ends = c.incarnation.ends := h.ends
  show smss.val ≤
    min (TcpLayerTier1.peerSendMss c.incarnation.ends.network mss)
      (TcpEffect.deviceMss row.incarnation.ends.network deviceMtu).val -
    (match row.incarnation.agreed.stamps with | .On => 12 | .Off => 0)
  rw [hstp, hends, hv, hrm]
  unfold TcpLayerTopHandshakeSynSentEstFacts.stampedBy
  cases hb : (TcpLayerUser.connSynTimestampOffer c && seg.stamps.isSome) <;>
    simp only [hb, ↓reduceIte, Bool.false_eq_true] <;>
    exact sub_min_le _ _ _ _

/-- `agreed_sync` under the `Agreed` the `<SYN,ACK>` fixes
(`synAckSpecAgreed`): the effective send MSS is at most SendMSS capped by
this end's MSS, less the Timestamps option (RFC 9293 section 3.7.1), the
shifts and Timestamps are the row's, and no SYNs crossed. -/
theorem synAck_agreed_sync {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg} {a' : Agreed}
    {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars} {urg : Option Nat}
    {c : conn.Conn Bf Rn} {mss : Option U16} {ws : Option U8}
    {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {shift : U8}
    {ack irs nxt ours smss : U64} {cg' : congestion.Congestion}
    {rtt' : fictionet_core.rtt.Tcp} {kact : Bool} {row : conn.Conn Bf Rn}
    (h : TcpLayerTopHandshakeSynSentEstFacts.SynAckRowFacts bR bM eR eM c mss ws sack seg shift ack
      irs nxt ours smss cg' rtt' kact row)
    (hrm : c.incarnation.agreed.receive_mss = TcpEffect.deviceMss c.incarnation.ends.network deviceMtu)
    (ha : a' = synAckSpecAgreed c mss ws shift seg)
    (hnp : NoProc inc.proto) (hackf : x.seg.header.flags.ack = true) :
    Fld.agreed_sync.holds deviceMtu lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
  subst ha
  have hag := h.agreed
  have hsm : row.incarnation.agreed.send_mss = smss := by rw [hag]; exact (synAckAgreed_fields _ _ _).1
  have hss : row.incarnation.agreed.send_shift =
      (TcpLayerTopHandshakeSynSentEstFacts.agreeWs ws shift).1 := by rw [hag]; exact (synAckAgreed_fields _ _ _).2.1
  have hrs : row.incarnation.agreed.receive_shift =
      (TcpLayerTopHandshakeSynSentEstFacts.agreeWs ws shift).2.1 := by rw [hag]; exact (synAckAgreed_fields _ _ _).2.2.1
  have hstp : row.incarnation.agreed.stamps =
      (if TcpLayerTopHandshakeSynSentEstFacts.stampedBy c seg then .On else .Off) := by
    rw [hag]; exact (synAckAgreed_fields _ _ _).2.2.2.2
  simp only [Fld.holds, synAckInc_agreed, synAckInc_proto]
  intro _ _
  refine ⟨?_, ?_, ?_, ?_, rfl, fun _ hc => ?_⟩
  · show row.incarnation.agreed.send_mss.val ≤
      min (synAckSpecAgreed c mss ws shift seg).sendMss
        (TcpEffect.deviceMss row.incarnation.ends.network deviceMtu).val -
      (match row.incarnation.agreed.stamps with | .On => 12 | .Off => 0)
    rw [hsm]
    exact synAck_smss_le h hrm
  · show (TcpLayerTopHandshakeSynSentEstFacts.agreeWs ws shift).2.1.val =
      row.incarnation.agreed.receive_shift.val
    rw [hrs]
  · show (TcpLayerTopHandshakeSynSentEstFacts.agreeWs ws shift).1.val =
      row.incarnation.agreed.send_shift.val
    rw [hss]
  · show TcpLayerTopHandshakeSynSentEstFacts.stampedBy c seg =
      (match row.incarnation.agreed.stamps with | .On => true | .Off => false)
    rw [hstp]
    cases TcpLayerTopHandshakeSynSentEstFacts.stampedBy c seg <;> rfl
  · rw [crossingSyns_snoc_synAck hnp hackf] at hc
    cases hc

/-- `alive_sync`: the `<SYN,ACK>` answers every keep-alive (none was sent in
SYN-SENT), `heard` set the heard and keep-alive clocks to now when idle is
on, and no zero-window probe was sent or answered (RFC 9293 sections 3.8.4,
3.8.6.1). -/
theorem synAck_alive_sync {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg} {a' : Agreed}
    {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars} {urg : Option Nat}
    {c : conn.Conn Bf Rn} {mss : Option U16} {ws : Option U8}
    {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {shift : U8}
    {ack irs nxt ours smss : U64} {cg' : congestion.Congestion}
    {rtt' : fictionet_core.rtt.Tcp} {kact : Bool} {row : conn.Conn Bf Rn}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (hst : c.state = .SynSent)
    (h : TcpLayerTopHandshakeSynSentEstFacts.SynAckRowFacts bR bM eR eM c mss ws sack seg shift ack
      irs nxt ours smss cg' rtt' kact row)
    (hnp : NoProc inc.proto) (hact : x.d.action = .process)
    (huna0 : c.send.una = c.send.iss) (hxt : x.t = c.now.val) :
    Fld.alive_sync.holds deviceMtu lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
  have hft : HasFourTuple c.state := by rw [hst]; trivial
  have hold := rowMatchesInc_field hm .alive_sync
  have hpu := rowMatchesInc_field hm .syn_probe_unanswered
  simp only [Fld.holds] at hold hpu
  have hp0 : c.probe_answered = conn.Answered.No := hpu hft huna0
  have hk0 := keepAlivesUnanswered_noProc_zero inc.agreed hnp
  simp only [Fld.holds, synAckInc_agreed, synAckInc_proto]
  intro _
  refine ⟨?_, fun hon => ?_, fun _ => ?_,
    fun _ t0 h0 => (by rw [lastKeepAliveTime_snoc_proc _ _ _ hact] at h0; cases h0),
    .of_moved h.last_keep_alive fun hon => ?_⟩
  rotate_left 3
  · have on : c.incarnation.idle = .On := by rw [← h.idle]; exact hon
    obtain ⟨-, -, -, started, -⟩ := h.idle_on on
    rw [synAckInc_entries]
    exact ⟨.received x m, List.mem_append_right _ (by simp [TcpLayerTopHandshakeEstRxTrace.estBurst]), trivial,
      le_of_eq ((congrArg UScalar.val started).trans hxt.symm)⟩
  · rw [keepAlivesUnanswered_snoc_proc _ _ _ hact]
    show row.incarnation.probes_unanswered.val ≤ 0
    cases hi : c.incarnation.idle with
    | Off =>
      obtain ⟨-, hpr, -⟩ := h.idle_off hi
      have hc0 : c.incarnation.probes_unanswered.val ≤ 0 := by
        have := (hold hft).1
        rw [hk0] at this
        exact this
      rw [hpr]
      exact hc0
    | On =>
      obtain ⟨-, hpr, -⟩ := h.idle_on hi
      rw [hpr]
      simp
  · have hi : c.incarnation.idle = .On := by rw [← h.idle]; exact hon
    obtain ⟨hlh, -, -, hkf, -⟩ := h.idle_on hi
    rw [TcpLayerTopHandshakePreEstRxTrace.rxs_snoc_rx, lastKeepAliveTime_snoc_proc _ _ _ hact]
    have hmem : ∀ r ∈ (rxs inc.proto ++ [x]).filter (fun r => r.d.action == .process), r = x := by
      intro r hr
      rw [List.filter_append, List.mem_append] at hr
      rcases hr with hr | hr
      · have hp := (List.mem_filter.mp hr).2
        simp only [beq_iff_eq] at hp
        exact absurd hp (hnp r (List.mem_filter.mp hr).1)
      · exact List.mem_singleton.mp (List.mem_of_mem_filter hr)
    refine ⟨fun r hr => ?_, fun r hr => ?_, fun _ h0 => by cases h0⟩
    · rw [hmem r hr, hxt]
      exact Nat.le_of_eq (by
        show c.now.val = row.incarnation.last_heard.val
        rw [hlh])
    · rw [hmem r hr, hxt]
      exact Nat.le_of_eq (by
        show c.now.val = row.incarnation.keep_alive_from.val
        rw [hkf])
  · rw [probesAnswered_synAck _ hnp]
    have hpa : row.incarnation.probe_answered = conn.Answered.No := by
      rw [h.probe_answered]; exact hp0
    constructor
    · rintro ⟨-, hy⟩
      cases (hpa.symm.trans hy)
    · intro hf
      cases hf

/-- `ts_sync` of the row: with Timestamps on, the timestamp state starts at
the `<SYN,ACK>`'s TSval, TS.Recent recorded now (RFC 7323 sections 3.2, 4.3),
and no data octet was sent in SYN-SENT. -/
theorem synAck_ts_sync {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg} {a' : Agreed}
    {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars} {urg : Option Nat}
    {c : conn.Conn Bf Rn} {mss : Option U16} {ws : Option U8}
    {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {shift : U8}
    {ack irs nxt ours smss : U64} {cg' : congestion.Congestion}
    {rtt' : fictionet_core.rtt.Tcp} {kact : Bool} {row : conn.Conn Bf Rn}
    (h : TcpLayerTopHandshakeSynSentEstFacts.SynAckRowFacts bR bM eR eM c mss ws sack seg shift ack
      irs nxt ours smss cg' rtt' kact row)
    (hnp : NoProc inc.proto) (hact : x.d.action = .process) (hsyn : x.seg.isSyn = true)
    (htsv : x.d.tsVal = seg.stamps.map (fun p => UInt32.ofNat p.1.val))
    (hlas : UInt32.ofNat nxt.val = x.seg.header.seq + 1)
    (hxt : x.t = c.now.val)
    (hbytes : ∀ t, bytesSent inc.proto t = 0)
    (htsb : c.send_cold.ts_bytes.val = 0)
    (htsat : c.send_cold.ts_bytes_at.val ≤ c.now.val)
    (hle : nxt.val ≤ row.recv.next.val)
    (hedge : row.recv.edge.val - nxt.val ≤ 1073741824) :
    Fld.ts_sync.holds deviceMtu lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
  have hstp : row.incarnation.agreed.stamps =
      (if TcpLayerTopHandshakeSynSentEstFacts.stampedBy c seg then .On else .Off) := by
    rw [h.agreed]
    exact (synAckAgreed_fields _ _ _).2.2.2.2
  simp only [Fld.holds, synAckInc_agreed, synAckInc_proto]
  intro _ hon
  have hsb : TcpLayerTopHandshakeSynSentEstFacts.stampedBy c seg = true := by
    cases hs : TcpLayerTopHandshakeSynSentEstFacts.stampedBy c seg
    · have h2 : row.incarnation.agreed.stamps = .On := hon
      simp [hstp, hs] at h2
    · rfl
  have hsome : seg.stamps.isSome = true := by
    have := hsb
    unfold TcpLayerTopHandshakeSynSentEstFacts.stampedBy at this
    simp only [Bool.and_eq_true] at this
    exact this.2
  obtain ⟨⟨v, _⟩, hsv⟩ := Option.isSome_iff_exists.mp hsome
  have hts : tsState a' (inc.proto ++ [.received x]) = some
      { st := { tsRecent := UInt32.ofNat v.val, tsRecentValid := true,
                lastAckSent := x.seg.header.seq + 1 },
        lastSegmentMs := x.t, lastRecordMs := x.t } := by
    rw [tsState_synAck hnp hact hsyn]
    unfold tsInitFrom
    simp only [htsv, hsv, Option.map_some]
  have hb' : ∀ t, bytesSent (inc.proto ++ [.received x]) t = 0 := by
    intro t
    rw [TcpLayerTopHandshakePreEstRxTrace.bytesSent_snoc_rx, hbytes]
  have hsc : row.incarnation.send_cold = c.incarnation.send_cold := h.send_cold
  refine ⟨fun _ => (by simp [hts]), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show row.incarnation.send_cold.ts_bytes.val < 2147483648
    rw [hsc, htsb]; decide
  · show row.incarnation.send_cold.ts_bytes_at.val ≤ row.now.val
    rw [hsc, h.now]; exact htsat
  · intro t
    simp [hb']
  · show _ = row.incarnation.send_cold.ts_bytes.val
    rw [hsc, htsb]; simp [hb']
  · intro t _
    simp [hb']
  · intro tc htc
    rw [hts] at htc
    obtain rfl := Option.some.inj htc
    refine ⟨?_, ?_, ?_, fun hv => (by cases hv), ?_, ?_⟩
    · show UInt32.ofNat v.val = UInt32.ofNat row.incarnation.ts_recent.val
      rw [h.ts_recent]
      simp [hsb, hsv]
    · show x.seg.header.seq + 1 = UInt32.ofNat row.incarnation.last_ack_sent.val
      rw [h.last_ack_sent, hlas]
    · show x.t = row.incarnation.recv_cold.ts_recent_at.val
      rw [h.ts_recent_at]
      simp [hsb, hxt]
    · show row.incarnation.last_ack_sent.val ≤ row.recv.next.val
      rw [h.last_ack_sent]; exact hle
    · show row.recv.edge.val - row.incarnation.last_ack_sent.val ≤ 1073741824
      rw [h.last_ack_sent]; exact hedge

/-- `cong_sync` after the `<SYN,ACK>`: the congestion state `opened` set
(IW, no duplicate ACK, no recovery, RFC 5681 section 3.1), logged by the
reaction's congestion record; no loss episode, no post-RTO RecoveryPoint, and
the `<SYN,ACK>` is the last processed ACK. -/
theorem synAck_cong_sync {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg} {a' : Agreed}
    {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars} {urg : Option Nat}
    {c : conn.Conn Bf Rn} {mss : Option U16} {ws : Option U8}
    {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {shift : U8}
    {ack irs nxt ours smss : U64} {cg' : congestion.Congestion}
    {rtt' : fictionet_core.rtt.Tcp} {kact : Bool} {row : conn.Conn Bf Rn}
    (h : TcpLayerTopHandshakeSynSentEstFacts.SynAckRowFacts bR bM eR eM c mss ws sack seg shift ack
      irs nxt ours smss cg' rtt' kact row)
    (hrm : c.incarnation.agreed.receive_mss = TcpEffect.deviceMss c.incarnation.ends.network deviceMtu)
    (ha : a' = synAckSpecAgreed c mss ws shift seg)
    (hs : SynSentSnd c inc) (hnp : NoProc inc.proto)
    (hact : x.d.action = .process) (hackf : x.seg.header.flags.ack = true)
    (hack : ack.val = c.send.iss.val + 1) (hackw : x.seg.header.ack = UInt32.ofNat ack.val)
    (hacks : acksNew a' inc.proto x = true)
    (hno_loss : ∀ e ∈ entries inc.log, ∀ ti y, e ≠ Entry.lossDetected ti y)
    (hrp : ∀ rp, rtoRecoveryPoint inc.agreed (entries inc.log) = some rp →
      rp = UInt32.ofNat (c.send.iss.val + 1))
    (hcgv : cg.cwnd = row.congestion.cwnd.val ∧ cg.ssthresh = row.congestion.ssthresh.val ∧
      cg.smss = row.congestion.mss.val)
    (hprev : c.send_cold.prev_loss_end = 0#u64)
    (hwin : x.seg.header.window.toNat = seg.window.val)
    (heq : row.send.una = row.send.max) :
    Fld.cong_sync.holds deviceMtu lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
  have hnoloss' : ∀ e ∈ entries inc.log ++ TcpLayerTopHandshakeEstRxTrace.estBurst Msg x m rtt cg urg,
      ∀ ti y, e ≠ Entry.lossDetected ti y := by
    intro e he ti y
    rcases List.mem_append.mp he with he | he
    · exact hno_loss e he ti y
    · rintro rfl
      exact (TcpLayerTopHandshakeEstRxTrace.estBurst_not_mem_misc x m rtt cg urg).2.2.2.2.2.1 ti y he
  have hle := lossEpisode_none_none a' _ hnoloss'
  have hrpn := rtoRecoveryPoint_synAck (rtt := rtt) (cg := cg) (urg := urg) (m := m) hs hnp hact
    hackf hack hackw hacks hrp
  have hcong : row.incarnation.congestion.duplicate_acks = 0#u64 ∧
      row.incarnation.congestion.recovery = .None ∧ row.incarnation.congestion.mss = smss := by
    obtain ⟨h1, h2, h3⟩ := opened_fields h.opened
    rw [h.congestion]
    cases c.incarnation.congestion.recovery <;> exact ⟨h1, h2, h3⟩
  have hsm : row.incarnation.agreed.send_mss = smss := by
    rw [h.agreed]; exact (synAckAgreed_fields _ _ _).1
  have hfilt : (rxs (inc.proto ++ [.received x])).filter
      (fun r => r.d.action == .process && r.seg.header.flags.ack) = [x] := by
    rw [TcpLayerTopHandshakePreEstRxTrace.rxs_snoc_rx, List.filter_append]
    have h0 : (rxs inc.proto).filter
        (fun r => r.d.action == .process && r.seg.header.flags.ack) = [] := by
      rw [List.filter_eq_nil_iff]
      intro r hr hp
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      exact hnp r hr hp.1
    rw [h0]
    simp [hact, hackf]
  subst ha
  simp only [Fld.holds, synAckInc_agreed, synAckInc_entries, synAckInc_proto]
  intro _ _
  refine ⟨⟨cg, TcpLayerTopHandshakeEstRxTrace.congestionNow_estBurst _ _ _ _ _ _, hcgv⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show row.incarnation.agreed.send_mss.val ≤ row.incarnation.congestion.mss.val
    exact Nat.le_of_eq (by rw [hsm, hcong.2.2])
  · show row.incarnation.congestion.mss.val ≤
      min (synAckSpecAgreed c mss ws shift seg).sendMss
        (TcpEffect.deviceMss row.incarnation.ends.network deviceMtu).val -
      (match row.incarnation.agreed.stamps with | .On => 12 | .Off => 0)
    rw [hcong.2.2]
    exact synAck_smss_le h hrm
  · show row.incarnation.congestion.duplicate_acks.val ≥ 3 ↔ _
    rw [hcong.1, TcpLayerTopHandshakeEstRxTrace.dupAcks_estBurst _ _ x m rtt cg urg hacks]
    simp
  · intro _
    show row.incarnation.congestion.duplicate_acks.val = _
    rw [hcong.1, TcpLayerTopHandshakeEstRxTrace.dupAcks_estBurst _ _ x m rtt cg urg hacks]; simp
  · show row.incarnation.congestion.recovery = .Fast ↔ _
    rw [hcong.2.1, TcpLayerTopHandshakeEstRxTrace.inRecovery_estBurst _ _ x m rtt cg urg hacks, hle]
    simp
  · intro hr
    rw [TcpLayerTopHandshakeEstRxTrace.inRecovery_estBurst _ _ x m rtt cg urg hacks] at hr
    cases hr
  · intro ep hep
    rw [hle] at hep
    cases hep
  · refine ⟨fun hne => absurd hrpn hne, fun rp hrp' => ?_⟩
    rw [hrpn] at hrp'
    cases hrp'
  · show row.incarnation.has_rx_ack_window = true ↔ _
    rw [h.has_rx_ack_window, hfilt]
    simp
  · intro r hr
    rw [hfilt] at hr
    simp only [List.getLast?_singleton, Option.some.injEq] at hr
    subst hr
    show row.incarnation.last_rx_ack_window.val = _
    rw [h.last_rx_ack_window]
    exact hwin.symm
  · refine ⟨?_, ?_, ?_⟩
    · unfold rowPreviousLoss
      simp only [synAckInc_agreed, synAckInc_entries]
      rw [hle]
      show row.incarnation.send_cold.prev_loss_end = 0#u64
      rw [h.send_cold]
      exact hprev
    · dsimp only [rowAvoidanceHistory]
      intro _ _ _ _ _ _ y hy hlt
      rw [heq] at hy
      exact absurd (Nat.lt_of_le_of_lt hy hlt) (Nat.lt_irrefl _)
    · dsimp only [rowRepairHistory]
      intro i x0 _ _ _ hrep
      exfalso
      simp only [synAckInc_agreed, synAckInc_entries] at hrep
      unfold repairs at hrep
      rw [lossEpisode_none_none _ _ (fun e he => hnoloss' e (List.mem_of_mem_take he))] at hrep
      cases hrep

/-- `ecn_sync` after the `<SYN,ACK>` (RFC 3168 sections 6.1.1, 6.1.2): ECN is
on once our ECN-setup SYN met an ECN-setup SYN-ACK; no ECE is owed (the
`<SYN,ACK>` carries no honored CE, and none was owed in SYN-SENT); CWR and the
"reduced this window" test are the SYN-SENT log's; no ECE hold runs. -/
theorem synAck_ecn_sync {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg} {a' : Agreed}
    {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars} {urg : Option Nat}
    {c : conn.Conn Bf Rn} {mss : Option U16} {ws : Option U8}
    {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {shift : U8}
    {ack irs nxt ours smss : U64} {cg' : congestion.Congestion}
    {rtt' : fictionet_core.rtt.Tcp} {kact : Bool} {row : conn.Conn Bf Rn}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (hst : c.state = .SynSent)
    (h : TcpLayerTopHandshakeSynSentEstFacts.SynAckRowFacts bR bM eR eM c mss ws sack seg shift ack
      irs nxt ours smss cg' rtt' kact row)
    (hs : SynSentSnd c inc) (hnp : NoProc inc.proto)
    (hact : x.d.action = .process) (hackf : x.seg.header.flags.ack = true)
    (hsyn : x.seg.isSyn = true)
    (hmax : c.send.max.val = c.send.iss.val + 1)
    (hack : ack.val = c.send.iss.val + 1) (hackw : x.seg.header.ack = UInt32.ofNat ack.val)
    (hcn : congestionNow (entries inc.log) = none)
    (hce : x.d.ceHonored = false)
    (hece : c.ecn.ece_owed = false) (_hhold : c.ecn.timer_hold = false)
    (hflags : x.seg.isEcnSetupSynAck =
      (((seg.flags &&& arrive.ECE) != 0#u8) && !((seg.flags &&& arrive.CWR) != 0#u8))) :
    Fld.ecn_sync.holds deviceMtu lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
  have hft : HasFourTuple c.state := by rw [hst]; trivial
  have hnp' : NoProc (proj (entries inc.log)) := hnp
  have hold := rowMatchesInc_field hm .ecn_sync
  have hsyns := rowMatchesInc_field hm .syn_sent_syns
  simp only [Fld.holds] at hold hsyns
  obtain ⟨o1, -, -, o4, o5, o6, o7, -, o10, o11, o12⟩ := hold hft
  have hecn : row.incarnation.ecn = c.incarnation.ecn := h.ecn
  have hon : ∀ t ∈ txs inc.proto, t.seg.isEcnSetup = true → x.seg.isEcnSetup = true →
      row.incarnation.agreed.ecn = .On := by
    intro t ht hte hxe
    have hsynT : t.seg.isSyn = true := isSyn_of_isEcnSetup hte
    have hmemS : t.seg ∈ ourSyns inc.proto := by
      unfold ourSyns
      exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨t, ht, rfl⟩, hsynT⟩
    have hen := (hsyns hst t.seg hmemS).2.2.1
    rw [hte] at hen
    have hen' : c.ecn.enabled = .On := by
      revert hen
      cases c.ecn.enabled <;> simp
    rw [h.agreed]
    exact synAckAgreed_ecn_on _ _ _
      (Or.inr ⟨hen', by rw [← hflags]; exact isEcnSetupSynAck_of hxe hackf⟩)
  have hect : ectEver (inc.proto ++ [.received x]) = ectEver inc.proto := by
    unfold ectEver; rw [TcpLayerTopHandshakePreEstRxTrace.txs_snoc_rx]
  have hcwr : cwrPending a' (inc.proto ++ [.received x]) = cwrPending inc.agreed inc.proto := by
    have h1 : cwrPending a' (inc.proto ++ [.received x]) = cwrPending a' inc.proto := by
      unfold cwrPending
      rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append]
      rfl
    rw [h1, TcpLayerTopHandshakeSynSentAgreedEventCommon.cwrPending_agreed inc.agreed a' hnp]
  have he0 : eceOn inc.proto = false := by
    cases hh : eceOn inc.proto
    · rfl
    · have := (o4 (.inr hst)).mp hh
      rw [hece] at this
      cases this
  have he1 : eceOn (inc.proto ++ [.received x]) = false := by
    unfold eceOn at he0 ⊢
    rw [TcpLayerTopHandshakePreEstRxTrace.rxs_snoc_rx, List.foldl_append, he0]
    simp [hce]
  have hred := reducedThisWindow_synAck (a' := a') (m := m) (rtt := rtt) (cg := cg) (urg := urg)
    hnp hact hackf (by rw [hs.iss, hs.una]) hs.synAcked (by rw [hs.nxt, hs.una])
    (by rw [hackw, hs.una, hack, ofNat_succ]) hcn
  simp only [Fld.holds, synAckInc_agreed, synAckInc_proto, synAckInc_entries]
  intro _
  refine ⟨fun he => ?_, fun he => ?_, fun he _ => ?_, ?_, fun hp => ?_, fun hco he => ?_,
    fun hr => ?_, fun _ => ?_, ⟨fun hr => ?_, ?_, ?_⟩⟩
  · rw [hect] at he
    have h1 := o1 he
    show row.incarnation.agreed.ecn = .On
    rw [h.agreed]
    exact synAckAgreed_ecn_on _ _ _ (Or.inl h1)
  · simp only [ecnMayMark, TcpLayerTopHandshakePreEstRxTrace.txs_snoc_rx,
      TcpLayerTopHandshakeSynSentAgreedOk.peerSyns_snoc_syn hnp hact hsyn, List.any_cons,
      List.any_nil, Bool.or_false, Bool.and_eq_true] at he
    obtain ⟨t, ht, hte⟩ := List.any_eq_true.mp he.1.1.1
    exact hon t ht hte he.1.1.2
  · simp only [ecnRequired, TcpLayerTopHandshakePreEstRxTrace.txs_snoc_rx,
      TcpLayerTopHandshakeSynSentAgreedOk.peerSyns_snoc_syn hnp hact hsyn, List.any_cons,
      List.any_nil, Bool.or_false, Bool.and_eq_true] at he
    obtain ⟨t, ht, hte⟩ := List.any_eq_true.mp he.1
    have hxe : x.seg.isEcnSetup = true := by
      have h2 := he.2
      unfold Segment.isNonEcnSetup at h2
      rw [hsyn] at h2
      simpa using h2
    exact hon t ht hte hxe
  · intro _
    rw [he1]
    show false = true ↔ row.incarnation.ecn.ece_owed = true
    rw [hecn]
    have h0 : c.incarnation.ecn.ece_owed = false := hece
    simp [h0]
  · rw [hcwr] at hp
    show row.incarnation.ecn.cwr_owed = true
    rw [hecn]
    exact o5 hp
  · rw [hect] at he
    rw [hcwr]
    have h2 : row.incarnation.ecn.cwr_owed = true := hco
    rw [hecn] at h2
    exact o6 h2 he
  · have hu : row.incarnation.send.una = ack := by simp [h.send]
    have hde : TcpLayerTier1.eceDataEnd row.incarnation.send =
        TcpLayerTier1.eceDataEnd c.incarnation.send :=
      TcpLayerTier1.eceDataEnd_congr (by simp [h.send]) (by simp [h.send])
    have hr' : row.incarnation.send.una.val < row.incarnation.ecn.reduced_until.val ∨
        (TcpLayerTier1.eceDataEnd row.incarnation.send).val ≤ row.incarnation.ecn.reduced_until.val := hr
    rw [hu, hde, hecn] at hr'
    have hmax' : c.incarnation.send.max.val = c.incarnation.send.iss.val + 1 := hmax
    have hack' : ack.val = c.incarnation.send.iss.val + 1 := hack
    have hle := TcpLayerTier1.eceDataEnd_le_max c.incarnation.send
    have hru : (TcpLayerTier1.eceDataEnd c.incarnation.send).val ≤
        c.incarnation.ecn.reduced_until.val := by
      rcases hr' with h1 | h1
      · omega
      · exact h1
    rw [hred]
    exact o7 (Or.inr hru)
  · intro i x0 m0 hi hp _ _ _ cc hcc _ _
    exfalso
    by_cases hlt : i < (entries inc.log).length
    · rw [List.getElem?_append_left hlt] at hi
      exact TcpLayerTopHandshakeSynSentAgreedCongFns.notProc_of_getElem hnp' hi hp
    · by_cases hieq : i = (entries inc.log).length
      · subst hieq
        rw [show (entries inc.log ++ TcpLayerTopHandshakeEstRxTrace.estBurst Msg x m rtt cg urg).take
            (entries inc.log).length = entries inc.log by simp, hcn] at hcc
        cases hcc
      · rw [TcpLayerTopHandshakeEstRxTrace.estBurst_eq_cons,
          List.getElem?_append_right (by omega)] at hi
        obtain ⟨k, hk⟩ : ∃ k, i - (entries inc.log).length = k + 1 :=
          ⟨i - (entries inc.log).length - 1, by omega⟩
        rw [hk, List.getElem?_cons_succ] at hi
        have hre := TcpLayerTopHandshakeEstRxTrace.estTail_all_reaction (M := Msg) x.t rtt cg urg _
          (List.mem_of_getElem? hi)
        cases hre
  · -- the reduction window's offsets: the `<SYN,ACK>` records no reduction and sends nothing
    have hu : row.incarnation.send.una = ack := by simp [h.send]
    have hde : TcpLayerTier1.eceDataEnd row.incarnation.send =
        TcpLayerTier1.eceDataEnd c.incarnation.send :=
      TcpLayerTier1.eceDataEnd_congr (by simp [h.send]) (by simp [h.send])
    have hr' : row.incarnation.send.una.val < row.incarnation.ecn.reduced_until.val ∨
        (TcpLayerTier1.eceDataEnd row.incarnation.send).val ≤ row.incarnation.ecn.reduced_until.val := hr
    rw [hu, hde, hecn] at hr'
    have hmax' : c.incarnation.send.max.val = c.incarnation.send.iss.val + 1 := hmax
    have hack' : ack.val = c.incarnation.send.iss.val + 1 := hack
    have hle := TcpLayerTier1.eceDataEnd_le_max c.incarnation.send
    have hru : (TcpLayerTier1.eceDataEnd c.incarnation.send).val ≤
        c.incarnation.ecn.reduced_until.val := by
      rcases hr' with h1 | h1
      · omega
      · exact h1
    obtain ⟨off, hl, -, h3⟩ := o10 (Or.inr hru)
    have hlro : lastReductionOffset a'
        (entries inc.log ++ TcpLayerTopHandshakeEstRxTrace.estBurst Msg x m rtt cg urg) = some off := by
      rw [lastReductionOffset_estBurst a' _ x m rtt cg urg hcn,
        ← TcpLayerTopHandshakeSynSentAgreedCongFns.lastReductionOffset_eqA inc.agreed a' hnp']
      exact hl
    have hsn : sentNew a'
        (entries inc.log ++ TcpLayerTopHandshakeEstRxTrace.estBurst Msg x m rtt cg urg) =
        sentNew inc.agreed (entries inc.log) := by
      rw [TcpLayerTopHandshakeEstRxTrace.sentNew_estBurst,
        ← TcpLayerTopHandshakeSynSentAgreedCongFns.sentNew_eqA inc.agreed a' hnp']
    exact ⟨off, hlro, fun _ => Or.inl (by rw [hsn]; exact h3 hru), fun _ => by rw [hsn]; exact h3 hru⟩
  · -- The SYN acknowledgment preserves the reduction ceiling.
    have hmx : row.incarnation.send.max = c.incarnation.send.max := by simp [h.send]
    have hiss : row.send.iss = c.send.iss := by simp [h.send]
    change row.incarnation.ecn.reduced_until.val ≤ TcpLayerTier1.ecnReductionCeiling row.send
    rw [TcpLayerTier1.ecnReductionCeiling_congr hiss hmx, hecn]
    exact o11
  · -- the marker's cover: the `<SYN,ACK>` records no reduction, sends nothing and keeps the
    -- data end, ISS and `reduced_until`; the old row was SYN-SENT, so the old guard holds
    have hde : TcpLayerTier1.eceDataEnd row.incarnation.send =
        TcpLayerTier1.eceDataEnd c.incarnation.send :=
      TcpLayerTier1.eceDataEnd_congr (by simp [h.send]) (by simp [h.send])
    have hiss : row.incarnation.send.iss = c.incarnation.send.iss := by simp [h.send]
    intro _ off hoff
    rw [lastReductionOffset_estBurst a' _ x m rtt cg urg hcn,
      ← TcpLayerTopHandshakeSynSentAgreedCongFns.lastReductionOffset_eqA inc.agreed a' hnp'] at hoff
    rw [TcpLayerTopHandshakeEstRxTrace.sentNew_estBurst,
      ← TcpLayerTopHandshakeSynSentAgreedCongFns.sentNew_eqA inc.agreed a' hnp']
    have hcov := o12 (Or.inr hst) off hoff
    show off + (max (TcpLayerTier1.eceDataEnd row.incarnation.send).val
      (row.incarnation.send.iss.val + 1) - row.incarnation.ecn.reduced_until.val) ≤ _
    rw [hde, hiss, hecn]
    exact hcov

end

end TcpLayerTopHandshakeSynSentEstFields

#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_agreed_scaling_sync
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_agreed_sync
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_alive_sync
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_ts_sync
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_smss_le
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_cong_sync
#print axioms TcpLayerTopHandshakeSynSentEstFields.synAck_ecn_sync
