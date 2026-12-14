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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Handshake.EstRxTrace.AnyAbortCallEstBurst
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base
import TcpLayer.Lemmas.Handshake.SynSent.Est.Bare
import TcpLayer.Lemmas.Handshake.SynSent.Est.Facts.SynAckOfferedRowFacts
import TcpLayer.Lemmas.Handshake.SynSent.Est.Fields.SynAckAgreedSackSync
import TcpLayer.Lemmas.Handshake.SynSent.Est.Fields.SynAckEcnSync
import TcpLayer.Lemmas.Handshake.SynSent.Est.Fields.SynAckRxUrgentFloor
import TcpLayer.Lemmas.Handshake.SynSent.Est.Kept
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Lemmas.Cookie.NoRebuilt

/-! # SYN-SENT `<SYN,ACK>` to ESTABLISHED: the ten fields together

RFC 9293 section 3.10.7.3, SYN-SENT, fourth check, for a bare `<SYN,ACK>`:
`synAck_ten` gives the `hten` input of
`TcpLayerTopHandshakeSynSentEstBareRun.synAck_bare_run_rowMatchesInc` (every
field of `synAckTen`) from the field lemmas of
`TcpLayerTopHandshakeSynSentEstFields`, under the `Agreed` the `<SYN,ACK>`
fixes (`synAckSpecAgreed`). Its premises are the union of theirs.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopFrame
open TcpLayerTopHandshakeSynSentAgreedBase (NoProc)
open TcpLayerTopHandshakeSynSentEstKept (synAckInc)
open TcpLayerTopHandshakeSynSentEstFacts (SynAckRowFacts)
open TcpLayerTopHandshakeSynSentEstFields
open TcpLayerTopHandshakeSynSentEstBare (synAckTen)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopHandshakeSynSentEstTen

section
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- Every field of `synAckTen` of the ESTABLISHED row `row` a bare `<SYN,ACK>`
leaves (`SynAckRowFacts`), against the record after it. -/
theorem synAck_ten {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg} {a' : Agreed}
    {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars} {urg : Option Nat}
    {c : conn.Conn Bf Rn} {mss : Option U16} {ws : Option U8}
    {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {shift : U8}
    {ack irs nxt ours smss : U64} {cg' : congestion.Congestion}
    {rtt' : fictionet_core.rtt.Tcp} {kact : Bool} {row : conn.Conn Bf Rn}
    {dataRtt : fictionet_core.rtt.Tcp}
    -- the SYN-SENT row and its match
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (hst : c.state = .SynSent)
    (hs : SynSentSnd c inc)
    (hmax : c.send.max.val = c.send.iss.val + 1) (huna0 : c.send.una = c.send.iss)
    (htsb : c.send_cold.ts_bytes.val < 2147483648)
    (htsat : c.send_cold.ts_bytes_at.val ≤ c.now.val)
    (hprev : c.send_cold.prev_loss_end = 0#u64)
    (hece : c.ecn.ece_owed = false) (hhold : c.ecn.timer_hold = false)
    (hdata : fictionet_core.rtt.Tcp.begin_data c.incarnation.rtt = ok dataRtt)
    (hcfg : c.incarnation.rtt_config =
      { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64,
        maximum := some 60000#u64 })
    -- the native steps
    (h : SynAckRowFacts bR bM eR eM c mss ws sack seg shift ack irs nxt ours smss cg' rtt' kact row)
    (hack : ack.val = c.send.iss.val + 1)
    (hle : nxt.val ≤ row.recv.next.val)
    (hedge : row.recv.edge.val - nxt.val ≤ 1073741824)
    (hnext : row.recv.next.val = row.recv.irs.val + 1)
    (hfin : row.recv.fin = false) (hkf : keptPeerFin row = none)
    (heq : row.send.una = row.send.max)
    (hcgv : cg.cwnd = row.congestion.cwnd.val ∧ cg.ssthresh = row.congestion.ssthresh.val ∧
      cg.smss = row.congestion.mss.val)
    (hobs : (rtt = none ∧ row.rtt = dataRtt) ∨
      ∃ (r : Nat) (obs : RttSpec.Tcp.Sample)
        (valid : (RttProofs.config c.incarnation.rtt_config).Valid),
        rtt = some r ∧ obs.Eligible ∧ obs.acknowledgedAt - obs.sentAt = r ∧
        RttProofs.tcp row.rtt = RttSpec.FiniteTcp.observe
          ⟨RttProofs.config c.incarnation.rtt_config, valid⟩ (RttProofs.tcp dataRtt) obs)
    -- the log before the `<SYN,ACK>`
    (hnp : NoProc inc.proto)
    (hbytes : ∀ t, bytesSent inc.proto t = 0)
    (hsa0 : sentAcks inc.agreed inc.proto = [])
    (hno_loss : ∀ e ∈ entries inc.log, ∀ ti y, e ≠ Entry.lossDetected ti y)
    (hrp : ∀ rp, rtoRecoveryPoint inc.agreed (entries inc.log) = some rp →
      rp = UInt32.ofNat (c.send.iss.val + 1))
    (hcn : congestionNow (entries inc.log) = none)
    (hcont : RttSpec.Precision.ContainsEstimate (RttProofs.tcp c.incarnation.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate)
    -- the log after it
    (ha : a' = synAckSpecAgreed c mss ws shift seg)
    (hno : NoPendingEndpointObligations tcpEndpointConfig a'
      (entries inc.log ++ TcpLayerTopHandshakeEstRxTrace.estBurst Msg x m rtt cg urg)
      inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt))
    (hest : established a' (inc.proto ++ [.received x]) = true)
    (hacks : acksNew a' inc.proto x = true)
    -- the processed `<SYN,ACK>`
    (hact : x.d.action = .process) (hackf : x.seg.header.flags.ack = true)
    (hsyn : x.seg.isSyn = true)
    (htaken : x.taken = true) (hlen : x.seg.segLen = 1)
    (hq : x.d.queued = []) (hce : x.d.ceHonored = false)
    (hxt : x.t = c.now.val)
    (hws : OptionChoice x.seg.wsValues (ws.map (·.val)))
    (hsp : TcpSegmentRfc.isYes sack = x.seg.hasSackPermitted)
    (htsv : x.d.tsVal = seg.stamps.map (fun p => UInt32.ofNat p.1.val))
    (hlas : UInt32.ofNat nxt.val = x.seg.header.seq + 1)
    (hseqw : x.seg.header.seq = UInt32.ofNat row.recv.irs.val)
    (hackw : x.seg.header.ack = UInt32.ofNat ack.val)
    (hwin : x.seg.header.window.toNat = seg.window.val)
    (hflags : x.seg.isEcnSetupSynAck =
      (((seg.flags &&& arrive.ECE) != 0#u8) && !((seg.flags &&& arrive.CWR) != 0#u8)))
    (hts : seg.stamps.isSome = true → x.seg.tsValues ≠ []) :
    ∀ f ∈ synAckTen, f.holds deviceMtu lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
  intro f hf
  simp only [synAckTen, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact synAck_no_pending_obl (by exact_flag hno)
  · exact synAck_agreed_scaling_sync h hnp hact hsyn hws hts
  · exact synAck_agreed_sack_sync h hnp hact hsyn hsp
      (fun s hs => (hm.syn_sent_syns hst s hs).2.2.2.2.2)
  · exact synAck_agreed_sync h (hm.receive_mss_ok (by rw [hst]; trivial)) ha hnp hackf
  · exact synAck_ts_sync h hnp hact hsyn htsv hlas hxt hbytes htsb htsat hle hedge
  · exact synAck_cong_sync h (hm.receive_mss_ok (by rw [hst]; trivial)) ha hs hnp hact hackf hack hackw hacks hno_loss hrp hcgv hprev hwin heq
  · exact synAck_ecn_sync hm hst h hs hnp hact hackf hsyn hmax hack hackw hcn hce hece hhold hflags
  · exact synAck_alive_sync hm hst h hnp hact huna0 hxt
  · exact (synAck_rto_sync hm hst hnp hest hdata hcfg hcont hobs).1
  · exact synAck_karn_sync (synAck_karn_off hm hst h hmax hack) heq
  · exact synAck_rcv_sync hnp htaken hlen hq hsa0 hseqw hnext hfin hkf

end

end TcpLayerTopHandshakeSynSentEstTen

#print axioms TcpLayerTopHandshakeSynSentEstTen.synAck_ten
