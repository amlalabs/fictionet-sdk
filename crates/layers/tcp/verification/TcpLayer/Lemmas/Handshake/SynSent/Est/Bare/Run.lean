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
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base
import TcpLayer.Lemmas.Handshake.SynSent.Est.Bare
import TcpLayer.Lemmas.Handshake.SynSent.Est.Facts.SynAckOfferedRowFacts
import TcpLayer.Lemmas.Handshake.SynSent.Est.Kept
import TcpLayer.Lemmas.Handshake.SynSent.Est.Row.TakeGeneralSynSentSynAckBare
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.SynAckOfferedReady
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.TakeGeneralSynSentSynAckText
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants

/-! # SYN-SENT `<SYN,ACK>` to ESTABLISHED: the bare row from the native run

RFC 9293 section 3.10.7.3, SYN-SENT, fourth check, for a `<SYN,ACK>` with no
URG, text or FIN ("otherwise, return"): `synAck_bare_run_rowMatchesInc` takes
a run of `arrive.Conn.arrive_syn_sent` through `synAck_after_facts` and
`synAck_offered_rowFacts` to `synAck_bare_rowMatchesInc`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopFrame
open TcpLayerTopHandshakeSynSentAgreedBase (NoProc)
open TcpLayerTopHandshakeSynSentEstKept (synAckInc)
open TcpLayerTopHandshakeSynSentEstBare

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentEstBareRun

section
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- From a run of `arrive_syn_sent` on the SYN-SENT row `c` (its SYN the only
octet sent, no peer FIN, no held runs, the early FIN marker at `FAR`) for a
bare `<SYN,ACK>` with an acceptable ACK, no RST and a nonzero effective send
MSS: no reply, the row `after` is ESTABLISHED, and it matches the record's
log after the `<SYN,ACK>` (`synAck_after_facts`, `synAck_offered_rowFacts`,
`synAck_bare_rowMatchesInc`). -/
theorem synAck_bare_run_rowMatchesInc {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {net : Network}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l es : List (CallsEv Msg)} {nm : Nat} {c after : conn.Conn Bf Rn} {inc : Inc Msg}
    {a' : Agreed} {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars}
    {urg : Option Nat}
    {mss : Option U16} {ws : Option U8} {sack : fictionet_proto_tcp.segment.Permitted}
    {seg : arrive.Seg} {bytes : Slice U8} {shift : U8} {ack : U64} {rep : arrive.Reply}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hst : c.state = .SynSent)
    (hsent : c.send.iss.val < c.send.max.val) (hmax1 : c.send.max.val ≤ c.send.iss.val + 1)
    (huna0 : c.send.una = c.send.iss) (maxLim : c.send.max.val < seq.LIMIT.val)
    (hearly0 : c.early.len = 0#usize) (hrbuf0 : c.recv_buffer.len = 0#usize)
    (hrfin0 : c.recv.fin = false)
    (far : c.incarnation.recv_cold.early_fin = seq.FAR)
    (hwf : RingWf lwB c.recv_buffer)
    (hvalid : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hbnd : (RttProofs.tcp c.incarnation.rtt).Bounded)
    (ackSet : ((seg.flags &&& arrive.ACK) != 0#u8) = true)
    (lifted : seq.lift_seq c.send.una seg.ack = ok ack)
    (good : ((ack <= c.send.iss) || (ack > c.send.max)) = false)
    (echoOk : TcpEffect.echoesUnsent c seg.stamps = false)
    (accepts : ((c.send.una < ack) && (ack <= c.send.max)) = true)
    (noRst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (room : ∀ v, arrive.Conn.send_mss_for bR bM eR eM { c with owes := true } mss
      (core.option.Option.is_some seg.stamps) = ok v → v ≠ 0#u64)
    (shiftOk : shift.val ≤ 14)
    (hlt : seg.text.val < 4294967296) (hfit : seg.at.val + seg.text.val ≤ bytes.length)
    (hrun : arrive.Conn.arrive_syn_sent bR bM eR eM c mss ws sack seg bytes shift = ok (rep, after))
    (hbare : TcpLayerTopHandshakeSynSentEstText.Textual seg = false)
    -- the log before the `<SYN,ACK>`
    (hnp : NoProc inc.proto)
    (hph : phase inc.agreed inc.proto = .synSent)
    (hfin0 : ourFinSeq inc.proto = none)
    (hrs : receivedStream (entries inc.log) = [])
    (hnoCong : ∀ j, congestionNow ((entries inc.log).take j) = none)
    -- the processed `<SYN,ACK>`
    (hact : x.d.action = .process) (hackf : x.seg.header.flags.ack = true)
    (hurg : x.seg.header.flags.urg = false)
    (htaken : x.taken = true) (hlen : x.seg.segLen = 1)
    (hackw : x.seg.header.ack = UInt32.ofNat ack.val)
    (hseq : x.seg.header.seq = UInt32.ofNat seg.seq.val)
    (hw : peerWindow x.seg 0 = (core.convert.num.FromU64U16.from seg.window).val)
    (hwin : UInt16.ofNat seg.window.val = x.seg.header.window)
    (hv : ValidTraceUntimed cfgOf secret net 0 a' (inc.proto ++ [.received x]))
    (hest : established a' (inc.proto ++ [.received x]) = true)
    -- SYN-SENT row facts (`SynSentFresh`), named
    (hackFar : c.timers.ack = seq.FAR)
    (hunack : c.recv.unacknowledged = 0#u8)
    (hsig : c.recv_cold.urgent_signaled = false)
    (hnoOwed : owedReplies inc.agreed inc.proto = [])
    -- the remaining establishment fields
    (hten : ∀ f ∈ synAckTen, f.holds deviceMtu lwB lwE (l ++ es) nm after (synAckInc inc a' x m rtt cg urg))
    (hres0 : c.incarnation.resend = conn.Resend.No) (hnext0 : c.send.next.val ≤ c.send.max.val) :
    rep = .None ∧ after.state = .Established ∧
      RowMatchesInc deviceMtu lwB lwE (l ++ es) nm after (synAckInc inc a' x m rtt cg urg) := by
  obtain ⟨rfl, heardRow, agreedRow, masked, acked, offered, irs, nxt, hheard, hirsv, hnxtv, hagree,
    hmasked, hack1, hacked, hoffered, -, markerKept, -, upper, stage, -⟩ :=
    TcpLayerTopHandshakeSynSentEstText.synAck_after_facts bR bM eR eM lwB lwE c mss ws sack seg
      bytes shift ack ackSet lifted good echoOk accepts noRst synSet room shiftOk hrfin0 hearly0 far hwf
      hlt hfit hrun
  have hafter : after = offered := by
    unfold TcpLayerTopHandshakeSynSentEstText.SynAckTextStage at stage
    rw [hbare] at stage
    exact stage
  subst hafter
  obtain ⟨ours, smss, cgN, rttN, kact, hf, -⟩ :=
    TcpLayerTopHandshakeSynSentEstFacts.synAck_offered_rowFacts bR bM eR eM c mss ws sack seg
      shift ack hst hmax1 good shiftOk hvalid hbnd lifted hheard hagree hmasked hack1 rfl hacked
      hoffered
      (fun v hv => room v (by rw [TcpEffect.send_mss_for_eq] at hv ⊢; exact hv))
  obtain ⟨-, edge, -, -, o_recv, -, -, -, -, -, -, -, -, -, -, o_early, o_rbuf, -⟩ :=
    TcpLayerTopHandshakeSynSentEstRow.synAck_offered_facts bR bM eR eM c mss ws sack seg shift ack
      shiftOk lifted hheard hagree hmasked hack1 rfl hacked hoffered
  have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  have hseqb : seg.seq.val < 4294967296 := by have := seg.seq.hBounds; simpa using this
  have hseqw : x.seg.header.seq = UInt32.ofNat irs.val := by
    rw [hseq, hirsv, hcyc]
    apply UInt32.toNat_inj.mp
    simp only [UInt32.toNat_ofNat']
    omega
  have hkf : keptPeerFin after = none := by
    have hef : after.recv_cold.early_fin.val = 18446744073709551615 := by
      show after.incarnation.recv_cold.early_fin.val = _
      rw [markerKept, far]; rewrite [seq.FAR_eq]; rfl
    have hed : after.recv.edge.val ≤ nxt.val + 65535 * 2 ^ 14 := upper
    have hpow : (65535 * 2 ^ 14 : Nat) = 1073725440 := rfl
    unfold keptPeerFin
    split
    · rename_i hc
      exfalso
      obtain ⟨-, -, h3⟩ := hc
      omega
    · rfl
  exact ⟨rfl, hf.state, synAck_bare_rowMatchesInc (hnoCong := hnoCong) hm hst hsent hmax1 huna0 maxLim hearly0 hrbuf0 hrfin0
    hf good o_recv o_early o_rbuf hnxtv hnp hph hfin0 hrs hact hackf hurg htaken hlen hackw hseqw
    hw hwin hv hest hackFar hunack hsig hnoOwed hkf hten (hres0 := hres0) (hnext0 := hnext0)⟩

end

end TcpLayerTopHandshakeSynSentEstBareRun

#print axioms TcpLayerTopHandshakeSynSentEstBareRun.synAck_bare_run_rowMatchesInc
