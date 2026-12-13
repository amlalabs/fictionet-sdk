import TcpLayer.Lemmas.Handshake.Cookie.TraceFacts
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.AcceptSynShiftOn
import TcpLayer.Lemmas.Timers.Send.Rfc
import TcpLayer.Lemmas.Handshake.PreEstRxTrace.ValidTraceUntimedSnocRx

/-!
# The protocol log of a cookie open meets the RFC 9293 event rules

A record that opens from a SYN cookie logs the rebuilt <SYN> `r`, the
rebuilt <SYN,ACK> `s` and the <ACK> `y` (RFC 4987 §3.6). Its protocol log
`[r, s, y]` meets the event rules (`ValidTraceUntimed`) as an ordinary
passive open's does, segment by segment:

* `r` as the accept step takes a <SYN> in LISTEN
  (`TcpLayerTopHandshakeListenSynTrace.validTraceUntimed_listen_syn`);
* `s` as any segment sent (`TcpLayerTopTimersSendRfc.validTraceUntimed_snoc_sent`,
  with its `SendOk`);
* `y` as any segment received before the connection closes
  (`TcpLayerTopHandshakePreEstRxTrace.validTraceUntimed_snoc_rx`, with its
  `RecvOk`).

`cookie_open_valid`: that, from the decisions and facts each step takes.
The state facts of the log between the segments (not ended, no reset or
abort owed, not in LAST-ACK or TIME-WAIT, no bare <ACK> sent) follow from the
segments' shape (`Shape`).
-/

open Aeneas Aeneas.Std
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerCookieHost

open TcpLayerCookieTrace (Shape)

/-- **The protocol log of a cookie open meets the event rules.** -/
theorem cookie_open_valid (receiveBytes : Usize) (key : Std.Array U8 32#usize)
    (net : Network) (a : Agreed) {r : Rx} {s : Tx} {y : Rx}
    (sh : Shape r s y)
    -- The rebuilt <SYN>, as the accept step takes a <SYN> in LISTEN.
    (hq : r.d.queued = []) (hver : r.d.verdict = .accept) (hinv : r.d.invalidate = false)
    (hiw : r.d.inWindow = true) (hrtt : r.d.rttSampleTicks = none)
    (hre : r.d.rstEcho = none) (hce : r.d.ceHonored = false)
    (hrec : Received net r.bytes (.accept r.seg))
    (hdisc : discardsSyn r.arrival = false)
    (hloc_grp : net.localGroup = false)
    (hmss : SendMss net.version r.seg a.sendMss)
    (hts_opt : OptionChoice (r.seg.tsValues.map Prod.fst) r.d.tsVal)
    -- The rebuilt <SYN,ACK>, as a segment sent.
    (sPorts : (r.seg.header.dstPort, r.seg.header.srcPort) = (s.seg.header.srcPort, s.seg.header.dstPort))
    (sCap : ∀ cap, (tcpLocalConfigOf receiveBytes deviceMtu key).maxSndWndCap = some cap →
      (sndState a [.received r, .sent s]).maxWnd ≤ cap ∧ cap ≤ 65535 * 2 ^ maxShift)
    (sTime : r.t ≤ s.t)
    (sTs : a.tsOk = true → (txs [.received r, .sent s]).any
        (fun t => t.seg.tsValues.any (fun q => !t.seg.header.flags.rst || q.1 != 0)) = true →
      TsClockOk (tcpLocalConfigOf receiveBytes deviceMtu key).clock 0 (bytesSent [.received r, .sent s]) mslMs)
    (sIsn : IsnClockOk (tcpLocalConfigOf receiveBytes deviceMtu key).isnClock 0 ∧
      IsnKeyedOk (tcpLocalConfigOf receiveBytes deviceMtu))
    (sAgreed : AgreedOk net.version (tcpLocalConfigOf receiveBytes deviceMtu key).rcvShiftWanted
      [.received r, .sent s] a)
    (sSend : SendOk net (tcpLocalConfigOf receiveBytes deviceMtu key) a [.received r] s)
    -- The <ACK>, as a segment received.
    (yTime : r.t ≤ y.t ∧ s.t ≤ y.t)
    (yPorts : ConnectionPortsOk [.received r, .sent s, .received y])
    (yCap : ∀ cap, (tcpLocalConfigOf receiveBytes deviceMtu key).maxSndWndCap = some cap →
      (sndState a [.received r, .sent s, .received y]).maxWnd ≤ cap)
    (yAgreed : AgreedOk net.version (tcpLocalConfigOf receiveBytes deviceMtu key).rcvShiftWanted
      [.received r, .sent s, .received y] a)
    (yRecv : RecvOk net (tcpLocalConfigOf receiveBytes deviceMtu key) a [.received r, .sent s] y) :
    ValidTraceUntimed (tcpLocalConfigOf receiveBytes deviceMtu) key net 0 a [.received r, .sent s, .received y] := by
  have hsyn : r.seg.header.flags.syn = true := by rw [sh.r_flags]; rfl
  have hrst : r.seg.header.flags.rst = false := by rw [sh.r_flags]; rfl
  have hack : r.seg.header.flags.ack = false := by rw [sh.r_flags]; rfl
  have v1 := TcpLayerTopHandshakeListenSynTrace.validTraceUntimed_listen_syn (deviceMtu := deviceMtu) receiveBytes key net a r
    sh.r_taken hq hver hinv hiw hrtt hre hce hsyn hrst hack hrec hdisc hloc_grp hmss hts_opt
  have v2 := TcpLayerTopTimersSendRfc.validTraceUntimed_snoc_sent (tcpLocalConfigOf receiveBytes deviceMtu) key
    net 0 a [.received r] s v1
    (by
      intro z hz
      simp only [List.filterMap_cons, List.filterMap_nil, List.mem_singleton] at hz
      rw [hz]; exact sPorts)
    sCap (by intro ev hev; simp only [List.mem_singleton] at hev; subst hev; exact sTime)
    sTs (fun _ => sIsn)
    (fun bare => by rw [TcpLayerCookieTrace.bareAck_syn a _ (TcpLayerCookieTrace.s_syn sh)] at bare; cases bare)
    sAgreed
    (by simp [ended, withPrefix, withPrefixAux, sh.r_taken])
    (by simp [pendingAbort])
    (by simp [lastAck, ourFinSeq, txs, Event.tx?])
    (by simp [timeWait, ourFinAcked, ourFinSeq, txs, Event.tx?])
    sSend
  exact TcpLayerTopHandshakePreEstRxTrace.validTraceUntimed_snoc_rx (tcpLocalConfigOf receiveBytes deviceMtu) key
    net 0 a [.received r, .sent s] y v2
    (by
      intro ev hev
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl
      · exact yTime.1
      · exact yTime.2)
    (by simp [ended, withPrefix, withPrefixAux, awaitingRstClose, lastRxTx, sh.r_taken])
    (by simp [awaitingRstClose, lastRxTx])
    (by simp [pendingAbort, TcpLayerCookieTrace.s_rst sh])
    (by simp [lastAck, TcpLayerCookieTrace.ourFinSeq_rs sh])
    (TcpLayerCookieTrace.timeWait_rs a sh)
    yPorts yCap yAgreed yRecv

#print axioms cookie_open_valid

end TcpLayerCookieHost
