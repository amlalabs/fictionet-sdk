import TcpLayer.Lemmas.Handshake.Cookie.Compose.Hyps
import TcpLayer.Lemmas.Handshake.Cookie.Host.Valid
import TcpLayer.Lemmas.Handshake.Cookie.Valid.Wire
import TcpLayer.Lemmas.Handshake.Cookie.Valid.SynAckSend
import TcpLayer.Lemmas.Handshake.Cookie.Valid.Agreed
import TcpLayer.Lemmas.Handshake.Cookie.Valid.AckRecv
import TcpLayer.Lemmas.IsnKeyedTcp
import TcpLayer.Lemmas.Cookie.Advertised

/-!
# The protocol log of a seated cookie open meets the event rules

RFC 4987 §3.6: one `take_general` seats the connection a cookie <ACK>
confirms on a LISTEN row and gives the seated SYN-RECEIVED row the <ACK>.
The record logs the rebuilt <SYN> `r` (`synRx`), the rebuilt <SYN,ACK> `s`
(`synAckTx`, window 0, the seated row's receive MSS) and the <ACK> `y`
(`ackRx` on the seated row), with the agreement `seatAgreed` (the cookie's
MSS, no window scale, no Timestamps).

`seatValidHyp`: `[r, s, y]` meets `ValidTraceUntimed` for every context the
composed step builds (`SeatValidHyp`). It is
`TcpLayerCookieHost.cookie_open_valid` with:

* `r`: its octets received as it (`received_synRx`), no SYN IP discards
  (`discardsSyn_synRx`: it arrives as the <ACK> did, from a valid source),
  the cookie's MSS (`sendMss_synRx`), no Timestamps;
* `s`: `sendOk_synAck` (its MSS the device MSS, which with the header fits
  MMS_R: `deviceMss_add_twenty_le`), the agreement (`agreedOk_rs`), the ISN clock
  and key rules of `tcpLocalConfigOf` (`isnClockOk_tcp`, `isnKeyedOk_tcp`);
* `y`: `seat_ack_recvOk`, the agreement (`agreedOk_rsy`), the three on the
  <ACK>'s ports.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerCookieSeatedPremises TcpLayerCookieShape TcpLayerCookieCompose

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerCookieValid

/-- The seated row's receive MSS fits MMS_R: it is the device MSS, at most
what the device carries (`accept_syn_with_mtu` at the device MTU). -/
theorem seated_receiveMss_le {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32} {s0 : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {row : conn.Conn Bf Rn} {eff : U64} {sg : arrive.Seg}
    {ends : conn.Ends} {peerMss : U16} {peerIsn : U32} {accepted : conn.Conn Bf Rn} {ackOwed : Bool}
    {seatedRow : conn.Conn Bf Rn} {sent : U64}
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss peerIsn accepted ackOwed
      seatedRow sent) :
    (TcpEffect.cookieSynAckSent seatedRow sent eff).incarnation.agreed.receive_mss.val + 20 ≤
      tcpDeviceMms .v4 deviceMtu.val := by
  obtain ⟨start, -, -, heq⟩ := run.closed
  rw [heq]
  show accepted.agreed.receive_mss.val + 20 ≤ tcpDeviceMms .v4 deviceMtu.val
  rw [run.acceptedFacts.receiveMss]
  exact TcpLayerCookieAdvertised.deviceMss_add_twenty_le _ _ run.range

/-- **The protocol log of a seated cookie open meets the event rules.** -/
theorem seatValidHyp : SeatValidHyp := by
  intro M Bf Rn Rw Ow mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss peerIsn accepted free
    seatedRow sent nm inc net tag p si x q bytes sack sackLen ce reply c' ctx hrecv _hlocal _hopts
    _hroute hbcast hvalid hspec hgrp
  have sh := ctx.op.shape
  have hlm := seated_receiveMss_le ctx.run
  have hpm : peerMss.val < 65536 := by have := peerMss.hBounds; simpa using this
  have hmss := sendMss_synRx net.version eff.val net si x (UInt32.ofBitVec peerIsn.bv) peerMss.val hpm
  refine TcpLayerCookieHost.cookie_open_valid (config.receive_bytes nm) key net _ sh rfl rfl rfl rfl rfl rfl rfl
    (received_synRx _ _ _ _ _ _) (discardsSyn_synRx _ _ _ _ _ _ hbcast hvalid hspec) hgrp hmss rfl
    rfl (fun cap h => by simp [tcpLocalConfigOf] at h) (Nat.le_refl _) (fun h => by cases h)
    ⟨TcpLayerTopTimersRowEmitResidual.isnClockOk_tcp _ _,
      TcpLayerTopTimersRowEmitActive.isnKeyedOk_tcp _⟩
    (agreedOk_rs net.version _ _ sh hmss rfl rfl rfl rfl)
    (sendOk_synAck (config.receive_bytes nm) key net _ sh rfl rfl (by rw [sh.r_data]; decide)
      (synAckTx_ack _ _ _ _ _ _ _) ctx.run.range
      (by
        intro v hv
        rw [synAckTx_mssValues, List.mem_singleton] at hv
        subst hv
        have hmod : (UInt16.ofNat (TcpEffect.cookieSynAckSent seatedRow sent eff).incarnation.agreed.receive_mss.val).toNat ≤
            (TcpEffect.cookieSynAckSent seatedRow sent eff).incarnation.agreed.receive_mss.val := by
          have := TcpProtoSpec.HostCalls.tcpDeviceMms_le .v4 deviceMtu.val
          rw [UInt16.toNat_ofNat_of_lt' (by show _ < 65536; omega)]
        omega)
      rfl rfl rfl rfl rfl rfl rfl (encodes_synAckTx _ _ _ _ _)
      (by rw [synAckTx_length]))
    ⟨Nat.le_refl _, Nat.le_refl _⟩ ?_ (fun cap h => by simp [tcpLocalConfigOf] at h)
    (agreedOk_rsy net.version _ _ sh hmss rfl rfl rfl rfl)
    (seat_ack_recvOk ctx hrecv)
  -- the three segments are on the <ACK>'s ports
  dsimp only [ConnectionPortsOk]
  intro u hu v hv
  simp only [List.filterMap_cons, List.filterMap_nil, List.mem_cons, List.not_mem_nil, or_false] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> rfl

#print axioms seatValidHyp

end TcpLayerCookieValid
