import TcpLayer.Lemmas.Handshake.Cookie.Probe.Ctx
import TcpLayer.Lemmas.Handshake.Cookie.Compose.Choice
import TcpLayer.Lemmas.Handshake.Cookie.Probe.Recv
import TcpLayer.Lemmas.Handshake.Cookie.Host.Valid
import TcpLayer.Lemmas.Handshake.Cookie.Valid.Wire
import TcpLayer.Lemmas.Handshake.Cookie.Valid.SynAckSend
import TcpLayer.Lemmas.Handshake.Cookie.Valid.Agreed
import TcpLayer.Lemmas.Handshake.Cookie.Valid.ReceiveMss
import TcpLayer.Lemmas.IsnKeyedTcp

/-!
# The event rules of a seated probe's protocol log

RFC 4987 §3.6 with RFC 9293 §3.10.7.4: the record's protocol log after a
seated window probe is the rebuilt <SYN> (`synRx`) and <SYN,ACK>
(`synAckTx`) at the probe's ISN, then the probe (`probeRx` on the seated
row), and it meets the event rules (`ValidTraceUntimed`).

`probe_valid` is the counterpart of `TcpLayerCookieCompose.SeatValidHyp`
(`Valid/Seat.lean`, `Valid/Wire.lean`, `Valid/AckRecv.lean`): the first two
entries are the ones the <ACK> case logs, at the probe's ISN; the third is the
probe, which the record answers with an <ACK> without processing it.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerCookieSeatedPremises TcpLayerCookieCompose

set_option autoImplicit false

namespace TcpLayerCookieProbe

variable {M Bf Rn Rw Ow : Type}

/-- **The probe's protocol log meets the event rules.** -/
theorem probe_valid {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
    {deviceMtu : Aeneas.Std.U32}
    {s0 : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {at_ : Usize}
    {row : conn.Conn Bf Rn} {eff : U64} {sg : arrive.Seg} {ends : conn.Ends} {peerMss : U16} {peerIsn : U32}
    {accepted : conn.Conn Bf Rn} {free : U64} {seatedRow : conn.Conn Bf Rn} {sent : U64} {nm : Nat}
    {inc : Inc Msg} {net : Network} {tag : Cookie.Tag} {p : Pair Address}
    {si : SegmentIn} {x : Segment} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ce : Bool}
    {c' : conn.Conn Bf Rn}
    (ctx : ProbeCtx mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss peerIsn accepted
      free seatedRow sent nm inc net tag
      (TcpEffect.cookieSynAckSent seatedRow sent eff).incarnation.agreed.receive_mss.val p
      (seatAgreed peerMss.val)
      (synRx eff.val net si x (UInt32.ofBitVec peerIsn.bv) peerMss.val) si.ip
      (synAckTx eff.val net x (UInt32.ofBitVec peerIsn.bv)
        (TcpEffect.cookieSynAckSent seatedRow sent eff).incarnation.agreed.receive_mss.val)
      (seatSm net (entries inc.log))
      (probeRx (TcpEffect.cookieSynAckSent seatedRow sent eff) eff.val si x [])
      bytes sack sackLen ce c')
    (received : Received net si.bytes (.accept x))
    (_local_ : si.ip.localAddress = net.localAddress) (_noOptions : si.ip.ipOptions = [])
    (_noRoute : si.facts.returnRoute = none) (unicast : si.facts.broadcastDestination = false)
    (srcValid : si.facts.sourceValid = true) (srcSpec : si.facts.sourceUnspecified = false)
    (localGroup : net.localGroup = false) :
    ValidTraceUntimed (tcpLocalConfigOf (config.receive_bytes nm) deviceMtu) key net 0 (seatAgreed peerMss.val)
      [.received (synRx eff.val net si x (UInt32.ofBitVec peerIsn.bv) peerMss.val),
       .sent (synAckTx eff.val net x (UInt32.ofBitVec peerIsn.bv)
         (TcpEffect.cookieSynAckSent seatedRow sent eff).incarnation.agreed.receive_mss.val),
       .received (probeRx (TcpEffect.cookieSynAckSent seatedRow sent eff) eff.val si x [])] := by
  have sh := ctx.op.shape
  have hlm := TcpLayerCookieValid.seated_receiveMss_le ctx.run
  have hpm : peerMss.val < 65536 := by have := peerMss.hBounds; simpa using this
  have hmss := TcpLayerCookieValid.sendMss_synRx net.version eff.val net si x (UInt32.ofBitVec peerIsn.bv)
    peerMss.val hpm
  refine TcpLayerCookieHost.cookie_open_valid (config.receive_bytes nm) key net _ sh rfl rfl rfl rfl rfl rfl rfl
    (TcpLayerCookieValid.received_synRx _ _ _ _ _ _)
    (TcpLayerCookieValid.discardsSyn_synRx _ _ _ _ _ _ unicast srcValid srcSpec) localGroup hmss rfl
    rfl (fun cap h => by simp [tcpLocalConfigOf] at h) (Nat.le_refl _) (fun h => by cases h)
    ⟨TcpLayerTopTimersRowEmitResidual.isnClockOk_tcp _ _,
      TcpLayerTopTimersRowEmitActive.isnKeyedOk_tcp _⟩
    (TcpLayerCookieValid.agreedOk_rs net.version _ _ sh hmss rfl rfl rfl rfl)
    (TcpLayerCookieValid.sendOk_synAck (config.receive_bytes nm) key net _ sh rfl rfl (by rw [sh.r_data]; decide)
      (TcpLayerCookieValid.synAckTx_ack _ _ _ _ _ _ _) ctx.run.range
      (by
        intro v hv
        rw [TcpLayerCookieValid.synAckTx_mssValues, List.mem_singleton] at hv
        subst hv
        have hmod : (UInt16.ofNat (TcpEffect.cookieSynAckSent seatedRow sent eff).incarnation.agreed.receive_mss.val).toNat ≤
            (TcpEffect.cookieSynAckSent seatedRow sent eff).incarnation.agreed.receive_mss.val := by
          have := TcpProtoSpec.HostCalls.tcpDeviceMms_le .v4 deviceMtu.val
          rw [UInt16.toNat_ofNat_of_lt' (by show _ < 65536; omega)]
        omega)
      rfl rfl rfl rfl rfl rfl rfl (TcpLayerCookieValid.encodes_synAckTx _ _ _ _ _)
      (by rw [TcpLayerCookieValid.synAckTx_length]))
    ⟨Nat.le_refl _, Nat.le_refl _⟩ ?_ (fun cap h => by simp [tcpLocalConfigOf] at h)
    (TcpLayerCookieValid.agreedOk_rsy net.version _ _ sh hmss rfl rfl rfl rfl)
    (probe_recvOk ctx received)
  -- the three segments are on the probe's ports
  dsimp only [ConnectionPortsOk]
  intro u hu v hv
  simp only [List.filterMap_cons, List.filterMap_nil, List.mem_cons, List.not_mem_nil, or_false] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> rfl

#print axioms probe_valid

end TcpLayerCookieProbe
