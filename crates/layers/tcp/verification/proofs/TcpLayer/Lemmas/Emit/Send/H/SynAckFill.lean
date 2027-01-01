import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Emit.Send.Ctx
import TcpLayer.Lemmas.Emit.Send.SynAck
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Lemmas.Cookie.Tag

/-! # Row emit: the `<SYN,ACK>` clause of `SendRules` from `EmitSendCtx`

`synAck_of_ctx` is the `synAck` case of `TcpLayerTopEmitSendOk.sendOk_of_ctx`: it feeds
`TcpLayerTopEmitSendSynAck.syn_ack_clause` the facts in `C`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopEmitSendCtx
open TcpLayerTopTimersRowEmit (rowNet)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopEmitSendHSynAckFill

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {end1 : U64}

/-- The ACK bit on the wire is set exactly when the plan's flags carry `ACK`. -/
theorem ack_iff_of_ctx
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1) :
    seg.header.flags.ack = true ↔ (s'.built.plan.flags &&& arrive.ACK) ≠ 0#u8 := by
  rw [C.hack_bit]
  constructor
  · intro hb heq
    have hv := congrArg UScalar.val heq
    simp only [UScalar.val_and] at hv
    have h0 : (s'.built.plan.flags.val &&& arrive.ACK.val).testBit 4 = false := by
      rw [hv]; simp
    rw [Nat.testBit_and, hb] at h0
    exact absurd h0 (by rewrite [arrive.ACK_eq]; decide)
  · intro hne
    by_contra hf
    apply hne
    apply UScalar.eq_of_val_eq
    simp only [UScalar.val_and]
    have hA : arrive.ACK.val = 2 ^ 4 := arrive.ACK_val
    have hf' : s'.built.plan.flags.val.testBit 4 = false := by simpa using hf
    rw [hA, Nat.and_two_pow, hf']
    simp

theorem synAck_of_ctx
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1) :
    (emitTx s' row inc hd out' seg).seg.header.flags.syn = true →
      (emitTx s' row inc hd out' seg).seg.header.flags.ack = true →
        (peerSyn inc.proto).isSome = true ∧ (sndState inc.agreed inc.proto).synAcked = false ∧
          RcvNxtOk inc.agreed inc.proto (emitTx s' row inc hd out' seg).seg.header.ack := by
  have hwf := (C.hRows.slot_wf at_ row C.hslot).connected C.hft
  exact TcpLayerTopEmitSendSynAck.syn_ack_clause C.hrm0 C.hft C.hff C.hsyn (ack_iff_of_ctx C)
    C.hack C.ready.iss_una hwf.una_le_next C.ready.next_max

end TcpLayerTopEmitSendHSynAckFill
