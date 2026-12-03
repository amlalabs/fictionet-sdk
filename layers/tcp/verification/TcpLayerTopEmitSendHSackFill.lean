import TcpLayerTopEmitSendCtx

/-! # Row emit: the SACK-block and held clauses of `SendRules`

`held_of_ctx` is the held-octet clause of `TcpProtoSpec.SendRules` for the emitted
transmission: `emitSendLocal` reads `held` off the receive queue, so it holds with no premise.

`sackBlocks_of_ctx` is the SACK-option clause (RFC 2018 §4, §8). Not proved: false as typed.
Run `layers/tcp/tests/falsify_sack_first_block.rs`: five octets with FIN at RCV.NXT+10 are held
and the FIN kept at RCV.NXT+15; then five octets at RCV.NXT+20 (window 65535, taken) are the
newest segment (`sackTrigger`: firstSeq RCV.NXT+20, len 5, advancedAck false). `hold_early`
drops them (`fin_room`) without moving `recv_cold.early_last`, and the ACK goes out with the one
block [RCV.NXT+10, RCV.NXT+15). `SackOptionOk` needs RCV.NXT+20 in the first block (first-block
rule), and the D-SACK arm needs the block inside RCV.NXT+20..+25: neither holds. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopEmitSendCtx
open TcpLayerTopTimersRowEmit (rowNet)

set_option autoImplicit false

namespace TcpLayerTopEmitSendHSackFill

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {end1 : U64}

/-- The held clause of `SendRules`: every octet the emitted segment's witness holds is queued
above RCV.NXT and is not the peer's FIN. -/
theorem held_of_ctx
    (_C : EmitSendCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg end1) :
    ∀ (y : UInt32), (emitTx s' row inc hd out' seg).loc.held y = true →
      ∃ q, receiveState inc.agreed inc.proto = some q ∧ y ∈ q.queued ∧ q.fin ≠ some y :=
  TcpLayerTopTimersRowEmitInputs.emitSendLocal_held_ok inc.agreed inc.proto row
    s'.built.plan.seq seg

/-- The SACK-block clause of `SendRules` (RFC 2018 §4, §8). Not proved: see the module note. -/
theorem sackBlocks_of_ctx
    (C : EmitSendCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg end1) :
    ∀ bs ∈ (emitTx s' row inc hd out' seg).seg.sackValues,
      established inc.agreed inc.proto = true ∧
        (emitTx s' row inc hd out' seg).seg.header.flags.ack = true ∧
          (emitTx s' row inc hd out' seg).seg.header.flags.syn = false ∧
            (emitTx s' row inc hd out' seg).seg.header.flags.rst = false ∧
              (match peerSyn inc.proto with
                | some ps => ps.seg.hasSackPermitted = true
                | none => False) ∧
                SackOptionOk
                  { held := (emitTx s' row inc hd out' seg).loc.held,
                    trigger := sackTrigger inc.agreed inc.proto,
                    priorHeld := sackPriorQueued inc.agreed inc.proto }
                  (emitTx s' row inc hd out' seg).seg.header.ack bs := by
  sorry

end TcpLayerTopEmitSendHSackFill
