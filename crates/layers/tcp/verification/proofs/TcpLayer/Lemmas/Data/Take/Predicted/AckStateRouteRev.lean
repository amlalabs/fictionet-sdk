import TcpLayer.Lemmas.Data.Take.Predicted.AckStateRev.SynReceived
import TcpLayer.Lemmas.Data.Take.Predicted.AckStateRev.FinWait1
import TcpLayer.Lemmas.Data.Take.Predicted.AckStateRev.CloseWait
import TcpLayer.Lemmas.Data.Take.Predicted.AckStateRev.Closing
import TcpLayer.Lemmas.Data.Take.Predicted.AckStateRev.LastAck
/-! # The pure-ACK branch outside ESTABLISHED, read backwards (`ack_state_route_rev`)

The converse of `ack_state_route`: when the take answers, `takeGeneral` from
a host that reads the same answers the same arrival, with a host equal up to
the flow table and the row table's representation. Where the branch declines,
the take is `takeGeneral` on the host it wrote the row back to. Where it
takes the ACK, its run (`TakePredictedStateAckRun`) made the steps
`arrive_open_general` makes, so `arrive_open_general` answers with no reply
(`arrive_open_general_ack_state`), so `takeGeneral` answers too
(`take_general_ack_state_total`), and `take_general_ack_state_run` reads
its row.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataGeneralDefs

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace TcpLayerTopDataTakePredictedStateAck

open TcpLayerArrive (ok_inj bind_ok_inv uscalar_lt_iff uscalar_le_iff)
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopDataTakePredictedHostAckState
open TcpLayerTopHandshakeDiscardedHelpers (be32_mod)

variable {M Bf Rn Rw Ow : Type}
variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

theorem ack_state_route_rev {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s1 : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hq : HostQueueInv mem laws s l)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (sy : Syns) (traffic : U8)
    (unmarked : TcpEffect.ceOf traffic = false) (now1 : U64)
    (hs1rows : s1.rows = s.rows) (hs1clk : s1.clock = now1)
    (hs1rep : s1.reports_owed = s.reports_owed) (hs1adv : s1.advice_owed = s.advice_owed)
    (d : fictionet_proto_tcp.segment.Decoded)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok d))
    (hge20 : Slice.len bytes >= 20#usize) (hge : 20 ≤ bytes.length)
    (w0 seq_wire ack_wire w3 w4 i1 i3 i4 : U32) (header_len : Usize)
    (hw0 : be32 bytes 0#usize = ok w0) (hseqw : be32 bytes 4#usize = ok seq_wire)
    (hackw : be32 bytes 8#usize = ok ack_wire) (hw3 : be32 bytes 12#usize = ok w3)
    (hw4 : be32 bytes 16#usize = ok w4)
    (hi1 : w0 >>> 16#i32 = ok i1) (hi3 : w3 >>> 28#i32 = ok i3) (hi4 : w3 >>> 16#i32 = ok i4)
    (hhlen : UScalar.cast .Usize i3 * 4#usize = ok header_len)
    (hdo_cases : UScalar.cast .Usize i3 = 5#usize ∨ UScalar.cast .Usize i3 = 8#usize)
    (hflg : UScalar.cast UScalarTy.U8 (i4 &&& 255#u32) &&&
        (arrive.SYN ||| arrive.RST ||| arrive.FIN ||| arrive.URG ||| arrive.ECE ||| arrive.CWR |||
          arrive.ACK) = arrive.ACK)
    (at_ : Usize) (row : conn.Conn Bf Rn) (back : Option (conn.Conn Bf Rn) → Rw)
    (hslot : SlotSome mem s1 at_ row) (hslot0 : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s1.rows at_ = ok (some row, back))
    (hfind : Tcp.find_for mem s1 net (UScalar.cast UScalarTy.U16 i1)
      (UScalar.cast UScalarTy.U16 (w0 &&& 65535#u32)) = ok (some at_))
    (hmatch : TcpLayerTopHandshakeSpecs.MatchesPeerConn row net (UScalar.cast UScalarTy.U16 i1)
      (UScalar.cast UScalarTy.U16 (w0 &&& 65535#u32)))
    (hst : AckState row.incarnation.state)
    (hw0v : w0.val = bytes.val[0]!.val * 16777216 + bytes.val[1]!.val * 65536 + bytes.val[2]!.val * 256 + bytes.val[3]!.val)
    (hi1v : i1.val = w0.val >>> (16#i32 : I32).toNat)
    (hsqm : (Wire.words16 [bytes.val[4]!, bytes.val[5]!, bytes.val[6]!, bytes.val[7]!]).sum % 65535 = seq_wire.val % 65535)
    (hakm : (Wire.words16 [bytes.val[8]!, bytes.val[9]!, bytes.val[10]!, bytes.val[11]!]).sum % 65535 = ack_wire.val % 65535)
    (hw3m : (Wire.words16 [bytes.val[12]!, bytes.val[13]!, bytes.val[14]!, bytes.val[15]!]).sum % 65535 = w3.val % 65535)
    (hw4m : (Wire.words16 [bytes.val[16]!, bytes.val[17]!, bytes.val[18]!, bytes.val[19]!]).sum % 65535 = w4.val % 65535)
    (hi3_eq : (UScalar.cast .Usize i3).val = bytes.val[12]!.val / 16)
    (hhl_val : header_len.val = (UScalar.cast .Usize i3).val * 4)
    (hck : TcpProtoSpec.checksumOk (TcpSegmentRfc.netOf net) (TcpSegmentRfc.tb bytes.val) = true)
    (hcnt1 : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows = ok n)
    {k : Option Arrived × Tcp M Bf Rn Rw Ow → Result (Arrived × Tcp M Bf Rn Rw Ow)}
    {T : Result (Arrived × Tcp M Bf Rn Rw Ow)}
    (hk_none : ∀ s2, k (none, s2) = TcpEffect.takeGeneral mem s2 net bytes sy traffic now1 deviceMtu)
    (hk_some : ∀ a s2, k (some a, s2) = (do
      let s3 ← TcpLayerFlow.afterPredicted mem s1 net (UScalar.cast UScalarTy.U16 i1)
        (UScalar.cast UScalarTy.U16 (w0 &&& 65535#u32)) at_ a s2
      ok (a, s3)))
    (htk : Std.bind (Tcp.take_predicted_state_ack mem { s1 with rows := back (some row) } at_ bytes now1) k = T) :
    ∀ arr sf, T = ok (arr, sf) →
      ∃ s0 sg, TcpObsEq mem s0 s1 ∧ TcpEffect.takeGeneral mem s0 net bytes sy traffic now1 deviceMtu = ok (arr, sg) ∧
        TcpObsEq mem { sf with flows := sg.flows } sg := by
  have hst' := hst
  rcases hst' with e | e | e | e | e
  · exact ack_state_route_rev_synReceived hRows hq net bytes sy traffic unmarked now1 hs1rows hs1clk hs1rep hs1adv d hdec hge20
        hge w0 seq_wire ack_wire w3 w4 i1 i3 i4 header_len hw0 hseqw hackw hw3 hw4 hi1 hi3 hi4 hhlen hdo_cases hflg at_
        row back hslot hslot0 hmut hfind hmatch hst e hw0v hi1v hsqm hakm hw3m hw4m hi3_eq hhl_val hck hcnt1 hk_none
        hk_some htk
  · exact ack_state_route_rev_finWait1 hRows hq net bytes sy traffic unmarked now1 hs1rows hs1clk hs1rep hs1adv d hdec hge20 hge
        w0 seq_wire ack_wire w3 w4 i1 i3 i4 header_len hw0 hseqw hackw hw3 hw4 hi1 hi3 hi4 hhlen hdo_cases hflg at_ row
        back hslot hslot0 hmut hfind hmatch hst e hw0v hi1v hsqm hakm hw3m hw4m hi3_eq hhl_val hck hcnt1 hk_none hk_some
        htk
  · exact ack_state_route_rev_closeWait hRows hq net bytes sy traffic unmarked now1 hs1rows hs1clk hs1rep hs1adv d hdec hge20 hge
        w0 seq_wire ack_wire w3 w4 i1 i3 i4 header_len hw0 hseqw hackw hw3 hw4 hi1 hi3 hi4 hhlen hdo_cases hflg at_ row
        back hslot hslot0 hmut hfind hmatch hst e hw0v hi1v hsqm hakm hw3m hw4m hi3_eq hhl_val hck hcnt1 hk_none hk_some
        htk
  · exact ack_state_route_rev_closing hRows hq net bytes sy traffic unmarked now1 hs1rows hs1clk hs1rep hs1adv d hdec hge20 hge
        w0 seq_wire ack_wire w3 w4 i1 i3 i4 header_len hw0 hseqw hackw hw3 hw4 hi1 hi3 hi4 hhlen hdo_cases hflg at_ row
        back hslot hslot0 hmut hfind hmatch hst e hw0v hi1v hsqm hakm hw3m hw4m hi3_eq hhl_val hck hcnt1 hk_none hk_some
        htk
  · exact ack_state_route_rev_lastAck hRows hq net bytes sy traffic unmarked now1 hs1rows hs1clk hs1rep hs1adv d hdec hge20 hge
        w0 seq_wire ack_wire w3 w4 i1 i3 i4 header_len hw0 hseqw hackw hw3 hw4 hi1 hi3 hi4 hhlen hdo_cases hflg at_ row
        back hslot hslot0 hmut hfind hmatch hst e hw0v hi1v hsqm hakm hw3m hw4m hi3_eq hhl_val hck hcnt1 hk_none hk_some
        htk

#print axioms ack_state_route_rev

end TcpLayerTopDataTakePredictedStateAck
