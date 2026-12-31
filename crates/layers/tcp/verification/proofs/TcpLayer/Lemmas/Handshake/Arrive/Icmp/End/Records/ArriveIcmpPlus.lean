import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import Endpoints
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.Over
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.End.Records.ArriveIcmpRecords
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs
open TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeHostLog
open TcpLayerTopHandshakeArriveDispatch
open TcpLayerTopHandshakeUserTrace
open TcpLayerTopHandshakeReclaim
open TcpLayerTopHandshakeIcmpTrace
open TcpLayerTopHandshakeIcmpSpecs
open TcpLayerTopHandshakeArriveIcmp
open TcpLayerTopRecoverable
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeArriveIcmpEnd

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
open TcpLayerScoreboard (ok_inj)

variable {M Bf Rn Rw Ow : Type}

/-- **The ICMP arrival over the carried relation.** Every ICMP error the layer is
passed up reaches a state related by `TcpTopInvPlus`: the arrival at the carried
witness, whose every reached state is a records step from it. -/
theorem arrive_icmp_receipt {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (p : U8) (e : fictionet_interface_datagrams.Errored (Slice U8))
    (carried : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) :
    TcpLayerTopArriveOver.ArriveOblOver mem config key cookieKey deviceMtu
      (fun next log crossings => TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key cookieKey deviceMtu next log crossings ∧
        TcpLayerTopJoin.ClearsWaits mem s next (log.drop l.length)) s l h now (.Upward (.Error p e)) := by
  obtain ⟨cs, reads, rows, notBefore, due, records⟩ := carried.witness_records
  exact TcpLayerTopArriveOver.ArriveOblOver.mono
    (fun _ _ _ hr => ⟨TcpLayerTopRowsInvPlus.TcpTopInvPlus.of_step hr.1 hr.2.1 records, hr.2.2⟩)
    (arrive_icmp_records now p e carried.toRel reads rows notBefore due records)

theorem arrive_icmp_plus {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (p : U8) (e : fictionet_interface_datagrams.Errored (Slice U8))
    (carried : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) :
    TcpLayerTopRowsInvPlus.ArriveOblPlus mem laws config key cookieKey deviceMtu s l h now (.Upward (.Error p e)) :=
  TcpLayerTopArriveOver.ArriveOblOver.mono (fun _ _ _ step => step.1) (arrive_icmp_receipt now p e carried)

#print axioms arrive_icmp_receipt
#print axioms arrive_icmp_plus

end TcpLayerTopHandshakeArriveIcmpEnd
