import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynSpec
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopInv
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeConnOps

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveTwAccept

open TcpLayerScoreboard (ok_inj bind_ok_inv)

/-! # Phase 3 (close): the accepted SYN, for any native run that produces its step facts

`TcpLayerTopHandshakeArriveListenSyn.arrive_transport_listen_syn` proves the
host relation after a listener accepts a SYN, starting from the facts of its
own native step. The listener reached after a TIME-WAIT timeout takes the SYN
in a different run (the second lookup after the timer close), which produces
the same facts. `listen_syn_accept_rel` is that proof from the step facts on.
-/

theorem ended_of_mem_init_linked' {b : Option (Conn Msg)} :
    ∀ (init : List (Inc Msg)) (last : Inc Msg),
      Linked b ((init ++ [last]).map Inc.toConn) →
      ∀ d ∈ init, ended d.proto = true
  | [], _, _, _, hd => by cases hd
  | a :: rest, last, hlk, d, hd => by
    simp only [List.cons_append, List.map_cons] at hlk
    rcases List.mem_cons.mp hd with rfl | hr
    · cases rest with
      | nil => simp [Linked, Follows] at hlk; exact hlk.1
      | cons b2 rest2 => simp [Linked, Follows] at hlk; exact hlk.1
    · cases rest with
      | nil => cases hr
      | cons b2 rest2 =>
        simp only [List.cons_append, List.map_cons, Linked] at hlk
        exact ended_of_mem_init_linked' (b2 :: rest2) last hlk.2 d hr

variable {M Bf Rn Rw Ow : Type}

/-- The accepted row has nothing in flight: SND.UNA = SND.MAX. -/
theorem accept_syn_una_max {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) {row row' : conn.Conn Bf Rn} {mss : Option U16} {ws : Option U8}
    {sp : fictionet_proto_tcp.segment.Permitted} {sg : arrive.Seg} {ends : conn.Ends} {eff : U64}
    (hacc : user.Conn.accept_syn
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := eff } mss ws sp sg ends eff = ok row') :
    row'.send.una = row'.send.max := by
  obtain ⟨actual, accepted, -, -, -, -, -, -, -, -, -, -, -, -, -, una, -, maxEq, -⟩ :=
    accept_syn_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) { row with now := eff } mss ws sp sg ends eff
  rw [hacc] at accepted
  have same : row' = actual := ok_inj accepted
  rw [same]
  exact una.trans maxEq.symm

end TcpLayerTopCloseArriveTwAccept
