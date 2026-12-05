import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Accept.ListenSynAcceptResult
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.AcceptSynStamps
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ObserveListenerIgnoredSegmentWith
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple

/-! # The carried relation after a passive-SYN accept

`tcpTopInvPlus_of_listenSynAccept`: a listener at `at_` that accepts a SYN, with the
step's relation, its exact post-step witness and its accept facts
(`ListenSynAcceptFacts`), keeps the carried relation: the accepted row's records follow
from the old witness's (`recordsInv_accept_syn`). It does not ask which lookup chose
the listener.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeArriveListenSyn
open TcpLayerTopRowsInvPlus

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusArrive

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-- A passive-SYN accept at a listener keeps the carried relation. -/
theorem tcpTopInvPlus_of_listenSynAccept {s s' : Tcp M Bf Rn Rw Ow}
    {cs cs' : Nat → List (Inc Msg)} {l es : List (CallsEv Msg)} {h' : List LayerEv}
    {at_ : Usize} {row : conn.Conn Bf Rn} {decoded : fictionet_proto_tcp.segment.Decoded}
    (rows : RowsInvPlus mem laws config key s cs l)
    (selected : SlotSome mem s at_ row) (listens : row.state = .Listen)
    (rel : TcpTopRel mem laws config key s' (l ++ es) h')
    (witness : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ es)) cs' ∧
      RowsInv mem laws config key s' cs' (l ++ es) ∧
      NotBeforeInv mem laws s' cs' (l ++ es) ∧ DueInv mem laws s' cs' (l ++ es))
    (facts : ListenSynAcceptFacts mem s s' cs cs' l at_ row decoded) :
    TcpTopInvPlus mem laws config key s' (l ++ es) h' := by
  obtain ⟨reads', rows', nb', due'⟩ := witness
  obtain ⟨accepted, sg, ends, eff, tsOff, init, inc, inc', rx, more, run, count, other,
    installed, _, newCS, otherCS, clean, protoOld, logNew, protoNew, _, nzMss⟩ :=
    facts
  have runFields := (TcpLayerTopHandshakeListenSynTrace.accept_syn_with_estimator_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    (bufLaw laws) { row with now := eff } accepted decoded.options.mss decoded.options.window_scale
    decoded.options.sack_permitted sg ends eff listens run).1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    challenge, _, ece, _⟩ := runFields
  obtain ⟨probe, probeAt, marker, -⟩ := TcpLayerTopHandshakeListenSynTrace.accept_syn_retrans_and_repair
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    (bufLaw laws) { row with now := eff } accepted decoded.options.mss decoded.options.window_scale
    decoded.options.sack_permitted sg ends eff listens run
  have window : accepted.challenge.window_ms.val ≤ accepted.now.val := by
    rw [challenge]
    simp [conn.ChallengeLimit.DEFAULT]
  have challengeZero : accepted.challenge.count = 0#u32 := by
    rw [challenge]
    unfold conn.ChallengeLimit.DEFAULT; rfl
  have records' := recordsInv_accept_syn rows.2 rows.1 count other selected listens installed newCS
    otherCS run nzMss marker probe probeAt clean protoOld logNew protoNew (fun _ => ece) window
    challengeZero
  exact ⟨rel.kept, rel.clock_inv, rel.host_queue, ⟨cs', reads', ⟨rows', records'⟩, nb', due'⟩,
    rel.no_wire_close, rel.no_rtt_cleared, rel.open_first⟩

end TcpLayerTopRowsInvPlusArrive
