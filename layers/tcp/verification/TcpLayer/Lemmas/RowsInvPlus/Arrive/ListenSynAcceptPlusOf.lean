import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Accept.ListenSynAcceptResult
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.AcceptSynStamps
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ObserveListenerIgnoredSegmentWith
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Effect.Conn.ChallengeLimitDefault

/-! # The carried relation after a passive-SYN accept

`recordsStep_of_listenSynAccept`: a listener at `at_` that accepts a SYN, with its exact
post-step witness and its accept facts (`ListenSynAcceptFacts`), is a records step: the
accepted row's records follow from the old witness's (`recordsInv_accept_syn`).
`tcpTopInvPlus_of_listenSynAccept` adds the step's relation and keeps the carried
relation. Neither asks which lookup chose the listener.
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

/-- A passive-SYN accept at a listener, with its exact post-step witness, is a records
step: the accepted row's records follow from the old witness's. -/
theorem recordsStep_of_listenSynAccept {s s' : Tcp M Bf Rn Rw Ow}
    {cs cs' : Nat → List (Inc Msg)} {l es : List (CallsEv Msg)}
    {at_ : Usize} {row : conn.Conn Bf Rn} {decoded : fictionet_proto_tcp.segment.Decoded}
    (rows : RowsInv mem laws config key s cs l)
    (selected : SlotSome mem s at_ row) (listens : row.state = .Listen)
    (witness : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ es)) cs' ∧
      RowsInv mem laws config key s' cs' (l ++ es) ∧
      NotBeforeInv mem laws s' cs' (l ++ es) ∧ DueInv mem laws s' cs' (l ++ es))
    (facts : ListenSynAcceptFacts mem s s' cs cs' l at_ row decoded) :
    RecordsStep mem laws config key s cs s' (l ++ es) := by
  obtain ⟨reads', rows', nb', due'⟩ := witness
  refine ⟨cs', reads', rows', nb', due', fun records => ?_⟩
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
    simp [conn.ChallengeLimit.DEFAULT_eq]
  have challengeZero : accepted.challenge.count = 0#u32 := by
    rw [challenge]
    rewrite [conn.ChallengeLimit.DEFAULT_eq]; rfl
  exact recordsInv_accept_syn records rows count other selected listens installed newCS
    otherCS run nzMss marker probe probeAt clean protoOld logNew protoNew (fun _ => ece) window
    challengeZero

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
    TcpTopInvPlus mem laws config key s' (l ++ es) h' :=
  TcpTopInvPlus.of_step rel (recordsStep_of_listenSynAccept rows.1 selected listens witness facts) rows.2

end TcpLayerTopRowsInvPlusArrive
