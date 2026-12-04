import TcpLayer.Lemmas.Data.General.Proc.Host
import TcpLayer.Lemmas.Data.General.Go.TakesText
import TcpLayer.Lemmas.Data.General.Classify.Run
import TcpLayer.Lemmas.Data.General.OpenBranch
import TcpLayer.Lemmas.Data.General.Go.Text.Open
import TcpLayer.Lemmas.Data.General.Go.Text.Recv
import TcpLayer.Lemmas.Data.General.Go.Text.Urg
import TcpLayer.Lemmas.Data.EarlyAbove
import TcpLayer.Lemmas.Data.Arrive.Ack
import TcpLayer.Lemmas.Data.Proc.Burst
import TcpLayer.Lemmas.Data.General.Go.Reads
import TcpLayer.Lemmas.Data.User.Helpers
import TcpLayer.Lemmas.Data.General.Go.Ack.Seq
import TcpLayer.Lemmas.Handshake.Reclaim
import TcpLayer.Lemmas.Data.General.Go.Syns
import TcpLayer.Lemmas.Data.Arrive.Prep
import TcpLayer.Lemmas.Frame.Events
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Handshake.SynRecv.Specs
import TcpLayer.Lemmas.Data.General.Go.Ack.Snd.Row
import TcpLayer.Lemmas.Data.General.Env.Trace
import TcpLayer.Lemmas.Calls
import TcpLayer.Lemmas.Close.Arrive.Untaken
import TcpLayer.Lemmas.Data.General.Go.Text.Zero
import TcpLayer.Lemmas.Data.General.Go.Text.Bounds
import TcpLayer.Lemmas.Data.General.Go.Slice.Out
/-! # TcpLayerTopDataGeneralGo: the slice with the ports and the dispatch proved -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
set_option autoImplicit false

namespace TcpLayerTopDataGeneralGo

/-! ## The slice with the ports and the dispatch proved -/

/-- The ports of a record's last log with one more arrival `x` whose ports
are the pair's (`hfits`): every segment of the log is for the pair
(`hostReads_entries_ports_localAddr`), so `ConnectionPortsOk` holds. -/
theorem connectionPortsOk_snoc_rx {rb : Usize} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)} {nm : Nat} {inc : Inc Msg} {x : Rx}
    (hR : HostReads (tcpLocalConfigOf rb) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hnm : nm ∈ names (toHostLog l)) (hmem : inc ∈ cs nm)
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port) :
    ConnectionPortsOk (inc.proto ++ [.received x]) := by
  have hp_mem := TcpLayerTopRecoverable.hostReads_entries_ports_localAddr hR hnm inc hmem
  obtain ⟨net', -, -, htr0⟩ := (hR.1 nm hnm).2.2.2.2.2.2.2.2 inc hmem
  unfold ConnectionPortsOk; dsimp only
  have hall : ∀ q ∈ (inc.proto ++ [Event.received x]).filterMap (fun (e : Event) => match e with
      | .sent t => some (t.seg.header.srcPort, t.seg.header.dstPort)
      | .received r => some (r.seg.header.dstPort, r.seg.header.srcPort)
      | _ => none), q = (inc.pair.localSocket.port, inc.pair.remoteSocket.port) := by
    intro q hq
    obtain ⟨e, he, hfe⟩ := List.mem_filterMap.mp hq
    rcases List.mem_append.mp he with he | he
    · obtain ⟨en, hen, hev⟩ := List.mem_filterMap.mp he
      cases en with
      | sent s n =>
        simp [Entry.event?] at hev; subst hev
        simp only [Option.some.injEq] at hfe
        have h1 := hp_mem.1 s n hen; rw [← hfe, h1.1, h1.2.1]
      | received r m0 =>
        simp [Entry.event?] at hev; subst hev
        simp only [Option.some.injEq] at hfe
        have h1 := hp_mem.2 r m0 hen; rw [← hfe, h1.1, h1.2.1]
      | wire w =>
        simp [Entry.event?] at hev; subst hev
        have hsh := htr0.1 (.wire w) hen
        cases w <;> simp at hsh hfe
      | user _ uc =>
        cases uc <;> simp [Entry.event?] at hev
        subst hev; simp at hfe
      | _ => simp [Entry.event?] at hev
    · simp only [List.mem_singleton] at he; subst he
      simp only [Option.some.injEq] at hfe
      rw [← hfe, hfits.1, hfits.2]
  intro a ha b hb; rw [hall a ha, hall b hb]

section SliceTake

open TcpLayerTopDataProcText TcpLayerTopDataGeneralGoTextSpec TcpLayerTopDataGeneralGoTextRecv

open TcpLayerTopDataGeneralGoLog (procInc)

open TcpLayerSackInv (boardOf)

open TcpLayerTopDataRunsMem (boardSeqs)

open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow

open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify

/-- `goStep_slice_fresh` with the ports of the extended log
(`connectionPortsOk_snoc_rx`, from the arrival's ports `hfits`) and the
dispatch of the arrival to the row's TCB (`targetsRow_dispatch_tcb`) proved
from the invariant. -/
theorem goStep_slice_take {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    -- `GoStep`'s hypotheses this slice reads
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hrecv : Received net bts (.accept arv.segment))
    (hdec : fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded))
    (hsg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hbts : bts = tcpOcts bytes.val)
    (hrep : TcpSegmentRfc.Rep decoded.options arv.segment.options)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hingress : Lookup.discardsIngress arv = false)
    (hce : ce = true → arv.ce = true)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    -- the slice
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hfin0 : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hurg : arv.segment.header.flags.urg = false)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) arv.segment.header.ack = false)
    -- what `Tcp.take` furnishes and `GoStep` does not carry
    (hce_back : arv.ce = true → c.agreed.ecn = .On → ce = true)
    (hnet : network inc.pair = some net)
    (m : RecvMore) (hlocal : m.localAddress = net.localAddress)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (samp : Option UInt32)
    (hsamp : ∀ q sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf config.receive_bytes key).tsValue net arv.segment.header.dstPort
          arv.segment.header.srcPort c.now.val - v.2)
    (hfits : arv.segment.header.dstPort = inc.pair.localSocket.port ∧
      arv.segment.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hfresh : (tcpHostForm config.receive_bytes key).Recoverable l
        ((tcpHostForm config.receive_bytes key).clock l now) →
      ∀ idx r, inc.proto[idx]? = some (.received r) →
        needsAck inc.agreed (inc.proto.take idx) r = true →
        r.t + ackDelayMs ≤ (tcpHostForm config.receive_bytes key).clock l now →
        (∃ k tx, idx < k ∧ k < inc.proto.length ∧ inc.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc.agreed (inc.proto.take idx) r tx = true) ∨
        AckDeferredBelow l (slotRecordId at_ c) r)
    (hkeep : c'.agreed.stamps = .Off → c.karn.active = true → c'.karn.active = true) :
    ∃ c5 c6, arrive.Conn.arrive_text mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c5 sg bytes = ok c6 ∧ StageKeep c c5 ∧ c'.early = c6.early ∧
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c)
          (boardSeqs (boardOf ((runsLaw laws).view c6.early.rows) c6.early.len)) samp;
      let inc' := procInc inc [Entry.received x m];
      let t := (tcpHostForm config.receive_bytes key).clock l now;
      let l' := l ++ [procEv (slotRecordId at_ c) inc.pair x m];
      RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x ∧
      NoPendingEndpointObligations tcpEndpointConfig inc'.agreed
        (entries inc'.log) inc'.start.isReopened ∧
      (ProcRowOk mem laws config key s' l' at_ c' inc' → TcpLayerTopRowRecovery.RtoEst c' inc' →
      ProcOut mem laws config key s' cs l t at_ c c' init inc x m [] inc' none) := by
  have hkiss : TcpLayerTopDataGeneralGoTakesText.TextIss c := fun hn => absurd hest hn
  obtain ⟨hseg, hbytes, hdata, -⟩ := segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep
  have hmem : inc ∈ cs (slotRecordId at_ c) := by
    rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have hports : ∀ q, ConnectionPortsOk
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp)]) :=
    fun q => connectionPortsOk_snoc_rx hR hmatch0.in_names hmem ⟨hfits.1, hfits.2.1⟩
  have hact : ActiveRowInc mem laws s cs l at_ c inc :=
    ⟨hslot, (by rw [hest]; intro hh; cases hh), (by rw [hcs_nm]; simp), hmatch0⟩
  have hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair arv (.tcb inc.pair) :=
    TcpLayerTopDataArrivePrep.targetsRow_dispatch_tcb hR hact (by rw [hest]; trivial) arv hingress
  exact goStep_slice_fresh hrel hR hRows hslot hcs_nm hmatch0 env hnow hrecv hseg hdisc hce hrst hsyn hack hgo hrun hest hrfin hnoKept hfin0 hverd hurg hnoadv hce_back hbytes hdata hnet m hlocal hret samp hsamp (fun q => hports q) hfits hdispatch hfresh hkeep

end SliceTake

end TcpLayerTopDataGeneralGo
