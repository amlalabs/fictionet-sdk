import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Acks
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.Recv.Host
import TcpLayer.Lemmas.Data.General.Go.Slice.Out.GoStepSliceUrgent
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.Syns
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.Go.Text.Spec.NeZeroOfFlag
import TcpLayer.Lemmas.Data.General.Go.Urgent
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Proc.Row
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.HostBurst.InternalConnEvFlatMapEmpty
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.Proc.Text.TakeTextNofinEarlyNonemptySpec
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Cookie.NoRebuilt

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
set_option autoImplicit false

namespace TcpLayerTopDataGeneralGo

variable {cookieKey : Option TcpCookieKey}

open TcpLayerTopDataGeneralGoAdvReact (CrossingAckCompatible crossingAckCompatible_of_settled
  validTraceUntimed_snoc_process_open_compatible crossing_settlement_options)

section SliceOut

variable {cookieKey : Option TcpCookieKey}

open TcpLayerTopDataProcText TcpLayerTopDataGeneralGoTextSpec TcpLayerTopDataGeneralGoTextRecv

open TcpLayerTopDataGeneralGoLog (procInc)

open TcpLayerSackInv (boardOf)

open TcpLayerTopDataRunsMem (boardSeqs)

variable {M Bf Rn Rw Ow : Type}

/-- `GoStep`'s conclusion on the ESTABLISHED, accepted, pre-FIN slice whose
segment carries no URG and whose SEG.ACK is SND.UNA (no octet newly
acknowledged): the processed decision meets `RecvOk`, and the run's row `c'`
with the record's new last log `procInc inc [.received x m]` (no reaction,
no report) meets every clause of `ProcOut` but two, which it takes: the
per-slot clauses of the row (`ProcRowOk`) and the record's ACK deadlines
(`acks`). The branch is `hest`, `hrfin`, `hfin`, `hverd`, `hurg` and `hak`;
`hce_back`, `hbytes`, `hdata`, `hnet`, `hports`, `hlocal`, `hret`,
`hfits` and `hdispatch` are what `Tcp.take` furnishes and `GoStep` does not
carry. -/
theorem goStep_slice [noCookie : NoCookieKey cookieKey] {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    -- `GoStep`'s hypotheses this slice reads
    (hrel : TcpTopRel mem laws config key cookieKey s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now)
    (hrecv : Received net bts (.accept arv.segment))
    (hseg : SegRel sg arv.segment)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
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
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hdata : ∀ i, i < sg.text.val →
      arv.segment.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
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
    (hports : ∀ q, ConnectionPortsOk
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp)]))
    (hfits : arv.segment.header.dstPort = inc.pair.localSocket.port ∧
      arv.segment.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair arv (.tcb inc.pair))
    (hkeep : c'.agreed.stamps = .Off → c.karn.active = true → c'.karn.active = true) :
    ∃ c5 c6, arrive.Conn.arrive_text mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c5 sg bytes = ok c6 ∧ StageKeep c c5 ∧ c'.early = c6.early ∧
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c)
          (boardSeqs (boardOf ((runsLaw laws).view c6.early.rows) c6.early.len)) samp;
      let inc' := procInc inc [Entry.received x m];
      let t := (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now;
      let l' := l ++ [procEv (slotRecordId at_ c) inc.pair x m];
      RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x ∧
      NoPendingEndpointObligations tcpEndpointConfig inc'.agreed
        (entries inc'.log) inc'.start.isReopened (inc'.own.any Ev.isRebuilt) ∧
      (((tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).Recoverable l t →
        AckDeadlinesOkCalls l' (slotRecordId at_ c) inc'.agreed inc'.proto ∧
          ∀ idx r, inc'.proto[idx]? = some (.received r) →
            needsAck inc'.agreed (inc'.proto.take idx) r = true →
            r.t + ackDelayMs ≤ t →
            (∃ k tx, idx < k ∧ k < inc'.proto.length ∧ inc'.proto[k]? = some (.sent tx) ∧
              tx.t < r.t + ackDelayMs ∧ acksRx inc'.agreed (inc'.proto.take idx) r tx = true) ∨
            AckDeferredBelow l' (slotRecordId at_ c) r) →
      ProcRowOk mem laws config key cookieKey s' l' at_ c' inc' → TcpLayerTopRowRecovery.RtoEst c' inc' →
      ProcOut mem laws config key cookieKey s' cs l t at_ c c' init inc x m [] inc' none) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  have hkiss : TcpLayerTopDataGeneralGoTakesText.TextIss c := fun hn => absurd hest hn
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hsui := (hRows.syn_una_iss_sync at_ c hslot hft).2
  obtain ⟨c5, c6, h6, hk, -, hx, hcl, hncl⟩ :=
    goStep_slice_recv hRows hslot hmatch0 env hrecv hseg hdisc hce hrst hsyn hack hgo hrun hest
      hrfin hnoKept hfin0 hverd hce_back hbytes hdata samp hsamp
  have hearly : c'.early = c6.early := by
    by_cases h6c : c6.state = .Closed
    · rw [hcl h6c]
    · obtain ⟨u, -, hu⟩ := hncl h6c; rw [hu]
  refine ⟨c5, c6, h6, hk, hearly, ?_⟩
  intro x inc' t l'
  have hrecvx := hx.1
  have hxt : x.t = t := hnow
  -- `SND.ISS < SND.UNA` on an ESTABLISHED row.
  have hiu : c.send.iss.val < c.send.una.val := by
    have h1 := env.iss_le_una
    rcases Nat.lt_or_ge c.send.iss.val c.send.una.val with hlt | hge
    · exact hlt
    · have heq : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by omega)
      rcases hsui heq with h0 | h0 | h0 | h0 <;> rw [hest] at h0 <;> cases h0
  -- The host's times are at most the call's clock.
  have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ x.t := by
    intro ev hev te hte
    have h1 := hrel.clock_inv.host_time_le ev hev te hte
    have h2 : s.clock.val ≤ t := by
      rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
    rw [hxt]; omega
  have hurg' : (Flags.ofNat sg.flags.val).urg = false := by rw [← hseg.flags]; exact hurg
  obtain ⟨hgen, hends, hst', hncl', hnls, hnow', hdef, hrep, hadv⟩ :=
    go_slice_row (bufLaw laws) (runsLaw laws) (t := t) hk hest hx.2.2.2.2.2 hurg' hncl (by rw [hnow])
  have hmem : inc ∈ cs (slotRecordId at_ c) := by
    rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
  obtain ⟨hreads, hnp⟩ := go_slice_reads config.receive_bytes key net (bufLaw laws) (runsLaw laws) hR hRows.handOffs_complete
    hcs_nm env hmatch0 hest hiu hnet hrecvx rfl hsyn
    (by constructor <;> intro suppressed <;> cases suppressed) hurg
    (by rw [env.snd_una]; exact hnoadv) (hports _) htimeH hlocal hret
    hfits hdispatch
  have hnp' : NoPendingEndpointObligations tcpEndpointConfig inc'.agreed
      (entries inc'.log) inc'.start.isReopened (inc'.own.any Ev.isRebuilt) := by
    rw [show inc' = procInc inc [Entry.received x m] from rfl,
      TcpLayerTopDataGeneralGoLog.procInc_entries]
    exact (by exact_flag hnp)
  refine ⟨hrecvx, hnp', fun hacks hok est => ?_⟩
  refine
    { time := hxt
      rest_internal := fun e he => by cases he
      rest_reports := fun e he => by cases he
      rest_urgent := fun n hn => by cases hn
      reads := hreads
      carried := rfl
      syns := ?_
      acks := hacks
      gen := hgen
      ends := hends
      not_closed := hncl'
      not_listen := hnls
      now_le := hnow'
      deferred := hdef
      reports_none := fun _ => hrep
      reports_some := fun n hn => by cases hn
      advice := hadv
      ok := hok
      agreed := fun _ => rfl
      burst := burst_of_procInc inc x m (es := []) (fun _ he => nomatch he)
      rto_est := est
      karn_settle := TcpLayerTopDataGeneralGo.karn_settle_of_keep hkeep
      loss_una := TcpLayerTopDataGeneralGo.loss_una_of_procInc (fun _ _ h => nomatch h) }
  have hp : inc'.proto = inc.proto ++ [.received x] := by
    rw [show inc' = procInc inc (Entry.received x m :: []) from rfl,
      TcpLayerTopDataGeneralGoTextRecv.procInc_proto]
    simp [proj]
  rw [hp]
  exact TcpLayerTopDataGeneralGoSyns.syns_agree_append_quiet _ _
    (fun e he => by
      rw [List.mem_singleton] at he; subst he
      exact ⟨rfl, fun r hr => by cases hr; exact hsyn⟩)
    (hRows.all_syns_ws _ hmatch0.in_names inc hmem)

end SliceOut

section SliceFresh

variable {cookieKey : Option TcpCookieKey}

open TcpLayerTopDataProcText TcpLayerTopDataGeneralGoTextSpec TcpLayerTopDataGeneralGoTextRecv

open TcpLayerTopDataGeneralGoLog (procInc)

open TcpLayerSackInv (boardOf)

open TcpLayerTopDataRunsMem (boardSeqs)

open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow

open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify

variable {M Bf Rn Rw Ow : Type}

/-- `goStep_slice` with the ACK deadlines discharged by `go_slice_acks`
from the strict historic timing premise `hfresh` of the record's log before
the arrival: the slice's run meets `ProcOut` given the row's `ProcRowOk`. -/
theorem goStep_slice_fresh [noCookie : NoCookieKey cookieKey] {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    -- `GoStep`'s hypotheses this slice reads
    (hrel : TcpTopRel mem laws config key cookieKey s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now)
    (hrecv : Received net bts (.accept arv.segment))
    (hseg : SegRel sg arv.segment)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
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
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hdata : ∀ i, i < sg.text.val →
      arv.segment.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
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
    (hports : ∀ q, ConnectionPortsOk
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp)]))
    (hfits : arv.segment.header.dstPort = inc.pair.localSocket.port ∧
      arv.segment.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair arv (.tcb inc.pair))
    (hfresh : (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).Recoverable l
        ((tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now) →
      ∀ idx r, inc.proto[idx]? = some (.received r) →
        needsAck inc.agreed (inc.proto.take idx) r = true →
        r.t + ackDelayMs ≤ (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now →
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
      let t := (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now;
      let l' := l ++ [procEv (slotRecordId at_ c) inc.pair x m];
      RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x ∧
      NoPendingEndpointObligations tcpEndpointConfig inc'.agreed
        (entries inc'.log) inc'.start.isReopened (inc'.own.any Ev.isRebuilt) ∧
      (ProcRowOk mem laws config key cookieKey s' l' at_ c' inc' → TcpLayerTopRowRecovery.RtoEst c' inc' →
      ProcOut mem laws config key cookieKey s' cs l t at_ c c' init inc x m [] inc' none) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  have hkiss : TcpLayerTopDataGeneralGoTakesText.TextIss c := fun hn => absurd hest hn
  obtain ⟨c5, c6, h6, hk, he, hx⟩ := goStep_slice hrel hR hRows hslot hcs_nm hmatch0 env hnow hrecv hseg hdisc hce hrst hsyn hack hgo hrun hest hrfin hnoKept hfin0 hverd hurg hnoadv hce_back hbytes hdata hnet m hlocal hret samp hsamp hports hfits hdispatch hkeep
  refine ⟨c5, c6, h6, hk, he, ?_⟩
  intro x inc' t l'
  exact ⟨hx.1, hx.2.1,
    fun hok est => hx.2.2 (go_slice_acks hrel hR hRows hcs_nm hmatch0 hnow hfresh) hok est⟩

end SliceFresh
end TcpLayerTopDataGeneralGo
