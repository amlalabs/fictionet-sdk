import FictionetLayerTcp
import TcpLayer.Lemmas.Start.KeyedStart
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Start.TcpNewInv
import TcpLayer.Lemmas.Cookie.Tag
import LayerDeferred
import TcpLayer.Top.Join.NamesStart
import TcpLayer.Top.Join.StrictMeets

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopStart TcpLayerTopJoin

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopAssembly

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! ## The 4 frozen phase interfaces -/

variable {M Bf Rn Rw Ow : Type}

/-- **Phase 1 (`Handshake`):**
Non-data/handshake/control/unmatched arrivals (`IsPhase1Arrival`) plus
`OpenActive`, `OpenPassive`, `Status`, and `Set` in `host_call`. -/
structure Phase1Handshake (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) : Prop where
  arrive_handshake : ∀ {s l h} (now : U64) (b : Bl),
    TcpTopRel mem laws config key cookieKey deviceMtu s l h →
    IsPhase1Arrival mem s b →
    ArriveObl mem laws config key cookieKey deviceMtu s l h now b
  call_open_active : ∀ {s l h} (now : U64) (row : Usize)
      (la : fictionet_core.addresses.Address) (lp : U16)
      (ra : fictionet_core.addresses.Address) (rp : U16) (data : Slice U8),
    TcpTopRel mem laws config key cookieKey deviceMtu s l h →
    CallObl mem laws config key cookieKey deviceMtu s l h now (.OpenActive row la lp ra rp, data)
  call_open_passive : ∀ {s l h} (now : U64) (row : Usize) (lp : U16)
      (bound : fictionet_interface_streams.tcp.TcpBound) (data : Slice U8),
    TcpTopRel mem laws config key cookieKey deviceMtu s l h →
    CallObl mem laws config key cookieKey deviceMtu s l h now (.OpenPassive row lp bound, data)
  call_status : ∀ {s l h} (now : U64) (nm : fictionet_interface_streams.tcp.TcpName)
      (data : Slice U8),
    TcpTopRel mem laws config key cookieKey deviceMtu s l h →
    CallObl mem laws config key cookieKey deviceMtu s l h now (.Status nm, data)
  call_set : ∀ {s l h} (now : U64) (nm : fictionet_interface_streams.tcp.TcpName)
      (setting : fictionet_interface_streams.tcp.TcpSetting) (data : Slice U8),
    TcpTopRel mem laws config key cookieKey deviceMtu s l h →
    CallObl mem laws config key cookieKey deviceMtu s l h now (.Set nm setting, data)

/-- **Phase 4 (`Timers`):**
`Layer.prepare` (`emit`, `unsent`, `deferred`, and quiet `none` with `CleanAt`,
`Due`, and `Finished`), `Layer.unblocked`, `Layer.wake` (`HostWakeEq` +
`Recoverable`), and `MeetsRfc.progress` (`rank`, `burst`). -/
structure Phase4Timers (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) : Prop where
  prepare_step : ∀ {s l h} (now : U64),
    TcpTopRel mem laws config key cookieKey deviceMtu s l h →
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let Rel := TcpTopRel mem laws config key cookieKey deviceMtu
    ∃ o s' es, m.LayerInst.prepare s now = ok (o, s') ∧
      Rel s' (l ++ es) h ∧ r.At (r.clock l now) es ∧
      (∀ hd, o = some hd → hd.len.val ≤ TcpProtoSpec.maxIpPayload ∧ True ∧
        OnTime r l es (r.clock l now) (r.clock l now) ∧
        (∀ out : Slice U8, out.length = hd.len.val →
          ∃ s'' out' es', m.LayerInst.emit s' now out = ok (s'', out') ∧ out'.length = hd.len.val ∧
            Rel s'' (l ++ es ++ es') (h ++ [.down (.unit hd.requested out'.val)]) ∧
            r.At (r.clock (l ++ es) now) es' ∧
            OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
        (∀ f : Nr, ∃ s'' es', m.LayerInst.unsent s' now f = ok s'' ∧
          Rel s'' (l ++ es ++ es') (h ++ [.down (.request hd.requested), .unsent f]) ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
        (∃ s'' es', m.LayerInst.deferred s' now = ok s'' ∧
          Rel s'' (l ++ es ++ es') h ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now))) ∧
      (o = none → OnTime r l es (r.clock l now + 1) (r.clock l now) ∧
        ((∃ s'', m.pull s' now = ok (.Nothing, s'')) →
          (∀ w : U64, m.LayerInst.wake s' = ok w → r.clock l now < w.val →
            ¬ r.Due (l ++ es) (r.clock l now)) ∧
          ∀ w : U64, m.LayerInst.wake s' = ok w → w.val = U64.max →
            r.Recoverable (l ++ es) (r.latest (l ++ es)) → r.Finished (l ++ es)))
  unblocked_step : ∀ {s l h},
    TcpTopRel mem laws config key cookieKey deviceMtu s l h →
    ∃ s', (tcpTakes mem).LayerInst.unblocked s = ok s' ∧
      TcpTopRel mem laws config key cookieKey deviceMtu s' l h
  wake_step : ∀ {s l h},
    TcpTopRel mem laws config key cookieKey deviceMtu s l h →
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    ∃ w : U64, (tcpTakes mem).LayerInst.wake s = ok w ∧
      (r.Recoverable l (r.latest l) → ∀ t, ¬ r.Recoverable l t → w.val ≠ U64.max ∧ w.val < t)
  progress_step :
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let Rel := TcpTopRel mem laws config key cookieKey deviceMtu
    ∃ (rank burst : Tcp M Bf Rn Rw Ow → Nat),
      (∀ {s l h} (now : U64) s', Rel s l h → m.pull s now = ok (.Taken, s') → rank s' < rank s) ∧
      (∀ {s l h} (now : U64) s', Rel s l h → m.pull s now = ok (.Nothing, s') → rank s' ≤ rank s) ∧
      (∀ {s l h} (now : U64) s', Rel s l h → m.LayerInst.prepare s now = ok (none, s') → rank s' ≤ rank s) ∧
      (∀ {s l h} (now : U64) s' s'' (w : U64),
        Rel s l h → m.LayerInst.prepare s now = ok (none, s') →
        m.pull s' now = ok (.Nothing, s'') →
        m.LayerInst.wake s' = ok w → w.val ≠ U64.max → r.clock l now < U64.max / 2 →
        r.clock l now < w.val ∧
          ∃ o'' s3, m.LayerInst.prepare s' w = ok (o'', s3) ∧
            (o''.isSome = true ∨ (∃ x s4, m.pull s3 w = ok (.Up x, s4)) ∨
              (∃ w'' s4, m.LayerInst.wake s3 = ok w'' ∧ w''.val = U64.max ∧
                m.pull s3 w = ok (.Nothing, s4)) ∨
              rank s3 < rank s')) ∧
      (∀ {s l h} (now : U64) hd s' out s'' out',
        Rel s l h → m.LayerInst.prepare s now = ok (some hd, s') →
        out.length = hd.len.val → m.LayerInst.emit s' now out = ok (s'', out') →
        burst s'' < burst s) ∧
      (∀ {s l h} (now : U64) hd s' f s'',
        Rel s l h → m.LayerInst.prepare s now = ok (some hd, s') →
        m.LayerInst.unsent s' now f = ok s'' →
        burst s'' < burst s)

/-! ## Top assembly theorem (`tcp_meets_rfc_of_phases`) -/

variable {M Bf Rn Rw Ow : Type}

/-- Given the 4 phase witnesses (`Phase1Handshake`, `Phase2Data`, `Phase3Close`,
`Phase4Timers`), `Tcp` constructed by `Tcp.new`, given its cookie key and put
on a device of IP MTU `deviceMtu` (`Tcp.set_device_mtu`), meets
`TcpProtoSpec.HostCalls` (`tcpHostFormStrict` at that MTU: no name the host still holds is refused a
RECEIVE) in `Machines.Calls.MeetsRfc` with the exact `#stack_shape`
Checks B1/B2/B3 & C1–C4 target statement! RECEIVE is a premise of its own (`receive`), over the
phases' relation with the names the host gave (`WithNames`). -/
theorem tcp_meets_rfc_of_phases
    (mem : memory.Memory M Bf Rn Rw Ow)
    (hBuf : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (hRuns : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst)
    (hRows : Machines.Storage.RowsLawful
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (hOwed : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (config : memory.Config) (arenas : memory.Arenas M Bf Rn Rw Ow)
    (key : Std.Array U8 32#usize) (s₀ : Tcp M Bf Rn Rw Ow)
    (start : Tcp.new mem config arenas key = ok (some s₀))
    (s₁ : Tcp M Bf Rn Rw Ow) (installed : TcpLayerTopStart.InstallsCookieKey mem s₀ s₁ cookieKey)
    (deviceMtu : Aeneas.Std.U32) (s₂ : Tcp M Bf Rn Rw Ow)
    (onDevice : Tcp.set_device_mtu mem s₁ deviceMtu = ok s₂)
    (range : deviceMtu = 0#u32 ∨ (68 ≤ deviceMtu.val ∧ deviceMtu.val ≤ 65535))
    (p1 : Phase1Handshake mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key cookieKey deviceMtu)
    (p2 : Phase2Data mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key cookieKey deviceMtu)
    (p3 : Phase3Close mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key cookieKey deviceMtu)
    (p4 : Phase4Timers mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key cookieKey deviceMtu)
    (receive : ReceiveMeets mem config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
      (WithNames mem (fun _ _ => False)
        (TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key cookieKey deviceMtu))
      (TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key cookieKey deviceMtu)) :
    ∃ Rel,
      Rel s₂ [] [] ∧
      MeetsRfc
        (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple
          mem)
        ({ call := fun s now q =>
             match q.1 with
             | .SendWritten nm _ urgent => do
               let (room, back) ← stream.Tcp.send_room mem s nm
               let s₁ := match room with
                 | none => back none
                 | some (a, b) =>
                   back (some (TcpProtoSpec.HostCalls.writtenOver a q.2.val,
                     TcpProtoSpec.HostCalls.writtenOver b (q.2.val.drop a.val.length)))
               let (ans, s') ← Tcp.host_call mem s₁ now (.SendWritten nm (Slice.len q.2) urgent)
               ok ((ans, []), s')
             | .ReceiveRead nm count => do
               let (a, b) ← stream.Tcp.readable mem s nm
               let (ans, s') ← Tcp.host_call mem s now (.ReceiveRead nm count)
               ok ((ans, a.val ++ b.val), s')
             | c => do
               let (ans, s') ← Tcp.host_call mem s now c
               ok ((ans, []), s')
           admits := fun _ _ => True } :
          Api (Tcp M Bf Rn Rw Ow)
            (fictionet_interface_streams.tcp.TcpHostCall × Slice U8)
            (fictionet_interface_streams.tcp.TcpHostAnswer × List U8))
        (TcpProtoSpec.HostCalls.tcpHostFormStrict config.receive_bytes deviceMtu key (tcpCookieTags cookieKey))
        TcpProtoSpec.HostCalls.tcpReading
        TcpProtoSpec.maxIpPayload
        TcpProtoSpec.HostCalls.tcpBack
        (fun _ _ => True)
        Rel
        (arrivalEvidence := some (TcpProtoSpec.HostCalls.tcpArrivalEvidence deviceMtu)) := by
  classical
  let laws : TcpStorageLaws mem := ⟨hBuf, hRuns, hRows, hOwed⟩
  refine ⟨WithNames mem (fun _ _ => False) (TcpTopRel mem laws config key cookieKey deviceMtu),
    ⟨(TcpLayerTopStart.tcp_new_inv_plus_keyed mem hBuf hRuns hRows hOwed config arenas key s₀ s₁
      start cookieKey deviceMtu installed s₂ onDevice range).toRel,
      .of_new hRows start installed onDevice⟩, ?_⟩
  refine meets_strict (laws := laws) (admits := fun _ _ => True) id (fun _ _ _ _ still => still) ?_ receive
  exact
    { kept := fun hRel => hRel.kept
      arrive := fun {s l h} now b hRel v6ev => by
        have hObl : ArriveObl mem laws config key cookieKey deviceMtu s l h now b := by
          by_cases h2 : IsPhase2Arrival mem s b
          · exact p2.arrive_data now b hRel h2
          · by_cases h3 : IsPhase3Arrival mem s b
            · exact p3.arrive_close_fin now b hRel h3 v6ev
            · exact p1.arrive_handshake now b hRel ⟨h2, h3⟩
        obtain ⟨a, s', ha, hh, hdisj⟩ := hObl
        rcases hdisj with ⟨es, hr, hat, hon, hhe, hrf⟩ | h2
        · exact ⟨a, s', ha, hh, Or.inl ⟨es, fun _ => hr, hat, hon, hhe, hrf⟩⟩
        · obtain ⟨hdone, howes, hctl, hrest⟩ := h2
          exact ⟨a, s', ha, hh, Or.inr ⟨hdone, howes, hctl, hrest⟩⟩
      call := fun now q admitted hRel => by
        rcases q with ⟨c, data⟩
        cases c with
        | OpenActive row la lp ra rp => exact p1.call_open_active now row la lp ra rp data hRel
        | OpenPassive row lp bound => exact p1.call_open_passive now row lp bound data hRel
        | SendWritten nm count urgent => exact p2.call_send now nm count urgent data hRel
        | ReceiveRead nm count => exact (admitted.2 ⟨nm, count, rfl⟩).elim
        | Close nm => exact p3.call_close now nm data hRel
        | Release nm => exact p3.call_release now nm data hRel
        | Abort nm => exact p3.call_abort now nm data hRel
        | Status nm => exact p1.call_status now nm data hRel
        | Set nm setting => exact p1.call_set now nm setting data hRel
      pull := fun now hRel => p3.pull_step now hRel
      header := fun rq _ => nomatch rq
      want := fun _ rq _ => nomatch rq
      prepare := fun now hRel => Machines.Calls.prepare_of_plain (sizedDown := fun _ _ => True)
        (fun _ h => h) (fun _ _ _ _ r => { r with kept := r.kept.deferred (fun _ => rfl) })
        (p4.prepare_step now hRel)
      unblocked := fun hRel => p4.unblocked_step hRel
      wake := fun hRel => p4.wake_step hRel
      progress := p4.progress_step }

#print axioms tcp_meets_rfc_of_phases

end TcpLayerTopAssembly
