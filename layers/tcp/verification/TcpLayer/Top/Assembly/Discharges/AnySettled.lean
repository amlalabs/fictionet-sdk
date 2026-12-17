import TcpLayer.Top.Assembly.Discharges.TcpMeetsRfcDischarged

/-! # The host over the form that asks nothing of a refused RECEIVE

`tcp_meets_rfc_any_settled`: `tcp_meets_rfc_discharged` read with every name settled, which is
`tcpHostForm`. It says less than the strict theorem, on the same relation. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopJoin
open TcpLayerTopRowsInvPlus (TcpTopInvPlus)

set_option autoImplicit false

namespace TcpLayerTopAssemblyDischarges

variable {M Bf Rn Rw Ow : Type}

/-- The release theorem as it was before RECEIVE was asked in full: `tcpHostForm` lets a host
refuse a RECEIVE on any name. `tcp_meets_rfc_discharged` asks more. -/
theorem tcp_meets_rfc_any_settled {cookieKey : Option (Std.Array U8 32#usize)}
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
    (s₁ : Tcp M Bf Rn Rw Ow)
    (installed : cookieKey.elim (s₁ = s₀)
      fun k => Tcp.set_cookie_key mem s₀ { seed := k } = ok s₁)
    (deviceMtu : Aeneas.Std.U32) (s₂ : Tcp M Bf Rn Rw Ow)
    (onDevice : Tcp.set_device_mtu mem s₁ deviceMtu = ok s₂)
    (range : deviceMtu = 0#u32 ∨ (68 ≤ deviceMtu.val ∧ deviceMtu.val ≤ 65535)) :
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
           admits := fun _ q => TcpProtoSpec.HostCalls.tcpAdmits deviceMtu q } :
          Api (Tcp M Bf Rn Rw Ow)
            (fictionet_interface_streams.tcp.TcpHostCall × Slice U8)
            (fictionet_interface_streams.tcp.TcpHostAnswer × List U8))
        (TcpProtoSpec.HostCalls.tcpHostForm config.receive_bytes deviceMtu key (cookieKey.map TcpLayerCookieTag.keyTag))
        TcpProtoSpec.HostCalls.tcpReading
        TcpProtoSpec.maxIpPayload
        TcpProtoSpec.HostCalls.tcpBack
        (fun _ _ => True)
        Rel
        (arrivalEvidence := some (TcpProtoSpec.HostCalls.tcpArrivalEvidence deviceMtu)) ∧
      (Machines.Storage.PlacesLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst →
        (∀ s l h at_ row r s', Rel s l h →
          (∃ lay, memory.layout config = ok lay ∧
            memory.row_fits mem.coreconvertAsRefSelf_BufferSliceU8Inst
              mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
              mem.coreconvertAsMutSelf_RunsSliceRunInst row lay = ok true) →
          Tcp.seat mem s at_ row = ok (r, s') → Rel s' l h) ∧
        (∀ s l h at_ o s', Rel s l h → Tcp.unseat mem s at_ = ok (o, s') →
          ∃ es, Rel s' (l ++ es) h ∧
            (TcpProtoSpec.HostCalls.tcpHostForm config.receive_bytes deviceMtu key (cookieKey.map TcpLayerCookieTag.keyTag)).At
              ((TcpProtoSpec.HostCalls.tcpHostForm config.receive_bytes deviceMtu key (cookieKey.map TcpLayerCookieTag.keyTag)).latest l) es ∧
            OnTime (TcpProtoSpec.HostCalls.tcpHostForm config.receive_bytes deviceMtu key (cookieKey.map TcpLayerCookieTag.keyTag)) l es
              ((TcpProtoSpec.HostCalls.tcpHostForm config.receive_bytes deviceMtu key (cookieKey.map TcpLayerCookieTag.keyTag)).latest l)
              ((TcpProtoSpec.HostCalls.tcpHostForm config.receive_bytes deviceMtu key (cookieKey.map TcpLayerCookieTag.keyTag)).latest l))) := by
  have installs : TcpLayerTopStart.InstallsCookieKey mem s₀ s₁ cookieKey := by
    cases cookieKey <;> exact installed
  rw [← tcpCookieTags_eq_map]
  let laws : TcpStorageLaws mem := ⟨hBuf, hRuns, hRows, hOwed⟩
  refine ⟨WithNames mem (fun _ _ => True) (TcpTopInvPlus mem laws config key cookieKey deviceMtu),
    ⟨TcpLayerTopStart.tcp_new_inv_plus_keyed mem hBuf hRuns hRows hOwed config arenas key
      s₀ s₁ start cookieKey deviceMtu installs s₂ onDevice range, .of_new hRows start installs onDevice⟩,
    tcp_meets_rfc_strict laws config key fun _ _ _ _ still => still,
    fun places => ⟨fun _ _ _ _ _ _ _ rel fits run =>
      ⟨TcpLayerSeat.seat_keeps places rel.1 fits run, rel.2.of_seat places run⟩, ?_⟩⟩
  intro s l h at_ o s' rel run
  obtain ⟨es, after, atTime, onTime⟩ := withNames_unseat places (fun _ _ _ _ still => still) rel run
  rw [strict_latest] at atTime onTime
  exact ⟨es, ⟨after.1, after.2.mono fun _ _ _ => trivial⟩, atTime, fun recoverable =>
    form_recoverable_weaken (onTime (form_recoverable_strict recoverable (rel.2.mono fun _ _ => .inl).refused))⟩

#print axioms tcp_meets_rfc_any_settled

end TcpLayerTopAssemblyDischarges
