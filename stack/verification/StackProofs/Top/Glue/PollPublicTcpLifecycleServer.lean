import StackProofs.Top.Glue.PollPublicTcpLifecycleChecks

/-! # Negative handle/state/count/output checks and README-server TCP lifecycle

Completes the negative checks for public TCP socket lifecycle operations
(foreign-set handles, full socket tables, wrong socket states, invalid in-place
counts, and missing or mismatched poll outputs) and proves the concrete
README-server full TCP lifecycle theorems at standard arenas
(`R = 7172#usize`, `MB = 6000#usize`) for both borrowed `&mut [T]` slices and
owned `Vec<T>` storage. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open Machines Machines.Calls Machines.Storage
open FictionetSpec.Ip.Host
open StackEffect.StorageSliceVec
open UdpLayerTop UdpLayerSim

set_option autoImplicit false

namespace StackGlue.Poll

private theorem list_set_opt_some_srv2 {α : Type} (l : List α) (i : Nat) (x : α) :
    l.set_opt i (some x) = l.set i x := by
  induction l generalizing i with
  | nil => simp
  | cons _ _ ih => cases i <;> simp_all

section SmallArenaRejection

/-- Negative check: `InterfaceOf.new 1024#usize 1024#usize` can never succeed
with `ok (some s, dev')` for any driver, medium, address, or timestamp. -/
theorem small_arena_1024_interface_new_impossible {D : Type} (driver : device.Device D)
    (address : Option (Std.Array U8 6#usize)) (linkSources : fictionet_layer_link.Sources)
    (ports : fictionet_core.entropy.PortSource) (dev dev' : D) (now : time.Instant)
    (s : iface.InterfaceOf 1024#usize 1024#usize) :
    iface.InterfaceOf.new 1024#usize 1024#usize driver address linkSources ports dev now ≠
      ok (some s, dev') := by
  intro ifaceNew
  unfold iface.InterfaceOf.new at ifaceNew
  obtain ⟨_, _, ifaceNew⟩ := Library.bind_ok_inv ifaceNew
  obtain ⟨⟨_, _, _⟩, _, ifaceNew⟩ := Library.bind_ok_inv ifaceNew
  simp only [Std.uncurry_apply_pair] at ifaceNew
  obtain ⟨_, _, ifaceNew⟩ := Library.bind_ok_inv ifaceNew
  obtain ⟨mtu1, _, ifaceNew⟩ := Library.bind_ok_inv ifaceNew
  obtain ⟨_, _, ifaceNew⟩ := Library.bind_ok_inv ifaceNew
  obtain ⟨o, hStack, ifaceNew⟩ := Library.bind_ok_inv ifaceNew
  cases o with
  | none =>
    dsimp only at ifaceNew
    cases (Library.ok_pair_inj ifaceNew).1
  | some _ =>
    rw [StackEffect.new_eq] at hStack
    obtain ⟨_, _, hStack⟩ := Library.bind_ok_inv hStack
    obtain ⟨_, _, hStack⟩ := Library.bind_ok_inv hStack
    split at hStack
    · cases Library.ok_inj hStack
    · obtain ⟨_, _, hStack⟩ := Library.bind_ok_inv hStack
      obtain ⟨ol, _, hStack⟩ := Library.bind_ok_inv hStack
      cases ol with
      | none => cases Library.ok_inj hStack
      | some _ =>
        dsimp only at hStack
        obtain ⟨oip, hIp, hStack⟩ := Library.bind_ok_inv hStack
        cases oip with
        | none => cases Library.ok_inj hStack
        | some ip =>
          obtain ⟨_, data, limits, _, _, hData, hLim, hReasm, _, _, _⟩ :=
            StackEffect.ip_layer_some_limits hIp
          have hd : data = 112#usize := Library.ok_inj (hData.symm.trans small_1024_data)
          subst hd
          have hLimData : limits.data_max = 112#usize := by
            unfold fictionet_layer_ip.memory.Limits.new at hLim
            rw [← Library.ok_inj hLim]
          obtain ⟨layout, dp, e, _d6, hl, hdp, he, _hd6, hbool⟩ := IpLayerReassembles.reassembles_inv hReasm
          obtain ⟨e', he', hev⟩ := IpLayerReassembles.emtu_r_val mtu1
          obtain rfl : e = e' := Result.ok_injective (he.symm.trans he')
          obtain ⟨w, lrun⟩ := IpEffect.layout_to_run _ layout hl
          have hCapLe : IpEffect.cappedDataMax limits = 112#usize := by
            unfold IpEffect.cappedDataMax; rw [IpEffect.reasm_DATA_MAX_eq, hLimData]
            simp only [show ¬ ((112#usize : Usize) > 65472#usize) by decide, ↓reduceIte]
          have hEighths : w.eighths.val = 14 := by
            have hd8 := lrun.eighthsCall; rw [hCapLe] at hd8
            obtain ⟨q, hq, hqv⟩ := TcpLayerAcceptable.ok_of_spec
              (Usize.div_spec (x := 112#usize) (y := 8#usize) (by decide))
            rw [← Library.ok_inj (hq.symm.trans hd8)]
            scalar_tac
          have hDmLe : layout.data_max.val ≤ 112 := by
            have hm := lrun.dataMaxCall
            obtain ⟨m, hm1, hmv⟩ := TcpLayerAcceptable.ok_of_spec
              (Usize.mul_spec (x := w.eighths) (y := 8#usize) (by scalar_tac))
            rw [← Library.ok_inj (hm1.symm.trans hm)]
            scalar_tac
          have hHdr : fictionet_layer_ip.v4.HEADER = 20#usize := by
            unfold fictionet_layer_ip.v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl
          rw [hHdr] at hdp
          have hdpv : dp.val = layout.data_max.val + 20 := by
            have hsp := UScalar.add_equiv layout.data_max 20#usize
            rw [hdp] at hsp; exact hsp.2.1
          have hGe : e.val ≤ dp.val := by
            have hAnd := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hbool.symm).1
            exact of_decide_eq_true hAnd.2
          omega


end SmallArenaRejection

section NegativeChecks

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

/-- Negative check: a handle minted for a different socket set (`setOther ≠ ss.tcp.set`)
is rejected with `InvalidHandle` (`Err ()`) whenever the slot is either free (`tag = 0`)
or occupied by a handle from `ss.tcp.set`. -/
theorem tcp_foreign_set_handle_rejected
    {ss : Socks} {es : Slice sockets.TcpEntry} {hForeign : sockets.TcpHandle}
    {setOther genOther : U32}
    (hRef : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ss.tcp.entries = ok es)
    (hTagForeign : sockets.tag_of setOther genOther = ok hForeign.tag)
    (hNeSet : setOther ≠ ss.tcp.set)
    (hNonZero : hForeign.tag ≠ 0#u64)
    (hSlot : ∀ e, es[UScalar.cast .Usize hForeign.row]? = some e →
      e.tag = 0#u64 ∨ ∃ g, sockets.tag_of ss.tcp.set g = ok e.tag) :
    sockets.tcp.TcpSockets.row_of tcp ss.tcp hForeign = ok (.Err ()) ∧
      sockets.SocketSet.remove_tcp tcp udp ss hForeign = ok (.Err (), ss) := by
  have hRowOf : sockets.tcp.TcpSockets.row_of tcp ss.tcp hForeign = ok (.Err ()) := by
    unfold sockets.tcp.TcpSockets.row_of
    simp only [lift, Std.bind_ok, hRef, core.slice.Slice.get, core.slice.index.Usize.get]
    cases hg : es[UScalar.cast .Usize hForeign.row]? with
    | none => rfl
    | some e =>
      dsimp only
      have hNe : e.tag ≠ hForeign.tag := by
        rcases hSlot e hg with hz | ⟨g, hMine⟩
        · rw [hz]; exact hNonZero.symm
        · exact tag_of_ne_of_set_ne hNeSet.symm hMine hTagForeign
      rw [ite_eq_right hNe]
  refine ⟨hRowOf, ?_⟩
  unfold sockets.SocketSet.remove_tcp
  rw [hRowOf, Std.bind_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
  simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, bind_tc_ok, Std.bind_ok]

/-- Negative check: when all `rows` slots in `entries` are occupied (`state ≠ Free`),
`SocketSet.add_tcp` returns `Full` (`Err ()`) and leaves `ss` unchanged. -/
theorem tcp_add_full_table_rejected
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {ss : Socks} {es : Slice sockets.TcpEntry} {rows : Usize}
    (hRef : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ss.tcp.entries = ok es)
    (hRows : sockets.tcp.TcpSockets.rows tcp ss.tcp = ok rows)
    (hAllBusy : ∀ i : Usize, i.val < rows.val →
      ∃ e, es[i]? = some e ∧ e.state ≠ sockets.Use.Free)
    (hMutId : ∀ s back,
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut ss.tcp.entries = ok (s, back) →
      back s = ss.tcp.entries) :
    sockets.SocketSet.add_tcp tcp udp ss = ok (.Err (), ss) := by
  have hLoop : ∀ (k : Nat) (at_ : Usize), rows.val - at_.val = k →
      sockets.tcp.TcpSockets.add_loop tcp ss.tcp.entries ss.tcp.count ss.tcp.set rows at_ =
        ok (.Err (), ss.tcp.entries, ss.tcp.count) := by
    intro k
    induction k with
    | zero =>
      intro at_ hk
      rw [sockets.tcp.TcpSockets.add_loop.eq_def]
      have hNotLt : ¬ (at_ < rows) := by
        intro h; change at_.val < rows.val at h; omega
      rw [ite_eq_right hNotLt]
    | succ k ih =>
      intro at_ hk
      rw [sockets.tcp.TcpSockets.add_loop.eq_def]
      have hLt : at_ < rows := by show at_.val < rows.val; omega
      rw [ite_eq_left hLt]
      obtain ⟨s, back, hR, hM, _⟩ := entriesLaw ss.tcp.entries
      have hsEq : s = es := Library.ok_inj (hR.symm.trans hRef)
      subst hsEq
      rw [hM, Std.bind_ok, Std.uncurry_apply_pair]
      simp only [core.slice.Slice.get_mut, Std.bind_ok, Std.uncurry_apply_pair]
      obtain ⟨e, hIdx, hBusy⟩ := hAllBusy at_ (by omega)
      rw [hIdx]
      dsimp only
      obtain ⟨at1, hat1, hat1v⟩ := TcpLayerAcceptable.ok_of_spec
        (UScalar.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      have hSetSame : s.set_opt at_ (some e) = s := by
        apply Slice.ext
        rw [Slice.set_opt_val_eq, list_set_opt_some_srv2]
        have hLtLen : at_.val < s.val.length := by
          by_contra hGe
          have hN : s[at_]? = none := by
            have h1 : s[at_]? = s.val[at_.val]? := by simp
            rw [h1, List.getElem?_eq_none (by omega)]
          rw [hIdx] at hN; cases hN
        have hGet : s.val[at_.val] = e := by
          have : s.val[at_.val]? = some e := by simpa using hIdx
          simpa [List.getElem?_eq_getElem hLtLen] using this
        rw [← hGet, List.set_getElem_self]
      have hTail : (do
          let at1 ← at_ + 1#usize
          sockets.tcp.TcpSockets.add_loop tcp (back (s.set_opt at_ (some e)))
            ss.tcp.count ss.tcp.set rows at1) =
          ok (.Err (), ss.tcp.entries, ss.tcp.count) := by
        rw [hat1, Std.bind_ok, hSetSame, hMutId s back hM]
        exact ih at1 (by scalar_tac)
      cases hst : e.state with
      | Free => exact (hBusy hst).elim
      | Named => dsimp only; rw [Std.bind_ok, ite_eq_right (by decide)]; exact hTail
      | Leaving => dsimp only; rw [Std.bind_ok, ite_eq_right (by decide)]; exact hTail
  unfold sockets.SocketSet.add_tcp sockets.tcp.TcpSockets.add
  rw [hRows, Std.bind_ok, hLoop rows.val 0#usize (by simp), Std.bind_ok, Std.uncurry_apply_pair]
  simp only [Std.bind_ok, Std.uncurry_apply_pair]

/-- Negative check: an unopened socket (`opened = none`, before `listen` or
`connect`) is rejected with `InvalidState` by `consume` and `send_room`. -/
theorem tcp_wrong_state_rejected
    {ts : TcpSocks} {es : Slice sockets.TcpEntry} {h : sockets.TcpHandle}
    {at_ n : Usize} {e : sockets.TcpEntry}
    (hRef : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries = ok es)
    (hRowOf : sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Ok at_))
    (hIdx : es[at_]? = some e) (hUnopened : e.opened = none) :
    sockets.tcp_data.TcpSockets.consume tcp ts h n = ok (.Err .InvalidState, ts) ∧
      ∃ back, sockets.tcp_data.TcpSockets.send_room tcp ts h = ok (.Err .InvalidState, back) := by
  have hNameNone : sockets.tcp.TcpSockets.name_at tcp ts at_ = ok none := by
    unfold sockets.tcp.TcpSockets.name_at
    rw [hRef, Std.bind_ok]
    simp only [core.slice.Slice.get, core.slice.index.Usize.get]
    rw [hIdx, Std.bind_ok]
    dsimp only
    rw [hUnopened]
  refine ⟨?_, ?_⟩
  · unfold sockets.tcp_data.TcpSockets.consume sockets.tcp_data.TcpSockets.recv_name
    rw [hRowOf, Std.bind_ok]
    dsimp only
    rw [hNameNone, Std.bind_ok]
    dsimp only
    rw [Std.bind_ok]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, Std.bind_ok]
  · unfold sockets.tcp_data.TcpSockets.send_room sockets.tcp_calls.TcpSockets.send_name
    rw [hRowOf, Std.bind_ok]
    dsimp only
    rw [hNameNone, Std.bind_ok]
    dsimp only
    rw [Std.bind_ok]
    exact ⟨_, rfl⟩

/-- Negative check: `send_written` rejects a nonzero count whose room epoch is
stale or exceeds the reserved room with `SendError.InvalidCount`. -/
theorem tcp_invalid_count_rejected
    {ts ts1 : TcpSocks} {h : sockets.TcpHandle} {at_ room n : Usize} {roomEpoch : U64}
    (hRowOf : sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Ok at_))
    (hRoomAt : sockets.tcp_data.TcpSockets.room_at tcp ts at_ = ok (room, roomEpoch))
    (hDrop : sockets.tcp_calls.TcpSockets.drop_room tcp ts at_ = ok ts1)
    (hNz : n ≠ 0#usize) (hBad : roomEpoch ≠ ts1.epoch ∨ room.val < n.val) :
    sockets.tcp_data.TcpSockets.send_written tcp ts h n = ok (.Err .InvalidCount, ts1) := by
  unfold sockets.tcp_data.TcpSockets.send_written
  rw [hRowOf, Std.bind_ok]
  dsimp only
  rw [hRoomAt, Std.bind_ok, Std.uncurry_apply_pair, hDrop, Std.bind_ok,
    ite_eq_right hNz]
  have hCond : (roomEpoch != ts1.epoch || decide (n > room)) = true := by
    rcases hBad with hEp | hGt
    · simp [bne_iff_ne, hEp]
    · have hgt : n > room := hGt; simp [hgt]
  rw [ite_eq_left hCond]

/-- Negative check: a poll observation rejects any missing or mismatched
post-poll output (such as missing transmitted device frames or mismatched
`PollResult`). -/
theorem poll_mismatched_output_rejected
    {mid out outWrong : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    {timestamp : time.Instant} {answer answerWrong : iface.PollResult}
    (hPoll : iface.InterfaceOf.poll driver tcp udp mid.ifaceState timestamp mid.dev mid.sockets =
      ok (answer, out.toTuple))
    (hMismatch : answerWrong ≠ answer ∨ outWrong.dev ≠ out.dev ∨ outWrong.toTuple ≠ out.toTuple) :
    ¬ PublicGrantPollStepObservation driver tcp udp mid outWrong timestamp answerWrong := by
  intro hObs
  have hPollWrong := public_grant_poll_step_observation_iff.2 hObs
  obtain ⟨hAns, hTup⟩ := Library.ok_pair_inj (hPollWrong.symm.trans hPoll)
  rcases hMismatch with hA | hD | hT
  · exact hA hAns
  · have hDev : outWrong.dev = out.dev := (Prod.mk.inj (Prod.mk.inj hTup).2).1
    exact hD hDev
  · exact hT hTup

end NegativeChecks

section ReadmeServerLifecycle

variable {D : Type} {driver : device.Device D}

local notation "initialSix" => RfcFormIpReading.ipSixOf 0#u128 []

/-- Concrete README-server TCP lifecycle theorem at standard arenas
(`R = 7172#usize`, `MB = 6000#usize`, `arena_mtu = 1500`) for borrowed
`&mut [T]` storage: composes `InterfaceOf.new` -> `add_tcp` -> `listen` ->
`poll` -> nonempty `recv_slice` -> nonempty `send_inplace` -> `poll` ->
`close` -> `remove_tcp` -> `add_tcp` reuse -> final `poll`, recovering the
full four-layer `AdmittedNativeEmptyRoutesOutcome` with `device_ip_mtu ≤ 1500`. -/
theorem readme_server_tcp_lifecycle_borrowed_standard_arenas
    (boot : fictionet_layer_udp.Bootstrap)
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf 7172#usize 6000#usize} {id : U32}
    {tcpCfg : fictionet_layer_tcp.memory.Config} {tcpArenas : AppBorrowTcpArenas}
    {tcpKey : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
    {tcp₀ tcp₁ tcpHost : AppBorrowTcpHost} {tcpEntries : Slice sockets.TcpEntry}
    {udpCfg : fictionet_layer_udp.memory.Config} {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : AppBorrowUdpArenas} {udpState : AppBorrowUdpState}
    {udpEntries : Slice sockets.UdpEntry} {caps : sockets.Capacities} {ss : AppBorrowSockets}
    {st1 st2 st3 st4 st5 st6 st7 st8 st9 out : AppBorrowState 7172#usize 6000#usize D}
    {h₁ h₂ : sockets.TcpHandle} {ep : sockets.ListenEndpoint}
    {t1 t2 t3 : time.Instant} {ans1 ans2 ans3 : iface.PollResult}
    {rxBuf rxBuf' : Slice U8} {rxCount : Usize}
    {txFirst txPayload : Slice U8}
    {txBack : core.result.Result (Slice U8) sockets.tcp.SendError →
      sockets.tcp.TcpSockets Unit (Slice sockets.TcpEntry) (Slice U8)
        (Slice fictionet_layer_tcp.assemble.Run)
        (Slice (fictionet_layer_tcp.conn.Conn (Slice U8) (Slice fictionet_layer_tcp.assemble.Run)))
        (Slice fictionet_layer_tcp.Owed)}
    {tsListen tsRecv tsSend tsClose :
      sockets.tcp.TcpSockets Unit (Slice sockets.TcpEntry) (Slice U8)
        (Slice fictionet_layer_tcp.assemble.Run)
        (Slice (fictionet_layer_tcp.conn.Conn (Slice U8) (Slice fictionet_layer_tcp.assemble.Run)))
        (Slice fictionet_layer_tcp.Owed)}
    (ifaceNew : iface.InterfaceOf.new 7172#usize 6000#usize driver address linkSources ports dev now =
      ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new borrowTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey borrowTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu borrowTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new (borrowUdpMemory boot) udpCfg udpHost udpArenas =
      ok (some udpState))
    (sockNew : sockets.SocketSet.new borrowTcpSocketsMemory (borrowUdpSocketsMemory boot) id
      (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (arriveOfStart : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEmptyRoutesRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeEmptyRoutesArriveClause 7172#usize 6000#usize cfg [] [] [] initialSix ctor)
    (retainedExclusion : ∀ c facts n, LayerFactsOf c facts →
      UdpConfiguredStableRel (borrowUdpMemory boot) c facts n ss.udp.udp [] [] →
      RetainedSyncExclusionObligation (R := 7172#usize) (MB := 6000#usize)
        borrowTcpSocketsMemory (borrowUdpSocketsMemory boot) c facts n)
    -- Step 1: `add_tcp`
    (hAdd1 : sockets.SocketSet.add_tcp borrowTcpSocketsMemory (borrowUdpSocketsMemory boot) ss =
      ok (.Ok h₁, st1.sockets))
    (hSt1 : st1.ifaceState = s ∧ st1.dev = dev')
    -- Step 2: `listen`
    (hListen : sockets.tcp_calls.TcpSockets.listen borrowTcpSocketsMemory st1.sockets.tcp h₁ ep =
      ok (.Ok (), tsListen))
    (hSt2 : st2 = { st1 with sockets := { st1.sockets with tcp := tsListen } })
    -- Step 3: first `poll` (accepts connection & delivers peer payload)
    (hPoll1 : iface.InterfaceOf.poll driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      st2.ifaceState t1 st2.dev st2.sockets = ok (ans1, st3.toTuple))
    -- Step 4: nonempty `recv_slice`
    (hRxPos : 0 < rxCount.val)
    (hRxClk : ∀ at_ row,
      layer.Rows.row borrowTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
        st3.sockets.tcp.host.rows at_ = ok (some row) →
      st3.sockets.tcp.host.clock.val ≤ row.now.val)
    (hRecv : sockets.tcp_data.TcpSockets.recv_slice borrowTcpSocketsMemory st3.sockets.tcp h₁ rxBuf =
      ok (.Ok rxCount, tsRecv, rxBuf'))
    (hSt4 : st4 = { st3 with sockets := { st3.sockets with tcp := tsRecv } })
    -- Step 5: nonempty `send_room` + `send_written`
    (hTxPos : 0 < txPayload.val.length) (hTxFits : txPayload.val.length ≤ txFirst.val.length)
    (hSendRoom : sockets.tcp_data.TcpSockets.send_room borrowTcpSocketsMemory st4.sockets.tcp h₁ =
      ok (.Ok txFirst, txBack))
    (hSendWritten : sockets.tcp_data.TcpSockets.send_written borrowTcpSocketsMemory
      (txBack (.Ok (TcpProtoSpec.HostCalls.writtenOver txFirst txPayload.val)))
      h₁ (Slice.len txPayload) = ok (.Ok (), tsSend))
    (hSt5 : st5 = { st4 with sockets := { st4.sockets with tcp := tsSend } })
    -- Step 6: second `poll` (flushes transmitted bytes)
    (hPoll2 : iface.InterfaceOf.poll driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      st5.ifaceState t2 st5.dev st5.sockets = ok (ans2, st6.toTuple))
    -- Step 7: `close`
    (hClose : sockets.tcp_calls.TcpSockets.close borrowTcpSocketsMemory st6.sockets.tcp h₁ =
      ok (.Ok (), tsClose))
    (hSt7 : st7 = { st6 with sockets := { st6.sockets with tcp := tsClose } })
    -- Step 8: `remove_tcp`
    (hRemove : sockets.SocketSet.remove_tcp borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      st7.sockets h₁ = ok (.Ok (), st8.sockets))
    (hSt8 : st8.ifaceState = st7.ifaceState ∧ st8.dev = st7.dev)
    -- Step 9: `add_tcp` reuse
    (hAdd2 : sockets.SocketSet.add_tcp borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      st8.sockets = ok (.Ok h₂, st9.sockets))
    (hSt9 : st9.ifaceState = st8.ifaceState ∧ st9.dev = st8.dev)
    -- Step 10: final `poll`
    (hPoll3 : iface.InterfaceOf.poll driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      st9.ifaceState t3 st9.dev st9.sockets = ok (ans3, out.toTuple)) :
    s.cx.device_ip_mtu.val ≤ 1500 ∧
      0 < rxCount.val ∧ 0 < txPayload.val.length ∧
      AdmittedNativeEmptyRoutesOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
        borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out
        (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
        (PublicGrantPollStepObservation driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
          st9 out t3 ans3 ∧
          GrantPollStepTrace driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
            st9 out t3) := by
  have hPrefix : PublicTcpLifecycleSequence driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      s.cx.device_ip_mtu ⟨s, dev', ss⟩ st9 :=
    .cons (.add_tcp (.Ok h₁) hAdd1 hSt1.1 hSt1.2) <|
    .cons (.listen h₁ ep (.Ok ()) tsListen hListen (by rw [hSt2]) (by rw [hSt2]) (by rw [hSt2])) <|
    .cons (.poll t1 ans1 hPoll1) <|
    .cons (.recv_slice h₁ rxBuf rxBuf' (.Ok rxCount) tsRecv
      (fun at_ row hR _ _ _ => hRxClk at_ row hR) hRecv
      (by rw [hSt4]) (by rw [hSt4]) (by rw [hSt4])) <|
    .cons (.send_inplace h₁ txFirst txPayload txBack (.Ok ()) tsSend hTxPos hTxFits
      hSendRoom hSendWritten rfl (by rw [hSt5]) (by rw [hSt5]) (by rw [hSt5])) <|
    .cons (.poll t2 ans2 hPoll2) <|
    .cons (.close h₁ (.Ok ()) tsClose hClose (by rw [hSt7]) (by rw [hSt7]) (by rw [hSt7])) <|
    .cons (.remove_tcp h₁ (.Ok ()) hRemove hSt8.1 hSt8.2) <|
    .cons (.add_tcp (.Ok h₂) hAdd2 hSt9.1 hSt9.2) <|
    .nil st9
  exact ⟨standard_arena_interface_new_mtu_le ifaceNew, hRxPos, hTxPos,
    inductive_empty_routes_tcp_lifecycle_borrowed_then_poll boot ifaceNew startTcp installed
      onDevice startUdp sockNew arriveOfStart retainedExclusion hPrefix hPoll3⟩

/-- Concrete README-server TCP lifecycle theorem at standard arenas
(`R = 7172#usize`, `MB = 6000#usize`, `arena_mtu = 1500`) for owned
`Vec<T>` storage: composes `InterfaceOf.new` -> `add_tcp` -> `listen` ->
`poll` -> nonempty `recv_slice` -> nonempty `send_inplace` -> `poll` ->
`close` -> `remove_tcp` -> `add_tcp` reuse -> final `poll`, recovering the
full four-layer `AdmittedNativeEmptyRoutesOutcome` with `device_ip_mtu ≤ 1500`. -/
theorem readme_server_tcp_lifecycle_vec_standard_arenas
    (boot : fictionet_layer_udp.Bootstrap)
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf 7172#usize 6000#usize} {id : U32}
    {tcpCfg : fictionet_layer_tcp.memory.Config} {tcpArenas : AppVecTcpArenas}
    {tcpKey : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
    {tcp₀ tcp₁ tcpHost : AppVecTcpHost} {tcpEntries : alloc.vec.Vec sockets.TcpEntry}
    {udpCfg : fictionet_layer_udp.memory.Config} {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : AppVecUdpArenas} {udpState : AppVecUdpState}
    {udpEntries : alloc.vec.Vec sockets.UdpEntry} {caps : sockets.Capacities} {ss : AppVecSockets}
    {st1 st2 st3 st4 st5 st6 st7 st8 st9 out : AppVecState 7172#usize 6000#usize D}
    {h₁ h₂ : sockets.TcpHandle} {ep : sockets.ListenEndpoint}
    {t1 t2 t3 : time.Instant} {ans1 ans2 ans3 : iface.PollResult}
    {rxBuf rxBuf' : Slice U8} {rxCount : Usize}
    {txFirst txPayload : Slice U8}
    {txBack : core.result.Result (Slice U8) sockets.tcp.SendError →
      sockets.tcp.TcpSockets Unit (alloc.vec.Vec sockets.TcpEntry) (alloc.vec.Vec U8)
        (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)
        (alloc.vec.Vec (fictionet_layer_tcp.conn.Conn (alloc.vec.Vec U8)
          (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)))
        (alloc.vec.Vec fictionet_layer_tcp.Owed)}
    {tsListen tsRecv tsSend tsClose :
      sockets.tcp.TcpSockets Unit (alloc.vec.Vec sockets.TcpEntry) (alloc.vec.Vec U8)
        (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)
        (alloc.vec.Vec (fictionet_layer_tcp.conn.Conn (alloc.vec.Vec U8)
          (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)))
        (alloc.vec.Vec fictionet_layer_tcp.Owed)}
    (ifaceNew : iface.InterfaceOf.new 7172#usize 6000#usize driver address linkSources ports dev now =
      ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new vecTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey vecTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu vecTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new (vecUdpMemory boot) udpCfg udpHost udpArenas =
      ok (some udpState))
    (sockNew : sockets.SocketSet.new vecTcpSocketsMemory (vecUdpSocketsMemory boot) id
      (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (arriveOfStart : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEmptyRoutesRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeEmptyRoutesArriveClause 7172#usize 6000#usize cfg [] [] [] initialSix ctor)
    (retainedExclusion : ∀ c facts n, LayerFactsOf c facts →
      UdpConfiguredStableRel (vecUdpMemory boot) c facts n ss.udp.udp [] [] →
      RetainedSyncExclusionObligation (R := 7172#usize) (MB := 6000#usize)
        vecTcpSocketsMemory (vecUdpSocketsMemory boot) c facts n)
    (hAdd1 : sockets.SocketSet.add_tcp vecTcpSocketsMemory (vecUdpSocketsMemory boot) ss =
      ok (.Ok h₁, st1.sockets))
    (hSt1 : st1.ifaceState = s ∧ st1.dev = dev')
    (hListen : sockets.tcp_calls.TcpSockets.listen vecTcpSocketsMemory st1.sockets.tcp h₁ ep =
      ok (.Ok (), tsListen))
    (hSt2 : st2 = { st1 with sockets := { st1.sockets with tcp := tsListen } })
    (hPoll1 : iface.InterfaceOf.poll driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      st2.ifaceState t1 st2.dev st2.sockets = ok (ans1, st3.toTuple))
    (hRxPos : 0 < rxCount.val)
    (hRxClk : ∀ at_ row,
      layer.Rows.row vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
        st3.sockets.tcp.host.rows at_ = ok (some row) →
      st3.sockets.tcp.host.clock.val ≤ row.now.val)
    (hRecv : sockets.tcp_data.TcpSockets.recv_slice vecTcpSocketsMemory st3.sockets.tcp h₁ rxBuf =
      ok (.Ok rxCount, tsRecv, rxBuf'))
    (hSt4 : st4 = { st3 with sockets := { st3.sockets with tcp := tsRecv } })
    (hTxPos : 0 < txPayload.val.length) (hTxFits : txPayload.val.length ≤ txFirst.val.length)
    (hSendRoom : sockets.tcp_data.TcpSockets.send_room vecTcpSocketsMemory st4.sockets.tcp h₁ =
      ok (.Ok txFirst, txBack))
    (hSendWritten : sockets.tcp_data.TcpSockets.send_written vecTcpSocketsMemory
      (txBack (.Ok (TcpProtoSpec.HostCalls.writtenOver txFirst txPayload.val)))
      h₁ (Slice.len txPayload) = ok (.Ok (), tsSend))
    (hSt5 : st5 = { st4 with sockets := { st4.sockets with tcp := tsSend } })
    (hPoll2 : iface.InterfaceOf.poll driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      st5.ifaceState t2 st5.dev st5.sockets = ok (ans2, st6.toTuple))
    (hClose : sockets.tcp_calls.TcpSockets.close vecTcpSocketsMemory st6.sockets.tcp h₁ =
      ok (.Ok (), tsClose))
    (hSt7 : st7 = { st6 with sockets := { st6.sockets with tcp := tsClose } })
    (hRemove : sockets.SocketSet.remove_tcp vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      st7.sockets h₁ = ok (.Ok (), st8.sockets))
    (hSt8 : st8.ifaceState = st7.ifaceState ∧ st8.dev = st7.dev)
    (hAdd2 : sockets.SocketSet.add_tcp vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      st8.sockets = ok (.Ok h₂, st9.sockets))
    (hSt9 : st9.ifaceState = st8.ifaceState ∧ st9.dev = st8.dev)
    (hPoll3 : iface.InterfaceOf.poll driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      st9.ifaceState t3 st9.dev st9.sockets = ok (ans3, out.toTuple)) :
    s.cx.device_ip_mtu.val ≤ 1500 ∧
      0 < rxCount.val ∧ 0 < txPayload.val.length ∧
      AdmittedNativeEmptyRoutesOutcome vecTcpSocketsMemory (vecUdpSocketsMemory boot)
        vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out
        (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
        (PublicGrantPollStepObservation driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
          st9 out t3 ans3 ∧
          GrantPollStepTrace driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
            st9 out t3) := by
  have hPrefix : PublicTcpLifecycleSequence driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      s.cx.device_ip_mtu ⟨s, dev', ss⟩ st9 :=
    .cons (.add_tcp (.Ok h₁) hAdd1 hSt1.1 hSt1.2) <|
    .cons (.listen h₁ ep (.Ok ()) tsListen hListen (by rw [hSt2]) (by rw [hSt2]) (by rw [hSt2])) <|
    .cons (.poll t1 ans1 hPoll1) <|
    .cons (.recv_slice h₁ rxBuf rxBuf' (.Ok rxCount) tsRecv
      (fun at_ row hR _ _ _ => hRxClk at_ row hR) hRecv
      (by rw [hSt4]) (by rw [hSt4]) (by rw [hSt4])) <|
    .cons (.send_inplace h₁ txFirst txPayload txBack (.Ok ()) tsSend hTxPos hTxFits
      hSendRoom hSendWritten rfl (by rw [hSt5]) (by rw [hSt5]) (by rw [hSt5])) <|
    .cons (.poll t2 ans2 hPoll2) <|
    .cons (.close h₁ (.Ok ()) tsClose hClose (by rw [hSt7]) (by rw [hSt7]) (by rw [hSt7])) <|
    .cons (.remove_tcp h₁ (.Ok ()) hRemove hSt8.1 hSt8.2) <|
    .cons (.add_tcp (.Ok h₂) hAdd2 hSt9.1 hSt9.2) <|
    .nil st9
  exact ⟨standard_arena_interface_new_mtu_le ifaceNew, hRxPos, hTxPos,
    inductive_empty_routes_tcp_lifecycle_vec_then_poll boot ifaceNew startTcp installed
      onDevice startUdp sockNew arriveOfStart retainedExclusion hPrefix hPoll3⟩

end ReadmeServerLifecycle

#print axioms tcp_foreign_set_handle_rejected
#print axioms tcp_add_full_table_rejected
#print axioms tcp_wrong_state_rejected
#print axioms tcp_invalid_count_rejected
#print axioms poll_mismatched_output_rejected
#print axioms readme_server_tcp_lifecycle_borrowed_standard_arenas
#print axioms readme_server_tcp_lifecycle_vec_standard_arenas

#print axioms small_arena_1024_interface_new_impossible

end StackGlue.Poll
