import StackProofs.Top.Glue.PollPublicTcpLifecycleChecks

/-! # Negative handle/state/count/output checks for public TCP calls

Completes the negative checks for public TCP socket lifecycle operations
(foreign-set handles, full socket tables, wrong socket states, invalid in-place
counts, and missing or mismatched poll outputs). -/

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

#print axioms tcp_foreign_set_handle_rejected
#print axioms tcp_add_full_table_rejected
#print axioms tcp_wrong_state_rejected
#print axioms tcp_invalid_count_rejected
#print axioms poll_mismatched_output_rejected

#print axioms small_arena_1024_interface_new_impossible

end StackGlue.Poll
