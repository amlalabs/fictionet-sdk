import StackProofs.Top.Glue.PollUdpColdWildcardSync

/-! # Cold UDP wildcard source selection (`prepare`) and native eliminations into `RetainedUdpBundleRel`

Proves the source-selection and elimination transitions on a single tracked
cold wildcard occurrence (`ColdWildcardAdmissionRel`), covering both IPv4 and
IPv6:
1. `coldWildcardAdmission_prepare_select_source`: from `.syncedHeld` at head
   `(occ.slot, 0)`, actual native `Udp.prepare` resolves family-zero `m.local`
   to the reached nonzero unicast `resolvedAddr ≠ m.local`, skips
   `prepare_unspecified` (`unspecified_source = ok false`), sets `chosen := occ.slot`,
   and enters `.prepared resolvedAddr` (still outside `RetainedTableAccepted`).
2. `coldWildcardAdmission_emit_enters_retained`: from `.prepared resolvedAddr`,
   actual native `Udp.emit` pops `m` from row `occ.slot`, emits exact
   `Udp.Encodes` at `resolvedAddr` with `wireOut.val.drop 8 = occ.payload`,
   advances `turn := occ.slot + 1`, clears `chosen := Usize.MAX`, preserves all
   remaining entries and every other row `j ≠ occ.slot`, and proves the
   post-emit state enters `RetainedUdpBundleRel`.
3. `coldWildcardAdmission_unsent_to_pending` and
   `coldWildcardAdmission_drain_unsent_enters_retained`: from `.prepared resolvedAddr`,
   actual native `Udp.unsent` pops `m` into `.pendingUnsentRefusal why`, and
   actual native `Udp.pull` drains `send_error` yielding exact
   `.IpResult (some occ.slot) (.Refused why)` and re-entering
   `RetainedUdpSyncRel` (and `RetainedUdpBundleRel` when `u''.send_error = none`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardElim

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem
private abbrev uRowsWcE (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Pseudo-header IP addresses for an emitted cold wildcard datagram at its
reached nonzero source `s4`/`s6`. -/
def coldWildcardEmittedAddrs (fam : ColdWildcardFamily) (s4 : U32) (s6 : U128)
    (rem : addresses.Address) : Udp.IpAddrs :=
  match fam, rem with
  | .v4, .V4 dst => emittedUdpIpv4Addrs (core.num.U32.to_be_bytes s4) dst
  | .v6, .V6 dst => emittedUdpIpv6Addrs (core.num.U128.to_be_bytes s6) dst
  | _, _ => emittedUdpIpv4Addrs (core.num.U32.to_be_bytes s4) (Array.repeat 4#usize 0#u8)

private theorem wildcard_wire_length_in_usize {size : Nat}
    (fits : 8 + size ≤ Udp.maxLength) : size < 2 ^ UScalarTy.Usize.numBits := by
  unfold Udp.maxLength at fits
  scalar_tac

/-- Native `Udp.prepare` selects the reached nonzero unicast source for a
`.syncedHeld` cold wildcard at head `(occ.slot, 0)` (both IPv4 and IPv6),
producing the exact `Header`, setting `chosen := occ.slot`, and transitioning
to `.prepared resolvedAddr` (still strictly outside `RetainedTableAccepted`). -/
theorem coldWildcardAdmission_prepare_select_source
    {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {u : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {occ : ColdWildcardOccurrence} {wcLog : List ColdWildcardEvent} {now : U64}
    (rel : ColdWildcardAdmissionRel mem c₀ facts₀ n u l h occ 0 .syncedHeld wcLog)
    (hNoErr : u.send_error = none)
    (hIdle : u.deferred_at = core.num.U64.MAX)
    (hNext : Udp.next_sender mem u = ok (some occ.slot))
    (hLenBound : 8 + occ.payload.length ≤ Udp.maxLength)
    (hFits : fits_family occ.remote (UScalar.ofNatCore occ.payload.length (wildcard_wire_length_in_usize hLenBound))
      u.size4_max u.size6_max = ok true) :
    let resolvedAddr := coldWildcardResolvedAddr occ.family u.source4 u.source6
    resolvedAddr ≠ coldWildcardZeroAddr occ.family ∧
    ∃ len : Usize,
      len.val = 8 + occ.payload.length ∧
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem u now =
        ok (some
          { len := len
            least := 0#usize
            requested :=
              { source := resolvedAddr
                destination := occ.remote
                protocol := PROTOCOL
                tos := 0#u8
                hop_limit := occ.hop
                df_mode := occ.df
                options := ()
                payload := UScalar.cast .U32 len
                receiver_limit := none
                initializing := false } },
          { u with chosen := occ.slot }) ∧
      ColdWildcardAdmissionRel mem c₀ facts₀ n { u with chosen := occ.slot } l h
        occ 0 (.prepared resolvedAddr) (wcLog ++ [.prepareSelectSource occ resolvedAddr]) := by
  intro resolvedAddr
  obtain ⟨q0, tagged0, st0⟩ := rel
  have b0 := st0.body
  obtain ⟨sock, hRow, hFbOk, hWRow⟩ := b0.fifoAtSlot
  obtain ⟨esB, m, esA, met, pay, hTx⟩ := hWRow.tx
  have hBNil : esB = [] := List.eq_nil_of_length_eq_zero hTx.posEq
  subst hBNil
  have hViewCons : View mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx (m :: esA) met pay := by
    simpa using hTx.view
  have hFront := front_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
    mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
    mem.coreconvertAsMutSelf_PayloadSliceU8Inst hViewCons
  have hFirst : Udp.first mem u occ.slot = ok (some m) :=
    (UdpLayerSim.first_effect mem u occ.slot (some m)).2 (.socket hRow hFront)
  have hNotBoot : unspecified_source mem m u.bootstrap = ok false :=
    coldWildcard_not_bootstrap_unspecified u.bootstrap hTx.entry (Or.inr rfl)
  have hFbU : coldWildcardFallbackOk occ.family u.source4 u.source6 = true := by
    rw [b0.config.source4, b0.config.source6]; exact hFbOk
  have hNeZero : resolvedAddr ≠ coldWildcardZeroAddr occ.family :=
    coldWildcard_resolved_ne_zero hFbU
  have hRes : resolved m.local u.source4 u.source6 = ok resolvedAddr := by
    rw [hTx.entry.localEq]; exact coldWildcard_resolved_eq occ.family u.source4 u.source6
  have hMLenEq : m.len = UScalar.ofNatCore occ.payload.length (wildcard_wire_length_in_usize hLenBound) := by
    apply UScalar.eq_of_val_eq
    rw [hTx.entry.lenEq, UScalar.ofNatCore_val_eq]
  have hFitsM : fits_family occ.remote m.len u.size4_max u.size6_max = ok true := by
    rw [hMLenEq]
    exact hFits
  have hRoomSum : HEADER.val + m.len.val ≤ Usize.max := by
    rw [UdpLayerSend.header_val, hTx.entry.lenEq]; unfold Udp.maxLength at hLenBound; scalar_tac
  obtain ⟨len, hAdd, hLenEq⟩ := Library.ok_of_spec (Usize.add_spec (x := HEADER) (y := m.len) hRoomSum)
  have hLenVal : len.val = 8 + occ.payload.length := by
    rw [hLenEq, UdpLayerSend.header_val, hTx.entry.lenEq]
  have hWireLen : fictionet_interface_datagrams.length len = ok (UScalar.cast .U32 len) := by
    unfold fictionet_interface_datagrams.length
    have hMax32 : (UScalar.cast .Usize core.num.U32.MAX : Usize).val = 4294967295 := by
      rw [UScalar.cast_val_eq]
      have top : core.num.U32.MAX.val = 4294967295 := rfl
      rw [top, Nat.mod_eq_of_lt (by scalar_tac)]
    have hNotGt : ¬ len > UScalar.cast .Usize core.num.U32.MAX := by
      change ¬ (UScalar.cast .Usize core.num.U32.MAX : Usize).val < len.val
      unfold Udp.maxLength at hLenBound; omega
    simp only [lift, Std.bind_ok, hNotGt, ↓reduceIte]
  have hPrep : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem u now =
      ok (some
        { len := len, least := 0#usize
          requested :=
            { source := resolvedAddr, destination := occ.remote, protocol := PROTOCOL
              tos := 0#u8, hop_limit := occ.hop, df_mode := occ.df, options := ()
              payload := UScalar.cast .U32 len, receiver_limit := none, initializing := false } },
        { u with chosen := occ.slot }) := by
    unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
    simp [hNoErr, hIdle, hNext, hFirst, hNotBoot, Udp.sendable, hTx.entry.entryEq,
      hTx.entry.remoteEq, hRes, hAdd, send_of, hFitsM, hWireLen]
  have hBodyPrep : ColdWildcardBody mem (cfgWithLive c₀ q0.live) { u with chosen := occ.slot }
      q0.res (ups (projectUdpHistory h)) n tagged0 occ 0 (.prepared resolvedAddr) :=
    { slotLt := b0.slotLt, config := b0.config, bootstrapMode := b0.bootstrapMode,
      ephemeral := b0.ephemeral, count := b0.count, slots := b0.slots, ports := b0.ports,
      nodup := b0.nodup, apart := b0.apart, heldPorts := b0.heldPorts,
      errs := b0.errs, sentBound := b0.sentBound, perm := b0.perm, far := b0.far,
      boot := b0.boot, agrees := b0.agrees, queueMap := b0.queueMap,
      headsOther := b0.headsOther, headAtSlot := b0.headAtSlot,
      emptyRow := b0.emptyRow, fifoOther := b0.fifoOther,
      fifoAtSlot := ⟨sock, hRow, rfl, rfl, hNoErr, hFbOk,
        by dsimp only [resolvedAddr]; rw [b0.config.source4, b0.config.source6], hWRow⟩,
      tailsReady := b0.tailsReady, tagPresent := b0.tagPresent, emptyReady := b0.emptyReady }
  exact ⟨hNeZero, len, hLenVal, hPrep, ⟨q0, tagged0, ⟨st0.run, st0.kept, Or.inl hNoErr, hBodyPrep, st0.slotSound⟩⟩⟩

/-- Elimination #2: actual native `Udp.emit` from `.prepared resolvedAddr`
pops the tracked cold wildcard (IPv4 or IPv6), emits exact `Udp.Encodes` at the
reached nonzero source `resolvedAddr` with `wireOut.val.drop 8 = occ.payload`,
advances `turn := occ.slot + 1`, clears `chosen := Usize.MAX`, preserves every
other row `j ≠ occ.slot` and all tail entries, and proves `u'` enters
`RetainedUdpBundleRel`. -/
theorem coldWildcardAdmission_emit_enters_retained
    {mem : memory.Memory UM U P Rows Addr}
    (hRows : RowsLawful (uRowsWcE mem))
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {u : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {occ : ColdWildcardOccurrence} {resolvedAddr : addresses.Address}
    {wcLog : List ColdWildcardEvent} {now : U64} {out : Slice U8}
    (rel : ColdWildcardAdmissionRel mem c₀ facts₀ n u l h occ 0 (.prepared resolvedAddr) wcLog)
    (hSlotLtMax : occ.slot.val + 1 ≤ Usize.max)
    (hLenBound : 8 + occ.payload.length ≤ Udp.maxLength)
    (hOutRoom : out.length = 8 + occ.payload.length) :
    ∃ (u' : UdpState) (wireOut : Slice U8),
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit mem u now out =
        ok (u', wireOut) ∧
      wireOut.length = 8 + occ.payload.length ∧
      wireOut.val.drop 8 = occ.payload ∧
      Udp.Encodes { addrs := coldWildcardEmittedAddrs occ.family u.source4 u.source6 occ.remote }
        ⟨occ.srcPort.val, occ.dstPort.val, octs occ.payload⟩ (octs wireOut.val) ∧
      u'.chosen = core.num.Usize.MAX ∧
      u'.turn.val = occ.slot.val + 1 ∧
      (∀ j, j ≠ occ.slot → (uRowsWcE mem).row u'.rows j = (uRowsWcE mem).row u.rows j) ∧
      RetainedUdpBundleRel mem c₀ facts₀ n u' l h := by
  have rows := udpRowsOkOfLawful hRows
  obtain ⟨q0, tagged0, st0⟩ := rel
  have b0 := st0.body
  obtain ⟨sock, hRow, _, hChosen, hNoErr, hFbOk, hResEq, hWRow⟩ := b0.fifoAtSlot
  obtain ⟨esB, m, esA, met, pay, hTx⟩ := hWRow.tx
  have hBNil : esB = [] := List.eq_nil_of_length_eq_zero hTx.posEq
  subst hBNil
  have hViewCons : View mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx (m :: esA) met pay := by
    simpa using hTx.view
  have hFront := front_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
    mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
    mem.coreconvertAsMutSelf_PayloadSliceU8Inst hViewCons
  have hBoots : Udp.first_boots mem { u with chosen := core.num.Usize.MAX } occ.slot = ok false := by
    unfold Udp.first_boots
    have hF2 : Udp.first mem { u with chosen := core.num.Usize.MAX } occ.slot = ok (some m) :=
      (UdpLayerSim.first_effect mem _ occ.slot (some m)).2 (.socket hRow hFront)
    rw [hF2, Std.bind_ok]
    exact UdpLayerSim.boots_false_of mem _ m
      (coldWildcard_not_bootstrap_unspecified (mem := mem) u.bootstrap hTx.entry (Or.inr rfl))
  have hNonempty : sock.tx.len ≠ 0#usize := by
    intro hz; have hv := hViewCons.len; rw [hz] at hv; simp at hv
  have hMetaAt : met.val[sock.tx.start.val]'hViewCons.start = m := by
    have atStart := hViewCons.slots 0 (by simp)
    rw [Nat.add_zero, Nat.mod_eq_of_lt hViewCons.start, List.getElem?_eq_getElem hViewCons.start,
      Option.some.injEq] at atStart
    exact atStart
  have hDataFits : m.offset.val + m.len.val ≤ pay.length :=
    UdpRing.layout_bounds hViewCons.layout (UdpQueue.run m) (List.mem_map.mpr ⟨m, by simp, rfl⟩)
  have hOpts0 : Meta.options m = ok 0#usize := by
    simp [UdpQueue.options_eq, UdpQueue.optionsOf, hTx.entry.entryEq]
  obtain ⟨body, hFrontData, hBodyOct⟩ := front_data_spec
    mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
    mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst
    sock.tx met pay hViewCons.hmeta hViewCons.hpay hNonempty hViewCons.start
    (by rw [hMetaAt]; exact hDataFits) (by rw [hMetaAt]; exact hOpts0)
  have hBodyBytes : body.val = occ.payload := by
    rw [hBodyOct, hMetaAt]; exact hTx.entry.octetsEq
  have hBodyLen : body.length = occ.payload.length := by
    change body.val.length = _; rw [hBodyBytes]
  have hRoomSum : HEADER.val + m.len.val ≤ Usize.max := by
    rw [UdpLayerSend.header_val, hTx.entry.lenEq]; unfold Udp.maxLength at hLenBound; scalar_tac
  obtain ⟨len, hAdd, hLenEq⟩ := Library.ok_of_spec (Usize.add_spec (x := HEADER) (y := m.len) hRoomSum)
  have hLenVal : len.val = 8 + occ.payload.length := by
    rw [hLenEq, UdpLayerSend.header_val, hTx.entry.lenEq]
  have hOutSize : out.len = len :=
    UScalar.eq_of_val_eq (by rw [Slice.len_val]; exact hOutRoom.trans hLenVal.symm)
  obtain ⟨qPop, hPop, hViewRest⟩ := pop_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
    mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
    mem.coreconvertAsMutSelf_PayloadSliceU8Inst hViewCons
  have hPopFront : Queue.pop_front mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx = ok qPop := by
    rw [UdpQueue.pop_front_eq_pop _ _ _ _ sock.tx hNonempty, hPop]
  obtain ⟨turn', hTurnAdd, hTurnVal⟩ := Library.ok_of_spec (Usize.add_spec (x := occ.slot) (y := 1#usize) hSlotLtMax)
  obtain ⟨oRow, rowBack, hRead, hRowMut⟩ := hRows.1 u.rows occ.slot
  obtain rfl := Library.ok_inj (hRead.symm.trans hRow)
  have hRes : resolved m.local u.source4 u.source6 = ok (coldWildcardResolvedAddr occ.family u.source4 u.source6) := by
    rw [hTx.entry.localEq]; exact coldWildcard_resolved_eq occ.family u.source4 u.source6
  -- Both IPv4 and IPv6 emit branches produce `encoded.out2` with `Udp.Encodes`, `drop 8 = payload`,
  -- and updated socket row `{ sock with tx := qPop, wait_v6 := .None }` (since `headAtSlot` gives `sock.wait_v6 = .None`!).
  have hSockWv6 : sock.wait_v6 = .None := by
    have hh := b0.headAtSlot sock hRow; simpa using hh
  have hEmitCore : ∃ wireOut : Slice U8,
      let newSock : Socket U P := { sock with tx := qPop, wait_v6 := .None }
      let u' : UdpState := { u with rows := rowBack (some newSock), chosen := core.num.Usize.MAX, turn := turn' }
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit mem u now out = ok (u', wireOut) ∧
      wireOut.length = 8 + occ.payload.length ∧
      wireOut.val.drop 8 = occ.payload ∧
      Udp.Encodes { addrs := coldWildcardEmittedAddrs occ.family u.source4 u.source6 occ.remote }
        ⟨occ.srcPort.val, occ.dstPort.val, octs occ.payload⟩ (octs wireOut.val) := by
    have hSameSock : ({ sock with tx := qPop } : Socket U P) = { sock with tx := qPop, wait_v6 := .None } := by
      cases sock; simp only at hSockWv6; subst hSockWv6; rfl
    cases hFam : occ.family with
    | v4 =>
      have hRem := occ.remoteOk; rw [hFam] at hRem
      obtain ⟨dst, hRemV4, _⟩ := hRem
      have hMRem : m.remote = .V4 dst := hTx.entry.remoteEq.trans hRemV4
      obtain ⟨encoded, hWire⟩ := begin_copy_seal_rfc
        (.V4 (core.num.U32.to_be_bytes u.source4) dst)
        (emittedUdpIpv4Addrs (core.num.U32.to_be_bytes u.source4) dst) ⟨rfl, rfl⟩
        occ.srcPort occ.dstPort len body out
        (by rw [hLenVal, hBodyLen]) (by rw [hOutRoom, hLenVal]) (by rw [hLenVal]; exact hLenBound)
      have hWLen : encoded.out2.length = 8 + occ.payload.length := by
        change encoded.out2.val.length = _
        rw [← octs_length encoded.out2.val, hWire.octets, Udp.layout_eq, List.length_append,
          Udp.length_headerBytes, octs_length]
        change 8 + body.length = 8 + occ.payload.length; rw [hBodyLen]
      have hWDrop : encoded.out2.val.drop 8 = occ.payload := by
        apply octs_inj; rw [List.map_drop, hWire.octets, Udp.layout_eq]
        change List.drop Udp.headerLen _ = _; rw [List.drop_left' (Udp.length_headerBytes _), hBodyBytes]
      have hEnc : Udp.Encodes { addrs := coldWildcardEmittedAddrs occ.family u.source4 u.source6 occ.remote }
          ⟨occ.srcPort.val, occ.dstPort.val, octs occ.payload⟩ (octs encoded.out2.val) := by
        rw [hFam, hRemV4, ← hBodyBytes]; exact hWire.encodes
      refine ⟨encoded.out2, ?_, hWLen, hWDrop, by simpa only [hFam] using hEnc⟩
      unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
      rw [hChosen]
      simp [lift, hBoots, hRowMut, hFront, hAdd, hOutSize, hTx.entry.entryEq, hTx.entry.portEq,
        hRes, hFam, coldWildcardResolvedAddr, hFrontData, hMRem, hWire.begin_ok, hWire.tail_ok,
        hWire.copy_ok, hWire.seal_ok, hPopFront, hTurnAdd, hSameSock]
    | v6 =>
      have hRem := occ.remoteOk; rw [hFam] at hRem
      obtain ⟨dst, hRemV6, _⟩ := hRem
      have hMRem : m.remote = .V6 dst := hTx.entry.remoteEq.trans hRemV6
      obtain ⟨encoded, hWire⟩ := begin_copy_seal_rfc
        (.V6 (core.num.U128.to_be_bytes u.source6) dst)
        (emittedUdpIpv6Addrs (core.num.U128.to_be_bytes u.source6) dst) ⟨rfl, rfl⟩
        occ.srcPort occ.dstPort len body out
        (by rw [hLenVal, hBodyLen]) (by rw [hOutRoom, hLenVal]) (by rw [hLenVal]; exact hLenBound)
      have hWLen : encoded.out2.length = 8 + occ.payload.length := by
        change encoded.out2.val.length = _
        rw [← octs_length encoded.out2.val, hWire.octets, Udp.layout_eq, List.length_append,
          Udp.length_headerBytes, octs_length]
        change 8 + body.length = 8 + occ.payload.length; rw [hBodyLen]
      have hWDrop : encoded.out2.val.drop 8 = occ.payload := by
        apply octs_inj; rw [List.map_drop, hWire.octets, Udp.layout_eq]
        change List.drop Udp.headerLen _ = _; rw [List.drop_left' (Udp.length_headerBytes _), hBodyBytes]
      have hEnc : Udp.Encodes { addrs := coldWildcardEmittedAddrs occ.family u.source4 u.source6 occ.remote }
          ⟨occ.srcPort.val, occ.dstPort.val, octs occ.payload⟩ (octs encoded.out2.val) := by
        rw [hFam, hRemV6, ← hBodyBytes]; exact hWire.encodes
      refine ⟨encoded.out2, ?_, hWLen, hWDrop, by simpa only [hFam] using hEnc⟩
      unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
      rw [hChosen]
      simp [lift, hBoots, hRowMut, hFront, hAdd, hOutSize, hTx.entry.entryEq, hTx.entry.portEq,
        hRes, hFam, coldWildcardResolvedAddr, hFrontData, hMRem, hWire.begin_ok, hWire.tail_ok,
        hWire.copy_ok, hWire.seal_ok, hPopFront, hTurnAdd]
  obtain ⟨wireOut, hEmit, hWLen, hWDrop, hEnc⟩ := hEmitCore
  let newSock : Socket U P := { sock with tx := qPop, wait_v6 := .None }
  let u' : UdpState := { u with rows := rowBack (some newSock), chosen := core.num.Usize.MAX, turn := turn' }
  have hRefEq : Udp.refuse mem u occ.slot = ok { u with rows := rowBack (some newSock) } := by
    unfold Udp.refuse; simp [hRowMut, hPop, newSock]
  have hBodySync : ColdWildcardBody mem (cfgWithLive c₀ q0.live) u q0.res (ups (projectUdpHistory h))
      n tagged0 occ 0 .syncedHeld :=
    { slotLt := b0.slotLt, config := b0.config, bootstrapMode := b0.bootstrapMode,
      ephemeral := b0.ephemeral, count := b0.count, slots := b0.slots, ports := b0.ports,
      nodup := b0.nodup, apart := b0.apart, heldPorts := b0.heldPorts,
      errs := b0.errs, sentBound := b0.sentBound, perm := b0.perm, far := b0.far,
      boot := b0.boot, agrees := b0.agrees, queueMap := b0.queueMap,
      headsOther := b0.headsOther, headAtSlot := b0.headAtSlot,
      emptyRow := b0.emptyRow, fifoOther := b0.fifoOther,
      fifoAtSlot := ⟨sock, hRow, hFbOk, hWRow⟩,
      tailsReady := b0.tailsReady, tagPresent := b0.tagPresent, emptyReady := b0.emptyReady }
  obtain ⟨_, _, _, _, hRetBody0⟩ := hBodySync.pop_wildcard_at_head rows (Or.inr rfl) hNoErr hRow hRefEq
  have hRetBody : RetainedUdpNormalBody mem (cfgWithLive c₀ q0.live) u' q0.res
      (ups (projectUdpHistory h)) n tagged0 :=
    { hRetBody0 with
      config := { hRetBody0.config with send_error := Or.inl hNoErr },
      errs := by rw [hNoErr]; exact hRetBody0.errs }
  have hOtherRows : ∀ j, j ≠ occ.slot → (uRowsWcE mem).row u'.rows j = (uRowsWcE mem).row u.rows j :=
    fun j hj => by simpa [u', hj] using (hRows.2.1 u.rows occ.slot sock rowBack hRowMut newSock).2 j
  exact ⟨u', wireOut, hEmit, hWLen, hWDrop, hEnc, rfl, hTurnVal, hOtherRows,
    ⟨q0, tagged0, ⟨st0.run, st0.kept, Or.inl hNoErr, hRetBody, st0.slotSound⟩⟩⟩

/-- Elimination #3 (step 1): from `.prepared resolvedAddr`, actual native
`Udp.unsent` pops the tracked cold wildcard, sets `send_error = some why` at
`occ.slot`, advances `turn := occ.slot + 1`, and enters `.pendingUnsentRefusal why`. -/
theorem coldWildcardAdmission_unsent_to_pending
    {mem : memory.Memory UM U P Rows Addr}
    (hRows : RowsLawful (uRowsWcE mem))
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {u u' : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {occ : ColdWildcardOccurrence} {resolvedAddr : addresses.Address}
    {wcLog : List ColdWildcardEvent} {now : U64} {why : Nr}
    (rel : ColdWildcardAdmissionRel mem c₀ facts₀ n u l h occ 0 (.prepared resolvedAddr) wcLog)
    (hUnsent : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent mem u now why = ok u') :
    u'.chosen = core.num.Usize.MAX ∧
    u'.send_error = some why ∧
    u'.send_error_at = occ.slot ∧
    ColdWildcardAdmissionRel mem c₀ facts₀ n u' l h occ 0 (.pendingUnsentRefusal why)
      (wcLog ++ [.unsentRefusal occ why]) := by
  have rows := udpRowsOkOfLawful hRows
  obtain ⟨q0, tagged0, st0⟩ := rel
  have b0 := st0.body
  obtain ⟨sock, hRow, _, hChosen, hNoErr, hFbOk, _, hWRow⟩ := b0.fifoAtSlot
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent at hUnsent
  rw [hChosen] at hUnsent
  obtain ⟨uRef, hRef, hUnsent⟩ := Library.bind_ok_inv hUnsent
  obtain ⟨t1, _, hUnsent⟩ := Library.bind_ok_inv hUnsent
  cases Library.ok_inj hUnsent
  have hRefOrig : Udp.refuse mem u occ.slot = ok { uRef with chosen := u.chosen } := by
    unfold Udp.refuse at hRef ⊢
    obtain ⟨⟨o, back⟩, hrm, hRef⟩ := Library.bind_ok_inv hRef
    rw [hrm, Std.bind_ok, uncurry_apply_pair]
    cases o with
    | none => cases Library.ok_inj hRef; rfl
    | some sk =>
      obtain ⟨qPop, hPop, hRef⟩ := Library.bind_ok_inv hRef
      change (do
        let tx ← Queue.pop mem.coreconvertAsRefSelf_MetaSliceMetaInst
          mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
          mem.coreconvertAsMutSelf_PayloadSliceU8Inst sk.tx
        ok ({ u with rows := back (some { sk with tx := tx, wait_v6 := .None }) } : UdpState)) =
          ok { uRef with chosen := u.chosen }
      rw [hPop, Std.bind_ok]
      cases Library.ok_inj hRef
      rfl
  have hBodySync : ColdWildcardBody mem (cfgWithLive c₀ q0.live) u q0.res (ups (projectUdpHistory h))
      n tagged0 occ 0 .syncedHeld :=
    { slotLt := b0.slotLt, config := b0.config, bootstrapMode := b0.bootstrapMode,
      ephemeral := b0.ephemeral, count := b0.count, slots := b0.slots, ports := b0.ports,
      nodup := b0.nodup, apart := b0.apart, heldPorts := b0.heldPorts,
      errs := b0.errs, sentBound := b0.sentBound, perm := b0.perm, far := b0.far,
      boot := b0.boot, agrees := b0.agrees, queueMap := b0.queueMap,
      headsOther := b0.headsOther, headAtSlot := b0.headAtSlot,
      emptyRow := b0.emptyRow, fifoOther := b0.fifoOther,
      fifoAtSlot := ⟨sock, hRow, hFbOk, hWRow⟩,
      tailsReady := b0.tailsReady, tagPresent := b0.tagPresent, emptyReady := b0.emptyReady }
  obtain ⟨_, _, _, _, hRet⟩ := hBodySync.pop_wildcard_at_head rows (Or.inr rfl) hNoErr hRow hRefOrig
  have hSlotRow : ∃ sk, (uRowsWcE mem).row uRef.rows occ.slot = ok (some sk) ∧
      uRef.chosen = core.num.Usize.MAX := by
    unfold Udp.refuse at hRef
    obtain ⟨⟨o, back⟩, hrm, hRef⟩ := Library.bind_ok_inv hRef
    obtain ⟨_, _, hrd, hmt⟩ := rows.law.agree u.rows occ.slot
    cases (Library.ok_pair_inj (hmt.symm.trans hrm)).1
    rw [hRow] at hrd; obtain rfl := (Library.ok_inj hrd).symm
    obtain ⟨qPop, _, hRef⟩ := Library.bind_ok_inv hRef
    cases Library.ok_inj hRef
    let next : Socket U P := { sock with tx := qPop, wait_v6 := .None }
    have write := (rows.law.write u.rows occ.slot sock back hrm next).rows occ.slot
    refine ⟨next, ?_, rfl⟩
    change (uRowsWcE mem).row (back (some next)) occ.slot = ok (some next)
    exact write.trans (ite_eq_left rfl)
  obtain ⟨skAt, hSkAt, hChosenRef⟩ := hSlotRow
  have hErrsNil : q0.res.udp.errors = [] := by rw [b0.errs, hNoErr]
  have emptyOutside (i : Usize) (empty : (uRowsWcE mem).row uRef.rows i = ok none) :
      i ≠ occ.slot := by
    intro atSlot
    subst i
    rw [hSkAt] at empty
    cases Library.ok_inj empty
  have hBodyPend : ColdWildcardBody mem (cfgWithLive c₀ q0.live)
      { uRef with turn := t1, send_error := some why, send_error_at := occ.slot }
      q0.res (ups (projectUdpHistory h)) n tagged0 occ 0 (.pendingUnsentRefusal why) :=
    { slotLt := b0.slotLt,
      config := { hRet.config with send_error := Or.inr (ne_unfit b0.slotLt) },
      bootstrapMode := hRet.bootstrapMode, ephemeral := hRet.ephemeral,
      count := hRet.count, slots := hRet.slots, ports := hRet.ports, nodup := hRet.nodup,
      apart := hRet.apart, heldPorts := hRet.heldPorts,
      errs := ⟨rfl, rfl, hErrsNil⟩, sentBound := hRet.sentBound, perm := hRet.perm,
      far := hRet.far, boot := hRet.boot, agrees := hRet.agrees, queueMap := hRet.queueMap,
      headsOther := fun i sk hi _ hRi => hRet.heads i sk hi hRi,
      headAtSlot := fun sk hRi => hRet.heads occ.slot sk b0.slotLt hRi,
      emptyRow := fun i hi hRi => ⟨emptyOutside i hRi, hRet.emptyRow i hi hRi⟩,
      fifoOther := fun i sk hi _ hRi => hRet.fifo i sk hi hRi,
      fifoAtSlot := ⟨skAt, hSkAt, hRet.fifo occ.slot skAt b0.slotLt hSkAt⟩,
      tailsReady := fun i pk hp => hRet.tailsReady i pk (by simpa [ColdWildcardPhase.queuedCheck] using hp),
      tagPresent := hRet.tagPresent, emptyReady := hRet.emptyReady }
  exact ⟨hChosenRef, rfl, rfl, ⟨q0, tagged0, ⟨st0.run, st0.kept, Or.inr (ne_unfit b0.slotLt), hBodyPend, st0.slotSound⟩⟩⟩

/-- Elimination #3 (step 2): from `.pendingUnsentRefusal why`, actual native
`Udp.pull` drains `send_error`, reports exact `.IpResult (some occ.slot) (.Refused why)`,
and hands the table cleanly into `RetainedUdpSyncRel` (and `RetainedUdpBundleRel`
whenever `u'.send_error = none`). -/
theorem coldWildcardAdmission_drain_unsent_enters_retained
    {mem : memory.Memory UM U P Rows Addr}
    (hRows : RowsLawful (uRowsWcE mem))
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {u u' : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {occ : ColdWildcardOccurrence} {why : Nr} {wcLog : List ColdWildcardEvent}
    {now : U64} {p : layer.Pulled Ab}
    (rel : ColdWildcardAdmissionRel mem c₀ facts₀ n u l h occ 0 (.pendingUnsentRefusal why) wcLog)
    (hPull : (UdpTakes mem).pull u now = ok (p, u')) :
    p = .Up (.IpResult (some occ.slot) (.Refused why)) ∧
    ∃ es q' tagged',
      RetainedUdpSyncRel mem c₀ facts₀ n u' (l ++ es) h q' tagged' ∧
      (u'.send_error = none → RetainedUdpBundleRel mem c₀ facts₀ n u' (l ++ es) h) := by
  have rows := udpRowsOkOfLawful hRows
  obtain ⟨q0, tagged0, st0⟩ := rel
  have b0 := st0.body
  obtain ⟨hErr, hAt, hErrsNil⟩ := b0.errs
  have hNotUnfit : u.send_error_at ≠ UNFIT := by rw [hAt]; exact ne_unfit b0.slotLt
  rw [pull_ip_refusal_effect mem u now hErr hNotUnfit] at hPull
  obtain ⟨uPost, hqf, hok⟩ := Library.bind_ok_inv hPull
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hok
  have hBodyCleared : RetainedUdpNormalBody mem (cfgWithLive c₀ q0.live)
      { u with send_error := none } q0.res (ups (projectUdpHistory h)) n tagged0 :=
    { config := { b0.config with send_error := Or.inl rfl },
      bootstrapMode := b0.bootstrapMode, ephemeral := b0.ephemeral,
      count := b0.count, slots := b0.slots, ports := b0.ports, nodup := b0.nodup,
      apart := b0.apart, heldPorts := b0.heldPorts, errs := hErrsNil,
      sentBound := b0.sentBound, perm := b0.perm, far := b0.far, boot := b0.boot,
      agrees := b0.agrees, queueMap := b0.queueMap,
      heads := fun i sk hi hRi hTxNe => by
        by_cases hEq : i = occ.slot
        · subst hEq; exact b0.headAtSlot sk hRi hTxNe
        · exact b0.headsOther i sk hi hEq hRi hTxNe,
      emptyRow := fun i hi hRi => (b0.emptyRow i hi hRi).2,
      fifo := fun i sk hi hRi => by
        by_cases hEq : i = occ.slot
        · subst hEq
          obtain ⟨sk0, hR0, hRet0⟩ := b0.fifoAtSlot
          obtain rfl := Option.some.inj (Library.ok_inj (hR0.symm.trans hRi))
          exact hRet0
        · exact b0.fifoOther i sk hi hEq hRi,
      tailsReady := fun i pk hp => b0.tailsReady i pk (by simpa [ColdWildcardPhase.queuedCheck] using hp),
      tagPresent := b0.tagPresent, emptyReady := b0.emptyReady }
  obtain ⟨es, q', tagged', _, _, hRun', hKept', mode', hSl'⟩ :=
    hBodyCleared.queue_failed_v6_step rows st0.run st0.kept rfl hqf
  refine ⟨by rw [hAt], es, q', tagged', ⟨hRun', hKept', .synced mode'⟩, fun h0 => ?_⟩
  cases mode' with
  | normal hNU b' => exact ⟨q', tagged', ⟨hRun', hKept', hNU, b', hSl' h0⟩⟩
  | unfit _ err _ _ _ _ _ => rw [h0] at err; cases err

end ColdWildcardElim

#print axioms coldWildcardAdmission_prepare_select_source
#print axioms coldWildcardAdmission_emit_enters_retained
#print axioms coldWildcardAdmission_unsent_to_pending
#print axioms coldWildcardAdmission_drain_unsent_enters_retained

end StackGlue.Poll
