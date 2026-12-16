import StackProofs.Top.Glue.PollUdpColdWildcardElim
import StackProofs.Top.Glue.PollUdpColdWildcardPullQuietTracked
import StackProofs.Top.Glue.PollUdpRetainedSourceHead

/-! # Native `Udp.prepare` and `Udp.emit` on a cold wildcard at the head of its row

Read back from the native runs and the one row's queue; no table relation is
used. `prepare` takes the wildcard when its source check held, and also when it
is still unchecked and the host has a source in its family. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardEgressNative

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsEgn (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- The SEND native `prepare` asks IP for `occ`, from the host's sources `s4`
and `s6`, with a UDP datagram of `len` octets. -/
def coldWildcardHeader (occ : ColdWildcardOccurrence) (s4 : U32) (s6 : U128) (len : Usize) :
    layer.Header (fictionet_interface_datagrams.IpSend U32 Unit) :=
  { len := len
    least := 0#usize
    requested :=
      { source := coldWildcardResolvedAddr occ.family s4 s6
        destination := occ.remote
        protocol := PROTOCOL
        tos := 0#u8
        hop_limit := occ.hop
        df_mode := occ.df
        options := ()
        payload := UScalar.cast .U32 len
        receiver_limit := none
        initializing := false } }

/-- What native `prepare` at `now` on `s` did when it chose `occ`: `s1` is the
state the sender selection left, and `header` the SEND it answered. -/
structure ColdWildcardPrepared (mem : memory.Memory UM U P Rows Addr) (n : Usize)
    (s s1 s' : UdpState) (now : U64) (occ : ColdWildcardOccurrence)
    (header : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)) : Prop where
  noError : s.send_error = none
  select : UdpSelectRun mem n s now s1 (some occ.slot)
  state : s' = { s1 with chosen := occ.slot }
  request : header = coldWildcardHeader occ s.source4 s.source6 header.len
  len : header.len.val = 8 + occ.payload.length
  small : 8 + occ.payload.length ≤ Udp.maxLength
  fits : ∀ len : Usize, len.val = occ.payload.length →
    fits_family occ.remote len s.size4_max s.size6_max = ok true

/-- What native `emit` did with `occ`, the first entry of its row: the octets
`wire`, and the state `s'` without that entry. -/
structure ColdWildcardEmitted (mem : memory.Memory UM U P Rows Addr) (s s' : UdpState)
    (occ : ColdWildcardOccurrence) (wire : Slice U8) : Prop where
  length : wire.length = 8 + occ.payload.length
  payload : wire.val.drop 8 = occ.payload
  /-- The layout of RFC 768 with the checksum computed over the source native
  code resolved. -/
  layout : octs wire.val = Udp.layout ⟨occ.srcPort.val, occ.dstPort.val, octs occ.payload⟩
    (Udp.transmittedChecksum (Udp.computedChecksum
      (coldWildcardEmittedAddrs occ.family s.source4 s.source6 occ.remote)
      (Udp.layout ⟨occ.srcPort.val, occ.dstPort.val, octs occ.payload⟩ 0)))
  encodes : Udp.Encodes { addrs := coldWildcardEmittedAddrs occ.family s.source4 s.source6 occ.remote }
    ⟨occ.srcPort.val, occ.dstPort.val, octs occ.payload⟩ (octs wire.val)
  frame : s' = { s with rows := s'.rows, turn := s'.turn, chosen := core.num.Usize.MAX }
  turn : s'.turn.val = occ.slot.val + 1
  count : (uRowsEgn mem).count s'.rows = (uRowsEgn mem).count s.rows
  /-- The entry left; those behind it keep their order, fields and octets. -/
  row : ∃ sock tx' m rest met check, ∃ pay : Slice U8,
    (uRowsEgn mem).row s.rows occ.slot = ok (some sock) ∧
    (uRowsEgn mem).row s'.rows occ.slot = ok (some { sock with tx := tx' }) ∧
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      sock.tx (m :: rest) met pay ∧
    ColdWildcardEntryMatch occ check pay.val m ∧
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      tx' rest met pay
  other : ∀ j, j ≠ occ.slot → (uRowsEgn mem).row s'.rows j = (uRowsEgn mem).row s.rows j

/-- The length of the UDP datagram that carries `len` octets, as native code
computes it and gives it to IP. -/
private theorem wildcard_length {len : Usize} {size : Nat} (hLen : len.val = size)
    (small : 8 + size ≤ Udp.maxLength) :
    ∃ i, HEADER + len = ok i ∧ i.val = 8 + size ∧
      fictionet_interface_datagrams.length i = ok (UScalar.cast .U32 i) := by
  unfold Udp.maxLength at small
  obtain ⟨i, hi, hv⟩ := Library.ok_of_spec (Usize.add_spec (x := HEADER) (y := len) (by
    rw [UdpLayerSend.header_val]; scalar_tac))
  rw [UdpLayerSend.header_val, hLen] at hv
  refine ⟨i, hi, hv, ?_⟩
  unfold fictionet_interface_datagrams.length
  have hMax32 : (UScalar.cast .Usize core.num.U32.MAX : Usize).val = 4294967295 := by
    rw [UScalar.cast_val_eq]
    have top : core.num.U32.MAX.val = 4294967295 := rfl
    rw [top, Nat.mod_eq_of_lt (by scalar_tac)]
  have hNotGt : ¬ i > UScalar.cast .Usize core.num.U32.MAX := by
    change ¬ (UScalar.cast .Usize core.num.U32.MAX : Usize).val < i.val
    omega
  simp only [lift, Std.bind_ok, hNotGt, ↓reduceIte]

/-- A `prepare` that answers a SEND took the row the sender selection chose. -/
theorem prepare_chose {mem : memory.Memory UM U P Rows Addr} {n : Usize} {s s1 s' : UdpState}
    {now : U64} {r : Option Usize}
    {header : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (noError : s.send_error = none) (sel : UdpSelectRun mem n s now s1 r)
    (run : udpPrepare mem s now = ok (some header, s')) :
    ∃ i, r = some i ∧ s' = { s1 with chosen := i } := by
  have hSelect := sel.run
  unfold udpPrepare Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare at run
  simp only [noError] at run
  rw [hSelect] at run
  simp only [bind_ok, Std.uncurry_apply_pair] at run
  cases r with
  | none => cases (Prod.mk.inj (Library.ok_inj run)).1
  | some i =>
    refine ⟨i, rfl, ?_⟩
    obtain ⟨o, _, run⟩ := Library.bind_ok_inv run
    cases o with
    | none => cases (Prod.mk.inj (Library.ok_inj run)).1
    | some m =>
      obtain ⟨unspecified, _, run⟩ := Library.bind_ok_inv run
      cases unspecified with
      | true =>
        simp only [↓reduceIte] at run
        unfold Udp.prepare_unspecified at run
        obtain ⟨b, _, run⟩ := Library.bind_ok_inv run
        cases b with
        | false => cases (Prod.mk.inj (Library.ok_inj run)).1
        | true =>
          simp only [↓reduceIte] at run
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          exact (Prod.mk.inj (Library.ok_inj run)).2.symm
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at run
        obtain ⟨b, _, run⟩ := Library.bind_ok_inv run
        cases b with
        | false => cases (Prod.mk.inj (Library.ok_inj run)).1
        | true =>
          simp only [↓reduceIte] at run
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          exact (Prod.mk.inj (Library.ok_inj run)).2.symm

theorem coldWildcard_prepare_head_of_run {mem : memory.Memory UM U P Rows Addr}
    (laws : RowsOk (uRowsEgn mem)) {n : Usize} {s s' : UdpState} {now : U64}
    {occ : ColdWildcardOccurrence} {check : SourceCheck} {sock : Socket U P} {m : Meta}
    {rest : List Meta} {met : Slice Meta} {pay : Slice U8}
    {header : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (count : (uRowsEgn mem).count s.rows = ok n) (inside : occ.slot.val < n.val)
    (hRow : (uRowsEgn mem).row s.rows occ.slot = ok (some sock))
    (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx (m :: rest) met pay)
    (queued : check = .Unchecked ∨ check = .Held) (entry : ColdWildcardEntryMatch occ check pay.val m)
    (run : udpPrepare mem s now = ok (some header, s')) (selected : s'.chosen = occ.slot) :
    ∃ s1, ColdWildcardPrepared mem n s s1 s' now occ header ∧
      (check = .Unchecked → coldWildcardFallbackOk occ.family s.source4 s.source6 = true) := by
  obtain ⟨s1, r, sel⟩ := udp_select_run laws count now
  have noError : s.send_error = none := by
    cases hErr : s.send_error with
    | none => rfl
    | some _ =>
      simp [Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare, hErr] at run
  obtain ⟨i, rfl, state⟩ := prepare_chose noError sel run
  obtain rfl : i = occ.slot := by rw [← selected, state]
  obtain ⟨d, hRow1⟩ := (sel.rows _ inside).2 sock hRow
  have first : Udp.first mem s1 occ.slot = ok (some m) :=
    (first_effect mem _ _ _).mpr (.socket hRow1 (front_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst (es := rest) view))
  have notBoot := coldWildcard_not_bootstrap_unspecified (mem := mem) s1.bootstrap entry queued
  obtain ⟨b, hSendable, hIff⟩ := sendable_spec mem s1 m
  have frame := sel.frame
  unfold UdpPullFrame at frame
  have hS4 : s1.source4 = s.source4 := by rw [frame]
  have hS6 : s1.source6 = s.source6 := by rw [frame]
  have hZ4 : s1.size4_max = s.size4_max := by rw [frame]
  have hZ6 : s1.size6_max = s.size6_max := by rw [frame]
  have hResolved : resolved m.local s1.source4 s1.source6 =
      ok (coldWildcardResolvedAddr occ.family s.source4 s.source6) := by
    rw [entry.localEq, hS4, hS6]; exact coldWildcard_resolved_eq _ _ _
  have hSelect := sel.run
  unfold udpPrepare Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare at run
  simp only [noError] at run
  rw [hSelect] at run
  simp only [bind_ok, Std.uncurry_apply_pair, first, notBoot, hSendable, Bool.false_eq_true, ↓reduceIte] at run
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    cases (Prod.mk.inj (Library.ok_inj run)).1
  | true =>
    obtain ⟨hSource, hFits⟩ := hIff.mp rfl
    rw [hZ4, hZ6, entry.remoteEq] at hFits
    simp only [↓reduceIte, hResolved, bind_ok] at run
    obtain ⟨len, hAdd, run⟩ := Library.bind_ok_inv run
    obtain ⟨request, hRequest, run⟩ := Library.bind_ok_inv run
    obtain ⟨hHeader, _⟩ := Prod.mk.inj (Library.ok_inj run)
    obtain rfl := Option.some.inj hHeader
    have small : occ.payload.length + 8 ≤ Udp.maxLength := by
      obtain ⟨f, hf, hfLen⟩ := fits_family_ok occ.remote m.len s.size4_max s.size6_max
      rw [← entry.lenEq]; exact hfLen (Library.ok_inj (hf.symm.trans hFits))
    obtain ⟨z, hz, hLen, hWireLen⟩ := wildcard_length entry.lenEq (by omega)
    obtain rfl := Library.ok_inj (hz.symm.trans hAdd)
    unfold send_of at hRequest
    rw [entry.entryEq] at hRequest
    simp only [hWireLen, bind_ok] at hRequest
    obtain rfl := Library.ok_inj hRequest
    refine ⟨s1, ⟨noError, sel, state, ?_, hLen, by omega, fun len' hLen' => ?_⟩, fun hUnchecked => ?_⟩
    · simp only [coldWildcardHeader, entry.remoteEq]
    · rw [show len' = m.len from UScalar.eq_of_val_eq (hLen'.trans entry.lenEq.symm)]; exact hFits
    · rcases hSource with hc | hOk
      · rw [entry.entryEq, hUnchecked] at hc; simp [checkedOf] at hc
      · rw [entry.localEq, entry.remoteEq, hS4, hS6] at hOk
        exact Library.ok_inj ((coldWildcard_source_ok occ.remoteOk _ _).symm.trans hOk)

theorem coldWildcard_emit_head_of_run {mem : memory.Memory UM U P Rows Addr}
    (laws : RowsLawful (uRowsEgn mem)) {s s' : UdpState} {now : U64}
    {occ : ColdWildcardOccurrence} {check : SourceCheck} {sock : Socket U P} {m : Meta}
    {rest : List Meta} {met : Slice Meta} {pay out wire : Slice U8}
    (hRow : (uRowsEgn mem).row s.rows occ.slot = ok (some sock)) (wait : sock.wait_v6 = .None)
    (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx (m :: rest) met pay)
    (queued : check = .Unchecked ∨ check = .Held) (entry : ColdWildcardEntryMatch occ check pay.val m)
    (chosen : s.chosen = occ.slot) (size : out.length = 8 + occ.payload.length)
    (small : 8 + occ.payload.length ≤ Udp.maxLength)
    (run : udpEmit mem s now out = ok (s', wire)) : ColdWildcardEmitted mem s s' occ wire := by
  obtain ⟨o, back, hRead, hMut⟩ := laws.1 s.rows occ.slot
  obtain rfl := Library.ok_inj (hRead.symm.trans hRow)
  obtain ⟨tx', hPop, view'⟩ := pop_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
    mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
    mem.coreconvertAsMutSelf_PayloadSliceU8Inst view
  have hne : sock.tx.len ≠ 0#usize := by
    intro h0; have := view.len; rw [h0] at this; simp at this
  have hFront := front_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
    mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
    mem.coreconvertAsMutSelf_PayloadSliceU8Inst view
  have hFirst : Udp.first mem { s with chosen := core.num.Usize.MAX } occ.slot = ok (some m) :=
    (first_effect mem _ _ _).mpr (.socket hRow hFront)
  have hBoots : Udp.first_boots mem { s with chosen := core.num.Usize.MAX } occ.slot = ok false := by
    unfold Udp.first_boots; rw [hFirst]; simp only [bind_ok]
    exact boots_false_of mem { s with chosen := core.num.Usize.MAX } m
      (coldWildcard_not_bootstrap_unspecified (mem := mem) s.bootstrap entry queued)
  have hResolved : resolved m.local s.source4 s.source6 =
      ok (coldWildcardResolvedAddr occ.family s.source4 s.source6) := by
    rw [entry.localEq]; exact coldWildcard_resolved_eq _ _ _
  have hInside : m.offset.val + m.len.val ≤ pay.length :=
    UdpRing.layout_bounds view.layout (UdpQueue.run m) (List.mem_map.2 ⟨m, List.mem_cons_self, rfl⟩)
  have h0 := view.slots 0 (by simp)
  rw [Nat.add_zero, Nat.mod_eq_of_lt view.start, List.getElem?_eq_getElem view.start,
    Option.some.injEq] at h0
  simp only [List.getElem_cons_zero] at h0
  obtain ⟨d, hData, hDataVal⟩ := front_data_spec mem.coreconvertAsRefSelf_MetaSliceMetaInst
    mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
    mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx met pay view.hmeta view.hpay hne view.start
    (by rw [h0]; exact hInside) (by rw [h0]; simp [UdpQueue.options_eq, UdpQueue.optionsOf, entry.entryEq])
  rw [h0] at hDataVal
  have hPayload : d.val = occ.payload := hDataVal.trans entry.octetsEq
  have hDataLen : d.length = occ.payload.length := by change d.val.length = _; rw [hPayload]
  obtain ⟨len, hLen, hLenVal, _⟩ := wildcard_length entry.lenEq small
  have hLenOut : Slice.len out = len :=
    UScalar.eq_of_val_eq (by rw [slice_len_val, size, hLenVal])
  let addrs := coldWildcardEmittedAddrs occ.family s.source4 s.source6 occ.remote
  -- Both families run the same three writes over their own pseudo-header.
  have hWrites : ∃ out2 : Slice U8,
      udpEmit mem s now out = (do
        let t1 ← occ.slot + 1#usize
        ok ({ s with
          rows := back (some { sock with tx := tx' })
          turn := t1
          chosen := core.num.Usize.MAX }, out2)) ∧
      octs out2.val = Udp.layout ⟨occ.srcPort.val, occ.dstPort.val, octs occ.payload⟩
        (Udp.transmittedChecksum (Udp.computedChecksum addrs
          (Udp.layout ⟨occ.srcPort.val, occ.dstPort.val, octs occ.payload⟩ 0))) ∧
      Udp.Encodes { addrs := addrs } ⟨occ.srcPort.val, occ.dstPort.val, octs occ.payload⟩
        (octs out2.val) := by
    have hSame : ({ sock with wait_v6 := .None, tx := tx' } : Socket U P) = { sock with tx := tx' } := by
      rw [← wait]
    have hRem := entry.remoteEq
    have family := occ.remoteOk
    cases hFam : occ.family <;> rw [hFam] at family <;> obtain ⟨dst, hRemote, _⟩ := family
    · obtain ⟨bcs, hbcs⟩ := begin_copy_seal_rfc (.V4 (core.num.U32.to_be_bytes s.source4) dst)
        (emittedUdpIpv4Addrs (core.num.U32.to_be_bytes s.source4) dst) ⟨rfl, rfl⟩
        occ.srcPort m.port len d out (by omega) (by rw [size, hLenVal]) (by rw [hLenVal]; exact small)
      have hOctets := hbcs.octets
      have hEncodes := hbcs.encodes
      have hAddrs : addrs = emittedUdpIpv4Addrs (core.num.U32.to_be_bytes s.source4) dst := by
        simp only [addrs, hFam, hRemote, coldWildcardEmittedAddrs]
      rw [hPayload, entry.portEq, ← hAddrs] at hOctets hEncodes
      refine ⟨bcs.out2, ?_, hOctets, hEncodes⟩
      rw [hFam] at hResolved
      rw [hRemote] at hRem
      unfold udpEmit Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
      simp [chosen, lift, hBoots, hRem, hResolved, coldWildcardResolvedAddr, hMut, hFront, hLen, hLenOut,
        entry.entryEq, hbcs.begin_ok, hData, hbcs.tail_ok, hbcs.copy_ok, hbcs.seal_ok,
        UdpQueue.pop_front_eq_pop _ _ _ _ _ hne, hPop]
    · obtain ⟨bcs, hbcs⟩ := begin_copy_seal_rfc (.V6 (core.num.U128.to_be_bytes s.source6) dst)
        (emittedUdpIpv6Addrs (core.num.U128.to_be_bytes s.source6) dst) ⟨rfl, rfl⟩
        occ.srcPort m.port len d out (by omega) (by rw [size, hLenVal]) (by rw [hLenVal]; exact small)
      have hOctets := hbcs.octets
      have hEncodes := hbcs.encodes
      have hAddrs : addrs = emittedUdpIpv6Addrs (core.num.U128.to_be_bytes s.source6) dst := by
        simp only [addrs, hFam, hRemote, coldWildcardEmittedAddrs]
      rw [hPayload, entry.portEq, ← hAddrs] at hOctets hEncodes
      refine ⟨bcs.out2, ?_, hOctets, hEncodes⟩
      rw [hFam] at hResolved
      rw [hRemote] at hRem
      unfold udpEmit Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
      simp [chosen, lift, hBoots, hRem, hResolved, coldWildcardResolvedAddr, hMut, hFront, hLen, hLenOut,
        entry.entryEq, hbcs.begin_ok, hData, hbcs.tail_ok, hbcs.copy_ok, hbcs.seal_ok,
        UdpQueue.pop_front_eq_pop _ _ _ _ _ hne, hPop, hSame]
  obtain ⟨out2, hEmit, hOctets, hEncodes⟩ := hWrites
  rw [hEmit] at run
  obtain ⟨t1, hTurn, run⟩ := Library.bind_ok_inv run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
  have written := laws.2.1 _ _ _ _ hMut { sock with tx := tx' }
  have hWrite := written.2
  exact
    { length := by
        change out2.val.length = _
        rw [← octs_length, hOctets, Udp.layout_eq, List.length_append, Udp.length_headerBytes, octs_length]
        rfl
      payload := by
        apply octs_inj
        rw [List.map_drop, hOctets, Udp.layout_eq]
        change List.drop Udp.headerLen _ = _
        rw [List.drop_left' (Udp.length_headerBytes _)]
      layout := hOctets
      encodes := hEncodes
      frame := rfl
      turn := by
        have h := UScalar.add_equiv occ.slot 1#usize
        rw [hTurn] at h
        simpa using h.2.1
      count := written.1
      row := ⟨sock, tx', m, rest, met, check, pay, hRow,
        (hWrite occ.slot).trans (by rw [ite_eq_left rfl]), view, entry, view'⟩
      other := fun j hj => (hWrite j).trans (by rw [ite_eq_right hj]) }

end ColdWildcardEgressNative

#print axioms coldWildcard_prepare_head_of_run
#print axioms coldWildcard_emit_head_of_run

end StackGlue.Poll
