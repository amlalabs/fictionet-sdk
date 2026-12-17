import StackProofs.Top.Glue.PollUdpExplicitSourceRecheckEntry
import StackProofs.Top.Glue.PollUdpExplicitSourceRecheckRow

/-! # A UDP datagram from a named source, through native `prepare` and `emit`

At the head of the row `prepare` selects, the datagram goes when it fits and a
check held its source, or its source is the interface's own address: the SEND
names exactly the caller's source, and `emit` writes the datagram from it and
takes the entry off its queue. An unchecked entry whose source is the
interface's goes without any check. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section ExplicitUdpEmit

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- The SEND `prepare` asks IP for `occ`: from the source its caller named. -/
structure ExplicitUdpHeader (occ : ExplicitUdpOccurrence)
    (header : fictionet_core.layer.Header Rd) : Prop where
  len : header.len.val = 8 + occ.payload.length
  source : header.requested.source = occ.source
  destination : header.requested.destination = occ.remote
  tos : header.requested.tos = 0#u8
  hop : header.requested.hop_limit = occ.hop
  df : header.requested.df_mode = occ.df
  initializing : header.requested.initializing = false

private theorem header_add_ok {len : Usize} (h : len.val + 8 ≤ Udp.maxLength) :
    ∃ i, HEADER + len = ok i ∧ i.val = 8 + len.val := by
  obtain ⟨i, hi, hiv⟩ := Library.ok_of_spec (Usize.add_spec (x := HEADER) (y := len) (by
    simp only [Udp.maxLength] at h; simp only [HEADER]; scalar_tac))
  exact ⟨i, hi, by rw [hiv, UdpLayerSend.header_val]⟩

/-- Native `prepare` on `occ`'s entry at the head of the selected row. The queue
stays; the SEND goes exactly when `sendable` accepts the entry. -/
theorem udp_explicit_prepare_of_run {mem : memory.Memory UM U P Rows Addr}
    (storage : UdpStorageLaws mem) {s s1 s' : UdpState} {now : U64}
    {occ : ExplicitUdpOccurrence} {sc : SourceCheck} {sock : Socket U P} {m : Meta}
    {after : List Meta} {met : Slice Meta} {pay : Slice U8}
    {answer : Option (fictionet_core.layer.Header Rd)}
    (named : NamedCheck sc) (queued : ExplicitUdpAt mem s occ sc sock [] m after met pay)
    (idle : s.send_error = none) (select : udpSelectSender mem s now = ok (s1, some occ.slot))
    (run : udpPrepare mem s now = ok (answer, s')) :
    (∃ sock', ExplicitUdpAt mem s' occ sc sock' [] m after met pay) ∧
    ((∃ header, answer = some header ∧ ExplicitUdpHeader occ header ∧ s'.chosen = occ.slot ∧
        fits_family m.remote m.len s.size4_max s.size6_max = ok true ∧
        (sc = .Held ∨ source_ok occ.source occ.remote s.source4 s.source6 = ok true)) ∨
      (answer = none ∧ s'.chosen = core.num.Usize.MAX ∧
        (fits_family m.remote m.len s.size4_max s.size6_max = ok false ∨
          (sc ≠ .Held ∧ source_ok occ.source occ.remote s.source4 s.source6 = ok false)))) := by
  have hKeeps := udpSelectSender_rows storage.rows select
  obtain ⟨d, hRow1⟩ := hKeeps.row _ _ queued.rowAt
  have hFirst : Udp.first mem s1 occ.slot = ok (some m) :=
    (first_effect mem _ _ _).mpr (.socket hRow1 (front_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst (es := after) queued.view))
  have hUnspec : unspecified_source mem m s1.bootstrap = ok false := by
    unfold unspecified_source
    rw [queued.entry.entryEq]
    rcases named with rfl | rfl | rfl <;> simp [bind_ok]
  obtain ⟨b, hSendable, hIff⟩ := sendable_spec mem s1 m
  have hS4 : s1.source4 = s.source4 := by rw [hKeeps.fields]
  have hS6 : s1.source6 = s.source6 := by rw [hKeeps.fields]
  have hZ4 : s1.size4_max = s.size4_max := by rw [hKeeps.fields]
  have hZ6 : s1.size6_max = s.size6_max := by rw [hKeeps.fields]
  rw [hS4, hS6, hZ4, hZ6, queued.entry.localEq] at hIff
  have hChecked : checkedOf m.entry = true ↔ sc = .Held := by
    rw [queued.entry.entryEq]
    rcases named with rfl | rfl | rfl <;> simp [checkedOf]
  have hResolved : resolved occ.source s1.source4 s1.source6 = ok occ.source := by
    have hNz := explicit_address_nonzero occ.nonzero
    revert hNz
    cases occ.source <;> intro hNz <;> (unfold resolved; simp [lift, hNz])
  unfold udpPrepare Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare at run
  simp only [idle] at run
  have hSelect := select
  unfold udpSelectSender at hSelect
  rw [hSelect] at run
  simp only [bind_ok, Std.uncurry_apply_pair, hFirst, hUnspec, hSendable, Bool.false_eq_true, ↓reduceIte] at run
  cases b with
  | true =>
    obtain ⟨hSource, hFits⟩ := hIff.mp rfl
    simp only [↓reduceIte, queued.entry.localEq, hResolved, bind_ok] at run
    obtain ⟨i, hAdd, run⟩ := Library.bind_ok_inv run
    obtain ⟨request, hRequest, run⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
    have hMax : m.len.val + 8 ≤ Udp.maxLength := by
      obtain ⟨f, hf, hfLen⟩ := fits_family_ok m.remote m.len s.size4_max s.size6_max
      exact hfLen (Library.ok_inj (hf.symm.trans hFits))
    have hLen : i.val = 8 + occ.payload.length := by
      obtain ⟨z, hz, hzv⟩ := header_add_ok hMax
      rw [Library.ok_inj (hAdd.symm.trans hz), hzv, queued.entry.lenEq]
    unfold send_of at hRequest
    rw [queued.entry.entryEq] at hRequest
    obtain ⟨l, _, hRequest⟩ := Library.bind_ok_inv hRequest
    obtain rfl := Library.ok_inj hRequest
    refine ⟨⟨_, hRow1, queued.view, queued.entry⟩, Or.inl ⟨_, rfl,
      ⟨hLen, rfl, queued.entry.remoteEq, rfl, rfl, rfl, rfl⟩, rfl, hFits, ?_⟩⟩
    rw [queued.entry.remoteEq] at hSource
    exact hSource.imp hChecked.mp id
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
    refine ⟨⟨_, hRow1, queued.view, queued.entry⟩, Or.inr ⟨rfl, rfl, ?_⟩⟩
    obtain ⟨f, hf, _⟩ := fits_family_ok m.remote m.len s.size4_max s.size6_max
    cases f with
    | false => exact Or.inl hf
    | true =>
      obtain ⟨g, hg⟩ := source_ok_ok occ.source m.remote s.source4 s.source6
      right
      refine ⟨fun h => ?_, ?_⟩
      · cases hIff.mpr ⟨Or.inl (hChecked.mpr h), hf⟩
      · rw [queued.entry.remoteEq] at hg hIff hf
        cases g with
        | false => exact hg
        | true => cases hIff.mpr ⟨Or.inr hg, hf⟩

/-- Native `emit` of `occ` from the head of the chosen row: the octets are the
UDP datagram from the named source, with its checksum, and the entry leaves its
queue with every entry behind it as it was. -/
theorem udp_explicit_emit_of_run {mem : memory.Memory UM U P Rows Addr}
    (storage : UdpStorageLaws mem) {s s' : UdpState} {now : U64}
    {occ : ExplicitUdpOccurrence} {sc : SourceCheck} {sock : Socket U P} {m : Meta}
    {after : List Meta} {met : Slice Meta} {pay out out' : Slice U8}
    (named : NamedCheck sc) (queued : ExplicitUdpAt mem s occ sc sock [] m after met pay)
    (chosen : s.chosen = occ.slot) (size : out.length = 8 + occ.payload.length)
    (fits : occ.payload.length + 8 ≤ Udp.maxLength)
    (run : udpEmit mem s now out = ok (s', out')) :
    (∃ A : Udp.IpAddrs, SameIp occ.source occ.remote A ∧
      octs out'.val = Udp.layout ⟨occ.srcPort.val, occ.dstPort.val, octs occ.payload⟩
        (Udp.transmittedChecksum (Udp.computedChecksum A
          (Udp.layout ⟨occ.srcPort.val, occ.dstPort.val, octs occ.payload⟩ 0)))) ∧
    out'.length = out.length ∧ s'.chosen = core.num.Usize.MAX ∧ s'.send_error = s.send_error ∧
    (∃ sock', mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s'.rows occ.slot = ok (some sock') ∧
      View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        sock'.tx after met pay) ∧
    ∀ i, i ≠ occ.slot → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s'.rows i =
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i := by
  have view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx (m :: after) met pay := queued.view
  obtain ⟨o, back, hRead, hMut⟩ := storage.rows.1 s.rows occ.slot
  obtain rfl := Library.ok_inj (hRead.symm.trans queued.rowAt)
  obtain ⟨q', hPop, hView'⟩ := pop_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
    mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
    mem.coreconvertAsMutSelf_PayloadSliceU8Inst view
  have hne : sock.tx.len ≠ 0#usize := by
    intro h0; have := view.len; rw [h0] at this; simp at this
  have hFront := front_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
    mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
    mem.coreconvertAsMutSelf_PayloadSliceU8Inst view
  have hUnspec : unspecified_source mem m s.bootstrap = ok false := by
    unfold unspecified_source
    rw [queued.entry.entryEq]
    rcases named with rfl | rfl | rfl <;> simp [bind_ok]
  have hFirst : Udp.first mem { s with chosen := core.num.Usize.MAX } occ.slot = ok (some m) :=
    (first_effect mem _ _ _).mpr (.socket queued.rowAt hFront)
  have hBoots : Udp.first_boots mem { s with chosen := core.num.Usize.MAX } occ.slot = ok false := by
    unfold Udp.first_boots; rw [hFirst]; simp only [bind_ok]
    exact boots_false_of mem { s with chosen := core.num.Usize.MAX } m hUnspec
  have hResolved : resolved occ.source s.source4 s.source6 = ok occ.source := by
    have hNz := explicit_address_nonzero occ.nonzero
    revert hNz
    cases occ.source <;> intro hNz <;> (unfold resolved; simp [lift, hNz])
  have hEntry := queued.entry
  have hInside : m.offset.val + m.len.val ≤ pay.length :=
    UdpRing.layout_bounds view.layout (UdpQueue.run m) (List.mem_map.2 ⟨m, List.mem_cons_self, rfl⟩)
  have h0 := view.slots 0 (by simp)
  rw [Nat.add_zero, Nat.mod_eq_of_lt view.start, List.getElem?_eq_getElem view.start,
    Option.some.injEq] at h0
  simp only [List.getElem_cons_zero] at h0
  obtain ⟨d, hData, hDataVal⟩ := front_data_spec mem.coreconvertAsRefSelf_MetaSliceMetaInst
    mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
    mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx met pay view.hmeta view.hpay hne view.start
    (by rw [h0]; exact hInside) (by rw [h0]; simp [UdpQueue.options_eq, UdpQueue.optionsOf, hEntry.entryEq])
  rw [h0] at hDataVal
  have hPayload : d.val = occ.payload := hDataVal.trans hEntry.octetsEq
  have hDataLen : d.length = occ.payload.length := by
    change d.val.length = _; rw [hPayload]
  obtain ⟨A, hA⟩ : ∃ A : Udp.IpAddrs, SameIp occ.source occ.remote A := by
    have hFam := occ.sameFamily
    revert hFam
    cases occ.source with
    | V4 a =>
      cases occ.remote with
      | V4 b =>
        exact fun _ => ⟨Udp.IpAddrs.v4 (octs a.val) (octs b.val)
          (by rw [octs_length]; exact a.property) (by rw [octs_length]; exact b.property), rfl, rfl⟩
      | V6 _ => intro h; simp [same_family] at h
    | V6 a =>
      cases occ.remote with
      | V4 _ => intro h; simp [same_family] at h
      | V6 b =>
        exact fun _ => ⟨Udp.IpAddrs.v6 (octs a.val) (octs b.val)
          (by rw [octs_length]; exact a.property) (by rw [octs_length]; exact b.property), rfl, rfl⟩
  obtain ⟨x, hx, hSame⟩ := udp_addresses_spec occ.source occ.remote A hA
  obtain ⟨lenU, hLenU, hLenVal⟩ := header_add_ok (len := m.len) (by rw [hEntry.lenEq]; exact fits)
  rw [hEntry.lenEq] at hLenVal
  have hLenOut : Slice.len out = lenU :=
    UScalar.eq_of_val_eq (by rw [slice_len_val, size, hLenVal])
  obtain ⟨bcs, hbcs⟩ := begin_copy_seal_rfc x A hSame occ.srcPort m.port lenU d out
    (by omega) (by rw [size, hLenVal]) (by simp only [Udp.maxLength] at fits; omega)
  have hOctets : octs bcs.out2.val =
      Udp.layout ⟨occ.srcPort.val, occ.dstPort.val, octs occ.payload⟩
        (Udp.transmittedChecksum (Udp.computedChecksum A
          (Udp.layout ⟨occ.srcPort.val, occ.dstPort.val, octs occ.payload⟩ 0))) := by
    have hLay := hbcs.octets
    rw [hPayload, hEntry.portEq] at hLay
    exact hLay
  have hOutLen : bcs.out2.length = out.length := by
    change bcs.out2.val.length = _
    rw [← octs_length, hOctets, Udp.layout_eq, List.length_append, Udp.length_headerBytes, octs_length, size]
    rfl
  let wait := match occ.remote with | .V4 _ => sock.wait_v6 | .V6 _ => WaitV6.None
  have hEmit : udpEmit mem s now out = (do
      let t1 ← occ.slot + 1#usize
      ok ({ s with
        rows := back (some { sock with tx := q', wait_v6 := wait })
        turn := t1
        chosen := core.num.Usize.MAX }, bcs.out2)) := by
    unfold udpEmit Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
    cases hRemote : occ.remote <;> cases hSource : occ.source <;>
      simp only [hRemote, hSource, udp_addresses, Result.ok.injEq, Option.some.injEq] at hx <;>
      try contradiction
    all_goals
      rw [hSource] at hResolved
      have hLocal := hEntry.localEq
      have hRem := hEntry.remoteEq
      rw [hSource] at hLocal
      rw [hRemote] at hRem
      simp [chosen, lift, hBoots, hLocal, hRem, hResolved, hMut, hFront, hLenU, hLenOut,
        hEntry.entryEq, hx, hbcs.begin_ok, hData, hbcs.tail_ok, hbcs.copy_ok, hbcs.seal_ok,
        UdpQueue.pop_front_eq_pop _ _ _ _ _ hne, hPop, hRemote, wait]
  rw [hEmit] at run
  obtain ⟨t1, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
  have hWrite := (storage.rows.2.1 _ _ _ _ hMut { sock with tx := q', wait_v6 := wait }).2
  exact ⟨⟨A, hA, hOctets⟩, hOutLen, rfl, rfl,
    ⟨_, (hWrite occ.slot).trans (by rw [ite_eq_left rfl]), hView'⟩,
    fun i hi => (hWrite i).trans (by rw [ite_eq_right hi])⟩

end ExplicitUdpEmit

#print axioms udp_explicit_prepare_of_run
#print axioms udp_explicit_emit_of_run

end StackGlue.Poll
