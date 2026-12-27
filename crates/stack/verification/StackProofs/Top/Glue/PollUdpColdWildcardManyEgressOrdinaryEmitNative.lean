import StackProofs.Top.Glue.PollUdpRetainedSourceHead
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressOrdinarySendable
import UdpLayer.Step.Emit
import UdpLayer.Lemmas.Rfc.Copy

/-! # Native `Udp.emit` on the first entry of the chosen row

The entry's datagram is written with its checksum and the entry leaves its row.
Read from the native code and that one row; no table relation is used. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section UdpEmitNative

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsOe (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- What native `emit` did with the first entry of row `s.chosen`: the octets
`wire` of the datagram `d` between the IP addresses `addrs`, and the state `s'`
without that entry. -/
structure UdpHeadEmitted (mem : memory.Memory UM U P Rows Addr) (s s' : UdpState)
    (d : Udp.Datagram) (addrs : Udp.IpAddrs) (wire : Slice U8) : Prop where
  length : wire.length = 8 + d.data.length
  payload : octs (wire.val.drop 8) = d.data
  /-- The layout of RFC 768 with its checksum. -/
  layout : octs wire.val = Udp.layout d (Udp.transmittedChecksum (Udp.computedChecksum addrs (Udp.layout d 0)))
  encodes : Udp.Encodes { addrs := addrs } d (octs wire.val)
  frame : s' = { s with rows := s'.rows, turn := s'.turn, chosen := core.num.Usize.MAX }
  turn : s'.turn.val = s.chosen.val + 1
  count : (uRowsOe mem).count s'.rows = (uRowsOe mem).count s.rows
  /-- The entry left; those behind it keep their order, fields and octets. -/
  row : ∃ sock tx' m rest met, ∃ pay : Slice U8,
    (uRowsOe mem).row s.rows s.chosen = ok (some sock) ∧
    (uRowsOe mem).row s'.rows s.chosen = ok (some { sock with tx := tx', wait_v6 := .None }) ∧
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      sock.tx (m :: rest) met pay ∧
    octs (octetsOf pay.val m) = d.data ∧
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      tx' rest met pay
  other : ∀ j, j ≠ s.chosen → (uRowsOe mem).row s'.rows j = (uRowsOe mem).row s.rows j

/-- Native `emit` from the state a successful `prepare` left, with a buffer of
the header's length. It always returns. -/
theorem udp_emit_head {mem : memory.Memory UM U P Rows Addr}
    (laws : RowsLawful (uRowsOe mem)) {n : Usize} {s : UdpState} {now : U64} {boot : Bootstrap}
    {header : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {sock : Socket U P} {m : Meta} {rest : List Meta} {met : Slice Meta} {pay out : Slice U8}
    {srcPort : U16} {check : SourceCheck} {tos : U8} {ttl : Option U8}
    {df : fictionet_interface_datagrams.DfMode} {addrs : Udp.IpAddrs}
    (count : (uRowsOe mem).count s.rows = ok n) (mode : mem.BOOTSTRAP = ok boot)
    (bootstrap : s.bootstrap.mode = boot) (ready : Ready mem s n header)
    (hRow : (uRowsOe mem).row s.rows s.chosen = ok (some sock))
    (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx (m :: rest) met pay)
    (entry : m.entry = .Outbound srcPort check tos ttl df)
    (wait : ∀ a, m.remote = .V4 a → sock.wait_v6 = .None)
    (sameIp : SameIp header.requested.source header.requested.destination addrs)
    (size : out.length = header.len.val) :
    ∃ s' wire, udpEmit mem s now out = ok (s', wire) ∧
      UdpHeadEmitted mem s s' ⟨srcPort.val, m.port.val, octs (octetsOf pay.val m)⟩ addrs wire := by
  obtain ⟨noError, i, sock0, met0, pay0, m0, rest0, source, initializing, hChosen, lt, hRow0, view0, hFits,
    hAdd, hRequest, _, hCase⟩ := ready
  subst hChosen
  obtain rfl := Option.some.inj (Library.ok_inj (hRow0.symm.trans hRow))
  obtain ⟨sameEntries, rfl, rfl⟩ := view_det view0 view
  obtain ⟨rfl, rfl⟩ := List.cons.inj sameEntries
  obtain ⟨hSource, hDestination⟩ := send_of_addresses hRequest
  rw [hSource, hDestination] at sameIp
  obtain ⟨o, back, hRead, hMut⟩ := laws.1 s.rows s.chosen
  obtain rfl := Library.ok_inj (hRead.symm.trans hRow)
  obtain ⟨tx', hPop, view'⟩ := pop_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
    mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
    mem.coreconvertAsMutSelf_PayloadSliceU8Inst view
  have hne : sock0.tx.len ≠ 0#usize := by
    intro h0; have := view.len; rw [h0] at this; simp at this
  have hFront := front_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
    mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
    mem.coreconvertAsMutSelf_PayloadSliceU8Inst view
  have hInside : m0.offset.val + m0.len.val ≤ pay0.length :=
    UdpRing.layout_bounds view.layout (UdpQueue.run m0) (List.mem_map.2 ⟨m0, List.mem_cons_self, rfl⟩)
  have h0 := view.slots 0 (by simp)
  rw [Nat.add_zero, Nat.mod_eq_of_lt view.start, List.getElem?_eq_getElem view.start,
    Option.some.injEq] at h0
  simp only [List.getElem_cons_zero] at h0
  obtain ⟨d, hData, hDataVal⟩ := front_data_spec mem.coreconvertAsRefSelf_MetaSliceMetaInst
    mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
    mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock0.tx met0 pay0 view.hmeta view.hpay hne view.start
    (by rw [h0]; exact hInside) (by rw [h0]; simp [UdpQueue.options_eq, UdpQueue.optionsOf, entry])
  rw [h0] at hDataVal
  have hPayload : octs (octetsOf pay0.val m0) = octs d.val := by rw [hDataVal]; rfl
  have hDataLen : d.length = m0.len.val := by
    change d.val.length = _
    have : m0.offset.val + m0.len.val ≤ pay0.val.length := hInside
    rw [hDataVal, List.length_take, List.length_drop]; omega
  have hSmall : m0.len.val + 8 ≤ Udp.maxLength := by
    obtain ⟨b, hb, small⟩ := fits_family_ok m0.remote m0.len s.size4_max s.size6_max
    exact small (Library.ok_inj (hb.symm.trans hFits))
  have hLen : header.len.val = 8 + m0.len.val := by
    have add := UScalar.add_equiv HEADER m0.len
    rw [hAdd] at add
    rw [add.2.1, UdpLayerSend.header_val]
  have hLenOut : Slice.len out = header.len := UScalar.eq_of_val_eq (by rw [slice_len_val, size])
  obtain ⟨x, hx, hSame⟩ := udp_addresses_spec source m0.remote addrs sameIp
  obtain ⟨bcs, hbcs⟩ := begin_copy_seal_rfc x addrs hSame srcPort m0.port header.len d out
    (by omega) size (by simp only [Udp.maxLength] at hSmall; omega)
  have hOctets := hbcs.octets
  have hEncodes := hbcs.encodes
  rw [← hPayload] at hOctets hEncodes
  have hFirst : Udp.first mem { s with chosen := core.num.Usize.MAX } s.chosen = ok (some m0) :=
    (first_effect mem _ _ _).mpr (.socket hRow hFront)
  obtain ⟨boots, hBoots, hSourced⟩ : ∃ b,
      Udp.first_boots mem { s with chosen := core.num.Usize.MAX } s.chosen = ok b ∧
      (if b then ok m0.local else resolved m0.local s.source4 s.source6) = ok source := by
    rcases hCase with ⟨_, notBoot, hResolved⟩ | ⟨_, hLocal, isBoot, acquiring, now_⟩
    · refine ⟨false, ?_, by simpa using hResolved⟩
      unfold Udp.first_boots; rw [hFirst]; simp only [bind_ok]
      apply boots_false_of
      rw [← UdpLayerMemory.with_boot mem mode, unspecified_source_spec mem boot m0 _ bootstrap, notBoot boot mode]
    · refine ⟨true, ?_, by simp [hLocal]⟩
      unfold Udp.first_boots; rw [hFirst]; simp only [bind_ok]
      have readable : ∀ j, ∃ o, (uRowsOe mem).row s.rows j = ok o := fun j =>
        let ⟨o, _, h, _⟩ := laws.1 s.rows j; ⟨o, h⟩
      have isAcquiring : boot = .Acquiring := Library.ok_inj (mode.symm.trans acquiring)
      obtain ⟨b, hb, hIff⟩ := boots_spec mem .Acquiring { s with chosen := core.num.Usize.MAX }
        (bootstrap.trans isAcquiring) m0 n count readable
      rw [← UdpLayerMemory.with_boot mem acquiring, hb, hIff.2 ⟨by simp [isBoot, acquiringOf], now_⟩]
  obtain ⟨t1, hTurn, hTurnVal⟩ := ok_of_spec (Usize.add_spec (x := s.chosen) (y := 1#usize)
    (by have := n.hBounds; scalar_tac))
  let s' : UdpState := { s with
    rows := back (some { sock0 with tx := tx', wait_v6 := .None })
    turn := t1
    chosen := core.num.Usize.MAX }
  have hEmit : udpEmit mem s now out = ok (s', bcs.out2) := by
    unfold udpEmit Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
    cases hRemote : m0.remote <;> cases hLocal : source <;>
      simp only [hRemote, hLocal, udp_addresses, Result.ok.injEq, Option.some.injEq] at hx <;>
      try contradiction
    · have w := wait _ hRemote
      simp [s', lift, hBoots, hSourced, hMut, hFront, hAdd, hLenOut, entry, hx, hbcs.begin_ok, hData,
        hbcs.tail_ok, hbcs.copy_ok, hbcs.seal_ok, UdpQueue.pop_front_eq_pop _ _ _ _ _ hne, hPop, hTurn,
        hRemote, hLocal, w]
    · simp [s', lift, hBoots, hSourced, hMut, hFront, hAdd, hLenOut, entry, hx, hbcs.begin_ok, hData,
        hbcs.tail_ok, hbcs.copy_ok, hbcs.seal_ok, UdpQueue.pop_front_eq_pop _ _ _ _ _ hne, hPop, hTurn,
        hRemote, hLocal]
  have written := laws.2.1 _ _ _ _ hMut { sock0 with tx := tx', wait_v6 := .None }
  have hWrite := written.2
  refine ⟨s', bcs.out2, hEmit,
    { length := by
        change bcs.out2.val.length = _
        rw [← octs_length, hOctets, Udp.layout_eq, List.length_append, Udp.length_headerBytes]; rfl
      payload := by
        rw [List.map_drop, hOctets, Udp.layout_eq]
        exact List.drop_left' (Udp.length_headerBytes _)
      layout := hOctets
      encodes := hEncodes
      frame := rfl
      turn := by simpa using hTurnVal
      count := written.1
      row := ⟨sock0, tx', m0, rest0, met0, pay0, hRow,
        (hWrite s.chosen).trans (by rw [ite_eq_left rfl]), view, rfl, view'⟩
      other := fun j hj => (hWrite j).trans (by rw [ite_eq_right hj]) }⟩

end UdpEmitNative

#print axioms udp_emit_head

end StackGlue.Poll
