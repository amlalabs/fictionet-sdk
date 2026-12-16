import StackProofs.Top.Glue.PollPublicUdpBorrowedExchangeColdStart
import StackProofs.Top.Glue.PollBuilderPrePollUdpPlaceholder

/-! # Cold borrowed-slice UDP pair setup and omitted-poll checks

From cold `StandardBorrowedSocketStartBeforeSync` (with zero prior
`InterfaceOf.poll`), executes actual `add_udp` twice (`hA ≠ hB`), wildcard
`bind` twice storing `checked4 = SourceCheck.Unchecked` and
`checked6 = SourceCheck.Unchecked`, and nonempty `send_slice`
(`0 < data.length ≤ 1452`) queuing an IPv4 family-zero placeholder
(`mPre.local = V4 [0; 4]`, `mPre.entry = Outbound portA Unchecked ...`) while
keeping socket-layer enqueue distinct from lower-layer `Udp.call .Send`
(which returns `DoesNotFit` on the cold host) and proving `WouldBlock` on both
handles when `InterfaceOf.poll` is omitted. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section BorrowedColdPairSetup

private abbrev borrowUdpMem := borrowUdpMemory .Off
private abbrev borrowUdpSockMem := borrowUdpSocketsMemory .Off
private abbrev BorrowRow := Socket (Slice Meta) (Slice U8)
private abbrev bMetaRead := borrowUdpMem.coreconvertAsRefSelf_MetaSliceMetaInst
private abbrev bMetaWrite := borrowUdpMem.coreconvertAsMutSelf_MetaSliceMetaInst
private abbrev bPayRead := borrowUdpMem.coreconvertAsRefSelf_PayloadSliceU8Inst
private abbrev bPayWrite := borrowUdpMem.coreconvertAsMutSelf_PayloadSliceU8Inst

private theorem thenOk {α β : Type} {run : Result α} {a : α} {f : α → Result β} {target : Result β}
    (first : run = ok a) (rest : f a = target) :
    (do let x ← run; f x) = target := by
  rw [first, Std.bind_ok, rest]

private abbrev coldBorrowWildcard : addresses.Address := .V4 (Array.repeat 4#usize 0#u8)

private theorem cold_empty_queue_view :
    UdpQueue.View bMetaRead bPayRead concreteEmptyQueue []
      concreteEmptyQueue.meta concreteEmptyQueue.payload := by
  refine ⟨rfl, rfl, by decide, rfl, by decide, ?_, ?_, rfl, ?_, ?_⟩
  · change (0 : Nat) < (concreteMetaSlice Meta.EMPTY Meta.EMPTY).val.length
    simp [concreteMetaSlice, mkSlice_val]
  · intro k hk; simp at hk
  · have hP : concreteEmptyQueue.payload.length = 1452 := concretePayloadSlice_length 0#u8 0#u8
    rw [hP]; scalar_tac
  · change (concreteMetaSlice Meta.EMPTY Meta.EMPTY).length +
      (concreteMetaSlice Meta.EMPTY Meta.EMPTY).length ≤ Usize.max
    have hL : (concreteMetaSlice Meta.EMPTY Meta.EMPTY).length = 2 := by
      simp [Slice.length, concreteMetaSlice, mkSlice_val]
    rw [hL]; scalar_tac

private theorem cold_setup_rows_len : concreteUdpArenas.rows.len = 2#usize := by
  apply UScalar.eq_of_val_eq
  simp [Slice.len, concreteUdpArenas, mkSlice_val]

/-- From cold `StandardBorrowedSocketStartBeforeSync` (with NO prior
`InterfaceOf.poll`), executes actual `add_udp` × 2, wildcard `bind` × 2 storing
`checked4 = .Unchecked` and `checked6 = .Unchecked`, and nonempty `send_slice`
queuing `mPre` with `mPre.local = V4 [0; 4]` and `mPre.entry = .Outbound portA .Unchecked ...`,
while proving lower-layer `Udp.call .Send` returns `DoesNotFit` on cold `s₄.udp.udp`
and `recv_slice` returns `WouldBlock` on both handles without polling. -/
theorem standard_borrowed_cold_udp_pair_send_without_poll
    {id : U32} {tcpKey udpKey : Std.Array U8 32#usize}
    {tcpHost : AppBorrowTcpHost} {udpState : AppBorrowUdpState} {ss : AppBorrowSockets}
    (start : StandardBorrowedSocketStartBeforeSync id tcpKey udpKey tcpHost udpState ss)
    (portA portB : U16) (nonzeroA : portA ≠ 0#u16) (nonzeroB : portB ≠ 0#u16)
    (distinctPorts : portA ≠ portB)
    (ip : Array U8 4#usize) (remoteValid : core.num.U32.from_be_bytes ip ≠ 0#u32)
    (data out : Slice U8) (nonempty : 0 < data.length) (fits : data.length ≤ 1452) :
    ∃ (hA hB : sockets.UdpHandle) (s₁ s₂ s₃ s₄ s₅ : AppBorrowSockets)
      (qTx : Queue (Slice Meta) (Slice U8)) (mPre : Meta) (met : Slice Meta) (pay : Slice U8),
      sockets.SocketSet.add_udp borrowTcpSocketsMemory borrowUdpSockMem ss = ok (.Ok hA, s₁) ∧
      sockets.SocketSet.add_udp borrowTcpSocketsMemory borrowUdpSockMem s₁ = ok (.Ok hB, s₂) ∧
      borrowedUdpBind s₂ hA portA = ok (.Ok (), s₃) ∧
      borrowedUdpBind s₃ hB portB = ok (.Ok (), s₄) ∧
      borrowedUdpSend s₄ hA data ⟨⟨.V4 ip, portB⟩, none⟩ = ok (.Ok (), s₅) ∧
      (∀ (now : U64) (req : fictionet_interface_datagrams_with_ports.SendRequest (Slice U8))
          (sendOut : Slice U8), req.options.val = [] →
        Udp.call (borrowUdpMemory .Off) s₄.udp.udp now (.Send req) sendOut =
          ok (some (.Sent (.Refused .DoesNotFit)), s₄.udp.udp, sendOut)) ∧
      hA.row = 0#u32 ∧ hB.row = 1#u32 ∧ hA.tag ≠ 0#u64 ∧ hB.tag ≠ 0#u64 ∧ hA ≠ hB ∧
      s₅.tcp = ss.tcp ∧ s₅.config_gen = 0#u64 ∧ s₅.arrived_changed = false ∧ s₅.udp_quiet = false ∧
      s₅.udp.count = 2#usize ∧ s₅.udp.set = id ∧
      s₅.udp.entries.val.length = 2 ∧
      (∀ (i : Nat) (e : sockets.UdpEntry),
        s₅.udp.entries.val[i]? = some e → e.pending.len = core.num.Usize.MAX) ∧
      s₅.udp.udp = { ss.udp.udp with
        rows := mkSlice
          [{ concreteEmptySocket with port := portA, checked4 := .Unchecked, checked6 := .Unchecked, tx := qTx },
           { concreteEmptySocket with port := portB, checked4 := .Unchecked, checked6 := .Unchecked }]
          (by simp) } ∧
      UdpQueue.View bMetaRead bPayRead qTx [mPre] met pay ∧
      mPre.local = coldBorrowWildcard ∧ mPre.remote = .V4 ip ∧ mPre.port = portB ∧
      mPre.entry = .Outbound portA .Unchecked 0#u8 none .Want ∧
      UdpQueue.octetsOf pay.val mPre = data.val ∧
      sockets.udp.UdpSockets.row_of borrowUdpSockMem s₅.udp hA = ok (.Ok 0#usize) ∧
      sockets.udp.UdpSockets.row_of borrowUdpSockMem s₅.udp hB = ok (.Ok 1#usize) ∧
      borrowedUdpRecv s₅ hA out = ok (.Err .WouldBlock, s₅, out) ∧
      borrowedUdpRecv s₅ hB out = ok (.Err .WouldBlock, s₅, out) ∧
      (∀ dest, ¬ BorrowedUdpReceiveObserved s₅ hA out dest data.val) ∧
      (∀ dest, ¬ BorrowedUdpReceiveObserved s₅ hB out dest data.val) ∧
      s₂.udp.udp = ss.udp.udp ∧
      s₃.udp.udp = { ss.udp.udp with rows := (mkSlice
        [{ concreteEmptySocket with port := portA, checked4 := .Unchecked, checked6 := .Unchecked },
         concreteEmptySocket] (by simp)) } ∧
      s₄.udp.udp = { ss.udp.udp with rows := (mkSlice
        [{ concreteEmptySocket with port := portA, checked4 := .Unchecked, checked6 := .Unchecked },
         { concreteEmptySocket with port := portB, checked4 := .Unchecked, checked6 := .Unchecked }] (by simp)) } ∧
      sockets.udp.UdpSockets.row_of borrowUdpSockMem s₂.udp hA = ok (.Ok 0#usize) ∧
      sockets.udp.UdpSockets.row_of borrowUdpSockMem s₃.udp hB = ok (.Ok 1#usize) ∧
      sockets.udp.UdpSockets.row_of borrowUdpSockMem s₄.udp hA = ok (.Ok 0#usize) := by
  obtain ⟨t1, ht1⟩ := tag_of_exists id 1#u32
  have hNz1 : t1 ≠ 0#u64 := tag_of_ne_zero ht1 (by decide)
  have hR0 := concrete_row_u32_zero
  have hR1 : sockets.row_u32 1#usize = ok (some 1#u32) := by
    unfold sockets.row_u32; simp only [lift, Std.bind_ok]
    have hCastMax : (UScalar.cast UScalarTy.Usize core.num.U32.MAX : Usize).val = 2 ^ 32 - 1 := by
      rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt usize_max_ge_u32_max]; rfl
    have hNG : ¬ ((1#usize : Usize) > UScalar.cast .Usize core.num.U32.MAX) := by
      intro h; have : (1#usize : Usize).val > (UScalar.cast UScalarTy.Usize core.num.U32.MAX : Usize).val := h
      rw [hCastMax] at this; change 1 > 2 ^ 32 - 1 at this; omega
    simp only [hNG, ↓reduceIte, concrete_cast_usize_1_u32]
  have hGen1 : (0#u32 : U32) + 1#u32 = ok 1#u32 := by
    obtain ⟨x, hx, hxv⟩ := Library.ok_of_spec (U32.add_spec (x := 0#u32) (y := 1#u32) (by scalar_tac))
    rwa [show x = 1#u32 from UScalar.eq_of_val_eq hxv] at hx
  have hCnt1 : (0#usize : Usize) + 1#usize = ok 1#usize := StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl
  have hCnt2 : (1#usize : Usize) + 1#usize = ok 2#usize := StackDifftest.usize_add_eq 1#usize 1#usize 2#usize rfl
  have hRows2 : borrowUdpMem.fictionet_corelayerRowsSelf_RowsSocketInst.count ss.udp.udp.rows = ok 2#usize := by
    rw [start.udpRows]
    simp [borrowUdpMem, borrowUdpMemory, layer.Rows.Blanket, layer.Rows.Blanket.count,
      core.convert.AsRefMut, core.convert.AsRefMut.as_ref,
      Slice.Insts.CoreConvertAsRefSlice, Slice.Insts.CoreConvertAsRefSlice.as_ref,
      cold_setup_rows_len]
  let hA : sockets.UdpHandle := { tag := t1, row := 0#u32 }
  let hB : sockets.UdpHandle := { tag := t1, row := 1#u32 }
  let e1 : sockets.UdpEntry := { sockets.UdpEntry.EMPTY with tag := t1, generation := 1#u32, state := .Named }
  let es1 : Slice sockets.UdpEntry := mkSlice [e1, sockets.UdpEntry.EMPTY] (by simp)
  let es2 : Slice sockets.UdpEntry := mkSlice [e1, e1] (by simp)
  let s₁ : AppBorrowSockets := { ss with udp := { ss.udp with entries := es1, count := 1#usize } }
  let s₂ : AppBorrowSockets := { ss with udp := { ss.udp with entries := es2, count := 2#usize } }
  have hAdd1 : sockets.SocketSet.add_udp borrowTcpSocketsMemory borrowUdpSockMem ss = ok (.Ok hA, s₁) := by
    unfold sockets.SocketSet.add_udp sockets.udp.UdpSockets.add sockets.udp.UdpSockets.rows
    dsimp only [borrowUdpSockMem, borrowUdpSocketsMemory]
    rw [hRows2, Std.bind_ok]
    unfold sockets.udp.UdpSockets.add_loop
    have hGet0 : concreteUdpEntries[0#usize]? = some sockets.UdpEntry.EMPTY := by
      rw [slice_getElem?_eq_val]; simp [concreteUdpEntries, mkSlice_val]
    have hSet0 : concreteUdpEntries.set_opt 0#usize (some e1) = es1 :=
      mkSlice2_set_opt_0 sockets.UdpEntry.EMPTY sockets.UdpEntry.EMPTY e1
    simp only [show (0#usize : Usize) < 2#usize by decide, ↓reduceIte,
      start.udpEntries, start.udpCount, start.udpSet,
      core.convert.AsMutMut, core.convert.AsMutMut.as_mut,
      Slice.Insts.CoreConvertAsMutSlice, Slice.Insts.CoreConvertAsMutSlice.as_mut,
      core.slice.Slice.get_mut, hGet0, Std.bind_ok, uncurry_apply_pair,
      sockets.UdpEntry.EMPTY, show (0#u32 : U32) < core.num.U32.MAX by decide,
      hGen1, ht1, hCnt1, hR0]
    simp only [hA, s₁, ← hSet0, e1, sockets.UdpEntry.EMPTY, start.udpSet]
  have hAdd2 : sockets.SocketSet.add_udp borrowTcpSocketsMemory borrowUdpSockMem s₁ = ok (.Ok hB, s₂) := by
    unfold sockets.SocketSet.add_udp sockets.udp.UdpSockets.add sockets.udp.UdpSockets.rows
    dsimp only [borrowUdpSockMem, borrowUdpSocketsMemory]
    rw [show s₁.udp.udp.rows = ss.udp.udp.rows from rfl, hRows2, Std.bind_ok]
    unfold sockets.udp.UdpSockets.add_loop
    have hGet0 : es1[0#usize]? = some e1 := by rw [slice_getElem?_eq_val]; simp [es1, mkSlice_val]
    have hGet1 : es1[1#usize]? = some sockets.UdpEntry.EMPTY := by
      rw [slice_getElem?_eq_val]; simp [es1, mkSlice_val]
    have hSet0Id : es1.set_opt 0#usize (some e1) = es1 := mkSlice2_set_opt_0 e1 sockets.UdpEntry.EMPTY e1
    have hSet1 : es1.set_opt 1#usize (some e1) = es2 := mkSlice2_set_opt_1 e1 sockets.UdpEntry.EMPTY e1
    have hE1St : e1.state = .Named := rfl
    simp only [s₁, show (0#usize : Usize) < 2#usize by decide, ↓reduceIte,
      core.convert.AsMutMut, core.convert.AsMutMut.as_mut,
      Slice.Insts.CoreConvertAsMutSlice, Slice.Insts.CoreConvertAsMutSlice.as_mut,
      core.slice.Slice.get_mut, hGet0, hE1St, Bool.false_eq_true, Std.bind_ok, uncurry_apply_pair,
      hSet0Id, hCnt1]
    unfold sockets.udp.UdpSockets.add_loop
    simp only [show (1#usize : Usize) < 2#usize by decide, ↓reduceIte, start.udpSet,
      core.convert.AsMutMut.as_mut, Slice.Insts.CoreConvertAsMutSlice.as_mut,
      core.slice.Slice.get_mut, hGet1, Std.bind_ok, uncurry_apply_pair,
      sockets.UdpEntry.EMPTY, show (0#u32 : U32) < core.num.U32.MAX by decide,
      hGen1, ht1, hCnt2, hR1]
    simp only [hB, s₂, ← hSet1, e1, sockets.UdpEntry.EMPTY, start.udpSet]
  have hRowOfA : ∀ (u : AppBorrowUdpState),
      sockets.udp.UdpSockets.row_of borrowUdpSockMem
        { ss.udp with udp := u, entries := es2, count := 2#usize } hA = ok (.Ok 0#usize) := by
    intro u; unfold sockets.udp.UdpSockets.row_of
    have hTag : e1.tag = t1 := rfl
    simp only [hA, concrete_cast_u32_0_usize, lift, borrowUdpSockMem, borrowUdpSocketsMemory,
      core.convert.AsRefMut.as_ref, Slice.Insts.CoreConvertAsRefSlice.as_ref,
      core.slice.Slice.get, core.slice.index.Usize.get, slice_getElem?_eq_val,
      es2, mkSlice_val, concrete_usize0_val, List.getElem?_cons_zero, Std.bind_ok, hTag, ↓reduceIte]
  have hRowOfB : ∀ (u : AppBorrowUdpState),
      sockets.udp.UdpSockets.row_of borrowUdpSockMem
        { ss.udp with udp := u, entries := es2, count := 2#usize } hB = ok (.Ok 1#usize) := by
    intro u; unfold sockets.udp.UdpSockets.row_of
    have hTag : e1.tag = t1 := rfl
    simp only [hB, concrete_cast_u32_1_usize, lift, borrowUdpSockMem, borrowUdpSocketsMemory,
      core.convert.AsRefMut.as_ref, Slice.Insts.CoreConvertAsRefSlice.as_ref,
      core.slice.Slice.get, core.slice.index.Usize.get, slice_getElem?_eq_val,
      es2, mkSlice_val, concrete_usize1_val, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Std.bind_ok, hTag, ↓reduceIte]
  let rowA0 : BorrowRow := { concreteEmptySocket with port := portA, checked4 := .Unchecked, checked6 := .Unchecked }
  let rowB0 : BorrowRow := { concreteEmptySocket with port := portB, checked4 := .Unchecked, checked6 := .Unchecked }
  let s₃ : AppBorrowSockets :=
    { s₂ with udp := { s₂.udp with udp := { ss.udp.udp with rows := mkSlice [rowA0, concreteEmptySocket] (by simp) } } }
  let s₄ : AppBorrowSockets :=
    { s₂ with udp := { s₂.udp with udp := { ss.udp.udp with rows := mkSlice [rowA0, rowB0] (by simp) } } }
  have hBindRow : ∀ (p : U16), p ≠ 0#u16 →
      Socket.bind bMetaRead bMetaWrite bPayRead bPayWrite concreteEmptySocket ⟨none, p, none⟩ =
        ok (.Bound ⟨none, p, none⟩, { concreteEmptySocket with port := p }) ∧
      Socket.check_source bMetaRead bMetaWrite bPayRead bPayWrite borrowUdpMem.AddressListInst
        { concreteEmptySocket with port := p } 0#u32 0#u128 ss.udp.udp.addresses =
        ok { concreteEmptySocket with port := p, checked4 := .Unchecked, checked6 := .Unchecked } := by
    intro p hp
    refine ⟨?_, ?_⟩
    · unfold Socket.bind
      simp only [hp, ↓reduceIte, UdpEffect.socket_receive_port_eq, Std.bind_ok, concreteEmptySocket]
    · unfold Socket.check_source
      simp only [concreteEmptySocket, borrow_check_wildcard4_zero, borrow_check_wildcard6_zero, Std.bind_ok]
      exact thenOk (borrow_check_sources_empty concreteEmptyQueue 0#u32 0#u128 ss.udp.udp.addresses rfl) rfl
  have hBindA : borrowedUdpBind s₂ hA portA = ok (.Ok (), s₃) := by
    have hM0 : borrowUdpMem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s₂.udp.udp.rows 0#usize =
        ok (some concreteEmptySocket, fun o => s₂.udp.udp.rows.set_opt 0#usize o) := by
      apply borrow_mutable_row s₂.udp 0#usize concreteEmptySocket
      change ss.udp.udp.rows.val[0]? = _; rw [start.udpRows]; simp [concreteUdpArenas, mkSlice_val]
    have hSetR0 : s₂.udp.udp.rows.set_opt 0#usize (some rowA0) = mkSlice [rowA0, concreteEmptySocket] (by simp) := by
      change ss.udp.udp.rows.set_opt 0#usize (some rowA0) = _
      rw [start.udpRows]; exact mkSlice2_set_opt_0 concreteEmptySocket concreteEmptySocket rowA0
    have hRun : sockets.udp_calls.UdpSockets.bind borrowUdpSockMem s₂.udp hA { address := none, port := portA } =
        ok (.Ok (), s₃.udp) := by
      have hChk : Socket.check_source bMetaRead bMetaWrite bPayRead bPayWrite borrowUdpMem.AddressListInst
          { concreteEmptySocket with port := portA } s₂.udp.udp.source4 s₂.udp.udp.source6 s₂.udp.udp.addresses =
          ok rowA0 := by
        change Socket.check_source bMetaRead bMetaWrite bPayRead bPayWrite borrowUdpMem.AddressListInst
          { concreteEmptySocket with port := portA } ss.udp.udp.source4 ss.udp.udp.source6 ss.udp.udp.addresses =
          ok rowA0
        rw [start.udpSource4, start.udpSource6]
        exact (hBindRow portA nonzeroA).2
      have values : s₂.udp.udp.rows = mkSlice [concreteEmptySocket, concreteEmptySocket] (by simp) := by
        change ss.udp.udp.rows = _
        rw [start.udpRows]
        rfl
      have count : borrowUdpMem.fictionet_corelayerRowsSelf_RowsSocketInst.count s₂.udp.udp.rows = ok 2#usize := by
        rw [values]
        exact borrow_rows_count2 concreteEmptySocket concreteEmptySocket
      have row0 : borrowUdpMem.fictionet_corelayerRowsSelf_RowsSocketInst.row s₂.udp.udp.rows 0#usize = ok (some concreteEmptySocket) := by
        rw [values]
        exact borrow_rows_get0 concreteEmptySocket concreteEmptySocket
      have row1 : borrowUdpMem.fictionet_corelayerRowsSelf_RowsSocketInst.row s₂.udp.udp.rows 1#usize = ok (some concreteEmptySocket) := by
        rw [values]
        exact borrow_rows_get1 concreteEmptySocket concreteEmptySocket
      have apart : Udp.port_overlaps borrowUdpMem s₂.udp.udp ⟨none, portA, none⟩ = ok false := by
        simpa [concreteEmptySocket] using
          (udp_two_rows_wildcard_overlap borrowUdpMem count row0 row1
            (show concreteEmptySocket.port = 0#u16 from rfl) (Or.inr rfl)
            (port := portA))
      have bound := udpSockets_checked_wildcard_fixed_bind (udp := borrowUdpSockMem)
        (hRowOfA ss.udp.udp) row0 rfl nonzeroA apart hM0 (hBindRow portA nonzeroA).1 hChk
      rw [hSetR0] at bound
      exact bound
    unfold borrowedUdpBind
    exact thenOk (a := (s₂.udp, fun udp => { s₂ with udp })) rfl (thenOk hRun rfl)
  have hBindB : borrowedUdpBind s₃ hB portB = ok (.Ok (), s₄) := by
    have hM1 : borrowUdpMem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s₃.udp.udp.rows 1#usize =
        ok (some concreteEmptySocket, fun o => s₃.udp.udp.rows.set_opt 1#usize o) := by
      apply borrow_mutable_row s₃.udp 1#usize concreteEmptySocket
      simp [s₃, mkSlice_val]
    have hSetR1 : s₃.udp.udp.rows.set_opt 1#usize (some rowB0) = mkSlice [rowA0, rowB0] (by simp) :=
      mkSlice2_set_opt_1 rowA0 concreteEmptySocket rowB0
    have hRun : sockets.udp_calls.UdpSockets.bind borrowUdpSockMem s₃.udp hB { address := none, port := portB } =
        ok (.Ok (), s₄.udp) := by
      have hChk : Socket.check_source bMetaRead bMetaWrite bPayRead bPayWrite borrowUdpMem.AddressListInst
          { concreteEmptySocket with port := portB } s₃.udp.udp.source4 s₃.udp.udp.source6 s₃.udp.udp.addresses =
          ok rowB0 := by
        change Socket.check_source bMetaRead bMetaWrite bPayRead bPayWrite borrowUdpMem.AddressListInst
          { concreteEmptySocket with port := portB } ss.udp.udp.source4 ss.udp.udp.source6 ss.udp.udp.addresses =
          ok rowB0
        rw [start.udpSource4, start.udpSource6]
        exact (hBindRow portB nonzeroB).2
      have values : s₃.udp.udp.rows = mkSlice [rowA0, concreteEmptySocket] (by simp) := rfl
      have count : borrowUdpMem.fictionet_corelayerRowsSelf_RowsSocketInst.count s₃.udp.udp.rows = ok 2#usize := by
        rw [values]
        exact borrow_rows_count2 rowA0 concreteEmptySocket
      have row0 : borrowUdpMem.fictionet_corelayerRowsSelf_RowsSocketInst.row s₃.udp.udp.rows 0#usize = ok (some rowA0) := by
        rw [values]
        exact borrow_rows_get0 rowA0 concreteEmptySocket
      have row1 : borrowUdpMem.fictionet_corelayerRowsSelf_RowsSocketInst.row s₃.udp.udp.rows 1#usize = ok (some concreteEmptySocket) := by
        rw [values]
        exact borrow_rows_get1 rowA0 concreteEmptySocket
      have apart : Udp.port_overlaps borrowUdpMem s₃.udp.udp ⟨none, portB, none⟩ = ok false := by
        simpa [rowA0, concreteEmptySocket, distinctPorts] using
          (udp_two_rows_wildcard_overlap borrowUdpMem count row0 row1
            (show concreteEmptySocket.port = 0#u16 from rfl) (Or.inl ⟨rfl, rfl⟩)
            (port := portB))
      have bound := udpSockets_checked_wildcard_fixed_bind (udp := borrowUdpSockMem)
        (hRowOfB _) row1 rfl nonzeroB apart hM1 (hBindRow portB nonzeroB).1 hChk
      rw [hSetR1] at bound
      exact bound
    unfold borrowedUdpBind
    exact thenOk (a := (s₃.udp, fun udp => { s₃ with udp })) rfl (thenOk hRun rfl)
  -- Cold lower-layer `Udp.call .Send` always refuses with `DoesNotFit` on `s₄.udp.udp`.
  have hColdCallSend : ∀ (now : U64) (req : fictionet_interface_datagrams_with_ports.SendRequest (Slice U8))
      (sendOut : Slice U8), req.options.val = [] →
      Udp.call (borrowUdpMemory .Off) s₄.udp.udp now (.Send req) sendOut =
        ok (some (.Sent (.Refused .DoesNotFit)), s₄.udp.udp, sendOut) := by
    intro now req sendOut hOpts
    exact builder_pre_poll_udp_call_send_always_does_not_fit now req sendOut hOpts
      start.udpSize4Max start.udpSize6Max
  -- Push nonempty `data` onto `rowA0.tx` (`concreteEmptyQueue`) with `SourceCheck.Unchecked`.
  let outbound := Entry.Outbound portA .Unchecked 0#u8 none .Want
  have hPayLen : concreteEmptyQueue.payload.length = 1452 := concretePayloadSlice_length 0#u8 0#u8
  have hSum : concreteEmptyQueue.payload.length + data.length ≤ Usize.max := by
    rw [hPayLen]; have := usize_max_ge_6000; omega
  obtain ⟨okPush, qTx, hPushRun⟩ := UdpQueue.push_tx_view bMetaRead bMetaWrite bPayRead bPayWrite
    (UdpLayerRfc.Lawful.of_chain (borrowUdpStorageLaws .Off).metas)
    (UdpLayerRfc.Lawful.of_chain (borrowUdpStorageLaws .Off).payload)
    cold_empty_queue_view coldBorrowWildcard (.V4 ip) portB outbound data hSum
  have hPushTrue : okPush = true := by
    cases okPush
    · rcases (hPushRun.full rfl).2 with hImp | hTooLarge
      · exact (hImp rfl).elim
      · rw [hPayLen] at hTooLarge; omega
    · rfl
  obtain ⟨_, met, pay, hQueued⟩ := hPushRun.queued hPushTrue
  have hPushEq : Queue.push bMetaRead bMetaWrite bPayRead bPayWrite concreteEmptyQueue
      coldBorrowWildcard (.V4 ip) portB outbound data = ok (true, qTx) := hPushTrue ▸ hPushRun.call
  let rowA1 : BorrowRow := { rowA0 with tx := qTx }
  let s₅ : AppBorrowSockets :=
    { s₂ with udp := { s₂.udp with udp := { ss.udp.udp with rows := mkSlice [rowA1, rowB0] (by simp) } } }
  have hSend : borrowedUdpSend s₄ hA data ⟨⟨.V4 ip, portB⟩, none⟩ = ok (.Ok (), s₅) := by
    have hRun : sockets.udp_calls.UdpSockets.send_slice borrowUdpSockMem s₄.udp hA data
        ⟨⟨.V4 ip, portB⟩, none⟩ = ok (.Ok (), s₅.udp) := by
      unfold sockets.udp_calls.UdpSockets.send_slice
      apply thenOk (hRowOfA _)
      have hMutE : borrowUdpSockMem.coreconvertAsMutSelf_EntriesSliceUdpEntryInst.as_mut s₄.udp.entries =
          ok (es2, _root_.id) := rfl
      apply thenOk hMutE
      have hGetE : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice sockets.UdpEntry)
          es2 0#usize = ok (some e1, fun o => es2.set_opt 0#usize o) := by
        unfold core.slice.Slice.get_mut
        have hRead0 : es2.val[0]? = some e1 := by simp [es2, mkSlice_val]
        rw [← hRead0]; rfl
      apply thenOk hGetE
      have hM0 : borrowUdpMem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s₄.udp.udp.rows 0#usize =
          ok (some rowA0, fun o => s₄.udp.udp.rows.set_opt 0#usize o) := by
        apply borrow_mutable_row s₄.udp 0#usize rowA0; simp [s₄, mkSlice_val]
      apply thenOk hM0
      have hEnds : sockets.udp_calls.ends_of bMetaRead bMetaWrite bPayRead bPayWrite rowA0
          ⟨⟨.V4 ip, portB⟩, none⟩ data.len (s₄.udp.payload4_max, s₄.udp.payload6_max) =
          ok (.Ok (coldBorrowWildcard, .V4 ip, .Unchecked)) := by
        have hSizeOk : ¬ data.len > core.num.Usize.MAX := by
          change ¬ core.num.Usize.MAX.val < data.len.val
          have hM : core.num.Usize.MAX.val = Usize.max := rfl
          rw [hM]; scalar_tac
        unfold sockets.udp_calls.ends_of
        have hP4 : s₄.udp.payload4_max = core.num.Usize.MAX := start.udpPay4Max
        simp only [rowA0, concreteEmptySocket, nonzeroA, nonzeroB, decide_false, Bool.or_self,
          Bool.false_eq_true, ↓reduceIte, lift, Std.bind_ok, remoteValid, hP4]
        change (if data.len > core.num.Usize.MAX then _ else _) = _
        simp only [hSizeOk, ↓reduceIte]
      apply thenOk hEnds
      have hBranch : core.result.Result.Insts.CoreOpsTry.branch
          (.Ok (coldBorrowWildcard, addresses.Address.V4 ip, SourceCheck.Unchecked) :
            core.result.Result _ sockets.udp.UdpSendError) =
          ok (.Continue (coldBorrowWildcard, addresses.Address.V4 ip, SourceCheck.Unchecked)) := rfl
      apply thenOk hBranch
      have hPush' : Queue.push bMetaRead bMetaWrite bPayRead bPayWrite rowA0.tx coldBorrowWildcard
          (.V4 ip) portB (.Outbound rowA0.port .Unchecked 0#u8 e1.hop_limit e1.df_mode) data =
          ok (true, qTx) := by
        simpa [rowA0, concreteEmptySocket, e1, sockets.UdpEntry.EMPTY, outbound] using hPushEq
      apply thenOk hPush'
      have hNoPend :
          ({ tag := e1.tag, generation := e1.generation, state := e1.state, icmp := e1.icmp,
             hop_limit := e1.hop_limit, df_mode := e1.df_mode,
             pending := { «local» := e1.pending.local, remote := e1.pending.remote,
                          port := e1.pending.port, source := e1.pending.source,
                          place := e1.pending.place, len := core.num.Usize.MAX } } :
            sockets.UdpEntry) = e1 := by
        simp [e1, sockets.UdpEntry.EMPTY, sockets.udp.Pending.NONE]
      have hSetE0 : es2.set_opt 0#usize (some e1) = es2 := mkSlice2_set_opt_0 e1 e1 e1
      have hSetR0 : s₄.udp.udp.rows.set_opt 0#usize (some rowA1) = mkSlice [rowA1, rowB0] (by simp) :=
        mkSlice2_set_opt_0 rowA0 rowB0 rowA1
      change ok ((core.result.Result.Ok () : core.result.Result Unit sockets.udp.UdpSendError),
        { s₄.udp with
            udp := { s₄.udp.udp with rows := s₄.udp.udp.rows.set_opt 0#usize (some rowA1) }
            entries := es2.set_opt 0#usize (some { e1 with pending := { e1.pending with len := core.num.Usize.MAX } }) }) = _
      rw [hNoPend, hSetE0, hSetR0]
    unfold borrowedUdpSend
    exact thenOk (a := (s₄.udp, fun udp => { s₄ with udp })) rfl (thenOk hRun rfl)
  have hNe : hA ≠ hB := by
    intro h
    have hRow : (0#u32 : U32) = 1#u32 := congrArg sockets.UdpHandle.row h
    exact (by decide : (0#u32 : U32) ≠ 1#u32) hRow
  have hReadA : s₅.udp.udp.rows.val[(0#usize : Usize).val]? = some rowA1 := by simp [s₅, mkSlice_val]
  have hReadB : s₅.udp.udp.rows.val[(1#usize : Usize).val]? = some rowB0 := by simp [s₅, mkSlice_val]
  have hLookupA := hRowOfA s₅.udp.udp
  have hLookupB := hRowOfB s₅.udp.udp
  have hEntriesLen : s₅.udp.entries.val.length = 2 := by simp [s₅, s₂, es2, mkSlice_val]
  have hNoPending : ∀ (i : Nat) (e : sockets.UdpEntry),
      s₅.udp.entries.val[i]? = some e → e.pending.len = core.num.Usize.MAX := by
    intro i e hE
    simp only [s₅, s₂, es2, mkSlice_val] at hE
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hE
      rw [← hE]; simp [e1, sockets.UdpEntry.EMPTY, sockets.udp.Pending.NONE]
    | succ j =>
      cases j with
      | zero =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hE
        rw [← hE]; simp [e1, sockets.UdpEntry.EMPTY, sockets.udp.Pending.NONE]
      | succ k => simp at hE
  refine ⟨hA, hB, s₁, s₂, s₃, s₄, s₅, qTx, _, met, pay,
    hAdd1, hAdd2, hBindA, hBindB, hSend, hColdCallSend,
    rfl, rfl, hNz1, hNz1, hNe,
    rfl, start.configGen, start.arrivedChanged, start.udpQuiet, rfl, start.udpSet,
    hEntriesLen, hNoPending,
    rfl, hQueued.view, rfl, rfl, rfl, rfl, hQueued.reads, hLookupA, hLookupB,
    borrowed_udp_recv_empty s₅ hA 0#usize rowA1 out hLookupA hReadA rfl,
    borrowed_udp_recv_empty s₅ hB 1#usize rowB0 out hLookupB hReadB rfl,
    fun dest => borrowed_udp_empty_no_observation s₅ hA 0#usize rowA1 out dest data.val hLookupA hReadA rfl,
    (fun dest => borrowed_udp_empty_no_observation s₅ hB 1#usize rowB0 out dest data.val hLookupB hReadB rfl),
    rfl, rfl, rfl, hRowOfA _, hRowOfB _, hRowOfA _⟩

end BorrowedColdPairSetup

#print axioms standard_borrowed_cold_udp_pair_send_without_poll

end StackGlue.Poll
