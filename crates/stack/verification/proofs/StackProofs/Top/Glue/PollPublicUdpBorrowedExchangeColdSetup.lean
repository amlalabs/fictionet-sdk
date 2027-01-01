import StackProofs.Effect.Sockets.UdpAddFirst
import StackProofs.Lemmas.SampleUdpBuffers
import StackProofs.Top.Glue.UdpSendChosen
import StackProofs.Top.Glue.UdpSendSliceCall
import StackProofs.Top.Glue.PollPublicUdpBorrowedExchangeColdStart

/-! # Two borrowed UDP sockets are bound, and one sends

From cold `StandardBorrowedSocketStartBeforeSync`, `add_udp` twice and a wildcard `bind` twice give `BorrowedBoundPair`:
both rows are bound with `checked4 = checked6 = .Unchecked`. `borrowed_first_send` is the first `send_slice` of the first socket, from any set
with those two rows, whatever their check says. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open _root_.Ip.Calls (IpMemory)
open StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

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

private theorem cold_empty_queue_view :
    UdpQueue.View bMetaRead bPayRead concreteEmptyQueue []
      concreteEmptyQueue.meta concreteEmptyQueue.payload := by
  refine ⟨rfl, rfl, rfl, Nat.zero_le _, id, ?_, rfl, ?_, ?_⟩
  · intro k hk; simp at hk
  · have hP : concreteEmptyQueue.payload.length = 1452 := concretePayloadSlice_length 0#u8 0#u8
    rw [hP]; scalar_tac
  · change (concreteMetaSlice Meta.EMPTY Meta.EMPTY).length +
      (concreteMetaSlice Meta.EMPTY Meta.EMPTY).length ≤ Usize.max
    have hL : (concreteMetaSlice Meta.EMPTY Meta.EMPTY).length = 2 := by
      simp [Slice.length, concreteMetaSlice, mkSlice_val]
    rw [hL]; scalar_tac

private theorem cold_sizes : Queue.sizes bMetaRead bMetaWrite bPayRead bPayWrite concreteEmptySocket.rx =
    ok ⟨sampleUdpBuffers.datagrams, sampleUdpBuffers.bytes⟩ := by
  have fits := concrete_udp_socket_fits
  have metas : Slice.len concreteEmptyQueue.meta = sampleUdpBuffers.datagrams := 
    UScalar.eq_of_val_eq ((UdpLayerRfc.slice_len_val _).trans fits.rx_entries)
  have payload : Slice.len concreteEmptyQueue.payload = sampleUdpBuffers.bytes := 
    UScalar.eq_of_val_eq ((UdpLayerRfc.slice_len_val _).trans fits.rx_bytes)
  exact (UdpLayerSim.sizes_of_reads fits.rx_meta fits.rx_payload).trans (by rw [metas, payload])

private theorem cold_unbound : UdpLayerSim.Unbound borrowUdpMem concreteEmptySocket := by
  have none_ : memory.QueueSizes.none ⟨sampleUdpBuffers.datagrams, sampleUdpBuffers.bytes⟩ = ok false := rfl
  simp only [UdpLayerSim.Unbound, Socket.unbound, cold_sizes, none_, Std.bind_ok]
  rfl

/-- The entry of a socket the set gave out under `tag`, before any send. -/
abbrev borrowedEntry (tag : U64) : sockets.UdpEntry :=
  { sockets.UdpEntry.EMPTY with tag, generation := 1#u32, state := .Named }

/-- The bound row of a borrowed socket whose queues are empty. -/
abbrev borrowedBoundRow (port : U16) (checked4 : SourceCheck) : BorrowRow := { concreteEmptySocket with port, checked4 }

/-- The set `ss` with two sockets added, `s₂`, and then bound, `s₄`. -/
structure BorrowedBoundPair (ss s₁ s₂ s₃ s₄ : AppBorrowSockets) (a b : sockets.UdpHandle) (portA portB : U16) :
    Prop where
  addA : sockets.SocketSet.add_udp borrowTcpSocketsMemory borrowUdpSockMem ss sampleUdpBuffers = ok (.Ok a, s₁)
  addB : sockets.SocketSet.add_udp borrowTcpSocketsMemory borrowUdpSockMem s₁ sampleUdpBuffers = ok (.Ok b, s₂)
  bindA : borrowedUdpBind s₂ a portA = ok (.Ok (), s₃)
  bindB : borrowedUdpBind s₃ b portB = ok (.Ok (), s₄)
  mintedA : a.tag ≠ 0#u64
  mintedB : b.tag ≠ 0#u64
  distinct : a ≠ b
  rest : s₄ = { ss with udp := s₄.udp }
  count : s₄.udp.count = 2#usize
  leaving : s₄.udp.leaving = 0#usize
  entries : s₄.udp.entries = mkSlice [borrowedEntry a.tag, borrowedEntry b.tag] (by simp)
  udp₂ : s₂.udp.udp = ss.udp.udp
  udp₃ : s₃.udp.udp = { ss.udp.udp with rows := mkSlice [borrowedBoundRow portA .Unchecked, concreteEmptySocket] (by simp) }
  udp₄ : s₄.udp.udp =
    { ss.udp.udp with rows := mkSlice [borrowedBoundRow portA .Unchecked, borrowedBoundRow portB .Unchecked] (by simp) }
  lookupA : sockets.udp.UdpSockets.row_of borrowUdpSockMem s₄.udp a = ok (.Ok 0#usize)
  lookupB : sockets.udp.UdpSockets.row_of borrowUdpSockMem s₄.udp b = ok (.Ok 1#usize)

theorem standard_borrowed_cold_udp_pair_bind
    {id : U32} {tcpKey udpKey : Std.Array U8 32#usize}
    {tcpHost : AppBorrowTcpHost} {udpState : AppBorrowUdpState} {ss : AppBorrowSockets}
    (start : StandardBorrowedSocketStartBeforeSync id tcpKey udpKey tcpHost udpState ss)
    (portA portB : U16) (nonzeroA : portA ≠ 0#u16) (nonzeroB : portB ≠ 0#u16) (distinctPorts : portA ≠ portB) :
    ∃ (s₁ s₂ s₃ s₄ : AppBorrowSockets) (a b : sockets.UdpHandle), BorrowedBoundPair ss s₁ s₂ s₃ s₄ a b portA portB := by
  obtain ⟨t1, ht1⟩ := tag_of_exists id 1#u32
  have hNz1 : t1 ≠ 0#u64 := tag_of_ne_zero ht1 (by decide)
  let hA : sockets.UdpHandle := { tag := t1, row := 0#u32 }
  let hB : sockets.UdpHandle := { tag := t1, row := 1#u32 }
  let e1 := StackEffect.newUdpEntry 1#u32 t1
  let es1 : Slice sockets.UdpEntry := mkSlice [e1, sockets.UdpEntry.EMPTY] (by simp)
  let es2 : Slice sockets.UdpEntry := mkSlice [e1, e1] (by simp)
  let s₁ : AppBorrowSockets := { ss with udp := { ss.udp with entries := es1, count := 1#usize } }
  let s₂ : AppBorrowSockets := { ss with udp := { ss.udp with entries := es2, count := 2#usize } }
  have sized (i : Usize) (inside : i.val < 2) : Udp.queue_sizes borrowUdpMem ss.udp.udp i =
      ok (some ⟨sampleUdpBuffers.datagrams, sampleUdpBuffers.bytes⟩) :=
    UdpLayerSim.queue_sizes_iff.mpr ⟨_, start.udpRows ▸ concrete_udp_row i inside, cold_sizes⟩
  obtain ⟨hAdd1, hAdd2⟩ :
      sockets.SocketSet.add_udp borrowTcpSocketsMemory borrowUdpSockMem ss sampleUdpBuffers = ok (.Ok hA, s₁) ∧
      sockets.SocketSet.add_udp borrowTcpSocketsMemory borrowUdpSockMem s₁ sampleUdpBuffers = ok (.Ok hB, s₂) := by
    obtain ⟨e₁, e₂, one, two, first, second⟩ := StackEffect.add_udp_pair (tcp := borrowTcpSocketsMemory)
      (udp := borrowUdpSockMem) (buffers := sampleUdpBuffers) (wrap := _root_.id) (borrowUdpStorageLaws .Off) rfl
      (fun _ => rfl) (fun _ => rfl) sampleUdpBuffers_fit start.udpLeaving
      (by rw [sockets.udp.UdpSockets.rows, start.udpRows]; exact concrete_udp_rows_count) sized
      start.udpEntries (mkSlice_val _ _) start.udpCount (by rw [start.udpSet]; exact ht1)
    obtain rfl : e₁ = es1 := Slice.ext _ _ (one.trans (mkSlice_val _ _).symm)
    obtain rfl : e₂ = es2 := Slice.ext _ _ (two.trans (mkSlice_val _ _).symm)
    exact ⟨first, second⟩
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
        (hRowOfA ss.udp.udp) row0 cold_unbound nonzeroA apart hM0 (hBindRow portA nonzeroA).1 hChk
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
        (hRowOfB _) row1 cold_unbound nonzeroB apart hM1 (hBindRow portB nonzeroB).1 hChk
      rw [hSetR1] at bound
      exact bound
    unfold borrowedUdpBind
    exact thenOk (a := (s₃.udp, fun udp => { s₃ with udp })) rfl (thenOk hRun rfl)
  have hNe : hA ≠ hB := fun h => absurd (congrArg sockets.UdpHandle.row h) (by decide : (0#u32 : U32) ≠ 1#u32)
  exact ⟨s₁, s₂, s₃, s₄, hA, hB, hAdd1, hAdd2, hBindA, hBindB, hNz1, hNz1, hNe, rfl, rfl, start.udpLeaving, rfl, rfl, rfl, rfl,
    hRowOfA _,
    hRowOfB _⟩

/-- The first `send_slice` of a bound socket queues the octets, from the source the stack answers, since the send names
none, with the socket's own check when that is the interface's source, and unchecked otherwise. -/
theorem borrowed_first_send {s : AppBorrowSockets} {a : sockets.UdpHandle} {other : sockets.UdpEntry} {rowB : BorrowRow}
    {portA : U16} {check4 check : SourceCheck}
    (entries : s.udp.entries = mkSlice [borrowedEntry a.tag, other] (by simp))
    (lookup : sockets.udp.UdpSockets.row_of borrowUdpSockMem s.udp a = ok (.Ok 0#usize))
    (rows : s.udp.udp.rows = mkSlice [borrowedBoundRow portA check4, rowB] (by simp)) (nonzeroA : portA ≠ 0#u16)
    (ip src : Array U8 4#usize) (remoteValid : remoteGiven (.V4 ip)) (portB : U16)
    (nonzeroB : portB ≠ 0#u16) (data : Slice U8) (nonempty : 0 < data.length) (fits : data.length ≤ 1452)
    (given : (if core.num.U32.from_be_bytes src = s.udp.udp.source4 then check4 else .Unchecked) = check)
    (judged : check ≠ .Unspecified) :
    ∃ (qTx : Queue (Slice Meta) (Slice U8)) (m : Meta) (met : Slice Meta) (pay : Slice U8),
      (∀ (im : IpMemory) (i : ifaceOn! lm im), i.stack.ip.host.v4_len.val ≤ 4 →
        UdpSourceFor i.stack (.V4 ip) (some (.V4 src)) → Stack.reaches lm.mem im.mem i.stack (.V4 src) (.V4 ip) = ok true →
        data.length ≤ (udpLimits i.stack).1.val →
        borrowedUdpSend s i a data ⟨⟨.V4 ip, portB⟩, none⟩ =
          ok (.Ok (), { s with udp := { s.udp with udp := { s.udp.udp with
            rows := mkSlice [{ borrowedBoundRow portA check4 with tx := qTx }, rowB] (by simp) } } })) ∧
      UdpQueue.View bMetaRead bPayRead qTx [m] met pay ∧
      m.local = .V4 src ∧ m.remote = .V4 ip ∧ m.port = portB ∧ m.len = data.len ∧
      m.entry = .Outbound portA check 0#u8 none .Want .NONE ∧ UdpQueue.octetsOf pay.val m = data.val := by
  let outbound := Entry.Outbound portA check 0#u8 none .Want .NONE
  have hPayLen : concreteEmptyQueue.payload.length = 1452 := concretePayloadSlice_length 0#u8 0#u8
  obtain ⟨okPush, qTx, hPushRunRan, hPushRun⟩ := UdpLayerTop.push_joins bMetaRead bMetaWrite bPayRead bPayWrite
    (UdpLayerRfc.Lawful.of_chain (borrowUdpStorageLaws .Off).metas)
    (UdpLayerRfc.Lawful.of_chain (borrowUdpStorageLaws .Off).payload)
    cold_empty_queue_view (.V4 src) (.V4 ip) portB outbound (options := noOptions) (data := data) (unit := data) rfl
  have hPushTrue : okPush = true := by
    cases okPush
    · rcases (hPushRun.refused rfl).2 (.of_small (by rw [UdpLayerRfc.slice_len_val]; omega)) with hImp | hPlaces | hTooLarge
      · exact (hImp rfl).elim
      · cases (hPlaces _ rfl).symm.trans concrete_udp_socket_fits.rx_entries
      · rw [hPayLen, UdpLayerRfc.slice_len_val] at hTooLarge; omega
    · rfl
  obtain ⟨_, _, met, pay, hQueued⟩ := hPushRun.joined hPushTrue
  obtain rfl := List.map_eq_nil_iff.mp hQueued.older
  have hPushEq : Queue.push bMetaRead bMetaWrite bPayRead bPayWrite concreteEmptyQueue
      (.V4 src) (.V4 ip) portB outbound noOptions data = ok (true, qTx) := hPushTrue ▸ hPushRunRan
  have hNotDo : (borrowedEntry a.tag).df_mode ≠ .Do := by simp [sockets.UdpEntry.EMPTY]
  refine ⟨qTx, _, met, pay, fun im i addresses picked reaches short => ?_, hQueued.view, rfl, rfl, rfl, rfl, rfl, hQueued.newest⟩
  have row : borrowUdpMem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.udp.udp.rows 0#usize =
      ok (some (borrowedBoundRow portA check4)) := by rw [rows]; exact borrow_rows_get0 _ _
  have edit := borrow_mutable_row s.udp 0#usize (borrowedBoundRow portA check4) (by rw [rows]; simp [mkSlice_val])
  have run := udpSockets_send_slice_of_push (udp := borrowUdpSockMem) (before := s.udp) (i := i) (es := s.udp.entries)
    (entriesBack := _root_.id) (entry := borrowedEntry a.tag) lookup rfl (by rw [entries]; simp [mkSlice_val])
    (by simp [sockets.UdpEntry.EMPTY, fictionet_layer_ip.options4.SendOptions.NONE, DatagramsEffect.none_len])
    (.of_chosen4 hNotDo row rfl nonzeroA nonzeroB remoteValid short addresses picked given judged reaches) edit
    (by simp only [udpSlicePush, sockets.UdpEntry.EMPTY]; exact hPushEq)
  have hNoPend : udpEntryGivenUp (borrowedEntry a.tag) = borrowedEntry a.tag := by
    simp [udpEntryReserved, sockets.UdpEntry.EMPTY, sockets.udp.Pending.NONE]
  have hEntries : s.udp.entries.set_opt 0#usize (some (borrowedEntry a.tag)) = s.udp.entries := by
    rw [entries]; exact mkSlice2_set_opt_0 _ _ _
  have hRows (row : BorrowRow) : s.udp.udp.rows.set_opt 0#usize (some row) = mkSlice [row, rowB] (by simp) := by
    rw [rows]; exact mkSlice2_set_opt_0 _ _ _
  simp only [hNoPend, hEntries, hRows] at run
  unfold borrowedUdpSend
  exact thenOk (a := (s.udp, fun udp => { s with udp })) rfl (thenOk run rfl)

end BorrowedColdPairSetup

#print axioms standard_borrowed_cold_udp_pair_bind
#print axioms borrowed_first_send

end StackGlue.Poll
