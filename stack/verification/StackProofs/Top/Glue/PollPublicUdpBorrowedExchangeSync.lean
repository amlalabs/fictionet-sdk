import StackProofs.Top.Glue.PollBareIpLoopbackUdpSizes
import StackProofs.Top.Glue.PollPublicUdpBorrowedExchangeIface
import StackProofs.Top.Glue.PollPublicUdpBorrowedExchangeSetup
import StackProofs.Top.Glue.PollUdpSendLimits
import StackProofs.Effect.Stack.Addresses
import StackProofs.Effect.Stack.ConfigGen
import StackProofs.Effect.Stack.LastNow
import StackProofs.Effect.Stack.Sizes
import StackProofs.Effect.Stack.Sources

/-! # Borrowed bare-IP loopback socket sync and pull phases

Proves exact evaluations of `InterfaceOf.sync_sockets_slow` and
`InterfaceOf.pull_phase` (both with row 0 queued for Poll 1 and with both
transmit queues empty for Poll 2) on the configured bare-IP loopback interface
and 2-row borrowed-slice `SocketSet`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => (6000#usize)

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

/-- The four big-endian octets of `bareIpLoopbackCidr.address` (`192.0.2.1`). -/
def borrowedBareIpLoopbackOctets : Array U8 4#usize :=
  Array.make 4#usize [192#u8, 0#u8, 2#u8, 1#u8] (by decide)

/-- `U32.from_be_bytes borrowedBareIpLoopbackOctets = bareIpLoopbackCidr.address`. -/
theorem borrowedBareIpLoopbackOctets_from_be_bytes :
    core.num.U32.from_be_bytes borrowedBareIpLoopbackOctets = bareIpLoopbackCidr.address := by
  apply UScalar.eq_of_val_eq
  rw [CodecMeaning.u32_from_be_bytes]
  decide

/-- The octets of `192.0.2.1`. -/
theorem borrowedBareIpLoopbackOctets_to_be_bytes :
    core.num.U32.to_be_bytes bareIpLoopbackCidr.address = borrowedBareIpLoopbackOctets := by
  apply Std.Array.ext
  rw [CodecMeaning.u32_to_be_bytes]
  rfl

/-- `192.0.2.1` is a valid non-zero unicast IPv4 source. -/
theorem bareIpLoopbackAddr_ne_zero : bareIpLoopbackCidr.address ≠ 0#u32 := by decide

/-- `group4 bareIpLoopbackCidr.address = ok false` (unicast, not multicast). -/
theorem bareIpLoopbackAddr_not_group4 : group4 bareIpLoopbackCidr.address = ok false := by
  rw [UdpEffect.group4_eq]; rfl

/-- `check` on IPv4 wildcard with `source4 = 192.0.2.1` returns `SourceCheck.Held`. -/
theorem borrow_check_wildcard4_loopback (addrs : UdpAddresses) :
    check borrowUdpMem.AddressListInst bareIpLoopbackCidr.address 0#u128 addrs
      (.V4 (Array.repeat 4#usize 0#u8)) = ok .Held := by
  have hZero : core.num.U32.from_be_bytes (Array.repeat 4#usize 0#u8) = 0#u32 := by
    apply UScalar.eq_of_val_eq; rw [CodecMeaning.u32_from_be_bytes]; decide
  unfold check
  simp [hZero, lift, bareIpLoopbackAddr_not_group4, bareIpLoopbackAddr_ne_zero]

theorem borrow_fits_family_v4_1480 (len : Usize) (hFit : len.val ≤ 1452) :
    fits_family (.V4 borrowedBareIpLoopbackOctets) len 1480#usize 1460#usize = ok true := by
  unfold fits_family fits
  have hHdrVal : fictionet_layer_udp.HEADER.val = 8 := by unfold fictionet_layer_udp.HEADER; rfl
  have hMaxVal : fictionet_layer_udp.LENGTH4_MAX.val = 65515 := by
    unfold fictionet_layer_udp.LENGTH4_MAX; rfl
  obtain ⟨diff, hSub, hDiff⟩ := Library.ok_of_spec
    (Usize.sub_spec (x := fictionet_layer_udp.LENGTH4_MAX) (y := fictionet_layer_udp.HEADER)
      (by rw [hHdrVal, hMaxVal]; omega))
  have hNotGt : ¬ len > diff := by
    change ¬ diff.val < len.val; rw [hDiff.1, hHdrVal, hMaxVal]; omega
  obtain ⟨tot, hAdd, hTot⟩ := Library.ok_of_spec
    (Usize.add_spec (x := fictionet_layer_udp.HEADER) (y := len)
      (by rw [hHdrVal]; have := usize_max_ge_6000; omega))
  have hLe : decide (tot ≤ 1480#usize) = true := by
    apply decide_eq_true; change tot.val ≤ (1480#usize : Usize).val
    rw [hTot, hHdrVal]; exact Nat.le_trans (Nat.add_le_add_left hFit 8) (by decide)
  rw [hSub, Std.bind_ok, ite_eq_right hNotGt, hAdd, Std.bind_ok]
  exact congrArg ok hLe

private theorem check_sources_single_outbound
    (q : Queue (Slice Meta) (Slice U8)) (m : Meta) (met : Slice Meta) (pay : Slice U8)
    (portA : U16) (addrs : UdpAddresses)
    (view : UdpQueue.View bMetaRead bPayRead q [m] met pay)
    (hLoc : m.local = .V4 (Array.repeat 4#usize 0#u8))
    (hRem : m.remote = .V4 borrowedBareIpLoopbackOctets)
    (hEnt : m.entry = .Outbound portA .Held 0#u8 none .Want) :
    let m' : Meta := { m with entry := .Outbound portA .Held 0#u8 none .Want }
    ∃ q' met',
      Queue.check_sources bMetaRead bMetaWrite bPayRead bPayWrite borrowUdpMem.AddressListInst
        q bareIpLoopbackCidr.address 0#u128 addrs = ok q' ∧
      UdpQueue.View bMetaRead bPayRead q' [m'] met' pay ∧
      UdpQueue.octetsOf pay.val m' = UdpQueue.octetsOf pay.val m := by
  intro m'
  have hMetaEq : q.meta = met := Library.ok_inj view.hmeta
  have hLen1 : q.len = 1#usize := UScalar.eq_of_val_eq view.len
  have hStartLt : q.start.val < met.val.length := by
    have := view.start; simpa [Slice.length] using this
  have hStartAdd0 : q.start + 0#usize = ok q.start :=
    StackDifftest.usize_add_eq q.start 0#usize q.start (by simp)
  have hWrap : wrap_slot q.start met.len = ok q.start := by
    unfold wrap_slot
    have hLt : q.start < met.len := by
      change q.start.val < met.len.val; simp [Slice.len]; exact hStartLt
    rw [ite_eq_left hLt]
  have hAt0 : met.val[q.start.val]? = some m := by
    have hEq := view.slots 0 (by simp)
    have hMod : q.start.val % met.length = q.start.val :=
      Nat.mod_eq_of_lt (by simpa [Slice.length] using hStartLt)
    simpa [Nat.add_zero, hMod] using hEq
  have hIdx : Slice.index_usize met q.start = ok m := by
    obtain ⟨x, hx, hxv⟩ := Library.ok_of_spec
      (Slice.index_usize_spec met q.start (by simpa [Slice.length] using hStartLt))
    rw [List.getElem?_eq_getElem hStartLt] at hAt0
    have hEq : x = m := hxv.trans (Option.some.inj hAt0)
    rwa [hEq] at hx
  obtain ⟨⟨m1, back⟩, hIdxMut, hM1, hBack⟩ :=
    Library.ok_of_spec (Slice.index_mut_usize_spec met q.start (by simpa [Slice.length] using hStartLt))
  have hM1Eq : m1 = m := by
    rw [List.getElem?_eq_getElem hStartLt] at hAt0
    exact hM1.trans (Option.some.inj hAt0)
  let met' := back m'
  have hMet'Val : met'.val = met.val.set q.start.val m' := by
    simp [met', hBack, Slice.set_val_eq]
  have hMet'Len : met'.length = met.length := by
    simp [Slice.length, hMet'Val]
  let q' : Queue (Slice Meta) (Slice U8) := { q with «meta» := met' }
  have hLoopDone : Queue.check_sources_loop bMetaRead bMetaWrite borrowUdpMem.AddressListInst
      met' q.start 1#usize bareIpLoopbackCidr.address 0#u128 addrs met.len 1#usize = ok met' := by
    rw [Queue.check_sources_loop]; simp
  have hLoop0 : Queue.check_sources_loop bMetaRead bMetaWrite borrowUdpMem.AddressListInst
      met q.start 1#usize bareIpLoopbackCidr.address 0#u128 addrs met.len 0#usize = ok met' := by
    rw [Queue.check_sources_loop]
    simp only [show (0#usize : Usize) < 1#usize by decide, ↓reduceIte, hStartAdd0, hWrap, Std.bind_ok]
    apply thenOk (a := met) rfl
    apply thenOk hIdx
    rw [hEnt]
    simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
    have hSameFam : same_family m.local m.remote = ok true := by
      rw [hLoc, hRem]; unfold same_family; rfl
    have hChk : check borrowUdpMem.AddressListInst bareIpLoopbackCidr.address 0#u128 addrs m.local =
        ok .Held := by rw [hLoc]; exact borrow_check_wildcard4_loopback addrs
    rw [hSameFam, Std.bind_ok, ite_eq_left rfl, hChk, Std.bind_ok]
    obtain ⟨top, shifted, -⟩ := UdpEffect.group4_shift (core.num.U32.from_be_bytes (Array.repeat 4#usize 0#u8))
    simp only [hLoc, lift, Std.bind_ok, shifted,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    apply thenOk (a := (met, id)) rfl
    apply thenOk hIdxMut
    apply thenOk (StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl)
    rw [hM1Eq]
    exact hLoopDone
  have hRun : Queue.check_sources bMetaRead bMetaWrite bPayRead bPayWrite borrowUdpMem.AddressListInst
      q bareIpLoopbackCidr.address 0#u128 addrs = ok q' := by
    unfold Queue.check_sources
    change (do
      let s ← bMetaRead.as_ref q.meta
      let t ← Queue.check_sources_loop bMetaRead bMetaWrite borrowUdpMem.AddressListInst
        q.meta q.start q.len bareIpLoopbackCidr.address 0#u128 addrs s.len 0#usize
      ok { q with «meta» := t }) = ok q'
    have hRef : bMetaRead.as_ref q.meta = ok met := view.hmeta
    apply thenOk hRef
    have hL : Queue.check_sources_loop bMetaRead bMetaWrite borrowUdpMem.AddressListInst
        q.meta q.start q.len bareIpLoopbackCidr.address 0#u128 addrs met.len 0#usize = ok met' := by
      rw [hMetaEq, hLen1]; exact hLoop0
    exact thenOk hL rfl
  have hView' : UdpQueue.View bMetaRead bPayRead q' [m'] met' pay := by
    refine ⟨rfl, view.hpay, ?_, view.len, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hMet'Len]; exact view.entries
    · rw [hMet'Len]; exact view.room
    · rw [hMet'Len]; exact view.start
    · intro k hk
      simp only [List.length_singleton, Nat.lt_one_iff] at hk
      subst hk
      have hMod : (q'.start.val + 0) % met'.length = q.start.val := by
        change (q.start.val + 0) % met'.length = q.start.val
        rw [hMet'Len]; simp [Slice.length]; exact Nat.mod_eq_of_lt hStartLt
      rw [hMod, hMet'Val, List.getElem?_set_self hStartLt]; rfl
    · exact view.layout
    · exact view.fitsP
    · rw [hMet'Len]; exact view.fitsM
  exact ⟨q', met', hRun, hView', rfl⟩

/-- Exact execution of `InterfaceOf.sync_sockets_slow` on the configured bare-IP
loopback interface and the 2-row borrowed socket set with row 0 holding one
queued outbound datagram to `192.0.2.1:portB`. -/
theorem borrow_sync_sockets_slow
    {s0 iface1 : iface.InterfaceOf R0 MB0}
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {stamp : time.Instant}
    (cfg : BareIpLoopbackConfigured s0 iface1 sources ports ipv4Ids stamp)
    {s₅ : AppBorrowSockets} {qTx : Queue (Slice Meta) (Slice U8)}
    {m : Meta} {met : Slice Meta} {pay : Slice U8} {portA portB : U16}
    (hRows : s₅.udp.udp.rows =
      mkSlice [{ concreteEmptySocket with port := portA, checked4 := .Held, tx := qTx },
               { concreteEmptySocket with port := portB, checked4 := .Held }] (by simp))
    (hConfigGen0 : s₅.config_gen = 0#u64)
    (hDefAt : s₅.udp.udp.deferred_at = core.num.U64.MAX)
    (hTcpMtu : s₅.tcp.host.device_mtu = 1500#u32)
    (hTcpDef : s₅.tcp.host.deferred_mask = 0#u8)
    (view : UdpQueue.View bMetaRead bPayRead qTx [m] met pay)
    (hLoc : m.local = .V4 (Array.repeat 4#usize 0#u8))
    (hRem : m.remote = .V4 borrowedBareIpLoopbackOctets)
    (hEnt : m.entry = .Outbound portA .Held 0#u8 none .Want) :
    let m' : Meta := { m with entry := .Outbound portA .Held 0#u8 none .Want }
    ∃ (qTx' : Queue (Slice Meta) (Slice U8)) (met' : Slice Meta) (sSync : AppBorrowSockets),
      iface.InterfaceOf.sync_sockets_slow borrowTcpSocketsMemory borrowUdpSockMem iface1 s₅ = ok sSync ∧
      sSync.config_gen = iface1.stack.config_gen ∧
      sSync.arrived_changed = s₅.arrived_changed ∧
      sSync.udp_quiet = s₅.udp_quiet ∧
      sSync.tcp = { s₅.tcp with due_at := 0#u64, input := true, touched := true } ∧
      sSync.udp.set = s₅.udp.set ∧
      sSync.udp.entries = s₅.udp.entries ∧
      sSync.udp.count = s₅.udp.count ∧
      sSync.udp.payload4_max = 1472#usize ∧
      sSync.udp.payload6_max = 1452#usize ∧
      sSync.udp.udp = { s₅.udp.udp with
        rows := mkSlice [{ concreteEmptySocket with port := portA, checked4 := .Held, tx := qTx' },
                         { concreteEmptySocket with port := portB, checked4 := .Held }] (by simp)
        source4 := bareIpLoopbackCidr.address
        source6 := 0#u128
        addresses := iface1.stack.addresses
        size4_max := 1480#usize
        size6_max := 1460#usize } ∧
      UdpQueue.View bMetaRead bPayRead qTx' [m'] met' pay ∧
      UdpQueue.octetsOf pay.val m' = UdpQueue.octetsOf pay.val m := by
  intro m'
  let rowA := { concreteEmptySocket with port := portA, checked4 := .Held, tx := qTx }
  let rowB := { concreteEmptySocket with port := portB, checked4 := .Held }
  let u1 : AppBorrowUdpState := { s₅.udp.udp with
    source4 := bareIpLoopbackCidr.address, source6 := 0#u128, addresses := iface1.stack.addresses }
  let u2 : AppBorrowUdpState := { u1 with size4_max := 1480#usize, size6_max := 1460#usize }
  have hCount2 : borrowUdpMem.fictionet_corelayerRowsSelf_RowsSocketInst.count s₅.udp.udp.rows = ok 2#usize := by
    rw [hRows]; exact borrow_rows_count2 rowA rowB
  -- 1. `Udp.check_sources` updates `checked4 := .Held` on both rows and `m.entry` on row 0.
  obtain ⟨qTx', met', hChkTx, hView', hOct'⟩ :=
    check_sources_single_outbound qTx m met pay portA iface1.stack.addresses view hLoc hRem hEnt
  let rowA' : BorrowRow := { concreteEmptySocket with port := portA, checked4 := .Held, tx := qTx' }
  let rowB' : BorrowRow := { concreteEmptySocket with port := portB, checked4 := .Held }
  let u3 : AppBorrowUdpState := { u2 with rows := mkSlice [rowA', rowB'] (by simp) }
  have hChkSources : Udp.check_sources borrowUdpMem u2 = ok u3 := by
    have hSrc4 : source4_of borrowUdpMem.AddressListInst bareIpLoopbackCidr.address
        iface1.stack.addresses = ok bareIpLoopbackCidr.address := by
      unfold source4_of
      simp [bareIpLoopbackAddr_ne_zero]
    have hChkA : Socket.check_source bMetaRead bMetaWrite bPayRead bPayWrite
        borrowUdpMem.AddressListInst rowA bareIpLoopbackCidr.address 0#u128 iface1.stack.addresses =
        ok rowA' := by
      unfold Socket.check_source
      simp only [rowA, concreteEmptySocket, borrow_check_wildcard4_loopback,
        borrow_check_wildcard6_zero, hChkTx, Std.bind_ok]
      rfl
    have hChkB : Socket.check_source bMetaRead bMetaWrite bPayRead bPayWrite
        borrowUdpMem.AddressListInst rowB bareIpLoopbackCidr.address 0#u128 iface1.stack.addresses =
        ok rowB' := by
      unfold Socket.check_source
      simp only [rowB, concreteEmptySocket, borrow_check_wildcard4_loopback,
        borrow_check_wildcard6_zero,
        borrow_check_sources_empty concreteEmptyQueue bareIpLoopbackCidr.address 0#u128 iface1.stack.addresses rfl,
        Std.bind_ok]
      rfl
    have hMut0 : borrowUdpMem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut u2.rows 0#usize =
        ok (some rowA, fun o => u2.rows.set_opt 0#usize o) := by
      apply borrow_mutable_row { s₅.udp with udp := u2 } 0#usize rowA
      change s₅.udp.udp.rows.val[0]? = _; rw [hRows]; simp [mkSlice_val, rowA]
    have hSet0 : u2.rows.set_opt 0#usize (some rowA') = mkSlice [rowA', rowB] (by simp) := by
      change s₅.udp.udp.rows.set_opt 0#usize (some rowA') = _
      rw [hRows]; exact mkSlice2_set_opt_0 rowA rowB rowA'
    have hMut1 : borrowUdpMem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut
        (mkSlice [rowA', rowB] (by simp)) 1#usize =
        ok (some rowB, fun o => (mkSlice [rowA', rowB] (by simp)).set_opt 1#usize o) := by
      apply borrow_mutable_row { s₅.udp with udp := { u2 with rows := mkSlice [rowA', rowB] (by simp) } }
        1#usize rowB
      simp [mkSlice_val]
    have hSet1 : (mkSlice [rowA', rowB] (by simp)).set_opt 1#usize (some rowB') =
        mkSlice [rowA', rowB'] (by simp) := mkSlice2_set_opt_1 rowA' rowB rowB'
    have hL2 : Udp.check_sources_loop borrowUdpMem (mkSlice [rowA', rowB'] (by simp))
        bareIpLoopbackCidr.address 0#u128 iface1.stack.addresses 2#usize 2#usize =
        ok (mkSlice [rowA', rowB'] (by simp)) := by rw [Udp.check_sources_loop]; simp
    have hL1 : Udp.check_sources_loop borrowUdpMem (mkSlice [rowA', rowB] (by simp))
        bareIpLoopbackCidr.address 0#u128 iface1.stack.addresses 2#usize 1#usize =
        ok (mkSlice [rowA', rowB'] (by simp)) := by
      rw [Udp.check_sources_loop]
      simp only [show (1#usize : Usize) < 2#usize by decide, ↓reduceIte, hMut1, Std.bind_ok,
        uncurry_apply_pair, hChkB, hSet1, StackDifftest.usize_add_eq 1#usize 1#usize 2#usize rfl, hL2]
    have hL0 : Udp.check_sources_loop borrowUdpMem u2.rows
        bareIpLoopbackCidr.address 0#u128 iface1.stack.addresses 2#usize 0#usize =
        ok (mkSlice [rowA', rowB'] (by simp)) := by
      rw [Udp.check_sources_loop]
      simp only [show (0#usize : Usize) < 2#usize by decide, ↓reduceIte, hMut0, Std.bind_ok,
        uncurry_apply_pair, hChkA, hSet0, StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl, hL1]
    unfold Udp.check_sources
    have hCnt' : borrowUdpMem.fictionet_corelayerRowsSelf_RowsSocketInst.count u2.rows = ok 2#usize := hCount2
    apply thenOk hSrc4
    apply thenOk hCnt'
    exact thenOk hL0 rfl
  -- 2. `Tcp.set_device_mtu`, `has_ipv4_bootstrap`, `aux_gen_set`, `unblocked_cold`.
  let sSync : AppBorrowSockets := { s₅ with
    tcp := { s₅.tcp with due_at := 0#u64, input := true, touched := true }
    udp := { s₅.udp with udp := u3, payload4_max := 1472#usize, payload6_max := 1452#usize }
    config_gen := iface1.stack.config_gen }
  have hSyncRun : iface.InterfaceOf.sync_sockets_slow borrowTcpSocketsMemory borrowUdpSockMem iface1 s₅ =
      ok sSync := by
    have hTcpUnblk : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
        borrowTcpSocketsMemory.fictionet_layer_tcpmemoryMemoryInst s₅.tcp.host = ok s₅.tcp.host := by
      unfold fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
      simp [hTcpDef]
    have hUdpUnblk : sockets.udp.UdpSockets.unblock borrowUdpSockMem
        { s₅.udp with udp := u3, payload4_max := 1472#usize, payload6_max := 1452#usize } =
        ok { s₅.udp with udp := u3, payload4_max := 1472#usize, payload6_max := 1452#usize } := by
      unfold sockets.udp.UdpSockets.unblock
      have hDef3 : u3.deferred_at = core.num.U64.MAX := hDefAt
      simp [hDef3]
    have hUnblkCold : sockets.upper.SocketSet.unblocked_cold borrowTcpSocketsMemory borrowUdpSockMem
        { s₅ with tcp := { s₅.tcp with host := s₅.tcp.host },
                  udp := { s₅.udp with udp := u3, payload4_max := 1472#usize, payload6_max := 1452#usize },
                  config_gen := iface1.stack.config_gen } = ok sSync := by
      unfold sockets.upper.SocketSet.unblocked_cold sockets.tcp.TcpSockets.mark_input
      simp only [Std.bind_ok, hTcpUnblk, hUdpUnblk]
      rfl
    exact sync_sockets_slow_iff.2 ⟨iface1.stack.addresses, u3, _, _, false, _,
      { stored := rfl
        longest4 := by rw [cfg.sizesEq]; exact loopback_payload_limits.1
        longest6 := by rw [cfg.sizesEq]; exact loopback_payload_limits.2
        checks := by unfold syncedUdp; rw [cfg.sourcesEq, cfg.sizesEq]; exact hChkSources
        flag := by rw [hConfigGen0]; exact borrowed_has_aux_flag_zero
        keeps := cfg.configGenNoAux
        unblocked := by rw [cfg.deviceMtu, ← hTcpMtu]; exact hUnblkCold }⟩
  exact ⟨qTx', met', sSync, hSyncRun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hView', hOct'⟩

end StackGlue.Poll
