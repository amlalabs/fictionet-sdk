import StackProofs.Top.Glue.PollPublicUdpBorrowedExchangeColdSetup
import StackProofs.Top.Glue.PollPublicUdpBorrowedExchangePull

/-! # Cold borrowed bare-IP loopback socket sync and placeholder correspondence

Proves the exact execution of `InterfaceOf.sync_sockets_slow` from the cold
pre-poll borrowed `SocketSet` (`device_mtu = 0#u32`, `source4 = 0`,
`source6 = 0`, `size4_max = 0`, `size6_max = 0`, `addresses = NONE`,
`checked4 = .Unchecked`, `mPre.entry = .Outbound portA .Unchecked ...`) on the
configured bare-IP loopback interface (`192.0.2.1/32`, MTU `1500`):
1. `Tcp.set_device_mtu` writes `device_mtu = 1500#u32 = iface1.cx.device_ip_mtu`;
2. `Udp.set_sources` and `Udp.set_sizes` install `source4 = 192.0.2.1`,
   `source6 = 0`, `addresses = iface1.stack.addresses`, `size4_max = 1480`,
   `size6_max = 1460`, `payload4_max = 1472`, `payload6_max = 1452`, and
   `config_gen = iface1.stack.config_gen`;
3. `Udp.check_sources` promotes both rows' `checked4` from `.Unchecked` to
   `.Held` and rewrites row 0's queued outbound entry from `.Unchecked` to
   `.Held` while keeping `mSynced.local = V4 [0; 4]` and the exact queued bytes;
4. applies `builder_wildcard_placeholder_refutes_checkedSource` and
   `builder_ipv4_wildcard_placeholder_prepare_emit` directly on `sSync.udp.udp`,
   distinguishing stored `mSynced.local = V4 [0; 4]` from the `192.0.2.1`
   source selected by native `Udp.prepare` and emitted by `Udp.emit`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open StackEffect.StorageSliceVec
open scoped UdpLayerRfc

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

private theorem cold_payload_max_1480 :
    sockets.udp.payload_max 1480#usize fictionet_layer_udp.LENGTH4_MAX = ok 1472#usize := by
  unfold sockets.udp.payload_max fictionet_layer_udp.LENGTH4_MAX fictionet_layer_udp.HEADER
  have hNe : ¬ (1480#usize : Usize) = 0#usize := by decide
  have hLt : (1480#usize : Usize) < 65515#usize := by decide
  simp only [hNe, hLt, ↓reduceIte, Std.bind_ok]
  congr 1; apply UScalar.eq_of_val_eq
  change (max 0 ((1480#usize : Usize).val - (8#usize : Usize).val)) % 2 ^ UScalarTy.Usize.numBits = _
  rw [Nat.zero_max, Nat.mod_eq_of_lt (by have := (1480#usize : Usize).hmax; omega)]; rfl

private theorem cold_payload_max_1460 :
    sockets.udp.payload_max 1460#usize fictionet_layer_udp.LENGTH6_MAX = ok 1452#usize := by
  unfold sockets.udp.payload_max fictionet_layer_udp.LENGTH6_MAX fictionet_layer_udp.HEADER
  have hNe : ¬ (1460#usize : Usize) = 0#usize := by decide
  have hLt : (1460#usize : Usize) < 65535#usize := by decide
  simp only [hNe, hLt, ↓reduceIte, Std.bind_ok]
  congr 1; apply UScalar.eq_of_val_eq
  change (max 0 ((1460#usize : Usize).val - (8#usize : Usize).val)) % 2 ^ UScalarTy.Usize.numBits = _
  rw [Nat.zero_max, Nat.mod_eq_of_lt (by have := (1460#usize : Usize).hmax; omega)]; rfl

private theorem check_sources_single_outbound_unchecked
    (q : Queue (Slice Meta) (Slice U8)) (mPre : Meta) (met : Slice Meta) (pay : Slice U8)
    (portA : U16) (addrs : UdpAddresses)
    (view : UdpQueue.View bMetaRead bPayRead q [mPre] met pay)
    (hLoc : mPre.local = .V4 (Array.repeat 4#usize 0#u8))
    (hRem : mPre.remote = .V4 borrowedBareIpLoopbackOctets)
    (hEnt : mPre.entry = .Outbound portA .Unchecked 0#u8 none .Want) :
    let mSynced : Meta := { mPre with entry := .Outbound portA .Held 0#u8 none .Want }
    ∃ q' met',
      Queue.check_sources bMetaRead bMetaWrite bPayRead bPayWrite borrowUdpMem.AddressListInst
        q bareIpLoopbackCidr.address 0#u128 addrs = ok q' ∧
      UdpQueue.View bMetaRead bPayRead q' [mSynced] met' pay ∧
      UdpQueue.octetsOf pay.val mSynced = UdpQueue.octetsOf pay.val mPre := by
  intro mSynced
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
  have hAt0 : met.val[q.start.val]? = some mPre := by
    have hEq := view.slots 0 (by simp)
    have hMod : q.start.val % met.length = q.start.val :=
      Nat.mod_eq_of_lt (by simpa [Slice.length] using hStartLt)
    simpa [Nat.add_zero, hMod] using hEq
  have hIdx : Slice.index_usize met q.start = ok mPre := by
    obtain ⟨x, hx, hxv⟩ := Library.ok_of_spec
      (Slice.index_usize_spec met q.start (by simpa [Slice.length] using hStartLt))
    rw [List.getElem?_eq_getElem hStartLt] at hAt0
    have hEq : x = mPre := hxv.trans (Option.some.inj hAt0)
    rwa [hEq] at hx
  obtain ⟨⟨m1, back⟩, hIdxMut, hM1, hBack⟩ :=
    Library.ok_of_spec (Slice.index_mut_usize_spec met q.start (by simpa [Slice.length] using hStartLt))
  have hM1Eq : m1 = mPre := by
    rw [List.getElem?_eq_getElem hStartLt] at hAt0
    exact hM1.trans (Option.some.inj hAt0)
  let met' := back mSynced
  have hMet'Val : met'.val = met.val.set q.start.val mSynced := by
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
    have hSameFam : same_family mPre.local mPre.remote = ok true := by
      rw [hLoc, hRem]; unfold same_family; rfl
    have hChk : check borrowUdpMem.AddressListInst bareIpLoopbackCidr.address 0#u128 addrs mPre.local =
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
  have hView' : UdpQueue.View bMetaRead bPayRead q' [mSynced] met' pay := by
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

/-- Exact execution of `InterfaceOf.sync_sockets_slow` from the cold pre-poll
borrowed socket set (`device_mtu = 0#u32`, `checked4 = .Unchecked`,
`mPre.entry = .Outbound portA .Unchecked ...`) on the configured bare-IP
loopback interface: installs `device_mtu = 1500#u32 = iface1.cx.device_ip_mtu`,
`source4 = 192.0.2.1`, `source6 = 0`, `addresses = iface1.stack.addresses`,
`size4_max = 1480`, `size6_max = 1460`, `payload4_max = 1472`,
`payload6_max = 1452`, promotes both rows and row 0's queued outbound entry
from `.Unchecked` to `.Held`, and preserves `mSynced.local = V4 [0; 4]` and
exact queued payload bytes. -/
theorem borrow_cold_sync_sockets_slow
    {s0 iface1 : iface.InterfaceOf R0 MB0}
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {stamp : time.Instant}
    (cfg : BareIpLoopbackConfigured s0 iface1 sources ports stamp)
    {s₅ : AppBorrowSockets} {qTx : Queue (Slice Meta) (Slice U8)}
    {mPre : Meta} {met : Slice Meta} {pay : Slice U8} {portA portB : U16}
    (hRows : s₅.udp.udp.rows =
      mkSlice
        [{ concreteEmptySocket with port := portA, checked4 := .Unchecked, checked6 := .Unchecked, tx := qTx },
         { concreteEmptySocket with port := portB, checked4 := .Unchecked, checked6 := .Unchecked }]
        (by simp))
    (hConfigGen0 : s₅.config_gen = 0#u64)
    (hSendErr : s₅.udp.udp.send_error = none)
    (hDefAt : s₅.udp.udp.deferred_at = core.num.U64.MAX)
    (hTcpDef : s₅.tcp.host.deferred_mask = 0#u8)
    (view : UdpQueue.View bMetaRead bPayRead qTx [mPre] met pay)
    (hLoc : mPre.local = .V4 (Array.repeat 4#usize 0#u8))
    (hRem : mPre.remote = .V4 borrowedBareIpLoopbackOctets)
    (hEnt : mPre.entry = .Outbound portA .Unchecked 0#u8 none .Want)
    (hLenFit : mPre.len.val ≤ 1452) :
    let mSynced : Meta := { mPre with entry := .Outbound portA .Held 0#u8 none .Want }
    ∃ (qTx' : Queue (Slice Meta) (Slice U8)) (met' : Slice Meta) (sSync : AppBorrowSockets),
      iface.InterfaceOf.sync_sockets_slow borrowTcpSocketsMemory borrowUdpSockMem iface1 s₅ = ok sSync ∧
      sSync.config_gen = iface1.stack.config_gen ∧
      sSync.arrived_changed = s₅.arrived_changed ∧
      sSync.udp_quiet = s₅.udp_quiet ∧
      sSync.tcp = { s₅.tcp with
        host := { s₅.tcp.host with device_mtu := iface1.cx.device_ip_mtu }
        due_at := 0#u64, input := true, touched := true } ∧
      sSync.tcp.host.device_mtu = 1500#u32 ∧
      sSync.tcp.host.device_mtu = iface1.cx.device_ip_mtu ∧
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
      UdpQueue.View bMetaRead bPayRead qTx' [mSynced] met' pay ∧
      mSynced.local = .V4 (Array.repeat 4#usize 0#u8) ∧
      mSynced.remote = .V4 borrowedBareIpLoopbackOctets ∧
      mSynced.port = mPre.port ∧
      mSynced.entry = .Outbound portA .Held 0#u8 none .Want ∧
      UdpQueue.octetsOf pay.val mSynced = UdpQueue.octetsOf pay.val mPre := by
  intro mSynced
  let rowA : BorrowRow :=
    { concreteEmptySocket with port := portA, checked4 := .Unchecked, checked6 := .Unchecked, tx := qTx }
  let rowB : BorrowRow :=
    { concreteEmptySocket with port := portB, checked4 := .Unchecked, checked6 := .Unchecked }
  let u1 : AppBorrowUdpState := { s₅.udp.udp with
    source4 := bareIpLoopbackCidr.address, source6 := 0#u128, addresses := iface1.stack.addresses }
  let u2 : AppBorrowUdpState := { u1 with size4_max := 1480#usize, size6_max := 1460#usize }
  -- 1. `Udp.set_sizes` (`drop_unfit` finds both rows fit).
  have hCount2 : borrowUdpMem.fictionet_corelayerRowsSelf_RowsSocketInst.count s₅.udp.udp.rows = ok 2#usize := by
    rw [hRows]; exact borrow_rows_count2 rowA rowB
  have hRow0 : borrowUdpMem.fictionet_corelayerRowsSelf_RowsSocketInst.row s₅.udp.udp.rows 0#usize =
      ok (some rowA) := by
    rw [hRows]; exact borrow_rows_get0 rowA rowB
  have hRow1 : borrowUdpMem.fictionet_corelayerRowsSelf_RowsSocketInst.row s₅.udp.udp.rows 1#usize =
      ok (some rowB) := by
    rw [hRows]; exact borrow_rows_get1 rowA rowB
  have hFrontA : Queue.front bMetaRead bMetaWrite bPayRead bPayWrite qTx = ok (some mPre) :=
    UdpQueue.front_view bMetaRead bMetaWrite bPayRead bPayWrite view
  have hFrontB : Queue.front bMetaRead bMetaWrite bPayRead bPayWrite concreteEmptyQueue = ok none := rfl
  have hFitsA : fits_family mPre.remote mPre.len 1480#usize 1460#usize = ok true := by
    rw [hRem]; exact borrow_fits_family_v4_1480 mPre.len hLenFit
  have hDropUnfit : Udp.drop_unfit borrowUdpMem u2 = ok u2 := by
    have hLoop2 : Udp.drop_unfit_loop borrowUdpMem u2.rows u2.turn u2.chosen u2.source4 u2.source6
        u2.addresses u2.size4_max u2.size6_max u2.send_error u2.send_error_at u2.ephemeral_key
        u2.ephemeral_binds u2.deferred_at u2.bootstrap u2.too_big 2#usize 2#usize =
        ok (u2.rows, u2.turn, u2.chosen, u2.source4, u2.source6, u2.addresses, u2.size4_max,
            u2.size6_max, u2.send_error, u2.send_error_at, u2.ephemeral_key, u2.ephemeral_binds,
            u2.deferred_at, u2.bootstrap, u2.too_big) := by
      rw [Udp.drop_unfit_loop]; simp
    have hLoop1 : Udp.drop_unfit_loop borrowUdpMem u2.rows u2.turn u2.chosen u2.source4 u2.source6
        u2.addresses u2.size4_max u2.size6_max u2.send_error u2.send_error_at u2.ephemeral_key
        u2.ephemeral_binds u2.deferred_at u2.bootstrap u2.too_big 2#usize 1#usize =
        ok (u2.rows, u2.turn, u2.chosen, u2.source4, u2.source6, u2.addresses, u2.size4_max,
            u2.size6_max, u2.send_error, u2.send_error_at, u2.ephemeral_key, u2.ephemeral_binds,
            u2.deferred_at, u2.bootstrap, u2.too_big) := by
      rw [Udp.drop_unfit_loop]
      have hR1' : borrowUdpMem.fictionet_corelayerRowsSelf_RowsSocketInst.row u2.rows 1#usize = ok (some rowB) := hRow1
      have hW1 : rowB.wait_v6 = .None := rfl
      simp only [show (1#usize : Usize) < 2#usize by decide, ↓reduceIte]
      apply thenOk hR1'; dsimp only
      rw [hW1]; simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
      change (do let o3 ← Queue.front bMetaRead bMetaWrite bPayRead bPayWrite concreteEmptyQueue; _) = _
      apply thenOk hFrontB; dsimp only
      apply thenOk (StackDifftest.usize_add_eq 1#usize 1#usize 2#usize rfl)
      exact hLoop2
    have hLoop0 : Udp.drop_unfit_loop borrowUdpMem u2.rows u2.turn u2.chosen u2.source4 u2.source6
        u2.addresses u2.size4_max u2.size6_max u2.send_error u2.send_error_at u2.ephemeral_key
        u2.ephemeral_binds u2.deferred_at u2.bootstrap u2.too_big 2#usize 0#usize =
        ok (u2.rows, u2.turn, u2.chosen, u2.source4, u2.source6, u2.addresses, u2.size4_max,
            u2.size6_max, u2.send_error, u2.send_error_at, u2.ephemeral_key, u2.ephemeral_binds,
            u2.deferred_at, u2.bootstrap, u2.too_big) := by
      rw [Udp.drop_unfit_loop]
      have hR0' : borrowUdpMem.fictionet_corelayerRowsSelf_RowsSocketInst.row u2.rows 0#usize = ok (some rowA) := hRow0
      have hW0 : rowA.wait_v6 = .None := rfl
      simp only [show (0#usize : Usize) < 2#usize by decide, ↓reduceIte]
      apply thenOk hR0'; dsimp only
      rw [hW0]; simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
      change (do let o3 ← Queue.front bMetaRead bMetaWrite bPayRead bPayWrite qTx; _) = _
      apply thenOk hFrontA; dsimp only
      have hFitsA' : fits_family mPre.remote mPre.len u2.size4_max u2.size6_max = ok true := hFitsA
      apply thenOk hFitsA'
      simp only [↓reduceIte]
      apply thenOk (StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl)
      exact hLoop1
    unfold Udp.drop_unfit
    have hCnt' : borrowUdpMem.fictionet_corelayerRowsSelf_RowsSocketInst.count u2.rows = ok 2#usize := hCount2
    rw [hCnt', Std.bind_ok, hLoop0, Std.bind_ok]; rfl
  have hUdpSetSizes : Udp.set_sizes borrowUdpMem u1 1480#usize 1460#usize = ok u2 := by
    unfold Udp.set_sizes
    have hIsNone : core.option.Option.is_none u1.send_error = true := by simp [u1, hSendErr]
    simp only [hIsNone, ↓reduceIte]; exact hDropUnfit
  have hSockSetSizes : sockets.udp.UdpSockets.set_sizes borrowUdpSockMem
      { s₅.udp with udp := u1 } 1480#usize 1460#usize iface1.stack.last_now =
      ok { s₅.udp with udp := u2, payload4_max := 1472#usize, payload6_max := 1452#usize } := by
    unfold sockets.udp.UdpSockets.set_sizes
    have hL0 : sockets.udp.UdpSockets.set_sizes_loop0 borrowUdpSockMem { s₅.udp with udp := u1 }
        iface1.stack.last_now = ok (s₅.udp.set, u1.rows, u1.turn, u1.chosen, u1.source4, u1.source6,
          u1.addresses, u1.size4_max, u1.size6_max, u1.send_error, u1.send_error_at, u1.ephemeral_key,
          u1.ephemeral_binds, u1.deferred_at, u1.bootstrap, u1.too_big, s₅.udp.entries, s₅.udp.count,
          s₅.udp.queue_entries, s₅.udp.queue_bytes) := by
      rw [sockets.udp.UdpSockets.set_sizes_loop0]; simp [u1, hSendErr]
    have hL1 : sockets.udp.UdpSockets.set_sizes_loop1 borrowUdpSockMem u2 iface1.stack.last_now =
        ok (u2.rows, u2.turn, u2.chosen, u2.source4, u2.source6, u2.addresses, u2.size4_max,
          u2.size6_max, u2.send_error, u2.send_error_at, u2.ephemeral_key, u2.ephemeral_binds,
          u2.deferred_at, u2.bootstrap, u2.too_big) := by
      rw [sockets.udp.UdpSockets.set_sizes_loop1]; simp [u2, u1, hSendErr]
    apply thenOk hL0
    apply thenOk hUdpSetSizes
    apply thenOk cold_payload_max_1480
    apply thenOk cold_payload_max_1460
    exact thenOk hL1 rfl
  -- 2. `Udp.check_sources` promotes `.Unchecked -> .Held` on both rows and row 0's queued entry.
  obtain ⟨qTx', met', hChkTx, hView', hOct'⟩ :=
    check_sources_single_outbound_unchecked qTx mPre met pay portA iface1.stack.addresses view hLoc hRem hEnt
  let rowA' : BorrowRow := { concreteEmptySocket with port := portA, checked4 := .Held, tx := qTx' }
  let rowB' : BorrowRow := { concreteEmptySocket with port := portB, checked4 := .Held }
  let u3 : AppBorrowUdpState := { u2 with rows := mkSlice [rowA', rowB'] (by simp) }
  have hChkSources : Udp.check_sources borrowUdpMem u2 = ok u3 := by
    have hSrc4 : source4_of borrowUdpMem.AddressListInst bareIpLoopbackCidr.address
        iface1.stack.addresses = ok bareIpLoopbackCidr.address := by
      unfold source4_of; simp [bareIpLoopbackAddr_ne_zero]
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
  -- 3. `Tcp.set_device_mtu` writes `iface1.cx.device_ip_mtu = 1500#u32`; `unblocked_cold`.
  let tcpHostSynced : AppBorrowTcpHost := { s₅.tcp.host with device_mtu := iface1.cx.device_ip_mtu }
  let sSync : AppBorrowSockets := { s₅ with
    tcp := { s₅.tcp with host := tcpHostSynced, due_at := 0#u64, input := true, touched := true }
    udp := { s₅.udp with udp := u3, payload4_max := 1472#usize, payload6_max := 1452#usize }
    config_gen := iface1.stack.config_gen }
  have hSyncRun : iface.InterfaceOf.sync_sockets_slow borrowTcpSocketsMemory borrowUdpSockMem iface1 s₅ =
      ok sSync := by
    unfold iface.InterfaceOf.sync_sockets_slow
    have hSrc : Stack.impl.sources iface1.stack = ok (bareIpLoopbackCidr.address, 0#u128) := by
      unfold Stack.impl.sources; rw [cfg.sourcesEq]
    have hSz : Stack.impl.sizes iface1.stack = ok (1480#usize, 1460#usize) := by
      unfold Stack.impl.sizes; rw [cfg.sizesEq]
    have hNow : Stack.impl.last_now iface1.stack = ok iface1.stack.last_now := rfl
    have hAddr : Stack.impl.addresses iface1.stack = ok iface1.stack.addresses := rfl
    have hSetAddr : borrowUdpSockMem.set_addresses s₅.udp.udp.addresses iface1.stack.addresses =
        ok iface1.stack.addresses := rfl
    have hTcpMtuRun : fictionet_layer_tcp.Tcp.set_device_mtu borrowTcpMemory s₅.tcp.host
        iface1.cx.device_ip_mtu = ok tcpHostSynced := rfl
    have hNoBoot : sockets.upper.SocketSet.has_ipv4_bootstrap borrowTcpSocketsMemory borrowUdpSockMem
        { s₅ with tcp := { s₅.tcp with host := tcpHostSynced },
                  udp := { s₅.udp with udp := u3, payload4_max := 1472#usize, payload6_max := 1452#usize } } =
        ok false := by
      unfold sockets.upper.SocketSet.has_ipv4_bootstrap
      change facade.has_aux_flag s₅.config_gen = ok false
      rw [hConfigGen0]; exact borrowed_has_aux_flag_zero
    have hGenRead : Stack.impl.config_gen iface1.stack = ok iface1.stack.config_gen := rfl
    have hTcpUnblk : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
        borrowTcpSocketsMemory.fictionet_layer_tcpmemoryMemoryInst tcpHostSynced = ok tcpHostSynced := by
      unfold fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
      have hDefT : tcpHostSynced.deferred_mask = 0#u8 := hTcpDef
      simp [hDefT]
    have hUdpUnblk : sockets.udp.UdpSockets.unblock borrowUdpSockMem
        { s₅.udp with udp := u3, payload4_max := 1472#usize, payload6_max := 1452#usize } =
        ok { s₅.udp with udp := u3, payload4_max := 1472#usize, payload6_max := 1452#usize } := by
      unfold sockets.udp.UdpSockets.unblock
      have hDef3 : u3.deferred_at = core.num.U64.MAX := hDefAt
      simp [hDef3]
    have hUnblkCold : sockets.upper.SocketSet.unblocked_cold borrowTcpSocketsMemory borrowUdpSockMem
        { s₅ with tcp := { s₅.tcp with host := tcpHostSynced },
                  udp := { s₅.udp with udp := u3, payload4_max := 1472#usize, payload6_max := 1452#usize },
                  config_gen := iface1.stack.config_gen } = ok sSync := by
      unfold sockets.upper.SocketSet.unblocked_cold sockets.tcp.TcpSockets.mark_input
      simp only [Std.bind_ok, hTcpUnblk, hUdpUnblk]
      rfl
    apply thenOk hSrc
    apply thenOk hSz
    apply thenOk hNow
    apply thenOk hAddr
    apply thenOk hSetAddr
    apply thenOk hSockSetSizes
    apply thenOk hChkSources
    apply thenOk hTcpMtuRun
    apply thenOk hNoBoot
    apply thenOk hGenRead
    apply thenOk cfg.configGenNoAux
    exact hUnblkCold
  exact ⟨qTx', met', sSync, hSyncRun, rfl, rfl, rfl, rfl, cfg.deviceMtu, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, hView', hLoc, hRem, rfl, rfl, hOct'⟩

/-- Post-sync IPv4 family-zero placeholder correspondence on the borrowed UDP
layer `sSync.udp.udp`: explicitly proves that `mSynced.local = V4 [0; 4]`
refutes `UdpLayerSim.CheckedSource c mSynced .Held` for any `c` with
`c.s4 = 192.0.2.1`, resolves to `V4 192.0.2.1 ≠ mSynced.local`, and runs
native `Udp.prepare` and `Udp.emit` producing exact `Udp.Encodes` and exact
payload bytes `wire.val.drop 8 = UdpQueue.octetsOf pay.val mSynced`. -/
theorem borrow_cold_synced_placeholder_correspondence
    {u : AppBorrowUdpState} {qTx' : Queue (Slice Meta) (Slice U8)}
    {mSynced : Meta} {met' : Slice Meta} {pay : Slice U8} {portA portB : U16}
    (hRows : u.rows =
      mkSlice [{ concreteEmptySocket with port := portA, checked4 := .Held, tx := qTx' },
               { concreteEmptySocket with port := portB, checked4 := .Held }] (by simp))
    (hTurn : u.turn = 0#usize)
    (hSrc4 : u.source4 = bareIpLoopbackCidr.address)
    (hS4 : u.size4_max = 1480#usize)
    (hSendErr : u.send_error = none)
    (hDefAt : u.deferred_at = core.num.U64.MAX)
    (hView' : UdpQueue.View bMetaRead bPayRead qTx' [mSynced] met' pay)
    (hLoc : mSynced.local = .V4 (Array.repeat 4#usize 0#u8))
    (hRem : mSynced.remote = .V4 borrowedBareIpLoopbackOctets)
    (hEnt : mSynced.entry = .Outbound portA .Held 0#u8 none .Want)
    (hLenFit : mSynced.len.val ≤ 1452) :
    (∀ (c : UdpLayerSim.Cfg), c.s4 = bareIpLoopbackCidr.address →
      ¬ UdpLayerSim.CheckedSource c mSynced .Held) ∧
    resolved mSynced.local u.source4 u.source6 = ok (.V4 borrowedBareIpLoopbackOctets) ∧
    addresses.Address.V4 borrowedBareIpLoopbackOctets ≠ mSynced.local ∧
    ∀ (now : U64) (out : Slice U8), out.length = 8 + mSynced.len.val →
      ∃ (len : Usize) (u' : AppBorrowUdpState) (wire : Slice U8),
        len.val = 8 + mSynced.len.val ∧
        Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare borrowUdpMem u now =
          ok (some
            { len := len
              least := 0#usize
              requested :=
                { source := .V4 borrowedBareIpLoopbackOctets
                  destination := .V4 borrowedBareIpLoopbackOctets
                  protocol := PROTOCOL
                  tos := 0#u8
                  hop_limit := none
                  df_mode := .Want
                  options := ()
                  payload := UScalar.cast .U32 len
                  receiver_limit := none
                  initializing := false } },
            { u with chosen := 0#usize }) ∧
        Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit borrowUdpMem
          { u with chosen := 0#usize } now out = ok (u', wire) ∧
        wire.length = 8 + mSynced.len.val ∧
        wire.val.drop 8 = UdpQueue.octetsOf pay.val mSynced ∧
        Udp.Encodes
          { addrs := emittedUdpIpv4Addrs borrowedBareIpLoopbackOctets borrowedBareIpLoopbackOctets }
          ⟨portA.val, mSynced.port.val, octs (UdpQueue.octetsOf pay.val mSynced)⟩
          (octs wire.val) := by
  have hToBe : core.num.U32.to_be_bytes bareIpLoopbackCidr.address = borrowedBareIpLoopbackOctets := by
    apply Std.Array.ext; rw [CodecMeaning.u32_to_be_bytes]; rfl
  have hRefutes : ∀ (c : UdpLayerSim.Cfg), c.s4 = bareIpLoopbackCidr.address →
      ¬ UdpLayerSim.CheckedSource c mSynced .Held := fun c hc4 =>
    builder_wildcard_placeholder_refutes_checkedSource
      (Or.inl ⟨hLoc, hc4 ▸ bareIpLoopbackAddr_ne_zero⟩)
  have hZeroFrom : core.num.U32.from_be_bytes (Array.repeat 4#usize 0#u8) = 0#u32 := by
    apply UScalar.eq_of_val_eq; rw [CodecMeaning.u32_from_be_bytes]; decide
  have hResolved : resolved mSynced.local u.source4 u.source6 = ok (.V4 borrowedBareIpLoopbackOctets) := by
    rw [hLoc, hSrc4]
    simp [resolved, hZeroFrom, addresses.Address.v4, lift, hToBe]
  have hNeLocal : addresses.Address.V4 borrowedBareIpLoopbackOctets ≠ mSynced.local := by
    intro hEq
    rw [hLoc] at hEq
    have hBack := congrArg core.num.U32.from_be_bytes (addresses.Address.V4.inj hEq)
    rw [borrowedBareIpLoopbackOctets_from_be_bytes, hZeroFrom] at hBack
    exact bareIpLoopbackAddr_ne_zero hBack
  refine ⟨hRefutes, hResolved, hNeLocal, ?_⟩
  intro now out hOutRoom
  let rowA' : BorrowRow := { concreteEmptySocket with port := portA, checked4 := .Held, tx := qTx' }
  let rowB' : BorrowRow := { concreteEmptySocket with port := portB, checked4 := .Held }
  have hTxPos : 0 < rowA'.tx.len.val := by
    change 0 < qTx'.len.val; rw [hView'.len]; simp
  have hNext : Udp.next_sender borrowUdpMem u = ok (some 0#usize) :=
    borrow_udp_next_sender_zero u rowA' rowB' hRows hTurn hTxPos
  have hRow0 : borrowUdpMem.fictionet_corelayerRowsSelf_RowsSocketInst.row u.rows 0#usize =
      ok (some rowA') := by
    rw [hRows]; exact borrow_rows_get0 rowA' rowB'
  have hFits : fits mSynced.len LENGTH4_MAX u.size4_max = ok true := by
    rw [hS4]
    simpa [fits_family] using borrow_fits_family_v4_1480 mSynced.len hLenFit
  have hLenBound : 8 + mSynced.len.val ≤ Udp.maxLength := by
    unfold Udp.maxLength; omega
  have hSlotMax : (0#usize : Usize).val + 1 ≤ Usize.max := by
    change 0 + 1 ≤ Usize.max; have := usize_max_ge_1; omega
  have hMain := builder_ipv4_wildcard_placeholder_prepare_emit (now := now)
    (borrowUdpStorageLaws .Off).rows hSendErr hDefAt hNext hRow0 hView' hSlotMax
    hEnt hLoc hRem (hSrc4 ▸ bareIpLoopbackAddr_ne_zero) hFits hLenBound hOutRoom
  have hToBeU : core.num.U32.to_be_bytes u.source4 = borrowedBareIpLoopbackOctets := by
    rw [hSrc4, hToBe]
  rw [hToBeU] at hMain
  exact hMain.2

#print axioms borrow_cold_sync_sockets_slow
#print axioms borrow_cold_synced_placeholder_correspondence

end StackGlue.Poll
