import StackProofs.Top.Glue.PollPublicUdpBorrowedExchangePull
import StackProofs.Top.Glue.PollCachedGuardsCache
import StackProofs.Top.Glue.PollEgressPhase
import Ipv4Write
import StackProofs.Effect.Time.MaxInstantMs
import StackProofs.Effect.Time.TotalMicros
import IpLayer.Effect.Host.CacheHop4

/-! # Borrowed bare-IP loopback egress primitives

Proves the reusable step lemmas for Poll 1 (emitting the queued UDP datagram
wrapped in IPv4 `192.0.2.1 -> 192.0.2.1`) and Poll 2 (idle egress after
receive): `advance_time` at the current stamp, empty-row `Tcp.prepare` and
`Tcp.wake`, idle `LowerDrain`, IPv4 loopback `tx_ip_header`, and exact
`tx.Stack.emit_udp_ip` producing both `Ipv4Encodes` and `Udp.Encodes`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open _root_.Ip.Calls (IpMemory)
open StackEffect.StorageSliceVec
open StackEffect.Tx (ipMem)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

local notation:max "wire" l:max => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

private abbrev borrowUdpMem := borrowUdpMemory .Off
private abbrev BorrowRow := Socket (Slice Meta) (Slice U8)

private theorem thenOk {α β : Type} {run : Result α} {a : α} {f : α → Result β} {target : Result β}
    (first : run = ok a) (rest : f a = target) : (do let x ← run; f x) = target := by
  rw [first, Std.bind_ok, rest]

private theorem thenOk2 {α β γ : Type} {run : Result (α × β)} {a : α} {b : β}
    {f : α → β → Result γ} {target : Result γ} (first : run = ok (a, b)) (rest : f a b = target) :
    (do let (x, y) ← run; f x y) = target := by
  rw [first, Std.bind_ok]; exact rest

private theorem thenOk3 {α β γ δ : Type} {run : Result (α × β × γ)} {a : α} {b : β} {c : γ}
    {f : α → β → γ → Result δ} {target : Result δ}
    (first : run = ok (a, b, c)) (rest : f a b c = target) :
    (do let (x, y, z) ← run; f x y z) = target := by
  rw [first, Std.bind_ok]; exact rest

private theorem loopback_sr16 : bareIpLoopbackCidr.address >>> 16#i32 = ok 49152#u32 := by
  obtain ⟨v, hv, hvv, _⟩ := Library.ok_of_spec
    (U32.ShiftRight_IScalar_spec (x := bareIpLoopbackCidr.address) (y := 16#i32) (by decide) (by decide))
  rwa [UScalar.eq_of_val_eq (by rw [hvv]; decide : v.val = (49152#u32 : U32).val)] at hv

private theorem loopback_sr24 : bareIpLoopbackCidr.address >>> 24#i32 = ok 192#u32 := by
  obtain ⟨v, hv, hvv, _⟩ := Library.ok_of_spec
    (U32.ShiftRight_IScalar_spec (x := bareIpLoopbackCidr.address) (y := 24#i32) (by decide) (by decide))
  rwa [UScalar.eq_of_val_eq (by rw [hvv]; decide : v.val = (192#u32 : U32).val)] at hv

private theorem loopback_sr28 : bareIpLoopbackCidr.address >>> 28#i32 = ok 12#u32 := by
  obtain ⟨v, hv, hvv, _⟩ := Library.ok_of_spec
    (U32.ShiftRight_IScalar_spec (x := bareIpLoopbackCidr.address) (y := 28#i32) (by decide) (by decide))
  rwa [UScalar.eq_of_val_eq (by rw [hvv]; decide : v.val = (12#u32 : U32).val)] at hv

/-- `InterfaceOf.advance_time` at `self.now` is a pure no-op. -/
theorem borrow_advance_time_same {im : IpMemory} (self : ifaceOn! lm im) :
    iface.InterfaceOf.advance_time lm.mem im.mem self self.now = ok (self.now, self) := by
  unfold iface.InterfaceOf.advance_time
  simp only [StackTime.total_micros_eq]
  simp

private theorem borrow_tcp_count0 (h : AppBorrowTcpHost) (hRows : h.rows = Slice.new _) :
    borrowTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count h.rows = ok 0#usize := by
  rw [hRows]
  simp only [borrowTcpMemory, layer.Places.Blanket, layer.Rows.Blanket, layer.Rows.Blanket.count,
    core.convert.AsRefMut, core.convert.AsRefMut.as_ref,
    Slice.Insts.CoreConvertAsRefSlice, Slice.Insts.CoreConvertAsRefSlice.as_ref, Std.bind_ok]
  exact congrArg ok (UScalar.eq_of_val_eq rfl)

/-- `Tcp.prepare` on the empty borrowed TCP host returns `none` without changing state. -/
theorem borrow_tcp_prepare_empty (h : AppBorrowTcpHost) (now : U64)
    (hRows : h.rows = Slice.new _) (hOwed : h.owed_len = 0#usize)
    (hDef : h.deferred_mask = 0#u8) (hPrep : h.prepared = .Nothing) :
    fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      borrowTcpMemory h now = ok (none, h) := by
  have hCount0 := borrow_tcp_count0 h hRows
  have hChoose : fictionet_layer_tcp.Tcp.choose_len borrowTcpMemory h now = ok (none, h) := by
    obtain ⟨farM1, hFarM1, _⟩ := Library.ok_of_spec
      (U64.sub_spec (x := fictionet_layer_tcp.seq.FAR) (y := 1#u64) (by
        unfold fictionet_layer_tcp.seq.FAR; decide))
    obtain ⟨now1, hClk⟩ : ∃ now1, fictionet_layer_tcp.seq.clock_at now = ok now1 := by
      unfold fictionet_layer_tcp.seq.clock_at
      split
      · exact ⟨now, rfl⟩
      · exact ⟨farM1, hFarM1⟩
    cases h
    simp only at hOwed hDef hPrep hCount0
    subst hOwed; subst hDef; subst hPrep
    unfold fictionet_layer_tcp.Tcp.choose_len
    rw [hClk, Std.bind_ok]
    have hCond : (decide ((0#usize : Usize) > 0#usize) || (0#u8 : U8) != 0#u8) = false := by decide
    rw [hCond]
    simp only [Bool.false_eq_true, ↓reduceIte, hCount0, Std.bind_ok,
      show ¬ (0#usize : Usize) > 0#usize by decide]
  unfold fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
  rw [hChoose, Std.bind_ok]; rfl

/-- `Tcp.wake` on the empty borrowed TCP host returns `U64.MAX`. -/
theorem borrow_tcp_wake_empty (h : AppBorrowTcpHost)
    (hRows : h.rows = Slice.new _) (hOwed : h.owed_len = 0#usize)
    (hDef : h.deferred_mask = 0#u8) :
    fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
      borrowTcpMemory h = ok core.num.U64.MAX :=
  tcp_wake_max_of_all_closed borrowTcpMemory borrowTcpStorageLaws.rows (borrow_tcp_count0 h hRows) hOwed hDef
    fun _ _ inside => absurd inside (Nat.not_lt_zero _)

/-- Idle lower drain on the configured bare-IP loopback stack. Only `link.now`
may advance via `Link.advance`; every other link and IP field is untouched. -/
theorem borrow_lower_drain_idle {im : IpMemory} (st : stackOn! lm im) (now : time.Instant)
    (dev : BareIpLoopbackState) (changed : Bool)
    (hOwed : st.link.owed_len = 0#usize) (hLinkDue : st.link_due = core.num.U64.MAX)
    (hLastLe : st.last_now ≤ facade.MAX_INSTANT_MS)
    (hIcmp : st.ip.host.icmp.len = 0#usize)
    (hR4 : st.ip.host.routes4_len = 0#usize) (hR6 : st.ip.host.routes6_len = 0#usize)
    (hReasm : st.ip.reasm.earliest = core.num.U64.MAX)
    (hWant : st.ip.host.want_wake = core.num.U64.MAX)
    (hP4 : st.ip.host.has_pmtu4 = false) (hP6 : st.ip.host.has_pmtu6 = false) :
    ∃ link',
      fictionet_layer_link.Link.advance lm.mem st.link st.last_now = ok link' ∧
      (link' = st.link ∨ ∃ t, link' = { st.link with now := t }) ∧
      LowerDrain bareIpLoopbackDevice now st dev changed { st with link := link' } dev true changed := by
  have hLastLtMax : st.last_now < core.num.U64.MAX := by
    simp only [StackTime.max_instant_ms_eq] at hLastLe
    have h1 : st.last_now.val ≤ 9223372036854775 := hLastLe
    have h2 : core.num.U64.MAX.val = 18446744073709551615 := by decide
    change st.last_now.val < core.num.U64.MAX.val; omega
  have hNoLink : tx.Stack.needs_link_drain lm.mem im.mem st = ok false := by
    unfold tx.Stack.needs_link_drain
    have hGe : ¬ st.last_now ≥ st.link_due := by
      rw [hLinkDue]; exact not_le_of_gt hLastLtMax
    simp [hOwed, hGe]
  let link' := LinkEffect.advancedLink st.link st.last_now
  have hAdv : fictionet_layer_link.Link.advance lm.mem st.link st.last_now = ok link' := LinkEffect.advance_eq _ _ _
  have hLinkShape : link' = st.link ∨ ∃ u, link' = { st.link with now := u } := .inr ⟨_, rfl⟩
  have hNoIp : tx.Stack.needs_ip_drain lm.mem im.mem { st with link := link' } = ok false := by
    unfold tx.Stack.needs_ip_drain
      fictionet_layer_ip.reasm.Reassembly.wake
    have hNotMax : ¬ core.num.U64.MAX ≤ st.last_now := not_le_of_gt hLastLtMax
    have hOr0 : ((0#usize : Usize) ||| 0#usize) = 0#usize := by
      apply UScalar.eq_of_val_eq; simp [UScalar.val_or]
    simp only [bne_self_eq_false, Std.bind_ok,
      hIcmp, hR4, hR6, hReasm, hWant, hOr0, lift, hNotMax]
    rfl
  have hPmtu : fictionet_layer_ip.Host.path_mtu_clock (ipMem im) st.ip.host st.last_now =
      ok st.ip.host := by
    unfold fictionet_layer_ip.Host.path_mtu_clock
    simp [hP4, hP6]
  have hPrepLower : tx.Stack.prepare_lower lm.mem im.mem st = ok (none, { st with link := link' }) := by
    unfold tx.Stack.prepare_lower
    apply thenOk hNoLink
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply thenOk hAdv
    apply thenOk hNoIp
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact thenOk hPmtu rfl
  have hStep : iface.egress.InterfaceOf.lower_step lm.mem im.mem bareIpLoopbackDevice st now dev =
      ok (.Nothing, { st with link := link' }, dev) := by
    unfold iface.egress.InterfaceOf.lower_step
    exact thenOk hPrepLower rfl
  exact ⟨link', hAdv, hLinkShape, .idle hStep⟩

private theorem loopback_v4_idx {im : IpMemory} (h : StackHost im)
    (hHead : h.v4.val[0]? = some bareIpLoopbackCidr) :
    Slice.index_usize h.v4.to_slice 0#usize = ok bareIpLoopbackCidr := by
  obtain ⟨x, hx, hxv⟩ := Library.ok_of_spec
    (Slice.index_usize_spec h.v4.to_slice 0#usize (by simp [Slice.length, Array.val_to_slice]))
  have hEq : x = bareIpLoopbackCidr := by
    have h0 : h.v4.val[0]? = some h.v4.val[0] := List.getElem?_eq_getElem (by simp)
    rw [hHead] at h0
    exact hxv.trans (by simpa [Array.val_to_slice] using (Option.some.inj h0).symm)
  rwa [hEq] at hx

/-- `Host.holds4` holds for `192.0.2.1` on the configured loopback host. -/
theorem borrow_host_holds4_loopback {im : IpMemory} (h : StackHost im)
    (hLen : h.v4_len = 1#usize) (hHead : h.v4.val[0]? = some bareIpLoopbackCidr) :
    fictionet_layer_ip.Host.holds4 (ipMem im) h bareIpLoopbackCidr.address = ok true := by
  have hIdx := loopback_v4_idx h hHead
  unfold fictionet_layer_ip.Host.holds4
  rw [hLen]
  apply thenOk (a := h.v4.to_slice) rfl
  rw [fictionet_layer_ip.Host.holds4_loop]
  simp only [show (0#usize : Usize) < 1#usize by decide, ↓reduceIte, hIdx, Std.bind_ok]

/-- `Host.is_direct4` holds for `192.0.2.1 -> 192.0.2.1` on the configured loopback host. -/
theorem borrow_host_is_direct4_loopback {im : IpMemory} (h : StackHost im)
    (hLen : h.v4_len = 1#usize) (hHead : h.v4.val[0]? = some bareIpLoopbackCidr) :
    fictionet_layer_ip.Host.is_direct4 (ipMem im) h bareIpLoopbackCidr.address
      bareIpLoopbackCidr.address = ok true := by
  have hIdx := loopback_v4_idx h hHead
  have hMask : fictionet_layer_ip.mask4 32#u8 = ok core.num.U32.MAX := by
    unfold fictionet_layer_ip.mask4; simp
  have hLoop1 : fictionet_layer_ip.Host.is_direct4_at_loop 1#usize bareIpLoopbackCidr.address
      bareIpLoopbackCidr.address h.v4.to_slice 1#usize true = ok true := by
    rw [fictionet_layer_ip.Host.is_direct4_at_loop]; simp
  unfold fictionet_layer_ip.Host.is_direct4 fictionet_layer_ip.Host.is_direct4_at
  apply thenOk loopback_sr16
  apply thenOk loopback_sr16
  apply thenOk loopback_sr28
  have hCond : (((((49152#u32 : U32) = 43518#u32 || (49152#u32 : U32) = 43518#u32) ||
      bareIpLoopbackCidr.address = core.num.U32.MAX) ||
      bareIpLoopbackCidr.address = 0#u32) || (12#u32 : U32) = 14#u32) = false := by decide
  rw [hCond]; simp only [Bool.false_eq_true, ↓reduceIte]
  apply thenOk (a := h.v4.to_slice) rfl
  rw [hLen, fictionet_layer_ip.Host.is_direct4_at_loop]
  simp only [show (0#usize : Usize) < 1#usize by decide, ↓reduceIte, hIdx, Std.bind_ok,
    show bareIpLoopbackCidr.prefix = 32#u8 from rfl, hMask,
    show ¬ (32#u8 : U8) < 31#u8 by decide, lift,
    StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl,
    decide_false, decide_true, Bool.false_and, Bool.and_self, Bool.false_or]
  refine thenOk hLoop1 ?_
  simp only [↓reduceIte]

/-- `tx.Stack.tx_ip_header` on `192.0.2.1 -> 192.0.2.1` returns `Sending.Now`
with a 20-byte IPv4 header. -/
theorem borrow_tx_ip_header_loopback {im : IpMemory} (st : stackOn! lm im) (payLen : U32)
    (hLen : st.ip.host.v4_len = 1#usize)
    (hHead : st.ip.host.v4.val[0]? = some bareIpLoopbackCidr)
    (hHop : st.ip.host.config.hop_limit = 64#u8)
    (hLast4 : st.ip.host.last4 = (0#u32, none))
    (hPmtu4 : st.ip.host.has_pmtu4 = false)
    (hPayMax : st.ip.host.payload_max.1 = 1480#u32)
    (hFit : payLen.val ≤ 1480) :
    let req : fictionet_interface_datagrams.IpSend U32 Unit :=
      { source := .V4 borrowedBareIpLoopbackOctets, destination := .V4 borrowedBareIpLoopbackOctets,
        protocol := PROTOCOL, tos := 0#u8, hop_limit := none, df_mode := .Want,
        options := (), payload := payLen, receiver_limit := none, initializing := false }
    ∃ bytes, 20#u32 + payLen = ok bytes ∧
      tx.Stack.tx_ip_header lm.mem im.mem { st with turn := .Second } req =
        ok (.Now {
          len := 20#usize,
          requested := { next_hop := .V4 borrowedBareIpLoopbackOctets, bytes, tos := 0#u8 },
          least := 0#usize }) := by
  intro req
  obtain ⟨bytes, hBytes, _⟩ := Library.ok_of_spec
    (U32.add_spec (x := 20#u32) (y := payLen) (by scalar_tac))
  have hAddrV4 : addresses.Address.v4 bareIpLoopbackCidr.address = ok (.V4 borrowedBareIpLoopbackOctets) := by
    unfold addresses.Address.v4; simp [lift, borrowedBareIpLoopbackOctets_to_be_bytes]
  have hNextHop : fictionet_layer_ip.Host.next_hop4_for_at (ipMem im) st.ip.host
      bareIpLoopbackCidr.address bareIpLoopbackCidr.address 0#u8 st.ip.host.now =
      ok (some bareIpLoopbackCidr.address) := by
    unfold fictionet_layer_ip.Host.next_hop4_for_at
    simp [borrow_host_is_direct4_loopback st.ip.host hLen hHead]
  have hPay4 : fictionet_layer_ip.Host.payload_max4 (ipMem im) st.ip.host
      bareIpLoopbackCidr.address = ok 1480#u32 := by
    unfold fictionet_layer_ip.Host.payload_max4
    rw [hPmtu4]
    rcases hPm : st.ip.host.payload_max with ⟨pm4, pm6⟩
    rw [hPm] at hPayMax
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact congrArg ok hPayMax
  have hHdrTo : fictionet_layer_ip.header_to req fictionet_layer_ip.v4.HEADER 1480#u32
      (some (.V4 borrowedBareIpLoopbackOctets)) =
      ok (.Now {
        len := 20#usize,
        requested := { next_hop := .V4 borrowedBareIpLoopbackOctets, bytes, tos := 0#u8 },
        least := 0#usize }) := by
    have hV4Hdr : fictionet_layer_ip.v4.HEADER = 20#usize := by
      unfold fictionet_layer_ip.v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl
    have hLen20 : fictionet_interface_datagrams.length 20#usize = ok 20#u32 := by
      unfold fictionet_interface_datagrams.length
      simp only [lift, Std.bind_ok]
      have hNG : ¬ (20#usize : Usize) > UScalar.cast .Usize core.num.U32.MAX := by
        change ¬ (UScalar.cast UScalarTy.Usize core.num.U32.MAX : Usize).val < 20
        rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt usize_max_ge_u32_max]; decide
      rw [ite_eq_right hNG]
      exact congrArg ok (UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; decide))
    have hNotGt : ¬ payLen > 1480#u32 := by
      change ¬ (1480#u32 : U32).val < payLen.val
      have h1480 : (1480#u32 : U32).val = 1480 := rfl
      omega
    unfold fictionet_layer_ip.header_to
    rw [hV4Hdr]; simp only [req, hNotGt, ↓reduceIte, hLen20, Std.bind_ok, hBytes]
  have hHeader4 : fictionet_layer_ip.Host.header4 (ipMem im) st.ip.host req
      bareIpLoopbackCidr.address (some (.V4 borrowedBareIpLoopbackOctets)) =
      ok (.Now {
        len := 20#usize,
        requested := { next_hop := .V4 borrowedBareIpLoopbackOctets, bytes, tos := 0#u8 },
        least := 0#usize }) := by
    unfold fictionet_layer_ip.Host.header4
    apply thenOk hPay4
    exact hHdrTo
  have hHeaderFor : fictionet_layer_ip.Host.header_for (ipMem im) st.ip.host req =
      ok (.Now {
        len := 20#usize,
        requested := { next_hop := .V4 borrowedBareIpLoopbackOctets, bytes, tos := 0#u8 },
        least := 0#usize }) := by
    unfold fictionet_layer_ip.Host.header_for
    apply thenOk3 (a := st.ip.host) (b := (none : Option U8)) (c := 64#u8) (by simp [req, hHop])
    rw [ite_eq_right (by decide : ¬ (64#u8 : U8) = 0#u8)]
    apply thenOk (a := bareIpLoopbackCidr.address) (by simp [lift, borrowedBareIpLoopbackOctets_from_be_bytes])
    apply thenOk (a := bareIpLoopbackCidr.address) (by simp [lift, borrowedBareIpLoopbackOctets_from_be_bytes])
    apply thenOk loopback_sr24
    rw [ite_eq_right (by decide : ¬ (192#u32 : U32) = 0#u32)]
    apply thenOk (borrow_host_holds4_loopback st.ip.host hLen hHead)
    rw [ite_eq_left rfl]
    apply thenOk loopback_sr24
    have h192ne : ¬ (decide ((192#u32 : U32) = 0#u32) || decide ((192#u32 : U32) = 127#u32)) = true := by decide
    rw [ite_eq_right h192ne]
    have hLastStep :
        (do
          let (i2, o1) := st.ip.host.last4
          let o2 ← (match o1 with
            | none => fictionet_layer_ip.Host.next_hop4_for_at (ipMem im) st.ip.host
                bareIpLoopbackCidr.address bareIpLoopbackCidr.address 0#u8 st.ip.host.now
            | some _ =>
              if i2 = bareIpLoopbackCidr.address then ok o1
              else fictionet_layer_ip.Host.next_hop4_for_at (ipMem im) st.ip.host
                bareIpLoopbackCidr.address bareIpLoopbackCidr.address 0#u8 st.ip.host.now)
          ok (st.ip.host.last4, o2)) =
        ok (st.ip.host.last4, some bareIpLoopbackCidr.address) := by
      rw [hLast4]
      exact thenOk hNextHop rfl
    apply thenOk2 (a := st.ip.host.last4) (b := some bareIpLoopbackCidr.address) (by
      rw [ite_eq_right (by decide : ¬ (192#u32 : U32) = 0#u32)]
      exact hLastStep)
    apply thenOk (a := some (.V4 borrowedBareIpLoopbackOctets)) (by simp only [hAddrV4, Std.bind_ok])
    exact hHeader4
  refine ⟨bytes, hBytes, ?_⟩
  unfold tx.Stack.tx_ip_header fictionet_layer_link.Link.supports_family
  simp only [req, Std.bind_ok, ↓reduceIte]
  exact thenOk hHeaderFor rfl

/-- Exact execution of `tx.Stack.emit_udp_ip` on the single queued loopback UDP
datagram: `Udp.emit` (`UdpLayerTop.OnlySend.emit`) followed by `Ip.wrap` (`ipv4.write` via
`Ipv4Write.ipv4_header_write`), emptying row 0's transmit queue and producing
exact `Ipv4Encodes` and `Udp.Encodes` proofs on the emitted frame. -/
theorem borrow_emit_udp_ip_loopback
    {im : IpMemory} (st : stackOn! lm im) (u : AppBorrowUdpState)
    (rowA rowB : BorrowRow) (m : Meta) (met : Slice Meta) (pay data buf : Slice U8)
    (portA portB : U16) (payLen : U32) (udpLen total : Usize)
    (hRows : u.rows = mkSlice [rowA, rowB] (by simp))
    (lone : UdpLayerTop.OnlySend borrowUdpMem u 2#usize 0#usize rowA m met pay)
    (hResolved : resolved m.local u.source4 u.source6 = ok (.V4 borrowedBareIpLoopbackOctets))
    (hRem : m.remote = .V4 borrowedBareIpLoopbackOctets) (hPort : m.port = portB)
    (hEnt : m.entry = .Outbound portA .Held 0#u8 none .Want)
    (hOct : UdpQueue.octetsOf pay.val m = data.val)
    (hFit : data.length ≤ 1452)
    (hUdpLen : udpLen.val = 8 + data.length)
    (hTotal : total.val = 20 + udpLen.val)
    (hBufLen : buf.len = total)
    (hV4Len : st.ip.host.v4_len = 1#usize)
    (hV4Head : st.ip.host.v4.val[0]? = some bareIpLoopbackCidr)
    (hHop : st.ip.host.config.hop_limit = 64#u8)
    (hLast4 : st.ip.host.last4 = (0#u32, none))
    (hRedir : st.ip.host.redirect4_set = false)
    (hR4 : st.ip.host.routes4_len = 0#usize)
    (hPmtu4 : st.ip.host.has_pmtu4 = false) :
    let req : fictionet_interface_datagrams.IpSend U32 Unit :=
      { source := .V4 borrowedBareIpLoopbackOctets, destination := .V4 borrowedBareIpLoopbackOctets,
        protocol := PROTOCOL, tos := 0#u8, hop_limit := none, df_mode := .Want,
        options := (), payload := payLen, receiver_limit := none, initializing := false }
    let plan : tx.IpPlan := { hdr_len := 20#usize, total, request := req }
    let udpAddrs : Udp.IpAddrs :=
      .v4 (wire borrowedBareIpLoopbackOctets.val) (wire borrowedBareIpLoopbackOctets.val) (by decide) (by decide)
    ∃ (pkt udpOut : Slice U8) (qTxEmpty : Queue (Slice Meta) (Slice U8))
      (hostNow : U64) (d : FictionetSpec.Ip.Ipv4Datagram),
      let ip' : StackEffect.StackIp im :=
        { st.ip with host := { st.ip.host with
            now := hostNow, last4 := (bareIpLoopbackCidr.address, some bareIpLoopbackCidr.address),
            last4_until := core.num.U64.MAX } }
      let rowA' : BorrowRow := { rowA with tx := qTxEmpty }
      let u' : AppBorrowUdpState :=
        { u with rows := mkSlice [rowA', rowB] (by simp), turn := 1#usize, chosen := core.num.Usize.MAX }
      tx.Stack.emit_udp_ip lm.mem im.mem borrowUdpMem { st with turn := .Second } { u with chosen := 0#usize } plan buf =
        ok ({ st with ip := ip', turn := .First }, u', pkt) ∧
      qTxEmpty.len = 0#usize ∧
      pkt.length = 28 + data.length ∧
      udpOut.length = 8 + data.length ∧
      (wire pkt.val).drop 20 = wire udpOut.val ∧
      FictionetSpec.Ip.Ipv4Encodes d (wire pkt.val) ∧
      d.header.ihl.toNat = 5 ∧ d.header.totalLength.toNat = 28 + data.length ∧
      d.header.df = true ∧ d.header.mf = false ∧ d.header.fragmentOffset.toNat = 0 ∧
      d.header.ttl.toNat = 64 ∧ d.header.protocol.toNat = 17 ∧
      d.header.src.toNat = bareIpLoopbackCidr.address.val ∧
      d.header.dst.toNat = bareIpLoopbackCidr.address.val ∧
      d.header.options = [] ∧ d.payload = wire udpOut.val ∧
      Udp.Encodes { addrs := udpAddrs }
        ⟨portA.val, portB.val, wire data.val⟩ (wire udpOut.val) ∧
      ∃ scratch : Slice U8, scratch.length = 8 + data.length ∧
        Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit borrowUdpMem
          { u with chosen := 0#usize } st.last_now scratch = ok (u', udpOut) := by
  intro req plan udpAddrs
  have hDataLen : m.len.val = data.length := by
    rw [← lone.length, hOct]
  have hBufLenVal : buf.length = total.val := by
    simpa [Slice.len] using congrArg UScalar.val hBufLen
  have hPlanLe : (20#usize : Usize) ≤ total ∧ total ≤ buf.len := by
    rw [hBufLen]
    refine ⟨?_, le_refl _⟩
    change 20 ≤ total.val; omega
  obtain ⟨⟨sUdp, backRange⟩, hIdxRange, hSUdpVal, hSUdpLen', hBackRange⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
      ({ start := 20#usize, «end» := total } : core.ops.range.Range Usize) buf
      (by change 20 ≤ total.val; omega) (by change total.val ≤ buf.length; omega))
  have hSUdpLen : sUdp.length = udpLen.val := by
    simpa [hTotal] using hSUdpLen'
  -- 1. `Udp.emit` on `sUdp`.
  have hHdrAdd : HEADER + m.len = ok udpLen :=
    StackDifftest.usize_add_eq HEADER m.len udpLen (by rw [UdpLayerSend.header_val, hDataLen, hUdpLen])
  have laws := borrowUdpStorageLaws .Off
  have hSame : UdpLayerRfc.SameIp (.V4 borrowedBareIpLoopbackOctets) m.remote udpAddrs := by rw [hRem]; exact ⟨rfl, rfl⟩
  have hMax : Udp.maxLength = 65535 := rfl
  obtain ⟨u1, udpOut, qTxEmpty, hUdpEmit, emitted, row, hEmpty⟩ := lone.emit (UdpLayerTop.rows_ok laws.rows)
    (.of_chain laws.metas) (.of_chain laws.payload) st.last_now (by simp [unspecified_source, hEnt]) hResolved hSame hEnt
    hHdrAdd (by omega) hSUdpLen
  have hTwo := (borrow_two_rows.2 hRows).first_changed row
  have hRowsAfter : u1.rows = mkSlice [{ rowA with tx := qTxEmpty }, rowB] (by simp) := borrow_two_rows.1 hTwo
  have hTurnAfter : u1.turn = 1#usize := UScalar.eq_of_val_eq emitted.turn
  have hAfter := emitted.frame
  rw [hRowsAfter, hTurnAfter] at hAfter
  rw [hAfter] at hUdpEmit
  have hOut2Len : udpOut.length = 8 + data.length := by
    rw [emitted.length, UdpLayerRfc.octs_length, hOct]
  have hEncoded : Udp.Encodes { addrs := udpAddrs } ⟨portA.val, portB.val, wire data.val⟩ (wire udpOut.val) := by
    rw [← hOct, ← hPort]; exact emitted.encodes
  -- 2. Put `udpOut` back into `buf` (`out1`), then run `Ip.wrap` via `Ipv4Write.ipv4_header_write`.
  let out1 := backRange udpOut
  have hOut1Val : out1.val = buf.val.take 20 ++ udpOut.val ++ buf.val.drop total.val := by
    have hB : out1.val = (buf.setSlice! 20 udpOut.val).val :=
      congrArg Slice.val (hBackRange udpOut)
    have hBV : buf.val.length = total.val := hBufLenVal
    have hO2V : udpOut.val.length = 8 + data.length := hOut2Len
    have hMin : min udpOut.val.length (buf.val.length - 20) = udpOut.val.length :=
      Nat.min_eq_left (by omega)
    have hTotEq : 20 + udpOut.val.length = total.val := by omega
    rw [Slice.setSlice!_val, List.setSlice!, hMin, List.take_of_length_le (le_refl _), hTotEq] at hB
    exact hB
  have hOut1Len : out1.length = total.val := by
    change out1.val.length = total.val
    have hBV : buf.val.length = total.val := hBufLenVal
    have hO2V : udpOut.val.length = 8 + data.length := hOut2Len
    rw [hOut1Val, List.length_append, List.length_append, List.length_take, List.length_drop,
      hBV, hO2V]; omega
  have hOut1Drop20 : (wire out1.val).drop 20 = wire udpOut.val := by
    have hBV : buf.val.length = total.val := hBufLenVal
    have hDropNil : buf.val.drop total.val = [] := List.drop_eq_nil_of_le (by omega)
    rw [hOut1Val, hDropNil, List.append_nil, List.map_append,
      List.drop_left' (by simp [List.length_take, hBV]; omega)]
  obtain ⟨⟨sIp, backTo⟩, hIdxTo, hSIpVal, _, hBackTo⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
      ({ «end» := total } : core.ops.range.RangeTo Usize) out1
      (by change total.val ≤ out1.length; omega))
  have hSIpEq : sIp = out1 := by
    apply Slice.ext
    rw [hSIpVal, List.slice, Nat.sub_zero, List.drop_zero,
      List.take_of_length_le (by change out1.length ≤ total.val; omega)]
  subst hSIpEq
  obtain ⟨now1, hCallNow⟩ : ∃ now1, fictionet_core.layer.call_time st.last_now = ok now1 :=
    ⟨Machines.callNow st.last_now, Machines.call_time_eq st.last_now⟩
  let hostNow : U64 := if now1 > st.ip.host.now then now1 else st.ip.host.now
  let hCached : StackHost im :=
    { st.ip.host with
      now := hostNow,
      last4 := (bareIpLoopbackCidr.address, some bareIpLoopbackCidr.address),
      last4_until := core.num.U64.MAX }
  have hCacheHop : fictionet_layer_ip.Host.cache_hop4 (ipMem im)
      { st.ip.host with now := hostNow } bareIpLoopbackCidr.address bareIpLoopbackCidr.address 0#u8 =
      ok hCached := by
    refine IpEffect.cache_hop4_effect.mpr (.filled ⟨hV4Len, hRedir, hR4, by decide, by decide⟩ ?_)
    unfold fictionet_layer_ip.Host.next_hop4_for_at
    simp [borrow_host_is_direct4_loopback { st.ip.host with now := hostNow } hV4Len hV4Head]
  have hSendDf : fictionet_layer_ip.Host.send_df4 (ipMem im) hCached .Want
      bareIpLoopbackCidr.address = ok .Set := by
    unfold fictionet_layer_ip.Host.send_df4; dsimp [hCached]; rw [hPmtu4]; simp
  let outgoing : fictionet_proto_ip.ipv4.Outgoing :=
    { tos := 0#u8, identification := 0#u16, dont_fragment := true, ttl := 64#u8,
      protocol := PROTOCOL, source := bareIpLoopbackCidr.address,
      destination := bareIpLoopbackCidr.address }
  obtain ⟨⟨wrote, pkt0⟩, hWriteRun, hWriteSpec⟩ :=
    Library.ok_of_spec (Ipv4Write.ipv4_header_write out1 outgoing)
  have hWroteTrue : wrote = true := by
    cases wrote
    · exact (hWriteSpec.2 ⟨by omega, by omega⟩).elim
    · rfl
  subst hWroteTrue
  obtain ⟨_, _, hPkt0Len, hPkt0Drop, d, hEnc, hIhl, hTotLen, _, _, _, hDf, hMf, hFrag,
    hTtl, hProto, hSrc, hDst, hOpts, hPay⟩ := hWriteSpec
  have hBackEq : backTo pkt0 = pkt0 := by
    apply Slice.ext
    have hB := hBackTo pkt0
    have hLenEq : pkt0.val.length = out1.val.length := by
      change pkt0.length = out1.length; exact hPkt0Len
    rw [List.setSlice!, List.take_zero, List.nil_append, Nat.zero_add,
      Nat.sub_zero, hLenEq, Nat.min_self, List.drop_length, List.append_nil,
      ← hLenEq, List.take_length] at hB
    exact hB
  have hIpWrap :
      fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap
        (ipMem im) st.ip st.last_now req out1 =
      ok ({ st.ip with host := hCached }, pkt0) := by
    unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap
    apply thenOk hCallNow
    have hNowIf : (if now1 > st.ip.host.now then ok now1 else ok st.ip.host.now) = ok hostNow := by
      by_cases hGt : now1 > st.ip.host.now <;> simp [hostNow, hGt]
    apply thenOk hNowIf
    apply thenOk (a := (st.ip.host.config, 64#u8)) (by simp [req, hHop])
    apply thenOk (a := bareIpLoopbackCidr.address) (by simp [lift, borrowedBareIpLoopbackOctets_from_be_bytes])
    apply thenOk (a := bareIpLoopbackCidr.address) (by simp [lift, borrowedBareIpLoopbackOctets_from_be_bytes])
    have hCacheStep :
        (let (i1, _) := st.ip.host.last4
         if (i1 != bareIpLoopbackCidr.address) = true
         then fictionet_layer_ip.Host.cache_hop4 (ipMem im)
           { st.ip.host with now := hostNow } bareIpLoopbackCidr.address bareIpLoopbackCidr.address 0#u8
         else ok { st.ip.host with now := hostNow }) = ok hCached := by
      rw [hLast4]
      change (if ((0#u32 : U32) != bareIpLoopbackCidr.address) = true then _ else _) = _
      rw [ite_eq_left (by decide)]
      exact hCacheHop
    apply thenOk hCacheStep
    apply thenOk hSendDf
    apply thenOk (a := (hCached, 0#u16)) rfl
    apply thenOk (a := true) rfl
    apply thenOk hWriteRun
    rfl
  have hEmitRun : tx.Stack.emit_udp_ip lm.mem im.mem borrowUdpMem { st with turn := .Second } { u with chosen := 0#usize } plan buf =
      ok ({ st with ip := { st.ip with host := hCached }, turn := .First },
          { u with rows := mkSlice [{ rowA with tx := qTxEmpty }, rowB] (by simp),
                   turn := 1#usize, chosen := core.num.Usize.MAX }, pkt0) := by
    unfold tx.Stack.emit_udp_ip
    rw [ite_eq_left (by simp [plan, hPlanLe.1, hPlanLe.2])]
    apply thenOk hIdxRange
    apply thenOk hUdpEmit
    apply thenOk hIdxTo
    apply thenOk hIpWrap
    exact congrArg ok (Prod.ext rfl (Prod.ext rfl hBackEq))
  have hPkt0Len28 : pkt0.length = 28 + data.length := by rw [hPkt0Len, hOut1Len]; omega
  refine ⟨pkt0, udpOut, qTxEmpty, hostNow, d, hEmitRun, hEmpty,
    hPkt0Len28, hOut2Len, hPkt0Drop.trans hOut1Drop20, hEnc, hIhl, by omega, hDf, hMf, hFrag,
    hTtl, by simpa [outgoing, PROTOCOL] using hProto, hSrc, hDst, hOpts,
    hPay.trans hOut1Drop20, hEncoded, sUdp, hSUdpLen.trans hUdpLen, hUdpEmit⟩

#print axioms borrow_advance_time_same
#print axioms borrow_tcp_prepare_empty
#print axioms borrow_tcp_wake_empty
#print axioms borrow_lower_drain_idle
#print axioms borrow_host_holds4_loopback
#print axioms borrow_host_is_direct4_loopback
#print axioms borrow_tx_ip_header_loopback
#print axioms borrow_emit_udp_ip_loopback

end StackGlue.Poll
