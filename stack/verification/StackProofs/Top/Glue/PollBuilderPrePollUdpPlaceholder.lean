import FictionetStack.Groups.device_Medium
import UdpLayer.Effect.MetaOptions
import UdpLayer.Lemmas.Rfc.Copy
import UdpLayer.Inv.Sim
import LinkLayer.Inv.State.Memory

/-! # Pre-poll UDP send obstructions and family-zero placeholder `prepare`/`emit` correspondence -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines Machines.Calls Machines.Storage
open UdpLayerTop UdpLayerSim UdpLayerRfc
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

section PrePollUdpSendObstructionsAndPlaceholder

variable {UM UE U P Rows Addr : Type}

/-- The cold host has zero capacity in both families. A lower-layer send
without options returns `DoesNotFit` because the UDP header alone exceeds that capacity. -/
theorem builder_pre_poll_udp_call_send_always_does_not_fit
    {mem : memory.Memory UM U P Rows Addr} {u : Udp UM U P Rows Addr}
    (now : U64) (req : fictionet_interface_datagrams_with_ports.SendRequest (Slice U8))
    (out : Slice U8) (hOptsEmpty : req.options.val = [])
    (hSize4 : u.size4_max = 0#usize) (hSize6 : u.size6_max = 0#usize) :
    Udp.call mem u now (.Send req) out =
      ok (some (.Sent (.Refused .DoesNotFit)), u, out) := by
  have hNoFit : ∀ (lmax : Usize), 8 ≤ lmax.val → lmax.val ≤ 65535 →
      fits req.data.len lmax 0#usize = ok false := by
    intro lmax hLo hHi
    unfold fits
    obtain ⟨lim, hSub, hLimVal⟩ := Library.ok_of_spec (Usize.sub_spec (x := lmax) (y := HEADER) (by
      rw [UdpLayerSend.header_val]; exact hLo))
    rw [hSub, Std.bind_ok]
    by_cases hGt : req.data.len > lim
    · simp only [hGt, ↓reduceIte]
    · simp only [hGt, ↓reduceIte]
      have hSum : HEADER.val + req.data.len.val ≤ Usize.max := by
        change ¬ lim.val < req.data.len.val at hGt
        rw [UdpLayerSend.header_val] at hLimVal ⊢
        scalar_tac
      obtain ⟨n, hAdd, hVal⟩ := Library.ok_of_spec (Usize.add_spec (x := HEADER) (y := req.data.len) hSum)
      rw [hAdd, Std.bind_ok]
      have hgt : ¬ n ≤ 0#usize := by
        change ¬ n.val ≤ 0
        rw [hVal, UdpLayerSend.header_val]; omega
      simp [hgt]
  have hNoFit4 : fits req.data.len LENGTH4_MAX 0#usize = ok false :=
    hNoFit LENGTH4_MAX (by unfold LENGTH4_MAX; scalar_tac) (by unfold LENGTH4_MAX; scalar_tac)
  have hNoFit6 : fits req.data.len LENGTH6_MAX 0#usize = ok false :=
    hNoFit LENGTH6_MAX (by unfold LENGTH6_MAX; scalar_tac) (by unfold LENGTH6_MAX; scalar_tac)
  have hEmpty : core.slice.Slice.is_empty req.options = ok true := by
    unfold core.slice.Slice.is_empty
    simp [Slice.length, hOptsEmpty]
  unfold Udp.call
  dsimp only
  unfold Udp.send fits_family
  rw [hEmpty, Std.bind_ok]
  dsimp only
  rw [hSize4, hSize6]
  cases req.destination <;> simp [hNoFit4, hNoFit6]

/-- When the host has a nonzero source in the packet family, a queued zero
placeholder resolves to that address and fails the checked-source equality. -/
theorem builder_wildcard_placeholder_refutes_checkedSource
    {c : Cfg} {m : Meta} {chk : SourceCheck}
    (hZero : (m.local = .V4 (Array.repeat 4#usize 0#u8) ∧ c.s4 ≠ 0#u32) ∨
             (m.local = .V6 (Array.repeat 16#usize 0#u8) ∧ c.s6 ≠ 0#u128)) :
    ¬ UdpLayerSim.CheckedSource c m chk := by
  intro hCs
  have hRes := hCs.resolved
  rcases hZero with ⟨hL4, hNz4⟩ | ⟨hL6, hNz6⟩
  · have hFrom0 : core.num.U32.from_be_bytes (Array.repeat 4#usize 0#u8) = 0#u32 := by
      apply UScalar.eq_of_val_eq; rw [CodecMeaning.u32_from_be_bytes]; decide
    rw [hL4] at hRes
    simp only [resolved, hFrom0, ↓reduceIte, addresses.Address.v4, lift, Std.bind_ok, ok.injEq,
      addresses.Address.V4.injEq] at hRes
    have hBack := congrArg core.num.U32.from_be_bytes hRes
    rw [from_to_u32, hFrom0] at hBack
    exact hNz4 hBack
  · have hFrom0 : core.num.U128.from_be_bytes (Array.repeat 16#usize 0#u8) = 0#u128 := by
      apply UScalar.eq_of_val_eq; rw [CodecMeaning.u128_from_be_bytes]; decide
    rw [hL6] at hRes
    simp only [resolved, hFrom0, ↓reduceIte, addresses.Address.v6, lift, Std.bind_ok, ok.injEq,
      addresses.Address.V6.injEq] at hRes
    have hBack := congrArg core.num.U128.from_be_bytes hRes
    rw [from_to_u128, hFrom0] at hBack
    exact hNz6 hBack

/-- Pseudo-header IP addresses for an emitted IPv4 UDP datagram. -/
def emittedUdpIpv4Addrs (src dst : Array U8 4#usize) : Udp.IpAddrs :=
  .v4 (octs src.val) (octs dst.val) (by rw [octs_length]; exact src.property)
    (by rw [octs_length]; exact dst.property)

/-- Pseudo-header IP addresses for an emitted IPv6 UDP datagram. -/
def emittedUdpIpv6Addrs (src dst : Array U8 16#usize) : Udp.IpAddrs :=
  .v6 (octs src.val) (octs dst.val) (by rw [octs_length]; exact src.property)
    (by rw [octs_length]; exact dst.property)

/-- Native `Udp.prepare` and `Udp.emit` for a queued IPv4 datagram whose source is checked and
resolves to `src`: the request goes from `src`, and the datagram has its pseudo-header address,
ports, length and exact payload bytes. -/
theorem builder_ipv4_prepare_emit
    {mem : memory.Memory UM U P Rows Addr}
    (hRows : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {u : Udp UM U P Rows Addr} {slot : Usize} {row : Socket U P}
    {m : Meta} {ms : List Meta} {met : Slice Meta} {pay out : Slice U8}
    {srcPort : U16} {tos : U8} {hop : Option U8} {df : fictionet_interface_datagrams.DfMode}
    {src dst : Array U8 4#usize} {now : U64}
    (hNoErr : u.send_error = none)
    (hIdle : u.deferred_at = core.num.U64.MAX)
    (hNext : Udp.next_sender mem u = ok (some slot))
    (hRow : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row u.rows slot = ok (some row))
    (hView : UdpQueue.View mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst row.tx (m :: ms) met pay)
    (hSlotLtMax : slot.val + 1 ≤ Usize.max)
    (hHeld : m.entry = .Outbound srcPort .Held tos hop df)
    (hRes : resolved m.local u.source4 u.source6 = ok (.V4 src))
    (hRemote : m.remote = .V4 dst)
    (hFits : fits m.len LENGTH4_MAX u.size4_max = ok true)
    (hLenBound : 8 + m.len.val ≤ Udp.maxLength)
    (hOutRoom : out.length = 8 + m.len.val) :
    ∃ (len : Usize) (u' : Udp UM U P Rows Addr) (wire : Slice U8),
      len.val = 8 + m.len.val ∧
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem u now =
        ok (some
          { len := len
            least := 0#usize
            requested :=
              { source := .V4 src
                destination := .V4 dst
                protocol := PROTOCOL
                tos := tos
                hop_limit := hop
                df_mode := df
                options := ()
                payload := UScalar.cast .U32 len
                receiver_limit := none
                initializing := false } },
          { u with chosen := slot }) ∧
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit mem
        { u with chosen := slot } now out = ok (u', wire) ∧
      wire.length = 8 + m.len.val ∧
      wire.val.drop 8 = UdpQueue.octetsOf pay.val m ∧
      Udp.Encodes { addrs := emittedUdpIpv4Addrs src dst }
        ⟨srcPort.val, m.port.val, octs (UdpQueue.octetsOf pay.val m)⟩ (octs wire.val) := by
  have hFront := UdpQueue.front_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
    mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
    mem.coreconvertAsMutSelf_PayloadSliceU8Inst hView
  have hFirst : Udp.first mem u slot = ok (some m) :=
    (UdpLayerSim.first_effect mem u slot (some m)).2 (.socket hRow hFront)
  have hRoomSum : HEADER.val + m.len.val ≤ Usize.max := by
    rw [UdpLayerSend.header_val]; unfold Udp.maxLength at hLenBound; scalar_tac
  obtain ⟨len, hAdd, hLenEq⟩ := Library.ok_of_spec (Usize.add_spec (x := HEADER) (y := m.len) hRoomSum)
  have hLenVal : len.val = 8 + m.len.val := by rw [hLenEq, UdpLayerSend.header_val]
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
        { len := len
          least := 0#usize
          requested :=
            { source := .V4 src
              destination := .V4 dst
              protocol := PROTOCOL
              tos := tos
              hop_limit := hop
              df_mode := df
              options := ()
              payload := UScalar.cast .U32 len
              receiver_limit := none
              initializing := false } },
        { u with chosen := slot }) := by
    unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
    simp [hNoErr, hIdle, hNext, hFirst, unspecified_source, Udp.sendable, hHeld,
      hRes, hAdd, send_of, hRemote, fits_family, hFits, hWireLen]
  obtain ⟨oRow, rowBack, hR0, hRowMut⟩ := hRows.1 u.rows slot
  obtain rfl := Library.ok_inj (hR0.symm.trans hRow)
  have hBoots : Udp.first_boots mem { u with chosen := core.num.Usize.MAX } slot = ok false := by
    unfold Udp.first_boots
    have hF2 : Udp.first mem { u with chosen := core.num.Usize.MAX } slot = ok (some m) :=
      (UdpLayerSim.first_effect mem _ slot (some m)).2 (.socket hRow hFront)
    rw [hF2, Std.bind_ok]
    apply UdpLayerSim.boots_false_of
    simp [unspecified_source, hHeld]
  have hNonempty : row.tx.len ≠ 0#usize := by
    intro hz
    have hv := hView.len
    rw [hz] at hv
    simp at hv
  have hMetaAt : met.val[row.tx.start.val]'hView.start = m := by
    have atStart := hView.slots 0 (by simp)
    rw [Nat.add_zero, Nat.mod_eq_of_lt hView.start, List.getElem?_eq_getElem hView.start,
      Option.some.injEq] at atStart
    exact atStart
  have hDataFits : m.offset.val + m.len.val ≤ pay.length :=
    UdpRing.layout_bounds hView.layout (UdpQueue.run m) (List.mem_map.mpr ⟨m, by simp, rfl⟩)
  have hOpts0 : Meta.options m = ok 0#usize := by
    simp [UdpQueue.options_eq, UdpQueue.optionsOf, hHeld]
  obtain ⟨body, hFrontData, hBodyOct⟩ := front_data_spec
    mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
    mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst
    row.tx met pay hView.hmeta hView.hpay hNonempty hView.start
    (by rw [hMetaAt]; exact hDataFits) (by rw [hMetaAt]; exact hOpts0)
  have hBodyBytes : body.val = UdpQueue.octetsOf pay.val m := by rw [hBodyOct, hMetaAt]; rfl
  have hBodyLen : body.length = m.len.val := by
    change body.val.length = _
    rw [hBodyBytes, UdpQueue.octetsOf, List.length_take, List.length_drop]
    have : m.offset.val + m.len.val ≤ pay.val.length := hDataFits
    omega
  have hOutSize : out.len = len :=
    UScalar.eq_of_val_eq (by rw [Slice.len_val]; exact hOutRoom.trans hLenVal.symm)
  obtain ⟨q, hPop, _⟩ := UdpQueue.pop_view
    mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
    mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst hView
  have hPopFront : Queue.pop_front
      mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst
      row.tx = ok q := by
    rw [UdpQueue.pop_front_eq_pop _ _ _ _ row.tx hNonempty, hPop]
  obtain ⟨encoded, hWire⟩ := begin_copy_seal_rfc (.V4 src dst)
    (emittedUdpIpv4Addrs src dst) ⟨rfl, rfl⟩ srcPort m.port len body out
    (by rw [hLenVal, hBodyLen]) (by rw [hOutRoom, hLenVal]) (by rw [hLenVal]; exact hLenBound)
  obtain ⟨turn', hTurnAdd, _⟩ := Library.ok_of_spec (Usize.add_spec (x := slot) (y := 1#usize) hSlotLtMax)
  have hWireLenEq : encoded.out2.length = 8 + m.len.val := by
    change encoded.out2.val.length = _
    rw [← octs_length encoded.out2.val, hWire.octets, Udp.layout_eq, List.length_append,
      Udp.length_headerBytes, octs_length]
    change 8 + body.length = 8 + m.len.val
    rw [hBodyLen]
  have hWireDrop : encoded.out2.val.drop 8 = UdpQueue.octetsOf pay.val m := by
    apply octs_inj
    rw [List.map_drop, hWire.octets, Udp.layout_eq]
    change List.drop Udp.headerLen _ = _
    rw [List.drop_left' (Udp.length_headerBytes _), hBodyBytes]
  have hEnc : Udp.Encodes { addrs := emittedUdpIpv4Addrs src dst }
      ⟨srcPort.val, m.port.val, octs (UdpQueue.octetsOf pay.val m)⟩ (octs encoded.out2.val) := by
    rw [← hBodyBytes]; exact hWire.encodes
  let u' : Udp UM U P Rows Addr :=
    { u with rows := rowBack (some { row with tx := q }), chosen := core.num.Usize.MAX, turn := turn' }
  have hEmit : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit mem
      { u with chosen := slot } now out = ok (u', encoded.out2) := by
    unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
    simp [u', lift, hBoots, hRowMut, hFront, hAdd, hOutSize, hHeld, hRes, hFrontData,
      hRemote, hWire.begin_ok, hWire.tail_ok, hWire.copy_ok, hWire.seal_ok, hPopFront, hTurnAdd]
  exact ⟨len, u', encoded.out2, hLenVal, hPrep, hEmit, hWireLenEq, hWireDrop, hEnc⟩

/-- General native `Udp.prepare` and `Udp.emit` correspondence for an
already-enqueued IPv4 family-zero placeholder (`m.local = 0.0.0.0`) after
`sync_sockets_slow` installs nonzero `u.source4`, fitting `u.size4_max`, and
`SourceCheck.Held`. Explicitly distinguishes:
1. original queue metadata (`m.local = V4 [0;4]`, `SourceCheck.Held`),
2. the nonzero source address selected by native `Udp.prepare`
   (`resolvedAddr = V4 (U32.to_be_bytes u.source4) ≠ m.local`), and
3. the emitted datagram's pseudo-header address, ports, length, and exact
   payload bytes (`wire.val.drop 8 = UdpQueue.octetsOf pay.val m`). -/
theorem builder_ipv4_wildcard_placeholder_prepare_emit
    {mem : memory.Memory UM U P Rows Addr}
    (hRows : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {u : Udp UM U P Rows Addr} {slot : Usize} {row : Socket U P}
    {m : Meta} {ms : List Meta} {met : Slice Meta} {pay out : Slice U8}
    {srcPort : U16} {tos : U8} {hop : Option U8} {df : fictionet_interface_datagrams.DfMode}
    {dst : Array U8 4#usize} {now : U64}
    (hNoErr : u.send_error = none)
    (hIdle : u.deferred_at = core.num.U64.MAX)
    (hNext : Udp.next_sender mem u = ok (some slot))
    (hRow : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row u.rows slot = ok (some row))
    (hView : UdpQueue.View mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst row.tx (m :: ms) met pay)
    (hSlotLtMax : slot.val + 1 ≤ Usize.max)
    (hHeld : m.entry = .Outbound srcPort .Held tos hop df)
    (hPlaceholder : m.local = .V4 (Array.repeat 4#usize 0#u8))
    (hRemote : m.remote = .V4 dst)
    (hSrcNz : u.source4 ≠ 0#u32)
    (hFits : fits m.len LENGTH4_MAX u.size4_max = ok true)
    (hLenBound : 8 + m.len.val ≤ Udp.maxLength)
    (hOutRoom : out.length = 8 + m.len.val) :
    let resolvedOctets := core.num.U32.to_be_bytes u.source4
    let resolvedAddr : addresses.Address := .V4 resolvedOctets
    resolvedAddr ≠ m.local ∧
    ∃ (len : Usize) (u' : Udp UM U P Rows Addr) (wire : Slice U8),
      len.val = 8 + m.len.val ∧
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem u now =
        ok (some
          { len := len
            least := 0#usize
            requested :=
              { source := resolvedAddr
                destination := .V4 dst
                protocol := PROTOCOL
                tos := tos
                hop_limit := hop
                df_mode := df
                options := ()
                payload := UScalar.cast .U32 len
                receiver_limit := none
                initializing := false } },
          { u with chosen := slot }) ∧
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit mem
        { u with chosen := slot } now out = ok (u', wire) ∧
      wire.length = 8 + m.len.val ∧
      wire.val.drop 8 = UdpQueue.octetsOf pay.val m ∧
      Udp.Encodes { addrs := emittedUdpIpv4Addrs resolvedOctets dst }
        ⟨srcPort.val, m.port.val, octs (UdpQueue.octetsOf pay.val m)⟩ (octs wire.val) := by
  intro resolvedOctets resolvedAddr
  have hZeroFrom : core.num.U32.from_be_bytes (Array.repeat 4#usize 0#u8) = 0#u32 := by
    apply UScalar.eq_of_val_eq; rw [CodecMeaning.u32_from_be_bytes]; decide
  have hNeLocal : resolvedAddr ≠ m.local := by
    intro hEq
    rw [hPlaceholder] at hEq
    have hArr := addresses.Address.V4.inj hEq
    have hBack := congrArg core.num.U32.from_be_bytes hArr
    rw [from_to_u32, hZeroFrom] at hBack
    exact hSrcNz hBack
  have hRes : resolved m.local u.source4 u.source6 = ok resolvedAddr := by
    rw [hPlaceholder]
    simp [resolved, hZeroFrom, addresses.Address.v4, lift, resolvedAddr, resolvedOctets]
  exact ⟨hNeLocal, builder_ipv4_prepare_emit hRows hNoErr hIdle hNext hRow hView hSlotLtMax hHeld hRes
    hRemote hFits hLenBound hOutRoom⟩

end PrePollUdpSendObstructionsAndPlaceholder

#print axioms builder_pre_poll_udp_call_send_always_does_not_fit
#print axioms builder_wildcard_placeholder_refutes_checkedSource
#print axioms builder_ipv4_prepare_emit
#print axioms builder_ipv4_wildcard_placeholder_prepare_emit

end StackGlue.Poll
