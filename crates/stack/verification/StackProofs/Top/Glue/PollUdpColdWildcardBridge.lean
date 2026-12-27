import StackProofs.Top.Glue.PollBuilderPrePollUdpPlaceholder
import StackProofs.Top.Glue.PollUdpRetainedMixedProvenance

/-! # Cold UDP wildcard source selection

The socket facade queues a family-zero placeholder. Cold synchronization
changes its check from `Unchecked` to `Held` while preserving the zero
address. Native prepare chooses the configured source for that occurrence. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_udp
open Machines.Storage
open UdpLayerTop UdpLayerSim UdpLayerRfc
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

/-- A queued zero-source wildcard has no fixed accepted-source provenance
either before source check or after its check becomes `Held`. -/
theorem zero_wildcard_not_retained_accepted
    {c : Cfg} {ports boots : List Udp.Host.ReceivePort}
    {m : Meta} {ps : Udp.Host.PendingSend}
    {srcPort : U16} {check : SourceCheck} {tos : U8} {hop : Option U8}
    {df : fictionet_interface_datagrams.DfMode}
    (zero : (toAddress m.local).zero = true)
    (entryTag : m.entry = .Outbound srcPort check tos hop df)
    (phase : check = .Unchecked ∨ check = .Held) :
    ¬ RetainedAcceptedEntry c ports boots m ps := by
  intro accepted
  rcases accepted.origin with ⟨o, entry | entry, _, _, _⟩ | ⟨_, _, _, nonzero, _, _⟩
  · have sameCheck := (Entry.Outbound.inj (entryTag.symm.trans entry)).2.1
    rcases phase with rfl | rfl <;> cases sameCheck
  · have sameCheck := (Entry.Outbound.inj (entryTag.symm.trans entry)).2.1
    rcases phase with rfl | rfl <;> cases sameCheck
  · rw [zero] at nonzero; cases nonzero

/-- On the selected IPv4 queue head, native prepare resolves the original
zero-source metadata to the actual configured source. Native emit keeps that
source in the pseudo-header and emits the very same queued payload. -/
theorem held_ipv4_wildcard_prepare_emit_readback
    {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr}
    (rows : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {u : Udp UM U P Rows Addr} {slot : Usize} {row : Socket U P}
    {m : Meta} {tail : List Meta} {met : Slice Meta} {pay out : Slice U8}
    {srcPort : U16} {tos : U8} {hop : Option U8} {df : fictionet_interface_datagrams.DfMode}
    {dst : Array U8 4#usize} {now : U64}
    (noErr : u.send_error = none)
    (idle : u.deferred_at = core.num.U64.MAX)
    (selected : Udp.next_sender mem u = ok (some slot))
    (atSlot : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row u.rows slot = ok (some row))
    (view : UdpQueue.View mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst row.tx (m :: tail) met pay)
    (slotFits : slot.val + 1 ≤ Usize.max)
    (held : m.entry = .Outbound srcPort .Held tos hop df)
    (placeholder : m.local = .V4 (Array.repeat 4#usize 0#u8))
    (remote : m.remote = .V4 dst)
    (sourceNonzero : u.source4 ≠ 0#u32)
    (fitsQueue : fits m.len LENGTH4_MAX u.size4_max = ok true)
    (lengthBound : 8 + m.len.val ≤ Udp.maxLength)
    (outRoom : out.length = 8 + m.len.val) :
    let sourceOctets := core.num.U32.to_be_bytes u.source4
    let source : addresses.Address := .V4 sourceOctets
    (∀ c ports boots ps, ¬ RetainedAcceptedEntry c ports boots m ps) ∧
    resolved m.local u.source4 u.source6 = ok source ∧ source ≠ m.local ∧
    ∃ (len : Usize) (u' : Udp UM U P Rows Addr) (wire : Slice U8),
      len.val = 8 + m.len.val ∧
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem u now =
        ok (some
          { len := len, least := 0#usize
            requested :=
              { source := source, destination := .V4 dst, protocol := PROTOCOL
                tos := tos, hop_limit := hop, df_mode := df, options := ()
                payload := UScalar.cast .U32 len, receiver_limit := none, initializing := false } },
          { u with chosen := slot }) ∧
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit mem
        { u with chosen := slot } now out = ok (u', wire) ∧
      wire.length = 8 + m.len.val ∧
      wire.val.drop 8 = UdpQueue.octetsOf pay.val m ∧
      Udp.Encodes { addrs := emittedUdpIpv4Addrs sourceOctets dst }
        ⟨srcPort.val, m.port.val, octs (UdpQueue.octetsOf pay.val m)⟩ (octs wire.val) := by
  intro sourceOctets source
  have zero : (toAddress m.local).zero = true := by
    rw [placeholder]; rfl
  have resolution : resolved m.local u.source4 u.source6 = ok source := by
    have nativeZero : core.num.U32.from_be_bytes (Array.repeat 4#usize 0#u8) = 0#u32 := by
      apply UScalar.eq_of_val_eq
      rw [CodecMeaning.u32_from_be_bytes]
      decide
    rw [placeholder]
    simp [resolved, nativeZero, addresses.Address.v4, lift, source, sourceOctets]
  exact ⟨fun _ _ _ _ => zero_wildcard_not_retained_accepted zero held (Or.inr rfl), resolution,
    builder_ipv4_wildcard_placeholder_prepare_emit rows noErr idle selected atSlot view slotFits
      held placeholder remote sourceNonzero fitsQueue lengthBound outRoom⟩

#print axioms zero_wildcard_not_retained_accepted
#print axioms held_ipv4_wildcard_prepare_emit_readback

end StackGlue.Poll
