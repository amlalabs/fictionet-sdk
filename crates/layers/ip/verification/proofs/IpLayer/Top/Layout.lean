import IpLayer.Effect.New
import IpLayer.Lemmas.LayoutFits
import IpLayer.Top.ReplyBytes

/-! # What limits need, and what a layer made with them holds

`memory::layout` answers for every `limits`, and `LayoutOf` says what
(`layout_answers`, `layout_of`). An arena's octets that do not fit a `usize` are
`usize::MAX`.

`Ip::new` makes no layer with such limits: the arenas of a layer it makes hold
the octets of every slot, as a number without a bound, and those the messages need
from the start (`ip_new_arenas_hold`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerReassemble
open IpLayerQueue (errorLong)

set_option autoImplicit false

namespace IpLayerTop

/-- The layout of `limits`. The data of a slot is a whole number of eight-octet blocks
(RFC 791 section 3.2), and at most 65,536 octets. A slot takes 128 octets for a header, its
data, and one octet for each block. The reassembly arena has room for each slot and for one
packet that stays inside the host. The longest message has the data of a slot and an IPv6 header: the
longest Echo Reply has all the data of the longest datagram put back together (RFC 4443 section 4.2).
All messages but one for each slot may be that long. The others are Time Exceeded (`errorLong`). Memory
that grows starts with the octets of these and of four IPv4 errors. -/
structure LayoutOf (limits : memory.Limits) (layout : memory.Layout) : Prop where
  addresses4 : layout.addresses4 = limits.addresses4
  addresses6 : layout.addresses6 = limits.addresses6
  routes4 : layout.routes4 = limits.routes4
  routes6 : layout.routes6 = limits.routes6
  path_mtu_entries : layout.path_mtu_entries = limits.path_mtu_entries
  slots : layout.slots = limits.slots
  data_max : layout.data_max.val = min limits.data_max.val 65536 / 8 * 8
  reassembly_bytes : layout.reassembly_bytes.val =
    min ((limits.slots.val + 1) * (128 + layout.data_max.val + (layout.data_max.val + 7) / 8)) Usize.max
  messages : layout.messages = limits.messages
  kept_bytes : layout.kept_bytes.val = min (limits.slots.val * errorLong (layout.data_max.val + 40)) Usize.max
  messages_bytes : layout.messages_bytes.val = min ((limits.messages.val - limits.slots.val) * (layout.data_max.val + 40) +
    limits.slots.val * errorLong (layout.data_max.val + 40)) Usize.max
  first_messages_bytes : layout.first_messages_bytes.val =
    min (limits.slots.val * errorLong (layout.data_max.val + 40) + 4 * 576) Usize.max

/-- A count cut to `top` before it is multiplied gives the same product cut to `top`. -/
private theorem min_mul_min {count size top : Nat} (some_ : 0 < size) :
    min (min count top * size) top = min (count * size) top := by
  rcases Nat.le_total count top with fits | over
  · rw [Nat.min_eq_left fits]
  · rw [Nat.min_eq_right over, Nat.min_eq_right (Nat.le_mul_of_pos_right top some_),
      Nat.min_eq_right (over.trans (Nat.le_mul_of_pos_right count some_))]

theorem layout_of {limits : memory.Limits} {layout : memory.Layout}
    (laid : memory.layout limits = ok layout) : LayoutOf limits layout := by
  obtain ⟨w, run⟩ := IpEffect.layout_to_run limits layout laid
  obtain ⟨slotBytes, slotBytesCall, slotBytesVal⟩ := slot_bytes_spec layout.data_max run.data_max_le
  obtain ⟨_, errorCall, error⟩ := IpEffect.error_bytes_val layout.data_max
  obtain ⟨_, allCall, all⟩ := IpEffect.messages_bytes_val layout.data_max limits.slots limits.messages
  obtain ⟨_, firstCall, first⟩ := IpEffect.first_messages_bytes_val layout.data_max limits.slots
  rw [run.slotBytesCall, Result.ok.injEq] at slotBytesCall
  have capped : (IpEffect.cappedDataMax limits).val = min limits.data_max.val 65536 := by
    unfold IpEffect.cappedDataMax
    rw [IpEffect.reasm_DATA_MAX_eq]
    split_ifs <;> scalar_tac
  exact
    { addresses4 := run.addresses4Eq
      addresses6 := run.addresses6Eq
      routes4 := run.routes4Eq
      routes6 := run.routes6Eq
      path_mtu_entries := run.pathMtuEntriesEq
      slots := run.slotsEq
      data_max := by rw [run.data_max_val, capped]
      reassembly_bytes := by
        rw [run.reassemblyBytesEq, CoreEffect.satMul_val, slotBytesCall, slotBytesVal, IpEffect.places_val]
        exact min_mul_min (by unfold slotBytesNat; omega)
      messages := run.messagesEq
      kept_bytes := by rw [run.keptBytesEq, CoreEffect.satMul_val, Library.ok_inj (run.errorBytesCall.symm.trans errorCall), error]
      messages_bytes := by rw [Library.ok_inj (run.messagesBytesCall.symm.trans allCall), all]
      first_messages_bytes := by rw [Library.ok_inj (run.firstMessagesBytesCall.symm.trans firstCall), first] }

/-- `memory::layout` answers for every `limits`: no size in it overflows. -/
theorem layout_answers (limits : memory.Limits) :
    ∃ layout, memory.layout limits = ok layout ∧ LayoutOf limits layout := by
  have capped := IpEffect.cappedDataMax_le limits
  obtain ⟨eighths, eighthsCall, value⟩ := IpLayerWire.ok_of_spec
    (Usize.div_spec (x := IpEffect.cappedDataMax limits) (y := 8#usize) (by decide))
  have eighthsVal : eighths.val = (IpEffect.cappedDataMax limits).val / 8 := value
  have eight : (8#usize : Usize).val = 8 := rfl
  obtain ⟨dataMax, dataMaxCall, dataMaxVal⟩ := usize_mul_ok eighths 8#usize (by scalar_tac)
  obtain ⟨slotBytes, slotBytesCall, -⟩ := slot_bytes_spec dataMax
    (by rw [dataMaxVal, eight, eighthsVal]; omega)
  obtain ⟨errorBytes, errorBytesCall, -⟩ := IpEffect.error_bytes_val dataMax
  obtain ⟨all, messagesBytesCall, -⟩ := IpEffect.messages_bytes_val dataMax limits.slots limits.messages
  obtain ⟨first, firstMessagesBytesCall, -⟩ := IpEffect.first_messages_bytes_val dataMax limits.slots
  let layout : memory.Layout :=
    { addresses4 := limits.addresses4, addresses6 := limits.addresses6
      routes4 := limits.routes4, routes6 := limits.routes6
      path_mtu_entries := limits.path_mtu_entries
      slots := limits.slots, data_max := dataMax
      reassembly_bytes := CoreEffect.satMul (core.num.Usize.saturating_add limits.slots 1#usize) slotBytes
      messages := limits.messages, kept_bytes := CoreEffect.satMul limits.slots errorBytes
      messages_bytes := all, first_messages_bytes := first }
  have laid : memory.layout limits = ok layout :=
    IpEffect.layout_of_run limits layout (w := { eighths, slotBytes, errorBytes })
      { eighthsCall, dataMaxCall, slotBytesCall, errorBytesCall, messagesBytesCall, firstMessagesBytesCall
        reassemblyBytesEq := rfl, keptBytesEq := rfl
        addresses4Eq := rfl, addresses6Eq := rfl, routes4Eq := rfl, routes6Eq := rfl
        slotsEq := rfl, messagesEq := rfl, pathMtuEntriesEq := rfl }
  exact ⟨layout, laid, layout_of laid⟩

/-- The arenas of a layer `Ip::new` makes hold all the octets its limits need. -/
theorem ip_new_arenas_hold {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {config : Config}
    {limits : memory.Limits} {arenas : memory.Arenas M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {layout : memory.Layout} {re mb : Slice U8}
    (made : Ip.new mem config limits arenas = ok (some ip))
    (laid : memory.layout limits = ok layout)
    (reassembly : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref arenas.reassembly = ok re)
    (messageBytes :
      mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref arenas.message_bytes = ok mb) :
    (limits.slots.val + 1) * (128 + layout.data_max.val + (layout.data_max.val + 7) / 8) ≤ re.length ∧
      layout.messages_bytes.val ≠ Usize.max ∧
      (mem.MESSAGE_BYTES_GROW = ok true ∧ layout.first_messages_bytes.val ≤ mb.length ∨
        layout.messages_bytes.val ≤ mb.length) := by
  cases IpEffect.ip_new_to_run mem config limits arenas (some ip) made with
  | created _ layoutCall fit _ _ _ _ _ _ _ _ _ =>
    obtain rfl := Result.ok_injective (layoutCall.symm.trans laid)
    exact IpLayerLayoutFits.layout_fits laid fit reassembly messageBytes

end IpLayerTop
