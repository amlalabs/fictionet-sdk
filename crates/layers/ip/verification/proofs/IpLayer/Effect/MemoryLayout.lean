import FictionetLayerIp
import CodecMeaning
import CoreProofs.Effect.Sizes.SatMulUsize
import IpLayer.Top.ReplyBytes

/-! # `memory::layout`, the one place proofs read it

`layout` sizes the arenas a layer's limits ask for. The reassembly data room
is the configured one, at most `reasm::DATA_MAX` (`cappedDataMax`), rounded
down to a multiple of 8; the reassembly arena holds `reasm::slot_bytes`
octets for each slot and for one packet that stays inside the host. How much the ICMP
byte arena holds is in `Top/ReplyBytes.lean`. The address, route, slot and message counts pass
through. A product that does not fit is `usize::MAX`.

`layout_effect` states a run as `LayoutRun`, with the values it computes on
the way in `LayoutWitness`. It is the only proof that unfolds
`memory.layout`. The data room's cap is read through `reasm_DATA_MAX_eq`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpEffect

/-- `reasm::DATA_MAX`, the largest reassembly data room, is 65,536 octets. -/
theorem reasm_DATA_MAX_eq : reasm.DATA_MAX = 65536#usize := by unfold reasm.DATA_MAX; rfl

/-- The reassembly data room `layout` starts from: the configured one, at most `reasm::DATA_MAX`. -/
def cappedDataMax (limits : memory.Limits) : Usize :=
  if limits.data_max > reasm.DATA_MAX then reasm.DATA_MAX else limits.data_max

/-- The capped data room is at most 65,536 octets. -/
theorem cappedDataMax_le (limits : memory.Limits) : (cappedDataMax limits).val ≤ 65536 := by
  unfold cappedDataMax
  by_cases hgt : limits.data_max > reasm.DATA_MAX
  · rw [ite_eq_left hgt, reasm_DATA_MAX_eq]; decide
  · rw [ite_eq_right hgt]
    have : limits.data_max.val ≤ reasm.DATA_MAX.val := by scalar_tac
    rw [reasm_DATA_MAX_eq] at this; exact this

/-- Values `memory::layout` computes on the way. -/
structure LayoutWitness where
  /-- The capped data room divided by 8. -/
  eighths : Usize
  /-- The octets of one reassembly slot. -/
  slotBytes : Usize
  /-- The octets of the longest Time Exceeded. -/
  errorBytes : Usize

/-- Pure effect relation of `memory::layout`. -/
structure LayoutRun (limits : memory.Limits) (out : memory.Layout) (w : LayoutWitness) : Prop where
  eighthsCall : cappedDataMax limits / 8#usize = ok w.eighths
  dataMaxCall : w.eighths * 8#usize = ok out.data_max
  slotBytesCall : reasm.slot_bytes out.data_max = ok w.slotBytes
  reassemblyBytesEq : out.reassembly_bytes =
    CoreEffect.satMul (core.num.Usize.saturating_add limits.slots 1#usize) w.slotBytes
  errorBytesCall : memory.error_bytes out.data_max = ok w.errorBytes
  keptBytesEq : out.kept_bytes = CoreEffect.satMul limits.slots w.errorBytes
  messagesBytesCall : memory.messages_bytes out.data_max limits.slots limits.messages = ok out.messages_bytes
  firstMessagesBytesCall : memory.first_messages_bytes out.data_max limits.slots = ok out.first_messages_bytes
  addresses4Eq : out.addresses4 = limits.addresses4
  addresses6Eq : out.addresses6 = limits.addresses6
  routes4Eq : out.routes4 = limits.routes4
  routes6Eq : out.routes6 = limits.routes6
  slotsEq : out.slots = limits.slots
  messagesEq : out.messages = limits.messages
  pathMtuEntriesEq : out.path_mtu_entries = limits.path_mtu_entries

private theorem capped_ok (limits : memory.Limits) :
    (if limits.data_max > reasm.DATA_MAX then ok reasm.DATA_MAX else ok limits.data_max) =
      (ok (cappedDataMax limits) : Result Usize) := by
  unfold cappedDataMax
  split_ifs <;> rfl

theorem layout_to_run (limits : memory.Limits) (out : memory.Layout)
    (h : memory.layout limits = ok out) : ∃ w, LayoutRun limits out w := by
  unfold memory.layout at h
  rw [capped_ok, Std.bind_ok] at h
  obtain ⟨eighths, heighths, h⟩ := CodecMeaning.bind_eq_ok h
  obtain ⟨dataMax, hdataMax, h⟩ := CodecMeaning.bind_eq_ok h
  rw [lift, Std.bind_ok] at h
  obtain ⟨slotBytes, hslotBytes, h⟩ := CodecMeaning.bind_eq_ok h
  rw [CoreEffect.sat_mul_usize_eq, Std.bind_ok] at h
  obtain ⟨errorBytes, herrorBytes, h⟩ := CodecMeaning.bind_eq_ok h
  rw [CoreEffect.sat_mul_usize_eq, Std.bind_ok] at h
  obtain ⟨messagesBytes, hmessagesBytes, h⟩ := CodecMeaning.bind_eq_ok h
  obtain ⟨firstBytes, hfirstBytes, h⟩ := CodecMeaning.bind_eq_ok h
  obtain rfl := Result.ok_injective h
  exact ⟨{ eighths, slotBytes, errorBytes },
    { eighthsCall := heighths
      dataMaxCall := hdataMax
      slotBytesCall := hslotBytes
      reassemblyBytesEq := rfl
      errorBytesCall := herrorBytes
      keptBytesEq := rfl
      messagesBytesCall := hmessagesBytes
      firstMessagesBytesCall := hfirstBytes
      addresses4Eq := rfl
      addresses6Eq := rfl
      routes4Eq := rfl
      routes6Eq := rfl
      slotsEq := rfl
      messagesEq := rfl
      pathMtuEntriesEq := rfl }⟩

theorem layout_of_run (limits : memory.Limits) (out : memory.Layout) {w : LayoutWitness}
    (r : LayoutRun limits out w) : memory.layout limits = ok out := by
  unfold memory.layout
  rw [capped_ok, Std.bind_ok, r.eighthsCall, Std.bind_ok, r.dataMaxCall, Std.bind_ok,
    lift, Std.bind_ok, r.slotBytesCall, Std.bind_ok, CoreEffect.sat_mul_usize_eq, Std.bind_ok, r.errorBytesCall, Std.bind_ok,
    CoreEffect.sat_mul_usize_eq, Std.bind_ok, r.messagesBytesCall, Std.bind_ok, r.firstMessagesBytesCall, Std.bind_ok]
  cases out
  have h1 := r.addresses4Eq; have h2 := r.addresses6Eq; have h3 := r.routes4Eq
  have h4 := r.routes6Eq; have h5 := r.slotsEq; have h6 := r.messagesEq
  have h7 := r.reassemblyBytesEq; have h8 := r.keptBytesEq
  have pathMtuEntries := r.pathMtuEntriesEq
  dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 pathMtuEntries
  subst h1 h2 h3 h4 h5 h6 h7 h8 pathMtuEntries
  rfl

/-- The places for `slots` slots and for one packet that stays inside the host. -/
theorem places_val (slots : Usize) :
    (core.num.Usize.saturating_add slots 1#usize).val = min (slots.val + 1) Usize.max := by
  rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq, Nat.min_comm]; rfl

/-- Characterization of `memory::layout` in terms of `LayoutRun`. -/
theorem layout_effect (limits : memory.Limits) (out : memory.Layout) :
    memory.layout limits = ok out ↔ ∃ w, LayoutRun limits out w :=
  ⟨layout_to_run limits out, fun ⟨_, r⟩ => layout_of_run limits out r⟩

/-- The data room of a layout is the capped one rounded down to a multiple of 8. -/
theorem LayoutRun.data_max_val {limits : memory.Limits} {out : memory.Layout} {w : LayoutWitness}
    (r : LayoutRun limits out w) : out.data_max.val = (cappedDataMax limits).val / 8 * 8 := by
  have hcap := cappedDataMax_le limits
  have hq := Usize.div_spec (x := cappedDataMax limits) (y := 8#usize) (by decide)
  rw [r.eighthsCall, WP.spec_ok] at hq
  have h8 : (8#usize : Usize).val = 8 := rfl
  rw [h8] at hq
  have hm := Usize.mul_spec (x := w.eighths) (y := 8#usize) (by rw [h8, hq]; scalar_tac)
  rw [r.dataMaxCall, WP.spec_ok, h8] at hm
  rw [hm, hq]

/-- The data room of a layout is at most 65,536 octets. -/
theorem LayoutRun.data_max_le {limits : memory.Limits} {out : memory.Layout} {w : LayoutWitness}
    (r : LayoutRun limits out w) : out.data_max.val ≤ 65536 := by
  have hcap := cappedDataMax_le limits
  rw [r.data_max_val]; omega

/-- The data room of a layout is a multiple of 8. -/
theorem LayoutRun.data_max_aligned {limits : memory.Limits} {out : memory.Layout}
    {w : LayoutWitness} (r : LayoutRun limits out w) : out.data_max.val % 8 = 0 := by
  rw [r.data_max_val]; omega

end IpEffect
