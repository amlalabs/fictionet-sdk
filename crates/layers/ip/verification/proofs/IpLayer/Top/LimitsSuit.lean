import IpLayer.Effect.Constants
import IpLayer.Lemmas.LimitsValid
import IpLayer.Lemmas.Reassemble.AllMarkedLoop
import IpLayer.Top.Layout

/-! # `memory::limits_valid`: which data rooms IP accepts

IP accepts four reassembly slots at an MTU exactly when a slot holds the datagrams a host must reassemble (RFC 1122
3.3.2, RFC 8200 section 5) and there is a place for an owed message, and no more of them than half of what a `usize`
counts. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerLimitsValid

/-- The data room of a reassembly slot suits an MTU. -/
structure RoomSuits (data mtu : Nat) : Prop where
  longest : mtu ≤ 65535
  reassembled : max mtu 576 ≤ data + 20
  reassembled6 : 1280 ≤ mtu → 1460 ≤ data

/-- Limits that IP accepts have places for more messages than reassemblies. -/
theorem messages_past_slots {limits : memory.Limits} {mtu : Usize} (valid : memory.limits_valid limits mtu = ok true) :
    limits.slots.val < limits.messages.val := by
  obtain ⟨_, _, _, accepted⟩ := limits_valid_true.mp valid
  exact accepted.messagesPast

/-- IP's check of such limits answers, and accepts exactly a data room that suits the MTU and such places. -/
theorem limits_valid_iff_suits {limits : memory.Limits} (mtu : Usize) (slotsEq : limits.slots = 4#usize)
    (whole : limits.data_max.val % 8 = 0) (small : limits.data_max.val ≤ 65536) :
    ∃ valid, memory.limits_valid limits mtu = ok valid ∧
      (valid = true ↔ (4 < limits.messages.val ∧ limits.messages.val ≤ Usize.max / 2) ∧
        RoomSuits limits.data_max.val mtu.val) := by
  have header := IpEffect.v4_HEADER_eq
  have longest := IpEffect.LENGTH_MAX_eq
  have large := IpLayerReassemble.usize_max_ge
  obtain ⟨layout, layoutCall, laid⟩ := IpLayerTop.layout_answers limits
  have back : layout.data_max = limits.data_max := UScalar.eq_of_val_eq (by rw [laid.data_max]; omega)
  have room : layout.data_max.val + 20 ≤ Usize.max := by rw [back]; omega
  rw [← back]
  obtain ⟨valid, run⟩ := limits_valid_returns mtu layoutCall room
  refine ⟨valid, run, ?_⟩
  obtain ⟨half, halfCall, halfVal⟩ := Library.ok_of_spec
    (Usize.div_spec (x := core.num.Usize.MAX) (y := 2#usize) (by decide))
  replace halfVal : half.val = Usize.max / 2 := by rw [halfVal]; simp [core.num.Usize.MAX]
  constructor
  · rintro rfl
    obtain ⟨_, layout', all, ok⟩ := limits_valid_true.mp run
    obtain rfl := Result.ok_injective (layoutCall.symm.trans ok.layoutCall)
    obtain ⟨sum, sumCall, sumVal⟩ := Library.ok_of_spec (Usize.add_spec (x := layout.data_max) (y := 20#usize) room)
    obtain rfl := Result.ok_injective (sumCall.symm.trans (header ▸ ok.dataPlusHdrCall))
    replace sumVal : sum.val = layout.data_max.val + 20 := sumVal
    obtain rfl := Result.ok_injective (halfCall.symm.trans ok.halfUsizeCall)
    have most : limits.messages.val ≤ half.val := ok.messagesBound
    have one : limits.slots.val < limits.messages.val := ok.messagesPast
    rw [slotsEq] at one
    refine ⟨⟨one, by omega⟩, by have := ok.mtuHi; rwa [longest] at this, sumVal ▸ ok.dataFits, fun six => ?_⟩
    have := ok.data6Fits
    rw [IpLayerReassembles.data6Of, ite_eq_right (by omega)] at this
    exact this
  · rintro ⟨⟨one, few⟩, suit⟩
    obtain ⟨sum, sumCall, sumVal⟩ := Library.ok_of_spec (Usize.add_spec (x := layout.data_max) (y := 20#usize) room)
    replace sumVal : sum.val = layout.data_max.val + 20 := sumVal
    obtain ⟨least, leastCall, leastVal⟩ := IpLayerReassembles.emtu_r_val mtu
    obtain ⟨sixth, sixthCall, sixthVal⟩ := IpLayerReassembles.data6_val mtu
    have six : IpLayerReassembles.data6Of mtu.val ≤ layout.data_max.val := by
      unfold IpLayerReassembles.data6Of
      split
      · exact Nat.zero_le _
      · exact suit.reassembled6 (by omega)
    have sumCall' : layout.data_max + v4.HEADER = ok sum := by rw [header]; exact sumCall
    have reassembled : memory.reassembles limits mtu = ok true := by
      rw [IpLayerReassembles.reassembles_of_layout layoutCall sumCall' leastCall sixthCall, slotsEq]
      have a : least ≤ sum := by change least.val ≤ sum.val; rw [leastVal, sumVal]; exact suit.reassembled
      have b : sixth ≤ layout.data_max := by change sixth.val ≤ layout.data_max.val; rw [sixthVal]; exact six
      simp [a, b]
    exact Result.ok_injective (run.symm.trans (limits_valid_true.mpr ⟨half, layout, sum,
      { mtuHi := by rw [longest]; exact suit.longest
        halfUsizeCall := halfCall
        messagesPast := by rw [slotsEq]; exact one
        messagesBound := by change limits.messages.val ≤ half.val; omega
        reassemblesCall := reassembled
        layoutCall
        dataPlusHdrCall := sumCall'
        slotsPos := by rw [slotsEq]; decide
        dataFits := by rw [sumVal]; exact suit.reassembled
        data6Fits := six }⟩))

end IpLayerLimitsValid
