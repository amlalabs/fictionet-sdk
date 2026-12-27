import IpLayer.Effect.Constants
import IpLayer.Lemmas.LimitsValid
import IpLayer.Lemmas.Reassemble.AllMarkedLoop
import IpLayer.Top.Layout

/-! # `memory::Limits::new`: which message and data rooms IP accepts

`Limits::new message data` keeps the default counts and takes the octets of
one ICMP message and of one reassembly slot from its caller. IP accepts them
at an MTU exactly when a message holds a datagram of the MTU, a message is no
longer than a datagram may be (RFC 791 3.1), and a slot holds the datagrams a
host must reassemble (RFC 1122 3.3.2, RFC 8200 section 5). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerLimitsValid

/-- The message and data rooms IP accepts at an MTU. -/
structure RoomsSuit (message data mtu : Nat) : Prop where
  holds : mtu ≤ message
  message : message ≤ 65535
  reassembled : max mtu 576 ≤ data + 20
  reassembled6 : 1280 ≤ mtu → 1460 ≤ data

/-- `Limits::new` and IP's check of what it made answer, and IP accepts exactly the rooms that suit the MTU. -/
theorem limits_new_valid {message data : Usize} (mtu : Usize)
    (whole : data.val % 8 = 0) (few : data.val ≤ 65472) :
    ∃ limits valid, memory.Limits.new message data = ok limits ∧ memory.limits_valid limits mtu = ok valid ∧
      (valid = true ↔ RoomsSuit message.val data.val mtu.val) := by
  have header := IpEffect.v4_HEADER_eq
  have longest := IpEffect.LENGTH_MAX_eq
  have large := IpLayerReassemble.usize_max_ge
  obtain ⟨limits, made, slotsEq, messagesEq, dataEq, messageEq⟩ : ∃ limits,
      memory.Limits.new message data = ok limits ∧ limits.slots = 4#usize ∧ limits.messages = 4#usize ∧
        limits.data_max = data ∧ limits.message_bytes = message :=
    ⟨_, rfl, IpEffect.reasm_SLOTS_eq, IpEffect.icmp_QUEUE_eq, rfl, rfl⟩
  obtain ⟨layout, layoutCall, laid⟩ := IpLayerTop.layout_answers limits
  have back : layout.data_max = data := UScalar.eq_of_val_eq (by rw [laid.data_max, dataEq]; omega)
  subst back
  have small : layout.data_max.val + 20 ≤ Usize.max := by omega
  obtain ⟨valid, run⟩ := limits_valid_returns mtu layoutCall small
  refine ⟨limits, valid, made, run, ?_⟩
  constructor
  · rintro rfl
    obtain ⟨half, layout', all, ok⟩ := limits_valid_true.mp run
    obtain rfl := Result.ok_injective (layoutCall.symm.trans ok.layoutCall)
    obtain ⟨sum, sumCall, sumVal⟩ := Library.ok_of_spec (Usize.add_spec (x := layout.data_max) (y := 20#usize) small)
    obtain rfl := Result.ok_injective (sumCall.symm.trans (header ▸ ok.dataPlusHdrCall))
    replace sumVal : sum.val = layout.data_max.val + 20 := sumVal
    have holds : mtu.val ≤ message.val := messageEq ▸ ok.msgBytesLo
    have short : message.val ≤ 65535 := by have := ok.msgBytesHi; rw [messageEq, longest] at this; exact this
    refine ⟨holds, short, sumVal ▸ ok.dataFits, fun six => ?_⟩
    have := ok.data6Fits
    rw [IpLayerReassembles.data6Of, ite_eq_right (by omega)] at this
    exact this
  · intro suit
    obtain ⟨half, halfCall, halfVal⟩ := Library.ok_of_spec
      (Usize.div_spec (x := core.num.Usize.MAX) (y := 2#usize) (by decide))
    replace halfVal : half.val = Usize.max / 2 := by rw [halfVal]; simp [core.num.Usize.MAX]
    obtain ⟨sum, sumCall, sumVal⟩ := Library.ok_of_spec (Usize.add_spec (x := layout.data_max) (y := 20#usize) small)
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
      { mtuHi := by rw [longest]; exact Nat.le_trans suit.holds suit.message
        halfUsizeCall := halfCall
        messagesPos := by rw [messagesEq]; decide
        messagesBound := by rw [messagesEq]; change 4 ≤ half.val; omega
        msgBytesLo := by rw [messageEq]; exact suit.holds
        msgBytesHi := by rw [messageEq, longest]; exact suit.message
        reassemblesCall := reassembled
        layoutCall
        dataPlusHdrCall := sumCall'
        slotsPos := by rw [slotsEq]; decide
        dataFits := by rw [sumVal]; exact suit.reassembled
        data6Fits := six }⟩))

end IpLayerLimitsValid
