import IpLayer.Lemmas.Reassembles
import FictionetLayerIp.Groups.memory_limits_valid

/-! # `memory::limits_valid`, the one check of the limits

`Ip::new` and `Ip::build` both call `limits_valid`. It holds when the MTU is
at most `LENGTH_MAX`, between one and half of `usize::MAX` ICMP messages are
kept, each holds a datagram of the link's MTU and at most `LENGTH_MAX` octets
(the 16-bit Total Length, RFC 791 3.1), and the limits reassemble a datagram
of `EMTU_R` octets (RFC 1122 3.3.2) and the data of a 1500-octet IPv6 packet
where IPv6 runs (RFC 8200 section 5). `LimitsOk` names each fact a run that
answered `true` read; `limits_valid_true` states the run as it, and
`limits_valid_returns` that the check answers whenever the limits have a
layout. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerLimitsValid

/-- The facts a run of `limits_valid limits mtu` that answered `true` read,
with the values its calls answered. -/
structure LimitsOk (limits : memory.Limits) (mtu : Usize) (halfUsize : Usize)
    (layout : memory.Layout) (dataPlusHdr : Usize) : Prop where
  mtuHi : mtu ≤ LENGTH_MAX
  halfUsizeCall : core.num.Usize.MAX / 2#usize = ok halfUsize
  messagesPos : limits.messages ≠ 0#usize
  messagesBound : limits.messages ≤ halfUsize
  msgBytesLo : mtu ≤ limits.message_bytes
  msgBytesHi : limits.message_bytes ≤ LENGTH_MAX
  reassemblesCall : memory.reassembles limits mtu = ok true
  layoutCall : memory.layout limits = ok layout
  dataPlusHdrCall : layout.data_max + v4.HEADER = ok dataPlusHdr
  slotsPos : limits.slots ≠ 0#usize
  dataFits : max mtu.val 576 ≤ dataPlusHdr.val
  data6Fits : IpLayerReassembles.data6Of mtu.val ≤ layout.data_max.val

/-- `limits_valid` answers `true` exactly when its checks pass. -/
theorem limits_valid_true {limits : memory.Limits} {mtu : Usize} :
    memory.limits_valid limits mtu = ok true ↔
      ∃ halfUsize layout dataPlusHdr, LimitsOk limits mtu halfUsize layout dataPlusHdr := by
  constructor
  · intro h
    unfold memory.limits_valid at h
    by_cases h1 : mtu > LENGTH_MAX
    · simp [h1] at h
    · simp only [h1, ↓reduceIte] at h
      obtain ⟨halfU, hhalf, h⟩ := Library.bind_ok_inv h
      by_cases h2 : (limits.messages = 0#usize) ∨ (limits.messages > halfU)
      · have : ((decide (limits.messages = 0#usize)) || (decide (limits.messages > halfU))) = true := by
          simpa using h2
        simp only [this, ↓reduceIte, ok.injEq, Bool.false_eq_true] at h
      · have hm : ((decide (limits.messages = 0#usize)) || (decide (limits.messages > halfU))) = false := by
          simpa using h2
        simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
        by_cases h3 : (limits.message_bytes < mtu) ∨ (limits.message_bytes > LENGTH_MAX)
        · have : ((decide (limits.message_bytes < mtu)) || (decide (limits.message_bytes > LENGTH_MAX))) = true := by
            simpa using h3
          simp only [this, ↓reduceIte, ok.injEq, Bool.false_eq_true] at h
        · have hb : ((decide (limits.message_bytes < mtu)) || (decide (limits.message_bytes > LENGTH_MAX))) = false := by
            simpa using h3
          simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨layout, dp, e, d6, hl, hdp, he, hd6, hbool⟩ := IpLayerReassembles.reassembles_inv h
          obtain ⟨e', he', hev⟩ := IpLayerReassembles.emtu_r_val mtu
          obtain rfl : e = e' := Result.ok_injective (he.symm.trans he')
          obtain ⟨d6', hd6', hd6v⟩ := IpLayerReassembles.data6_val mtu
          obtain rfl : d6 = d6' := Result.ok_injective (hd6.symm.trans hd6')
          have hs : ((limits.slots != 0#usize) = true ∧ (dp ≥ e)) ∧ layout.data_max ≥ d6 := by
            simpa using hbool.symm
          refine ⟨halfU, layout, dp, ?_⟩
          obtain ⟨h2a, h2b⟩ := not_or.mp h2
          obtain ⟨h3a, h3b⟩ := not_or.mp h3
          exact
            { mtuHi := by scalar_tac
              halfUsizeCall := hhalf
              messagesPos := h2a
              messagesBound := by scalar_tac
              msgBytesLo := by scalar_tac
              msgBytesHi := by scalar_tac
              reassemblesCall := h
              layoutCall := hl
              dataPlusHdrCall := hdp
              slotsPos := by simpa using hs.1.1
              dataFits := by have := hs.1.2; scalar_tac
              data6Fits := by have := hs.2; scalar_tac }
  · rintro ⟨halfU, layout, dp, ok⟩
    unfold memory.limits_valid
    have h1 : ¬ (mtu > LENGTH_MAX) := by have := ok.mtuHi; scalar_tac
    have h2 : ¬ (limits.messages > halfU) := by have := ok.messagesBound; scalar_tac
    have h3 : ¬ (limits.message_bytes < mtu) := by have := ok.msgBytesLo; scalar_tac
    have h4 : ¬ (limits.message_bytes > LENGTH_MAX) := by have := ok.msgBytesHi; scalar_tac
    simp only [h1, ↓reduceIte, ok.halfUsizeCall, Std.bind_ok, ok.messagesPos, h2, h3, h4,
      decide_false, Bool.or_false, Bool.false_eq_true]
    exact ok.reassemblesCall

/-- `limits_valid` answers for all limits that have a layout. -/
theorem limits_valid_returns {limits : memory.Limits} {layout : memory.Layout} (mtu : Usize)
    (layoutCall : memory.layout limits = ok layout) (room : layout.data_max.val + 20 ≤ Usize.max) :
    ∃ valid, memory.limits_valid limits mtu = ok valid := by
  have header : v4.HEADER = 20#usize := by unfold v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl
  obtain ⟨half, halfCall, _⟩ := Library.ok_of_spec
    (Usize.div_spec (x := core.num.Usize.MAX) (y := 2#usize) (by decide))
  obtain ⟨whole, wholeCall, _⟩ := Library.ok_of_spec (Usize.add_spec (x := layout.data_max) (y := 20#usize) room)
  obtain ⟨least, leastCall, _⟩ := IpLayerReassembles.emtu_r_val mtu
  obtain ⟨sixth, sixthCall, _⟩ := IpLayerReassembles.data6_val mtu
  have reassembled := IpLayerReassembles.reassembles_of_layout (mtu := mtu) layoutCall
    (by rw [header]; exact wholeCall) leastCall sixthCall
  unfold memory.limits_valid
  rw [halfCall, reassembled]
  simp only [Std.bind_ok]
  split_ifs <;> exact ⟨_, rfl⟩

end IpLayerLimitsValid
