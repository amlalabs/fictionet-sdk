import IpLayer.Effect.IcmpNew
import StackAcceptance.IpRuns
import StackProofs.Lemmas.IpLayerNew
import StackProofs.Lemmas.IpLimits

/-! # The memory that IP takes is the memory the rules speak of

`placesIn arenas - SLOTS` of the rules is the number that the code computes, `layout.messages - layout.slots`; and memory that
the code refuses is not enough in the words of the rules (`NoSuchMtu`). -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_stack StackAcceptance.IpRuns

set_option autoImplicit false

namespace StackDifftest

variable {im : IpMemory} {arenas : im.Arenas} {mtu data : Usize} {ipv4Key : Std.Array U8 32#usize}

/-- The host may owe as many messages, beside a Time Exceeded for each slot, as the rules count. -/
theorem ip_layer_places {ip : StackEffect.StackIp im} (run : ip_layer im.mem arenas mtu ipv4Key = ok (some ip)) :
    ip.host.icmp.most.val = placesIn arenas - fictionet_layer_ip.reasm.SLOTS.val := by
  obtain ⟨limits, _, asked, _, created⟩ := StackEffect.ip_layer_some_limits run
  cases IpEffect.ip_new_to_run _ _ _ _ _ created with
  | created _ laid _ ring newHost _ hostEq =>
    obtain ⟨_, hostRun⟩ := IpEffect.host_new_to_run _ _ _ _ _ _ _ _ _ newHost
    obtain ⟨_, ringRun⟩ := IpEffect.icmp_new_to_run _ _ _ _ _ ring
    have sizes := IpLayerTop.layout_of laid
    have most := (Library.sub_ok_val ringRun.mostEq).2
    rw [sizes.messages, sizes.slots, asked.messages, asked.slots] at most
    rw [hostEq, hostRun.outEq, IpEffect.reasm_SLOTS_eq]
    exact most

/-- What a slot holds is what the stack asks IP for. -/
private theorem holds_iff : Holds arenas data ↔ data.val = arenaData arenas := by
  obtain ⟨octets, _, read, _⟩ := im.reassemblyLaw arenas.reassembly
  obtain ⟨held, run, value⟩ := IpEffect.data_in_val (Slice.len octets)
  have same : held.val = arenaData arenas := by simpa [arenaData, _root_.Link.Calls.placesOf, read] using value
  constructor
  · rintro ⟨_, read', run'⟩
    cases Library.ok_inj (read.symm.trans read')
    exact Library.ok_inj (run'.symm.trans run) ▸ same
  · intro eq
    exact ⟨octets, read, UScalar.eq_of_val_eq (same.trans eq.symm) ▸ run⟩

/-- Memory that is enough for the rules is enough for the code. -/
private theorem suits_of_enough (held : data.val = arenaData arenas) (enough : Enough data mtu) (answers : Answerable arenas data) :
    ArenasSuit arenas mtu.val := by
  obtain ⟨longest, reassembled, reassembled6⟩ := enough
  obtain ⟨more, few, octets⟩ := answers
  rw [IpEffect.reasm_SLOTS_eq] at more octets
  change 4 < arenaMessages arenas at more
  change arenaMessages arenas ≤ _ at few
  have all : arenaMessages arenas * (data.val + 40) = (arenaMessages arenas - 4) * (data.val + 40) + 4 * (data.val + 40) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt more)]
  have error : IpLayerQueue.errorLong (data.val + 40) ≤ data.val + 40 := Nat.min_le_left ..
  have ring : ringOctets arenas ≤ arenaMessages arenas * (data.val + 40) := by
    unfold ringOctets; rw [← held]; omega
  refine ⟨held ▸ ⟨longest, reassembled, reassembled6⟩, more, few, ?_, ?_⟩
  · split at octets
    · rw [ite_eq_left (by assumption), firstOctets, ← held]
      exact octets.1
    · rw [ite_eq_right (by assumption)]
      exact ring.trans octets
  · split at octets
    · exact ring.trans_lt octets.2
    · -- The octets of all places are an even number, and `Usize.max` is odd.
      have whole : data.val % 8 = 0 := held ▸ IpEffect.dataIn_whole _
      obtain ⟨half, eight⟩ : ∃ k, arenaMessages arenas * (data.val + 40) = 8 * k :=
        ⟨arenaMessages arenas * ((data.val + 40) / 8), by rw [Nat.mul_left_comm, Nat.mul_div_cancel' (by omega)]⟩
      obtain ⟨bytes, _, read, _⟩ := im.messageBytesLaw arenas.message_bytes
      have most : (_root_.Link.Calls.placesOf im.messageBytesRef arenas.message_bytes).length ≤ Usize.max := by
        simp [_root_.Link.Calls.placesOf, read]
      have odd : Usize.max % 8 = 7 := by
        rcases System.Platform.numBits_eq with bits | bits <;> simp [Usize.max, Usize.numBits, bits]
      have fits : arenaMessages arenas * (data.val + 40) ≤ Usize.max := octets.trans most
      omega

/-- IP refuses only an MTU for which the memory is not enough. -/
theorem ip_layer_refuses (run : ip_layer im.mem arenas mtu ipv4Key = ok none) : NoSuchMtu arenas mtu := by
  obtain ⟨made, answer, isMade, -⟩ := ip_layer_answers arenas mtu ipv4Key
  cases Library.ok_inj (run.symm.trans answer)
  by_cases low : mtu.val < 68
  · exact .inl low
  obtain ⟨octets, _, read, _⟩ := im.reassemblyLaw arenas.reassembly
  obtain ⟨data, held, -⟩ := IpEffect.data_in_val (Slice.len octets)
  have holds : Holds arenas data := ⟨octets, read, held⟩
  exact .inr ⟨data, holds, fun ⟨enough, answers⟩ =>
    nomatch isMade.mpr ⟨Nat.le_of_not_lt low, suits_of_enough (holds_iff.mp holds) enough answers⟩⟩

end StackDifftest
