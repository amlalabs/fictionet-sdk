import StackProofs.Top.Glue.PollNativeIpAdmissionKept

/-! The IPv4 arrival that decodes a Redirect: the native run goes to `handle_redirect` with the
sender and the message of that very datagram, whole or completed by its last fragment. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {call : IpCallAt R MB} {host after : StackDifftest.StackHost R MB}
  {ip done : StackEffect.StackIp R MB}

/-- A fragment that completes a datagram: `v4::fragment` is `v4::reassembled` there. -/
theorem Completes4.run {middle : StackEffect.StackIp R MB} {now : U64} {link : fictionet_interface_packets.LinkCast}
    {packet : Slice U8} {slot : Usize} (completes : Completes4 ip middle now link packet slot) :
    v4.fragment (ipMem R MB) ip now link packet = v4.reassembled (ipMem R MB) middle middle.host.now slot := by
  obtain ⟨header, expired, opened, ended, marked, placed, kept, clock, start, stop, data, parsing, starting, slicing,
    ⟨eights, multiple, whole8⟩, room, stopping, choice, expiring, opening, some_, ending, marking, placing, keeping,
    completing, rfl⟩ := completes
  have len : (Slice.len data).val = data.length := rfl
  obtain ⟨left, rooming, value, _⟩ := ok_of_spec
    (UScalar.sub_spec (x := ip.reasm.data_max) (y := Slice.len data) (by omega))
  have small : ¬ Slice.len data > ip.reasm.data_max := fun h => by
    have : ip.reasm.data_max.val < (Slice.len data).val := h
    omega
  have inside : ¬ start > left := fun h => by
    have : left.val < start.val := h
    omega
  have even : ¬ (header.more_fragments && decide (¬ eights = true)) = true := by
    cases more : header.more_fragments
    · simp
    · simp [whole8 more]
  unfold v4.fragment
  rw [parsing, bind_ok]
  dsimp only
  simp only [lift, bind_ok]
  rw [starting, bind_ok, slicing, bind_ok, multiple, bind_ok]
  rw [ite_eq_right (by simpa using even), ite_eq_right small, rooming, bind_ok, ite_eq_right inside, choice, bind_ok,
    stopping, bind_ok]
  unfold key4 at expiring opening
  rw [expiring, bind_ok, opening, bind_ok]
  simp only [Std.uncurry_apply_pair]
  rw [ite_eq_right some_, ending, bind_ok]
  simp only [Std.uncurry_apply_pair, ↓reduceIte]
  rw [marking, bind_ok]
  simp only [Std.uncurry_apply_pair, ↓reduceIte]
  rw [placing, bind_ok]
  simp only [Std.uncurry_apply_pair, bind_ok, Bool.false_eq_true, ↓reduceIte]
  unfold keepHeaders4 at keeping
  by_cases zero : start = 0#usize
  swap
  · rw [ite_eq_right zero] at keeping ⊢
    cases Library.ok_inj keeping
    rw [completing, bind_ok, ite_eq_left rfl]
  rw [ite_eq_left zero] at keeping ⊢
  obtain ⟨slots, reading, keeping⟩ := Library.bind_ok_inv keeping
  obtain ⟨old, indexing, keeping⟩ := Library.bind_ok_inv keeping
  replace reading : Array.Insts.CoreConvertAsRefSlice.as_ref placed.slots = ok slots := reading
  rw [reading, bind_ok, indexing, bind_ok]
  by_cases empty : old.head = 0#usize
  swap
  · rw [ite_eq_right empty] at keeping ⊢
    cases Library.ok_inj keeping
    rw [completing, bind_ok, ite_eq_left rfl]
  rw [ite_eq_left empty] at keeping ⊢
  obtain ⟨headers, cutting, keeping⟩ := Library.bind_ok_inv keeping
  obtain ⟨held, holding, keeping⟩ := Library.bind_ok_inv keeping
  obtain ⟨⟨places, back⟩, opened_, keeping⟩ := Library.bind_ok_inv keeping
  obtain ⟨⟨gathering, put⟩, pointing, keeping⟩ := Library.bind_ok_inv keeping
  obtain ⟨length, measuring, keeping⟩ := Library.bind_ok_inv keeping
  obtain ⟨⟨quote, unquote⟩, quoting, keeping⟩ := Library.bind_ok_inv keeping
  obtain ⟨octets, copying, keeping⟩ := Library.bind_ok_inv keeping
  obtain ⟨copied, copied_, keeping⟩ := Library.bind_ok_inv keeping
  cases Library.ok_inj keeping
  replace opened_ : Array.Insts.CoreConvertAsMutSlice.as_mut held.slots = ok (places, back) := opened_
  rw [cutting, bind_ok, holding, bind_ok, opened_, bind_ok]
  simp only [Std.uncurry_apply_pair] at pointing ⊢
  rw [pointing, bind_ok]
  simp only [Std.uncurry_apply_pair]
  rw [measuring, bind_ok, quoting, bind_ok]
  simp only [Std.uncurry_apply_pair]
  rw [copying, bind_ok, copied_, bind_ok, completing, bind_ok, ite_eq_left rfl]

end StackGlue.Poll
