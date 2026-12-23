import IpLayer.Effect.MemoryLayout
import IpLayer.Inv.Reasm
import IpLayer.Lemmas.Reassemble.AnyMarkedLoop
import IpLayer.Top.Idle

/-! # The reassembly table of an IP

`slots_of_new`: a new IP has as many slots as its limits say. `waiting_entry`: when the table has a
timer, a datagram is in it. -/

open Aeneas Aeneas.Std Result fictionet_layer_ip IpLayerWire IpLayerReassemble
open FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

theorem limits_slots {message data : Usize} {limits : memory.Limits}
    (run : memory.Limits.new message data = ok limits) : limits.slots = 4#usize := by
  unfold memory.Limits.new at run
  rw [← Result.ok_injective run]
  unfold reasm.SLOTS
  rfl

theorem slots_of_new {config : Config} {limits : memory.Limits} {arenas : memory.Arenas M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {s out : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (new : Ip.new mem config limits arenas = ok (some s))
    (run : Ip.configured mem s = ok out) : out.reasm.count = limits.slots := by
  obtain ⟨_, run⟩ := IpEffect.configured_to_run mem s out run
  rw [run.outEq]
  cases (IpEffect.ip_new_effect mem _ _ _ _).mp new with
  | created _ layoutCall _ _ _ reasmNew _ reasmEq =>
    obtain ⟨_, layout⟩ := IpEffect.layout_to_run _ _ layoutCall
    change s.reasm.count = _
    rw [reasmEq, ← layout.slotsEq]
    unfold reasm.Reassembly.new at reasmNew
    obtain ⟨_, _, reasmNew⟩ := Library.bind_ok_inv reasmNew
    obtain ⟨_, _, reasmNew⟩ := Library.bind_ok_inv reasmNew
    obtain ⟨_, _, reasmNew⟩ := Library.bind_ok_inv reasmNew
    rw [← Result.ok_injective reasmNew]

theorem waiting_entry {cfg : HostConfig} {r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {entries : List (Key × Reassembly)} (inv : ReasmInv mem cfg r entries) (timed : r.earliest ≠ core.num.U64.MAX) :
    ∃ e, e ∈ entries := by
  obtain ⟨ss, bs, slices⟩ := inv.wf.memSlices
  obtain ⟨least, held, _⟩ := inv.matchSlices ss bs slices.slots_ref slices.memory_ref
  by_contra none_
  apply timed
  have top : core.num.U64.MAX.val = U64.max := by simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
  refine UScalar.eq_of_val_eq ((least.trans ((minWake_eq_max_iff _).mpr fun slot here => ?_)).trans top.symm)
  obtain ⟨i, bound, rfl⟩ := List.mem_take_iff_getElem.mp here
  by_contra active
  obtain ⟨q, kept, _⟩ := held i (by omega) (by omega) (by simpa using active)
  exact none_ ⟨_, kept⟩

#print axioms slots_of_new
#print axioms waiting_entry

end IpLayerTop
