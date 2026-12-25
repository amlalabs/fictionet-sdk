import IpLayer.Effect.HostNew
import IpLayer.Lemmas.Arrive.SlotsMove
import IpLayer.Lemmas.Host.RedirOf
import IpLayer.Top.Layout
import IpLayer.Top.Waiting

/-! # What a new IP holds: four places for owed messages, no reassembly, no Redirect -/

open Aeneas Aeneas.Std Result fictionet_layer_ip IpLayerWire IpLayerHost IpLayerMoves

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {config : Config} {limits : memory.Limits} {arenas : memory.Arenas M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {s out : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

theorem limits_messages {message data : Usize} (run : memory.Limits.new message data = ok limits) :
    limits.messages = 4#usize := by
  unfold memory.Limits.new at run
  rw [← Result.ok_injective run]
  unfold icmp.QUEUE reasm.SLOTS
  rfl

theorem ring_of_new (new : Ip.new mem config limits arenas = ok (some s)) (run : Ip.configured mem s = ok out) :
    out.host.icmp.count = limits.messages := by
  obtain ⟨_, run⟩ := IpEffect.configured_to_run mem s out run
  rw [run.outEq]
  cases (IpEffect.ip_new_effect mem _ _ _ _).mp new with
  | created _ layoutCall _ icmpNew hostNew _ hostEq _ =>
    change s.host.icmp.count = _
    obtain ⟨_, host⟩ := (IpEffect.host_new_effect mem _ _ _ _ _ _ _ _).mp hostNew
    unfold icmp.Icmp.new at icmpNew
    obtain ⟨_, _, icmpNew⟩ := Library.bind_ok_inv icmpNew
    obtain ⟨_, _, icmpNew⟩ := Library.bind_ok_inv icmpNew
    rw [hostEq, host.outEq, ← (layout_of layoutCall).messages, ← Result.ok_injective icmpNew]
    rfl

theorem no_redirect_of_configured (run : Ip.configured mem s = ok out) : redirOf out.host = none := by
  obtain ⟨_, run⟩ := IpEffect.configured_to_run mem s out run
  rw [run.outEq]
  rfl

theorem free_of_new (laws : MemLaws mem) (new : Ip.new mem config limits arenas = ok (some s))
    (run : Ip.configured mem s = ok out) {i : Nat} {slot : reasm.Slot} (here : SlotAt mem out.reasm.slots i slot) :
    slot.phase = .Free := by
  obtain ⟨_, run⟩ := IpEffect.configured_to_run mem s out run
  rw [run.outEq] at here
  change SlotAt mem s.reasm.slots i slot at here
  cases (IpEffect.ip_new_effect mem _ _ _ _).mp new with
  | created _ _ _ _ _ reasmNew _ reasmEq =>
    rw [reasmEq] at here
    unfold reasm.Reassembly.new at reasmNew
    obtain ⟨⟨table, back⟩, taken, reasmNew⟩ := Library.bind_ok_inv reasmNew
    simp only [Std.uncurry_apply_pair] at reasmNew
    obtain ⟨filled, fill, reasmNew⟩ := Library.bind_ok_inv reasmNew
    obtain ⟨_, _, reasmNew⟩ := Library.bind_ok_inv reasmNew
    cases Library.ok_inj reasmNew
    obtain ⟨_, _, law⟩ := laws.lawSl.fields_at arenas.slots
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (law.mut_eq.symm.trans taken)
    obtain ⟨_, ran, length, value⟩ := IpLayerReassemble.slice_fill_slot_ok _ reasm.FREE
    cases Library.ok_inj (ran.symm.trans fill)
    obtain ⟨_, read, get⟩ := here
    cases Library.ok_inj ((law.back_ref filled length).symm.trans read)
    rw [value] at get
    rw [List.eq_of_mem_replicate (List.mem_of_getElem? get)]
    unfold reasm.FREE
    rfl

#print axioms ring_of_new
#print axioms free_of_new

end IpLayerTop
