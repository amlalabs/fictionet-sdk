import StackAcceptance.IpRuns

/-! # Wrong stacks: a message lost that the memory did not refuse

Four stacks that lose a message with no right to: one that never asked the memory, one that counts on a refusal of an earlier
call, one that asked for more than the message may need, and one that loses a Time Exceeded while there is room for it. None of
them keeps `Beside.refused` and the rules. The first two are refused on a memory that keeps a record of its refusals. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
open IpLayerAcceptance.Runs FictionetSpec.Ip.Host.Whole
open Ip.Calls (IpMemory)
set_option autoImplicit false

namespace StackAcceptance.IpRuns

variable {im : IpMemory} {calls : Calls im} {asked : Clauses} {c₀ : Config} {room : Room} {pick : RoutePick} {before : List Machines.Storage.Refusal}
  {Rel} {ip after : IpState im} {log es : List Event} {crossed crossed'}
  (recorded : im.Recorded)

section recorded
include recorded

/-- The requests of the messages that a call loses are the ones that the memory refused in this call. -/
theorem Beside.lost_in_call (beside : Beside calls asked c₀ room pick before Rel)
    (first : Rel ip log crossed) (next : Rel after (log ++ es) crossed') :
    im.refused after = im.refused ip ++ es.filterMap refusalOf := by
  rw [beside.refused recorded first, beside.refused recorded next, List.filterMap_append, List.append_assoc]

/-- One that never asked: it loses a message in a call in which the memory refused nothing, whatever it refused before. -/
theorem wrong_without_asking (beside : Beside calls asked c₀ room pick before Rel) {lost : Lost}
    {no : Machines.Storage.Refusal} (loses : .host (.refused lost no) ∈ es)
    (first : Rel ip log crossed) (next : Rel after (log ++ es) crossed') : im.refused after ≠ im.refused ip := by
  intro none
  have there : no ∈ es.filterMap refusalOf := List.mem_filterMap.mpr ⟨_, loses, rfl⟩
  rw [List.append_right_eq_self.mp ((beside.lost_in_call recorded first next).symm.trans none)] at there
  exact List.not_mem_nil there

/-- One that counts on an old refusal: the memory refused one request in this call, and it loses two messages. -/
theorem wrong_on_an_old_refusal (beside : Beside calls asked c₀ room pick before Rel)
    {no : Machines.Storage.Refusal} (one : im.refused after = im.refused ip ++ [no]) (two : (es.filterMap refusalOf).length = 2)
    (first : Rel ip log crossed) (next : Rel after (log ++ es) crossed') : False := by
  rw [← List.append_cancel_left (one.symm.trans (beside.lost_in_call recorded first next))] at two
  cases two

end recorded

/-- One that asks for more than the message may need, and loses it when that is refused. -/
theorem wrong_asks_too_much {st st' : IpHost} {b : Below} {no : Machines.Storage.Refusal}
    (much : ¬ st.q.MayAsk (st.q.kept + (b.octets + 48)) no) : ¬ Step asked c₀ pick st (.host (.refused (.answer b) no)) st' :=
  fun step => much step.2.2.1

/-- One that loses a Time Exceeded while there is room: fewer messages are owed than the host has reassembly slots. -/
theorem wrong_time_exceeded {st st' : IpHost} {now : Nat} {k : FictionetSpec.Ip.Host.Key}
    {no : Machines.Storage.Refusal} (room : st.q.messages < st.q.slots) :
    ¬ Step asked c₀ pick st (.host (.refused (.ended now k) no)) st' :=
  fun step => absurd step.2.1 (Nat.not_le.mpr room)

end StackAcceptance.IpRuns
