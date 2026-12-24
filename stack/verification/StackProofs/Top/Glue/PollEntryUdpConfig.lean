import StackProofs.Top.Glue.PollEntryLiveDrain
import StackProofs.Top.Glue.PollEgressUdpLive

/-! The check of the sources can neither fill a send queue nor answer a refusal UDP owes. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P D A : Type} {mem : memory.Memory UM U P D A}
  {u after : Udp UM U P D A} {named : Usize}

local notation "ops" => mem.fictionet_corelayerRowsSelf_RowsSocketInst

namespace PrefixUdp

private theorem check_loop (law : RowsLawful ops)
    (s4 : U32) (s6 : U128) (addresses : A) (count : Usize) (base : Udp UM U P D A) :
    ∀ t i out, Udp.check_sources_loop mem t s4 s6 addresses count i = ok out →
      PrefixUdp mem named { base with rows := t } → PrefixUdp mem named { base with rows := out } := by
  apply Udp.check_sources_loop.fixpoint_induct mem s4 s6 addresses count
    (motive := fun loop => ∀ t i out, loop t i = ok out →
      PrefixUdp mem named { base with rows := t } → PrefixUdp mem named { base with rows := out })
  · exact Loop.answers_admissible2 _
  · intro loop ih t i out run ready
    dsimp only at run
    split at run
    · obtain ⟨⟨o, back⟩, row, run⟩ := Library.bind_ok_inv run
      obtain ⟨newRows, update, run⟩ := Library.bind_ok_inv run
      obtain ⟨next, _, run⟩ := Library.bind_ok_inv run
      apply ih newRows next out run
      cases o with
      | none =>
        cases Library.ok_inj update
        rw [law.2.2.2 _ _ _ row]
        exact ready
      | some old =>
        obtain ⟨_, checked, update⟩ := Library.bind_ok_inv update
        cases Library.ok_inj update
        exact write_same_length law ready row (checked_source_keeps_tx (mem := mem) checked)
    · cases Library.ok_inj run
      exact ready

theorem checked (law : RowsLawful ops) (live : PrefixUdp mem named u)
    (run : Udp.check_sources mem u = ok after) :
    PrefixUdp mem named after ∧ after.send_error = u.send_error ∧ after.too_big = u.too_big ∧
      after.chosen = u.chosen := by
  unfold Udp.check_sources at run
  obtain ⟨s4, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨n, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨out, loop, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  have kept := check_loop law s4 u.source6 u.addresses n u u.rows 0#usize out loop live
  exact ⟨⟨kept.readable, kept.empty⟩, rfl, rfl, rfl⟩

#print axioms checked

end PrefixUdp

end StackGlue.Poll
