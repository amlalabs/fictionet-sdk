import IpLayer.Top.Settings.Time
import IpLayer.Top.WakeReassembly

/-! # When IP asks to be called again -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerHost IpLayerTop

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {limits : memory.Limits} {h : Hosted} {k : Carried} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {st : IpEvolvedState}

/-- **IP asks for a call** no later than the end of each reassembly, and at once while it has something to send and waits for
nothing. -/
theorem CallsAt.wakes (here : CallsAt mem c₀ limits h k s st) :
    ∃ w : U64, (ipCompletionNativeLayer mem).LayerInst.wake s = ok w ∧
      (∀ e ∈ st.q.reasm, w.val ≠ U64.max ∧ w.val ≤ e.2.deadline) ∧
      (st.q.owed ≠ [] ∨ st.due ≠ [] → k.wait = none → w.val = 0) := by
  obtain ⟨_, read4, -⟩ := here.rows4
  obtain ⟨_, read6, -⟩ := here.rows6
  obtain ⟨w, run, ends⟩ := wake_le_reassembly here.at_.inv
  obtain ⟨_, again, wake⟩ := IpEffect.ip_wake_effect mem s (.inr ⟨⟨_, read4⟩, _, read6⟩) here.at_.inv.owed
  cases Library.ok_inj (run.symm.trans again)
  refine ⟨w, run, fun e inside => ends e.1 e.2 inside, fun some_ free => ?_⟩
  have free : s.retry = none ∧ s.deferred_at = core.num.U64.MAX := by
    by_contra busy
    rw [here.wait, waitOf, ite_eq_right busy] at free
    cases free
  exact wake.owed (fun none_ => have ⟨owed, due⟩ := here.owes_none.mp none_; some_.elim (· owed) (· due)) free.1
    fun live => live.1 (free.2 ▸ IpLayerReassemble.u64_max_val)

#print axioms CallsAt.wakes

end IpLayerTop
