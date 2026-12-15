import Library
import UdpLayer.Lemmas.NoHangs.Measure
import UdpLayer.Lemmas.Sim.ResolutionFailure

/-! The Ethernet resolution receipt is transparent to UDP's same-clock send work. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp
open UdpLayerSim UdpLayerRfc UdpLayerNoHangs

set_option autoImplicit false

namespace StackGlue.Poll

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD}

/-- Recording the resolution token changes the chosen row's wait state,
leaving queue lengths, pending send errors, and per-clock eligibility intact. -/
theorem udp_waiting_for_v6_preserves_egress_work
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {s out : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (sim : Sim mem c s q ups n) {token now : U64}
    (ran : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.waiting_for_v6 mem s token =
      ok out) :
    burst mem n out = burst mem n s ∧ errs out = errs s ∧ free mem n now out = free mem n now s := by
  classical
  obtain ⟨s', wrote, sim'⟩ := waiting_for_v6_sim mem rows sim token
  have equalResult := Library.ok_inj (wrote.symm.trans ran)
  subst s'
  refine ⟨(burst_eq mem rows sim').trans (burst_eq mem rows sim).symm,
    (errs_eq mem sim').trans (errs_eq mem sim).symm, ?_⟩
  obtain ⟨out', wrote, effect⟩ := waiting_for_v6_effect mem rows s token
  have equalResult := Library.ok_inj (wrote.symm.trans ran)
  subst out'
  rcases effect with ⟨rfl, _⟩ | ⟨sock, selected, fields, _, read⟩
  · rfl
  · have deferredAt : out.deferred_at = s.deferred_at := by rw [fields]
    let waiting := if sock.tx.len = 0#usize then sock else { sock with wait_v6 := .Resolving token }
    have queue : waiting.tx = sock.tx := by unfold waiting; split <;> rfl
    have deferred : waiting.deferred = sock.deferred := by unfold waiting; split <;> rfl
    have freedom (j : Nat) : Free mem n now out j ↔ Free mem n now s j := by
      constructor
      · rintro ⟨hj, row, hrow, nonempty, ready⟩
        rw [read] at hrow
        by_cases chosen : idx n j hj = s.chosen
        · rw [ite_eq_left chosen] at hrow
          have equalResult : waiting = row := by simpa only [Result.ok.injEq, Option.some.injEq] using hrow
          subst row
          exact ⟨hj, sock, chosen.symm ▸ selected, by simpa only [queue] using nonempty,
            by simpa only [deferred, deferredAt] using ready⟩
        · rw [ite_eq_right chosen] at hrow
          exact ⟨hj, row, hrow, nonempty, by simpa only [deferredAt] using ready⟩
      · rintro ⟨hj, row, hrow, nonempty, ready⟩
        by_cases chosen : idx n j hj = s.chosen
        · rw [chosen, selected] at hrow
          have equalResult : sock = row := by simpa only [Result.ok.injEq, Option.some.injEq] using hrow
          subst row
          exact ⟨hj, waiting, by rw [read, ite_eq_left chosen],
            by simpa only [queue] using nonempty, by simpa only [deferred, deferredAt] using ready⟩
        · exact ⟨hj, row, by rw [read, ite_eq_right chosen, hrow], nonempty,
            by simpa only [deferredAt] using ready⟩
    unfold free
    have test : (fun j => decide (Free mem n now out j)) = fun j => decide (Free mem n now s j) := by
      funext j
      simp only [freedom j]
    rw [test]

#print axioms udp_waiting_for_v6_preserves_egress_work

end StackGlue.Poll
