import Http1Engine.Effect.Http1.WireBound
import Http1Engine.Effect.Http1.GiveDown

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (olen octets_len octets_part usub_ok)
open Http1EngineRuns

set_option autoImplicit false

namespace Http1EnginePorts

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)
  {s next : Http1 B H K C HEAD LINES PENDING USER WIRE}

theorem send_bound {w : Wire B} {budget : Usize}
    (held : WireBound s.front s.wire s.wire_octets)
    (run : rules.Http1.send aR aM cB hH kK cC s w = ok next)
    (paid : next.wire_octets.val + charge w ≤ budget.val) :
    next.user = s.user ∧ WireBound next.front next.wire budget := by
  obtain ⟨ws, items, bound, order⟩ := held
  cases (send_iff aR aM cB hH kK cC s next w).mp run with
  | front hf _ same =>
    subst next
    rw [hf] at bound
    change s.wire_octets.val + charge w ≤ budget.val at paid
    exact And.intro rfl ⟨ws, items, by change charge w + queuedCharge ws ≤ _; omega, by simp⟩
  | queued b empty busy _ push same | overrun b empty busy _ _ push same =>
    have some : s.front ≠ none := by
      intro no
      have nil := order no
      subst ws
      have flag := Result.ok_injective (empty.symm.trans (QueueProofs.is_empty_spec _ _ items))
      subst b
      simp [no, core.option.Option.is_none] at busy
    subst next
    change s.wire_octets.val + charge w ≤ budget.val at paid
    refine ⟨rfl, ?_⟩
    rcases push_cases items push with added | rfl
    · refine ⟨_, added, ?_, fun h => (some h).elim⟩
      change frontCharge s.front + queuedCharge (ws ++ [w]) ≤ budget.val
      rw [queuedCharge_append, show queuedCharge [w] = charge w by simp [queuedCharge]]
      omega
    · exact ⟨_, items, Nat.le_trans bound (by omega), order⟩

theorem give_down_bound {out} (held : WireBound s.front s.wire s.wire_octets)
    (down : GiveDownRun aR cB s next out) :
    next.user = s.user ∧ WireBound next.front next.wire next.wire_octets := by
  obtain ⟨ws, items, bound, order⟩ := held
  cases down with
  | empty hf _ same =>
    subst next
    rw [hf] at bound order
    exact And.intro rfl ⟨ws, items, bound, order⟩
  | finish _ _ _ popped _ same | close _ _ _ popped _ same =>
    subst next
    obtain ⟨after, cost⟩ := pop_charge items popped
    exact And.intro rfl ⟨_, after, cost.le.trans ((Nat.le_add_left _ _).trans bound), pop_front items popped⟩
  | octetsWhole bytes content hf len size i debit _ _ _ popped _ same =>
    subst next
    rw [hf] at bound
    obtain ⟨after, cost⟩ := pop_charge items popped
    refine And.intro rfl ⟨_, after, cost.le.trans ?_, pop_front items popped⟩
    change queuedCharge ws ≤ i.val
    cases content
    · obtain rfl := Result.ok_injective debit
      exact (Nat.le_add_left _ _).trans bound
    · have length := octets_len aR bytes len size
      have amount := (usub_ok debit).2
      rw [core.cmp.impls.OrdUsize.min_val] at amount
      change olen bytes + queuedCharge ws ≤ _ at bound
      omega
  | octetsSplit bytes content hf len size i debit lt _ rest _ cut _ same =>
    subst next
    rw [hf] at bound
    refine And.intro rfl ⟨ws, items, ?_, by simp⟩
    cases content
    · obtain rfl := Result.ok_injective debit
      exact bound
    · have length := octets_len aR bytes len size
      have amount := (usub_ok debit).2
      have shorter := octets_part aR cB bytes _ len (Nat.le_of_lt lt) length.le rest cut
      change olen bytes + queuedCharge ws ≤ _ at bound
      change olen rest + queuedCharge ws ≤ i.val
      rw [core.cmp.impls.OrdUsize.min_val] at shorter amount
      omega

end Http1EnginePorts
