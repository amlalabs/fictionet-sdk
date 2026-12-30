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
  obtain ⟨ws, items, bound⟩ := held
  cases (send_iff aR aM cB hH kK cC s next w).mp run with
  | front hf _ same =>
    subst next
    rw [hf] at bound
    change s.wire_octets.val + charge w ≤ budget.val at paid
    exact ⟨rfl, ws, items, by change charge w + queuedCharge ws ≤ _; omega⟩
  | queued _ _ _ _ push same | overrun _ _ _ _ _ push same =>
    subst next
    change s.wire_octets.val + charge w ≤ budget.val at paid
    refine ⟨rfl, ?_⟩
    rcases push_cases items push with added | rfl
    · refine ⟨_, added, ?_⟩
      change frontCharge s.front + queuedCharge (ws ++ [w]) ≤ budget.val
      rw [queuedCharge_append, show queuedCharge [w] = charge w by simp [queuedCharge]]
      omega
    · exact ⟨_, items, Nat.le_trans bound (by omega)⟩

theorem give_down_bound {out} (held : WireBound s.front s.wire s.wire_octets)
    (down : GiveDownRun aR cB s next out) :
    next.user = s.user ∧ WireBound next.front next.wire next.wire_octets := by
  obtain ⟨ws, items, bound⟩ := held
  cases down with
  | empty hf _ same =>
    subst next
    rw [hf] at bound
    exact ⟨rfl, ws, items, bound⟩
  | finish _ _ _ popped _ same | close _ _ _ popped _ same =>
    subst next
    obtain ⟨after, cost⟩ := pop_charge items popped
    exact ⟨rfl, _, after, cost.le.trans ((Nat.le_add_left _ _).trans bound)⟩
  | octetsWhole bytes content hf len size i debit _ _ _ popped _ same =>
    subst next
    rw [hf] at bound
    obtain ⟨after, cost⟩ := pop_charge items popped
    refine ⟨rfl, _, after, cost.le.trans ?_⟩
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
    refine ⟨rfl, ws, items, ?_⟩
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
