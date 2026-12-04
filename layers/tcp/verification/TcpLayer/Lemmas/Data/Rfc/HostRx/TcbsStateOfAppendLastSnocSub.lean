import RfcFormTcpReading
import FictionetLayerTcp
import TcpProtoSpec.SackRecovery
import Pool
import Sockets.Spec.Core
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopDataRfc

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataRfcHostRx

variable {Message : Type}

private theorem current_append_last_at_end_rx (init : List (Inc Message)) (last : Inc Message) :
    current (init ++ [last]) ((init.map fun c => c.own).flatten.length + last.own.length) =
      some (last, last.carried ++ last.own) := by
  induction init with
  | nil => simp [current]
  | cons a t ih =>
    simp only [List.cons_append, List.map_cons, List.flatten_cons, List.length_append]
    cases t with
    | nil =>
      simp only [List.nil_append, List.map_nil, List.flatten_nil, List.length_nil, Nat.add_zero]
      unfold current
      have hge : ¬ (a.own.length + last.own.length < a.own.length) := by omega
      simp only [hge, ↓reduceIte, current]
      have hsub : a.own.length + last.own.length - a.own.length = last.own.length := by omega
      rw [hsub, List.take_length]
    | cons b t' =>
      simp only [List.cons_append, List.map_cons, List.flatten_cons, List.length_append] at ih ⊢
      unfold current
      have hge : ¬ (a.own.length + (b.own.length + (List.map (fun c => c.own) t').flatten.length) + last.own.length < a.own.length) := by omega
      simp only [hge, ↓reduceIte]
      have hsub : a.own.length + (b.own.length + (List.map (fun c => c.own) t').flatten.length) + last.own.length - a.own.length =
          (b.own.length + (List.map (fun c => c.own) t').flatten.length) + last.own.length := by omega
      rw [hsub]
      exact ih

theorem tcb_stateOf_last (init : List (Inc Message)) (last : Inc Message)
    (aw : Option (Lookup.Awaits Address)) (hend : ended last.proto = false)
    (hopen : phase last.agreed last.proto ≠ .start ∨
      listens last.log = false ∧ activeOpen last.log = true) :
    (stateOf (init ++ [last])
      ((init.map fun c => c.own).flatten.length + last.own.length) aw).tcbs = [last.pair] := by
  unfold stateOf
  rw [current_append_last_at_end_rx]
  change Lookup.Records.tcbs (if ended last.proto then { tcbs := [], listening := [] }
    else if phase last.agreed last.proto == .start then
      if listens last.log then _ else if activeOpen last.log then _ else _
    else _) = [last.pair]
  rcases hopen with hphase | ⟨hlisten, hactive⟩
  · simp [hend, hphase]
  · cases hp : phase last.agreed last.proto <;> simp [hend, hp, hlisten, hactive]

theorem tcbs_stateOf_append_last_snoc_sub_of_tcb
    (init : List (Inc Message)) (last : Inc Message)
    (ev : Ev Message) (aw : Option (Lookup.Awaits Address))
    (hopen : (stateOf (init ++ [last])
      ((init.map fun c => c.own).flatten.length + last.own.length) aw).tcbs = [last.pair]) :
    let n := (init.map fun c => c.own).flatten.length + last.own.length
    ∀ p, p ∈ (stateOf (init ++ [{ last with own := last.own ++ [ev] }]) (n + 1) aw).tcbs →
         p ∈ (stateOf (init ++ [last]) n aw).tcbs := by
  intro n p hp
  unfold stateOf at hp
  rw [current_append_last_snoc_end] at hp
  dsimp only at hp
  rw [hopen]
  split at hp
  · simp at hp
  · split at hp
    · split at hp
      · cases aw <;> simp at hp
      · split at hp
        · exact hp
        · simp at hp
    · exact hp

theorem tcbs_stateOf_append_last_snoc_sub (init : List (Inc Message)) (last : Inc Message)
    (ev : Ev Message) (aw : Option (Lookup.Awaits Address))
    (hend : ended last.proto = false) (hph : phase last.agreed last.proto ≠ .start) :
    let n := (init.map fun c => c.own).flatten.length + last.own.length
    ∀ p, p ∈ (stateOf (init ++ [{ last with own := last.own ++ [ev] }]) (n + 1) aw).tcbs →
         p ∈ (stateOf (init ++ [last]) n aw).tcbs := by
  exact tcbs_stateOf_append_last_snoc_sub_of_tcb init last ev aw
    (tcb_stateOf_last init last aw hend (.inl hph))

end TcpLayerTopDataRfcHostRx
