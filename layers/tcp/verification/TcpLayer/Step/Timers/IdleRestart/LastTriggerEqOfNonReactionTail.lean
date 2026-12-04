import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Lemmas.Timers.IdleRestart.RestartAfterIdleFullFrame

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersIdleRestart

section StepFacts

private theorem drop_takeWhile_head_false {α : Type} (p : α → Bool) (l : List α)
    {x : α} {xs : List α} (hd : l.drop (l.takeWhile p).length = x :: xs) :
    p x = false := by
  induction l with
  | nil => simp at hd
  | cons a t ih =>
    cases ha : p a with
    | false =>
      simp only [List.takeWhile_cons, ha, Bool.false_eq_true, ↓reduceIte, List.length_nil,
        List.drop_zero, List.cons.injEq] at hd
      rw [← hd.1]; exact ha
    | true =>
      simp only [List.takeWhile_cons, ha, ↓reduceIte, List.length_cons, List.drop_succ_cons] at hd
      exact ih hd

private theorem lastTrigger_isNonReaction {M : Type} {tr : List (Entry M)} {j : Nat} {e : Entry M}
    (h : lastTrigger tr = some (j, e)) : e.isReaction = false := by
  have hlt : j < tr.length := lastTrigger_lt_of_eq_some h
  have hget_j : tr[j]? = some e := lastTrigger_getElem? h
  unfold lastTrigger at h
  change (if _ < tr.length then _ else none) = some (j, e) at h
  split at h
  · rename_i hnlt
    set tw := tr.reverse.takeWhile Entry.isReaction
    cases hget_tw : tr[tr.length - 1 - tw.length]? with
    | none =>
      change Option.map (fun x => (tr.length - 1 - tw.length, x)) tr[tr.length - 1 - tw.length]? = some (j, e) at h
      rw [hget_tw] at h
      cases h
    | some y =>
      change Option.map (fun x => (tr.length - 1 - tw.length, x)) tr[tr.length - 1 - tw.length]? = some (j, e) at h
      rw [hget_tw] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨hjeq, rfl⟩
      have hne : tr.reverse.drop tw.length ≠ [] := by
        intro hemp
        have := congrArg List.length hemp
        simp only [List.length_drop, List.length_reverse, List.length_nil] at this
        omega
      cases hdrop : tr.reverse.drop tw.length with
      | nil => exact absurd hdrop hne
      | cons x xs =>
        have hfalse := drop_takeWhile_head_false Entry.isReaction tr.reverse hdrop
        have h1 : tr.reverse[tw.length]? = some x := by
          have := congrArg List.head? hdrop
          rw [List.head?_drop] at this
          simpa using this
        have hget : tr[tr.length - 1 - tw.length]? = some x := by
          rw [List.getElem?_reverse hnlt] at h1
          simpa [Nat.sub_sub] using h1
        rw [hget_tw] at hget
        obtain rfl := Option.some.inj hget
        exact hfalse
  · cases h

private theorem lastTrigger_eq_of_nonReaction_tail {M : Type} {tr : List (Entry M)}
    {i : Nat} {e : Entry M} (hi : i < tr.length) (hget : tr[i]? = some e)
    (hnr : e.isReaction = false) (htail : ∀ x ∈ tr.drop (i + 1), x.isReaction = true) :
    lastTrigger tr = some (i, e) := by
  have hsplit : tr = tr.take i ++ e :: tr.drop (i + 1) := by
    have h1 := (List.take_append_drop i tr).symm
    have h2 : tr.drop i = tr[i] :: tr.drop (i + 1) := List.drop_eq_getElem_cons hi
    have h3 : tr[i] = e := Option.some.inj (by rw [← hget, List.getElem?_eq_getElem hi])
    rwa [h2, h3] at h1
  have htw : tr.reverse.takeWhile Entry.isReaction = (tr.drop (i + 1)).reverse := by
    conv_lhs => rw [hsplit]
    rw [List.reverse_append, List.reverse_cons, List.append_assoc, List.takeWhile_append]
    have hall : (tr.drop (i + 1)).reverse.takeWhile Entry.isReaction = (tr.drop (i + 1)).reverse :=
      takeWhile_eq_self_of_all Entry.isReaction _ (fun x hx => htail x (List.mem_reverse.mp hx))
    rw [hall]
    simp only [↓reduceIte, List.singleton_append, List.takeWhile_cons, hnr,
      Bool.false_eq_true, List.append_nil]
  have htw_len : (tr.reverse.takeWhile Entry.isReaction).length = tr.length - (i + 1) := by
    rw [htw, List.length_reverse, List.length_drop]
  unfold lastTrigger
  change (if hlt : (tr.reverse.takeWhile Entry.isReaction).length < tr.length then _ else none) = some (i, e)
  split
  · simp only [htw_len, show tr.length - 1 - (tr.length - (i + 1)) = i by omega, hget]; rfl
  · omega

end StepFacts
end TcpLayerTopTimersIdleRestart
