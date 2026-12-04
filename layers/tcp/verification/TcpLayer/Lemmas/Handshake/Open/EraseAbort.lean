import TcpLayer.Lemmas.Handshake.Arrive.Base
import TcpLayer.Lemmas.Handshake.Conn.Ops
import TcpLayer.Step.Handshake.StatusSet.Status
import TcpLayer.Step.Handshake.StatusSet.Set
import TcpLayer.Step.Handshake.StatusSet.Challenge
import TcpLayer.Lemmas.Handshake.OnTime
import TcpLayer.Lemmas.Handshake.Open.Listen
import TcpLayer.Lemmas.Data.RelOnTime
import Endpoints

/-! # TcpLayerTopHandshakeOpen: eraseFirstAbort list helpers -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs
open TcpLayerTopHandshakeConnOps
open TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeTrace
open TcpLayerTopHandshakeHostLog
open TcpLayerTopHandshakeOnTime
open TcpLayerTopHandshakeStatusSet
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeOpen
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

/-! ## `eraseFirstAbort` list helpers for `step_flush_row_reset_owed` -/

theorem find?_of_mem_nodup {α : Type} (xs : List (Nat × α)) (nm : Nat) (v : α)
    (hnd : (xs.map Prod.fst).Nodup) (hmem : (nm, v) ∈ xs) :
    xs.find? (fun p => p.1 == nm) = some (nm, v) := by
  induction xs with
  | nil => cases hmem
  | cons p rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with rfl | hr
    · simp
    · have hne : p.1 ≠ nm := fun heq => hnd.1 (heq ▸ List.mem_map.mpr ⟨(nm, v), hr, rfl⟩)
      have hbf : (p.1 == nm) = false := beq_eq_false_iff_ne.mpr hne
      simp only [List.find?_cons, hbf]
      exact ih hnd.2 hr

theorem mem_eraseFirstAbort_iff (xs : List (Nat × QueuedReply)) (nm : Nat)
    (hnd : (xs.map Prod.fst).Nodup) (q : Nat × QueuedReply) :
    q ∈ eraseFirstAbort nm xs ↔ q ∈ xs ∧ q.1 ≠ nm := by
  induction xs with
  | nil => simp [eraseFirstAbort]
  | cons p rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    unfold eraseFirstAbort
    by_cases hpe : p.1 = nm
    · simp only [beq_iff_eq, hpe, ↓reduceIte]
      constructor
      · intro hq
        refine ⟨List.mem_cons_of_mem _ hq, fun hqn => hnd.1 ?_⟩
        rw [hpe]; exact List.mem_map.mpr ⟨q, hq, hqn⟩
      · rintro ⟨hq, hne⟩
        rcases List.mem_cons.mp hq with rfl | hr
        · exact False.elim (hne hpe)
        · exact hr
    · simp only [beq_iff_eq, hpe, ↓reduceIte, List.mem_cons]
      rw [ih hnd.2]
      constructor
      · rintro (rfl | ⟨hr, hne⟩)
        · exact ⟨Or.inl rfl, hpe⟩
        · exact ⟨Or.inr hr, hne⟩
      · rintro ⟨rfl | hr, hne⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hr, hne⟩

theorem nodup_eraseFirstAbort (xs : List (Nat × QueuedReply)) (nm : Nat)
    (hnd : (xs.map Prod.fst).Nodup) :
    ((eraseFirstAbort nm xs).map Prod.fst).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons p rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    unfold eraseFirstAbort
    by_cases hpe : p.1 = nm
    · simp only [beq_iff_eq, hpe, ↓reduceIte]; exact hnd.2
    · simp only [beq_iff_eq, hpe, ↓reduceIte, List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => hnd.1 ?_, ih hnd.2⟩
      obtain ⟨q, hq, hqf⟩ := List.mem_map.mp hmem
      have hqr := ((mem_eraseFirstAbort_iff rest nm hnd.2 q).mp hq).1
      exact List.mem_map.mpr ⟨q, hqr, hqf⟩

end TcpLayerTopHandshakeOpen
