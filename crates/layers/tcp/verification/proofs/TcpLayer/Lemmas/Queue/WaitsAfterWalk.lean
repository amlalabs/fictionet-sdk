import TcpLayer.Lemmas.Queue.ChooseLenQueue
import TcpLayer.Effect.Tcp.ChooseOwing
import TcpLayer.Effect.Tcp.QueueOwedRing
import TcpLayer.Lemmas.Timers.ColdWalk.Run

/-! # A choice of nothing asked the rows while every reply waited

The walk over the rows only puts replies behind the others, so a reply that
might go before it still may after it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv (OwedRing owedAt)

set_option autoImplicit false

namespace TcpLayerQueue

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
    mem.coreconvertAsMutSelf_OwedSliceOwedInst} {s s' : Tcp M Bf Rn Rw Ow} {eff : U64}

/-- `t` owes each reply of `s` in its place. -/
structure PlacesKept (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
    mem.coreconvertAsMutSelf_OwedSliceOwedInst) (s t : Tcp M Bf Rn Rw Ow) : Prop where
  ring : OwedRing lw t
  len : s.owed_len.val ≤ t.owed_len.val
  places : ∀ nth < s.owed_len.val, owedAt lw t nth = owedAt lw s nth

theorem placesKept_owed_only : OwedOnly mem (PlacesKept lw s) where
  frame := fun a b kept owed start len _ =>
    ⟨(queue_owed_only lw).frame a b kept.ring owed start len ‹_›, len ▸ kept.len,
      fun nth below => by rw [← kept.places nth below, owedAt, owedAt, owed, start]⟩
  owe := fun {a b _ _ _ _ _ _ _} run kept => by
    have queued {owed r} (q : TcpEffect.QueueOwedRun mem a owed r) : PlacesKept lw s r.2 :=
      have put := TcpEffect.Tcp.queue_owed_spec kept.ring ((TcpEffect.queue_owed_effect mem _ _ _).mpr q)
      ⟨put.ring, kept.len.trans (by have := put.len; omega), fun nth below =>
        (put.places nth (below.trans_le kept.len)).trans (kept.places nth below)⟩
    rcases (TcpEffect.owe_with_ts_effect mem a _ _ _ _ _ _ _ b).mp run with _ | _ | ⟨_, q⟩ | ⟨_, q⟩
    · exact kept
    · exact ⟨⟨kept.ring.start_lt, kept.ring.len_le⟩, kept.len, kept.places⟩
    all_goals exact queued q

/-- When nothing was chosen, every reply waited before the rows were asked too. -/
theorem asked_while_waiting (ring : OwedRing lw s) (run : TcpEffect.OwingRun mem s eff none s') :
    ∃ waiting walked, TcpEffect.NextOwedRun mem s none waiting ∧
      Tcp.choose_rows_cold mem waiting eff false = ok (none, walked) ∧
      TcpEffect.NextOwedRun mem walked none s' := by
  cases run with
  | after asked walk again =>
    cases asked with
    | wait passed all => exact ⟨_, _, .wait passed all, walk, again⟩
    | @chosen behind reply below passed alone read =>
      have here := TcpEffect.Tcp.owedAt_of_owed_at ring below read
      have frame := TcpLayerColdWalk.frame_of_run walk
      have ring₁ : OwedRing lw { s with owed_behind := behind, prepared := .Reset } := ⟨ring.start_lt, ring.len_le⟩
      have kept := choose_rows_cold_keeps placesKept_owed_only _ _ _ _ _
        (⟨ring₁, le_rfl, fun _ _ => rfl⟩ : PlacesKept lw _ _) walk
      cases again with
      | wait over all =>
        have follows := over.follow _ frame.chosen.le
          ((show _ < _ from below).trans_le (frame.owed_ge.trans (Nat.le_of_not_lt all)))
        obtain ⟨_, asked, means⟩ := TcpEffect.Tcp.follows_same_path_spec kept.ring
          (below.trans_le frame.owed_ge) ((kept.places _ below).trans here)
        obtain ⟨earlier, lt, other, at_, same⟩ := means.mp (Library.ok_inj (asked.symm.trans follows))
        obtain ⟨_, asked, means⟩ := TcpEffect.Tcp.follows_same_path_spec (mem := mem)
          (s := { s with owed_behind := behind }) ⟨ring.start_lt, ring.len_le⟩ below here
        obtain rfl := Library.ok_inj (alone.symm.trans asked)
        exact absurd (means.mpr ⟨earlier, lt, other,
          (kept.places _ (lt.trans below)).symm.trans at_, same⟩) Bool.false_ne_true

end TcpLayerQueue
