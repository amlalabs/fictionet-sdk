import IpLayer.Lemmas.Reassemble.Unplaced
import IpLayer.Top.PlacesTaken
import IpLayer.Lemmas.ExpireKey
import IpLayer.Lemmas.V6.Arrive.Keeps6

/-! # The table `v6.keep` leaves has the places it needs

The messages that wait past the ring still have theirs, whether the fragment was kept (`Next6.opened`) or its reassembly
ended (`Next6.ended`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {tables : HostConfig}
  {r r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} {entries : List (Key × Reassembly)}

theorem Next6.opened (next : Next6 mem tables r q.reasm r' entries) (slots : q.slots = r.count.val)
    (kept : q.taken ≤ q.slots) {cfg : HostConfig} {ch : Choices} {q' : Whole.State} {t position field : Nat}
    {p : List UInt8} {group : Bool} (step : Whole.Step cfg ch q (.frag6 t p group position field) q')
    (same : q'.reasm = entries := by rfl) : State.taken { q with reasm := entries } ≤ q.slots := by
  obtain ⟨-, -, -, -, -, entry, opened, last⟩ := step
  have keeps : entries = q.keep (.v6 (source6 p) (destination6 p) (fragId p position)) entry := by
    rw [← same]
    rcases last with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl
  refine taken_opened ?_ (by rw [slots, ← next.count]; exact IpLayerExpire.reasm_length_le next.inv) kept
  rw [keeps]
  unfold State.keep
  rcases opened with ⟨-, ⟨room, -⟩, -⟩ | ⟨_, here, -⟩
  · refine .inr ⟨room, ?_⟩
    split_ifs <;> simp
  · rw [ite_eq_left (List.any_eq_true.mpr ⟨_, here, by simp⟩), List.length_map]
    exact .inl le_rfl

theorem Next6.ended (next : Next6 mem tables r q.reasm r' entries) (sub : ∀ e ∈ entries, e ∈ q.reasm)
    (kept : q.taken ≤ q.slots) : State.taken { q with reasm := entries } ≤ q.slots :=
  (taken_fewer next.inv.pairwise sub).trans kept

end IpLayerV6
