import TcpLayer.Inv.TopInv.RowDefs.EdgeSync
import TcpLayer.Lemmas.Emit.OfferedEdgeInv

/-! # The highest offered edge over one more event

* `maxOfferedEdge_quiet`: an event that offers no edge leaves the highest one; a segment sent, a
  segment not processed and a timer or path event offer none.
* `EdgeSync.offer`: an ACK of the peer moves SND.UNA to SEG.ACK and offers SEG.ACK + SEG.WND. The
  row raises `edge` to it, and takes the window when the segment is newer than the last update
  (RFC 9293 section 3.10.7.4). -/

open Aeneas Aeneas.Std
open TcpProtoSpec

set_option autoImplicit false

namespace TcpLayerEdge

open TcpLayerTopEmitOfferedEdgeInv (maxOfferedEdge_append laterEdge_none)

theorem maxOfferedEdge_quiet {a : Agreed} {p : List Event} {e : Event}
    (none : offeredEdge a (p, e) = none) : maxOfferedEdge a (p ++ [e]) = maxOfferedEdge a p := by
  rw [maxOfferedEdge_append, none, laterEdge_none]

/-- Only a received segment offers an edge. -/
theorem maxOfferedEdge_not_received {a : Agreed} {p : List Event} {e : Event}
    (other : ∀ r, e ≠ .received r) : maxOfferedEdge a (p ++ [e]) = maxOfferedEdge a p := by
  apply maxOfferedEdge_quiet
  cases e with
  | received r => exact absurd rfl (other r)
  | _ => rfl

/-- A segment that is not processed offers none. -/
theorem maxOfferedEdge_not_processed {a : Agreed} {p : List Event} {r : Rx}
    (other : r.d.action ≠ .process) :
    maxOfferedEdge a (p ++ [.received r]) = maxOfferedEdge a p := by
  apply maxOfferedEdge_quiet
  have no : (r.d.action == .process) = false := by simpa using other
  simp [offeredEdge, no]

/-- Before our SYN goes, no segment offers an edge: its ACK has nothing to acknowledge. -/
theorem maxOfferedEdge_no_syn {a : Agreed} {p : List Event} (unsent : ourSyns p = []) :
    maxOfferedEdge a p = none := by
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton q e ih =>
    have before : ourSyns q = [] := by
      simp only [ourSyns, txs, List.filterMap_append, List.map_append, List.filter_append,
        List.append_eq_nil_iff] at unsent ⊢
      exact unsent.1
    rw [maxOfferedEdge_quiet, ih before]
    have start := SendStream.iss_none_of_ourSyns_nil (a := a) q before
    cases e with
    | received r => simp [offeredEdge, start]
    | _ => rfl

/-- The later of two edges less than 2^31 apart is the larger one. -/
theorem laterEdge_ofNat {x y : Nat} (xy : x < y + 2147483648) (yx : y < x + 2147483648) :
    laterEdge (some (UInt32.ofNat x)) (some (UInt32.ofNat y)) = some (UInt32.ofNat (max x y)) := by
  have order : lt32 (UInt32.ofNat x) (UInt32.ofNat y) = true ↔ x < y := by
    rw [TcpProtoSpec.SendStream.lt32_iff]
    simp only [TcpProtoSpec.SendStream.u32_sub_toNat, TcpProtoSpec.SendStream.u32_ofNat_toNat]
    omega
  simp only [laterEdge]
  by_cases less : x < y
  · rw [ite_eq_left (order.mpr less), Nat.max_eq_right (by omega)]
  · rw [ite_eq_right (fun h => less (order.mp h)), Nat.max_eq_left (by omega)]

end TcpLayerEdge

namespace TcpLayerTopInv

/-- An ACK that moves SND.UNA from `una` to `ack` and offers `offered` octets from there. The
crossing SYN of a simultaneous open offers its window from SND.UNA, which stays. -/
theorem EdgeSync.offer {iss una wl2 window taken edge ack wl2' window' taken' edge' : U64}
    {wnd wnd' : Option (UInt32 × UInt32 × Nat)} {best : Option UInt32} {offered : Nat}
    (old : EdgeSync iss una wl2 window taken edge wnd best)
    (issUna : iss.val ≤ una.val) (base : 4294967296 ≤ una.val) (forward : una.val ≤ ack.val)
    (flight : ack.val ≤ una.val + 1073741826) (width : offered ≤ 1073725440)
    (raised : edge'.val = max edge.val (ack.val + offered))
    (update : ((iss.val < ack.val → wl2' = ack ∧ window'.val = offered) ∧ taken'.val = offered ∧
        ∃ s k, wnd' = some (s, k, offered)) ∨
      ((iss.val < una.val ∨ ack = una) ∧ wnd' = wnd ∧ wl2' = wl2 ∧ taken' = taken ∧
        window'.val = window.val - (ack.val - una.val))) :
    EdgeSync iss ack wl2' window' taken' edge' wnd'
      (laterEdge best (some (UInt32.ofNat ack.val + UInt32.ofNat offered))) := by
  have set : laterEdge best (some (UInt32.ofNat ack.val + UInt32.ofNat offered)) ≠ none := by
    cases best <;> exact Option.some_ne_none _
  have below : edge.val < una.val + 1073741824 := by
    by_cases h : best = none
    · have := (old.unset h).2; omega
    · exact old.edge_lt h
  refine ⟨fun h => absurd h set, ?_, ?_, fun _ => ?_, fun _ => by omega, fun _ => by omega, ?_, ?_⟩
  · rcases update with ⟨-, t, -⟩ | ⟨-, -, -, t, -⟩
    · omega
    · rw [t]; exact old.taken_le
  · intro w hw
    rcases update with ⟨-, t, s, k, h⟩ | ⟨-, same, -, t, -⟩
    · rw [h] at hw; obtain rfl := Option.some.inj hw; exact t.symm
    · rw [t]; exact old.taken_eq w (same ▸ hw)
  · rw [← UInt32.ofNat_add, raised]
    by_cases h : best = none
    · rw [h, Nat.max_eq_right (by have := (old.unset h).2; omega)]
      rfl
    · have := old.una_le h
      rw [old.best_eq h, TcpLayerEdge.laterEdge_ofNat (by omega) (by omega)]
  · intro some atIss
    rcases update with ⟨-, t, -⟩ | ⟨-, same, -, t, -⟩
    · omega
    · have unmoved : una = iss := UScalar.eq_of_val_eq (by rw [atIss] at forward; omega)
      have := old.first (same ▸ some) unmoved
      rw [atIss, ← unmoved, t]
      omega
  · intro acked
    rcases update with ⟨place, t, -⟩ | ⟨place, -, w, t, v⟩
    · obtain ⟨w, v⟩ := place acked
      rw [w]; omega
    · have := old.window_eq (by rcases place with h | h <;> [exact h; rwa [h] at acked])
      rw [w, t]
      omega

/-- Before the peer offers an edge, choosing the ISS and sending the SYN keep the fields. -/
theorem EdgeSync.of_unset {iss una wl2 window taken edge : U64} {best : Option UInt32}
    (free : best = none) (low : edge.val ≤ 4294967296) (small : taken.val ≤ 1073725440)
    (unacked : una.val ≤ iss.val) :
    EdgeSync iss una wl2 window taken edge none best :=
  ⟨fun _ => ⟨rfl, low⟩, small, (fun _ h => by cases h), fun h => absurd free h, fun h => absurd free h,
    fun h => absurd free h, fun h => absurd rfl h, fun h => by omega⟩

end TcpLayerTopInv
