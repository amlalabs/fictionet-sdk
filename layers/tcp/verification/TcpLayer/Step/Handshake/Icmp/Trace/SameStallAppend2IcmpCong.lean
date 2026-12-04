import TcpProtoSpec.Progress
import TcpProtoSpec.WireRoundTrip
import RfcFormTcpHost
import TcpLayer.Lemmas.Handshake.Icmp.Trace.ValidTraceUntimedSnocClosedAbort

open TcpProtoSpec
open TcpLayerTopHandshakeUserTrace
open TcpLayerTopHandshakeReclaim

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeIcmpTrace

theorem sameStall_append2_icmp_report {M : Type} (a : Agreed) (tr : List (Entry M))
    (t : Nat) (ie : IcmpError M) (r : Report) (y : UInt32) (k : Nat)
    (hs : sameStall a tr y k tr.length) :
    sameStall a (tr ++ [.icmp t ie, .report t r]) y k (tr ++ [Entry.icmp t ie, Entry.report t r]).length := by
  have hlen : (tr ++ [Entry.icmp t ie, Entry.report t r]).length = tr.length + 2 := by simp
  have hp_ge : ∀ l, tr.length ≤ l → proj ((tr ++ [Entry.icmp t ie, Entry.report t r]).take l) = proj tr := by
    intro l hl
    by_cases h1 : l = tr.length
    · subst h1; rw [take_append2_le _ _ _ (Nat.le_refl _), List.take_length]
    · by_cases h2 : l = tr.length + 1
      · subst h2
        have htk : (tr ++ [Entry.icmp t ie, Entry.report t r]).take (tr.length + 1) = tr ++ [.icmp t ie] := by
          rw [List.take_append]; simp
        rw [htk]; unfold proj; simp [List.filterMap_append, Entry.event?]
      · have htk : (tr ++ [Entry.icmp t ie, Entry.report t r]).take l = tr ++ [.icmp t ie, .report t r] :=
          List.take_of_length_le (by simp; omega)
        rw [htk, proj_append2_icmp_report]
  have htake_full : proj ((tr ++ [Entry.icmp t ie, Entry.report t r]).take (tr.length + 2)) = proj tr :=
    hp_ge (tr.length + 2) (by omega)
  have htake_old : proj (tr.take tr.length) = proj tr := by rw [List.take_length]
  rcases hs with ⟨hklt, h1, h2⟩
  rw [hlen]
  refine ⟨by omega, fun l hkl hlj => ?_, fun l rx m hkl hlj hget hack hact => ?_⟩
  · rw [htake_full]
    by_cases hlt : l ≤ tr.length
    · rw [take_append2_le _ _ _ hlt]
      simpa [htake_old] using h1 l hkl hlt
    · rw [hp_ge l (by omega)]
      simpa [htake_old] using h1 tr.length (by omega) (Nat.le_refl _)
  · have hlt : l < tr.length := lt_of_getElem?_append2_ne hget (by intro h; cases h) (by intro h; cases h)
    rw [getElem?_append2_lt hlt] at hget
    rw [take_append2_le _ _ _ (by omega), take_append2_le _ _ _ (by omega)]
    exact h2 l rx m hkl hlt hget hack hact

theorem sameStall_append2_icmp_cong {M : Type} (a : Agreed) (tr : List (Entry M))
    (t : Nat) (ie : IcmpError M) (c : CongestionVars) (y : UInt32) (k : Nat)
    (hs : sameStall a tr y k tr.length) :
    sameStall a (tr ++ [.icmp t ie, .congestion t c]) y k (tr ++ [Entry.icmp t ie, Entry.congestion t c]).length := by
  have hlen : (tr ++ [Entry.icmp t ie, Entry.congestion t c]).length = tr.length + 2 := by simp
  have hp_ge : ∀ l, tr.length ≤ l → proj ((tr ++ [Entry.icmp t ie, Entry.congestion t c]).take l) = proj tr := by
    intro l hl
    by_cases h1 : l = tr.length
    · subst h1; rw [take_append2_le _ _ _ (Nat.le_refl _), List.take_length]
    · by_cases h2 : l = tr.length + 1
      · subst h2
        have htk : (tr ++ [Entry.icmp t ie, Entry.congestion t c]).take (tr.length + 1) = tr ++ [.icmp t ie] := by
          rw [List.take_append]; simp
        rw [htk]; unfold proj; simp [List.filterMap_append, Entry.event?]
      · have htk : (tr ++ [Entry.icmp t ie, Entry.congestion t c]).take l = tr ++ [.icmp t ie, .congestion t c] :=
          List.take_of_length_le (by simp; omega)
        rw [htk, proj_append2_icmp_cong]
  have htake_full : proj ((tr ++ [Entry.icmp t ie, Entry.congestion t c]).take (tr.length + 2)) = proj tr :=
    hp_ge (tr.length + 2) (by omega)
  have htake_old : proj (tr.take tr.length) = proj tr := by rw [List.take_length]
  rcases hs with ⟨hklt, h1, h2⟩
  rw [hlen]
  refine ⟨by omega, fun l hkl hlj => ?_, fun l rx m hkl hlj hget hack hact => ?_⟩
  · rw [htake_full]
    by_cases hlt : l ≤ tr.length
    · rw [take_append2_le _ _ _ hlt]
      simpa [htake_old] using h1 l hkl hlt
    · rw [hp_ge l (by omega)]
      simpa [htake_old] using h1 tr.length (by omega) (Nat.le_refl _)
  · have hlt : l < tr.length := lt_of_getElem?_append2_ne hget (by intro h; cases h) (by intro h; cases h)
    rw [getElem?_append2_lt hlt] at hget
    rw [take_append2_le _ _ _ (by omega), take_append2_le _ _ _ (by omega)]
    exact h2 l rx m hkl hlt hget hack hact

end TcpLayerTopHandshakeIcmpTrace
