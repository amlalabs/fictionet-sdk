import DnsEngine.Effect.DomainNames.CaseEqual
import DnsEngine.Effect.Message.Octet
import DnsEngine.Effect.Zones.Below
import DnsEngine.Effect.Zones.Labels
import DnsEngine.Effect.Zones.SameLabel
import DnsEngine.Effect.Zones.SameName
import DnsEngine.Effect.Zones.Skip
import DnsEngine.Lemmas.Names.Wire

/-! # Reading a name returns whatever octets are there

These functions stay inside the octets they are given. So they return from any place, and not only from the start of a valid name. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Zones
open DnsNameWire (usize_at)

namespace DnsEngineNames
variable (x y : Slice U8)

theorem same_label_returns (here there : Usize) : ∃ same, zones.same_label x here y there = ok same := by
  suffices ∃ same, SameLabel x here y there same from this.imp fun _ => (same_label_effect ..).mpr
  by_cases inX : here.val < x.length
  swap
  · exact ⟨_, .outX (by omega)⟩
  by_cases inY : there.val < y.length
  swap
  · exact ⟨_, .outY inX (by omega)⟩
  have read := List.getElem?_eq_getElem inX
  by_cases fitsX : here.val + 1 + (x.val[here.val]'inX).val ≤ x.length
  swap
  · exact ⟨_, .longX read inY (by omega)⟩
  by_cases fitsY : there.val + 1 + (x.val[here.val]'inX).val ≤ y.length
  swap
  · exact ⟨_, .longY read inY fitsX (by omega)⟩
  exact ⟨_, .compare read fitsX fitsY (Slice.from_val _ (by simp only [List.length_take]; scalar_tac))
    (Slice.from_val _ (by simp only [List.length_take]; scalar_tac)) (DnsEffect.DomainNames.case_equal_eq _ _)⟩

private theorem same_name_walk (here there : Usize) : ∃ same, SameName x y here there same := by
  by_cases inX : here.val < x.length
  swap
  · exact ⟨_, .outX (by omega)⟩
  have read := List.getElem?_eq_getElem inX
  by_cases inY : there.val < y.length
  swap
  · exact ⟨_, .outY read (by omega)⟩
  have readY := List.getElem?_eq_getElem inY
  by_cases tags : y.val[there.val]'inY = x.val[here.val]'inX
  swap
  · exact ⟨_, .differ read readY tags⟩
  rw [tags] at readY
  by_cases root : x.val[here.val]'inX = 0#u8
  · rw [root] at read readY
    exact ⟨_, .root read readY⟩
  obtain ⟨same, label⟩ := same_label_returns x y here there
  cases same with
  | false => exact ⟨_, .labelDiffer read readY root label⟩
  | true =>
  cases (same_label_effect ..).mp label with
  | compare read' fitsX fitsY =>
  rw [read, Option.some.injEq] at read'
  rw [← read'] at fitsX fitsY
  obtain ⟨next, isNext⟩ := usize_at (here.val + (x.val[here.val]'inX).val + 1) (by scalar_tac)
  obtain ⟨next', isNext'⟩ := usize_at (there.val + (x.val[here.val]'inX).val + 1) (by scalar_tac)
  exact (same_name_walk next next').imp fun _ => .label read readY root label isNext isNext'
termination_by x.length - here.val
decreasing_by omega

theorem same_name_returns (a b : Usize) : ∃ same, zones.same_name x a y b = ok same :=
  (same_name_walk x y a b).imp fun _ => (same_name_effect ..).mpr

/-- The labels at `here` can be counted, and each of them can be gone past. `count` labels came before. -/
private theorem labels_walk (room : x.length + 256 ≤ Usize.max) (here count : Usize) (few : count.val + (x.length - here.val) ≤ x.length) :
    ∃ labels, Labels x here count labels ∧
      ∀ most k : Usize, most.val + count.val ≤ labels.val + k.val → ∃ rest, Skip x most here k rest := by
  by_cases inside : here.val < x.length
  swap
  · exact ⟨_, .past (by omega), fun _ _ enough => ⟨_, .done (by omega)⟩⟩
  have read := List.getElem?_eq_getElem inside
  by_cases root : x.val[here.val]'inside = 0#u8
  · rw [root] at read
    exact ⟨_, .root read, fun _ _ enough => ⟨_, .done (by omega)⟩⟩
  obtain ⟨next, isNext⟩ := usize_at (here.val + (x.val[here.val]'inside).val + 1) (by scalar_tac)
  obtain ⟨count', isCount⟩ := usize_at (count.val + 1) (by scalar_tac)
  obtain ⟨labels, walk, skips⟩ := labels_walk room next count' (by omega)
  refine ⟨labels, .label read root isNext isCount walk, fun most k enough => ?_⟩
  by_cases fewer : k.val < most.val
  swap
  · exact ⟨_, .done (by omega)⟩
  obtain ⟨k', isK⟩ := usize_at (k.val + 1) (by scalar_tac)
  exact (skips most k' (by omega)).imp fun _ => .label fewer (DnsEffect.Message.octet_of_lt inside) isNext isK
termination_by x.length - here.val
decreasing_by omega

theorem labels_returns (room : x.length + 256 ≤ Usize.max) (a : Usize) : ∃ labels, zones.labels x a = ok labels :=
  let ⟨labels, walk, _⟩ := labels_walk x room a 0#usize (by simp)
  ⟨labels, (labels_effect ..).mpr walk⟩

/-- `below` returns if the labels of the name above can be counted. -/
theorem below_returns {x y : Slice U8} (room : x.length + 256 ≤ Usize.max) (a : Usize) {b theirs : Usize}
    (labels : zones.labels y b = ok theirs) : ∃ below, zones.below x a y b = ok below := by
  obtain ⟨mine, walk, skips⟩ := labels_walk x room a 0#usize (by simp)
  have mineLabels := (labels_effect ..).mpr walk
  by_cases enough : theirs.val ≤ mine.val
  swap
  · exact ⟨_, (below_effect ..).mpr (.fewer mineLabels labels (by omega))⟩
  obtain ⟨excess, isExcess⟩ := usize_at (mine.val - theirs.val) (by scalar_tac)
  obtain ⟨start, skip⟩ := skips excess 0#usize (by simp; omega)
  exact (same_name_returns x y start b).imp fun _ same =>
    (below_effect ..).mpr (.compare mineLabels labels enough isExcess ((skip_effect ..).mpr skip) same)

end DnsEngineNames
