module

public import DomainNamesProofs.Lemmas.Syntax
public import DomainNamesProofs.Lemmas.MatchFacts

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow
open fictionet_proto_domain_names

namespace DomainNameMatch

set_option backward.isDefEq.respectTransparency false

theorem certificate_label_match_spec (p r : Slice U8) (i last j stop : Usize)
    (hp : i.val ≤ last.val ∧ last.val ≤ p.val.length)
    (hr : j.val ≤ stop.val ∧ stop.val ≤ r.val.length) :
    fictionet_proto_domain_names.certificate_label_match p r i last j stop =
      ok (DomainNameMatchFacts.labelMatch (i.val == 0)
        ((p.val.drop i.val).take (last.val - i.val))
        ((r.val.drop j.val).take (stop.val - j.val))) := by
  obtain ⟨size, hs, hsv⟩ : ∃ size, last - i = ok size ∧ size.val = last.val - i.val := by
    have hh := Usize.sub_spec (x := last) (y := i) (by scalar_tac)
    cases he : last - i <;> simp_all
  obtain ⟨left, hl, hlv⟩ : ∃ left,
      core.slice.index.SliceIndexRangeUsizeSlice.index { start := i, «end» := last } p = ok left ∧
      left.val = (p.val.drop i.val).take (last.val - i.val) := by
    have hh := core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
      (α := U8) { start := i, «end» := last } p (by scalar_tac) (by scalar_tac)
    cases he : core.slice.index.SliceIndexRangeUsizeSlice.index
        { start := i, «end» := last } p <;> simp_all
    rfl
  obtain ⟨right, hh, hhv⟩ : ∃ right,
      core.slice.index.SliceIndexRangeUsizeSlice.index { start := j, «end» := stop } r = ok right ∧
      right.val = (r.val.drop j.val).take (stop.val - j.val) := by
    have hidx := core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
      (α := U8) { start := j, «end» := stop } r (by scalar_tac) (by scalar_tac)
    cases he : core.slice.index.SliceIndexRangeUsizeSlice.index
        { start := j, «end» := stop } r <;> simp_all
    rfl
  have hlen : ((p.val.drop i.val).take (last.val - i.val)).length = last.val - i.val := by
    simp only [List.length_take, List.length_drop]
    omega
  have hz : decide (i = 0#usize) = (i.val == 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, beq_iff_eq]
    scalar_tac
  have hbyte : Wire.byte 42 = 42#u8 := rfl
  unfold fictionet_proto_domain_names.certificate_label_match
  simp only [hs, bind_ok]
  by_cases hd : last.val - i.val = 1
  · have hd' : size = 1#usize := by scalar_tac
    have hi : i.val < p.val.length := by omega
    have hx : Slice.index_usize p i = ok p.val[i.val] := by
      have hidx := Slice.index_usize_spec p i hi
      cases he : Slice.index_usize p i <;> simp_all
    have hpview : (p.val.drop i.val).take (last.val - i.val) = [p.val[i.val]] := by
      rw [hd, List.drop_eq_getElem_cons hi]
      rfl
    have hstar : (p.val[i.val] = 42#u8) ↔ [p.val[i.val]] = [Wire.byte 42] := by
      simp [hbyte]
    simp only [hd', ↓reduceIte, hx, bind_ok]
    by_cases hc : p.val[i.val] = 42#u8
    · simp only [hc, ↓reduceIte, hz, DomainNameMatchFacts.labelMatch, hpview,
        hbyte, beq_self_eq_true]
    · have hc' : [p.val[i.val]] ≠ [Wire.byte 42] := fun he => hc (hstar.mpr he)
      simp only [hc, ↓reduceIte, Slice.index_SliceIndexRangeUsizeSliceInst, hl, hh,
        DomainNameProofs.case_equal_spec, bind_ok, hlv, hhv,
        DomainNameMatchFacts.labelMatch, hpview, beq_eq_false_iff_ne.mpr hc',
        Bool.false_eq_true]
  · have hd' : size ≠ 1#usize := by scalar_tac
    have hn : (p.val.drop i.val).take (last.val - i.val) ≠ [Wire.byte 42] := by
      intro he
      have hlength := congrArg List.length he
      simp only [hlen, List.length_singleton] at hlength
      exact hd hlength
    simp only [hd', ↓reduceIte, Slice.index_SliceIndexRangeUsizeSliceInst, hl, hh,
      DomainNameProofs.case_equal_spec, bind_ok, hlv, hhv, DomainNameMatchFacts.labelMatch,
      beq_eq_false_iff_ne.mpr hn, Bool.false_eq_true]

theorem certificate_name_match_loop_body_spec (p r : Slice U8) (i j : Usize)
    (hi : i.val ≤ p.val.length) (hj : j.val ≤ r.val.length) :
    ∃ last stop,
      last.val = i.val + ((p.val.drop i.val).takeWhile (fun b => b.val != 46)).length ∧
      stop.val = j.val + ((r.val.drop j.val).takeWhile (fun b => b.val != 46)).length ∧
      fictionet_proto_domain_names.certificate_name_match_loop.body p r i j =
        if DomainNameMatchFacts.labelMatch (i.val == 0)
            ((p.val.drop i.val).takeWhile (fun b => b.val != 46))
            ((r.val.drop j.val).takeWhile (fun b => b.val != 46)) then
          if last = Slice.len p then ok (done (decide (stop = Slice.len r)))
          else if stop = Slice.len r then ok (done false)
          else do
            let next ← last + 1#usize
            let other ← stop + 1#usize
            ok (cont (next, other))
        else ok (done false) := by
  obtain ⟨last, hl, hlv0⟩ := DomainNameSyntax.boundary_spec p i 46#u8
  obtain ⟨stop, hs, hsv0⟩ := DomainNameSyntax.boundary_spec r j 46#u8
  have hlv : last.val = i.val +
      ((p.val.drop i.val).takeWhile (fun b => b.val != 46)).length := by simpa using hlv0
  have hsv : stop.val = j.val +
      ((r.val.drop j.val).takeWhile (fun b => b.val != 46)).length := by simpa using hsv0
  have hpLength := (List.takeWhile_prefix (fun b : U8 => b.val != 46)
    (l := p.val.drop i.val)).length_le
  have hrLength := (List.takeWhile_prefix (fun b : U8 => b.val != 46)
    (l := r.val.drop j.val)).length_le
  have hpBounds : i.val ≤ last.val ∧ last.val ≤ p.val.length := by
    simp only [List.length_drop] at hpLength
    omega
  have hrBounds : j.val ≤ stop.val ∧ stop.val ≤ r.val.length := by
    simp only [List.length_drop] at hrLength
    omega
  have hpView : (p.val.drop i.val).take (last.val - i.val) =
      (p.val.drop i.val).takeWhile (fun b => b.val != 46) := by
    have hn : last.val - i.val = ((p.val.drop i.val).takeWhile (fun b => b.val != 46)).length := by omega
    rw [hn]
    exact (List.prefix_iff_eq_take.mp (List.takeWhile_prefix _)).symm
  have hrView : (r.val.drop j.val).take (stop.val - j.val) =
      (r.val.drop j.val).takeWhile (fun b => b.val != 46) := by
    have hn : stop.val - j.val = ((r.val.drop j.val).takeWhile (fun b => b.val != 46)).length := by omega
    rw [hn]
    exact (List.prefix_iff_eq_take.mp (List.takeWhile_prefix _)).symm
  refine ⟨last, stop, hlv, hsv, ?_⟩
  simp only [fictionet_proto_domain_names.certificate_name_match_loop.body, hl, hs, bind_ok,
    certificate_label_match_spec p r i last j stop hpBounds hrBounds, hpView, hrView]

theorem certificate_name_match_loop_spec (p r : Slice U8) (i j : Usize)
    (hi : i.val ≤ p.val.length) (hj : j.val ≤ r.val.length) :
    fictionet_proto_domain_names.certificate_name_match_loop p r i j =
      ok (DomainNameMatchFacts.namesMatch (i.val == 0)
        (DomainNames.labels (p.val.drop i.val)) (DomainNames.labels (r.val.drop j.val))) := by
  generalize hk : p.val.length - i.val = k
  induction k using Nat.strong_induction_on generalizing i j with
  | _ k ih =>
    obtain ⟨last, stop, hlv, hsv, hb⟩ := certificate_name_match_loop_body_spec p r i j hi hj
    have hpLength := (List.takeWhile_prefix (fun b : U8 => b.val != 46)
      (l := p.val.drop i.val)).length_le
    have hrLength := (List.takeWhile_prefix (fun b : U8 => b.val != 46)
      (l := r.val.drop j.val)).length_le
    have hpBounds : i.val ≤ last.val ∧ last.val ≤ p.val.length := by
      simp only [List.length_drop] at hpLength
      omega
    have hrBounds : j.val ≤ stop.val ∧ stop.val ≤ r.val.length := by
      simp only [List.length_drop] at hrLength
      omega
    rw [fictionet_proto_domain_names.certificate_name_match_loop, loop]
    dsimp only
    rw [hb, DomainNameMatchFacts.namesMatch_text_step]
    by_cases hc : DomainNameMatchFacts.labelMatch (i.val == 0)
        ((p.val.drop i.val).takeWhile (fun b => b.val != 46))
        ((r.val.drop j.val).takeWhile (fun b => b.val != 46)) = true
    · simp only [hc, ↓reduceIte, Bool.true_and]
      by_cases hpEnd : last = Slice.len p
      · have hlast : last.val = p.val.length := by scalar_tac
        have hpFull : ¬ ((p.val.drop i.val).takeWhile (fun b => b.val != 46)).length <
            (p.val.drop i.val).length := by simp only [List.length_drop]; omega
        have he : (stop = Slice.len r) ↔
            ((r.val.drop j.val).takeWhile (fun b => b.val != 46)).length =
              (r.val.drop j.val).length := by
          constructor
          · intro he
            have hstop : stop.val = r.val.length := by scalar_tac
            simp only [List.length_drop]
            omega
          · intro he
            apply UScalar.eq_of_val_eq
            simp only [List.length_drop] at he
            scalar_tac
        simp only [hpEnd, hpFull, ↓reduceIte, bind_ok, he]
      · have hlast : last.val < p.val.length := by
          have hn : last.val ≠ p.val.length := by
            intro he
            exact hpEnd (UScalar.eq_of_val_eq (by scalar_tac))
          omega
        have hpMore : ((p.val.drop i.val).takeWhile (fun b => b.val != 46)).length <
            (p.val.drop i.val).length := by simp only [List.length_drop]; omega
        simp only [hpEnd, hpMore, ↓reduceIte]
        by_cases hrEnd : stop = Slice.len r
        · have hstop : stop.val = r.val.length := by scalar_tac
          have hrFull : ¬ ((r.val.drop j.val).takeWhile (fun b => b.val != 46)).length <
              (r.val.drop j.val).length := by simp only [List.length_drop]; omega
          simp only [hrEnd, hrFull, ↓reduceIte, bind_ok]
        · have hstop : stop.val < r.val.length := by
            have hn : stop.val ≠ r.val.length := by
              intro he
              exact hrEnd (UScalar.eq_of_val_eq (by scalar_tac))
            omega
          have hrMore : ((r.val.drop j.val).takeWhile (fun b => b.val != 46)).length <
              (r.val.drop j.val).length := by simp only [List.length_drop]; omega
          simp only [hrEnd, hrMore, ↓reduceIte]
          obtain ⟨next, hn, hnv⟩ : ∃ next, last + 1#usize = ok next ∧ next.val = last.val + 1 := by
            have hs := Usize.add_spec (x := last) (y := 1#usize) (by scalar_tac)
            cases he : last + 1#usize <;> simp_all
          obtain ⟨other, ho, hov⟩ : ∃ other, stop + 1#usize = ok other ∧ other.val = stop.val + 1 := by
            have hs := Usize.add_spec (x := stop) (y := 1#usize) (by scalar_tac)
            cases he : stop + 1#usize <;> simp_all
          simp only [hn, ho, bind_ok]
          rw [← fictionet_proto_domain_names.certificate_name_match_loop,
            ih (p.val.length - next.val) (by omega) next other (by omega) (by omega) rfl]
          have hpDrop : (p.val.drop i.val).drop
              (((p.val.drop i.val).takeWhile (fun b => b.val != 46)).length + 1) =
                p.val.drop next.val := by
            rw [List.drop_drop]
            congr 1
            omega
          have hrDrop : (r.val.drop j.val).drop
              (((r.val.drop j.val).takeWhile (fun b => b.val != 46)).length + 1) =
                r.val.drop other.val := by
            rw [List.drop_drop]
            congr 1
            omega
          have hz : (next.val == 0) = false := by simp [show next.val ≠ 0 by omega]
          rw [hpDrop, hrDrop, hz]
    · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte,
        bind_ok, Bool.false_and]

theorem certificate_name_match_spec (p r : Slice U8) :
    fictionet_proto_domain_names.certificate_name_match p r =
      ok (DomainNameMatchFacts.namesMatch true (DomainNames.labels p.val) (DomainNames.labels r.val)) := by
  simpa [fictionet_proto_domain_names.certificate_name_match] using
    certificate_name_match_loop_spec p r 0#usize 0#usize (by simp) (by simp)

theorem dns_id_match_spec (p r : Slice U8) :
    ∃ answer, fictionet_proto_domain_names.dns_id_match p r = ok answer ∧
      (answer = true ↔ DomainNames.dnsIdMatch DomainNames.wholeLeftmost p.val r.val) := by
  have he : fictionet_proto_domain_names.dns_id_match p r =
      ok (DomainNames.hostName r.val && decide (p.val.length ≤ 253) &&
        DomainNameMatchFacts.namesMatch true (DomainNames.labels p.val) (DomainNames.labels r.val)) := by
    simp only [fictionet_proto_domain_names.dns_id_match, DomainNameSyntax.host_name_spec, bind_ok]
    by_cases hr : DomainNames.hostName r.val = true
    · simp only [hr, ↓reduceIte, Bool.true_and]
      by_cases hp : p.val.length ≤ 253
      · have hs : ¬ Slice.len p > 253#usize := by scalar_tac
        simp only [hs, hp, ↓reduceIte, decide_true, Bool.true_and, certificate_name_match_spec]
      · have hs : Slice.len p > 253#usize := by scalar_tac
        simp only [hs, hp, ↓reduceIte, decide_false, Bool.false_and]
    · simp only [Bool.eq_false_iff.mpr hr, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
  refine ⟨_, he, ?_⟩
  simpa only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using
    (DomainNameMatchFacts.dnsIdMatch_wholeLeftmost p.val r.val).symm

theorem matching_obligation : ∀ p r : Slice U8,
    ∃ answer, Option.ofResult (fictionet_proto_domain_names.dns_id_match p r) = some answer ∧
      (answer = true ↔ DomainNames.dnsIdMatch DomainNames.wholeLeftmost p.val r.val) := by
  intro p r
  obtain ⟨answer, he, hs⟩ := dns_id_match_spec p r
  exact ⟨answer, by rw [he]; rfl, hs⟩

/-- The spec presence fact a translated `Presence` stands for. -/
def presenceView : fictionet_proto_domain_names.Presence → Bool
  | .Absent => false
  | .Present => true

def identifiersView (ids : fictionet_proto_domain_names.PresentedIdentifiers) : DomainNames.PresentedIdentifiers :=
  ⟨presenceView ids.dns_id, presenceView ids.srv_id, presenceView ids.uri_id,
    presenceView ids.supported_application_id⟩

theorem common_name_match_form (allow : Bool) (ids : fictionet_proto_domain_names.PresentedIdentifiers)
    (cn reference : Slice U8) :
    fictionet_proto_domain_names.common_name_match allow ids cn reference =
      if allow then
        if DomainNames.prohibitsCommonNameFallback (identifiersView ids) then ok false
        else fictionet_proto_domain_names.dns_id_match cn reference
      else ok false := by
  obtain ⟨dns, srv, uri, application⟩ := ids
  cases dns <;> cases srv <;> cases uri <;> cases application <;>
    simp only [fictionet_proto_domain_names.common_name_match, identifiersView, presenceView,
      DomainNames.prohibitsCommonNameFallback, bind_ok, Bool.or_self, Bool.or_false,
      Bool.or_true]

theorem common_name_match_spec (allow : Bool) (ids : fictionet_proto_domain_names.PresentedIdentifiers)
    (cn reference : Slice U8) :
    ∃ answer, fictionet_proto_domain_names.common_name_match allow ids cn reference = ok answer ∧
      (answer = true ↔ DomainNames.commonNameMatch DomainNames.wholeLeftmost allow
        (identifiersView ids) cn.val reference.val) := by
  rw [common_name_match_form]
  cases allow with
  | false =>
    refine ⟨false, rfl, ?_⟩
    simp [DomainNames.commonNameMatch]
  | true =>
    by_cases hb : DomainNames.prohibitsCommonNameFallback (identifiersView ids) = true
    · refine ⟨false, by simp only [hb, ↓reduceIte], ?_⟩
      simp [DomainNames.commonNameMatch, hb]
    · have hf := Bool.eq_false_iff.mpr hb
      obtain ⟨answer, he, hs⟩ := dns_id_match_spec cn reference
      refine ⟨answer, by simp only [hf, Bool.false_eq_true, ↓reduceIte, he], ?_⟩
      simpa only [DomainNames.commonNameMatch, Bool.true_eq, hf, and_self, true_and] using hs

theorem fallback_obligation (allow : Bool) : ∀ (ids : fictionet_proto_domain_names.PresentedIdentifiers)
    (cn reference : Slice U8),
    ∃ answer, Option.ofResult (fictionet_proto_domain_names.common_name_match allow ids cn reference) = some answer ∧
      (answer = true ↔ DomainNames.commonNameMatch DomainNames.wholeLeftmost allow
        (identifiersView ids) cn.val reference.val) := by
  intro ids cn reference
  obtain ⟨answer, he, hs⟩ := common_name_match_spec allow ids cn reference
  exact ⟨answer, by rw [he]; rfl, hs⟩

#print axioms dns_id_match_spec
#print axioms matching_obligation
#print axioms common_name_match_spec
#print axioms fallback_obligation

end DomainNameMatch
