import DhcpProtoSpec

/-! Operational work for the list-based option scanner. A unit charges a
fixed control operation or a list-cell visit, with a conservative constant
for the code/length tests. The length check visits only `take length`;
successful options also charge the value's `take` and `drop`. This is a
specification cost semantics, not a rustc instruction-count theorem. -/

namespace Dhcp.Work

/- RFC text (verbatim):
  None: this definition states no RFC rule (evaluation cost of `scan`, quoted at `scan`).
-/
/-- The option scan's evaluation, including prefix checks and list walks.
There is no constructor that skips a required recursive scan. -/
inductive Scan : Bytes → ScanResult → Nat → Prop where
  | empty : Scan [] ⟨[], .unterminated⟩ 1
  | pad {rest r k} : Scan rest r k → Scan (0 :: rest) r (1 + k)
  | ended (rest) : Scan (255 :: rest) ⟨[], .ended rest⟩ 1
  | cut (c) : c ≠ 0 → c ≠ 255 → Scan [c] ⟨[], .overrun⟩ 2
  | option (c l : UInt8) (data : Bytes) {r k} : c ≠ 0 → c ≠ 255 →
      l.toNat ≤ data.length → Scan (data.drop l.toNat) r k →
      Scan (c :: l :: data) ⟨(c, data.take l.toNat) :: r.insts, r.stop⟩
        (4 + 4 * l.toNat + k)
  | overrun (c l : UInt8) (data : Bytes) : c ≠ 0 → c ≠ 255 →
      data.length < l.toNat → Scan (c :: l :: data) ⟨[], .overrun⟩
        (4 + 2 * data.length)

/-- Every actual scan has a costed evaluation, including malformed input. -/
theorem scan_evaluates (b : Bytes) : ∃ k, Scan b (scan b) k := by
  induction b using (measure List.length).wf.induction with
  | h b ih =>
    cases b with
    | nil => exact ⟨1, by rw [scan.eq_def]; exact Scan.empty⟩
    | cons c rest =>
      by_cases h0 : c = 0
      · subst c
        obtain ⟨k, hk⟩ := ih rest (by change rest.length < rest.length + 1; omega)
        refine ⟨1 + k, ?_⟩
        rw [scan.eq_def]
        exact Scan.pad hk
      by_cases he : c = 255
      · subst c
        refine ⟨1, ?_⟩
        rw [scan.eq_def]
        exact Scan.ended rest
      cases rest with
      | nil =>
        refine ⟨2, ?_⟩
        rw [scan.eq_def]
        simpa [h0, he] using Scan.cut c h0 he
      | cons l data =>
        by_cases hf : l.toNat ≤ data.length
        · obtain ⟨k, hk⟩ := ih (data.drop l.toNat) (by
            change (data.drop l.toNat).length < (c :: l :: data).length
            simp only [List.length_drop, List.length_cons]
            omega)
          refine ⟨4 + 4 * l.toNat + k, ?_⟩
          rw [scan.eq_def]
          simpa [h0, he, hf] using Scan.option c l data h0 he hf hk
        · refine ⟨4 + 2 * data.length, ?_⟩
          rw [scan.eq_def]
          simpa [h0, he, hf] using Scan.overrun c l data h0 he (by omega)

/-- Every evaluation charges at most four units per input octet plus
one terminal test. In particular, repeated zero-length options stay linear. -/
theorem scan_cost_bound {b r k} (h : Scan b r k) : k ≤ 4 * b.length + 1 := by
  induction h with
  | empty => simp
  | pad _ ih => simp only [List.length_cons]; omega
  | ended => simp
  | cut => simp
  | option c l data _ _ fits _ ih =>
      simp only [List.length_cons, List.length_drop] at *
      omega
  | overrun => simp; omega

/- RFC text (verbatim):
  None: this definition states no RFC rule (cost measure).
-/
/-- Count each instance's framing and payload, including duplicate codes. -/
def instanceBytes : List (UInt8 × Bytes) → Nat
  | [] => 0
  | p :: ps => 2 + p.2.length + instanceBytes ps

theorem scan_instance_bound {b r k} (h : Scan b r k) :
    instanceBytes r.insts ≤ b.length := by
  induction h with
  | empty => simp [instanceBytes]
  | pad _ ih => exact ih.trans (by simp)
  | ended => simp [instanceBytes]
  | cut => simp [instanceBytes]
  | option c l data _ _ fits _ ih =>
      simp only [instanceBytes, List.length_take, List.length_cons, List.length_drop] at *
      omega
  | overrun => simp [instanceBytes]

/- RFC text (verbatim):
  None: this definition states no RFC rule (cost measure).
-/
/-- `collect` filters instances once, folds the matches once, and appends
each matched payload once. This charges all instances and all payloads,
even when the requested code matches none of them. -/
def collectWork : List (UInt8 × Bytes) → Nat
  | [] => 1
  | p :: ps => 2 + p.2.length + collectWork ps

theorem collect_work_eq (ps : List (UInt8 × Bytes)) :
    collectWork ps = instanceBytes ps + 1 := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [collectWork, instanceBytes, ih, Nat.add_assoc]

theorem instanceBytes_append (xs ys : List (UInt8 × Bytes)) :
    instanceBytes (xs ++ ys) = instanceBytes xs + instanceBytes ys := by
  induction xs with
  | nil => simp [instanceBytes]
  | cons x xs ih => simp [instanceBytes, ih, Nat.add_assoc]

/-- The scanner and all 254 option-code queries used by the decoder have
linear structural work. Repeated queries have a fixed wire-alphabet cost,
not an input-dependent number of passes. -/
theorem scan_and_collect_bound (b : Bytes) :
    ∃ k, Scan b (scan b) k ∧
      k + 254 * collectWork (scan b).insts ≤ 258 * b.length + 255 := by
  obtain ⟨k, hk⟩ := scan_evaluates b
  have hs := scan_cost_bound hk
  have hi := scan_instance_bound hk
  rw [collect_work_eq]
  exact ⟨k, hk, by omega⟩

/-- Worst case with both overloaded fields present, in RFC 3396 section 5
order. The fixed fields do not overlap the main options area. All 254
code queries run over the combined instances, not separate decodings that
could lose the concatenation order. This covers framing and collection;
typed value validation is a separate operation. -/
theorem packet_option_work_bound (b : Bytes) (length : 240 ≤ b.length) :
    let options := b.drop 240
    let file := (b.drop 108).take 128
    let sname := (b.drop 44).take 64
    ∃ ko kf ks, Scan options (scan options) ko ∧ Scan file (scan file) kf ∧
      Scan sname (scan sname) ks ∧
      ko + kf + ks + 254 * collectWork
        ((scan options).insts ++ (scan file).insts ++ (scan sname).insts) ≤
          258 * b.length + 257 := by
  dsimp only
  obtain ⟨ko, ho⟩ := scan_evaluates (b.drop 240)
  obtain ⟨kf, hf⟩ := scan_evaluates ((b.drop 108).take 128)
  obtain ⟨ks, hs⟩ := scan_evaluates ((b.drop 44).take 64)
  have co := scan_cost_bound ho
  have cf := scan_cost_bound hf
  have cs := scan_cost_bound hs
  have io := scan_instance_bound ho
  have fi := scan_instance_bound hf
  have si := scan_instance_bound hs
  refine ⟨ko, kf, ks, ho, hf, hs, ?_⟩
  rw [collect_work_eq, instanceBytes_append, instanceBytes_append]
  simp only [List.length_drop, List.length_take] at *
  omega

#print axioms scan_evaluates
#print axioms scan_cost_bound
#print axioms scan_and_collect_bound
#print axioms packet_option_work_bound

end Dhcp.Work
