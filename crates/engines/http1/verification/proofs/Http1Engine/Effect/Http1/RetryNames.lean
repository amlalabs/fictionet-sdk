import Http1BridgeEncoderField

open Aeneas Aeneas.Std Result fictionet_proto_http1
open http1.send

set_option autoImplicit false

namespace Http1EnginePorts

theorem name_returns (h : Headers) (i : Usize) :
    ∃ nm, Headers.name h i = ok nm := by
  simp only [Headers.name, Http1BridgeLines.row_spec, lift, bind_ok]
  generalize UScalar.cast _ _ = start
  generalize UScalar.cast _ _ = stop
  obtain ⟨_, run, _⟩ := Http1Bridge.part_spec h.bytes start stop
  exact ⟨_, run⟩

private theorem bucket_returns (nm : Slice U8) (n : Usize) (pos : 0 < n.val) :
    ∃ b, http1.send.bucket_of nm n = ok b ∧ b.val < n.val := by
  have hash : ∃ v, http1.send.name_hash nm = ok v := by
    obtain ⟨_, first, _⟩ := Http1Bridge.at_spec nm 0#usize
    obtain ⟨_, last, _⟩ := Http1Bridge.at_spec nm (core.num.Usize.wrapping_sub nm.len 1#usize)
    simp only [http1.send.name_hash, first, last, http1.class.lower, lift, bind_ok]
    split <;> split <;> simp only [bind_ok] <;> exact ⟨_, rfl⟩
  obtain ⟨v, read⟩ := hash
  let mix := core.num.U32.wrapping_mul v 2246822507#u32
  let scaled := core.num.U64.wrapping_mul (UScalar.cast .U64 mix) (UScalar.cast .U64 n)
  obtain ⟨b, shift, size, _⟩ := Http1ChunkLine.of_spec
    (U64.ShiftRight_IScalar_spec scaled 32#i32 (by decide) (by decide))
  refine ⟨UScalar.cast .Usize b, ?_, ?_⟩
  · simp only [http1.send.bucket_of, read, bind_ok, lift, scaled, mix] at shift ⊢
    rw [shift, bind_ok]
  · have small : scaled.val < n.val * 2^32 := by
      unfold scaled
      rw [core.num.U64.wrapping_mul_val_eq]
      apply lt_of_le_of_lt (Nat.mod_le _ _)
      rw [Nat.mul_comm n.val]
      have bound : mix.val < 2^32 := by scalar_tac
      simpa using Nat.mul_lt_mul_of_pos_right bound pos
    rw [UScalar.cast_val_eq]
    apply lt_of_le_of_lt (Nat.mod_le _ _)
    rw [size, Nat.shiftRight_eq_div_pow]
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2^32)).mpr small

private def link (a : alloc.vec.Vec U32) (i : Usize) : Usize :=
  UScalar.cast .Usize (a.val[i.val]?.getD 0#u32)

private theorem entry_eq (a : alloc.vec.Vec U32) (i : Usize) :
    http1.send.entry a.deref i = ok (link a i) := by
  simp only [http1.send.entry, core.slice.Slice.get, core.slice.index.Usize.get,
    Slice.getElem?_Usize_eq, alloc.vec.Vec.deref, Slice.from_val, bind_ok, link]
  cases a.val[i.val]?
  · exact congrArg ok (UScalar.eq_of_val_eq (by simp))
  · rfl

/-- What `get_mut` writes back changes nothing where there is no entry. -/
private theorem put_outside {A : Type} {a : alloc.vec.Vec A} {i : Usize} (v : A)
    (outside : a.slice.val[i.val]? = none) :
    alloc.vec.Vec.val ⟨a.slice.set_opt i none⟩ = a.val.set i.val v := by
  have same : a.val.set i.val v = a.val :=
    List.set_eq_of_length_le (List.getElem?_eq_none_iff.mp outside)
  rw [same]
  exact (Slice.set_opt_val_eq ..).trans (Http1Bridge.set_opt_none ..)

private theorem put_inside {A : Type} (a : alloc.vec.Vec A) (i : Usize) (v : A) :
    alloc.vec.Vec.val ⟨a.slice.set_opt i (some v)⟩ = a.val.set i.val v :=
  (Slice.set_opt_val_eq ..).trans (Http1Bridge.set_opt_some ..)

private theorem put_eq (a : alloc.vec.Vec U32) (i v : Usize) :
    ∃ s, http1.send.set_entry a.slice i v = ok s ∧
      alloc.vec.Vec.val ⟨s⟩ = a.val.set i.val (UScalar.cast .U32 v) := by
  simp only [http1.send.set_entry, core.slice.Slice.get_mut, core.slice.index.Usize.get_mut,
    Slice.getElem?_Usize_eq, bind_ok, uncurry_apply_pair, lift]
  split <;> refine ⟨_, rfl, ?_⟩
  · exact put_outside _ (by assumption)
  · exact put_inside ..

private theorem link_set {a b : alloc.vec.Vec U32} {i v : Usize}
    (put : b.val = a.val.set i.val (UScalar.cast .U32 v)) (j : Usize) :
    (link b j).val ≤ if j.val = i.val then v.val else (link a j).val := by
  have cast : (UScalar.cast .Usize (UScalar.cast .U32 v) : Usize).val ≤ v.val := by
    rw [UScalar.cast_val_eq, UScalar.cast_val_eq]
    exact le_trans (Nat.mod_le _ _) (Nat.mod_le _ _)
  simp only [link, put, List.getElem?_set]
  split <;> rename_i same
  · rw [ite_eq_left same.symm]
    split
    · exact cast
    · simp
  · rw [ite_eq_right (Ne.symm same)]

private def Chains (a : alloc.vec.Vec U32) (n : Usize) : Prop :=
  ∀ i : Usize, i.val < n.val → (link a i).val ≤ i.val

private def Buckets (a : alloc.vec.Vec U32) (n m : Usize) : Prop :=
  ∀ i : Usize, i.val < n.val → (link a i).val ≤ m.val

/-- Each occupied bucket points into the table. Successive links strictly
decrease because zero denotes the end and a row number is stored plus one. -/
def NamesValid (t : Names) : Prop :=
  Buckets t.buckets t.count t.count ∧ Chains t.chain t.count

private theorem chain_step {a : alloc.vec.Vec U32} {limit next : Usize}
    (links : Chains a limit) (bound : next.val ≤ limit.val) (pos : next ≠ 0#usize) :
    (link a (core.num.Usize.wrapping_sub next 1#usize)).val < next.val := by
  have size := Http1Bridge.wsub_val next 1#usize (by scalar_tac)
  apply lt_of_le_of_lt (links _ (by scalar_tac))
  scalar_tac

/-- No two of the lines have the same name. -/
def Distinct (h : Headers) : Prop :=
  ∀ i j : Usize, i.val < h.count.val → j.val < i.val → ∀ a b, Headers.name h i = ok a →
    Headers.name h j = ok b → Http1Spec.ciEq (Http1Bridge.sb b) (Http1Bridge.sb a) = false

private theorem walk_returns (a : alloc.vec.Vec U32) (flags : alloc.vec.Vec Bool) (h : Headers)
    (nm : Slice U8) (repeated : Bool) (next limit : Usize)
    (links : Chains a limit) (bound : next.val ≤ limit.val) :
    ∃ out, Names.build_loop0_loop0 a flags h.bytes h.rows h.count h.section nm repeated
        next = ok out ∧
      ((∀ j : Usize, j.val < limit.val → ∀ b, Headers.name h j = ok b →
        Http1Spec.ciEq (Http1Bridge.sb b) (Http1Bridge.sb nm) = false) → out = (flags, repeated)) := by
  rw [Names.build_loop0_loop0.eq_1]
  split
  · rename_i pos
    simp only [bne_iff_ne] at pos
    let j := core.num.Usize.wrapping_sub next 1#usize
    have smaller : (link a j).val < next.val := chain_step links bound pos
    obtain ⟨other, read⟩ := name_returns h j
    have within : j.val < limit.val := by
      have := Http1Bridge.wsub_val next 1#usize (by scalar_tac)
      scalar_tac
    have again (f : alloc.vec.Vec Bool) (b : Bool) := walk_returns a f h nm b (link a j) limit
      links (by omega)
    have found (same : Http1Spec.ciEq (Http1Bridge.sb other) (Http1Bridge.sb nm) = true)
        (f : alloc.vec.Vec Bool) :
        ∃ out, Names.build_loop0_loop0 a f h.bytes h.rows h.count h.section nm true (link a j) =
          ok out ∧ ((∀ j : Usize, j.val < limit.val → ∀ b, Headers.name h j = ok b →
            Http1Spec.ciEq (Http1Bridge.sb b) (Http1Bridge.sb nm) = false) →
              out = (flags, repeated)) := by
      obtain ⟨out, run, _⟩ := again f true
      exact ⟨out, run, fun apart => absurd (same.symm.trans (apart j within other read)) (by simp)⟩
    cases h
    simp only [j] at read
    simp only [lift, bind_ok, read, Http1Bridge.send_same_spec, entry_eq]
    split
    · rename_i same
      simp only [alloc.vec.Vec.deref_mut, bind_ok, uncurry_apply_pair, core.slice.Slice.get_mut,
        core.slice.index.Usize.get_mut]
      split <;> simp only [bind_ok, uncurry_apply_pair] <;> exact found same _
    · simp only [bind_ok, uncurry_apply_pair]
      exact again _ _
  · exact ⟨_, rfl, fun _ => rfl⟩
termination_by next.val

/-- What the index of names holds when it is built, from the rows before `i` on. -/
private structure Built (h : Headers) (flags : alloc.vec.Vec Bool) (i : Usize)
    (out : alloc.vec.Vec U32 × alloc.vec.Vec U32 × alloc.vec.Vec Bool) : Prop where
  buckets : Buckets out.1 h.count h.count
  links : Chains out.2.1 h.count
  clean : Distinct h → (∀ k < i.val, flags.val[k]?.getD false = false) →
    ∀ k < h.count.val, out.2.2.val[k]?.getD false = false

private theorem build_returns (b a : alloc.vec.Vec U32) (flags : alloc.vec.Vec Bool) (h : Headers)
    (i : Usize) (used : i.val ≤ h.count.val)
    (buckets : Buckets b h.count i) (links : Chains a i) :
    ∃ out, Names.build_loop0 b a flags h.bytes h.rows h.count h.section i = ok out ∧
      Built h flags i out := by
  rw [Names.build_loop0.eq_1]
  split
  · have lt : i.val < h.count.val := by scalar_tac
    obtain ⟨nm, read⟩ := name_returns h i
    obtain ⟨k, bucket, small⟩ := bucket_returns nm h.count (by omega)
    have head := buckets k small
    obtain ⟨⟨f, repeated⟩, walk, alone⟩ := walk_returns a flags h nm false (link b k) i links head
    obtain ⟨j, inc, size⟩ := Http1Bridge.usize_add_ok i 1#usize (by scalar_tac)
    have step : core.num.Usize.wrapping_add i 1#usize = j :=
      UScalar.eq_of_val_eq ((Http1Bridge.wadd_val _ _ (by scalar_tac)).trans size.symm)
    obtain ⟨b1, into, bucketed⟩ := put_eq b k j
    obtain ⟨a1, linked, chained⟩ := put_eq a i (link b k)
    have more : Buckets ⟨b1⟩ h.count j := by
      intro p hp
      apply le_trans (link_set bucketed _)
      split
      · exact le_rfl
      · exact le_trans (buckets p hp) (by scalar_tac)
    have chain : Chains ⟨a1⟩ j := by
      intro p hp
      apply le_trans (link_set chained _)
      split
      · omega
      · exact links p (by scalar_tac)
    have ending {marked : alloc.vec.Vec Bool} (mark : marked.val = f.val.set i.val repeated) :
        ∃ out, Names.build_loop0 ⟨b1⟩ ⟨a1⟩ marked h.bytes h.rows h.count h.section j = ok out ∧
          Built h flags i out := by
      obtain ⟨out, built, rest⟩ := build_returns _ _ marked h j (by scalar_tac) more chain
      refine ⟨out, built, { rest with clean := fun apart before => rest.clean apart ?_ }⟩
      intro p small
      cases alone (fun q low b other => apart i q lt low nm b read other)
      rw [mark, List.getElem?_set]
      split
      · split <;> rfl
      · exact before p (by scalar_tac)
    cases h
    simp only at read bucket walk
    simp only [read, bucket, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair, bind_ok, entry_eq,
      walk, step, linked, into, inc, core.slice.Slice.get_mut, core.slice.index.Usize.get_mut,
      Slice.getElem?_Usize_eq]
    split <;> simp only [bind_ok]
    · exact ending (put_outside _ (by assumption))
    · exact ending (put_inside ..)
  · have same : i = h.count := by scalar_tac
    subst i
    exact ⟨_, rfl, { buckets, links, clean := fun _ before => before }⟩
termination_by h.count.val - i.val
decreasing_by scalar_tac

theorem repeated_eq (t : Names) (i : Usize) :
    Names.impl.repeated t i = ok (t.repeated.val[i.val]?.getD false) := by
  simp only [Names.impl.repeated, core.slice.Slice.get, core.slice.index.Usize.get,
    Slice.getElem?_Usize_eq, alloc.vec.Vec.deref, Slice.from_val, bind_ok]
  cases t.repeated.val[i.val]? <;> rfl

theorem names_build_returns (t : Names) (h : Headers) :
    ∃ next, Names.build t h = ok next ∧ NamesValid next ∧
      (Distinct h → ∀ i : Usize, i.val < h.count.val → Names.impl.repeated next i = ok false) := by
  obtain ⟨fresh, empty, emptied⟩ := Library.ok_of_spec (alloc.vec.Vec.resize_spec
    core.clone.CloneU32 t.buckets 0#usize 0#u32 rfl)
  obtain ⟨b, buckets, zero⟩ := Library.ok_of_spec (alloc.vec.Vec.resize_spec
    core.clone.CloneU32 fresh h.count 0#u32 rfl)
  obtain ⟨a, chain, _⟩ := Library.ok_of_spec (alloc.vec.Vec.resize_spec
    core.clone.CloneU32 t.chain h.count 0#u32 rfl)
  obtain ⟨flags, repeated, _⟩ := Library.ok_of_spec (alloc.vec.Vec.resize_spec
    core.clone.CloneBool t.repeated h.count false rfl)
  have clear : Buckets b h.count 0#usize := by
    intro i lt
    simp [link, zero, emptied, List.resize, lt]
  obtain ⟨⟨_, _, _⟩, built, rest⟩ := build_returns b a flags h 0#usize
    (by scalar_tac) clear (by intro i lt; scalar_tac)
  simp only [Names.build, empty, buckets, chain, repeated, built, bind_ok]
  exact ⟨_, rfl, ⟨rest.buckets, rest.links⟩, fun apart i lt =>
    (repeated_eq _ i).trans (congrArg ok (rest.clean apart (by simp) i lt))⟩

private theorem find_returns (a : alloc.vec.Vec U32) (h : Headers)
    (nm : Slice U8) (next : Usize) (found : Bool) (limit : Usize)
    (links : Chains a limit) (bound : next.val ≤ limit.val) :
    ∃ out, Names.has_loop a h.bytes h.rows h.count h.section nm next found = ok out := by
  rw [Names.has_loop.eq_1]
  split
  · rename_i test
    have pos : next ≠ 0#usize := by simpa using (Bool.and_eq_true _ _).mp test |>.1
    let j := core.num.Usize.wrapping_sub next 1#usize
    have smaller : (link a j).val < next.val := chain_step links bound pos
    obtain ⟨_, read⟩ := name_returns h j
    have again (b : Bool) := find_returns a h nm (link a j) b limit links (by omega)
    cases h
    simp only [j] at read
    simp only [lift, bind_ok, read, Http1Bridge.send_same_spec, entry_eq]
    exact again _
  · exact ⟨_, rfl⟩
termination_by next.val

theorem names_has_returns {t : Names} (good : NamesValid t) (h : Headers) (nm : Slice U8) :
    ∃ out, Names.has t h nm = ok out := by
  simp only [Names.has]
  split
  · exact ⟨_, rfl⟩
  · obtain ⟨k, bucket, small⟩ := bucket_returns nm t.count (by scalar_tac)
    simp only [bucket, bind_ok, entry_eq]
    exact find_returns _ h _ _ _ _ good.2 (good.1 k small)

end Http1EnginePorts
