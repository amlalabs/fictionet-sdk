import Http1BridgeEncoderField

open Aeneas Aeneas.Std Result fictionet_proto_http1
open http1.send

set_option autoImplicit false

namespace Http1EnginePorts

variable {L : Usize}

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

private def link (a : Array U32 L) (i : Usize) : Usize :=
  UScalar.cast .Usize (a.val[i.val]?.getD 0#u32)

private theorem entry_eq (a : Array U32 L) (i : Usize) :
    http1.send.entry a.to_slice i = ok (link a i) := by
  simp only [http1.send.entry, core.slice.Slice.get, core.slice.index.Usize.get,
    Slice.getElem?_Usize_eq, Array.val_to_slice, bind_ok, link]
  cases a.val[i.val]?
  · exact congrArg ok (UScalar.eq_of_val_eq (by simp))
  · rfl

private theorem put_eq (a : Array U32 L) (i v : Usize) (lt : i.val < L.val) :
    http1.send.set_entry a.to_slice i v = ok (a.set i (UScalar.cast .U32 v)).to_slice := by
  have inside : i.val < a.val.length := by simpa using lt
  simp only [http1.send.set_entry, core.slice.Slice.get_mut, core.slice.index.Usize.get_mut,
    Slice.getElem?_Usize_eq, Array.val_to_slice, List.getElem?_eq_getElem inside,
    bind_ok, uncurry_apply_pair, lift]
  congr 1
  apply Slice.ext
  simp only [Slice.set_opt_val_eq, Array.val_to_slice, Array.set_val_eq]
  exact Http1Bridge.set_opt_some _ _ _

private theorem flag_eq (a : Array Bool L) (i : Usize) (v : Bool) :
    a.from_slice (a.to_slice.set_opt i (some v)) = a.set i v := by
  apply Std.Array.ext
  rw [Std.Array.from_slice_val] <;>
    simp only [Slice.set_opt_val_eq, Array.val_to_slice, Array.set_val_eq, Http1Bridge.set_opt_some,
      List.length_set, Array.length_eq]

private theorem back_eq {A : Type} (a b : Array A L) :
    a.from_slice b.to_slice = b := by
  apply Std.Array.ext
  rw [Std.Array.from_slice_val] <;> simp

private theorem link_set (a : Array U32 L) (i v j : Usize) (lt : i.val < L.val) :
    (link (a.set i (UScalar.cast .U32 v)) j).val ≤
      if j.val = i.val then v.val else (link a j).val := by
  simp only [link, Array.set_val_eq]
  split
  · rename_i same
    rw [same, List.getElem?_set_self (by simpa using lt)]
    simp only [Option.getD_some, UScalar.cast_val_eq]
    exact le_trans (Nat.mod_le _ _) (Nat.mod_le _ _)
  · rename_i diff
    rw [List.getElem?_set_ne (Ne.symm diff)]

private def Chains (a : Array U32 L) (n : Usize) : Prop :=
  ∀ i : Usize, i.val < n.val → (link a i).val ≤ i.val

private def Buckets (a : Array U32 L) (n m : Usize) : Prop :=
  ∀ i : Usize, i.val < n.val → (link a i).val ≤ m.val

/-- Each occupied bucket points into the table. Successive links strictly
decrease because zero denotes the end and a row number is stored plus one. -/
def NamesValid (t : Names L) : Prop :=
  t.indexed = true ∧ Buckets t.buckets t.count t.count ∧ Chains t.chain t.count

private theorem clear_buckets (a : Array U32 L) (n i : Usize) (fit : n.val ≤ L.val)
    (before : Buckets a i 0#usize) :
    ∃ b, Names.build_loop0 a n i = ok b ∧ Buckets b n 0#usize := by
  rw [Names.build_loop0.eq_1]
  split
  · have lt : i.val < L.val := by scalar_tac
    obtain ⟨j, inc, size⟩ := Http1Bridge.usize_add_ok i 1#usize (by scalar_tac)
    have after : Buckets (a.set i (UScalar.cast .U32 (0#usize : Usize))) j 0#usize := by
      intro k small
      apply le_trans (link_set _ _ _ _ lt)
      split
      · exact le_rfl
      · exact before k (by scalar_tac)
    simp only [lift, Array.to_slice_mut, bind_ok, uncurry_apply_pair, put_eq a i _ lt, back_eq, inc]
    exact clear_buckets _ n j fit after
  · exact ⟨_, rfl, fun k small => before k (by scalar_tac)⟩
termination_by n.val - i.val
decreasing_by scalar_tac

private theorem chain_step {a : Array U32 L} {limit next : Usize}
    (links : Chains a limit) (bound : next.val ≤ limit.val) (pos : next ≠ 0#usize) :
    (link a (core.num.Usize.wrapping_sub next 1#usize)).val < next.val := by
  have size := Http1Bridge.wsub_val next 1#usize (by scalar_tac)
  apply lt_of_le_of_lt (links _ (by scalar_tac))
  scalar_tac

/-- No two of the lines have the same name. -/
def Distinct (h : Headers) : Prop :=
  ∀ i j : Usize, i.val < h.count.val → j.val < i.val → ∀ a b, Headers.name h i = ok a →
    Headers.name h j = ok b → Http1Spec.ciEq (Http1Bridge.sb b) (Http1Bridge.sb a) = false

private theorem walk_returns (a : Array U32 L) (flags : Array Bool L) (h : Headers)
    (nm : Slice U8) (repeated : Bool) (next limit : Usize)
    (links : Chains a limit) (bound : next.val ≤ limit.val) :
    ∃ out, Names.build_loop1_loop0 a flags h.bytes h.rows h.count h.section nm repeated next = ok out ∧
      ((∀ j : Usize, j.val < limit.val → ∀ b, Headers.name h j = ok b →
        Http1Spec.ciEq (Http1Bridge.sb b) (Http1Bridge.sb nm) = false) → out = (flags, repeated)) := by
  rw [Names.build_loop1_loop0.eq_1]
  split
  · rename_i pos
    simp only [bne_iff_ne] at pos
    let j := core.num.Usize.wrapping_sub next 1#usize
    have smaller : (link a j).val < next.val := chain_step links bound pos
    obtain ⟨other, read⟩ := name_returns h j
    have within : j.val < limit.val := by
      have := Http1Bridge.wsub_val next 1#usize (by scalar_tac)
      scalar_tac
    have again (f : Array Bool L) (b : Bool) := walk_returns a f h nm b (link a j) limit
      links (by omega)
    have found (same : Http1Spec.ciEq (Http1Bridge.sb other) (Http1Bridge.sb nm) = true)
        (f : Array Bool L) :
        ∃ out, Names.build_loop1_loop0 a f h.bytes h.rows h.count h.section nm true (link a j) =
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
      simp only [Array.to_slice_mut, bind_ok, uncurry_apply_pair, core.slice.Slice.get_mut,
        core.slice.index.Usize.get_mut]
      split <;> simp only [bind_ok, uncurry_apply_pair] <;> exact found same _
    · simp only [bind_ok, uncurry_apply_pair]
      exact again _ _
  · exact ⟨_, rfl, fun _ => rfl⟩
termination_by next.val

/-- What the index of names holds when it is built, from the rows before `i` on. -/
private structure Built (h : Headers) (flags : Array Bool L) (i : Usize)
    (out : Array U32 L × Array U32 L × Array Bool L) : Prop where
  buckets : Buckets out.1 h.count h.count
  links : Chains out.2.1 h.count
  clean : Distinct h → (∀ k < i.val, flags.val[k]? = some false) →
    ∀ k < h.count.val, out.2.2.val[k]? = some false

private theorem build_returns (b a : Array U32 L) (flags : Array Bool L) (h : Headers)
    (i : Usize) (fit : h.count.val ≤ L.val) (used : i.val ≤ h.count.val)
    (buckets : Buckets b h.count i) (links : Chains a i) :
    ∃ out, Names.build_loop1 b a flags h.bytes h.rows h.count h.section i = ok out ∧
      Built h flags i out := by
  rw [Names.build_loop1.eq_1]
  split
  · have lt : i.val < h.count.val := by scalar_tac
    obtain ⟨nm, read⟩ := name_returns h i
    obtain ⟨k, bucket, small⟩ := bucket_returns nm h.count (by omega)
    have head := buckets k small
    obtain ⟨⟨f, repeated⟩, walk, alone⟩ := walk_returns a flags h nm false (link b k) i links head
    obtain ⟨j, inc, size⟩ := Http1Bridge.usize_add_ok i 1#usize (by scalar_tac)
    have step : core.num.Usize.wrapping_add i 1#usize = j :=
      UScalar.eq_of_val_eq ((Http1Bridge.wadd_val _ _ (by scalar_tac)).trans size.symm)
    have atK : k.val < L.val := by omega
    have atI : i.val < L.val := by omega
    have more : Buckets (b.set k (UScalar.cast .U32 j)) h.count j := by
      intro p hp
      apply le_trans (link_set _ _ _ _ atK)
      split
      · exact le_rfl
      · exact le_trans (buckets p hp) (by scalar_tac)
    have chain : Chains (a.set i (UScalar.cast .U32 (link b k))) j := by
      intro p hp
      apply le_trans (link_set _ _ _ _ atI)
      split
      · omega
      · exact links p (by scalar_tac)
    obtain ⟨out, built, rest⟩ :=
      build_returns _ _ (f.set i repeated) h j fit (by scalar_tac) more chain
    have fresh : Distinct h → (∀ p < i.val, flags.val[p]? = some false) →
        ∀ p < j.val, (f.set i repeated).val[p]? = some false := by
      intro apart before p small
      cases alone (fun q low b other => apart i q lt low nm b read other)
      rw [Array.set_val_eq]
      by_cases at_ : p = i.val
      · rw [at_, List.getElem?_set_self (by simpa using atI)]
      · rw [List.getElem?_set_ne (Ne.symm at_)]
        exact before p (by scalar_tac)
    have inside : i.val < f.val.length := by simpa using atI
    refine ⟨out, ?_, { rest with clean := fun apart before => rest.clean apart (fresh apart before) }⟩
    cases h
    simp only at read bucket walk
    simp only [read, bucket, lift, Array.to_slice_mut, uncurry_apply_pair, bind_ok, entry_eq,
      walk, step, put_eq a i _ atI, put_eq b k _ atK, back_eq, inc, core.slice.Slice.get_mut,
      core.slice.index.Usize.get_mut, Slice.getElem?_Usize_eq, Array.val_to_slice,
      List.getElem?_eq_getElem inside, flag_eq]
    exact built
  · have same : i = h.count := by scalar_tac
    subst i
    exact ⟨_, rfl, { buckets, links, clean := fun _ before => before }⟩
termination_by h.count.val - i.val
decreasing_by scalar_tac

theorem names_build_returns (t : Names L) (h : Headers) (fit : h.count.val ≤ L.val) :
    ∃ next, Names.build t h = ok next ∧ NamesValid next ∧
      (Distinct h → ∀ k < h.count.val, next.repeated.val[k]? = some false) := by
  obtain ⟨b, clear, zero⟩ := clear_buckets t.buckets h.count 0#usize fit (by intro i lt; scalar_tac)
  obtain ⟨out, built, rest⟩ := build_returns b t.chain t.repeated h 0#usize fit
    (by scalar_tac) zero (by intro i lt; scalar_tac)
  have fits : h.count ≤ L := (UScalar.le_equiv _ _).mpr fit
  simp only [Names.build, fits, ↓reduceIte, decide_true, clear, built, bind_ok]
  clear built
  rcases out with ⟨_, _, _⟩
  exact ⟨_, rfl, ⟨rfl, rest.buckets, rest.links⟩, fun apart => rest.clean apart (by simp)⟩

private theorem find_returns (a : Array U32 L) (h : Headers)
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

theorem names_has_returns {t : Names L} (good : NamesValid t) (h : Headers) (nm : Slice U8) :
    ∃ out, Names.has t h nm = ok out := by
  simp only [Names.has, good.1, ↓reduceIte]
  split
  · exact ⟨_, rfl⟩
  · obtain ⟨k, bucket, small⟩ := bucket_returns nm t.count (by scalar_tac)
    simp only [bucket, bind_ok, lift, entry_eq]
    exact find_returns _ h _ _ _ _ good.2.2 (good.2.1 k small)

end Http1EnginePorts
