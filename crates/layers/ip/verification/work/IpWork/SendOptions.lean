import CodecWork.Blocks
import FictionetLayerIpCounted.options4_take_in
import FictionetProtoIpCounted.ip_check_v4_options_loop
import FictionetProtoIpCounted.ip_PutIpv4
import FictionetProtoIpCounted.ip_PutIpv4_Insts_Fictionet_codecEmitEmit_emit
import IpWork.FixedWrites
import IpWork.ProtocolHelpers

/-! # Work of the options in a datagram that this host sends

At most 40 octets of options are checked, copied and written, whatever the
length of the datagram. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_proto_ip.Counted

theorem get_range_length {s part : Slice U8} {r : core.ops.range.Range Usize}
    (got : core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice U8) s r = ok (some part)) :
    part.length ≤ s.length := by
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get] at got
  split at got
  · simp only [ok.injEq, Option.some.injEq] at got
    simp [← got, Slice.length, List.slice]
  · simp at got

private theorem get_range_to_length {s part : Slice U8} {stop : core.ops.range.RangeTo Usize} {o : Option (Slice U8)}
    {r : core.result.Result (Slice U8) ip.Error}
    (got : core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice U8) s stop = ok o)
    (held : core.option.Option.ok_or o ip.Error.Length = ok r)
    (is : core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue part)) : part.length ≤ s.length := by
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get] at got
  split at got <;> simp only [ok.injEq] at got <;> subst got <;>
    simp only [core.option.Option.ok_or, ok.injEq] at held <;> subst held <;>
    simp [core.result.Result.Insts.CoreOpsTry.branch] at is
  simp [← is, Slice.length]

theorem get_mut_range_length {s part : Slice U8} {r : core.ops.range.Range Usize} {back}
    (got : core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) s r = ok (some part, back)) :
    part.length + r.start.val = r.end.val ∧ r.end.val ≤ s.length := by
  simp only [core.slice.Slice.get_mut, core.slice.index.SliceIndexRangeUsizeSlice.get_mut] at got
  split at got
  · rename_i inside
    simp only [ok.injEq, Prod.mk.injEq, Option.some.injEq] at got
    obtain ⟨ordered, inside⟩ := inside
    have ordered : r.start.val ≤ r.end.val := ordered
    simp [← got.1, Slice.length, List.slice] at inside ⊢
    omega
  · simp at got

theorem to_slice_mut_length {n : Usize} {a : Array U8 n} {s : Slice U8} {back}
    (is : (Std.lift (Array.to_slice_mut a) : Result (Slice U8 × (Slice U8 → Array U8 n))) = ok (s, back)) :
    s.length = n.val := by
  simp only [Std.lift, Array.to_slice_mut, ok.injEq, Prod.mk.injEq] at is
  simp [← is.1]

theorem ip.check_v4_options_loop_rounds_le (bytes : Slice U8) («at» left : Usize) (state : U8) :
    Bounded (ip.check_v4_options_loop bytes «at» left state) (bytes.length - «at».val) := by
  generalize hk : bytes.length - «at».val = k
  induction k using Nat.strong_induction_on generalizing «at» left state with
  | _ k ih =>
    subst hk
    rw [ip.check_v4_options_loop]
    dsimp only
    bound_ite
    · have IH : ∀ nxt left' state', «at».val < nxt.val →
          Bounded (ip.check_v4_options_loop bytes nxt left' state') (bytes.length - nxt.val) :=
        fun nxt left' state' less => ih _ (by scalar_tac) nxt left' state' rfl
      clear ih
      refine (Bounded.bind_tick (Bounded.bind_lift (K := bytes.length - «at».val - 1) fun o _ =>
        Bounded.bind_le (K₁ := 0) ?_ (fun p => Bounded.bind_lift fun nxt ran => ?_) (Nat.zero_add _).le)).mono
          (by scalar_tac)
      · bound_done_split
      · obtain rfl := Library.ok_inj ran
        have := Library.usize_sat_add_val «at» 1#usize
        exact (IH _ _ _ (by scalar_tac)).mono (by scalar_tac)
    · bound_done

theorem ip.check_v4_options.work (bytes : Slice U8) : Bounded (ip.check_v4_options bytes) (bytes.length + 1) := by
  unfold ip.check_v4_options
  bound_done_split

theorem ip.PutIpv4.new.work (header : ip.Ipv4) (backing : Slice U8) :
    Bounded (ip.PutIpv4.new header backing) 1450 := by
  unfold ip.PutIpv4.new
  have h4 : ∀ (a : Array U8 4#usize) s,
      (lift (Array.to_slice a) : Result (Slice U8)) = ok s → s.length = 4 :=
    fun a _ h => lifted_array_slice_length a h
  have h2 : ∀ (a : Array U8 2#usize) s,
      (lift (Array.to_slice a) : Result (Slice U8)) = ok s → s.length = 2 :=
    fun a _ h => lifted_array_slice_length a h
  have h60 : ∀ (a : Array U8 60#usize) s,
      (lift (Array.to_slice a) : Result (Slice U8)) = ok s → s.length = 60 :=
    fun a _ h => lifted_array_slice_length a h
  have whole : ∀ (a : Array U8 60#usize) s back,
      (lift (Array.to_slice_mut a) : Result (Slice U8 × _)) = ok (s, back) → s.length = 60 :=
    fun _ _ _ h => to_slice_mut_length h
  have short : ∀ s : Slice U8, ¬ Slice.len s > 40#usize → s.length ≤ 40 := by
    intro s h; scalar_tac
  have target := @get_mut_range_length
  bound_walk_split
  bound_prep
  all_goals
    try have := get_range_to_length (by assumption) (by assumption) (by assumption)
    omega

theorem ip.PutIpv4.Insts.Fictionet_codecEmitEmit.emit.work (self : ip.PutIpv4) (out : Slice U8) :
    Bounded (ip.PutIpv4.Insts.Fictionet_codecEmitEmit.emit self out) 62 := by
  have h60 := @lifted_array_slice_length U8 60#usize
  have source := @get_range_length
  unfold ip.PutIpv4.Insts.Fictionet_codecEmitEmit.emit
  bound_done_split

end fictionet_proto_ip.Counted

unseal Counted.Bounded in
/-- A run that is a step and the same run again never answers. -/
theorem _root_.Counted.Bounded.of_again {α : Type _} {m : C α} {K : Nat} (again : m = C.bind tick.{0} fun _ => m) :
    Bounded m K := by
  intro r c run
  have twice := run
  rw [again] at twice
  obtain ⟨_, _, later, first, second, rfl⟩ := Counted.run_bind_inv_explicit twice
  have same := (Prod.mk.inj (Library.ok_inj (run.symm.trans second))).2
  have := (Prod.mk.inj (Library.ok_inj first)).2
  omega

namespace fictionet_layer_ip.Counted

theorem options4.stamp.work (header : Array U8 60#usize) («at» : Usize) (me : Array U8 4#usize) (now : U64) :
    Bounded (options4.stamp header «at» me now) 20 := by
  have h4 : ∀ (a : Array U8 4#usize) s,
      (lift (Array.to_slice a) : Result (Slice U8)) = ok s → s.length = 4 :=
    fun a _ h => fictionet_proto_ip.Counted.lifted_array_slice_length a h
  unfold options4.stamp
  bound_done_split

private theorem bind_lift_ok {α β : Type _} (a : α) (k : α → C β) : C.bind (Counted.lift (ok a)) k = k a := by
  have plain : Counted.lift (ok a) = C.pure a := by simp only [Counted.lift, bind_ok]; rfl
  rw [plain]
  exact Counted.c_pure_bind_explicit a k

theorem options4.header_of_loop_rounds_le (source : Array U8 4#usize) (now : U64) (header : Array U8 60#usize)
    (length «at» : Usize) :
    Bounded (options4.header_of_loop source now header length «at») ((length.val - «at».val) * 2 + 20) := by
  generalize hk : length.val - «at».val = k
  induction k using Nat.strong_induction_on generalizing «at» with
  | _ k ih =>
    subst hk
    by_cases again : options4.header_of_loop source now header length «at» =
        C.bind tick.{0} fun _ => options4.header_of_loop source now header length «at»
    · exact .of_again again
    rw [options4.header_of_loop]
    bound_ite
    · have IH : ∀ nxt, «at».val < nxt.val →
          Bounded (options4.header_of_loop source now header length nxt) ((length.val - nxt.val) * 2 + 20) :=
        fun nxt less => ih _ (by scalar_tac) nxt rfl
      clear ih
      bound_walk_split
      bound_prep
      all_goals first
        | scalar_tac
        | rename «at» + _ = ok _ => step
          have past := Counted.uscalar_add_ok step
          by_contra stays
          obtain rfl := UScalar.eq_of_val_eq (past.trans (by scalar_tac : _ = «at».val))
          refine again ?_
          conv_lhs => rw [options4.header_of_loop]
          clear again IH
          try
            rename _ = options4.TIMESTAMP => kind
            subst kind
          simp only [*, bind_lift_ok, ↓reduceIte]
    · bound_done

theorem options4.header_of.work (options : Slice U8) (source : Array U8 4#usize) (now : U64) :
    Bounded (options4.header_of options source now) 1400 := by
  have held := @fictionet_proto_ip.Counted.get_mut_range_length
  have whole := @fictionet_proto_ip.Counted.to_slice_mut_length 60#usize
  have header : v4.HEADER.val = 20 := by simp [v4.HEADER, fictionet_proto_ip.ipv4.HEADER_MIN]
  unfold options4.header_of
  bound_done_split

theorem options4.take_in.work (out : Slice U8) (options : Usize) (now : U64) :
    Bounded (options4.take_in out options now) 2950 := by
  unfold options4.take_in
  bound_done_split

end fictionet_layer_ip.Counted
