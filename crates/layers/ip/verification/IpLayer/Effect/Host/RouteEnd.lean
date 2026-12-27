import FictionetLayerIp.Groups.Host_route_end
import IpLayer.Lemmas.Host.StaticRouteLifetime

/-! # `Host::route_end`, the one place proofs read it

The first end of a static route after the host's clock, of either family, `u64::MAX` when none ends. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire

set_option autoImplicit false

namespace IpLayerHost

private structure ExpiryMinimum4 (rows : List routes.Route4) (now bound expiry : U64) : Prop where
  leBound : expiry.val ≤ bound.val
  leFuture : ∀ row ∈ rows, now.val < row.expires_at.val → expiry.val ≤ row.expires_at.val
  witnessed : expiry = bound ∨ ∃ row ∈ rows, now.val < row.expires_at.val ∧ expiry = row.expires_at

private theorem earliest_expiry4_loop_readback (table : Slice routes.Route4) (now : U64)
    (limit cursor : Usize) (tableBound : limit.val ≤ table.length) (bound : U64) :
    ∃ expiry, routes.earliest_expiry4_loop table now limit bound cursor = ok expiry ∧
      ExpiryMinimum4 ((table.val.take limit.val).drop cursor.val) now bound expiry := by
  rw [routes.earliest_expiry4_loop]
  by_cases inside : cursor < limit
  · have indexBound : cursor.val < table.length := by scalar_tac
    have prefixBound : cursor.val < (table.val.take limit.val).length := by
      rw [List.length_take]
      simp only [Slice.length] at tableBound
      scalar_tac
    have splitRows : (table.val.take limit.val).drop cursor.val =
        table.val[cursor.val] :: (table.val.take limit.val).drop (cursor.val + 1) := by
      rw [List.drop_eq_getElem_cons prefixBound, List.getElem_take]
    obtain ⟨row, read, rowVal⟩ := ok_of_spec (Slice.index_usize_spec table cursor indexBound)
    obtain ⟨next, increment, increased⟩ := ok_of_spec
      (Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac))
    have nextVal : next.val = cursor.val + 1 := increased
    rw [← rowVal, ← nextVal] at splitRows
    simp only [inside, ↓reduceIte, read, increment, bind_ok]
    rw [splitRows]
    by_cases lower : (decide (row.expires_at > now) && decide (row.expires_at < bound)) = true
    · simp only [lower, ↓reduceIte, bind_ok]
      obtain ⟨expiry, run, leStep, leTail, witness⟩ :=
        earliest_expiry4_loop_readback table now limit next tableBound row.expires_at
      have earlier := lower
      simp only [Bool.and_eq_true, decide_eq_true_eq] at earlier
      obtain ⟨future, smaller⟩ := earlier
      refine ⟨expiry, run, ⟨leStep.trans (Nat.le_of_lt smaller), ?_, ?_⟩⟩
      · intro candidate member after
        rcases List.mem_cons.mp member with same | tail
        · simpa only [same] using leStep
        · exact leTail candidate tail after
      · rcases witness with same | ⟨candidate, tail, after, value⟩
        · exact Or.inr ⟨row, List.mem_cons_self, future, same⟩
        · exact Or.inr ⟨candidate, List.mem_cons_of_mem _ tail, after, value⟩
    · simp only [lower, Bool.false_eq_true, ↓reduceIte, bind_ok]
      obtain ⟨expiry, run, leStep, leTail, witness⟩ :=
        earliest_expiry4_loop_readback table now limit next tableBound bound
      refine ⟨expiry, run, ⟨leStep, ?_, ?_⟩⟩
      · intro candidate member after
        rcases List.mem_cons.mp member with same | tail
        · subst candidate
          have leRow : bound.val ≤ row.expires_at.val := by
            by_contra late
            apply lower
            have earlier : row.expires_at < bound := Nat.lt_of_not_ge late
            have future : row.expires_at > now := after
            simp [earlier, future]
          exact leStep.trans leRow
        · exact leTail candidate tail after
      · rcases witness with same | ⟨candidate, tail, after, value⟩
        · exact Or.inl same
        · exact Or.inr ⟨candidate, List.mem_cons_of_mem _ tail, after, value⟩
  · have consumed : ((table.val.take limit.val).drop cursor.val) = [] := by
      rw [List.drop_eq_nil_iff, List.length_take]
      scalar_tac
    simp only [inside, ↓reduceIte, consumed]
    exact ⟨bound, rfl, ⟨Nat.le_refl _, by simp, Or.inl rfl⟩⟩
termination_by limit.val - cursor.val
decreasing_by
  all_goals
    have earlier : cursor.val < limit.val := inside
    omega

/-- The earliest future end in the live prefix of the IPv4 route table, with the
maximum clock when none ends. -/
theorem earliest_expiry4_readback (table : Slice routes.Route4) (len : Usize) (now : U64) :
    ∃ expiry, routes.earliest_expiry4 table len now = ok expiry ∧
      (∀ row ∈ table.val.take len.val, now.val < row.expires_at.val → expiry.val ≤ row.expires_at.val) ∧
      (expiry = core.num.U64.MAX ∨
        ∃ row ∈ table.val.take len.val, now.val < row.expires_at.val ∧ expiry = row.expires_at) := by
  have fromLimit (limit : Usize) (bound : limit.val ≤ table.length)
      (sameRows : table.val.take limit.val = table.val.take len.val) :
      ∃ expiry, routes.earliest_expiry4_loop table now limit core.num.U64.MAX 0#usize = ok expiry ∧
        (∀ row ∈ table.val.take len.val, now.val < row.expires_at.val → expiry.val ≤ row.expires_at.val) ∧
        (expiry = core.num.U64.MAX ∨
          ∃ row ∈ table.val.take len.val, now.val < row.expires_at.val ∧ expiry = row.expires_at) := by
    obtain ⟨expiry, run, minimum⟩ :=
      earliest_expiry4_loop_readback table now limit 0#usize bound core.num.U64.MAX
    have zero : (0#usize : Usize).val = 0 := rfl
    refine ⟨expiry, run, ?_, ?_⟩
    · simpa only [zero, List.drop_zero, sameRows] using minimum.leFuture
    · simpa only [zero, List.drop_zero, sameRows] using minimum.witnessed
  unfold routes.earliest_expiry4
  by_cases shorter : len < Slice.len table
  · simp only [shorter, ↓reduceIte, bind_ok]
    exact fromLimit len (by scalar_tac) rfl
  · simp only [shorter, ↓reduceIte, bind_ok]
    have takeAll : table.val.length ≤ len.val := by scalar_tac
    exact fromLimit (Slice.len table) (Nat.le_refl _) (by
      change table.val.take table.val.length = _
      rw [List.take_length, List.take_of_length_le takeAll])

end IpLayerHost

namespace IpEffect

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The first of `ends` after `now`, `u64::MAX` when there is none. -/
def firstEnd (now : Nat) (ends : List Nat) : Nat := (ends.filter (now < ·)).foldr min U64.max

theorem firstEnd_le {now : Nat} {ends : List Nat} {t : Nat} (listed : t ∈ ends) (after : now < t) :
    firstEnd now ends ≤ t := by
  induction ends with
  | nil => simp at listed
  | cons first rest ih =>
    unfold firstEnd at ih ⊢
    rcases List.mem_cons.mp listed with rfl | tail
    · simp [after]
    · have := ih tail
      by_cases counts : now < first
      · simp only [counts, decide_true, List.filter_cons_of_pos, List.foldr_cons]; omega
      · simp only [counts, decide_false, Bool.false_eq_true, not_false_eq_true, List.filter_cons_of_neg]; exact this

theorem firstEnd_mem (now : Nat) (ends : List Nat) :
    firstEnd now ends = U64.max ∨ firstEnd now ends ∈ ends ∧ now < firstEnd now ends := by
  induction ends with
  | nil => exact Or.inl rfl
  | cons first rest ih =>
    unfold firstEnd at ih ⊢
    by_cases counts : now < first
    · simp only [counts, decide_true, List.filter_cons_of_pos, List.foldr_cons, List.mem_cons]
      rcases Nat.le_total first (List.foldr min U64.max (rest.filter (now < ·))) with less | less
      · rw [Nat.min_eq_left less]; exact Or.inr ⟨Or.inl rfl, counts⟩
      · rw [Nat.min_eq_right less]; exact ih.imp id fun h => ⟨Or.inr h.1, h.2⟩
    · simp only [counts, decide_false, Bool.false_eq_true, not_false_eq_true, List.filter_cons_of_neg,
        List.mem_cons]
      exact ih.imp id fun h => ⟨Or.inr h.1, h.2⟩

theorem firstEnd_le_max (now : Nat) (ends : List Nat) : firstEnd now ends ≤ U64.max := by
  unfold firstEnd
  induction ends.filter (now < ·) with
  | nil => exact Nat.le_refl _
  | cons first rest ih => rw [List.foldr_cons]; omega

theorem lt_firstEnd {now t : Nat} {ends : List Nat} :
    t < firstEnd now ends ↔ t < U64.max ∧ ∀ e ∈ ends, now < e → t < e := by
  constructor
  · intro before
    exact ⟨Nat.lt_of_lt_of_le before (firstEnd_le_max now ends),
      fun e listed after => Nat.lt_of_lt_of_le before (firstEnd_le listed after)⟩
  · rintro ⟨most, each⟩
    rcases firstEnd_mem now ends with never | ⟨listed, after⟩
    · rwa [never]
    · exact each _ listed after

/-- No static route is installed. -/
def NoRoutes (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop :=
  h.routes4_len = 0#usize ∧ h.routes6_len = 0#usize

/-- The route tables of a host can be read, or it has no static route. -/
def RoutesReadable (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop :=
  NoRoutes h ∨ (∃ table4, mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst.as_ref h.routes4 = ok table4) ∧
    ∃ table6, mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref h.routes6 = ok table6

/-- The ends of a host's static routes. -/
def routeEnds (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (table4 : Slice routes.Route4)
    (table6 : Slice routes.Route6) : List Nat :=
  (table4.val.take h.routes4_len.val).map (·.expires_at.val) ++
    (table6.val.take h.routes6_len.val).map (·.expires_at.val)

open scoped Classical in
/-- The first end of a static route after the host's clock, `u64::MAX` when none ends. -/
noncomputable def routeEnd (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Nat :=
  if read : ∃ tables : Slice routes.Route4 × Slice routes.Route6,
      mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst.as_ref h.routes4 = ok tables.1 ∧
        mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref h.routes6 = ok tables.2 then
    firstEnd h.now.val (routeEnds h read.choose.1 read.choose.2)
  else U64.max

theorem routeEnd_read {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {table4 : Slice routes.Route4} {table6 : Slice routes.Route6}
    (read4 : mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst.as_ref h.routes4 = ok table4)
    (read6 : mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref h.routes6 = ok table6) :
    routeEnd mem h = firstEnd h.now.val (routeEnds h table4 table6) := by
  have read : ∃ tables : Slice routes.Route4 × Slice routes.Route6,
      mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst.as_ref h.routes4 = ok tables.1 ∧
        mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref h.routes6 = ok tables.2 :=
    ⟨(table4, table6), read4, read6⟩
  obtain ⟨same4, same6⟩ := read.choose_spec
  rw [routeEnd, dite_eq_left read, ← Result.ok_injective (read4.symm.trans same4),
    ← Result.ok_injective (read6.symm.trans same6)]

theorem routeEnd_later (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : routeEnd mem h = U64.max ∨ h.now.val < routeEnd mem h := by
  unfold routeEnd
  split
  · exact (firstEnd_mem _ _).imp id And.right
  · exact Or.inl rfl

/-- A later clock passes no end that was after a time still to come. -/
theorem lt_routeEnd_of_later {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {t : Nat} {clock : U64} (later : h.now.val ≤ clock.val)
    (before : t < routeEnd mem h) : t < routeEnd mem { h with now := clock } := by
  unfold routeEnd at *
  split at before
  · rename_i read
    rw [dite_eq_left read]
    obtain ⟨most, each⟩ := lt_firstEnd.mp before
    exact lt_firstEnd.mpr ⟨most, fun e listed after => each e listed (Nat.lt_of_le_of_lt later after)⟩
  · rename_i read
    rw [dite_eq_right read]
    exact before

theorem routeEnd_le_max (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : routeEnd mem h ≤ U64.max := by
  unfold routeEnd
  split
  · exact firstEnd_le_max _ _
  · exact Nat.le_refl _

theorem routeEnd_none (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (noRoutes : NoRoutes h) : routeEnd mem h = U64.max := by
  unfold routeEnd
  split
  · simp [routeEnds, noRoutes.1, noRoutes.2, firstEnd]
  · rfl

theorem route_end_effect (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) {table4 : Slice routes.Route4} {table6 : Slice routes.Route6}
    (read4 : mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst.as_ref h.routes4 = ok table4)
    (read6 : mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref h.routes6 = ok table6) :
    ∃ at_, Host.route_end mem h = ok at_ ∧ at_.val = routeEnd mem h := by
  obtain ⟨end4, run4, first4, from4⟩ := IpLayerHost.earliest_expiry4_readback table4 h.routes4_len h.now
  obtain ⟨end6, run6, first6, from6⟩ := IpLayerHost.earliest_expiry6_readback table6 h.routes6_len h.now
  have top : core.num.U64.MAX.val = U64.max := by simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
  have most := firstEnd_le_max h.now.val (routeEnds h table4 table6)
  have bound4 : end4.val ≤ U64.max := by scalar_tac
  have bound6 : end6.val ≤ U64.max := by scalar_tac
  have listed4 : end4.val = U64.max ∨ firstEnd h.now.val (routeEnds h table4 table6) ≤ end4.val := by
    rcases from4 with never | ⟨row, listed, after, same⟩
    · exact Or.inl (by rw [never, top])
    · rw [same]
      exact Or.inr (firstEnd_le (List.mem_append_left _ (List.mem_map_of_mem listed)) after)
  have listed6 : end6.val = U64.max ∨ firstEnd h.now.val (routeEnds h table4 table6) ≤ end6.val := by
    rcases from6 with never | ⟨row, listed, after, same⟩
    · exact Or.inl (by rw [never, top])
    · rw [same]
      exact Or.inr (firstEnd_le (List.mem_append_right _ (List.mem_map_of_mem listed)) after)
  have least : min end4.val end6.val ≤ firstEnd h.now.val (routeEnds h table4 table6) := by
    rcases firstEnd_mem h.now.val (routeEnds h table4 table6) with never | ⟨listed, after⟩
    · omega
    · rcases List.mem_append.mp listed with listed | listed <;>
        obtain ⟨row, at_, same⟩ := List.mem_map.mp listed <;> rw [← same] at after ⊢
      · have := first4 row at_ after; omega
      · have := first6 row at_ after; omega
  rw [routeEnd_read read4 read6]
  unfold Host.route_end
  simp only [read4, read6, run4, run6, bind_ok]
  split
  · rename_i first
    have first : end4.val < end6.val := first
    exact ⟨end4, rfl, by omega⟩
  · rename_i first
    have first : ¬ end4.val < end6.val := first
    exact ⟨end6, rfl, by omega⟩

end IpEffect
