import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.Nd.HostRfc
import LinkLayer.Lemmas.StationSend

/-! # Neighbor Discovery core proofs for `Link<Arrays>`

This file: `schedule_spec`, `owe_up_any_spec`, `owedArps_append`, `owedNds_append`, `unresolvedCount_append`, `isResolve`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerArp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerNdCore

/-! ## Part 2: Owed and owed-up queue helpers -/

theorem schedule_spec (s : ArrayLink) (at' : U64) :
    fictionet_layer_link.Link.schedule Mem s at' =
      ok { s with due := if at' < s.due then at' else s.due } := by
  unfold fictionet_layer_link.Link.schedule
  split <;> rfl

export LinkLayerState (owe_up_spec)

/-- What `owe_up_any_spec` gives about `b`, `s'`. -/
structure OweUpAnySpecPost (s : ArrayLink) (item : OwedUp) (b : Bool) (s' : ArrayLink) : Prop where
  run : fictionet_layer_link.Link.owe_up Mem s item = ok (b, s')
  start_eq : s'.owed_up_start = s.owed_up_start
  len_le : s'.owed_up_len.val ≤ 32
  owed_up_len_le : s.owed_up_len.val ≤ s'.owed_up_len.val
  frame : s' = { s with owed_up := s'.owed_up, owed_up_len := s'.owed_up_len }
  ring : (ringElems s'.owed_up.val s'.owed_up_start.val s'.owed_up_len.val 32).map readOwedUp =
      _root_.Link.Calls.pushOwedUp (some 16)
        ((ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val 32).map readOwedUp)
        [readOwedUp item]

theorem owe_up_any_spec (s : ArrayLink) (item : OwedUp)
    (hs : s.owed_up_start.val < 32) (hlen : s.owed_up_len.val ≤ 32) :
    ∃ b s', OweUpAnySpecPost s item b s' := by
  by_cases hlt : s.owed_up_len.val < 16
  · obtain ⟨s', owe_up_post⟩ := owe_up_spec s item hs hlt
    have howe := owe_up_post.run
    have hst := owe_up_post.start_eq
    have hlen' := owe_up_post.len_eq
    have heq := owe_up_post.frame
    have hring := owe_up_post.ring
    refine ⟨true, s', { run := howe,
                        start_eq := hst,
                        len_le := by omega,
                        owed_up_len_le := by omega,
                        frame := heq,
                        ring := ?_ }⟩
    rw [hring, List.map_append, List.map_singleton]
    have hrl : ((ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val 32).map readOwedUp).length =
        s.owed_up_len.val := by simp [ringElems]
    simp [_root_.Link.Calls.pushOwedUp, hrl, Nat.not_le.mpr hlt]
  · have h16 : (OWED_UP : Usize).val = 16 := by simp [OWED_UP]
    have hnot : ¬ (s.owed_up_len < OWED_UP) := fun h => hlt (by scalar_tac)
    refine ⟨false, s, { run := ?_,
                        start_eq := rfl,
                        len_le := hlen,
                        owed_up_len_le := le_refl _,
                        frame := rfl,
                        ring := ?_ }⟩
    · unfold fictionet_layer_link.Link.owe_up fictionet_layer_link.Link.queue_up
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    · have hrl :
          ((ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val 32).map readOwedUp).length =
            s.owed_up_len.val := by simp [ringElems]
      simp [_root_.Link.Calls.pushOwedUp, hrl, Nat.le_of_not_gt hlt]

theorem owedArps_append (l1 l2 : List Owed) : owedArps (l1 ++ l2) = owedArps l1 ++ owedArps l2 :=
  List.filterMap_append

theorem owedNds_append (l1 l2 : List Owed) : owedNds (l1 ++ l2) = owedNds l1 ++ owedNds l2 :=
  List.filterMap_append

theorem unresolvedCount_append (l1 l2 : List Owed) :
    unresolvedCount (l1 ++ l2) = unresolvedCount l1 + unresolvedCount l2 :=
  List.countP_append

/-- A queued unicast Neighbor Advertisement to `dst` still waiting for `dst`'s
link-layer address (the native `drop_oldest_unresolved` test). -/
def isResolve : ndwire.TargetLink → Bool
  | .Resolve => true
  | .Known => false

/-- What `ready_owed_offset_loop_spec` gives about `r`. -/
structure ReadyOwedOffsetLoopSpecPost (s : ArrayLink) (k : Usize) (r : Aeneas.Std.Usize) : Prop where
  run : discovery.Link.ready_owed_offset_loop s.owed_start s.owed_len s.owed.to_slice 8#usize k = ok r
  ge : k.val ≤ r.val
  le : r.val ≤ s.owed_len.val
  resolved : (∀ i, k.val ≤ i → i < r.val → ∃ out,
      (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[i]? = some (.Nd out) ∧
      out.target_link = .Resolve)
  at_off : (r.val < s.owed_len.val →
      match (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[r.val]? with
      | some (.Arp _) => True
      | some (.Nd out) => out.target_link = .Known
      | none => False)

theorem ready_owed_offset_loop_spec (s : ArrayLink) (hs : s.owed_start.val < 8) (hlen : s.owed_len.val ≤ 8) :
    ∀ (m : Nat) (k : Usize), s.owed_len.val - k.val = m → k.val ≤ s.owed_len.val →
      ∃ r, ReadyOwedOffsetLoopSpecPost s k r := by
  intro m
  induction m with
  | zero =>
    intro k hm hk
    have hnot : ¬ (k < s.owed_len) := by scalar_tac
    refine ⟨s.owed_len, { run := ?_, ge := hk, le := le_refl _,
                          resolved := fun i h1 h2 => by omega, at_off := fun h => by omega }⟩
    rw [discovery.Link.ready_owed_offset_loop.eq_1, ite_eq_right_of_eq_false _ _ (eq_false hnot)]
  | succ m ih =>
    intro k hm hk
    have hloop : discovery.Link.ready_owed_offset_loop s.owed_start s.owed_len s.owed.to_slice 8#usize k = _ :=
      discovery.Link.ready_owed_offset_loop.eq_1 ..
    have hlt : k < s.owed_len := by scalar_tac
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)] at hloop
    have h8v : (8#usize).val = 8 := rfl
    obtain ⟨idx, hidx, hidxv⟩ := ring_at_spec s.owed_start k 8#usize hs (by omega) (by decide)
    rw [h8v] at hidxv
    rw [hidx, Std.bind_ok] at hloop
    have hidx8 : idx.val < 8 := by rw [hidxv]; omega
    obtain ⟨item, hitem, hitemv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.owed.to_slice idx (by simp [Slice.length, Array.val_to_slice, owed_len_8]; omega))
    rw [hitem, Std.bind_ok] at hloop
    have hrl : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).length = s.owed_len.val := by simp [ringElems]
    have hget : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[k.val]? = some item := by
      rw [List.getElem?_eq_getElem (by omega)]
      simp only [ringElems, List.getElem_map, List.getElem_range]
      have hlt_o : idx.val < s.owed.val.length := by rw [owed_len_8]; omega
      rw [← hidxv, LinkStationSend.getD_eq _ _ _ hlt_o]
      simpa [Array.val_to_slice] using congrArg some hitemv.symm
    cases item with
    | Arp a =>
      exact ⟨k, { run := hloop.trans rfl, ge := le_refl _, le := hk,
                  resolved := fun i h1 h2 => by omega, at_off := fun _ => by rw [hget]; trivial }⟩
    | Nd out =>
      cases htl : out.target_link with
      | Known =>
        simp only [htl, Std.bind_ok, ↓reduceIte] at hloop
        exact ⟨k, { run := hloop.trans rfl, ge := le_refl _, le := hk,
                    resolved := fun i h1 h2 => by omega, at_off := fun _ => by rw [hget]; exact htl }⟩
      | Resolve =>
        simp only [htl, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at hloop
        obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec
          (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
        rw [hk1, Std.bind_ok] at hloop
        obtain ⟨r, hpost⟩ := ih k1 (by scalar_tac) (by scalar_tac)
        have h1 := hpost.ge
        have h3 := hpost.resolved
        refine ⟨r, { run := hloop.trans hpost.run, ge := by omega, le := hpost.le,
                     resolved := fun i hi1 hi2 => ?_, at_off := hpost.at_off }⟩
        by_cases hik : i = k.val
        · subst hik; exact ⟨out, hget, htl⟩
        · exact h3 i (by scalar_tac) hi2

/-- What `ready_owed_offset_spec` gives about `r`. -/
structure ReadyOwedOffsetSpecPost (s : ArrayLink) (r : Aeneas.Std.Usize) : Prop where
  run : discovery.Link.ready_owed_offset Mem s = ok r
  le : r.val ≤ s.owed_len.val
  ready_all : (∀ i < r.val, ∃ out,
      (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[i]? = some (.Nd out) ∧
      out.target_link = .Resolve)
  at_off : (r.val < s.owed_len.val →
      match (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[r.val]? with
      | some (.Arp _) => True
      | some (.Nd out) => out.target_link = .Known
      | none => False)

theorem ready_owed_offset_spec (s : ArrayLink)
    (hs : s.owed_start.val < 8) (hlen : s.owed_len.val ≤ 8) :
    ∃ r, ReadyOwedOffsetSpecPost s r := by
  have hlen8 : s.owed.to_slice.len = 8#usize := by
    apply UScalar.eq_of_val_eq; simp [Slice.len, Slice.length, Array.val_to_slice, owed_len_8]
  obtain ⟨r, hpost⟩ :=
    ready_owed_offset_loop_spec s hs hlen s.owed_len.val 0#usize (by simp) (Nat.zero_le _)
  have hall := hpost.resolved
  refine ⟨r, { run := ?_, le := hpost.le, ready_all := fun i hi => hall i (Nat.zero_le _) hi,
               at_off := hpost.at_off }⟩
  unfold discovery.Link.ready_owed_offset
  simp only [mem_owed_ref, array_as_ref_eq, Std.bind_ok]
  rw [hlen8]
  exact hpost.run

/-! ## Part 2 (continued): `drop_oldest_unresolved_spec` and `resolve_owed_na_spec` -/

/-- An unresolved `NdOut` (`target_link = .Resolve`) under `NdNaRel` always has a non-unspecified
unicast source whose Neighbor Cache entry is absent or incomplete. -/
theorem ndNaRel_resolve_src {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State}
    {mac : Std.Array U8 6#usize} {out : ndwire.NdOut} {sol : _root_.Link.Calls.Solicited}
    (hrel : NdNaRel c q mac out sol) (htl : out.target_link = .Resolve) :
    _root_.Link.Nd.isUnspecified sol.ip.src = false ∧
    (q.nd.cache sol.ip.src).all (·.reach == .incomplete) = true ∧
    ip6Of out.destination = sol.ip.src := by
  have hdst := hrel.destination_eq
  have hlink := hrel.target_link_ok
  rw [htl] at hlink
  dsimp only [ndNaReplyOf, _root_.Link.Nd.Host.naReply] at hdst hlink
  by_cases hunspec : sol.ip.src = _root_.Link.Nd.unspecified
  · simp only [hunspec, ↓reduceIte] at hlink
    have hall : _root_.Link.Nd.isMulticast _root_.Link.Nd.allNodes = true := by decide
    rw [hall] at hlink; exact absurd hlink.1 (by decide)
  · simp only [hunspec, ↓reduceIte] at hdst hlink
    have hnu : _root_.Link.Nd.isUnspecified sol.ip.src = false := by
      rw [← hdst, LinkLayerState.isUnspecified_ip6Of]
      simp only [decide_eq_false_iff_not]
      intro e; exact hunspec (by rw [← hdst, e, LinkLayerState.ip6Of_zero])
    exact ⟨hnu, hlink.2, hdst⟩

/-- A `NdOut` whose destination is not `ALL_NODES` has `sol.ip.src = ip6Of out.destination` and
`isUnspecified sol.ip.src = false`. -/
theorem ndNaRel_non_allNodes_src {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State}
    {mac : Std.Array U8 6#usize} {out : ndwire.NdOut} {sol : _root_.Link.Calls.Solicited}
    (hrel : NdNaRel c q mac out sol) (hne : out.destination ≠ nd.ALL_NODES) :
    _root_.Link.Nd.isUnspecified sol.ip.src = false ∧
    ip6Of out.destination = sol.ip.src := by
  have hdst := hrel.destination_eq
  dsimp only [ndNaReplyOf, _root_.Link.Nd.Host.naReply] at hdst
  by_cases hunspec : sol.ip.src = _root_.Link.Nd.unspecified
  · simp only [hunspec, ↓reduceIte] at hdst
    exact absurd (ip6Of_inj (hdst.trans ip6Of_allNodes.symm)) hne
  · simp only [hunspec, ↓reduceIte] at hdst
    have hnu : _root_.Link.Nd.isUnspecified sol.ip.src = false := by
      rw [← hdst, LinkLayerState.isUnspecified_ip6Of]
      simp only [decide_eq_false_iff_not]
      intro e; exact hunspec (by rw [← hdst, e, LinkLayerState.ip6Of_zero])
    exact ⟨hnu, hdst⟩

theorem isMulticast_ip6Of_iff (x : U128) :
    _root_.Link.Nd.isMulticast (ip6Of x) = true ↔ x.val / 2 ^ 120 = 0xff := by
  obtain ⟨b, hb, hbv⟩ := LinkStationSend.ok_of_spec (LinkNdHostRfc.is_multicast_spec x)
  unfold nd.is_multicast at hb
  obtain ⟨z, hz, hzv1, _⟩ := LinkStationSend.ok_of_spec
    (U128.ShiftRight_IScalar_spec x 120#i32 (by decide) (by decide))
  rw [hz, Std.bind_ok, ok.injEq] at hb
  have hzv' : z.val = x.val / 2 ^ 120 := by simpa [Nat.shiftRight_eq_div_pow] using hzv1
  have hmc : _root_.Link.Nd.isMulticast (ip6Of x) = decide (z = 255#u128) := by
    have h1 : _root_.Link.Nd.isMulticast (ip6Of x) = b := by simpa [ip6Of, LinkLayerState.bytes16] using hbv.symm
    rw [h1, ← hb]
  rw [hmc, decide_eq_true_eq]
  exact ⟨fun e => by rw [← hzv', e]; rfl, fun e => UScalar.eq_of_val_eq (by rw [hzv', e]; rfl)⟩

theorem isMulticast_ip6Of_false (x : U128) (h : x.val / 2 ^ 120 ≠ 0xff) :
    _root_.Link.Nd.isMulticast (ip6Of x) = false :=
  Bool.eq_false_iff.mpr fun ht => h ((isMulticast_ip6Of_iff x).mp ht)

theorem isUnspecified_ip6Of_iff (x : U128) :
    _root_.Link.Nd.isUnspecified (ip6Of x) = true ↔ x = 0#u128 := by
  rw [isUnspecified_ip6Of, decide_eq_true_eq]

theorem isLoopback_ip6Of_iff (x : U128) :
    _root_.Link.Nd.isLoopback (ip6Of x) = true ↔ x = 1#u128 := by
  rw [isLoopback_ip6Of, decide_eq_true_eq]

theorem list_forall2_append {α β : Type} {R : α → β → Prop} {l1 l2 : List α} {y1 y2 : List β}
    (h1 : List.Forall₂ R l1 y1) (h2 : List.Forall₂ R l2 y2) :
    List.Forall₂ R (l1 ++ l2) (y1 ++ y2) := by
  induction h1 with
  | nil => exact h2
  | cons hab _ ih => exact .cons hab ih

theorem list_forall2_mem_left {α β : Type} {R : α → β → Prop} {l : List α} {ys : List β}
    (h : List.Forall₂ R l ys) {a : α} (ha : a ∈ l) : ∃ b ∈ ys, R a b := by
  induction h with
  | nil => cases ha
  | cons hab _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · obtain ⟨b, hb, hr⟩ := ih ha'; exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩

/-- What `list_forall2_split_mid` gives about `y1`, `b`, `y2`. -/
structure ListForall2SplitMidPost (α : Type) (β : Type) (R : α → β → Prop) (l1 : List α) (l2 : List α) (a : α) (ys : List β) (y1 : List β) (b : β) (y2 : List β) : Prop where
  split : ys = y1 ++ b :: y2
  pre_rel : List.Forall₂ R l1 y1
  mid_rel : R a b
  post_rel : List.Forall₂ R l2 y2

theorem list_forall2_split_mid {α β : Type} {R : α → β → Prop} :
    ∀ {l1 l2 : List α} {a : α} {ys : List β},
      List.Forall₂ R (l1 ++ a :: l2) ys →
      ∃ y1 b y2, ListForall2SplitMidPost α β R l1 l2 a ys y1 b y2 := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 a ys h
    cases h with
    | cons hab h2 => exact ⟨[], _, _, { split := rfl,
                                        pre_rel := .nil,
                                        mid_rel := hab,
                                        post_rel := h2 }⟩
  | cons x xs ih =>
    intro l2 a ys h
    cases h with
    | cons hxy hrest =>
      obtain ⟨y1, b, y2, rfl, h1, hab, h2⟩ := ih hrest
      exact ⟨_ :: y1, b, y2, { split := rfl,
                               pre_rel := .cons hxy h1,
                               mid_rel := hab,
                               post_rel := h2 }⟩

theorem unresolvedCount_pos_iff_exists (l : List Owed) :
    0 < unresolvedCount l ↔ ∃ out ∈ owedNds l, out.target_link = .Resolve := by
  induction l with
  | nil => simp [unresolvedCount, owedNds]
  | cons x xs ih =>
    cases x with
    | Arp a =>
      unfold unresolvedCount at ih ⊢
      simp only [List.countP_cons, Bool.false_eq_true, ↓reduceIte, owedNds, List.filterMap_cons]
      exact ih
    | Nd out =>
      unfold unresolvedCount at ih ⊢
      simp only [List.countP_cons, owedNds, List.filterMap_cons, List.mem_cons]
      rcases out with ⟨hdr, src, dst, opt, dstm, anyc, tl⟩
      cases tl with
      | Resolve =>
        simp only [↓reduceIte]
        exact ⟨fun _ => ⟨_, Or.inl rfl, rfl⟩, fun _ => by omega⟩
      | Known =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        constructor
        · intro h; obtain ⟨o, ho, hr⟩ := ih.mp h; exact ⟨o, Or.inr ho, hr⟩
        · rintro ⟨o, rfl | ho, hr⟩
          · cases hr
          · exact ih.mpr ⟨o, ho, hr⟩

theorem ringElems_set_at {α : Type} [Inhabited α] (buf : List α) (start len cap k : Nat) (v : α)
    (hlen_buf : buf.length = cap) (hstart : start < cap) (hlen : len ≤ cap) (hk : k < len) :
    ringElems (buf.set ((start + k) % cap) v) start len cap =
      (ringElems buf start len cap).set k v := by
  apply List.ext_getElem
  · simp [ringElems]
  · intro i hi1 hi2
    have hilen : i < len := by simpa [ringElems] using hi1
    simp only [ringElems, List.getElem_map, List.getElem_range, List.getElem_set]
    have hlt_b : (start + i) % cap < buf.length := by rw [hlen_buf]; exact Nat.mod_lt _ (by omega)
    have hlt_s : (start + i) % cap < (buf.set ((start + k) % cap) v).length := by
      rw [List.length_set]; exact hlt_b
    rw [LinkStationSend.getD_eq _ _ _ hlt_s]
    by_cases hik : k = i
    · subst hik
      simp only [↓reduceIte]
      rw [List.getElem_set_self]
    · have hne_mod : (start + k) % cap ≠ (start + i) % cap := by
        intro heq
        have h1 : (start + k) % cap = if start + k < cap then start + k else start + k - cap := by
          split_ifs with h
          · exact Nat.mod_eq_of_lt h
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have h2 : (start + i) % cap = if start + i < cap then start + i else start + i - cap := by
          split_ifs with h
          · exact Nat.mod_eq_of_lt h
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [h1, h2] at heq
        split_ifs at heq <;> omega
      simp only [hik, ↓reduceIte]
      rw [List.getElem_set_ne hne_mod, LinkStationSend.getD_eq _ _ _ hlt_b]

theorem usize_add1_bound {k : Usize} (hk : k.val < 16) : k.val + (1#usize).val ≤ Usize.max := by
  scalar_tac

theorem nat_sub_sub_one {a b c m : Nat} (h1 : a = b - 1) (h2 : c ≤ b) (h3 : b - c = m + 1) :
    c ≤ a ∧ a - c = m := by omega

theorem nat_sub_succ {b c d m : Nat} (h1 : d = c + 1) (h2 : c ≤ b) (h3 : b - c = m + 1) :
    d ≤ b ∧ b - d = m := by omega

theorem resolve_owed_na_loop_spec {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State}
    (dst : U128) (en : nd.Entry)
    (hdst_ne : dst ≠ nd.ALL_NODES)
    (hreach : en.reach ≠ .Incomplete)
    (hcache : q.nd.cache (ip6Of dst) = some (readEntry en)) :
    ∀ (m : Nat) (s : ArrayLink) (k : Usize),
      StateInv c s q →
      k.val ≤ s.owed_len.val →
      s.owed_len.val - k.val = m →
      ∃ s' : ArrayLink,
        discovery.Link.resolve_owed_na_loop Mem s s.now dst en.link 8#usize k =
          ok (s'.medium, s'.address, s'.addresses, s'.addresses_len, s'.ipv4_broadcasts,
            s'.neighbours, s'.keep_ms, s'.nd, s'.owed, s'.owed_start,
            s'.owed_len, s'.owed_up, s'.owed_up_start, s'.owed_up_len,
            s'.now, s'.due, s'.unheld_since, s'.arp_due) ∧
        s' = { s with owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len } ∧
        StateInv c s' q := by
  intro m
  induction m with
  | zero =>
    intro s k inv hk hm
    rw [discovery.Link.resolve_owed_na_loop.eq_1]
    have hnot : ¬ (k < s.owed_len) := by scalar_tac
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    exact ⟨s, rfl, rfl, inv⟩
  | succ m ih =>
    intro s k inv hk hm
    rw [discovery.Link.resolve_owed_na_loop.eq_1]
    have hlt : k < s.owed_len := by scalar_tac
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    have h8v : (8#usize).val = 8 := rfl
    have h1v : (1#usize).val = 1 := rfl
    have hs := inv.owed_start_lt
    have hlen := inv.owed_len_le
    obtain ⟨idx, hidx, hidxv⟩ := ring_at_spec s.owed_start k 8#usize hs (by omega) (by decide)
    rw [h8v] at hidxv
    rw [hidx, Std.bind_ok, mem_owed_ref, Std.bind_ok]
    have hidx8 : idx.val < 8 := by rw [hidxv]; omega
    obtain ⟨item, hitem, hitemv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.owed.to_slice idx (by simp [Slice.length, Array.val_to_slice, owed_len_8]; omega))
    rw [hitem, Std.bind_ok]
    have hrl : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).length = s.owed_len.val := by simp [ringElems]
    have hitem_eq : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[k.val]'(by omega) = item := by
      simp only [ringElems, List.getElem_map, List.getElem_range]
      have hlt_o : idx.val < s.owed.val.length := by rw [owed_len_8]; omega
      rw [← hidxv, LinkStationSend.getD_eq _ _ _ hlt_o]
      simpa [Array.val_to_slice] using hitemv.symm
    cases item with
    | Arp a =>
      obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      have hk1e : k1.val = k.val + 1 := by rw [hk1v, h1v]
      obtain ⟨s', hs', hs'_eq, inv'⟩ := ih s k1 inv (by omega) (by omega)
      exact ⟨s', by simp only [hk1, Std.bind_ok, hs'], hs'_eq, inv'⟩
    | Nd out =>
      by_cases hdeq : out.destination = dst
      · simp only [hdeq, ↓reduceIte]
        have hexp : ∃ (w : When) (expired : Bool),
            (match out.anycast_at with
             | When.Never => ok (When.Never, false)
             | When.At t => do
                 let i ← nd.MAX_RTR_SOLICITATION_DELAY_MS + 1#u64
                 let expired1 ← elapsed s.now t i
                 ok (out.anycast_at, expired1)) = ok (w, expired) ∧
            w = out.anycast_at ∧
            (expired = true ↔ ∃ t : U64, out.anycast_at = .At t ∧ t.val + 1001 ≤ s.now.val) := by
          cases hat : out.anycast_at with
          | Never => exact ⟨When.Never, false, rfl, rfl, by simp⟩
          | At t =>
            obtain ⟨c1, hc1, hc1v⟩ := LinkStationSend.ok_of_spec
              (U64.add_spec (x := nd.MAX_RTR_SOLICITATION_DELAY_MS) (y := 1#u64) (by
                simp [nd.MAX_RTR_SOLICITATION_DELAY_MS]; have := u64_max_nat; scalar_tac))
            have hc1_val : c1.val = 1001 := by
              have h1000 : nd.MAX_RTR_SOLICITATION_DELAY_MS.val = 1000 := by simp [nd.MAX_RTR_SOLICITATION_DELAY_MS]
              have h1 : (1#u64).val = 1 := rfl
              omega
            have hb := elapsed_spec s.now t c1
            refine ⟨When.At t, decide (t.val + c1.val ≤ s.now.val), ?_, rfl, ?_⟩
            · simp only [hc1, hb, Std.bind_ok]
            · simp only [decide_eq_true_eq, When.At.injEq, exists_eq_left']
              omega
        obtain ⟨w, expired, hexp_eq, hw_eq, hexp_iff⟩ := hexp
        have hsplit_r : ringElems s.owed.val s.owed_start.val s.owed_len.val 8 =
            (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val ++
              Owed.Nd out :: (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (k.val + 1) := by
          rw [← hitem_eq, ← List.drop_eq_getElem_cons (by omega), List.take_append_drop]
        have hnds_split : owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) =
            owedNds ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val) ++
              out :: owedNds ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (k.val + 1)) := by
          conv_lhs => rw [hsplit_r]
          rw [owedNds_append]; simp [owedNds, List.filterMap_cons]
        have hre_ne : (readEntry en).reach ≠ .incomplete := by
          cases hrc : en.reach <;> simp [readEntry, readReach, hrc] at hreach ⊢
        have hre_link : (readEntry en).linkAddr = some (macOf en.link) := by
          cases hrc : en.reach <;> simp [readEntry, hrc] at hreach ⊢
        cases hexp_b : expired with
        | true =>
          obtain ⟨t, ht_eq, ht_le⟩ := hexp_iff.mp hexp_b
          obtain ⟨item', s1, pop_owed_post⟩ :=
            pop_owed_spec s k hs hlen (by omega)
          have hpop := pop_owed_post.run
          have hs1_st := pop_owed_post.owed_start_lt
          have hs1_len := pop_owed_post.owed_len_dec
          have hs1_eq := pop_owed_post.frame
          have hsplit_pop := pop_owed_post.split
          have hs1_ring := pop_owed_post.ring
          have hinv1 : StateInv c s1 q := by
            obtain ⟨dropped, live, hperm, hdrop_inv, hlive⟩ := inv.owed_nd_rel
            rw [hnds_split] at hlive
            obtain ⟨l1, sol, l2, list_forall2_split_mid_post⟩ := list_forall2_split_mid hlive
            obtain rfl := list_forall2_split_mid_post.split
            have hl1 := list_forall2_split_mid_post.pre_rel
            have hrel_sol := list_forall2_split_mid_post.mid_rel
            have hl2 := list_forall2_split_mid_post.post_rel
            have hlive' := list_forall2_append hl1 hl2
            obtain ⟨hsrc_nu, hsrc_eq⟩ := ndNaRel_non_allNodes_src hrel_sol (hdeq ▸ hdst_ne)
            have hanyc : (q.nd.own.any fun o => o.address == sol.target && o.anycast) = true ∧ t.val = sol.received := by
              have ha := hrel_sol.anycast_at_ok
              dsimp only [ndNaAnycastOf] at ha
              split_ifs at ha with h
              · obtain ⟨t', ht', ht'v⟩ := ha
                rw [ht_eq] at ht'; cases ht'; exact ⟨h, ht'v⟩
              · rw [ht_eq] at ha; cases ha
            have hperm1 : q.nd.owedNa.Perm ((sol :: dropped) ++ (l1 ++ l2)) := by
              have hmove : (dropped ++ (l1 ++ sol :: l2)).Perm ((sol :: dropped) ++ (l1 ++ l2)) := by
                have h1 : dropped ++ (l1 ++ sol :: l2) = (dropped ++ l1) ++ sol :: l2 := by simp [List.append_assoc]
                have h2 : (sol :: dropped) ++ (l1 ++ l2) = sol :: ((dropped ++ l1) ++ l2) := by simp [List.append_assoc]
                rw [h1, h2]; exact List.perm_middle
              exact hperm.trans hmove
            have harps1 : owedArps (ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8) =
                owedArps (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) := by
              rw [hs1_ring]; conv_rhs => rw [hsplit_r]
              rw [owedArps_append, owedArps_append]; simp [owedArps, List.filterMap_cons]
            have hnds1 : owedNds (ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8) =
                owedNds ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val) ++
                  owedNds ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (k.val + 1)) := by
              rw [hs1_ring, owedNds_append]
            have hunres1 : unresolvedCount (ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8) ≤
                unresolvedCount (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) := by
              rw [hs1_ring]; conv_rhs => rw [hsplit_r]
              rw [unresolvedCount_append, unresolvedCount_append]
              unfold unresolvedCount; rw [List.countP_cons]; cases out.target_link <;> simp
            have hsf : LinkOwedFrame s s1 := by
              rw [hs1_eq]
              exact { medium := rfl, address := rfl, addresses := rfl, addresses_len := rfl, neighbours := rfl, keep_ms := rfl, nd := rfl, owed_up := rfl, owed_up_start := rfl, owed_up_len := rfl, now := rfl, due := rfl, unheld_since := rfl, arp_due := rfl }
            exact
              { inv with
                medium := hsf.medium.trans inv.medium
                station_hw := by rw [hsf.address]; exact inv.station_hw
                station_mac := by rw [hsf.address]; exact inv.station_mac
                station_timeout := by rw [hsf.keep_ms]; exact inv.station_timeout
                station_broadcasts := by rw [hs1_eq]; exact inv.station_broadcasts
                nb_arp_unresolved_wanted := by rw [hs1_eq]; exact inv.nb_arp_unresolved_wanted
                nb_arp_attempts := by rw [hs1_eq]; exact inv.nb_arp_attempts
                nb_arp_waiting := by rw [hs1_eq]; exact inv.nb_arp_waiting
                nb_arp_cooldown := by rw [hs1_eq]; exact inv.nb_arp_cooldown
                keep_ms_eq := by rw [hsf.keep_ms]; exact inv.keep_ms_eq
                transmits_eq := by rw [hsf.nd]; exact inv.transmits_eq
                dad_one := by rw [hsf.nd]; exact inv.dad_one
                loopback_s := by rw [hsf.nd]; exact inv.loopback_s
                clock_eq := by rw [hsf.now]; exact inv.clock_eq
                addrs4_len := by rw [hsf.addresses_len]; exact inv.addrs4_len
                addrs4_nodup := by rw [hsf.addresses, hsf.addresses_len]; exact inv.addrs4_nodup
                addrs4_eq := by rw [hsf.addresses, hsf.addresses_len]; exact inv.addrs4_eq
                nb_nodup := by rw [hsf.neighbours]; exact inv.nb_nodup
                nb_resolved_in_table := by rw [hsf.neighbours, hsf.keep_ms, hsf.now]; exact inv.nb_resolved_in_table
                table_in_nb := by rw [hsf.neighbours, hsf.keep_ms, hsf.now, hsf.unheld_since]; exact inv.table_in_nb
                table_pro := by rw [hsf.now]; exact inv.table_pro
                asked_bound := by rw [hsf.neighbours, hsf.now]; exact inv.asked_bound
                nb_asked_le := by rw [hsf.neighbours, hsf.now]; exact inv.nb_asked_le
                unheld_le := by rw [hsf.now, hsf.unheld_since]; exact inv.unheld_le
                arp_due_bound := by rw [hsf.addresses_len, hsf.neighbours, hsf.keep_ms, hsf.unheld_since, hsf.arp_due]; exact inv.arp_due_bound
                nb_want_unicast := by rw [hsf.neighbours]; exact inv.nb_want_unicast
                owed_start_lt := hs1_st
                owed_len_le := by omega
                owed_arp_rel := by rw [hsf.address, harps1]; exact inv.owed_arp_rel
                owed_nd_rel := ⟨sol :: dropped, l1 ++ l2, hperm1, fun x hx => by
                  rcases List.mem_cons.mp hx with rfl | hx'
                  · refine Or.inr ⟨hanyc.1, Or.inr ?_, by rw [hsf.now]; omega⟩
                    rw [← hsrc_eq, hdeq, hcache]
                    simp [hre_ne]
                  · simpa [hsf.now] using hdrop_inv x hx',
                  by rw [hsf.address, hnds1]; exact hlive'⟩
                owed_up_start_lt := by rw [hsf.owed_up_start]; exact inv.owed_up_start_lt
                owed_up_len_le := by rw [hsf.owed_up_len]; exact inv.owed_up_len_le
                owed_up_eq := by rw [hsf.owed_up, hsf.owed_up_start, hsf.owed_up_len]; exact inv.owed_up_eq
                own_len_le := by rw [hsf.nd]; exact inv.own_len_le
                own_nonzero := by rw [hsf.nd]; exact inv.own_nonzero
                own_nodup := by rw [hsf.nd]; exact inv.own_nodup
                own_eq := by rw [hsf.nd]; exact inv.own_eq
                dups_mem := by rw [hsf.nd]; exact inv.dups_mem
                own_dad_inv := by rw [hsf.nd, hsf.now]; exact inv.own_dad_inv
                own_refused_inv := by (try rw [hsf.nd]); (try rw [hsf.now]); exact inv.own_refused_inv
                active_count_lt := by rw [hsf.nd]; exact inv.active_count_lt
                cache_nodup := by rw [hsf.nd]; exact inv.cache_nodup
                cache_nonmcast := by rw [hsf.nd]; exact inv.cache_nonmcast
                cache_eq := by rw [hsf.nd]; exact inv.cache_eq
                cache_fields := by rw [hsf.nd, hsf.now]; exact inv.cache_fields
                cache_failed := by rw [hsf.nd]; exact inv.cache_failed
                nd_cooldown := by rw [hsf.nd, hsf.now]; exact inv.nd_cooldown
                owedNs_perm := by rw [hsf.nd]; exact inv.owedNs_perm
                nsTimes_bound := by rw [hsf.nd]; exact inv.nsTimes_bound
                ns_unheld_le := by rw [hsf.nd, hsf.now]; exact inv.ns_unheld_le
                cache_spaced_le_since := by rw [hsf.nd]; exact inv.cache_spaced_le_since
                retransChangedAt_le := by rw [hsf.now]; exact inv.retransChangedAt_le
                routers_nodup := by rw [hsf.nd]; exact inv.routers_nodup
                routers_eq := by rw [hsf.nd]; exact inv.routers_eq
                routers_fields := by rw [hsf.nd, hsf.now]; exact inv.routers_fields
                dests_nodup := by rw [hsf.nd]; exact inv.dests_nodup
                dests_nonmcast := by rw [hsf.nd]; exact inv.dests_nonmcast
                dest_next_lt := by rw [hsf.nd]; exact inv.dest_next_lt
                dests_eq := by rw [hsf.nd]; exact inv.dests_eq
                vars_eq := by rw [hsf.nd]; exact inv.vars_eq
                mtu_bounds := by rw [hsf.nd]; exact inv.mtu_bounds
                retrans_bounds := by rw [hsf.nd]; exact inv.retrans_bounds
                reachable_bounds := by rw [hsf.nd]; exact inv.reachable_bounds
                enabled_eq := by rw [hsf.nd]; exact inv.enabled_eq
                enabled_inv := by rw [hsf.nd, hsf.now]; exact inv.enabled_inv
                rs_len := by rw [hsf.nd, hsf.now]; exact inv.rs_len
                rs_last := by rw [hsf.nd, hsf.now]; exact inv.rs_last
                rs_solicit_at := by rw [hsf.nd]; exact inv.rs_solicit_at
                due_bound := by
                  obtain ⟨h1, h2, h3, h4⟩ := inv.due_bound
                  exact ⟨by rw [hsf.nd, hsf.due]; exact h1,
                         by rw [hsf.nd, hsf.due]; exact h2,
                         by rw [hsf.nd, hsf.due]; exact h3,
                         by rw [hsf.nd, hsf.due]; exact h4⟩ }
          have hs1_now : s1.now = s.now := by rw [hs1_eq]
          have ⟨hkle1, hrem1⟩ := nat_sub_sub_one hs1_len hk hm
          obtain ⟨s', hs', hs'_eq, inv'⟩ := ih s1 k hinv1 hkle1 hrem1
          refine ⟨s', ?_, by rw [hs'_eq, hs1_eq], inv'⟩
          refine Eq.trans (congrArg (· >>= _) hexp_eq) ?_
          rw [bind_tc_ok]
          change (if expired = true then do let (_, self1) ← Link.pop_owed Mem s k; discovery.Link.resolve_owed_na_loop Mem self1 s.now dst en.link 8#usize k else _) = _
          rw [hexp_b, ite_eq_left_of_eq_true _ _ (eq_true rfl), hpop, bind_tc_ok]
          change discovery.Link.resolve_owed_na_loop Mem s1 s.now dst en.link 8#usize k = _
          rw [← hs1_now]; exact hs'
        | false =>
          let out' : ndwire.NdOut := { out with «to» := en.link, anycast_at := w, target_link := .Known }
          obtain ⟨s2, hs2, hs2v⟩ := LinkStationSend.ok_of_spec
            (Slice.update_spec s.owed.to_slice idx (Owed.Nd out') (by simp [Slice.length, Array.val_to_slice, owed_len_8]; omega))
          obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec
            (Usize.add_spec (x := k) (y := 1#usize) (usize_add1_bound (by omega)))
          have hk1e : k1.val = k.val + 1 := by rw [hk1v, h1v]
          let s1 : ArrayLink := { s with owed := arrayMutBack s.owed s2 }
          have hs1_len_eq : s1.owed_len = s.owed_len := rfl
          have hs1_val : s1.owed.val = s.owed.val.set ((s.owed_start.val + k.val) % 8) (Owed.Nd out') := by
            have hpl : s2.val = s.owed.val.set idx.val (Owed.Nd out') := by
              rw [hs2v, slice_set_val, Array.val_to_slice]
            change (arrayMutBack s.owed s2).val = _
            rw [arrayMutBack_val s.owed s2 (by rw [hpl, List.length_set, owed_len_8]; rfl), hpl, hidxv]
          have hs1_ring : ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8 =
              (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val ++
                Owed.Nd out' :: (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (k.val + 1) := by
            change ringElems s1.owed.val s.owed_start.val s.owed_len.val 8 = _
            rw [hs1_val, ringElems_set_at _ _ _ _ _ _ (owed_len_8 s) hs hlen (by omega)]
            conv_lhs => rw [hsplit_r]
            have htl : ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val).length = k.val := by
              rw [List.length_take, hrl]; omega
            rw [List.set_append, ite_eq_right (by omega : ¬ k.val < ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val).length),
                htl, Nat.sub_self, List.set_cons_zero]
          have harps1 : owedArps (ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8) =
              owedArps (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) := by
            rw [hs1_ring]; conv_rhs => rw [hsplit_r]
            rw [owedArps_append, owedArps_append]; simp [owedArps, List.filterMap_cons]
          have hnds1 : owedNds (ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8) =
              owedNds ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val) ++
                out' :: owedNds ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (k.val + 1)) := by
            rw [hs1_ring, owedNds_append]; simp [owedNds, List.filterMap_cons]
          have hunres1 : unresolvedCount (ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8) ≤
              unresolvedCount (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) := by
            rw [hs1_ring]; conv_rhs => rw [hsplit_r]
            rw [unresolvedCount_append, unresolvedCount_append]
            unfold unresolvedCount; rw [List.countP_cons, List.countP_cons]
            cases htl : out.target_link <;> simp [out', htl]
          have hinv1 : StateInv c s1 q := by
            obtain ⟨dropped, live, hperm, hdrop_inv, hlive⟩ := inv.owed_nd_rel
            rw [hnds_split] at hlive
            obtain ⟨l1, sol, l2, list_forall2_split_mid_post⟩ := list_forall2_split_mid hlive
            obtain rfl := list_forall2_split_mid_post.split
            have hl1 := list_forall2_split_mid_post.pre_rel
            have hrel_sol := list_forall2_split_mid_post.mid_rel
            have hl2 := list_forall2_split_mid_post.post_rel
            have hrel' : NdNaRel c q s.address out' sol := by
              refine { hrel_sol with
                target_link_ok := ?_
                anycast_at_ok := by simpa [out', hw_eq] using hrel_sol.anycast_at_ok }
              dsimp only [out']
              split_ifs with hmcast
              · exfalso
                have hdst_rep : ip6Of dst = (ndNaReply q s.address sol).destination := by
                  rw [← hdeq]; exact hrel_sol.destination_eq
                have hcb := inv.cache_eq (ip6Of dst)
                rw [hcache] at hcb
                cases hf : s.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = ip6Of dst)) with
                | none => rw [hf] at hcb; simp at hcb
                | some nb =>
                  have hmem := List.mem_of_find?_eq_some hf
                  have hp := List.find?_some hf
                  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hp
                  have hmc_f := isMulticast_ip6Of_false nb.address (inv.cache_nonmcast nb hmem hp.1)
                  rw [hp.2, hdst_rep] at hmc_f
                  rw [hmc_f] at hmcast; cases hmcast
              · intro en' hen' _
                have hdst_rep : ip6Of dst = (ndNaReply q s.address sol).destination := by
                  rw [← hdeq]; exact hrel_sol.destination_eq
                rw [← hdst_rep, hcache] at hen'
                cases hen'
                exact hre_link
            have hlive1 : List.Forall₂ (NdNaRel c q s.address)
                (owedNds (ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8)) (l1 ++ sol :: l2) := by
              rw [hnds1]
              exact list_forall2_append hl1 (List.Forall₂.cons hrel' hl2)
            exact { inv with
              owed_arp_rel := by rw [harps1]; exact inv.owed_arp_rel
              owed_nd_rel := ⟨dropped, l1 ++ sol :: l2, hperm, hdrop_inv, hlive1⟩ }
          have ⟨hk1le, hk1rem⟩ := nat_sub_succ hk1e hk hm
          rw [← hs1_len_eq] at hk1le hk1rem
          obtain ⟨s', hs', hs'_eq, inv'⟩ := ih s1 k1 hinv1 hk1le hk1rem
          refine ⟨s', ?_, by rw [hs'_eq], inv'⟩
          refine Eq.trans (congrArg (· >>= _) hexp_eq) ?_
          rw [bind_tc_ok]
          have hout_eq : { out with destination := dst, «to» := en.link, anycast_at := w, target_link := .Known } = out' := by
            simp [out', hdeq]
          change (if expired = true then _ else do
            let (s1_, as_mut_back) ← Array.Insts.CoreConvertAsMutSlice.as_mut s.owed
            let s2_ ← Slice.update s1_ idx (Owed.Nd { out with destination := dst, «to» := en.link, anycast_at := w, target_link := .Known })
            let k1_ ← k + 1#usize
            discovery.Link.resolve_owed_na_loop Mem { s with owed := as_mut_back s2_ } s.now dst en.link 8#usize k1_) = _
          rw [hexp_b, ite_eq_right_of_eq_false _ _ (eq_false (by decide)), array_as_mut_eq, bind_tc_ok, hout_eq]
          change (do
            let s2_ ← Slice.update s.owed.to_slice idx (Owed.Nd out')
            let k1_ ← k + 1#usize
            discovery.Link.resolve_owed_na_loop Mem { s with owed := arrayMutBack s.owed s2_ } s.now dst en.link 8#usize k1_) = _
          rw [hs2, bind_tc_ok, hk1, bind_tc_ok]; exact hs'
      · simp only [hdeq, ↓reduceIte]
        obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec
          (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
        have hk1e : k1.val = k.val + 1 := by rw [hk1v, h1v]
        obtain ⟨s', hs', hs'_eq, inv'⟩ := ih s k1 inv (by omega) (by omega)
        exact ⟨s', by simp only [hk1, Std.bind_ok, hs'], hs'_eq, inv'⟩

end LinkLayerNdCore
