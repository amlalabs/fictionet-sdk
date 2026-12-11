import NetProofs.Lemmas.Configured.Defs
import NetProofs.Lemmas.Configured.LinkCalls
import StackProofs.Effect.Stack.ConfigureLoops
import LinkLayer.Effect.Address4
import IpLayer.Lemmas.Host.IsDirect4Loop
import Library

/-! # `configure`'s IPv4 loop, on the link

`Stack::configure`'s IPv4 loop (`configure_loop1`) gives each address to
IP (`Host::add4`), keeps the directed broadcast of each address IP took
with a prefix shorter than /31 while there is room for four, and installs
every address on the link (`address4`). So the addresses IP took are
`Took` of the list, the broadcasts it kept are the first four of their
`Directed` broadcasts, and the link stays related by a relation that meets
the spec, with no IPv4 neighbour row in use, its clock and its room for
four broadcasts as they were. -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace NetConfigured

variable {R : LinkLayerState.ArrayLink → List _root_.Link.Calls.Ev → LinkDriven.Crossed → Prop}

/-- `Held`, with no IPv4 neighbour row in use, the clock at 0 and room for
four directed broadcasts. -/
def Held4 (R : LinkLayerState.ArrayLink → List _root_.Link.Calls.Ev → LinkDriven.Crossed → Prop)
    (s : LinkLayerState.ArrayLink) : Prop :=
  Held R s ∧ s.neighbours_used = 0#usize ∧ s.now = 0#u64 ∧ s.broadcasts_capacity = 4#usize

theorem held4_address4 (meets : Meets R) {s s' : LinkLayerState.ArrayLink}
    {rq : fictionet_interface_packets.Address4Request} (held : Held4 R s)
    (run : fictionet_layer_link.Link.address4 LinkLayerState.Mem s rq = ok s') : Held4 R s' := by
  obtain ⟨h, used, now, room⟩ := held
  have k := LinkEffect.address4_keeps_parts LinkLayerState.Mem run
  exact ⟨held_address4 meets h run, k.neighbours_used.trans used, k.now.trans now,
    k.broadcasts_capacity.trans room⟩

private theorem take_set_succ (l : List U32) (n : Nat) (x : U32) (lt : n < l.length) :
    (l.set n x).take (n + 1) = l.take n ++ [x] := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_set, List.length_append, List.length_singleton]
    omega
  · intro k hk1 hk2
    simp only [List.length_take, List.length_set] at hk1
    rw [List.getElem_take, List.getElem_set]
    by_cases same : k = n
    · subst same
      simp only [↓reduceIte]
      rw [List.getElem_append_right (by simp only [List.length_take]; omega)]
      simp
    · have ne : n ≠ k := Ne.symm same
      simp only [ne, ↓reduceIte]
      rw [List.getElem_append_left (by simp only [List.length_take]; omega), List.getElem_take]

/-- The IPv4 loop from `i`: IP takes the rest of the addresses by `Took`,
the broadcasts kept are the first four of what was kept so far followed by
the `Directed` broadcasts of what IP took, and a property of the link that
every `address4` keeps (`Held4`, for one) still holds. -/
theorem loop4_link {R MB : Usize} {P : LinkLayerState.ArrayLink → Prop}
    (step : ∀ {s s' : LinkLayerState.ArrayLink} {rq : fictionet_interface_packets.Address4Request},
      P s → fictionet_layer_link.Link.address4 LinkLayerState.Mem s rq = ok s' → P s')
    (addrs4 : Std.Array fictionet_layer_ip.Cidr4 8#usize)
    (len4 : Usize) (len8 : len4.val ≤ 8) :
    ∀ (k : Nat) (host : StackHost R MB) (link : LinkLayerState.ArrayLink) (bc : Std.Array U32 4#usize)
      (cnt i : Usize) (hf : StackHost R MB) (link' : LinkLayerState.ArrayLink) (bc' : Std.Array U32 4#usize)
      (cnt' : Usize),
      len4.val - i.val = k → i.val ≤ len4.val → cnt.val ≤ 4 →
      Stack.configure_loop1 addrs4 len4 host link bc cnt i = ok (hf, link', bc', cnt') →
      P link →
      ∃ taken bs, Took host ((addrs4.val.take len4.val).drop i.val) hf taken ∧ Directed taken bs ∧
        P link' ∧ cnt'.val ≤ 4 ∧
        bc'.val.take cnt'.val = (bc.val.take cnt.val ++ bs).take 4 := by
  have addrs8 : addrs4.val.length = 8 := by simp
  have bc4 : ∀ bc : Std.Array U32 4#usize, bc.val.length = 4 := fun bc => by simp
  intro k
  induction k with
  | zero =>
    intro host link bc cnt i hf link' bc' cnt' hk hi hc run held
    have stop : ¬ (i < len4) := by
      intro lt
      have : i.val < len4.val := lt
      omega
    rw [StackEffect.configure_loop1_eq, ite_eq_right stop] at run
    have e := Library.ok_inj run
    simp only [Prod.mk.injEq] at e
    obtain ⟨_, _, _, _⟩ := e
    subst hf link' bc' cnt'
    have empty : (addrs4.val.take len4.val).drop i.val = [] :=
      List.drop_eq_nil_of_le (by rw [List.length_take]; omega)
    refine ⟨[], [], ?_, .nil, held, hc, ?_⟩
    · rw [empty]; exact .nil
    · rw [List.append_nil]
      exact (List.take_of_length_le (by rw [List.length_take]; omega)).symm
  | succ k ih =>
    intro host link bc cnt i hf link' bc' cnt' hk hi hc run held
    have go : i < len4 := by
      show i.val < len4.val
      omega
    rw [StackEffect.configure_loop1_eq, ite_eq_left go] at run
    simp only [lift, Std.bind_ok] at run
    obtain ⟨cidr, read, run1⟩ := Library.bind_ok_inv run
    obtain ⟨⟨added, host1⟩, add, run2⟩ := Library.bind_ok_inv run1
    try simp only [Std.uncurry_apply_pair] at run2
    obtain ⟨⟨host2, bc1, cnt1, cidr1⟩, branch, run3⟩ := Library.bind_ok_inv run2
    try simp only [Std.uncurry_apply_pair] at run3
    obtain ⟨link1, installed, run4⟩ := Library.bind_ok_inv run3
    obtain ⟨i1, inc, run5⟩ := Library.bind_ok_inv run4
    have next : i1.val = i.val + 1 := by
      obtain ⟨j, hj, hjv⟩ := Library.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      rw [hj] at inc
      cases Library.ok_inj inc
      simpa using hjv
    have i8 : i.val < 8 := by omega
    have cidrIs : cidr = addrs4.val[i.val]'(by omega) := by
      obtain ⟨c, hc', hcv⟩ := Library.ok_of_spec
        (Std.Array.index_usize_spec addrs4 i (by scalar_tac))
      rw [hc'] at read
      cases Library.ok_inj read
      exact hcv
    have rest : (addrs4.val.take len4.val).drop i.val =
        cidr :: (addrs4.val.take len4.val).drop i1.val := by
      rw [List.drop_eq_getElem_cons (by rw [List.length_take]; omega), List.getElem_take, next,
        cidrIs]
    have step : cidr1 = cidr ∧ host2 = host1 ∧ cnt1.val ≤ 4 ∧
        ∀ more hf taken bs, Took host1 more hf taken → Directed taken bs →
          ∃ taken' bs', Took host (cidr :: more) hf taken' ∧ Directed taken' bs' ∧
            (bc1.val.take cnt1.val ++ bs).take 4 = (bc.val.take cnt.val ++ bs').take 4 := by
      cases added with
      | false =>
        rw [ite_eq_right Bool.false_ne_true] at branch
        have e := Library.ok_inj branch
        simp only [Prod.mk.injEq] at e
        obtain ⟨_, _, _, _⟩ := e
        subst host2 bc1 cnt1 cidr1
        exact ⟨rfl, rfl, hc, fun more hf taken bs took dir => ⟨taken, bs, .refused add took, dir, rfl⟩⟩
      | true =>
        rw [ite_eq_left rfl] at branch
        obtain ⟨⟨h, a, j⟩, inner, branch⟩ := Library.bind_ok_inv branch
        try simp only [Std.uncurry_apply_pair] at branch
        have e := Library.ok_inj branch
        simp only [Prod.mk.injEq] at e
        obtain ⟨_, _, _, _⟩ := e
        subst host2 bc1 cnt1 cidr1
        by_cases short : cidr.prefix < 31#u8
        · have shortVal : cidr.prefix.val < 31 := by scalar_tac
          rw [ite_eq_left short] at inner
          obtain ⟨⟨a1, i3⟩, pair, inner⟩ := Library.bind_ok_inv inner
          try simp only [Std.uncurry_apply_pair] at inner
          have e := Library.ok_inj inner
          simp only [Prod.mk.injEq] at e
          obtain ⟨_, _, _⟩ := e
          subst h a j
          by_cases room : cnt < Slice.len (Std.Array.to_slice bc)
          · have roomVal : cnt.val < 4 := by
              have four : (Slice.len (Std.Array.to_slice bc)).val = 4 := by
                simp [Slice.len, Std.Array.val_to_slice]
              have : cnt.val < (Slice.len (Std.Array.to_slice bc)).val := room
              omega
            rw [ite_eq_left room] at pair
            obtain ⟨m, mask, pair⟩ := Library.bind_ok_inv pair
            obtain ⟨a2, update, pair⟩ := Library.bind_ok_inv pair
            obtain ⟨c2, count, pair⟩ := Library.bind_ok_inv pair
            have e := Library.ok_inj pair
            simp only [Prod.mk.injEq] at e
            obtain ⟨_, _⟩ := e
            subst a1 i3
            obtain ⟨a3, hupd, hupdv⟩ := Library.ok_of_spec (Std.Array.update_spec bc cnt
              (cidr.address ||| ~~~m) (by scalar_tac))
            rw [hupd] at update
            have a2v : a2 = bc.set cnt (cidr.address ||| ~~~m) := (Library.ok_inj update).symm.trans hupdv
            obtain ⟨c3, hc3, hc3v⟩ := Library.ok_of_spec
              (Usize.add_spec (x := cnt) (y := 1#usize) (by scalar_tac))
            rw [hc3] at count
            have c2v : c2.val = cnt.val + 1 := by
              rw [← Library.ok_inj count]
              simpa using hc3v
            refine ⟨rfl, rfl, by omega, fun more hf taken bs took dir =>
              ⟨cidr :: taken, _ :: bs, .took add took, .short shortVal mask dir, ?_⟩⟩
            rw [a2v, c2v, Std.Array.set_val_eq, take_set_succ _ _ _ (by rw [bc4]; exact roomVal),
              List.append_assoc, List.singleton_append]
          · rw [ite_eq_right room] at pair
            have e := Library.ok_inj pair
            simp only [Prod.mk.injEq] at e
            obtain ⟨_, _⟩ := e
            subst a1 i3
            have full : 4 ≤ cnt.val := by
              have four : (Slice.len (Std.Array.to_slice bc)).val = 4 := by
                simp [Slice.len, Std.Array.val_to_slice]
              have : ¬ cnt.val < (Slice.len (Std.Array.to_slice bc)).val := room
              omega
            obtain ⟨m, mask, -⟩ := Library.ok_of_spec (IpLayerHost.mask4_spec cidr.prefix)
            refine ⟨rfl, rfl, hc, fun more hf taken bs took dir =>
              ⟨cidr :: taken, _ :: bs, .took add took, .short shortVal mask dir, ?_⟩⟩
            have len : (bc.val.take cnt.val).length = 4 := by
              rw [List.length_take, bc4]
              omega
            rw [List.take_left' len, List.take_left' len]
        · have longVal : 31 ≤ cidr.prefix.val := by scalar_tac
          rw [ite_eq_right short] at inner
          have e := Library.ok_inj inner
          simp only [Prod.mk.injEq] at e
          obtain ⟨_, _, _⟩ := e
          subst h a j
          exact ⟨rfl, rfl, hc, fun more hf taken bs took dir =>
            ⟨cidr :: taken, bs, .took add took, .long longVal dir, rfl⟩⟩
    obtain ⟨rfl, rfl, hc1, lift1⟩ := step
    obtain ⟨taken, bs, took, dir, held', hc', slice⟩ :=
      ih _ _ _ _ _ _ _ _ _ (by omega) (by omega) hc1 run5
        (step held installed)
    obtain ⟨taken', bs', took', dir', same⟩ := lift1 _ hf taken bs took dir
    refine ⟨taken', bs', ?_, dir', held', hc', slice.trans same⟩
    rw [rest]
    exact took'

end NetConfigured
