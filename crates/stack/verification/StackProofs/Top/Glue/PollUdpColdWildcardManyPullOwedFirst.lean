import StackProofs.Top.Glue.PollUdpColdWildcardManyPullOwedOutcome

/-! # `Udp.queue_failed_v6` takes the first failed row

Every row before the one whose entry it takes has no failed IPv6 lookup. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardManyPullOwedFirst

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

private theorem failed_loop_first (mem : memory.Memory UM U P Rows Addr)
    (t : Rows) (i i1 : Usize) (i2 : U32) (i3 : U128) (t1 : Addr) (i4 i5 i6 : Usize)
    (a : Array U8 32#usize) (i7 i8 : U64) (bm : BootstrapMode UM)
    (o1 : Option fictionet_interface_datagrams.TooBig) (cfg : memory.Config) (count : Usize) :
    ∀ (remaining : Nat) (k : Usize), count.val - k.val = remaining →
      ∀ {t' j j1 j2 j3 t1' j4 j5 o' at' a' j7 j8 bm' o1' cfg'},
        Udp.queue_failed_v6_loop mem t i i1 i2 i3 t1 i4 i5 none i6 a i7 i8 bm o1 cfg count k =
          ok (t', j, j1, j2, j3, t1', j4, j5, o', at', a', j7, j8, bm', o1', cfg') →
        o' ≠ none → ∀ (x : Usize) sock, k.val ≤ x.val → x.val < at'.val →
          mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t x = ok (some sock) →
          sock.tx.len ≠ 0#usize → sock.wait_v6 ≠ .Failed := by
  intro remaining
  induction remaining with
  | zero =>
    intro k left t' j j1 j2 j3 t1' j4 j5 o' at' a' j7 j8 bm' o1' cfg' run some_
    rw [Udp.queue_failed_v6_loop.eq_1, ite_eq_right (by scalar_tac : ¬ k < count)] at run
    have eqs := Library.ok_inj run
    simp only [Prod.mk.injEq] at eqs
    exact (some_ eqs.2.2.2.2.2.2.2.2.1.symm).elim
  | succ remaining ih =>
    intro k left t' j j1 j2 j3 t1' j4 j5 o' at' a' j7 j8 bm' o1' cfg' run some_ x sock lower upper hRow hLen
    have inside : k < count := by scalar_tac
    rw [Udp.queue_failed_v6_loop.eq_1, ite_eq_left inside] at run
    -- A row passed over sends the claim to the rows after it.
    have later : ∀ {r}, (do let k' ← k + 1#usize
                            Udp.queue_failed_v6_loop mem t i i1 i2 i3 t1 i4 i5 none i6 a i7 i8 bm o1 cfg count k') = r →
        r = ok (t', j, j1, j2, j3, t1', j4, j5, o', at', a', j7, j8, bm', o1', cfg') →
        (x = k → sock.wait_v6 ≠ .Failed) → sock.wait_v6 ≠ .Failed := by
      intro r eq hr here
      rw [← eq] at hr
      obtain ⟨k', added, tail⟩ := Library.bind_ok_inv hr
      have value : k'.val = k.val + 1 := by
        obtain ⟨index, call, value⟩ := Library.ok_of_spec
          (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
        obtain rfl := Library.ok_inj (added.symm.trans call)
        exact value
      by_cases first : x = k
      · exact here first
      · have distinct : x.val ≠ k.val := fun eq => first (UScalar.eq_of_val_eq eq)
        exact ih k' (by omega) tail some_ x sock (by omega) upper hRow hLen
    obtain ⟨row, read, run⟩ := Library.bind_ok_inv run
    cases row with
    | none =>
      refine later rfl run fun first => ?_
      subst first; rw [read] at hRow; cases Library.ok_inj hRow
    | some found =>
      cases status : found.wait_v6 with
      | None | Resolving _ =>
        simp only [status, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at run
        refine later rfl run fun first => ?_
        subst first
        obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans hRow))
        rw [status]; intro impossible; cases impossible
      | Failed =>
        simp only [status, Std.bind_ok, ↓reduceIte] at run
        by_cases empty : found.tx.len = 0#usize
        · simp only [empty, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at run
          refine later rfl run fun first => ?_
          subst first
          obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans hRow))
          exact (hLen empty).elim
        · simp only [bne_iff_ne.mpr empty, ↓reduceIte] at run
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          have eqs := Library.ok_inj run
          simp only [Prod.mk.injEq] at eqs
          rw [← eqs.2.2.2.2.2.2.2.2.2.1] at upper
          omega

/-- With the slot empty before and filled after, the row it names is the first
one with a failed lookup. -/
theorem queue_failed_first (mem : memory.Memory UM U P Rows Addr) {s s' : UdpState}
    (free : s.send_error = none) (run : Udp.queue_failed_v6 mem s = ok s')
    (filled : s'.send_error ≠ none) :
    NoFailedLookupBelow mem s.rows s'.send_error_at.val := by
  unfold Udp.queue_failed_v6 at run
  dsimp only at run
  rw [free] at run
  simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at run
  obtain ⟨count, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨t', j, j1, j2, j3, t1', j4, j5, o', at', a', j7, j8, bm', o1', cfg'⟩, loop, run⟩ :=
    Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain rfl := Library.ok_inj run
  exact fun i sock below hRow hLen =>
    failed_loop_first mem _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 0#usize rfl loop filled i sock
      (by simp) below hRow hLen

end ColdWildcardManyPullOwedFirst

#print axioms queue_failed_first

end StackGlue.Poll
