import FictionetStack
import CoreProofs.Lemmas.Loop.For
import IpLayer.Lemmas.Host.IsDirect4Loop
import IpLayer.Top.HostAddresses

/-! # Which IPv4 address the socket layer picks

`source_for` with an IPv4 destination: the first requested address on the
destination's network, else the first requested address. `directed_broadcast`
asks whether the destination is the broadcast address of a requested network. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_ip

set_option autoImplicit false

namespace StackGlue.Poll

/-- The destination is on the network of this address. -/
def sourceOnNetwork4 (destination : U32) (c : Cidr4) : Bool :=
  decide (c.prefix.val ≤ 32 ∧ c.address.bv &&& IpLayerHost.maskOf c.prefix.val =
    destination.bv &&& IpLayerHost.maskOf c.prefix.val)

/-- The same in network numbers. -/
theorem sourceOnNetwork4_iff (destination : U32) (c : Cidr4) : sourceOnNetwork4 destination c = true ↔
    c.prefix.val ≤ 32 ∧ c.address.val / 2 ^ (32 - c.prefix.val) = destination.val / 2 ^ (32 - c.prefix.val) := by
  rw [sourceOnNetwork4, decide_eq_true_eq]
  exact and_congr_right fun fits => IpLayerTop.same_network4_iff _ _ _ fits

/-- The first address on the destination's network, else the first address. -/
def sourceChoice4 (addrs : List Cidr4) (destination : U32) : Option U32 :=
  ((addrs.find? (sourceOnNetwork4 destination)).or addrs.head?).map (·.address)

private theorem mask4_run (p : U8) : ∃ m, fictionet_layer_ip.mask4 p = ok m ∧ m.bv = IpLayerHost.maskOf p.val :=
  Library.ok_of_spec (IpLayerHost.mask4_spec p)

private theorem same_network (a b m : U32) : (a &&& m = b &&& m) ↔ (a.bv &&& m.bv = b.bv &&& m.bv) := by
  rw [UScalar.eq_equiv_bv_eq]; rfl

/-- What the loop keeps: the first address seen and the first one on the network. -/
private abbrev Found := Bool × U32 × Bool × U32

private def seen (destination : U32) (f : Found) (c : Cidr4) : Found :=
  (true, if f.1 then f.2.1 else c.address,
    f.2.2.1 || sourceOnNetwork4 destination c,
    if f.2.2.1 then f.2.2.2 else if sourceOnNetwork4 destination c then c.address else f.2.2.2)

private theorem select_loop (addrs : Slice Cidr4) (destination : U32) (limit : Usize) (fits : limit.val ≤ addrs.length) :
    ∀ (f : Found) (at_ : Usize), select_source4_loop addrs destination limit f.1 f.2.1 f.2.2.1 f.2.2.2 at_ =
      ok (((addrs.val.take limit.val).drop at_.val).foldl (seen destination) f) := by
  intro f at_
  generalize distance : limit.val - at_.val = n
  induction n using Nat.strong_induction_on generalizing f at_ with
  | _ n ih =>
  subst n
  rw [select_source4_loop.eq_def]
  by_cases inRange : at_ < limit
  · have lt : at_.val < limit.val := inRange
    obtain ⟨next, added, nextVal⟩ := Loop.loopIndex_next at_ limit inRange
    have inList : at_.val < addrs.val.length := by simp only [Slice.length] at fits; omega
    have read : Slice.index_usize addrs at_ = ok (addrs.val[at_.val]) := by
      obtain ⟨c, run, value⟩ := Library.ok_of_spec (Slice.index_usize_spec addrs at_ (by simpa [Slice.length] using inList))
      rw [run, value]
    have split : (addrs.val.take limit.val).drop at_.val =
        addrs.val[at_.val] :: (addrs.val.take limit.val).drop next.val := by
      rw [nextVal, List.drop_eq_getElem_cons (by rw [List.length_take]; omega), List.getElem_take]
    rw [split, List.foldl_cons]
    generalize addrs.val[at_.val] = c at read
    obtain ⟨m, maskRun, maskVal⟩ := mask4_run c.prefix
    have step (g : Found) := ih _ (by omega) g next rfl
    obtain ⟨hasFirst, first, hasMatch, matched⟩ := f
    simp only [ite_eq_left inRange, read, Std.bind_ok, added]
    have on : sourceOnNetwork4 destination c = true ↔ c.prefix.val ≤ 32 ∧ c.address &&& m = destination &&& m := by
      refine decide_eq_true_iff.trans ?_
      rw [same_network, maskVal]
    by_cases small : c.prefix.val ≤ 32
    · by_cases net : c.address &&& m = destination &&& m
      · have on := on.2 ⟨small, net⟩
        cases hasFirst <;> cases hasMatch <;>
          simp [small, maskRun, lift, net, ← step, seen, on, uncurry_apply_pair]
      · have on : sourceOnNetwork4 destination c = false := Bool.eq_false_iff.2 fun h => net (on.1 h).2
        cases hasFirst <;> cases hasMatch <;>
          simp [small, maskRun, lift, net, ← step, seen, on, uncurry_apply_pair]
    · have on : sourceOnNetwork4 destination c = false := Bool.eq_false_iff.2 fun h => small (on.1 h).1
      cases hasFirst <;> cases hasMatch <;> simp [small, ← step, seen, on, uncurry_apply_pair]
  · have done : (addrs.val.take limit.val).drop at_.val = [] := by
      apply List.drop_eq_nil_of_le
      have : ¬ at_.val < limit.val := inRange
      rw [List.length_take]; omega
    rw [ite_eq_right inRange, done]; rfl

private theorem seen_all (destination : U32) : ∀ (addrs : List Cidr4) (f : Found),
    addrs.foldl (seen destination) f =
      (f.1 || !addrs.isEmpty, if f.1 then f.2.1 else (addrs.head?.map (·.address)).getD f.2.1,
        f.2.2.1 || (addrs.find? (sourceOnNetwork4 destination)).isSome,
        if f.2.2.1 then f.2.2.2 else ((addrs.find? (sourceOnNetwork4 destination)).map (·.address)).getD f.2.2.2) := by
  intro addrs
  induction addrs with
  | nil => intro ⟨a, b, c, d⟩; cases a <;> cases c <;> rfl
  | cons head rest ih =>
    intro ⟨a, b, c, d⟩
    rw [List.foldl_cons, ih]
    cases on : sourceOnNetwork4 destination head <;> cases a <;> cases c <;> simp [seen, on]

/-- `select_source4` answers the choice over the first `len` addresses. -/
theorem select_source4_eq (addrs : Slice Cidr4) (len : Usize) (destination : U32) :
    select_source4 addrs len destination = ok (sourceChoice4 (addrs.val.take len.val) destination) := by
  unfold select_source4
  have limit : ∃ limit : Usize, (if len < Slice.len addrs then ok len else ok (Slice.len addrs)) = ok limit ∧
      limit.val ≤ addrs.length ∧ addrs.val.take limit.val = addrs.val.take len.val := by
    by_cases less : len < Slice.len addrs
    · have : len.val < (Slice.len addrs).val := less
      exact ⟨len, ite_eq_left less, by rw [Slice.len_val] at this; omega, rfl⟩
    · have : ¬ len.val < (Slice.len addrs).val := less
      rw [Slice.len_val] at this
      refine ⟨Slice.len addrs, ite_eq_right less, by rw [Slice.len_val], ?_⟩
      rw [Slice.len_val, List.take_of_length_le (Nat.le_refl _), List.take_of_length_le (by simpa [Slice.length] using this)]
  obtain ⟨limit, limitRun, fits, same⟩ := limit
  dsimp only
  rw [limitRun, Std.bind_ok, select_loop addrs destination limit fits (false, 0#u32, false, 0#u32) 0#usize, Std.bind_ok]
  rw [show (0#usize : Usize).val = 0 from rfl, List.drop_zero, same, seen_all]
  simp only [uncurry_apply_pair, sourceChoice4]
  generalize addrs.val.take len.val = l
  cases found : l.find? (sourceOnNetwork4 destination) with
  | some c => simp
  | none => cases l <;> simp

#print axioms select_source4_eq

end StackGlue.Poll
