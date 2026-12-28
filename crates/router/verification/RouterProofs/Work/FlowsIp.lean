import FictionetProtoIpCounted.ipv6_fixed
import FictionetProtoIpCounted.ipv6_upper
import FictionetProtoIpCounted.ipv6_upper_skipping_ah
import FictionetProtoIpCounted.ipv6_decode
import IpWork.Loops.FixedBytes
import Ipv6Walk
import RouterProofs.Work.Common
import CoreProofs.Lemmas.CountedBound

/-! # Tight linear step bounds for IPv6 packet inspection

Tight linear bounds on `ipv6::fixed`, `ipv6::upper_skipping_ah`, and
`ipv6::decode` (telescoping `ipv6::walk_loop` over extension headers of size at
least eight octets) used by `RouterProofs.Work.Flows`. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace RouterProofs.Work.FlowsIp

open fictionet_proto_ip.Counted

private theorem slice_index_lt {T : Type _} (p : Slice T) (i : Usize) (x : T)
    (h : p.index_usize i = ok x) : i.val < (Slice.len p).val := by
  have hget : p.val[i.val]? = some x := by
    simp only [Slice.index_usize] at h
    split at h <;> simp_all
  rw [Slice.len_val]
  exact (List.getElem?_eq_some_iff.mp hget).1

private theorem be128_tight (b : Slice Std.U8) (a : Std.Usize) :
    Bounded (ipv6.be128 b a) 17 := by
  unfold ipv6.be128
  bound_done

private theorem jumbo_value_tight (p : Slice Std.U8) (a b : Std.Usize) :
    Bounded (ipv6.jumbo_value p a b) 9 := by
  unfold ipv6.jumbo_value
  bound_done

theorem ipv6_fixed_tight (p : Slice Std.U8) :
    Bounded (ipv6.fixed p) 45 := by
  have hbe := be128_tight p
  unfold ipv6.fixed
  bound_done

private theorem extension_advance_ge8 (n l : U8) (size : Usize) (c : Nat)
    (h : (ipv6.extension_size n l).run = ok (size, c)) : 8 ≤ size.val := by
  have he := (ipv6.extension_size.erase n l size).2 ⟨c, h⟩
  have hs := Ipv6Walk.extsize_spec n l
  rw [he, WP.spec_ok] at hs
  rw [hs]
  unfold FictionetSpec.Ip.extSize
  split
  · omega
  · split <;> omega

private theorem lift_saturating_sub (a b r : Usize)
    (h : Std.lift (core.num.Usize.saturating_sub a b) = ok r) :
    r.val = a.val - b.val := by
  simp only [Std.lift, ok.injEq] at h
  subst h
  have hb := a.hBounds
  have h1 : (core.num.Usize.saturating_sub a b).val =
      (max 0 (a.val - b.val)) % 2 ^ UScalarTy.Usize.numBits := by
    simp only [core.num.Usize.saturating_sub, UScalar.saturating_sub, UScalar.val,
      BitVec.toNat_ofNat]
  rw [h1, Nat.mod_eq_of_lt (by omega)]
  omega

theorem walk_to_upper_loop_tight (p : Slice Std.U8) (odd : fictionet_proto_ip.ipv6.OddAh)
    (next : Std.U8) (j : Std.Usize) :
    Bounded (ipv6.walk_to_upper_loop p odd next j) ((Slice.len p).val - j.val + 10) := by
  generalize hk : (Slice.len p).val - j.val = k
  induction k using Nat.strong_induction_on generalizing next j with
  | _ k ih =>
    subst hk
    rw [ipv6.walk_to_upper_loop.eq_def]
    have hindex := slice_index_lt p
    have hsize := extension_advance_ge8
    have hsub := lift_saturating_sub
    have IH : ∀ n nxt, j.val < (Slice.len p).val → j.val + 8 ≤ nxt.val →
        Bounded (ipv6.walk_to_upper_loop p odd n nxt) ((Slice.len p).val - nxt.val + 10) :=
      fun n nxt hstop hnext => ih _ (by scalar_tac) n nxt rfl
    clear ih
    bound_done_split

theorem upper_skipping_ah_tight (p : Slice Std.U8) (next : Std.U8) (j : Std.Usize) :
    Bounded (ipv6.upper_skipping_ah p next j) (p.length + 12) := by
  have hloop := walk_to_upper_loop_tight p .Skipped next j
  unfold ipv6.upper_skipping_ah ipv6.walk_to_upper
  bound_done

theorem chain_complete_loop_tight {R : Type _} (inst : fictionet_proto_ip.ipv6.Recognizes R)
    (p : Slice Std.U8) (stop : Std.Usize) (next : Std.U8) (j : Std.Usize) :
    Bounded (ipv6.chain_complete_loop inst p stop next j) (stop.val - j.val + 10) := by
  generalize hk : stop.val - j.val = k
  induction k using Nat.strong_induction_on generalizing next j with
  | _ k ih =>
    subst hk
    rw [ipv6.chain_complete_loop]
    have hsize := extension_advance_ge8
    have IH : ∀ n nxt, j.val < stop.val → j.val + 8 ≤ nxt.val →
        Bounded (ipv6.chain_complete_loop inst p stop n nxt) (stop.val - nxt.val + 10) :=
      fun n nxt hstop hnext => ih _ (by scalar_tac) n nxt rfl
    clear ih
    bound_done_split

theorem chain_complete_tight {R : Type _} (inst : fictionet_proto_ip.ipv6.Recognizes R)
    (p : Slice Std.U8) (next : Std.U8) (j stop : Std.Usize) :
    Bounded (ipv6.chain_complete inst p next j stop) (stop.val - j.val + 11) := by
  have hloop := chain_complete_loop_tight inst p stop next j
  unfold ipv6.chain_complete
  bound_done

theorem zeros_loop_tight (p : Slice Std.U8) (stop j : Std.Usize) :
    Bounded (ipv6.zeros_loop p stop j) (stop.val - j.val) := by
  generalize hk : stop.val - j.val = k
  induction k using Nat.strong_induction_on generalizing j with
  | _ k ih =>
    subst hk
    rw [ipv6.zeros_loop]
    bound_ite
    · rename_i h
      have IH : ∀ nxt, j.val < nxt.val →
          Bounded (ipv6.zeros_loop p stop nxt) (stop.val - nxt.val) :=
        fun nxt hn => ih _ (by scalar_tac) nxt rfl
      clear ih
      bound_done_split
    · bound_done

theorem zeros_tight (p : Slice Std.U8) (a b : Std.Usize) :
    Bounded (ipv6.zeros p a b) (b.val - a.val + 1) := by
  have hloop := zeros_loop_tight p b a
  unfold ipv6.zeros
  bound_done

theorem find_jumbo_loop_tight (p : Slice Std.U8) (stop j : Std.Usize) :
    Bounded (ipv6.find_jumbo_loop p stop j) (stop.val - j.val + 12) := by
  generalize hk : stop.val - j.val = k
  induction k using Nat.strong_induction_on generalizing j with
  | _ k ih =>
    subst hk
    rw [ipv6.find_jumbo_loop]
    have hjv := jumbo_value_tight p
    bound_ite
    · rename_i h
      have IH : ∀ nxt, j.val < nxt.val →
          Bounded (ipv6.find_jumbo_loop p stop nxt) (stop.val - nxt.val + 12) :=
        fun nxt hn => ih _ (by scalar_tac) nxt rfl
      clear ih
      bound_done_split
    · bound_done

theorem find_jumbo_tight (p : Slice Std.U8) (a b : Std.Usize) :
    Bounded (ipv6.find_jumbo p a b) (b.val - a.val + 13) := by
  have hloop := find_jumbo_loop_tight p b a
  unfold ipv6.find_jumbo
  bound_done

theorem jumbo_field_tight (p : Slice Std.U8) :
    Bounded (ipv6.jumbo_field p) (p.length + 20) := by
  have hfj := find_jumbo_tight p
  unfold ipv6.jumbo_field
  bound_done_split

theorem payload_length_tight (p : Slice Std.U8) (base : Std.Usize) :
    Bounded (ipv6.payload_length p base) (p.length + 25) := by
  have hjf := jumbo_field_tight p
  unfold ipv6.payload_length
  bound_done_split

theorem options_loop_tight {R : Type _} (inst : fictionet_proto_ip.ipv6.Recognizes R)
    (p : Slice Std.U8) (stop base : Std.Usize) (hop : Bool) (j padding count : Std.Usize) :
    Bounded (ipv6.options_loop inst p stop base hop j padding count)
      (4 * (stop.val - j.val) + 10) := by
  generalize hk : stop.val - j.val = k
  induction k using Nat.strong_induction_on generalizing j padding count with
  | _ k ih =>
    subst hk
    rw [ipv6.options_loop]
    have hz := zeros_tight p
    bound_ite
    · rename_i h
      have IH : ∀ nxt p' c', j.val < nxt.val →
          Bounded (ipv6.options_loop inst p stop base hop nxt p' c')
            (4 * (stop.val - nxt.val) + 10) :=
        fun nxt p' c' hn => ih _ (by scalar_tac) nxt p' c' rfl
      clear ih
      bound_done_split
    · bound_done

theorem options_tight {R : Type _} (inst : fictionet_proto_ip.ipv6.Recognizes R)
    (p : Slice Std.U8) (a b : Std.Usize) (carrier : fictionet_proto_ip.ipv6.Carrier)
    (base : Std.Usize) :
    Bounded (ipv6.options inst p a b carrier base) (4 * (b.val - a.val) + 11) := by
  have hloop := options_loop_tight inst p b base
  unfold ipv6.options
  bound_done_split

theorem missing_jumbo_tight {R : Type _} (inst : fictionet_proto_ip.ipv6.Recognizes R)
    (p : Slice Std.U8) :
    Bounded (ipv6.missing_jumbo inst p) (4 * p.length + 25) := by
  have hopt := options_tight inst p
  unfold ipv6.missing_jumbo
  bound_done_split

open RouterProofs.Work.Common

private theorem ipv6_extension_next {R : Type _} (inst : fictionet_proto_ip.ipv6.Recognizes R)
    (p : Slice Std.U8) (bounds : fictionet_proto_ip.ipv6.Bounds)
    (next : Std.U8) (at_ field : Std.Usize) {n' : Std.U8} {a' f' : Std.Usize} {c : Nat}
    (hrun : (ipv6.extension inst p bounds next at_ field).run = ok (.Next n' a' f', c)) :
    at_.val + 8 ≤ a'.val ∧ a'.val ≤ bounds.end.val ∧ c ≤ 4 * (a'.val - at_.val) + 5 := by
  unfold ipv6.extension at hrun
  obtain ⟨_, c0, c1, ht, hrun, hc⟩ := run_bind_inv_explicit hrun
  have hc0 : c0 ≤ 1 := Bounded.tick.run_le ht
  obtain ⟨i, c2, c3, hi, hrun, hc1⟩ := run_bind_inv_explicit hrun
  obtain ⟨hi_ok, hc2⟩ := run_lift_inv hi
  have hi_val := Counted.uscalar_sub_ok hi_ok
  split at hrun
  · cases (run_pure_value_ok hrun).1
  · obtain ⟨i1, c4, c5, hi1, hrun, hc3⟩ := run_bind_inv_explicit hrun
    obtain ⟨_, hc4⟩ := run_lift_inv hi1
    obtain ⟨i2, c6, c7, hi2, hrun, hc5⟩ := run_bind_inv_explicit hrun
    obtain ⟨_, hc6⟩ := run_lift_inv hi2
    obtain ⟨i3, c8, c9, hi3, hrun, hc7⟩ := run_bind_inv_explicit hrun
    obtain ⟨_, hc8⟩ := run_lift_inv hi3
    obtain ⟨i4, c10, c11, hi4, hrun, hc9⟩ := run_bind_inv_explicit hrun
    obtain ⟨_, hc10⟩ := run_lift_inv hi4
    obtain ⟨size, c12, c13, hsize, hrun, hc11⟩ := run_bind_inv_explicit hrun
    obtain ⟨hsize_ok, hc12⟩ := run_lift_inv hsize
    have hsize_val : size.val = (8#usize).val + i4.val := Counted.uscalar_add_ok hsize_ok
    split at hrun
    · cases (run_pure_value_ok hrun).1
    · rename_i hgt
      have hsize_le : size.val ≤ i.val := by scalar_tac
      split at hrun
      · obtain ⟨i5, ca, cb, hi5, hrun, hca⟩ := run_bind_inv_explicit hrun
        obtain ⟨_, hca0⟩ := run_lift_inv hi5
        obtain ⟨i6, cc, cd, hi6, hrun, hcb⟩ := run_bind_inv_explicit hrun
        obtain ⟨_, hcc0⟩ := run_lift_inv hi6
        split at hrun
        · obtain ⟨_, _, _, _, hrun, _⟩ := run_bind_inv_explicit hrun
          cases (run_pure_value_ok hrun).1
        · obtain ⟨i7, ce, cf, hi7, hrun, hcd⟩ := run_bind_inv_explicit hrun
          obtain ⟨_, hce0⟩ := run_lift_inv hi7
          obtain ⟨i8, cg, ch, hi8, hrun, hcf⟩ := run_bind_inv_explicit hrun
          obtain ⟨hi8_ok, hcg0⟩ := run_lift_inv hi8
          have hi8_val := Counted.uscalar_add_ok hi8_ok
          have ⟨heq, hch0⟩ := run_pure_value_ok hrun
          injection heq with _ ha' _
          subst ha'
          refine ⟨by scalar_tac, by scalar_tac, by scalar_tac⟩
      · obtain ⟨carrier, ca, cb, hcar, hrun, hca⟩ := run_bind_inv_explicit hrun
        have hcar0 : ca = 0 := by
          split at hcar <;> exact (run_pure_value_ok hcar).2
        obtain ⟨i5, cc, cd, hi5, hrun, hcb⟩ := run_bind_inv_explicit hrun
        obtain ⟨hi5_ok, hcc0⟩ := run_lift_inv hi5
        have hi5_val := Counted.uscalar_add_ok hi5_ok
        obtain ⟨i6, ce, cf, hi6, hrun, hcd⟩ := run_bind_inv_explicit hrun
        obtain ⟨hi6_ok, hce0⟩ := run_lift_inv hi6
        have hi6_val := Counted.uscalar_add_ok hi6_ok
        obtain ⟨r, cg, ch, hopt, hrun, hcf⟩ := run_bind_inv_explicit hrun
        have hopt_le : cg ≤ 4 * (i6.val - i5.val) + 11 :=
          (options_tight inst p i5 i6 carrier bounds.base).run_le hopt
        cases r with
        | Err _ => cases (run_pure_value_ok hrun).1
        | Ok _ =>
          obtain ⟨i7, ci, cj, hi7, hrun, hch⟩ := run_bind_inv_explicit hrun
          obtain ⟨_, hci0⟩ := run_lift_inv hi7
          have ⟨heq, hcj0⟩ := run_pure_value_ok hrun
          injection heq with _ ha' _
          subst ha'
          refine ⟨by scalar_tac, by scalar_tac, by scalar_tac⟩

private theorem ipv6_fragment_next {R : Type _} (inst : fictionet_proto_ip.ipv6.Recognizes R)
    (p : Slice Std.U8) (bounds : fictionet_proto_ip.ipv6.Bounds) (at_ : Std.Usize)
    {n' : Std.U8} {a' f' : Std.Usize} {c : Nat}
    (hrun : (ipv6.fragment inst p bounds at_).run = ok (.Next n' a' f', c)) :
    at_.val + 8 ≤ a'.val ∧ a'.val ≤ bounds.end.val ∧ c ≤ 4 * (a'.val - at_.val) + 5 := by
  unfold ipv6.fragment at hrun
  obtain ⟨_, c0, c1, ht, hrun, hc⟩ := run_bind_inv_explicit hrun
  have hc0 : c0 ≤ 1 := Bounded.tick.run_le ht
  split at hrun
  · cases (run_pure_value_ok hrun).1
  · obtain ⟨i, c2, c3, hi, hrun, hc1⟩ := run_bind_inv_explicit hrun
    obtain ⟨hi_ok, hc2⟩ := run_lift_inv hi
    have hi_val := Counted.uscalar_sub_ok hi_ok
    split at hrun
    · cases (run_pure_value_ok hrun).1
    · rename_i hlt8
      have hi8 : 8 ≤ i.val := by scalar_tac
      obtain ⟨next, c4, c5, hn, hrun, hc3⟩ := run_bind_inv_explicit hrun
      obtain ⟨_, hc4⟩ := run_lift_inv hn
      obtain ⟨i1, c6, c7, hi1, hrun, hc5⟩ := run_bind_inv_explicit hrun
      obtain ⟨_, hc6⟩ := run_lift_inv hi1
      obtain ⟨word, c8, c9, hbe, hrun, hc7⟩ := run_bind_inv_explicit hrun
      have hc8 : c8 ≤ ipv6.be16.cost := (ipv6.be16.bounded p i1).run_le hbe
      obtain ⟨i2, c10, c11, hi2, hrun, hc9⟩ := run_bind_inv_explicit hrun
      obtain ⟨_, hc10⟩ := run_lift_inv hi2
      obtain ⟨offset, c12, c13, hoff, hrun, hc11⟩ := run_bind_inv_explicit hrun
      obtain ⟨_, hc12⟩ := run_lift_inv hoff
      obtain ⟨i3, c14, c15, hi3, hrun, hc13⟩ := run_bind_inv_explicit hrun
      obtain ⟨_, hc14⟩ := run_lift_inv hi3
      split at hrun
      · cases (run_pure_value_ok hrun).1
      · split at hrun
        · obtain ⟨i4, c16, c17, hi4, hrun, hc15⟩ := run_bind_inv_explicit hrun
          obtain ⟨hi4_ok, hc16⟩ := run_lift_inv hi4
          have hi4_val := Counted.uscalar_add_ok hi4_ok
          have ⟨heq, hc17⟩ := run_pure_value_ok hrun
          injection heq with _ ha' _
          subst ha'
          have hbe1 : ipv6.be16.cost ≤ 4 := by decide
          refine ⟨by scalar_tac, by scalar_tac, by scalar_tac⟩
        · obtain ⟨_, _, _, _, hrun, _⟩ := run_bind_inv_explicit hrun
          obtain ⟨_, _, _, _, hrun, _⟩ := run_bind_inv_explicit hrun
          split at hrun
          · cases (run_pure_value_ok hrun).1
          · obtain ⟨_, _, _, _, hrun, _⟩ := run_bind_inv_explicit hrun
            obtain ⟨_, _, _, _, hrun, _⟩ := run_bind_inv_explicit hrun
            obtain ⟨_, _, _, _, hrun, _⟩ := run_bind_inv_explicit hrun
            obtain ⟨_, _, _, _, hrun, _⟩ := run_bind_inv_explicit hrun
            split at hrun
            · cases (run_pure_value_ok hrun).1
            · obtain ⟨_, _, _, _, hrun, _⟩ := run_bind_inv_explicit hrun
              obtain ⟨_, _, _, _, hrun, _⟩ := run_bind_inv_explicit hrun
              split at hrun <;> cases (run_pure_value_ok hrun).1

private theorem ipv6_step_next {R : Type _} (inst : fictionet_proto_ip.ipv6.Recognizes R)
    (p : Slice Std.U8) (bounds : fictionet_proto_ip.ipv6.Bounds)
    (next : Std.U8) (at_ field : Std.Usize) (first : Bool)
    {n' : Std.U8} {a' f' : Std.Usize} {c : Nat}
    (hrun : (ipv6.step inst p bounds next at_ field first).run = ok (.Next n' a' f', c)) :
    at_.val + 8 ≤ a'.val ∧ a'.val ≤ bounds.end.val ∧ c ≤ 4 * (a'.val - at_.val) + 6 := by
  unfold ipv6.step at hrun
  obtain ⟨_, c0, c1, ht, hrun, hc⟩ := run_bind_inv_explicit hrun
  have hc0 : c0 ≤ 1 := Bounded.tick.run_le ht
  split at hrun
  · cases (run_pure_value_ok hrun).1
  · split at hrun
    · cases (run_pure_value_ok hrun).1
    · split at hrun
      · have ⟨h1, h2, h3⟩ := ipv6_extension_next inst p bounds next at_ field hrun
        omega
      · split at hrun
        · have ⟨h1, h2, h3⟩ := ipv6_fragment_next inst p bounds at_ hrun
          omega
        · split at hrun
          · have hdown := (ipv6.ah.erase p bounds.end at_ field (.Next n' a' f')).2 ⟨c1, hrun⟩
            unfold fictionet_proto_ip.ipv6.ah at hdown
            obtain ⟨_, _, hdown⟩ := bind_ok_inv hdown
            split at hdown
            · cases (ok.injEq.mp hdown)
            · obtain ⟨_, _, hdown⟩ := bind_ok_inv hdown
              obtain ⟨_, _, hdown⟩ := bind_ok_inv hdown
              obtain ⟨_, _, hdown⟩ := bind_ok_inv hdown
              obtain ⟨_, _, hdown⟩ := bind_ok_inv hdown
              split at hdown
              · cases (ok.injEq.mp hdown)
              · split at hdown
                · cases (ok.injEq.mp hdown)
                · obtain ⟨_, _, hdown⟩ := bind_ok_inv hdown
                  obtain ⟨_, _, hdown⟩ := bind_ok_inv hdown
                  split at hdown <;> cases (ok.injEq.mp hdown)
          · split at hrun
            · have hdown := (ipv6.esp.erase p bounds.end at_ field (.Next n' a' f')).2 ⟨c1, hrun⟩
              unfold fictionet_proto_ip.ipv6.esp at hdown
              obtain ⟨_, _, hdown⟩ := bind_ok_inv hdown
              split at hdown
              · cases (ok.injEq.mp hdown)
              · obtain ⟨_, _, hdown⟩ := bind_ok_inv hdown
                split at hdown <;> cases (ok.injEq.mp hdown)
            · cases (run_pure_value_ok hrun).1

private theorem ipv6_step_tight {R : Type _} (inst : fictionet_proto_ip.ipv6.Recognizes R)
    (p : Slice Std.U8) (bounds : fictionet_proto_ip.ipv6.Bounds)
    (next : Std.U8) (at_ field : Std.Usize) (first : Bool) :
    Bounded (ipv6.step inst p bounds next at_ field first) (4 * (bounds.end.val - at_.val) + 25) := by
  have hopt := options_tight inst p
  have hcc := chain_complete_tight inst p
  unfold ipv6.step ipv6.extension ipv6.fragment
  bound_done_split

theorem ipv6_walk_loop_tight {R : Type _} (inst : fictionet_proto_ip.ipv6.Recognizes R)
    (p : Slice Std.U8) (bounds : fictionet_proto_ip.ipv6.Bounds) :
    ∀ (going : fictionet_proto_ip.ipv6.Step) (next : Std.U8) (at_ field : Std.Usize) (first : Bool),
      (∀ n a f, going = .Next n a f → a.val ≤ bounds.end.val) →
      Bounded (ipv6.walk_loop inst going p bounds next at_ field first)
        (match going with
        | .Next _ a _ => 5 * (bounds.end.val - a.val) + 30
        | _ => 0) := by
  intro going
  cases going with
  | End _ =>
    intro next at_ field first _
    rw [ipv6.walk_loop]; exact Bounded.pure_le _ 0
  | Refused _ =>
    intro next at_ field first _
    rw [ipv6.walk_loop]; exact Bounded.pure_le _ 0
  | Next n a f =>
    intro next at_ field first hle
    have ha : a.val ≤ bounds.end.val := hle n a f rfl
    clear hle
    generalize hk : bounds.end.val - a.val = k
    induction k using Nat.strong_induction_on generalizing n a f next at_ field first with
    | _ k ih =>
      subst hk
      apply bounded_of_run
      intro res c hrun
      rw [ipv6.walk_loop] at hrun
      obtain ⟨_, c0, c1, ht, hrun, hc⟩ := run_bind_inv_explicit hrun
      have hc0 : c0 ≤ 1 := Bounded.tick.run_le ht
      obtain ⟨going1, c2, c3, hstep, hrun, hc1⟩ := run_bind_inv_explicit hrun
      cases going1 with
      | End _ =>
        have hc2 := (ipv6_step_tight inst p bounds n a f false).run_le hstep
        rw [ipv6.walk_loop] at hrun
        have hc3 := (run_pure_value_ok hrun).2
        dsimp only at *; omega
      | Refused _ =>
        have hc2 := (ipv6_step_tight inst p bounds n a f false).run_le hstep
        rw [ipv6.walk_loop] at hrun
        have hc3 := (run_pure_value_ok hrun).2
        dsimp only at *; omega
      | Next n' a' f' =>
        have ⟨hadv, ha', hc2⟩ := ipv6_step_next inst p bounds n a f false hstep
        have hc3 := (ih (bounds.end.val - a'.val) (by omega) n' a' f' n a f false ha' rfl).run_le hrun
        dsimp only at *; omega

theorem ipv6_walk_tight {R : Type _} (inst : fictionet_proto_ip.ipv6.Recognizes R)
    (p : Slice Std.U8) (bounds : fictionet_proto_ip.ipv6.Bounds) :
    Bounded (ipv6.walk inst p bounds) (5 * bounds.end.val + 40) := by
  apply bounded_of_run
  intro res c hrun
  unfold ipv6.walk at hrun
  obtain ⟨_, c0, c1, ht, hrun, hc⟩ := run_bind_inv_explicit hrun
  have hc0 : c0 ≤ 1 := Bounded.tick.run_le ht
  obtain ⟨next, c2, c3, hn, hrun, hc1⟩ := run_bind_inv_explicit hrun
  obtain ⟨_, hc2⟩ := run_lift_inv hn
  obtain ⟨going, c4, c5, hstep, hrun, hc3⟩ := run_bind_inv_explicit hrun
  obtain ⟨⟨field, going1⟩, c6, c7, hloop, hrun, hc5⟩ := run_bind_inv_explicit hrun
  dsimp only at hrun
  have hc7 : c7 = 0 := by cases going1 <;> exact (run_pure_value_ok hrun).2
  cases going with
  | End _ =>
    have hc4 := (ipv6_step_tight inst p bounds next fictionet_proto_ip.ipv6.HEADER 6#usize true).run_le hstep
    have hc6 := (ipv6_walk_loop_tight inst p bounds (.End _) next fictionet_proto_ip.ipv6.HEADER
      6#usize true (fun _ _ _ h => by cases h)).run_le hloop
    dsimp only at *; omega
  | Refused _ =>
    have hc4 := (ipv6_step_tight inst p bounds next fictionet_proto_ip.ipv6.HEADER 6#usize true).run_le hstep
    have hc6 := (ipv6_walk_loop_tight inst p bounds (.Refused _) next fictionet_proto_ip.ipv6.HEADER
      6#usize true (fun _ _ _ h => by cases h)).run_le hloop
    dsimp only at *; omega
  | Next n' a' f' =>
    have ⟨hadv, ha', hc4⟩ := ipv6_step_next inst p bounds next fictionet_proto_ip.ipv6.HEADER 6#usize true hstep
    have hc6 := (ipv6_walk_loop_tight inst p bounds (.Next n' a' f') next fictionet_proto_ip.ipv6.HEADER
      6#usize true (fun _ _ _ h => by injection h with _ heq _; subst heq; exact ha')).run_le hloop
    dsimp only at *; omega

theorem ipv6_decode_tight {R : Type _} (inst : fictionet_proto_ip.ipv6.Recognizes R)
    (p : Slice Std.U8) :
    Bounded (ipv6.decode inst p) (10 * p.length + 130) := by
  have hbe := be128_tight p
  have hopt := options_tight inst p
  have hpay := payload_length_tight p
  have hmj := missing_jumbo_tight inst p
  have hwalk := ipv6_walk_tight inst p
  unfold ipv6.decode
  bound_done_split

end RouterProofs.Work.FlowsIp
