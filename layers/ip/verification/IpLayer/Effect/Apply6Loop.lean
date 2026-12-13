import IpLayer.Lemmas.Build
import IpLayer.Inv.Six

/-! # `Host::hold6`: installing the addresses the link reported unique

`hold6_spec`: `Host::hold6` adds each configured address the link reported unique and deprecated
or not (`holdFrom`), in the order configured, and changes nothing else of the host. `Ip::apply6`
calls it for the preferred addresses, then for the deprecated ones (`assignedFrom`). A valid
address goes in whenever the table has room (`add6_adds`, `addrs_valid_one`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend

set_option autoImplicit false

namespace IpLayerSix

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- Writing the place after the first `n` and reading the first `n + 1`. -/
theorem take_set_succ {α : Type} (l : List α) (n : Nat) (x : α) (h : n < l.length) :
    (l.set n x).take (n + 1) = l.take n ++ [x] := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_set, List.length_append, List.length_singleton]
    omega
  · intro k hk1 hk2
    simp only [List.length_take, List.length_set] at hk1
    rw [List.getElem_take, List.getElem_set]
    by_cases hkeq : k = n
    · subst hkeq
      simp only [↓reduceIte]
      rw [List.getElem_append_right (by simp only [List.length_take]; omega)]
      simp [show k - min k l.length = 0 by omega]
    · have hne : n ≠ k := Ne.symm hkeq
      simp only [hne, ↓reduceIte]
      rw [List.getElem_append_left (by simp only [List.length_take]; omega), List.getElem_take]

/-- `Ip::addrs_valid` takes one IPv6 address a host may hold. -/
theorem addrs_valid_one (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (c : Cidr6)
    (hc : c.«prefix».val ≤ 128 ∧ c.address.val / 2 ^ 120 ≠ 255 ∧ c.address.val ≠ 0 ∧
      c.address.val ≠ 1) :
    Ip.addrs_valid mem (Array.to_slice (Std.Array.empty Cidr4))
      (Array.to_slice (Array.make 1#usize [c])) = ok true := by
  obtain ⟨hp, hf, h0, h1⟩ := hc
  unfold Ip.addrs_valid
  rw [Ip.addrs_valid_loop0]
  have e0 : ¬ ((0#usize : Usize) < Slice.len (Array.to_slice (Std.Array.empty Cidr4))) := by
    simp [Array.to_slice, Std.Array.empty, Slice.len]
  simp only [e0, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_ok]
  set sl := Array.to_slice (Array.make 1#usize [c] (by simp))
  have hsl : sl.val = [c] := rfl
  have hl : sl.length = 1 := by simp only [Slice.length, hsl, List.length_singleton]
  clear_value sl
  have spec : Ip.addrs_valid_loop1 sl true 0#usize ⦃ b => b = true ⦄ := by
    rw [Ip.addrs_valid_loop1]
    have l1 : (0#usize < Slice.len sl) := by scalar_tac
    simp only [l1, decide_true, Bool.and_true, ↓reduceIte]
    step as ⟨e, he⟩
    have hec : e = c := he.trans ((List.getElem_of_eq hsl _).trans rfl)
    subst hec
    step as ⟨sh, hsh⟩
    have hshv : sh.val = e.address.val / 2 ^ 120 := by rw [hsh, Nat.shiftRight_eq_div_pow]
    have cond : (decide (e.«prefix» > 128#u8) || decide (sh = 255#u128) || decide (e.address = 0#u128) ||
        decide (e.address = 1#u128)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · intro hgt
        have : e.«prefix».val > (128#u8 : U8).val := hgt
        have h128 : (128#u8 : U8).val = 128 := rfl
        omega
      · intro e2; apply hf; rw [← hshv, e2]; rfl
      · intro e2; apply h0; rw [e2]; rfl
      · intro e2; apply h1; rw [e2]; rfl
    simp only [cond, Bool.false_eq_true, ↓reduceIte]
    step as ⟨k1, hk1⟩
    rw [Ip.addrs_valid_loop1]
    have l2 : ¬ (k1 < Slice.len sl) := by
      intro hlt
      have h2 : k1.val < (Slice.len sl).val := hlt
      have h3 : (Slice.len sl).val = sl.length := rfl
      have h4 : (0#usize : Usize).val = 0 := rfl
      have h5 : (1#usize : Usize).val = 1 := rfl
      omega
    simp only [l2, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
  obtain ⟨b, hb, hbt⟩ := ok_of_spec spec
  rw [hb, hbt]

/-- `Host::add6` adds a valid address when the table has room: the arena reads back with it
after the first `v6_len`. -/
theorem add6_adds (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (hlaws : MemLaws mem)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (c : Cidr6)
    (hc : c.«prefix».val ≤ 128 ∧ c.address.val / 2 ^ 120 ≠ 255 ∧ c.address.val ≠ 0 ∧
      c.address.val ≠ 1)
    (s6 : Slice Cidr6) (hs6 : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref h.v6 = ok s6)
    (arena : h.v6_len.val < s6.length) (limit : h.v6_len.val < h.address_limits.2.val) :
    ∃ (v6' : A6) (n : Usize) (s6' : Slice Cidr6), Host.add6 mem h c = ok (true, { h with v6 := v6', v6_len := n }) ∧
      n.val = h.v6_len.val + 1 ∧
      mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref v6' = ok s6' ∧ s6'.length = s6.length ∧
      s6'.val.take n.val = s6.val.take h.v6_len.val ++ [c] := by
  obtain ⟨back, hmut, hback⟩ := hlaws.mut6 h.v6 s6 hs6
  have full : (decide (h.v6_len >= Slice.len s6) || decide (h.v6_len >= h.address_limits.snd)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    constructor <;> scalar_tac
  obtain ⟨s6', hupd, hs6'_eq⟩ := ok_of_spec (Slice.update_spec s6 h.v6_len c arena)
  have hlen' : s6'.length = s6.length := by rw [hs6'_eq]; simp [Slice.set, Slice.length]
  have hval' : s6'.val = s6.val.set h.v6_len.val c := by
    simp only [hs6'_eq, Slice.set, Slice.setAtNat, Slice.from_val]
  have hadd_spec : h.v6_len + 1#usize ⦃ i1 => i1.val = h.v6_len.val + 1 ⦄ := by
    step as ⟨i1, hi1⟩; omega
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec hadd_spec
  refine ⟨back s6', i1, s6', ?_, hi1v, hback s6' hlen', hlen', ?_⟩
  · rw [IpEffect.add6_eq, addrs_valid_one mem c hc, bind_ok]
    simp only [↓reduceIte]
    rw [hmut, bind_ok]
    change (if (decide (h.v6_len >= Slice.len s6) ||
        decide (h.v6_len >= h.address_limits.snd)) = true then _ else _) = _
    simp only [full, Bool.false_eq_true, ↓reduceIte, hupd, hi1, bind_ok]
  · rw [hi1v, hval']
    exact take_set_succ s6.val h.v6_len.val c arena

/-- The configured addresses from place `k` on that the link reported unique and deprecated
(`dep`) or not, in the order configured: what `Host::hold6`'s loop installs from `k` on. -/
def holdFrom (six : Configured6) (dep : Bool) (k : Nat) : List Cidr6 :=
  (((placesOf six).drop k).filter (fun e => e.2.1 && decide (e.2.2 = dep))).map (·.1)

/-- The configured addresses the link reported unique from place `k` on: the preferred ones,
then the deprecated ones, each in the order configured. From place zero, what `Ip::apply6`
installs. -/
def assignedFrom (six : Configured6) (k : Nat) : List Cidr6 :=
  holdFrom six false k ++ holdFrom six true k

theorem placesOf_length (six : Configured6) (small : six.len.val ≤ 8) :
    (placesOf six).length = six.len.val := by
  have hA : six.addresses.val.length = 8 := six.addresses.property
  have hB : six.assigned.val.length = 8 := six.assigned.property
  have hD : six.deprecated.val.length = 8 := six.deprecated.property
  unfold placesOf
  simp only [List.length_zip, List.length_take, hA, hB, hD]
  omega

theorem holdFrom_step (six : Configured6) (dep : Bool) (k : Nat) (hk : k < six.len.val)
    (small : six.len.val ≤ 8) :
    holdFrom six dep k =
      (if (six.assigned.val[k]'(by have h8 := six.assigned.property; rw [show (8#usize : Usize).val = 8 from rfl] at h8; omega) &&
          decide (six.deprecated.val[k]'(by have h8 := six.deprecated.property; rw [show (8#usize : Usize).val = 8 from rfl] at h8; omega) = dep))
        then [six.addresses.val[k]'(by have h8 := six.addresses.property; rw [show (8#usize : Usize).val = 8 from rfl] at h8; omega)]
        else []) ++ holdFrom six dep (k + 1) := by
  have hl : k < (placesOf six).length := by rw [placesOf_length six small]; exact hk
  have hp : (placesOf six)[k]'hl =
      (six.addresses.val[k]'(by have h8 := six.addresses.property; rw [show (8#usize : Usize).val = 8 from rfl] at h8; omega),
        six.assigned.val[k]'(by have h8 := six.assigned.property; rw [show (8#usize : Usize).val = 8 from rfl] at h8; omega),
        six.deprecated.val[k]'(by have h8 := six.deprecated.property; rw [show (8#usize : Usize).val = 8 from rfl] at h8; omega)) := by
    simp [placesOf]
  unfold holdFrom
  rw [List.drop_eq_getElem_cons hl, hp, List.filter_cons]
  by_cases hc : (six.assigned.val[k]'(by have h8 := six.assigned.property; rw [show (8#usize : Usize).val = 8 from rfl] at h8; omega) &&
      decide (six.deprecated.val[k]'(by have h8 := six.deprecated.property; rw [show (8#usize : Usize).val = 8 from rfl] at h8; omega) = dep)) = true
  · simp only [hc, ↓reduceIte, List.map_cons, List.singleton_append]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, List.nil_append]

theorem holdFrom_end (six : Configured6) (dep : Bool) (k : Nat) (hk : six.len.val ≤ k) :
    holdFrom six dep k = [] := by
  unfold holdFrom placesOf
  rw [List.drop_eq_nil_of_le (by simp; omega)]
  rfl

/-- Of a list of places, the preferred unique ones and the deprecated unique ones are no more
than the list. -/
theorem holdFrom_lengths : ∀ L : List (Cidr6 × Bool × Bool),
    (L.filter (fun e => e.2.1 && decide (e.2.2 = false))).length +
      (L.filter (fun e => e.2.1 && decide (e.2.2 = true))).length ≤ L.length
  | [] => le_refl _
  | e :: L => by
    have ih := holdFrom_lengths L
    rcases e with ⟨c, a, d⟩
    cases a <;> cases d <;> simp_all <;> omega

theorem holdFrom_length_le (six : Configured6) (small : six.len.val ≤ 8) (dep : Bool) :
    (holdFrom six dep 0).length ≤ six.len.val := by
  unfold holdFrom
  rw [List.length_map, List.drop_zero, ← placesOf_length six small]
  exact List.length_filter_le _ _

theorem assignedFrom_length_le (six : Configured6) (small : six.len.val ≤ 8) :
    (holdFrom six false 0).length + (holdFrom six true 0).length ≤ six.len.val := by
  unfold holdFrom
  simp only [List.length_map, List.drop_zero]
  rw [← placesOf_length six small]
  exact holdFrom_lengths _

/-- `Host::hold6`'s loop from place `at`: it adds each configured address from `at` on that the
link reported unique and deprecated (`dep`) or not, in order, and nothing else of the host
changes. -/
theorem hold6_loop_spec (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (hlaws : MemLaws mem)
    (dep : Bool) :
    ∀ (fuel : Nat) (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) («at» : Usize) (s6 : Slice Cidr6),
      host.six.len.val ≤ 8 → host.six.len.val - «at».val = fuel → «at».val ≤ host.six.len.val →
      (∀ e ∈ host.six.addresses.val.take host.six.len.val, e.«prefix».val ≤ 128 ∧
        e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1) →
      host.v6_len.val + (holdFrom host.six dep «at».val).length ≤ host.six.len.val →
      host.six.len.val ≤ host.address_limits.2.val →
      mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok s6 →
      host.six.len.val ≤ s6.length →
      ∃ (v6' : A6) (n : Usize) (s6' : Slice Cidr6),
        Host.hold6_loop mem host dep «at» =
          Host.hold6_loop mem { host with v6 := v6', v6_len := n } dep host.six.len ∧
        mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref v6' = ok s6' ∧ s6'.length = s6.length ∧
        n.val = host.v6_len.val + (holdFrom host.six dep «at».val).length ∧
        s6'.val.take n.val = s6.val.take host.v6_len.val ++ holdFrom host.six dep «at».val := by
  intro fuel
  induction fuel with
  | zero =>
    intro host i s6 small rest hle valid hroom hlim hs6 harena
    have hi : i = host.six.len := by scalar_tac
    subst hi
    refine ⟨host.v6, host.v6_len, s6, rfl, hs6, rfl, ?_, ?_⟩
    · rw [holdFrom_end _ _ _ (le_refl _)]; rfl
    · rw [holdFrom_end _ _ _ (le_refl _), List.append_nil]
  | succ fuel ih =>
    intro host i s6 small rest hle valid hroom hlim hs6 harena
    have hlt : i.val < host.six.len.val := by omega
    rw [Host.hold6_loop, ite_eq_left (by scalar_tac)]
    obtain ⟨b, hb, hbv⟩ := ok_of_spec (Array.index_usize_spec host.six.assigned i (by scalar_tac))
    obtain ⟨d, hd, hdv⟩ := ok_of_spec (Array.index_usize_spec host.six.deprecated i (by scalar_tac))
    obtain ⟨c, hc, hcv⟩ := ok_of_spec (Array.index_usize_spec host.six.addresses i (by scalar_tac))
    have hA : host.six.addresses.val.length = 8 := host.six.addresses.property
    obtain ⟨next, hnext, hnextv⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have hn : next.val = i.val + 1 := by scalar_tac
    rw [hb, bind_ok, hd, bind_ok]
    have hstep := holdFrom_step host.six dep i.val hlt small
    have hbe : (host.six.assigned.val[i.val]'(by have h8 := host.six.assigned.property; rw [show (8#usize : Usize).val = 8 from rfl] at h8; omega)) = b := by
      rw [hbv]
    have hde : (host.six.deprecated.val[i.val]'(by have h8 := host.six.deprecated.property; rw [show (8#usize : Usize).val = 8 from rfl] at h8; omega)) = d := by
      rw [hdv]
    rw [hbe, hde] at hstep
    by_cases hcond : (b && decide (d = dep)) = true
    · simp only [hcond, ↓reduceIte] at hstep
      have hcvalid : c.«prefix».val ≤ 128 ∧ c.address.val / 2 ^ 120 ≠ 255 ∧ c.address.val ≠ 0 ∧
          c.address.val ≠ 1 := by
        apply valid
        have m := List.getElem_mem (l := host.six.addresses.val.take host.six.len.val) (n := i.val)
          (by simp only [List.length_take]; omega)
        rw [List.getElem_take] at m
        rw [hcv]
        exact m
      have hce : (host.six.addresses.val[i.val]'(by have h8 := host.six.addresses.property; rw [show (8#usize : Usize).val = 8 from rfl] at h8; omega)) = c := by
        rw [hcv]
      rw [hce] at hstep
      rw [hstep] at hroom
      simp only [List.singleton_append, List.length_cons] at hroom
      obtain ⟨v6a, na, s6a, hadd, hna, hs6a, hlena, htakea⟩ :=
        add6_adds mem hlaws host c hcvalid s6 hs6 (by omega) (by omega)
      simp only [hcond, ↓reduceIte, hc, bind_ok, hadd, hnext]
      obtain ⟨v6', n, s6', run, r1, r2, r3, r4⟩ := ih { host with v6 := v6a, v6_len := na } next s6a small
        (by change host.six.len.val - next.val = fuel; omega) (by change next.val ≤ host.six.len.val; omega)
        valid (by change na.val + (holdFrom host.six dep next.val).length ≤ host.six.len.val; rw [hn]; omega)
        hlim hs6a (by rw [hlena]; exact harena)
      refine ⟨v6', n, s6', ?_, r1, r2.trans hlena, ?_, ?_⟩
      · simp only [uncurry_apply_pair, bind_ok]
        exact run
      · rw [r3, hstep]
        change na.val + (holdFrom host.six dep next.val).length = _
        rw [hna, hn]; simp; omega
      · rw [r4, hstep, hn]
        change List.take na.val s6a.val ++ holdFrom host.six dep (i.val + 1) = _
        rw [htakea]
        simp
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hstep
      rw [hstep, List.nil_append] at hroom
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, bind_ok, hnext]
      obtain ⟨v6', n, s6', run, r⟩ := ih host next s6 small (by omega) (by omega) valid
        (by rw [hn]; exact hroom) hlim hs6 harena
      refine ⟨v6', n, s6', run, ?_⟩
      rw [hstep, List.nil_append, ← hn]
      exact r

/-- What `Host::hold6` leaves: the host with the configured addresses the link reported unique
and deprecated (`dep`) or not added after the first `v6_len`, in the order configured, and
nothing else changed. -/
theorem hold6_spec (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (hlaws : MemLaws mem)
    (dep : Bool) (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (s6 : Slice Cidr6)
    (small : host.six.len.val ≤ 8)
    (valid : ∀ e ∈ host.six.addresses.val.take host.six.len.val, e.«prefix».val ≤ 128 ∧
      e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1)
    (hroom : host.v6_len.val + (holdFrom host.six dep 0).length ≤ host.six.len.val)
    (hlim : host.six.len.val ≤ host.address_limits.2.val)
    (hs6 : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok s6)
    (harena : host.six.len.val ≤ s6.length) :
    ∃ (v6' : A6) (n : Usize) (s6' : Slice Cidr6),
      Host.hold6 mem host dep = ok { host with v6 := v6', v6_len := n } ∧
      mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref v6' = ok s6' ∧ s6'.length = s6.length ∧
      n.val = host.v6_len.val + (holdFrom host.six dep 0).length ∧
      s6'.val.take n.val = s6.val.take host.v6_len.val ++ holdFrom host.six dep 0 := by
  obtain ⟨v6', n, s6', loop, r1, r2, r3, r4⟩ :=
    hold6_loop_spec mem hlaws dep _ host 0#usize s6 small rfl (Nat.zero_le _) valid hroom hlim hs6 harena
  refine ⟨v6', n, s6', ?_, r1, r2, r3, r4⟩
  unfold Host.hold6
  rw [loop, Host.hold6_loop, ite_eq_right (by scalar_tac)]
  simp only [bind_ok]
  rfl

end IpLayerSix
