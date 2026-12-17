import IpLayer.Effect.Apply6Loop
import StackProofs.Effect.Tx.Memory

/-! What `Ip::configure6` does to the IPv6 address table, and what `Ip::apply6`
then installs: an address configured before keeps what the link reported of it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerSend IpLayerHost IpLayerSix

set_option autoImplicit false

namespace StackGlue.Poll

/-- What the link reported of `address` in the table `six`, whether unique and
whether deprecated: that of its first place, and neither when it has none. -/
def reportedSix (six : Configured6) (address : U128) : Bool × Bool :=
  (((placesOf six).find? fun place => decide (place.1.address = address)).map (·.2)).getD (false, false)

/-- An address `Host::add6` takes: a prefix of at most 128 bits, and an address
that is not multicast, not `::` and not `::1`. -/
def addsSix (cidr : Cidr6) : Bool :=
  decide (cidr.«prefix».val ≤ 128) && cidr.address.val / 2 ^ 120 != 255 &&
    cidr.address.val != 0 && cidr.address.val != 1

/-- The addresses `Ip::apply6` installs from the table `six` into `room` places:
those reported unique, the preferred before the deprecated, each in the order
configured, as many as there are places for. -/
def installedSix (six : Configured6) (room : Nat) : List Cidr6 :=
  ((assignedFrom six 0).filter addsSix).take room

section Install

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- Exact IPv6 unicast address table capacity for a host slice `s6`. -/
def v6CapOf (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (s6 : Slice Cidr6) : Nat :=
  min s6.length host.address_limits.2.val

/-- Once `host.v6_len` reaches either the arena length `s6.length` or
`host.address_limits.2`, `Host.add6` on a valid CIDR returns `false` leaving
`v6_len` and the `v6` slice view unchanged. -/
theorem add6_full_noop (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (hlaws : MemLaws mem) (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (c : Cidr6)
    (hc : c.«prefix».val ≤ 128 ∧ c.address.val / 2 ^ 120 ≠ 255 ∧ c.address.val ≠ 0 ∧
      c.address.val ≠ 1)
    (s6 : Slice Cidr6) (hs6 : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref h.v6 = ok s6)
    (hFull : v6CapOf h s6 ≤ h.v6_len.val) :
    ∃ v6' : A6,
      Host.add6 mem h c = ok (false, { h with v6 := v6' }) ∧
      mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref v6' = ok s6 := by
  obtain ⟨back, hmut, hback⟩ := hlaws.mut6 h.v6 s6 hs6
  have hDisj : s6.length ≤ h.v6_len.val ∨ h.address_limits.2.val ≤ h.v6_len.val := by
    unfold v6CapOf at hFull; omega
  have hCond : (decide (h.v6_len >= Slice.len s6) || decide (h.v6_len >= h.address_limits.snd)) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    rcases hDisj with h1 | h2
    · left; change s6.length ≤ h.v6_len.val; exact h1
    · right; change h.address_limits.2.val ≤ h.v6_len.val; exact h2
  refine ⟨back s6, ?_, hback s6 rfl⟩
  rw [IpEffect.add6_eq, addrs_valid_one mem c hc, bind_ok]
  simp only [↓reduceIte]
  rw [hmut, bind_ok]
  change (if (decide (h.v6_len >= Slice.len s6) ||
      decide (h.v6_len >= h.address_limits.snd)) = true then ok (false, { h with v6 := back s6 }) else _) = _
  simp only [hCond, ↓reduceIte]

/-- `Host::add6` answers no to an address it does not take, and changes nothing. -/
theorem add6_refuses (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (cidr : Cidr6) (refused : addsSix cidr = false) :
    Host.add6 mem host cidr = ok (false, host) := by
  have invalid : Ip.addrs_valid mem (Array.to_slice (Std.Array.empty Cidr4))
      (Array.to_slice (Array.make 1#usize [cidr])) = ok false := by
    unfold Ip.addrs_valid
    rw [Ip.addrs_valid_loop0]
    have e0 : ¬ ((0#usize : Usize) < Slice.len (Array.to_slice (Std.Array.empty Cidr4))) := by
      simp [Array.to_slice, Std.Array.empty, Slice.len]
    simp only [e0, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_ok]
    set sl := Array.to_slice (Array.make 1#usize [cidr] (by simp))
    have hsl : sl.val = [cidr] := rfl
    have hl : sl.length = 1 := by simp only [Slice.length, hsl, List.length_singleton]
    clear_value sl
    have spec : Ip.addrs_valid_loop1 sl true 0#usize ⦃ b => b = false ⦄ := by
      rw [Ip.addrs_valid_loop1]
      have l1 : (0#usize < Slice.len sl) := by scalar_tac
      simp only [l1, decide_true, Bool.and_true, ↓reduceIte]
      step as ⟨e, he⟩
      have hec : e = cidr := he.trans ((List.getElem_of_eq hsl _).trans rfl)
      subst hec
      step as ⟨sh, hsh⟩
      have hshv : sh.val = e.address.val / 2 ^ 120 := by rw [hsh, Nat.shiftRight_eq_div_pow]
      have cond : (decide (e.«prefix» > 128#u8) || decide (sh = 255#u128) || decide (e.address = 0#u128) ||
          decide (e.address = 1#u128)) = true := by
        by_contra none
        simp only [Bool.not_eq_true, Bool.or_eq_false_iff, decide_eq_false_iff_not] at none
        obtain ⟨⟨⟨fits, unicast⟩, notZero⟩, notOne⟩ := none
        have taken : addsSix e = true := by
          simp only [addsSix, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
          exact ⟨⟨⟨Nat.le_of_not_lt fits, fun h => unicast (UScalar.eq_of_val_eq (by rw [hshv, h]; rfl))⟩,
            fun h => notZero (UScalar.eq_of_val_eq h)⟩, fun h => notOne (UScalar.eq_of_val_eq h)⟩
        rw [refused] at taken
        cases taken
      simp only [cond, ↓reduceIte]
      step as ⟨k1, _⟩
      rw [Ip.addrs_valid_loop1]
      simp [WP.spec_ok]
    obtain ⟨b, hb, hbt⟩ := ok_of_spec spec
    rw [hb, hbt]
  rw [IpEffect.add6_eq, invalid, bind_ok]
  rfl

/-- `Host::hold6`'s loop from place `at`: of the addresses reported unique there, it
installs those `add6` takes, in order, as many as there is room for. -/
theorem hold6_loop_installs (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (hlaws : MemLaws mem) (dep : Bool) :
    ∀ (fuel : Nat) (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) («at» : Usize) (s6 : Slice Cidr6),
      host.six.len.val ≤ 8 →
      host.six.len.val - «at».val = fuel →
      «at».val ≤ host.six.len.val →
      mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok s6 →
      host.v6_len.val ≤ v6CapOf host s6 →
      ∃ (v6' : A6) (n : Usize) (s6' : Slice Cidr6),
        Host.hold6_loop mem host dep «at» =
          Host.hold6_loop mem { host with v6 := v6', v6_len := n } dep host.six.len ∧
        mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref v6' = ok s6' ∧
        s6'.length = s6.length ∧
        n.val = host.v6_len.val + min (v6CapOf host s6 - host.v6_len.val) ((holdFrom host.six dep «at».val).filter addsSix).length ∧
        n.val ≤ v6CapOf host s6 ∧
        s6'.val.take n.val =
          s6.val.take host.v6_len.val ++
            ((holdFrom host.six dep «at».val).filter addsSix).take (v6CapOf host s6 - host.v6_len.val) := by
  intro fuel
  induction fuel with
  | zero =>
    intro host i s6 small rest hle hs6 hleCap
    have hi : i = host.six.len := by scalar_tac
    subst hi
    refine ⟨host.v6, host.v6_len, s6, rfl, hs6, rfl, ?_, hleCap, ?_⟩
    · rw [holdFrom_end _ _ _ (le_refl _)]; simp
    · rw [holdFrom_end _ _ _ (le_refl _)]; simp
  | succ fuel ih =>
    intro host i s6 small rest hle hs6 hleCap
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
      have hce : (host.six.addresses.val[i.val]'(by have h8 := host.six.addresses.property; rw [show (8#usize : Usize).val = 8 from rfl] at h8; omega)) = c := by
        rw [hcv]
      rw [hce] at hstep
      by_cases takes : addsSix c = true
      case neg =>
        have refused : addsSix c = false := by simpa using takes
        simp only [hcond, ↓reduceIte, hc, bind_ok, add6_refuses mem host c refused, hnext]
        obtain ⟨v6', n, s6', run, r1, r2, r3, r3b, r4⟩ :=
          ih host next s6 small (by omega) (by omega) hs6 hleCap
        have skips : (holdFrom host.six dep i.val).filter addsSix =
            (holdFrom host.six dep next.val).filter addsSix := by
          rw [hstep, hn, List.singleton_append, List.filter_cons, refused]
          rfl
        refine ⟨v6', n, s6', ?_, r1, r2, ?_, r3b, ?_⟩
        · simp only [uncurry_apply_pair, bind_ok]; exact run
        · rw [skips]; exact r3
        · rw [skips]; exact r4
      have hcvalid : c.«prefix».val ≤ 128 ∧ c.address.val / 2 ^ 120 ≠ 255 ∧ c.address.val ≠ 0 ∧
          c.address.val ≠ 1 := by
        simpa only [addsSix, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, and_assoc] using takes
      replace hstep : (holdFrom host.six dep i.val).filter addsSix =
          [c] ++ (holdFrom host.six dep (i.val + 1)).filter addsSix := by
        rw [hstep, List.singleton_append, List.filter_cons, takes]
        rfl
      by_cases hroom : host.v6_len.val < v6CapOf host s6
      · have hAr : host.v6_len.val < s6.length := lt_of_lt_of_le hroom (Nat.min_le_left _ _)
        have hLi : host.v6_len.val < host.address_limits.2.val := lt_of_lt_of_le hroom (Nat.min_le_right _ _)
        obtain ⟨v6a, na, s6a, hadd, hna, hs6a, hlena, htakea⟩ :=
          add6_adds mem hlaws host c hcvalid s6 hs6 hAr hLi
        simp only [hcond, ↓reduceIte, hc, bind_ok, hadd, hnext]
        have hCapEq : v6CapOf { host with v6 := v6a, v6_len := na } s6a = v6CapOf host s6 := by
          simp [v6CapOf, hlena]
        obtain ⟨v6', n, s6', run, r1, r2, r3, r3b, r4⟩ :=
          ih { host with v6 := v6a, v6_len := na } next s6a small
            (by change host.six.len.val - next.val = fuel; omega)
            (by change next.val ≤ host.six.len.val; omega)
            hs6a (by rw [hCapEq]; change na.val ≤ _; omega)
        refine ⟨v6', n, s6', ?_, r1, r2.trans hlena, ?_, ?_, ?_⟩
        · simp only [uncurry_apply_pair, bind_ok]; exact run
        · rw [r3, hCapEq, hstep, hn]
          change na.val + min (v6CapOf host s6 - na.val) ((holdFrom host.six dep (i.val + 1)).filter addsSix).length = _
          simp only [List.singleton_append, List.length_cons]
          omega
        · rw [← hCapEq]; exact r3b
        · rw [r4, hCapEq, hstep, hn]
          change s6a.val.take na.val ++ ((holdFrom host.six dep (i.val + 1)).filter addsSix).take (v6CapOf host s6 - na.val) = _
          rw [htakea]
          have hSub : v6CapOf host s6 - host.v6_len.val = (v6CapOf host s6 - na.val) + 1 := by omega
          rw [hSub, List.singleton_append, List.take_succ_cons, List.append_assoc, List.singleton_append]
      · have hFull : v6CapOf host s6 ≤ host.v6_len.val := Nat.le_of_not_lt hroom
        have hZero : v6CapOf host s6 - host.v6_len.val = 0 := by omega
        obtain ⟨v6a, hadd, hs6a⟩ := add6_full_noop mem hlaws host c hcvalid s6 hs6 hFull
        simp only [hcond, ↓reduceIte, hc, bind_ok, hadd, hnext]
        obtain ⟨v6', n, s6', run, r1, r2, r3, r3b, r4⟩ :=
          ih { host with v6 := v6a } next s6 small
            (by change host.six.len.val - next.val = fuel; omega)
            (by change next.val ≤ host.six.len.val; omega)
            hs6a hleCap
        refine ⟨v6', n, s6', ?_, r1, r2, ?_, r3b, ?_⟩
        · simp only [uncurry_apply_pair, bind_ok]; exact run
        · have r3' : n.val = host.v6_len.val + min (v6CapOf host s6 - host.v6_len.val)
              ((holdFrom host.six dep next.val).filter addsSix).length := r3
          rw [hZero] at r3' ⊢; simpa using r3'
        · have r4' : s6'.val.take n.val = s6.val.take host.v6_len.val ++
              ((holdFrom host.six dep next.val).filter addsSix).take (v6CapOf host s6 - host.v6_len.val) := r4
          rw [hZero] at r4' ⊢; simpa using r4'
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hstep
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, bind_ok, hnext]
      obtain ⟨v6', n, s6', run, r1, r2, r3, r3b, r4⟩ :=
        ih host next s6 small (by omega) (by omega) hs6 hleCap
      refine ⟨v6', n, s6', run, r1, r2, ?_, r3b, ?_⟩
      · rw [hstep, List.nil_append, ← hn]; exact r3
      · rw [hstep, List.nil_append, ← hn]; exact r4

/-- `Host::hold6` answers: after the addresses held it installs those of its kind that
`add6` takes, in the order configured, as many as there is room for. -/
theorem hold6_installs (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (hlaws : MemLaws mem) (dep : Bool) (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s6 : Slice Cidr6) (small : host.six.len.val ≤ 8)
    (hs6 : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok s6)
    (hleCap : host.v6_len.val ≤ v6CapOf host s6) :
    ∃ (v6' : A6) (n : Usize) (s6' : Slice Cidr6),
      Host.hold6 mem host dep = ok { host with v6 := v6', v6_len := n } ∧
      mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref v6' = ok s6' ∧
      s6'.length = s6.length ∧
      n.val = host.v6_len.val + min (v6CapOf host s6 - host.v6_len.val)
        ((holdFrom host.six dep 0).filter addsSix).length ∧
      n.val ≤ v6CapOf host s6 ∧
      s6'.val.take n.val = s6.val.take host.v6_len.val ++
        ((holdFrom host.six dep 0).filter addsSix).take (v6CapOf host s6 - host.v6_len.val) := by
  obtain ⟨v6', n, s6', loop, r1, r2, r3, r3b, r4⟩ :=
    hold6_loop_installs mem hlaws dep _ host 0#usize s6 small rfl (Nat.zero_le _) hs6 hleCap
  refine ⟨v6', n, s6', ?_, r1, r2, r3, r3b, r4⟩
  unfold Host.hold6
  rw [loop, Host.hold6_loop, ite_eq_right (by scalar_tac)]
  simp only [bind_ok]; rfl

end Install

section Table

private theorem reported_loop_run (six : Configured6) (address : U128) (small : six.len.val ≤ 8) :
    ∀ (fuel : Nat) («at» : Usize), six.len.val - «at».val ≤ fuel → «at».val ≤ six.len.val →
      Configured6.reported_loop six address «at» =
        ok ((((placesOf six).drop «at».val).find?
          (fun place => decide (place.1.address = address))).map (·.2) |>.getD (false, false)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro i rest _
    have past : ¬ (i < six.len) := by scalar_tac
    have none : (placesOf six).drop i.val = [] :=
      List.drop_eq_nil_of_le (by rw [placesOf_length six small]; omega)
    rw [Configured6.reported_loop]
    simp [past, none]
  | succ fuel ih =>
    intro i rest _
    by_cases inside : i < six.len
    · have within : i.val < six.len.val := inside
      have hA : six.addresses.val.length = 8 := six.addresses.property
      have hB : six.assigned.val.length = 8 := six.assigned.property
      have hD : six.deprecated.val.length = 8 := six.deprecated.property
      obtain ⟨c, hc, hcv⟩ := Library.ok_of_spec (Array.index_usize_spec six.addresses i (by scalar_tac))
      obtain ⟨b, hb, hbv⟩ := Library.ok_of_spec (Array.index_usize_spec six.assigned i (by scalar_tac))
      obtain ⟨d, hd, hdv⟩ := Library.ok_of_spec (Array.index_usize_spec six.deprecated i (by scalar_tac))
      obtain ⟨next, hnext, hnextv⟩ := Library.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      have after : next.val = i.val + 1 := by simpa using hnextv
      have place : (placesOf six).drop i.val = (c, b, d) :: (placesOf six).drop next.val := by
        rw [List.drop_eq_getElem_cons (by rw [placesOf_length six small]; exact within), after]
        congr 1
        simp [placesOf, hcv, hbv, hdv]
      rw [Configured6.reported_loop]
      simp only [inside, ↓reduceIte, hc, bind_ok, place]
      by_cases same : c.address = address
      · simp [same, hb, hd]
      · simp only [same, ↓reduceIte, hnext, bind_ok, List.find?_cons, decide_false]
        exact ih next (by omega) (by omega)
    · have none : (placesOf six).drop i.val = [] :=
        List.drop_eq_nil_of_le (by rw [placesOf_length six small]; exact Nat.le_of_not_lt inside)
      rw [Configured6.reported_loop]
      simp [inside, none]

/-- `Configured6::reported` is `reportedSix`. -/
theorem reported_run (six : Configured6) (address : U128) (small : six.len.val ≤ 8) :
    Configured6.reported six address = ok (reportedSix six address) := by
  have run := reported_loop_run six address small six.len.val 0#usize (by simp) (Nat.zero_le _)
  simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero] at run
  exact run

private theorem configured_places : CONFIGURED6 = ok 8#usize := by
  unfold CONFIGURED6 fictionet_layer_ip.ADDRESSES
  obtain ⟨v, hv, hval⟩ := Library.ok_of_spec (Usize.mul_spec (x := 2#usize) (y := 4#usize) (by scalar_tac))
  rw [hv, ok.injEq]; exact UScalar.eq_of_val_eq (by simpa using hval)

/-- What `Ip::configure6`'s loop makes of the table `old`: the first eight of the addresses
asked for, each with what the link reported of it before. -/
structure ConfiguredTable (addrs6 : Slice Cidr6) (old six : Configured6) (count : Usize) : Prop where
  addresses : six.addresses.val.take count.val = addrs6.val.take count.val
  assigned : six.assigned.val.take count.val =
    (addrs6.val.take count.val).map fun cidr => (reportedSix old cidr.address).1
  deprecated : six.deprecated.val.take count.val =
    (addrs6.val.take count.val).map fun cidr => (reportedSix old cidr.address).2

private theorem configure6_loop_from (addrs6 : Slice Cidr6) (old : Configured6) (small : old.len.val ≤ 8) :
    ∀ (k : Nat) (six : Configured6) (idx : Usize),
      min addrs6.length 8 - idx.val = k → idx.val ≤ min addrs6.length 8 →
      ConfiguredTable addrs6 old six idx →
      ∃ six' count, Ip.configure6_loop addrs6 old six idx = ok (six', count) ∧
        count.val = min addrs6.length 8 ∧ six'.router = six.router ∧ six'.changes = six.changes ∧
        ConfiguredTable addrs6 old six' count := by
  intro k; induction k with
  | zero =>
    intro six idx hk hle table
    have hge : ¬ ((idx < Slice.len addrs6) && (idx < 8#usize)) = true := fun h => by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have h1 : idx.val < addrs6.length := h.1; have h2 : idx.val < 8 := h.2; omega
    refine ⟨six, idx, ?_, by omega, rfl, rfl, table⟩
    rw [Ip.configure6_loop, configured_places, bind_ok]
    simp only [hge, Bool.false_eq_true, ↓reduceIte]
  | succ k ih =>
    intro six idx hk hle table
    have hltA : idx.val < addrs6.length := by omega
    have hlt8 : idx.val < 8 := by omega
    obtain ⟨c, hc, hcv⟩ := Library.ok_of_spec (Slice.index_usize_spec addrs6 idx hltA)
    obtain ⟨a', ha', ha'v⟩ := Library.ok_of_spec (Array.update_spec six.addresses idx c (by scalar_tac))
    obtain ⟨as', has', has'v⟩ := Library.ok_of_spec
      (Array.update_spec six.assigned idx (reportedSix old c.address).1 (by scalar_tac))
    obtain ⟨dp', hdp', hdp'v⟩ := Library.ok_of_spec
      (Array.update_spec six.deprecated idx (reportedSix old c.address).2 (by scalar_tac))
    obtain ⟨idx1, hidx1, hidx1v⟩ := Library.ok_of_spec (Usize.add_spec (x := idx) (y := 1#usize) (by scalar_tac))
    have h1 : idx1.val = idx.val + 1 := by simpa using hidx1v
    have hlenA : six.addresses.val.length = 8 := six.addresses.property
    have hlenAs : six.assigned.val.length = 8 := six.assigned.property
    have hlenDp : six.deprecated.val.length = 8 := six.deprecated.property
    have asked : addrs6.val.take (idx.val + 1) = addrs6.val.take idx.val ++ [c] := by
      rw [List.take_succ_eq_append_getElem hltA, hcv]
    have next : ConfiguredTable addrs6 old
        { six with addresses := a', assigned := as', deprecated := dp' } idx1 := by
      refine ⟨?_, ?_, ?_⟩
      · show a'.val.take idx1.val = _
        rw [h1, ha'v, Array.set_val_eq, take_set_succ _ _ _ (by omega), table.addresses, asked]
      · show as'.val.take idx1.val = _
        rw [h1, has'v, Array.set_val_eq, take_set_succ _ _ _ (by omega), table.assigned, asked]
        simp
      · show dp'.val.take idx1.val = _
        rw [h1, hdp'v, Array.set_val_eq, take_set_succ _ _ _ (by omega), table.deprecated, asked]
        simp
    obtain ⟨six', count, run, rest⟩ := ih _ idx1 (by omega) (by omega) next
    refine ⟨six', count, ?_, rest⟩
    rw [Ip.configure6_loop, configured_places, bind_ok]
    have hcond : ((idx < Slice.len addrs6) && (idx < 8#usize)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by show idx.val < addrs6.length; omega, by show idx.val < 8; omega⟩
    simp only [hcond, ↓reduceIte, hc, reported_run old c.address small, ha', hidx1, bind_ok]
    change Std.bind (six.assigned.update idx (reportedSix old c.address).1) (fun a1 =>
      Std.bind (six.deprecated.update idx (reportedSix old c.address).2) (fun a2 =>
        Ip.configure6_loop addrs6 old
          { six with addresses := a', assigned := a1, deprecated := a2 } idx1)) = _
    rw [has', bind_ok, hdp', bind_ok]
    exact run

/-- `Ip::configure6`'s loop answers with that table and keeps the router and the count of changes. -/
theorem configure6_loop_table (addrs6 : Slice Cidr6) (old : Configured6) (small : old.len.val ≤ 8) :
    ∃ six count, Ip.configure6_loop addrs6 old old 0#usize = ok (six, count) ∧
      count.val = min addrs6.length 8 ∧ six.router = old.router ∧ six.changes = old.changes ∧
      ConfiguredTable addrs6 old six count :=
  configure6_loop_from addrs6 old small _ old 0#usize rfl (Nat.zero_le _) ⟨rfl, rfl, rfl⟩

end Table

end StackGlue.Poll
