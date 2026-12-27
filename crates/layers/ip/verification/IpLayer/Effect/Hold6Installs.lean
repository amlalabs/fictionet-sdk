import IpLayer.Top.Configure6.Table

/-! # `Host::hold6` on any table and any room: which addresses it installs

`hold6_installs`: those of its kind that `Host::add6` takes, in the order configured, as many as
there is room for. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerSend IpLayerHost

set_option autoImplicit false

namespace IpLayerSix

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
  rw [IpEffect.add6_eq, addrs_valid_alone, decide_eq_true (show Addr6Ok c from hc), bind_ok]
  simp only [↓reduceIte]
  rw [hmut, bind_ok]
  change (if (decide (h.v6_len >= Slice.len s6) ||
      decide (h.v6_len >= h.address_limits.snd)) = true then ok (false, { h with v6 := back s6 }) else _) = _
  simp only [hCond, ↓reduceIte]

/-- `Host::add6` answers no to an address it does not take, and changes nothing. -/
theorem add6_refuses (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (cidr : Cidr6) (refused : addsSix cidr = false) :
    Host.add6 mem host cidr = ok (false, host) := by
  rw [IpEffect.add6_eq, addrs_valid_alone, show decide (Addr6Ok cidr) = false from refused, bind_ok]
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
          c.address.val ≠ 1 := of_decide_eq_true takes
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

end IpLayerSix
