import Ip.Spec.WireSpec

/-! # What a sender's walk reads of its node

`Ipv6Encodes` reads a packet as `cfg.withIpsec` does: as `cfg`, with ESP and AH recognized.
That changes no option and no length of an upper-layer header. -/

set_option autoImplicit false

namespace FictionetSpec.Ip

/-- ESP and AH are never unrecognized. -/
theorem withIpsec_known (cfg : Ipv6Config) (nh : Nat) :
    ¬ ((nh = nhAuth ∨ nh = 50) ∧ ¬ cfg.withIpsec.recognizesUpper nh = true) := by
  rintro ⟨rfl | rfl, unknown⟩ <;> exact unknown (by simp [Ipv6Config.withIpsec, nhAuth])

/-- Every other protocol is recognized when `cfg` does. -/
theorem withIpsec_upper (cfg : Ipv6Config) {nh : Nat} (no_ah : nh ≠ 51) (no_esp : nh ≠ 50) :
    cfg.withIpsec.recognizesUpper nh = cfg.recognizesUpper nh := by
  simp [Ipv6Config.withIpsec, no_ah, no_esp]

theorem chainComplete_withIpsec (cfg : Ipv6Config) (nh : Nat) (l : Bytes) :
    chainComplete cfg.withIpsec nh l = chainComplete cfg nh l := by
  have size : ∀ (n nh : Nat) (l : Bytes), l.length < n →
      chainHeaderSize cfg.withIpsec nh l = chainHeaderSize cfg nh l := by
    intro n
    induction n with
    | zero => intro nh l h; omega
    | succ n ih =>
      intro nh l h
      rw [chainHeaderSize.eq_def cfg.withIpsec nh l, chainHeaderSize.eq_def cfg nh l]
      have upper : upperHeaderSize cfg.withIpsec nh l = upperHeaderSize cfg nh l := rfl
      by_cases short : l.length < 2
      · simp only [short, upper, ite_true]
      · have next : chainHeaderSize cfg.withIpsec (byteAt l 0) (l.drop (extSize nh (byteAt l 1))) =
            chainHeaderSize cfg (byteAt l 0) (l.drop (extSize nh (byteAt l 1))) :=
          ih _ _ (by have := extSize_pos nh (byteAt l 1); simp only [List.length_drop]; omega)
        simp only [next, upper]
  unfold chainComplete; rw [size _ nh l (Nat.lt_succ_self _)]

theorem walkOptions_withIpsec (cfg : Ipv6Config) (hopByHop : Bool) (header base pos : Nat) (l : Bytes) :
    walkOptions cfg.withIpsec hopByHop header base pos l = walkOptions cfg hopByHop header base pos l := by
  have walk : ∀ (n pos : Nat) (l : Bytes), l.length < n →
      walkOptions cfg.withIpsec hopByHop header base pos l = walkOptions cfg hopByHop header base pos l := by
    intro n
    induction n with
    | zero => intro pos l h; omega
    | succ n ih =>
      intro pos l h
      match l, h with
      | [], _ => rw [walkOptions.eq_def, walkOptions.eq_def]
      | [_], h =>
        have next : ∀ pos, walkOptions cfg.withIpsec hopByHop header base pos [] =
            walkOptions cfg hopByHop header base pos [] := fun pos => ih pos _ (by simp at h ⊢; omega)
        rw [walkOptions.eq_def cfg.withIpsec, walkOptions.eq_def cfg]
        simp only [next]
      | _ :: len :: data, h =>
        have next : ∀ pos, walkOptions cfg.withIpsec hopByHop header base pos (len :: data) =
            walkOptions cfg hopByHop header base pos (len :: data) := fun pos => ih pos _ (by simp at h ⊢; omega)
        have after : ∀ pos k, walkOptions cfg.withIpsec hopByHop header base pos (data.drop k) =
            walkOptions cfg hopByHop header base pos (data.drop k) := fun pos k => ih pos _ (by simp at h ⊢; omega)
        rw [walkOptions.eq_def cfg.withIpsec, walkOptions.eq_def cfg]
        simp only [next, after]
        rfl
  exact walk _ pos l (Nat.lt_succ_self _)

theorem v6EarlyHbhError_withIpsec (cfg : Ipv6Config) (b : Bytes) :
    v6EarlyHbhError cfg.withIpsec b = v6EarlyHbhError cfg b := by
  unfold v6EarlyHbhError; simp only [walkOptions_withIpsec]

end FictionetSpec.Ip
