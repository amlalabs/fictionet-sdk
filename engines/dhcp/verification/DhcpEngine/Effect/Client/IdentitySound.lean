import FictionetEngineDhcp.Groups.identity_sound
import DhcpEngine.Effect.Send.Defs

/-! # `identity_sound`, the one place proofs read it

Form: one outcome, the answer stated exactly by when it is `true`
(`identity_sound_spec`): the hardware address fits 'chaddr', the identifier
sent is long enough, and an empty hardware address forbids unconfigured
unicast. `identity_sound_spec` is the only proof that unfolds
`identity_sound`; `identity_sound_hw_len` is read from it. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

namespace DhcpEngineSend

variable {B M V D W S : Type _}


/-- `identity_sound` holds iff the hardware address fits in the 16-octet
`chaddr` field, the client identifier sent (if any) has length ≥ 2 or the
hardware address is non-empty, and an empty hardware address forbids
unconfigured unicast. -/
theorem identity_sound_spec (config : ClientConfig) :
    ∃ b, identity_sound config = ok b ∧
      (b = true ↔
        config.hlen.val ≤ 16 ∧
        (match config.client_id with
         | .Absent => config.hlen.val ≠ 0
         | .Hardware => config.hlen.val ≠ 0
         | .Octets id => 2 ≤ id.length.val) ∧
        (config.hlen.val ≠ 0 ∨ config.can_receive_unconfigured_unicast = false)) := by
  unfold identity_sound
  have hcast : lift (UScalar.cast .Usize config.hlen) = ok (UScalar.cast .Usize config.hlen) := rfl
  rw [hcast, bind_ok]
  generalize hn : UScalar.cast .Usize config.hlen = n
  have hnv : n.val = config.hlen.val := by rw [← hn]; scalar_tac
  have hle16 : n ≤ 16#usize ↔ config.hlen.val ≤ 16 := by
    simp [UScalar.le_equiv, hnv]
  have hne0 : (n != 0#usize) = true ↔ config.hlen.val ≠ 0 := by
    simp only [bne_iff_ne, ne_eq]
    constructor
    · intro h heq
      apply h
      apply UScalar.eq_of_val_eq
      simpa [hnv] using heq
    · intro h heq
      apply h
      have := congrArg UScalar.val heq
      simpa [hnv] using this
  cases hcid : config.client_id with
  | Absent =>
    simp only [bind_ok]
    refine ⟨_, rfl, ?_⟩
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, hle16, hne0,
      Bool.not_eq_true, and_assoc]
  | Hardware =>
    simp only [bind_ok]
    refine ⟨_, rfl, ?_⟩
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, hle16, hne0,
      Bool.not_eq_true, and_assoc]
  | Octets id =>
    have hge2 : id.length ≥ 2#usize ↔ 2 ≤ id.length.val := by
      simp [ge_iff_le, UScalar.le_equiv]
    simp only [bind_ok]
    refine ⟨_, rfl, ?_⟩
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, hle16, hne0, hge2,
      Bool.not_eq_true, and_assoc]

/-- Any `ClientConfig` accepted by `identity_sound` has `hlen ≤ 16`. -/
theorem identity_sound_hw_len {config : ClientConfig} (h : identity_sound config = ok true) :
    config.hlen.val ≤ 16 := by
  obtain ⟨b, hb, hiff⟩ := identity_sound_spec config
  rw [h, Result.ok.injEq] at hb
  subst hb
  exact (hiff.mp rfl).1

end DhcpEngineSend
