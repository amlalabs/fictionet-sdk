import FictionetProtoDnsCounted.dns_message_ReadMessage_Insts_Fictionet_codecParseBytewise_run_loop
import ProtoDnsWork.Stages

/-! # The work of the DNS message reader

The reader stops at each event with the octets it took. Its work is a constant for each octet it took, and a constant more. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_proto_dns.Counted

theorem dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop.takes (bytes : Slice U8) (taken : Usize)
    (fits : taken.val ≤ bytes.len.val)
    (reader : dns_message.ReadMessage) (going : Bool) :
    Takes 463 327 taken.val bytes.len.val (dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop reader bytes taken going) := by
  generalize left : bytes.len.val - taken.val = n
  induction n using Nat.strongRecOn generalizing reader taken going with
  | ind n ih =>
  rw [dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop]
  takes_walk
  all_goals bound_prep
  all_goals try scalar_tac
  rename_i rest get
  have := get_from_ok get
  intro final _ _ run
  obtain ⟨⟨step, next⟩, _, _, ran, then', rfl⟩ := run_bind_inv_explicit run
  obtain ⟨-, few, work⟩ := dns_message.ReadMessage.run_stage.takes reader rest _ _ _ ran
  obtain ⟨here, _, _, added, goes, rfl⟩ := run_bind_inv_explicit then'
  clear run then'
  dsimp only at added goes
  have := saturating_add_ok (run_lift_ok added)
  have free := Bounded.lift (Std.lift (core.num.Usize.saturating_add taken step))
  rw [Bounded] at free
  have := free _ _ added
  by_cases more : step.val = 0
  · rw [dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop, ite_eq_right (by scalar_tac)] at goes
    obtain ⟨same, rfl⟩ := run_pure_value_ok goes
    cases same
    scalar_tac
  · obtain ⟨from', to', work'⟩ := ih _ (by scalar_tac) here (by scalar_tac) next _ rfl _ _ _ goes
    scalar_tac

/-- `run` takes at most the octets it is given, and works at most 463 steps for an octet it takes, and 328 more. -/
theorem dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run.takes (reader : dns_message.ReadMessage) (bytes : Slice U8) :
    Takes 463 328 0 bytes.len.val (dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run reader bytes) := by
  have loop := dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop.takes bytes 0#usize (Nat.zero_le _) reader true
  unfold dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run
  takes_walk
  all_goals scalar_tac

end fictionet_proto_dns.Counted
