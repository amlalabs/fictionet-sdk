import FictionetLayerIpCounted.icmp_Icmp_move_message_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! Each copy round reads and writes one byte through the storage callbacks, and a message that is copied to its end has no more
octets than all the messages owed. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

variable {M : Type _} {A4 : Type _} {A6 : Type _} {R4 : Type _} {R6 : Type _}
  {Sl : Type _} {Re : Type _} {Ms : Type _} {Mb : Type _} {P4 : Type _} {P6 : Type _}

private theorem icmp.Icmp.move_message_loop_rounds_le
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (bytes : Mb) (m : icmp.Message) (source target j : Usize) :
    Bounded (icmp.Icmp.move_message_loop mem bytes m source target j)
      ((m.len.val - j.val) * 3) := by
  generalize hk : m.len.val - j.val = k
  induction k using Nat.strong_induction_on generalizing bytes j with
  | _ k ih =>
    subst hk
    rw [icmp.Icmp.move_message_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next j m.len (by scalar_tac)
      have hstep := Counted.mul_step 3 hnxtv (by scalar_tac : j.val < m.len.val)
      have IH : ∀ bytes, Bounded (icmp.Icmp.move_message_loop mem bytes m source target nxt)
          ((m.len.val - nxt.val) * 3) :=
        fun bytes => ih _ (by scalar_tac) bytes nxt rfl
      clear ih
      bound_done
    · bound_done

private theorem index_lt {s : Slice U8} {i : Usize} {octet : U8} (read : s.index_usize i = ok octet) : i.val < s.length := by
  by_contra past
  simp [Slice.index_usize, show s[i]? = none by simpa using past] at read

private theorem icmp.Icmp.move_message_loop_fits
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (bytes : Mb) (m : icmp.Message) (source target j : Usize) (N : Nat)
    (hCap : ∀ a bytes, mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref a = ok bytes → bytes.length ≤ N)
    (out : Mb) (cost : Nat) (h : (icmp.Icmp.move_message_loop mem bytes m source target j).run = ok (out, cost))
    (left : j.val < m.len.val) : m.len.val ≤ N := by
  generalize hk : m.len.val - j.val = k
  induction k using Nat.strong_induction_on generalizing bytes j cost with
  | _ k ih =>
    subst hk
    rw [icmp.Icmp.move_message_loop] at h
    split at h
    · run_walk h
      have room := hCap _ _ (by assumption)
      have inside := index_lt (by assumption)
      have place := Counted.uscalar_add_ok (by assumption : source + j = ok _)
      have on := Counted.uscalar_add_ok (by assumption : j + 1#usize = ok _)
      by_cases more : j.val + 1 < m.len.val
      · exact ih _ (by scalar_tac) _ _ _ h (by scalar_tac) rfl
      · omega
    · scalar_tac

/-- A whole message is copied in as many rounds as it has octets, `N` at most. -/
theorem icmp.Icmp.move_message_loop.work
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (bytes : Mb) (m : icmp.Message) (source target : Usize) (N : Nat)
    (hCap : ∀ a bytes, mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref a = ok bytes → bytes.length ≤ N) :
    Bounded (icmp.Icmp.move_message_loop mem bytes m source target 0#usize) (3 * N) := by
  unfold Bounded
  intro out cost run
  have rounds := (icmp.Icmp.move_message_loop_rounds_le mem bytes m source target 0#usize).run_le run
  have fits := icmp.Icmp.move_message_loop_fits mem bytes m source target 0#usize N hCap out cost run
  simp only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero] at rounds fits
  omega

end fictionet_layer_ip.Counted
