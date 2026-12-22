import FictionetLayerIpCounted.reasm_Reassembly_recount_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For
import FictionetLayerIpCounted.Ip_end_slot
import FictionetLayerIpCounted.Ip_expire_loop

/-! # Work of storage recount and expiry scans

Expiry composition reads the table count and a uniform bound for the
operation that ends one slot. The latter and its count frame are explicit. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

theorem reasm.Reassembly.recount_loop_rounds_le (n : Usize)
    (slots : Slice reasm.Slot) (earliest : U64) (j : Usize) :
    Bounded (reasm.Reassembly.recount_loop n slots earliest j) (n.val - j.val) := by
  generalize hk : n.val - j.val = k
  induction k using Nat.strong_induction_on generalizing earliest j with
  | _ k ih =>
    subst hk
    rw [reasm.Reassembly.recount_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next j n (by scalar_tac)
      have IH : ∀ e, Bounded (reasm.Reassembly.recount_loop n slots e nxt)
          (n.val - nxt.val) := fun e => ih _ (by scalar_tac) e nxt rfl
      clear ih
      bound_done
    · bound_done

theorem Ip.expire_loop_rounds_le
    {M : Type _} {Clause0_Addresses4 : Type _} {Clause0_Addresses6 : Type _}
    {Clause0_Routes4 : Type _} {Clause0_Routes6 : Type _} {Clause0_Slots : Type _}
    {Clause0_Reassembly : Type _} {Clause0_Messages : Type _}
    {Clause0_MessageBytes : Type _} {Clause0_PathMtu4 : Type _} {Clause0_PathMtu6 : Type _}
    (memoryMemoryInst : memory.Memory M Clause0_Addresses4 Clause0_Addresses6
      Clause0_Routes4 Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages
      Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6)
    (self : Ip M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6
      Clause0_Slots Clause0_Reassembly Clause0_Messages Clause0_MessageBytes
      Clause0_PathMtu4 Clause0_PathMtu6) (now : U64) (j : Usize) (N E : Nat)
    (hCount : self.reasm.count.val = N)
    (hEnd : ∀ st i, st.reasm.count.val = N →
      Bounded (Ip.end_slot memoryMemoryInst st i now) E)
    (hFrame : ∀ st i st' c, (Ip.end_slot memoryMemoryInst st i now).run = ok (st', c) →
      st'.reasm.count = st.reasm.count) :
    Bounded (Ip.expire_loop memoryMemoryInst self now j)
      ((N - j.val) * (1 + reasm.Reassembly.expired.cost + E)) := by
  generalize hk : N - j.val = k
  induction k using Nat.strong_induction_on generalizing self j with
  | _ k ih =>
    subst hk
    rw [Ip.expire_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next j self.reasm.count (by scalar_tac)
      have hstep := Counted.mul_step (1 + reasm.Reassembly.expired.cost + E) hnxtv
        (by scalar_tac : j.val < N)
      change (N - j.val) * (1 + 2 + E) =
        (N - nxt.val) * (1 + 2 + E) + (1 + 2 + E) at hstep
      have IH : ∀ st, st.reasm.count.val = N →
          Bounded (Ip.expire_loop memoryMemoryInst st now nxt)
            ((N - nxt.val) * (1 + reasm.Reassembly.expired.cost + E)) :=
        fun st hs => ih _ (by scalar_tac) st nxt hs rfl
      have hCurrent := hEnd self j hCount
      clear ih
      bound_done_split
    · bound_done

end fictionet_layer_ip.Counted
