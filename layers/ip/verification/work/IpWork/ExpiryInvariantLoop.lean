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

theorem Ip.expire_loop_invariant_work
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
    (P : Ip M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6
      Clause0_Slots Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6 → Prop)
    (hCount : self.reasm.count.val = N) (hP : P self)
    (hEnd : ∀ st i, st.reasm.count.val = N → P st →
      Bounded (Ip.end_slot memoryMemoryInst st i now) E)
    (hFrame : ∀ st i st' c, (Ip.end_slot memoryMemoryInst st i now).run = ok (st', c) →
      st'.reasm.count = st.reasm.count)
    (hInv : ∀ st i st' c, P st → (Ip.end_slot memoryMemoryInst st i now).run = ok (st', c) → P st') :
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
      have IH : ∀ st, st.reasm.count.val = N → P st →
          Bounded (Ip.expire_loop memoryMemoryInst st now nxt)
            ((N - nxt.val) * (1 + reasm.Reassembly.expired.cost + E)) :=
        fun st hs hp => ih _ (by scalar_tac) st nxt hs hp rfl
      have hCurrent := hEnd self j hCount hP
      clear ih
      bound_done_split
    · bound_done

end fictionet_layer_ip.Counted
