import DnsEngine.Lemmas.Responder.Lookup.Full.Push
import DnsEngine.Lemmas.Responder.Lookup.Returns.AddRow
import FictionetEngineDnsCounted.responder_store_Server_record

/-! # The rows that a walk over the store takes

A walk over the records of the store looks at each row once. It does more for the rows that it takes, and `owed` sums what is still to do for them. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore

set_option autoImplicit false

namespace DnsWork

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config}

/-- The octets of data of row `i`. -/
noncomputable def dataOctets (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (i : Nat) : Nat :=
  ((recordRows MI s)[i]?.map fun row => row.data_len.val).getD 0

theorem dataOctets_keeps {s s' : responder.Server M Z R B O S X} {k : Nat} (keeps : DnsResponderLookupFrame.Keeps MI k s s') :
    dataOctets MI s' = dataOctets MI s := by
  unfold dataOctets
  rw [(DnsResponderLookupExact.keeps_rows MI keeps).1]

/-- `add` copies the owner of row `i`, of at most 255 octets, and its data. -/
theorem row_octets (hlaw : DnsResponderArena.MemoryLawful MI) {s : responder.Server M Z R B O S X} (good : StoreGood MI config s) {i : Usize}
    (inUse : i.val < s.records_len.val) (row : responder.RecordRow) (c : Nat)
    (run : (Counted.responder.store.Server.record MI s i).run = ok (row, c)) :
    row.owner_len.val + row.data_len.val ≤ 255 + dataOctets MI s i.val := by
  obtain ⟨inRows, _, read, rowOk⟩ := row_view MI hlaw (good.toW MI none) i inUse
  obtain rfl := DnsEffect.Lib.ok_inj (read.symm.trans ((Counted.responder.store.Server.record.erase MI s i row).mpr ⟨c, run⟩))
  obtain ⟨valid, length, -⟩ := rowOk.owner
  have short := valid.2
  rw [← flat_length] at short
  simp only [dataOctets, List.getElem?_eq_getElem inRows, Option.map_some, Option.getD_some]
  omega

open Classical in
/-- What the rows from `i` cost that `taken` holds for, with the cost `cost` of each. -/
noncomputable def owed (taken : Nat → Prop) (cost : Nat → Nat) (n i : Nat) : Nat :=
  ∑ j ∈ Finset.Ico i n, if taken j then cost j else 0

variable {taken : Nat → Prop} {cost : Nat → Nat} {n i : Nat}

theorem owed_pass (lt : i < n) : owed taken cost n (i + 1) ≤ owed taken cost n i := by
  rw [owed, owed, Finset.sum_eq_sum_Ico_succ_bot lt]
  exact Nat.le_add_left ..

theorem owed_take (lt : i < n) (take : taken i) : owed taken cost n i = cost i + owed taken cost n (i + 1) := by
  rw [owed, owed, Finset.sum_eq_sum_Ico_succ_bot lt, ite_eq_left take]

/-- What is owed for two sets of rows that are apart is part of what is owed for all of them. -/
theorem owed_apart {some others : Nat → Prop} (inside : ∀ j, some j ∨ others j → taken j) (apart : ∀ j, some j → ¬ others j) :
    owed some cost n i + owed others cost n i ≤ owed taken cost n i := by
  classical
  rw [owed, owed, owed, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have inside := inside j
  have apart := apart j
  split <;> split <;> simp_all

/-- A call after which `?` goes on has given a value. -/
theorem goes_on {α ε : Type} {r : core.result.Result α ε} {d : α}
    (branch : core.result.Result.Insts.CoreOpsTry.branch r = ok (core.ops.control_flow.ControlFlow.Continue d)) : r = .Ok d := by
  cases r <;> simp_all [core.result.Result.Insts.CoreOpsTry.branch]

end DnsWork
