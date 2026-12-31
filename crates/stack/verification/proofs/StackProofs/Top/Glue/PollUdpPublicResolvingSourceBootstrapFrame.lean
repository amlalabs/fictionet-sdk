import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapEntry
import StackProofs.Top.Glue.PollUdpRetainedBundleEntry

/-! # The rows of a table read before and after a native write -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpQueue Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
private abbrev uRowsBf (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst
variable {mem : memory.Memory UM U P Rows Addr}

/-- A queue is read one way. -/
theorem udpTxView_unique {q : Queue U P} {es es' : List Meta} {met met' : Slice Meta} {pay pay' : Slice U8}
    (a : UdpTxView mem q es met pay) (b : UdpTxView mem q es' met' pay') : es' = es ∧ pay' = pay := by
  obtain rfl := Library.ok_inj (a.hmeta.symm.trans b.hmeta)
  obtain rfl := Library.ok_inj (a.hpay.symm.trans b.hpay)
  have len : es'.length = es.length := b.len.symm.trans a.len
  refine ⟨List.ext_getElem len fun k h h' => ?_, rfl⟩
  exact Option.some.inj ((b.slots k h).symm.trans (a.slots k h'))

/-- Rows that read the same are rows with every entry kept. -/
theorem UdpRowsRechecked.of_same {before after : Rows}
    (count : (uRowsBf mem).count after = (uRowsBf mem).count before)
    (rows : ∀ i, (uRowsBf mem).row after i = (uRowsBf mem).row before i) :
    UdpRowsRechecked mem id before after :=
  ⟨count, fun i h => (rows i).trans h, fun i old h => ⟨old, (rows i).trans h, rfl, fun es met pay v =>
    ⟨met, by rw [List.map_id]; exact v⟩⟩, fun i old new was now => by
      cases Library.ok_inj (((rows i).trans was).symm.trans now); exact .refl _⟩

/-- The rows before, read back from the rows after. -/
theorem UdpRowsRechecked.back (laws : RowsLawful (uRowsBf mem)) {f : Meta → Meta} {before after : Rows}
    (kept : UdpRowsRechecked mem f before after) {i : Usize} {new : Socket U P}
    (read : (uRowsBf mem).row after i = ok (some new)) :
    ∃ old, (uRowsBf mem).row before i = ok (some old) ∧
      new = { old with bootstrap := new.bootstrap, tx := new.tx } ∧
      ∀ es met pay, UdpTxView mem old.tx es met pay → ∃ met', UdpTxView mem new.tx (es.map f) met' pay := by
  obtain ⟨o, _, was, _⟩ := laws.1 before i
  cases o with
  | none => cases Library.ok_inj ((kept.none_ i was).symm.trans read)
  | some old =>
    obtain ⟨new', read', rest⟩ := kept.row i old was
    obtain rfl := Option.some.inj (Library.ok_inj (read'.symm.trans read))
    exact ⟨old, was, rest⟩

end StackGlue.Poll
