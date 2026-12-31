import StackProofs.Top.Glue.PollUdpExplicitSourceRecheckRow
import UdpLayer.Top.CheckedView
import UdpLayer.Top.SocketSizes

/-! # What native `Udp::check_sources` does to the whole socket table

`udpCheckSources_table` reads the native run back, for any table and any queue
contents. The fields outside the rows stay, but for the IPv4 source, which is
filled from the host's addresses when it was zero. The count stays, an empty
place stays empty, and every socket keeps everything but its two bound-address
checks and its send queue's metadata. In that metadata each entry stays at its
place, with its run of octets, and only its source check is written
(`QueueRechecked`). Nothing here reads the model. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section UdpTableChecked

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsTc (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- One socket after its native source check at `s4`, `s6` and the addresses `a`. -/
structure UdpSocketChecked (mem : memory.Memory UM U P Rows Addr)
    (s4 : U32) (s6 : U128) (a : UdpEffect.AddressLists) (sock sock' : Socket U P) : Prop where
  /-- Only the two bound-address checks and the send metadata are written: the
  queue's head, length, tail and octets are the old ones. -/
  fields : sock' = { sock with
    checked4 := sock'.checked4, checked6 := sock'.checked6
    tx := { sock.tx with «meta» := sock'.tx.meta } }
  size : SameSizes mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx sock'.tx
  /-- Each entry keeps its place, addresses, port and octets, and its source
  check is the native recheck of the old one. -/
  entries : ∀ es met pay, View mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay →
    ∃ es' met', View mem.coreconvertAsRefSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock'.tx es' met' pay ∧
      List.Forall₂ (QueueRechecked s4 s6 a) es es'

/-- The table after native `Udp::check_sources` with the addresses `a`. -/
structure UdpTableChecked (mem : memory.Memory UM U P Rows Addr)
    (a : UdpEffect.AddressLists) (s s' : UdpState) : Prop where
  fields : s' = { s with rows := s'.rows, source4 := UdpEffect.source4Of s.source4 a }
  count : (uRowsTc mem).count s'.rows = (uRowsTc mem).count s.rows
  empty : ∀ i, (uRowsTc mem).row s.rows i = ok none → (uRowsTc mem).row s'.rows i = ok none
  row : ∀ i sock, (uRowsTc mem).row s.rows i = ok (some sock) →
    ∃ sock', socketCheckSource mem sock (UdpEffect.source4Of s.source4 a) s.source6 s.addresses =
        ok sock' ∧
      (uRowsTc mem).row s'.rows i = ok (some sock') ∧
      UdpSocketChecked mem (UdpEffect.source4Of s.source4 a) s.source6 a sock sock'

/-- The checked socket keeps what names its receive port and its permission. -/
theorem UdpSocketChecked.same {mem : memory.Memory UM U P Rows Addr} {s4 : U32} {s6 : U128}
    {a : UdpEffect.AddressLists} {sock sock' : Socket U P}
    (h : UdpSocketChecked mem s4 s6 a sock sock') : SameSocket sock' sock := by
  rw [h.fields]; exact ⟨rfl, rfl, rfl, rfl⟩

/-- And its memory. -/
theorem UdpSocketChecked.memory {mem : memory.Memory UM U P Rows Addr} {s4 : U32} {s6 : U128}
    {a : UdpEffect.AddressLists} {sock sock' : Socket U P}
    (h : UdpSocketChecked mem s4 s6 a sock sock') : SameMemory mem sock sock' where
  rx := by rw [h.fields]; exact .refl _
  tx := h.size

/-- A socket in the checked table is an old one after its check. -/
theorem UdpTableChecked.back {mem : memory.Memory UM U P Rows Addr}
    (law : RowsLawful (uRowsTc mem)) {a : UdpEffect.AddressLists} {s s' : UdpState}
    (h : UdpTableChecked mem a s s') {i : Usize} {sock' : Socket U P}
    (hRow : (uRowsTc mem).row s'.rows i = ok (some sock')) :
    ∃ sock, (uRowsTc mem).row s.rows i = ok (some sock) ∧
      UdpSocketChecked mem (UdpEffect.source4Of s.source4 a) s.source6 a sock sock' := by
  obtain ⟨o, _, hRead, _⟩ := law.1 s.rows i
  cases o with
  | none => cases Library.ok_inj ((h.empty i hRead).symm.trans hRow)
  | some sock =>
    obtain ⟨new, _, hNew, checked⟩ := h.row i sock hRead
    obtain rfl := Option.some.inj (Library.ok_inj (hNew.symm.trans hRow))
    exact ⟨sock, hRead, checked⟩

/-- An empty place of the checked table was empty. -/
theorem UdpTableChecked.back_empty {mem : memory.Memory UM U P Rows Addr}
    (law : RowsLawful (uRowsTc mem)) {a : UdpEffect.AddressLists} {s s' : UdpState}
    (h : UdpTableChecked mem a s s') {i : Usize} (hRow : (uRowsTc mem).row s'.rows i = ok none) :
    (uRowsTc mem).row s.rows i = ok none := by
  obtain ⟨o, _, hRead, _⟩ := law.1 s.rows i
  cases o with
  | none => exact hRead
  | some sock =>
    obtain ⟨_, _, hNew, _⟩ := h.row i sock hRead
    cases Library.ok_inj (hNew.symm.trans hRow)

theorem socketCheckSource_checked {mem : memory.Memory UM U P Rows Addr}
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    {sock sock' : Socket U P} {s4 : U32} {s6 : U128} {ad : Addr} {a : UdpEffect.AddressLists}
    (reads : UdpEffect.ReadsAs mem.AddressListInst ad a)
    (run : socketCheckSource mem sock s4 s6 ad = ok sock') :
    UdpSocketChecked mem s4 s6 a sock sock' := by
  refine ⟨?_, (SameMemory.checked hM run).tx, fun es met pay view => checked_view hM view reads run⟩
  have queued : ∀ q', Queue.check_sources mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.AddressListInst sock.tx s4 s6 ad = ok q' →
      q' = { sock.tx with «meta» := q'.meta } := by
    intro q' hq
    unfold Queue.check_sources at hq
    obtain ⟨_, _, hq⟩ := Library.bind_ok_inv hq
    obtain ⟨_, _, hq⟩ := Library.bind_ok_inv hq
    obtain rfl := Library.ok_inj hq
    rfl
  unfold socketCheckSource Socket.check_source at run
  cases ha : sock.address with
  | none =>
    simp only [ha, UdpEffect.check_eq reads, bind_ok, Std.uncurry_apply_pair] at run
    obtain ⟨q', hq, run⟩ := Library.bind_ok_inv run
    obtain rfl := Library.ok_inj run
    have := queued q' hq
    cases sock; cases ha; dsimp only at this ⊢; congr 1
  | some addr =>
    cases addr <;>
      (simp only [ha, UdpEffect.check_eq reads, bind_ok, Std.uncurry_apply_pair] at run
       obtain ⟨q', hq, run⟩ := Library.bind_ok_inv run
       obtain rfl := Library.ok_inj run
       have := queued q' hq
       cases sock; cases ha; dsimp only at this ⊢; congr 1)

/-- The loop writes sockets only where there were sockets. -/
private theorem check_sources_loop_places {mem : memory.Memory UM U P Rows Addr}
    (law : RowsLawful (uRowsTc mem)) {s4 : U32} {s6 : U128} {ad : Addr} {n : Usize} {out : Rows} :
    ∀ (k : Nat) (t : Rows) (i : Usize), n.val - i.val = k →
      Udp.check_sources_loop mem t s4 s6 ad n i = ok out →
      (uRowsTc mem).count out = (uRowsTc mem).count t ∧
      ∀ j, (uRowsTc mem).row t j = ok none → (uRowsTc mem).row out j = ok none := by
  intro k
  induction k with
  | zero =>
    intro t i hk run
    have stop : ¬ i < n := by scalar_tac
    rw [Udp.check_sources_loop, ite_eq_right stop] at run
    obtain rfl := Library.ok_inj run
    exact ⟨rfl, fun _ h => h⟩
  | succ k ih =>
    intro t i hk run
    have inside : i < n := by scalar_tac
    rw [Udp.check_sources_loop, ite_eq_left inside] at run
    obtain ⟨o, back, hRead, hMut⟩ := law.1 t i
    rw [hMut, Std.bind_ok] at run
    obtain ⟨t2, hWrite, hRest⟩ := Library.bind_ok_inv run
    obtain ⟨i1, hAdd, hTail⟩ := Library.bind_ok_inv hRest
    clear run hRest
    have hI1 : i1.val = i.val + 1 := by
      obtain ⟨z, hz, hzv⟩ := Library.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      exact (congrArg UScalar.val (Library.ok_inj (hAdd.symm.trans hz))).trans hzv
    obtain ⟨hCount, hNone⟩ := ih t2 i1 (by omega) hTail
    cases o with
    | none =>
      obtain rfl := Library.ok_inj hWrite
      rw [law.2.2.2 t i back hMut] at hCount hNone
      exact ⟨hCount, hNone⟩
    | some old =>
      obtain ⟨new, _, hWrite⟩ := Library.bind_ok_inv hWrite
      obtain rfl := Library.ok_inj hWrite
      obtain ⟨sameCount, rows⟩ := law.2.1 t i old back hMut new
      refine ⟨hCount.trans sameCount, fun j hj => hNone j ?_⟩
      rw [rows j, ite_eq_right ?_]
      · exact hj
      · rintro rfl; rw [hRead] at hj; cases Library.ok_inj hj

/-- Native `Udp::check_sources` on any table. -/
theorem udpCheckSources_table {mem : memory.Memory UM U P Rows Addr}
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (law : RowsLawful (uRowsTc mem)) {s s' : UdpState} {a : UdpEffect.AddressLists}
    (reads : UdpEffect.ReadsAs mem.AddressListInst s.addresses a)
    (run : Udp.check_sources mem s = ok s') : UdpTableChecked mem a s s' := by
  have row : ∀ i sock, (uRowsTc mem).row s.rows i = ok (some sock) → _ :=
    fun i sock hRow => (udpCheckSources_row law reads run hRow).2
  unfold Udp.check_sources at run
  rw [UdpEffect.source4_of_eq reads, bind_ok] at run
  obtain ⟨n, hCount, run⟩ := Library.bind_ok_inv run
  obtain ⟨out, hLoop, run⟩ := Library.bind_ok_inv run
  obtain rfl := Library.ok_inj run
  obtain ⟨count, empty⟩ := check_sources_loop_places law _ s.rows 0#usize rfl hLoop
  refine ⟨rfl, count, empty, fun i sock hRow => ?_⟩
  obtain ⟨sock', hCheck, hAfter⟩ := row i sock hRow
  exact ⟨sock', hCheck, hAfter, socketCheckSource_checked hM reads hCheck⟩

end UdpTableChecked

#print axioms socketCheckSource_checked
#print axioms udpCheckSources_table

end StackGlue.Poll
