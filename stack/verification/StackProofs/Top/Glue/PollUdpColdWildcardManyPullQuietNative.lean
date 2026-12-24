import StackProofs.Top.Glue.PollUdpColdWildcardManyPullQuietOutcome

/-! # The native drop of a row's first entry inside `Udp.unsendable`

`udp_head_taken` runs `Udp.refuse` and the source recheck of that row on any
queue view. It uses no relation to what the entries stand for. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

section UdpHeadTaken

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsTk (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Native `Socket.check_source` on any queue view: only the entries' checks and
the socket's own checks may change. -/
theorem socket_check_source_view {mem : memory.Memory UM U P Rows Addr}
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (s4 : U32) (s6 : U128) {ad : Addr} {addrs : UdpEffect.AddressLists}
    (reads : UdpEffect.ReadsAs mem.AddressListInst ad addrs)
    {sock : Socket U P} {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay) :
    ∃ sock' es' met', Socket.check_source mem.coreconvertAsRefSelf_MetaSliceMetaInst
        mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.AddressListInst sock s4 s6 ad = ok sock' ∧
      SameSocket sock' sock ∧ sock'.rx = sock.rx ∧ sock'.wait_v6 = sock.wait_v6 ∧
      View mem.coreconvertAsRefSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock'.tx es' met' pay ∧
      List.Forall₂ (StrictRechecked s4 s6 addrs) es es' := by
  obtain ⟨t', met', hCheck⟩ :=
    check_sources_loop_spec mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.AddressListInst hM s4 s6 ad addrs reads sock.tx.start sock.tx.len (Slice.len met)
      (by rw [slice_len_val]; exact view.entries) (by rw [slice_len_val]; exact view.room)
      (by rw [slice_len_val]; exact view.start) (by rw [slice_len_val]; exact view.fitsM)
      es view.len.symm sock.tx.len.val 0#usize sock.tx.meta met (by simp) (by scalar_tac) view.hmeta
      (by rw [slice_len_val]) (fun k hk _ => by rw [slice_len_val]; exact view.slots k hk)
  have hex : ∀ k (hk : k < es.length), ∃ m', met'.val[(sock.tx.start.val + k) % met.length]? = some m' ∧
      StrictRechecked s4 s6 addrs es[k] m' := fun k hk => by
    have := hCheck.after k hk (Nat.zero_le _); rwa [slice_len_val] at this
  choose gM hgSlot hgRec using hex
  let es' := List.ofFn (fun i : Fin es.length => gM i.val i.isLt)
  have hEsLen : es'.length = es.length := by simp [es']
  have aligned : List.Forall₂ (StrictRechecked s4 s6 addrs) es es' := by
    rw [List.forall₂_iff_get]
    refine ⟨hEsLen.symm, fun k oldBound newBound => ?_⟩
    change StrictRechecked s4 s6 addrs es[k] (es'.get ⟨k, newBound⟩)
    rw [show es'.get ⟨k, newBound⟩ = gM k oldBound by simp [es']]
    exact hgRec k oldBound
  have hLayout : UdpRing.Layout pay.length sock.tx.tail.val (es'.map UdpQueue.run) := by
    have hRuns : es'.map UdpQueue.run = es.map UdpQueue.run := by
      apply List.ext_getElem (by simp [hEsLen])
      intro k hk1 _; simp only [List.getElem_map, es', List.getElem_ofFn]
      have ⟨hR, _⟩ := hgRec k (by simpa [hEsLen] using hk1); unfold UdpQueue.run; rw [hR]
    rw [hRuns]; exact view.layout
  have hView' : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      { sock.tx with «meta» := t' } es' met' pay :=
    ⟨hCheck.metas, view.hpay, hCheck.length ▸ view.entries, (by rw [hEsLen]; exact view.len),
      hCheck.length ▸ view.room, hCheck.length ▸ view.start,
      (fun k hk => by rw [hCheck.length]; simp only [es', List.getElem_ofFn]; exact hgSlot k (hEsLen ▸ hk)),
      hLayout, view.fitsP, hCheck.length ▸ view.fitsM⟩
  have hQCall : Queue.check_sources mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst
      mem.AddressListInst sock.tx s4 s6 ad = ok { sock.tx with «meta» := t' } := by
    unfold Queue.check_sources; simp only [view.hmeta, bind_ok, hCheck.call]
  obtain ⟨check4, check6, call⟩ : ∃ check4 check6,
      Socket.check_source mem.coreconvertAsRefSelf_MetaSliceMetaInst
        mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.AddressListInst sock s4 s6 ad =
      ok { sock with checked4 := check4, checked6 := check6, tx := { sock.tx with «meta» := t' } } := by
    let z4 := UdpEffect.checkOf s4 s6 addrs (.V4 (Array.repeat 4#usize 0#u8))
    let z6 := UdpEffect.checkOf s4 s6 addrs (.V6 (Array.repeat 16#usize 0#u8))
    rcases ha : sock.address with _ | o | o
    · exact ⟨z4, z6, by unfold Socket.check_source; simp [ha, UdpEffect.check_eq reads, hQCall, z4, z6]⟩
    · exact ⟨UdpEffect.checkOf s4 s6 addrs (.V4 o), .Unchecked,
        by unfold Socket.check_source; simp [ha, UdpEffect.check_eq reads, hQCall]⟩
    · exact ⟨.Unchecked, UdpEffect.checkOf s4 s6 addrs (.V6 o),
        by unfold Socket.check_source; simp [ha, UdpEffect.check_eq reads, hQCall]⟩
  exact ⟨_, es', met', call, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, hView', aligned⟩

/-- `u'` is `u` after native code dropped the first entry of row `i` and checked
the row's sources again: `sock` became `sock'` and the entries `rest` became `rest'`. -/
structure UdpHeadTaken (mem : memory.Memory UM U P Rows Addr) (s4 : U32) (s6 : U128)
    (addrs : UdpEffect.AddressLists) (u u' : UdpState) (i : Usize) (sock sock' : Socket U P)
    (rest rest' : List Meta) (met' : Slice Meta) (pay : Slice U8) : Prop where
  refused : ∀ m notLocal now, Verdict mem u i m false false notLocal →
    Udp.unsendable mem u i now = ok (answerOf i m false notLocal, u')
  frame : u' = { u with rows := u'.rows }
  count : (uRowsTk mem).count u'.rows = (uRowsTk mem).count u.rows
  other : ∀ j, j ≠ i → (uRowsTk mem).row u'.rows j = (uRowsTk mem).row u.rows j
  row : (uRowsTk mem).row u'.rows i = ok (some sock')
  binding : SameSocket sock' sock
  rx : sock'.rx = sock.rx
  wait : sock'.wait_v6 = .None
  view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
    sock'.tx rest' met' pay
  checked : List.Forall₂ (StrictRechecked s4 s6 addrs) rest rest'

theorem udp_head_taken {mem : memory.Memory UM U P Rows Addr}
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (laws : RowsOk (uRowsTk mem)) {u : UdpState} {i : Usize} {addrs : UdpEffect.AddressLists}
    (reads : UdpEffect.ReadsAs mem.AddressListInst u.addresses addrs)
    {sock : Socket U P} {m : Meta} {rest : List Meta} {met : Slice Meta} {pay : Slice U8}
    (row : (uRowsTk mem).row u.rows i = ok (some sock))
    (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx (m :: rest) met pay) :
    ∃ u' sock' rest' met',
      UdpHeadTaken mem u.source4 u.source6 addrs u u' i sock sock' rest rest' met' pay := by
  obtain ⟨_, back, acc⟩ := laws.law.agree u.rows i
  obtain rfl := Library.ok_inj (acc.row.symm.trans row)
  obtain ⟨tx', pop, view1⟩ := pop_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
    mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
    mem.coreconvertAsMutSelf_PayloadSliceU8Inst view
  have refuse := refuse_spec mem u i sock back acc.row_mut tx' pop
  let popped : Socket U P := { sock with tx := tx', wait_v6 := .None }
  let uRef : UdpState := { u with rows := back (some popped) }
  have write := laws.law.write u.rows i sock back acc.row_mut popped
  have rowRef : (uRowsTk mem).row uRef.rows i = ok (some popped) := by simpa using write.rows i
  obtain ⟨_, back2, acc2⟩ := laws.law.agree uRef.rows i
  obtain rfl := Library.ok_inj (acc2.row.symm.trans rowRef)
  obtain ⟨sock', rest', met', recheck, binding, rx, wait, view2, checked⟩ :=
    socket_check_source_view hM u.source4 u.source6 reads (sock := popped) view1
  have write2 := laws.law.write uRef.rows i popped back2 acc2.row_mut sock'
  exact ⟨{ uRef with rows := back2 (some sock') }, sock', rest', met',
    { refused := fun _ _ _ verdict =>
        unsendable_of_run mem (.checked verdict (.dropped refuse) (.some acc2.row_mut recheck))
      frame := rfl
      count := write2.count.trans write.count
      other := fun j hj => ((write2.rows j).trans (ite_eq_right hj)).trans
        ((write.rows j).trans (ite_eq_right hj))
      row := by simpa using write2.rows i
      binding := ⟨binding.port, binding.bootstrap, binding.address, binding.remote⟩
      rx := rx
      wait := wait
      view := view2
      checked := checked }⟩

end UdpHeadTaken

#print axioms socket_check_source_view
#print axioms udp_head_taken

end StackGlue.Poll
