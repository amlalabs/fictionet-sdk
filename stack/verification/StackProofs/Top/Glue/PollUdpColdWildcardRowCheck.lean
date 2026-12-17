import StackProofs.Top.Glue.PollUdpColdWildcardState

/-! # Source recheck of one row that holds a queued cold wildcard

`socket_check_source_cold_wildcard` runs native `Socket.check_source` on the
wildcard's row. Both the whole-table check and the recheck inside `Udp.pull`
use it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardRowCheck

variable {UM U P Rows Addr : Type}

private theorem split_rechecked_entry {α β : Type} {r : α → β → Prop}
    (prior : List α) (entry : α) (suffix : List α) {out : List β}
    (related : List.Forall₂ r (prior ++ [entry] ++ suffix) out) :
    ∃ prior' entry' suffix',
      out = prior' ++ [entry'] ++ suffix' ∧ List.Forall₂ r prior prior' ∧
      r entry entry' ∧ List.Forall₂ r suffix suffix' := by
  induction prior generalizing out with
  | nil =>
    change List.Forall₂ r (entry :: suffix) out at related
    cases related with
    | cons head tail => exact ⟨[], _, _, rfl, .nil, head, tail⟩
  | cons first rest ih =>
    change List.Forall₂ r (first :: (rest ++ [entry] ++ suffix)) out at related
    cases related with
    | cons head tail =>
      obtain ⟨prior', entry', suffix', rfl, before, tracked, after⟩ := ih tail
      exact ⟨_ :: prior', entry', suffix', rfl, .cons head before, tracked, after⟩

/-- Per-row `Socket.check_source` update on `ColdWildcardRow`: rechecks ordinary
entries via `RetainedSendOf.recheck` and the tracked wildcard via
`ColdWildcardEntryMatch.recheck` (promoting `.Unchecked → .Held` when the
same-family fallback is nonzero & non-group, or returning to `.Unchecked`
otherwise, never named `Withdrawn`). -/
theorem socket_check_source_cold_wildcard {mem : memory.Memory UM U P Rows Addr}
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    {cOld cNew : Cfg} (hOkNew : CfgOk cNew) (hCap : cNew.cap = cOld.cap) (hBoot : cNew.boot = cOld.boot)
    {q : Udp.Host.Run} {ups : List Up'}
    {occ : ColdWildcardOccurrence} {pos : Nat} {sc : SourceCheck}
    {sock : Socket U P} {pending : List Udp.Host.PendingSend}
    (hSc : sc = .Unchecked ∨ sc = .Held)
    (hRow : ColdWildcardRow mem cOld q ups occ pos sc sock pending)
    (ad : Addr) (reads : UdpEffect.ReadsAs mem.AddressListInst ad cNew.addrs) :
    let sc' := if coldWildcardFallbackOk occ.family cNew.s4 cNew.s6 then SourceCheck.Held else .Unchecked
    ∃ sock', Socket.check_source mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst
        mem.AddressListInst sock cNew.s4 cNew.s6 ad = ok sock' ∧
      sock'.port = sock.port ∧ sock'.address = sock.address ∧ sock'.remote = sock.remote ∧
      sock'.rx = sock.rx ∧ sock'.deferred = sock.deferred ∧ sock'.bootstrap = sock.bootstrap ∧
      sock'.wait_v6 = sock.wait_v6 ∧ sock'.tx.len = sock.tx.len ∧
      ColdWildcardRow mem cNew q ups occ pos sc' sock' pending := by
  intro sc'
  obtain ⟨esB, mWc, esA, met, pay, ht⟩ := hRow.tx
  let es := esB ++ [mWc] ++ esA
  obtain ⟨t', met', hCheck⟩ :=
    check_sources_loop_spec mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.AddressListInst hM cNew.s4 cNew.s6 ad cNew.addrs reads sock.tx.start sock.tx.len (Slice.len met)
      (by rw [slice_len_val]; exact ht.view.entries) (by rw [slice_len_val]; exact ht.view.room)
      (by rw [slice_len_val]; exact ht.view.start) (by rw [slice_len_val]; exact ht.view.fitsM)
      es ht.view.len.symm sock.tx.len.val 0#usize sock.tx.meta met (by simp) (by scalar_tac) ht.view.hmeta
      (by rw [slice_len_val]) (fun k hk _ => by rw [slice_len_val]; exact ht.view.slots k hk)
  have hex : ∀ k (hk : k < es.length), ∃ m', met'.val[(sock.tx.start.val + k) % met.length]? = some m' ∧
      StrictRechecked cNew.s4 cNew.s6 cNew.addrs es[k] m' := fun k hk => by
    have := hCheck.after k hk (Nat.zero_le _); rwa [slice_len_val] at this
  choose gM hgSlot hgRec using hex
  let es' := List.ofFn (fun i : Fin es.length => gM i.val i.isLt)
  have hEsLen : es'.length = es.length := by simp [es']
  have hAligned : List.Forall₂ (StrictRechecked cNew.s4 cNew.s6 cNew.addrs) es es' := by
    rw [List.forall₂_iff_get]
    refine ⟨hEsLen.symm, fun k oldBound newBound => ?_⟩
    change StrictRechecked cNew.s4 cNew.s6 cNew.addrs es[k] (es'.get ⟨k, newBound⟩)
    rw [show es'.get ⟨k, newBound⟩ = gM k oldBound by simp [es']]
    exact hgRec k oldBound
  obtain ⟨esB', mWc', esA', hEs'Split, hBefore, hMiddle, hAfter⟩ :=
    split_rechecked_entry esB mWc esA hAligned
  have hLayout : UdpRing.Layout pay.length sock.tx.tail.val (es'.map UdpQueue.run) := by
    have hRuns : es'.map UdpQueue.run = es.map UdpQueue.run := by
      apply List.ext_getElem (by simp [hEsLen])
      intro k hk1 _; simp only [List.getElem_map, es', List.getElem_ofFn]
      have ⟨hR, _⟩ := hgRec k (by simpa [hEsLen] using hk1); unfold UdpQueue.run; rw [hR]
    rw [hRuns]; exact ht.view.layout
  have hView' : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      { sock.tx with «meta» := t' } (esB' ++ [mWc'] ++ esA') met' pay := by
    rw [← hEs'Split]
    exact ⟨hCheck.metas, ht.view.hpay, hCheck.length ▸ ht.view.entries, (by rw [hEsLen]; exact ht.view.len),
      hCheck.length ▸ ht.view.room, hCheck.length ▸ ht.view.start,
      (fun k hk => by rw [hCheck.length]; simp only [es', List.getElem_ofFn]; exact hgSlot k (hEsLen ▸ hk)),
      hLayout, ht.view.fitsP, hCheck.length ▸ ht.view.fitsM⟩
  have hQCall : Queue.check_sources mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst
      mem.AddressListInst sock.tx cNew.s4 cNew.s6 ad = ok { sock.tx with «meta» := t' } := by
    unfold Queue.check_sources; simp only [ht.view.hmeta, bind_ok, hCheck.call]
  have hWcMatch' : ColdWildcardEntryMatch occ sc' pay.val mWc' :=
    (ht.entry.recheck hSc hMiddle).1
  have hEsB'Len : esB'.length = pos := hBefore.length_eq.symm.trans ht.posEq
  have alignedOrdinary := forall₂_append hBefore hAfter
  have hOrdSends' : List.Forall₂ (RetainedSendOf cNew q.host.ports q.host.bootstrap pay.val)
      (esB' ++ esA') pending := by
    rw [List.forall₂_iff_get]
    refine ⟨alignedOrdinary.length_eq.symm.trans ht.ordinary.length_eq, fun k newBound pendingBound => ?_⟩
    have oldBound : k < (esB ++ esA).length := alignedOrdinary.length_eq ▸ newBound
    exact ((List.forall₂_iff_get.mp ht.ordinary).2 k oldBound pendingBound).recheck hOkNew hBoot
      ((List.forall₂_iff_get.mp alignedOrdinary).2 k oldBound newBound)
  obtain ⟨esR, metR, payR, hrq⟩ := hRow.rx
  have build : ∀ (sOut : Socket U P),
      sOut.port = sock.port → sOut.address = sock.address → sOut.remote = sock.remote →
      sOut.rx = sock.rx → sOut.deferred = sock.deferred → sOut.bootstrap = sock.bootstrap →
      sOut.wait_v6 = sock.wait_v6 → sOut.tx = { sock.tx with «meta» := t' } →
      sOut.port = sock.port ∧ sOut.address = sock.address ∧ sOut.remote = sock.remote ∧
      sOut.rx = sock.rx ∧ sOut.deferred = sock.deferred ∧ sOut.bootstrap = sock.bootstrap ∧
      sOut.wait_v6 = sock.wait_v6 ∧ sOut.tx.len = sock.tx.len ∧
      ColdWildcardRow mem cNew q ups occ pos sc' sOut pending := by
    intro sOut hp ha hr hrx hd hb hw htxEq
    have hpo : portOfSock sOut = portOfSock sock := by simp [portOfSock, hp, ha, hr]
    have hent : heldOfEntry sOut payR.val = heldOfEntry sock payR.val := by
      funext m; simp [heldOfEntry, hpo, hp]
    exact ⟨hp, ha, hr, hrx, hd, hb, hw, by rw [htxEq],
      ⟨by rw [hRow.handle, hp, hpo],
       ⟨esR, metR, payR, ⟨by rw [hrx]; exact hrq.view, hCap ▸ hrq.cap, hrq.datagrams,
         fun e => hrq.unbound (by rw [← hp]; exact e),
         fun e => by rw [hent, hpo]; exact hrq.held (by rw [← hp]; exact e)⟩⟩,
       ⟨esB', mWc', esA', met', pay, ⟨by rw [htxEq]; exact hView', hCap ▸ ht.cap, hEsB'Len, hOrdSends', hWcMatch'⟩⟩⟩⟩
  rcases ha : sock.address with _ | a'
  · let sOut : Socket U P :=
      { sock with
        address := none,
        checked4 := UdpEffect.checkOf cNew.s4 cNew.s6 cNew.addrs (.V4 (Array.repeat 4#usize 0#u8)),
        checked6 := UdpEffect.checkOf cNew.s4 cNew.s6 cNew.addrs (.V6 (Array.repeat 16#usize 0#u8)),
        tx := { sock.tx with «meta» := t' } }
    exact ⟨sOut, by unfold Socket.check_source; simp [ha, UdpEffect.check_eq reads, hQCall, sOut],
      by simpa [ha] using build sOut rfl ha.symm rfl rfl rfl rfl rfl rfl⟩
  · rcases a' with o | o
    · let sOut : Socket U P :=
        { sock with
          checked4 := UdpEffect.checkOf cNew.s4 cNew.s6 cNew.addrs (.V4 o),
          checked6 := .Unchecked, tx := { sock.tx with «meta» := t' } }
      exact ⟨sOut, by unfold Socket.check_source; simp [ha, UdpEffect.check_eq reads, hQCall, sOut],
        by simpa [ha] using build sOut rfl rfl rfl rfl rfl rfl rfl rfl⟩
    · let sOut : Socket U P :=
        { sock with
          checked4 := .Unchecked,
          checked6 := UdpEffect.checkOf cNew.s4 cNew.s6 cNew.addrs (.V6 o),
          tx := { sock.tx with «meta» := t' } }
      exact ⟨sOut, by unfold Socket.check_source; simp [ha, UdpEffect.check_eq reads, hQCall, sOut],
        by simpa [ha] using build sOut rfl rfl rfl rfl rfl rfl rfl rfl⟩

end ColdWildcardRowCheck

#print axioms socket_check_source_cold_wildcard

end StackGlue.Poll
