import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapPhase
import FictionetLayerUdp.Groups.Udp_awaits_source
import UdpLayer.Lemmas.Queue
import FictionetLayerUdp.Groups.Udp_unsendable

/-! # The refusal of a datagram queued from 0.0.0.0

When such a head may not go, `pull` takes it off its row and reports it. It is
`SourceNotLocal` when the datagram fits, for an ended and a revoked permission and for
a remote other than 255.255.255.255 alike, and `DoesNotFit` when it does not. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpQueue UdpEffect Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}

private theorem checkOf_plain (s4 : U32) (s6 : U128) (a : AddressLists) (x : addresses.Address) :
    checkOf s4 s6 a x = .Unchecked ∨ checkOf s4 s6 a x = .Held := by
  unfold checkOf; split <;> simp

private theorem recheckOf_plain (l : addresses.Address) (was : SourceCheck) {now : SourceCheck}
    (plain : now = .Unchecked ∨ now = .Held) : recheckOf l was now ≠ .Unspecified ∧ recheckOf l was now ≠ .Revoked := by
  rcases plain with rfl | rfl <;> cases was <;> simp only [recheckOf] <;> (try split) <;> simp

/-- The source check keeps what was queued under a permission, and makes none. -/
private theorem sameBut_bootstrap {s4 : U32} {s6 : U128} {a : AddressLists} {m m' : Meta}
    (family : same_family m.local m.remote = ok true) (h : SameBut s4 s6 a m m') :
    (IsBootstrapMeta m → m' = m) ∧ (IsBootstrapMeta m' → IsBootstrapMeta m) := by
  rcases h.entry with e | ⟨o, sc, r⟩
  · have same_ : m' = m := by rw [h.rest, e]
    rw [same_]; exact ⟨fun _ => rfl, id⟩
  · refine ⟨?_, ?_⟩
    · rintro ⟨_, _, _, _, _, e, z | z⟩ <;> rw [r.outbound] at e <;> injection e with _ e
      · exact (r.specified (e.trans z)).elim
      · exact (r.not_revoked (e.trans z)).elim
    · rintro ⟨_, _, _, _, _, e, z⟩
      rw [r.rewritten] at e
      injection e with _ e
      have is_ := r.checked family
      rw [e] at is_
      have plain := checkOf_plain s4 s6 a m.local
      have no := recheckOf_plain m.local o.check plain
      rw [is_] at no
      exact (z.elim no.1 no.2).elim

theorem bootstrapUdp_refused {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem) {n : Usize}
    {u u' : Udp UM U P Rows Addr} {entries : List BootstrapUdpTracked} (table : BootstrapUdpTable mem n u entries)
    {t : BootstrapUdpTracked} (here : t ∈ entries) (head : t.pos = 0) {now : U64} {fits : Bool}
    (size : ∀ row es met pay m, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row u.rows t.occ.slot = ok (some row) →
      UdpTxView mem row.tx es met pay → es[0]? = some m →
        fits_family m.remote m.len u.size4_max u.size6_max = ok fits)
    {report : fictionet_core.layer.Pulled (fictionet_interface_datagrams_with_ports.FromUdp Usize (Slice U8)
      fictionet_interface_datagrams.IcmpMessage)}
    {a : AddressLists} (reads : ReadsAs mem.AddressListInst u.addresses a)
    (ran : Udp.unsendable mem u t.occ.slot now = ok (report, u')) :
    report = .Up (.Sent (.Refused (if fits then .SourceNotLocal else .DoesNotFit))) ∧
      u' = { u with rows := u'.rows } ∧ BootstrapUdpTable mem n u' (bootstrapUdpPopped t.occ.slot entries) := by
  have laws := storage.rows
  obtain ⟨row, read⟩ := table.present t here
  obtain ⟨es₀, met, pay, view⟩ := table.views _ row read
  obtain ⟨m, at_, entry⟩ := table.tracked t here row es₀ met pay read view
  rw [head] at at_
  obtain ⟨es, rfl⟩ : ∃ es, es₀ = m :: es := by
    cases es₀ with
    | nil => cases at_
    | cons x xs => exact ⟨xs, by rw [Option.some.inj at_]⟩
  have fits_ := size row _ met pay m read view at_
  obtain ⟨unspecified, _⟩ := bootstrapUdp_sendable laws table here entry
  unfold Udp.unsendable at ran
  have first : Udp.first_copy mem u t.occ.slot = ok (some m) := by
    unfold Udp.first_copy Udp.first
    rw [read]
    simp only [Std.bind_ok]
    rw [front_view _ _ _ _ view]
    simp
  rw [first] at ran
  simp only [Std.bind_ok, fits_, unspecified, ↓reduceIte] at ran
  obtain ⟨_, four, ran⟩ := Library.bind_ok_inv ran
  obtain rfl := Library.ok_inj four
  simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at ran
  obtain ⟨u₁, refused, ran⟩ := Library.bind_ok_inv ran
  unfold Udp.refuse at refused
  obtain ⟨o, back, read', mutable⟩ := laws.1 u.rows t.occ.slot
  obtain rfl := Library.ok_inj (read.symm.trans read')
  rw [mutable, Std.bind_ok] at refused
  simp only at refused
  obtain ⟨q, pop, refused⟩ := Library.bind_ok_inv refused
  obtain rfl := Library.ok_inj refused
  obtain ⟨q', pop', view₁⟩ := pop_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
    mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
    mem.coreconvertAsMutSelf_PayloadSliceU8Inst view
  obtain rfl := Library.ok_inj (pop'.symm.trans pop)
  obtain ⟨count₁, rows₁⟩ := laws.2.1 _ _ row back mutable { row with wait_v6 := .None, tx := q' }
  obtain ⟨o₂, back₂, read₂, mut₂⟩ := laws.1 (back (some { row with wait_v6 := .None, tx := q' })) t.occ.slot
  obtain rfl := Library.ok_inj (((rows₁ _).trans (ite_eq_left rfl)).symm.trans read₂)
  simp only [mut₂, Std.bind_ok, uncurry_apply_pair] at ran
  obtain ⟨rows, wrote, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨new, checked, wrote⟩ := Library.bind_ok_inv wrote
  obtain rfl := Library.ok_inj wrote
  obtain ⟨count₂, rows₂⟩ := laws.2.1 _ _ _ back₂ mut₂ new
  obtain ⟨q₂, es', met', out⟩ := check_sources_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
    mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
    mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.AddressListInst (UdpLayerRfc.Lawful.of_chain storage.metas)
    view₁ u.source4 u.source6 u.addresses a reads
  have made : new = { row with wait_v6 := .None, checked4 := new.checked4, checked6 := new.checked6, tx := q₂ } ∧
      (new.checked4 = .Unchecked ∨ new.checked4 = .Held) ∧ (new.checked6 = .Unchecked ∨ new.checked6 = .Held) := by
    unfold Socket.check_source at checked
    simp only [check_eq reads, Std.bind_ok, out.call] at checked
    cases address : row.address with
    | none =>
      simp only [address, Std.bind_ok, uncurry_apply_pair] at checked
      obtain rfl := Library.ok_inj checked
      exact ⟨by rw [← address], checkOf_plain _ _ _ _, checkOf_plain _ _ _ _⟩
    | some x =>
      cases x <;> simp only [address, Std.bind_ok, uncurry_apply_pair] at checked <;>
        obtain rfl := Library.ok_inj checked
      · exact ⟨by rw [← address], checkOf_plain _ _ _ _, .inl rfl⟩
      · exact ⟨by rw [← address], .inl rfl, checkOf_plain _ _ _ _⟩
  have families : ∀ x ∈ es, same_family x.local x.remote = ok true := fun x h =>
    table.families _ row _ met pay read view x (List.mem_cons_of_mem _ h)
  have done_ : u' = { u with rows := back₂ (some new) } ∧
      report = .Up (.Sent (.Refused (if fits then .SourceNotLocal else .DoesNotFit))) := by
    cases fits <;> simp only [↓reduceIte, Bool.false_eq_true] at ran ⊢ <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran) <;> exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := done_
  refine ⟨rfl, rfl, table.pop (new := new) (count₂.trans count₁) read ((rows₂ _).trans (ite_eq_left rfl))
    (fun j h => ((rows₂ j).trans (ite_eq_right h)).trans ((rows₁ j).trans (ite_eq_right h))) rfl ?_ made.2 view
    (es' := es') (met' := met') ?_ ?_ ?_⟩
  · rw [made.1]; exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [made.1]; exact out.view
  · intro x' there
    have pairs := List.forall₂_iff_get.mp out.same_but
    obtain ⟨k, lt, eq⟩ := List.mem_iff_getElem.mp there
    have lt' : k < es.length := pairs.1 ▸ lt
    have one := pairs.2 k lt' lt
    simp only [List.get_eq_getElem, eq] at one
    rw [one.rest]; exact families es[k] (List.getElem_mem lt')
  · refine List.forall₂_iff_get.mpr ⟨out.same_but.length_eq, fun k lt lt' => ?_⟩
    exact sameBut_bootstrap (families _ (List.getElem_mem lt)) ((List.forall₂_iff_get.mp out.same_but).2 k lt lt')

end StackGlue.Poll
