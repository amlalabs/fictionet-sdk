import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapPlain

/-! # The source check on a row that holds datagrams queued from 0.0.0.0 -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec UdpEffect

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr}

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

private theorem settled_of_sameBut {s4 : U32} {s6 : U128} {a : AddressLists} {m m' : Meta}
    (family : same_family m.local m.remote = ok true) (h : SameBut s4 s6 a m m') : UdpMetaSettled m m' := by
  obtain ⟨same_, none_⟩ := sameBut_bootstrap family h
  refine ⟨by rw [h.rest]; exact ⟨rfl, rfl⟩, same_, none_, fun old => ?_⟩
  rcases h.entry with e | ⟨o, sc, r⟩
  · rw [e]; exact old
  · exact ⟨_, _, _, _, _, r.rewritten⟩

/-- `check_source` on a row rewrites only checks the host's addresses decide. -/
theorem udpRowSettled_of_check (storage : UdpStorageLaws mem) {s4 : U32} {s6 : U128} {ad : Addr} {a : AddressLists}
    (reads : ReadsAs mem.AddressListInst ad a) {row new : Socket U P}
    (views : ∃ es met pay, UdpTxView mem row.tx es met pay)
    (families : ∀ es met pay, UdpTxView mem row.tx es met pay → ∀ m ∈ es, same_family m.local m.remote = ok true)
    (run : Socket.check_source mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.AddressListInst row
      s4 s6 ad = ok new) :
    UdpRowSettled mem row new ∧ new.wait_v6 = row.wait_v6 ∧
      ((new.checked4 = .Unchecked ∨ new.checked4 = .Held) ∧ (new.checked6 = .Unchecked ∨ new.checked6 = .Held)) := by
  obtain ⟨es, met, pay, view⟩ := views
  obtain ⟨q, es', met', out⟩ := check_sources_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
    mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
    mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.AddressListInst (Lawful.of_chain storage.metas) view s4 s6 ad a reads
  have made : new = { row with checked4 := new.checked4, checked6 := new.checked6, tx := q } ∧
      (new.checked4 = .Unchecked ∨ new.checked4 = .Held) ∧ (new.checked6 = .Unchecked ∨ new.checked6 = .Held) := by
    unfold Socket.check_source at run
    simp only [check_eq reads, Std.bind_ok, out.call] at run
    cases address : row.address with
    | none =>
      simp only [address, Std.bind_ok, uncurry_apply_pair] at run
      obtain rfl := Library.ok_inj run
      exact ⟨by rw [← address], checkOf_plain _ _ _ _, checkOf_plain _ _ _ _⟩
    | some x =>
      cases x <;> simp only [address, Std.bind_ok, uncurry_apply_pair] at run <;>
        obtain rfl := Library.ok_inj run
      · exact ⟨by rw [← address], checkOf_plain _ _ _ _, .inl rfl⟩
      · exact ⟨by rw [← address], .inl rfl, checkOf_plain _ _ _ _⟩
  refine ⟨⟨by rw [made.1]; exact ⟨rfl, rfl, rfl, rfl⟩, fun _ => made.2, fun es₁ met₁ pay₁ v => ?_⟩,
    by rw [made.1], made.2⟩
  obtain ⟨rfl, rfl⟩ := udpTxView_unique view v
  refine ⟨es', met', by rw [made.1]; exact out.view, ?_⟩
  obtain ⟨len, each⟩ := List.forall₂_iff_get.mp out.rechecked
  exact List.forall₂_iff_get.mpr ⟨len, fun k lt lt' =>
    settled_of_sameBut (families _ met pay₁ view _ (List.getElem_mem lt)) (each k lt lt').sameBut⟩

end StackGlue.Poll
