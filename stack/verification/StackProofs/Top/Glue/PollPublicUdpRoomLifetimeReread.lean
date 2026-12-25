import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeState

/-! # Source checks written again in a send queue

`Queue.check_sources` and `Queue.revoke_unspecified` write what an entry says of its
source and nothing else, on every queue with lawful storage. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section Metas

variable {M : Type} {refM : core.convert.AsRef M (Slice Meta)} {mutM : core.convert.AsMut M (Slice Meta)}

/-- The entry ring `after` holds the entries of `before`, other words in them aside. -/
def UdpMetasReread (refM : core.convert.AsRef M (Slice Meta)) (before after : M) : Prop :=
  ∃ old new : Slice Meta, refM.as_ref before = ok old ∧ refM.as_ref after = ok new ∧ new.length = old.length ∧
    ∀ (i : Nat) m, old.val[i]? = some m → ∃ entry, new.val[i]? = some { m with entry := entry }

theorem UdpMetasReread.refl (law : SliceLawful refM mutM) (t : M) : UdpMetasReread refM t t := by
  obtain ⟨s, _, read, _, _⟩ := law t
  exact ⟨s, s, read, read, rfl, fun _ m h => ⟨m.entry, h⟩⟩

theorem UdpMetasReread.trans {a b c : M} (first : UdpMetasReread refM a b) (second : UdpMetasReread refM b c) :
    UdpMetasReread refM a c := by
  obtain ⟨s, t, ra, rb, size, each⟩ := first
  obtain ⟨t', u, rb', rc, size', each'⟩ := second
  obtain rfl := Library.ok_inj (rb.symm.trans rb')
  refine ⟨s, u, ra, rc, size'.trans size, fun i m h => ?_⟩
  obtain ⟨_, h⟩ := each i m h
  obtain ⟨entry, h⟩ := each' i _ h
  exact ⟨entry, h⟩

/-- One entry written back with another `entry`. -/
theorem UdpMetasReread.write (law : SliceLawful refM mutM) {t : M} {s : Slice Meta} {back : Slice Meta → M}
    (mutable : mutM.as_mut t = ok (s, back)) {slot : Usize} {m : Meta} {put : Meta → Slice Meta}
    (found : Slice.index_mut_usize s slot = ok (m, put)) (entry : Entry) :
    UdpMetasReread refM t (back (put { m with entry := entry })) := by
  obtain ⟨s', back', read, mutable', keep⟩ := law t
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (mutable.symm.trans mutable'))
  unfold Slice.index_mut_usize at found
  obtain ⟨m', index, found⟩ := Library.bind_ok_inv found
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj found)
  have at_ : s.val[slot.val]? = some m' := by
    unfold Slice.index_usize at index
    have same_ : s[slot]? = s.val[slot.val]? := rfl
    rw [same_] at index
    cases h : s.val[slot.val]? with
    | none => rw [h] at index; simp at index
    | some x => rw [h] at index; exact congrArg some (Library.ok_inj index)
  refine ⟨s, _, read, keep _ (by simp), by simp, fun i x h => ?_⟩
  by_cases same_ : slot.val = i
  · subst same_
    obtain rfl := Option.some.inj (at_.symm.trans h)
    exact ⟨entry, by rw [Slice.set_val_eq]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 at_).1⟩
  · exact ⟨x.entry, by rw [Slice.set_val_eq, List.getElem?_set_ne same_]; exact h⟩

theorem udpCheckSources_loop_reread {Addr : Type} {list : memory.AddressList Addr} (law : SliceLawful refM mutM)
    {start len entries : Usize} {s4 : U32} {s6 : U128} {addresses : Addr} :
    ∀ (t : M) (seen : Usize) (out : M),
      Queue.check_sources_loop refM mutM list t start len s4 s6 addresses entries seen = ok out →
      UdpMetasReread refM t out := by
  intro t seen out run
  revert t seen out
  apply Queue.check_sources_loop.fixpoint_induct refM mutM list start len s4 s6 addresses entries
    (motive := fun loop => ∀ t seen out, loop t seen = ok out → UdpMetasReread refM t out)
  · exact Loop.answers_admissible2 _
  · intro loop ih t seen out run
    dsimp only at run
    split at run
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨m, _, run⟩ := Library.bind_ok_inv run
      split at run
      · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨⟨_, _⟩, mutable, run⟩ := Library.bind_ok_inv run
        obtain ⟨⟨_, _⟩, found, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        exact (UdpMetasReread.write law mutable found _).trans (ih _ _ _ run)
      · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        exact ih _ _ _ run
    · obtain rfl := Library.ok_inj run
      exact .refl law _

theorem udpRevoke_loop_reread (law : SliceLawful refM mutM) {start len entries : Usize} {port : U16} :
    ∀ (t : M) (seen : Usize) (out : M),
      Queue.revoke_unspecified_loop refM mutM t start len port entries seen = ok out →
      UdpMetasReread refM t out := by
  intro t seen out run
  revert t seen out
  apply Queue.revoke_unspecified_loop.fixpoint_induct refM mutM start len port entries
    (motive := fun loop => ∀ t seen out, loop t seen = ok out → UdpMetasReread refM t out)
  · exact Loop.answers_admissible2 _
  · intro loop ih t seen out run
    dsimp only at run
    split at run
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨m, _, run⟩ := Library.bind_ok_inv run
      split at run
      · split at run
        case h_3 =>
          split at run
          · obtain ⟨⟨_, _⟩, mutable, run⟩ := Library.bind_ok_inv run
            obtain ⟨⟨_, _⟩, found, run⟩ := Library.bind_ok_inv run
            obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
            exact (UdpMetasReread.write law mutable found _).trans (ih _ _ _ run)
          · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
            exact ih _ _ _ run
        all_goals
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          exact ih _ _ _ run
      · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        exact ih _ _ _ run
    · obtain rfl := Library.ok_inj run
      exact .refl law _

end Metas

variable {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr}

theorem UdpRxGrown.refl (q : Queue U P) : UdpRxGrown mem q q :=
  fun _ met pay view => ⟨[], met, pay, by rwa [List.append_nil], fun _ _ => rfl⟩

/-- Checking a socket's sources keeps its binding and its receive queue, and ages its send queue. -/
theorem udpCheckSource_aged (storage : UdpStorageLaws mem) {row next : Socket U P} {s4 : U32} {s6 : U128}
    {addresses : Addr}
    (ran : Socket.check_source mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.AddressListInst
      row s4 s6 addresses = ok next) : UdpRowPolled mem row next ∧ next.bootstrap = row.bootstrap := by
  unfold Socket.check_source at ran
  obtain ⟨⟨address, _, _⟩, checks, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨q, tx, ran⟩ := Library.bind_ok_inv ran
  obtain rfl := Library.ok_inj ran
  have same_ : address = row.address := by
    cases h : row.address with
    | none =>
      rw [h] at checks
      obtain ⟨_, _, checks⟩ := Library.bind_ok_inv checks
      obtain ⟨_, _, checks⟩ := Library.bind_ok_inv checks
      exact (Prod.mk.inj (Library.ok_inj checks)).1.symm
    | some a =>
      rw [h] at checks
      obtain ⟨⟨_, _⟩, _, checks⟩ := Library.bind_ok_inv checks
      exact (Prod.mk.inj (Library.ok_inj checks)).1.symm
  unfold Queue.check_sources at tx
  obtain ⟨_, _, tx⟩ := Library.bind_ok_inv tx
  obtain ⟨metas, loop, tx⟩ := Library.bind_ok_inv tx
  obtain rfl := Library.ok_inj tx
  exact ⟨⟨⟨rfl, same_, rfl, .reread (.refl _) ⟨rfl, udpCheckSources_loop_reread storage.metas _ _ _ loop⟩⟩, .refl _⟩,
    rfl⟩

/-- Revoking a permission's datagrams ages the send queue. -/
theorem udpRevoke_aged (storage : UdpStorageLaws mem) {q next : Queue U P} {port : U16}
    (ran : Queue.revoke_unspecified mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst q port = ok next) : UdpTxAged mem q next := by
  unfold Queue.revoke_unspecified at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨metas, loop, ran⟩ := Library.bind_ok_inv ran
  obtain rfl := Library.ok_inj ran
  exact .reread (.refl _) ⟨rfl, udpRevoke_loop_reread storage.metas _ _ _ loop⟩

end StackGlue.Poll
