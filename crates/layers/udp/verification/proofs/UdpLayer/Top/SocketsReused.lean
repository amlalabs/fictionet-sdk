import UdpLayer.Top.RefitRowStands

/-! # The sockets of `rfc/udp` when rows got other queues -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerTop

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD} {t t' : R} {sockets : Udp.Host.Sockets} {n : Usize}

local notation "rowOf" => mem.fictionet_corelayerRowsSelf_RowsSocketInst.row

/-- The entries that a property gives, one for each place, in a list. -/
private theorem list_of {α : Type} {n : Nat} {P : Nat → α → Prop} (each : ∀ i < n, ∃ a, P i a) :
    ∃ list : List α, list.length = n ∧ ∀ i a, list[i]? = some a → P i a := by
  refine ⟨List.ofFn fun i : Fin n => (each i i.2).choose, List.length_ofFn, fun i a at_ => ?_⟩
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp at_
  rw [List.getElem_ofFn]
  exact (each i (by simpa using inside)).choose_spec

/-- Each of `n` rows is one that was there, bound as it was on queues of the sizes they had, or it got other queues: a row
that was bound to nothing, or a new one. The socket at its place stays, or it is bound to nothing and so is the one that was there. -/
theorem SocketsAre.reused (are : SocketsAre mem t sockets) (each : ∀ i : Usize, i.val < n.val → ∃ next,
      rowOf t' i = ok (some next) ∧ ((∃ old, rowOf t i = ok (some old) ∧ SameMemory mem old next ∧
          next.port = old.port ∧ portOfSock next = portOfSock old) ∨
        ∃ sizes old, SizesFit sizes ∧ RowRefit mem sizes old next ∧ (rowOf t i = ok (some old) ∨ rowOf t i = ok none)))
    (past : ∀ {i : Usize} {next}, rowOf t' i = ok (some next) → i.val < n.val) :
    ∃ new : Udp.Host.Sockets, SocketsAre mem t' new ∧ new.length = n.val ∧
      ∀ (i : Nat) (entry : Udp.Host.SocketMemory), new[i]? = some entry → sockets[i]? = some entry ∨
      entry.port = none ∧ Udp.Host.HoldsLeast entry.toQueueSize ∧ ∀ old : Udp.Host.SocketMemory, sockets[i]? = some old → old.port = none := by
  obtain ⟨new, length, is⟩ := list_of (n := n.val) (P := fun i entry => ∃ at_ : Usize, at_.val = i ∧
      (∃ next, rowOf t' at_ = ok (some next) ∧ SocketIs mem.coreconvertAsRefSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst next entry) ∧
      (sockets[i]? = some entry ∨
        entry.port = none ∧ Udp.Host.HoldsLeast entry.toQueueSize ∧ ∀ old, sockets[i]? = some old → old.port = none)) <| by
    intro i inside
    obtain ⟨at_, rfl⟩ : ∃ at_ : Usize, at_.val = i := ⟨Usize.ofNatCore i (by scalar_tac), by simp⟩
    obtain ⟨next, now, ⟨old, was, sizes, port, bound⟩ | ⟨sizes, old, size, refit, was⟩⟩ := each at_ inside
    · obtain ⟨entry, there, is⟩ := are.socket was
      exact ⟨entry, at_, rfl, ⟨next, now, is.same_ sizes port bound⟩, .inl there⟩
    · have is := refit.socketIs size
      refine ⟨_, at_, rfl, ⟨next, now, is⟩, .inr ⟨rfl, is.least, fun held there => ?_⟩⟩
      rcases was with was | none_
      · obtain ⟨_, again, is⟩ := are.socket was
        cases there.symm.trans again
        exact is.port.trans (ite_eq_left refit.port)
      · cases there.symm.trans (are.none none_)
  refine ⟨new, ⟨fun {i s} read => ?_, fun {i} none_ => List.getElem?_eq_none ?_⟩, length,
    fun i entry there => (is i entry there).choose_spec.2.2⟩
  · obtain ⟨entry, there⟩ : ∃ entry, new[i.val]? = some entry := ⟨_, List.getElem?_eq_getElem (length ▸ past read)⟩
    obtain ⟨at_, here, ⟨_, now, holds⟩, -⟩ := is _ _ there
    cases UScalar.eq_of_val_eq here
    cases Library.ok_inj (now.symm.trans read)
    exact ⟨entry, there, holds⟩
  · by_contra inside
    obtain ⟨_, now, -⟩ := each i (by omega)
    cases Library.ok_inj (none_.symm.trans now)

end UdpLayerSim
