import FictionetLayerUdp.Groups.Udp_revoke_ended_loop
import UdpLayer.Lemmas.QueueRevoke
import UdpLayer.Lemmas.Rfc.SendQueue

/-! # `Udp::revoke_ended`, the one place proofs read it

`Udp::revoke_ended port` walks the rows `0 .. count - 1` and revokes each
socket's send queue on `port` (`Queue::revoke_unspecified`).
`revoke_ended_spec` states what it leaves: the count and every row past the
count as they were, and each row below the count its socket with its send
queue revoked (`RevokedRow`). This is the only file that unfolds
`Udp.revoke_ended` or `Udp.revoke_ended_loop`. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc

set_option autoImplicit false

namespace UdpEffect

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- Row `j` of `t'` is row `j` of `t` with its socket's send queue revoked
on `port`: both empty, or the same socket, its send queue the one
`revoke_unspecified` leaves. -/
inductive RevokedRow (port : U16) (t t' : R) (j : Usize) : Prop
  /-- No socket. -/
  | empty (before : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t j = ok none)
      (after : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t' j = ok none)
  /-- The socket, its send queue revoked. -/
  | socket {s : Socket M P} {q' : Queue M P}
      (before : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t j = ok (some s))
      (call : Queue.revoke_unspecified mem.coreconvertAsRefSelf_MetaSliceMetaInst
        mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        mem.coreconvertAsMutSelf_PayloadSliceU8Inst s.tx port = ok q')
      (after : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t' j = ok (some { s with tx := q' }))

/-- What `revoke_ended`'s loop leaves of the rows `t` from row `at'` on: the
count and the rows before `at'` or past `n` as they were, and every row from
`at'` below `n` revoked. -/
structure RevokeRowsOut (port : U16) (n at' : Usize) (t t' : R) : Prop where
  /-- The count is unchanged. -/
  count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count t' =
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.count t
  /-- The rows outside the walk are unchanged. -/
  outside : ∀ j : Usize, (j.val < at'.val ∨ n.val ≤ j.val) →
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t' j =
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t j
  /-- The rows walked are revoked. -/
  revoked : ∀ j : Usize, at'.val ≤ j.val → j.val < n.val → RevokedRow mem port t t' j

theorem revoke_ended_loop_spec
    (hlaw : RowsLaw mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (hnone : ∀ t i back, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut t i =
      ok (none, back) → back none = t)
    (port : U16) (n : Usize) :
    ∀ (k : Nat) (at' : Usize) (t : R), n.val - at'.val = k →
      (∀ j s, at'.val ≤ j.val → j.val < n.val →
        mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t j = ok (some s) →
        ∃ q', Queue.revoke_unspecified mem.coreconvertAsRefSelf_MetaSliceMetaInst
          mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
          mem.coreconvertAsMutSelf_PayloadSliceU8Inst s.tx port = ok q') →
      ∃ t', Udp.revoke_ended_loop mem t port n at' = ok t' ∧ RevokeRowsOut mem port n at' t t' := by
  intro k
  induction k with
  | zero =>
    intro at' t hk _
    refine ⟨t, ?_, { count := rfl, outside := fun _ _ => rfl, revoked := fun j hj hj' => by omega }⟩
    rw [Udp.revoke_ended_loop]
    have : ¬ at' < n := by scalar_tac
    simp [this]
  | succ k ih =>
    intro at' t hk hcan
    have hlt : at' < n := by scalar_tac
    obtain ⟨at1, hat1, hat1v⟩ := ok_of_spec (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
    have hat1' : at1.val = at'.val + 1 := by rw [hat1v]; rfl
    obtain ⟨o, back, hat⟩ := hlaw.agree t at'
    cases o with
    | none =>
      have hback := hnone t at' back hat.row_mut
      obtain ⟨t', hloop, hout⟩ := ih at1 t (by omega)
        (fun j s hj hj' hs => hcan j s (by omega) hj' hs)
      refine ⟨t', ?_, {
        count := hout.count, outside := fun j hj => hout.outside j (by omega),
        revoked := fun j hj hj' => ?_ }⟩
      · rw [Udp.revoke_ended_loop]
        simp [hlt, hat.row_mut, hback, hat1, hloop]
      · by_cases e : j.val = at'.val
        · have je : j = at' := UScalar.eq_of_val_eq e
          subst je
          exact .empty hat.row (by rw [hout.outside j (by omega)]; exact hat.row)
        · exact hout.revoked j (by omega) hj'
    | some s =>
      obtain ⟨q', hq'⟩ := hcan at' s (le_refl _) hlt hat.row
      have hw := hlaw.write t at' s back hat.row_mut { s with tx := q' }
      have hsame : ∀ j : Usize, j ≠ at' → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row
          (back (some { s with tx := q' })) j = mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t j :=
        fun j e => by rw [hw.rows j, ite_eq_right e]
      obtain ⟨t', hloop, hout⟩ := ih at1 (back (some { s with tx := q' })) (by omega)
        (fun j s' hj hj' hs => hcan j s' (by omega) hj'
          (by rw [← hsame j (fun e => by subst e; omega)]; exact hs))
      refine ⟨t', ?_, {
        count := (by rw [hout.count, hw.count]), outside := fun j hj => ?_,
        revoked := fun j hj hj' => ?_ }⟩
      · rw [Udp.revoke_ended_loop]
        simp [hlt, hat.row_mut, hq', hat1, hloop]
      · rw [hout.outside j (by omega), hsame j (fun e => by subst e; omega)]
      · by_cases e : j.val = at'.val
        · have je : j = at' := UScalar.eq_of_val_eq e
          subst je
          exact .socket hat.row hq' (by rw [hout.outside j (by omega), hw.rows j]; simp)
        · have hne : j ≠ at' := fun je => e (by rw [je])
          cases hout.revoked j (by omega) hj' with
          | empty before after => exact .empty (by rw [← hsame j hne]; exact before) after
          | socket before call after =>
            exact .socket (by rw [← hsame j hne]; exact before) call after

/-- `revoke_ended port` revokes the send queue of every socket below the
count on `port`, and changes nothing else. -/
theorem revoke_ended_spec
    (hlaw : RowsLaw mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (hnone : ∀ t i back, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut t i =
      ok (none, back) → back none = t)
    (self : Udp X M P R AD) (port : U16) (n : Usize)
    (hn : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count self.rows = ok n)
    (hcan : ∀ j s, j.val < n.val →
        mem.fictionet_corelayerRowsSelf_RowsSocketInst.row self.rows j = ok (some s) →
        ∃ q', Queue.revoke_unspecified mem.coreconvertAsRefSelf_MetaSliceMetaInst
          mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
          mem.coreconvertAsMutSelf_PayloadSliceU8Inst s.tx port = ok q') :
    ∃ t', Udp.revoke_ended mem self port = ok { self with rows := t' } ∧
      RevokeRowsOut mem port n 0#usize self.rows t' := by
  obtain ⟨t', hloop, hout⟩ := revoke_ended_loop_spec mem hlaw hnone port n (n.val - 0) 0#usize
    self.rows (by simp) (fun j s _ hj hs => hcan j s hj hs)
  refine ⟨t', ?_, hout⟩
  unfold Udp.revoke_ended
  simp [hn, hloop]

end UdpEffect
