import StackProofs.Top.Glue.PollUdpRetainedSourceHead
import UdpLayer.Top.UnsendableDropped

/-! # What a native source check and a native pull do to one UDP row

Read back from the native run, for any row and any queue contents:
- `Udp::check_sources` checks every row again (`Socket::check_source`);
- `Udp::unsendable` on a row's head checks that row again after dropping the head
  when its source is not held. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section ExplicitRow

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

abbrev socketCheckSource (mem : memory.Memory UM U P Rows Addr) :=
  Socket.check_source mem.coreconvertAsRefSelf_MetaSliceMetaInst
    mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
    mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.AddressListInst

private theorem check_sources_loop_row {mem : memory.Memory UM U P Rows Addr}
    (law : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {s4 : U32} {s6 : U128} {ad : Addr} {n slot : Usize} {out : Rows} :
    ∀ (k : Nat) (t : Rows) (i : Usize) (sock : Socket U P), n.val - i.val = k →
      Udp.check_sources_loop mem t s4 s6 ad n i = ok out →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t slot = ok (some sock) →
      (slot.val < i.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row out slot = ok (some sock)) ∧
      (i.val ≤ slot.val → slot.val < n.val → ∃ sock', socketCheckSource mem sock s4 s6 ad = ok sock' ∧
        mem.fictionet_corelayerRowsSelf_RowsSocketInst.row out slot = ok (some sock')) := by
  intro k
  induction k with
  | zero =>
    intro t i sock hk run hRow
    have stop : ¬ i < n := by scalar_tac
    rw [Udp.check_sources_loop, ite_eq_right stop] at run
    obtain rfl := Library.ok_inj run
    exact ⟨fun _ => hRow, fun h1 h2 => absurd h2 (by scalar_tac)⟩
  | succ k ih =>
    intro t i sock hk run hRow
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
    cases o with
    | none =>
      obtain rfl := Library.ok_inj hWrite
      rw [law.2.2.2 t i back hMut] at hTail
      have hNe : slot ≠ i := by
        rintro rfl; rw [hRead] at hRow; cases Library.ok_inj hRow
      have hNeVal : slot.val ≠ i.val := fun h => hNe (UScalar.eq_of_val_eq h)
      obtain ⟨h1, h2⟩ := ih t i1 sock (by omega) hTail hRow
      exact ⟨fun h => h1 (by omega), fun h => h2 (by omega)⟩
    | some old =>
      obtain ⟨new, hCheck, hWrite⟩ := Library.bind_ok_inv hWrite
      obtain rfl := Library.ok_inj hWrite
      have hAfter := (law.2.1 t i old back hMut new).2 slot
      by_cases hSame : slot = i
      · have hOld : old = sock :=
          Option.some.inj (Library.ok_inj (hRead.symm.trans (hSame ▸ hRow)))
        rw [hOld] at hCheck
        rw [ite_eq_left hSame] at hAfter
        obtain ⟨h1, _⟩ := ih _ i1 new (by omega) hTail hAfter
        exact ⟨fun h => absurd h (by rw [hSame]; exact Nat.lt_irrefl _), fun _ _ => ⟨new, hCheck, h1 (by rw [hSame]; omega)⟩⟩
      · have hNeVal : slot.val ≠ i.val := fun h => hSame (UScalar.eq_of_val_eq h)
        rw [ite_eq_right hSame] at hAfter
        obtain ⟨h1, h2⟩ := ih _ i1 sock (by omega) hTail (hAfter.trans hRow)
        exact ⟨fun h => h1 (by omega), fun h => h2 (by omega)⟩

/-- `Udp::check_sources` checks every socket's sources against the IPv4 source
it first chooses. -/
theorem udpCheckSources_row {mem : memory.Memory UM U P Rows Addr}
    (law : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {s s' : UdpState} {a : UdpEffect.AddressLists}
    (reads : UdpEffect.ReadsAs mem.AddressListInst s.addresses a)
    (run : Udp.check_sources mem s = ok s') {slot : Usize} {sock : Socket U P}
    (hRow : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows slot = ok (some sock)) :
    s' = { s with rows := s'.rows, source4 := UdpEffect.source4Of s.source4 a } ∧
    ∃ sock', socketCheckSource mem sock (UdpEffect.source4Of s.source4 a) s.source6 s.addresses =
        ok sock' ∧
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s'.rows slot = ok (some sock') := by
  unfold Udp.check_sources at run
  rw [UdpEffect.source4_of_eq reads, bind_ok] at run
  obtain ⟨n, hCount, run⟩ := Library.bind_ok_inv run
  obtain ⟨out, hLoop, run⟩ := Library.bind_ok_inv run
  obtain rfl := Library.ok_inj run
  have hLt : slot.val < n.val := by
    by_contra h
    have hNone := law.2.2.1 s.rows n slot hCount (by omega)
    rw [hRow] at hNone; cases Library.ok_inj hNone
  exact ⟨rfl, (check_sources_loop_row law _ s.rows 0#usize sock rfl hLoop hRow).2 (by simp) hLt⟩

end ExplicitRow

end StackGlue.Poll
