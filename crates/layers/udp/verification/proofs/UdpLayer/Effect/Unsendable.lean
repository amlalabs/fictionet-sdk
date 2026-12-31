import FictionetLayerUdp
import UdpLayer.Effect.First
import UdpLayer.Effect.FirstCopy
import UdpLayer.Effect.Refuse
import Library

/-! # Effect of `Udp::unsendable`

What `unsendable` reads of the first datagram queued on the socket at `at`
(`Verdict`), and what it then does: drops a datagram whose source the host does
not hold (`Dropped`), checks the socket's sources again (`Rechecked`) and answers
`Nothing`, or reports the drop: the socket `at`, whose first datagram it was, the
datagram's destination, and `SourceNotLocal` (`answerOf`). With no
datagram queued it does nothing. The only proof that unfolds `Udp.unsendable`. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- What `unsendable` reads of `m`, the first datagram on the socket at `at`: whether its source is held. -/
inductive Verdict (s : Udp X M P R AD) (at_ : Usize) (m : Meta) : Bool → Prop
  /-- The datagram goes from the unspecified address, which no host holds. -/
  | unspecified (first : Udp.first_copy mem s at_ = ok (some m))
      (unspec : unspecified_source mem m s.bootstrap = ok true) : Verdict s at_ m false
  /-- The datagram goes from an address of the host; `held` is whether it has it. -/
  | specified {held : Bool} (first : Udp.first_copy mem s at_ = ok (some m))
      (unspec : unspecified_source mem m s.bootstrap = ok false) (lookup : Udp.held_source mem s m = ok held) :
      Verdict s at_ m held

/-- The layer after the datagram is dropped, or kept when its source is held. -/
inductive Dropped (s : Udp X M P R AD) (at_ : Usize) : Bool → Udp X M P R AD → Prop
  | kept : Dropped s at_ true s
  | dropped {s2 : Udp X M P R AD} (refuse : Udp.refuse mem s at_ = ok s2) : Dropped s at_ false s2

/-- The rows after the socket at `at` checks its sources again. -/
inductive Rechecked (s : Udp X M P R AD) (at_ : Usize) : R → Prop
  | none {back : Option (Socket M P) → R}
      (row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.rows at_ = ok (none, back)) :
      Rechecked s at_ (back none)
  | some {back : Option (Socket M P) → R} {sk sk' : Socket M P}
      (row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.rows at_ = ok (some sk, back))
      (check : Socket.check_source mem.coreconvertAsRefSelf_MetaSliceMetaInst
        mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.AddressListInst sk s.source4 s.source6
        s.addresses = ok sk') :
      Rechecked s at_ (back (some sk'))

/-- What `unsendable` answers of the datagram `m`, first on the socket `at_`,
once the socket's sources are checked again: nothing when its source is held,
else that it was dropped for its source, with its destination. -/
def answerOf (at_ : Usize) (m : Meta) (held : Bool) :
    fictionet_core.layer.Pulled (fictionet_interface_datagrams_with_ports.FromUdp Usize (Slice U8)
      fictionet_interface_datagrams.IcmpMessage) :=
  if held then .Nothing else .Up (.Unsent at_ .SourceNotLocal m.remote)

/-- The runs of `unsendable`. -/
inductive UnsendableRun (s : Udp X M P R AD) (at_ : Usize) :
    fictionet_core.layer.Pulled (fictionet_interface_datagrams_with_ports.FromUdp Usize (Slice U8)
      fictionet_interface_datagrams.IcmpMessage) → Udp X M P R AD → Prop
  /-- No datagram is queued there. -/
  | empty (first : Udp.first_copy mem s at_ = ok none) : UnsendableRun s at_ .Nothing s
  /-- The datagram is dropped unless its source is held, and the socket's sources
  are checked again. -/
  | checked {m : Meta} {held : Bool} {s2 : Udp X M P R AD} {t : R} (verdict : Verdict mem s at_ m held)
      (drop : Dropped mem s at_ held s2) (recheck : Rechecked mem s2 at_ t) :
      UnsendableRun s at_ (answerOf at_ m held) { s2 with rows := t }

/-- A run gives `unsendable`'s answer. -/
theorem unsendable_of_run {s s' : Udp X M P R AD} {at_ : Usize}
    {r : fictionet_core.layer.Pulled (fictionet_interface_datagrams_with_ports.FromUdp Usize (Slice U8)
      fictionet_interface_datagrams.IcmpMessage)}
    (h : UnsendableRun mem s at_ r s') : Udp.unsendable mem s at_ = ok (r, s') := by
  unfold Udp.unsendable
  cases h with
  | empty first => simp [first]
  | checked verdict drop recheck =>
    cases verdict <;> cases drop <;> cases recheck <;> simp [*, answerOf]

/-- `unsendable`'s answer is one of its runs. -/
theorem unsendable_to_run {s s' : Udp X M P R AD} {at_ : Usize}
    {r : fictionet_core.layer.Pulled (fictionet_interface_datagrams_with_ports.FromUdp Usize (Slice U8)
      fictionet_interface_datagrams.IcmpMessage)}
    (h : Udp.unsendable mem s at_ = ok (r, s')) : UnsendableRun mem s at_ r s' := by
  unfold Udp.unsendable at h
  obtain ⟨o, first, h⟩ := Library.bind_ok_inv h
  cases o with
  | none => obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h; exact .empty first
  | some m =>
    obtain ⟨b, unspec, h⟩ := Library.bind_ok_inv h
    obtain ⟨held, lookup, h⟩ := Library.bind_ok_inv h
    have verdict : Verdict mem s at_ m held := by
      cases b with
      | false => exact .specified first unspec lookup
      | true => obtain rfl := Library.ok_inj lookup; exact .unspecified first unspec
    obtain ⟨s2, dropped, h⟩ := Library.bind_ok_inv h
    have drop : Dropped mem s at_ held s2 := by
      cases held with
      | false => exact .dropped dropped
      | true => obtain rfl := Library.ok_inj dropped; exact .kept
    obtain ⟨⟨o1, back⟩, row, h⟩ := Library.bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    obtain ⟨t, checked, h⟩ := Library.bind_ok_inv h
    have recheck : Rechecked mem s2 at_ t := by
      cases o1 with
      | none => obtain rfl := Library.ok_inj checked; exact .none row
      | some sk =>
        obtain ⟨sk', check, checked⟩ := Library.bind_ok_inv checked
        obtain rfl := Library.ok_inj checked
        exact .some row check
    cases held <;> obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h <;> exact .checked verdict drop recheck

end UdpLayerSim
