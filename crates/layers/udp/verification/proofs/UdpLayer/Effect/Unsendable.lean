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
datagram's destination, and `SourceNotLocal` or `DoesNotFit` (`answerOf`). With no
datagram queued it does nothing. The only proof that unfolds `Udp.unsendable`. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- Whether the datagram's two addresses are of one family. -/
def oneFamily (m : Meta) : Bool :=
  match m.local, m.remote with
  | .V4 _, .V4 _ | .V6 _, .V6 _ => true
  | _, _ => false

theorem same_family_eq (m : Meta) : same_family m.local m.remote = ok (oneFamily m) := by
  unfold oneFamily same_family
  rcases m.local with a | a <;> rcases m.remote with b | b <;> rfl

/-- What `unsendable` reads of `m`, the first datagram on the socket at `at`:
whether its source is held, and whether it fits, so that its source is what
keeps it (`notLocal`). -/
inductive Verdict (s : Udp X M P R AD) (at_ : Usize) (m : Meta) : Bool → Bool → Prop
  /-- The datagram goes from the unspecified address; `fits` is whether it fits. -/
  | unspecified {fits : Bool}
      (first : Udp.first_copy mem s at_ = ok (some m))
      (unspec : unspecified_source mem m s.bootstrap = ok true)
      (fit : fits_family m.remote m.len s.size4_max s.size6_max = ok fits) :
      Verdict s at_ m false fits
  /-- The datagram goes from an address of the host; `held` is whether it has it. -/
  | specified {held fits : Bool}
      (first : Udp.first_copy mem s at_ = ok (some m))
      (unspec : unspecified_source mem m s.bootstrap = ok false)
      (hheld : Udp.held_source mem s m = ok held)
      (fit : fits_family m.remote m.len s.size4_max s.size6_max = ok fits) :
      Verdict s at_ m held (fits && oneFamily m)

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
else that it was dropped, with why and its destination. -/
def answerOf (at_ : Usize) (m : Meta) (held notLocal : Bool) :
    fictionet_core.layer.Pulled (fictionet_interface_datagrams_with_ports.FromUdp Usize (Slice U8)
      fictionet_interface_datagrams.IcmpMessage) :=
  if held then .Nothing
  else .Up (.Unsent at_ (if notLocal then .SourceNotLocal else .DoesNotFit) m.remote)

/-- The runs of `unsendable`. -/
inductive UnsendableRun (s : Udp X M P R AD) (at_ : Usize) :
    fictionet_core.layer.Pulled (fictionet_interface_datagrams_with_ports.FromUdp Usize (Slice U8)
      fictionet_interface_datagrams.IcmpMessage) → Udp X M P R AD → Prop
  /-- No datagram is queued there. -/
  | empty (first : Udp.first_copy mem s at_ = ok none) : UnsendableRun s at_ .Nothing s
  /-- The datagram is dropped unless its source is held, and the socket's sources
  are checked again. -/
  | checked {m : Meta} {held notLocal : Bool} {s2 : Udp X M P R AD} {t : R}
      (verdict : Verdict mem s at_ m held notLocal)
      (drop : Dropped mem s at_ held s2)
      (recheck : Rechecked mem s2 at_ t) :
      UnsendableRun s at_ (answerOf at_ m held notLocal) { s2 with rows := t }

/-- A run gives `unsendable`'s answer. -/
theorem unsendable_of_run {s s' : Udp X M P R AD} {at_ : Usize}
    {r : fictionet_core.layer.Pulled (fictionet_interface_datagrams_with_ports.FromUdp Usize (Slice U8)
      fictionet_interface_datagrams.IcmpMessage)}
    (h : UnsendableRun mem s at_ r s') : Udp.unsendable mem s at_ = ok (r, s') := by
  cases h with
  | empty first => unfold Udp.unsendable; simp [first]
  | @checked m _ notLocal _ _ verdict drop recheck =>
    unfold Udp.unsendable
    cases verdict with
    | unspecified first unspec fit =>
      cases drop
      cases recheck <;> cases notLocal <;> simp [*, answerOf]
    | specified first unspec hheld fit =>
      rename_i fits
      cases drop <;> cases recheck <;> cases fits <;> cases family : oneFamily m <;>
        simp [*, same_family_eq, answerOf]

/-- `unsendable`'s answer is one of its runs. -/
theorem unsendable_to_run {s s' : Udp X M P R AD} {at_ : Usize}
    {r : fictionet_core.layer.Pulled (fictionet_interface_datagrams_with_ports.FromUdp Usize (Slice U8)
      fictionet_interface_datagrams.IcmpMessage)}
    (h : Udp.unsendable mem s at_ = ok (r, s')) : UnsendableRun mem s at_ r s' := by
  unfold Udp.unsendable at h
  obtain ⟨o, hf, h⟩ := Library.bind_ok_inv h
  rcases o with _ | m
  · simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .empty hf
  obtain ⟨fits, hfit, h⟩ := Library.bind_ok_inv h
  obtain ⟨b, hu, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨held, notLocal⟩, hread, h⟩ := Library.bind_ok_inv h
  have hv : Verdict mem s at_ m held notLocal := by
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, same_family_eq, Std.bind_ok] at hread
      obtain ⟨held', hh, hread⟩ := Library.bind_ok_inv hread
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hread
      exact .specified hf hu hh hfit
    · simp only [↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at hread
      obtain ⟨rfl, rfl⟩ := hread
      exact .unspecified hf hu hfit
  simp only [Std.uncurry_apply_pair] at h
  obtain ⟨s2, hs2, h⟩ := Library.bind_ok_inv h
  have hdrop : Dropped mem s at_ held s2 := by
    cases held
    · simp only [Bool.false_eq_true, ↓reduceIte] at hs2
      exact .dropped hs2
    · simp only [↓reduceIte, Result.ok.injEq] at hs2
      subst hs2
      exact .kept
  obtain ⟨⟨o1, back⟩, hrm, h⟩ := Library.bind_ok_inv h
  simp at h
  obtain ⟨t, ht, h⟩ := Library.bind_ok_inv h
  have hre : Rechecked mem s2 at_ t := by
    rcases o1 with _ | sk
    · simp only [Result.ok.injEq] at ht
      subst ht
      exact .none hrm
    · obtain ⟨sk', hck, ht⟩ := Library.bind_ok_inv ht
      simp only [Result.ok.injEq] at ht
      subst ht
      exact .some hrm hck
  obtain ⟨rfl, rfl⟩ : r = answerOf at_ m held notLocal ∧ s' = { s2 with rows := t } := by
    cases held <;> cases notLocal <;>
      simp only [answerOf, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at h ⊢ <;>
      exact ⟨h.1.symm, h.2.symm⟩
  exact .checked hv hdrop hre

end UdpLayerSim
