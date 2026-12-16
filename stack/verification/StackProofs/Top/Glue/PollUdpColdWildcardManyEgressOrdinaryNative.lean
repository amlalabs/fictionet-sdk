import StackProofs.Top.Glue.PollUdpColdWildcardPullQuietSelect
import StackProofs.Top.Glue.PollUdpRetainedBundlePrepare
import StackProofs.Top.Glue.PollUdpRetainedSourceHead
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressNative

/-! # What a successful native `Udp.prepare` did

Read back from the native run. No table relation is used: the queue of every row
only has to be readable. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section UdpPrepareNative

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsOn (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- What native `prepare` at `now` on `s` did when it answered `header`: `s1` is
the state the sender selection left, and `s'.chosen` the row it chose. `ready` is
the native state `emit` and `unsent` start from. -/
structure UdpPreparedHead (mem : memory.Memory UM U P Rows Addr) (n : Usize)
    (s s1 s' : UdpState) (now : U64)
    (header : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)) : Prop where
  noError : s.send_error = none
  select : UdpSelectRun mem n s now s1 (some s'.chosen)
  state : s' = { s1 with chosen := s'.chosen }
  small : header.len.val ≤ Udp.maxLength
  ready : RetainedReady mem s' n header

theorem udp_prepare_head_of_run {mem : memory.Memory UM U P Rows Addr}
    (laws : RowsOk (uRowsOn mem)) {n : Usize} {s s' : UdpState} {now : U64} {boot : Bootstrap}
    {header : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (count : (uRowsOn mem).count s.rows = ok n) (mode : mem.BOOTSTRAP = ok boot)
    (bootstrap : s.bootstrap.mode = boot)
    (queues : ∀ i sock, i.val < n.val → (uRowsOn mem).row s.rows i = ok (some sock) →
      ∃ es met, ∃ pay : Slice U8, View mem.coreconvertAsRefSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay)
    (run : udpPrepare mem s now = ok (some header, s')) :
    ∃ s1, UdpPreparedHead mem n s s1 s' now header := by
  obtain ⟨s1, r, sel⟩ := udp_select_run laws count now
  have noError : s.send_error = none := by
    cases hErr : s.send_error with
    | none => rfl
    | some _ =>
      simp [Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare, hErr] at run
  obtain ⟨i, rfl, state⟩ := prepare_chose noError sel run
  obtain ⟨lt, sock, hRow, hLen⟩ := sel.chosen i rfl
  obtain ⟨es, met, pay, view⟩ : ∃ es met, ∃ pay : Slice U8,
      View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        sock.tx es met pay := by
    obtain ⟨o, _, acc⟩ := laws.law.agree s.rows i
    cases o with
    | none => rw [(sel.rows i lt).1 acc.row] at hRow; cases Library.ok_inj hRow
    | some s0 =>
      obtain ⟨d, hd⟩ := (sel.rows i lt).2 s0 acc.row
      obtain rfl := Option.some.inj (Library.ok_inj (hd.symm.trans hRow))
      exact queues i s0 lt acc.row
  cases es with
  | nil => exact (hLen (UScalar.eq_of_val_eq (by simpa using view.len))).elim
  | cons m rest =>
  have frame := sel.frame
  unfold UdpPullFrame at frame
  have noError1 : s1.send_error = none := by rw [frame]; exact noError
  have bootstrap1 : s1.bootstrap.mode = boot := by rw [frame]; exact bootstrap
  have first : Udp.first mem s1 i = ok (some m) :=
    (first_effect mem _ _ _).mpr (.socket hRow (front_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst (es := rest) view))
  have unspecified : unspecified_source mem m s1.bootstrap = ok (unspecOf m.entry && acquiringOf boot) := by
    rw [← UdpLayerMemory.with_boot mem mode]; exact unspecified_source_spec mem boot m _ bootstrap1
  have readable : ∀ j, ∃ o, (uRowsOn mem).row s1.rows j = ok o := fun j =>
    let ⟨o, _, acc⟩ := laws.law.agree s1.rows j; ⟨o, acc.row⟩
  have sameHead : ∀ {sock2 : Socket U P} {met2 : Slice Meta} {pay2 : Slice U8} {m2 : Meta} {rest2 : List Meta},
      (uRowsOn mem).row s1.rows i = ok (some sock2) →
      View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        sock2.tx (m2 :: rest2) met2 pay2 → m2 = m := by
    intro sock2 met2 pay2 m2 rest2 h2 v2
    obtain rfl := Option.some.inj (Library.ok_inj (h2.symm.trans hRow))
    exact (List.cons.inj (view_det v2 view).1).1
  have fitsLen : ∀ {len : Usize}, fits_family m.remote m.len s1.size4_max s1.size6_max = ok true →
      HEADER + m.len = ok len → len.val ≤ Udp.maxLength := by
    intro len hFits hAdd
    obtain ⟨b, hb, small⟩ := fits_family_ok m.remote m.len s1.size4_max s1.size6_max
    have := small (Library.ok_inj (hb.symm.trans hFits))
    have add := UScalar.add_equiv HEADER m.len
    rw [hAdd] at add
    have := add.2.1
    rw [UdpLayerSend.header_val] at this
    omega
  have hSelect := sel.run
  unfold udpPrepare Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare at run
  simp only [noError] at run
  rw [hSelect] at run
  simp only [bind_ok, Std.uncurry_apply_pair, first, unspecified] at run
  subst state
  refine ⟨s1, ?_⟩
  cases hU : (unspecOf m.entry && acquiringOf boot) with
  | true =>
    obtain ⟨b, hSendable, hIff⟩ : ∃ b, Udp.sendable_unspecified mem s1 m = ok b ∧
        (b = true ↔ (bootOf m.entry && acquiringOf boot) = true ∧ BootsNow (uRowsOn mem) s1.rows n m ∧
          fits_family m.remote m.len s1.size4_max s1.size6_max = ok true) := by
      rw [← UdpLayerMemory.with_boot mem mode]
      exact sendable_unspecified_spec mem boot s1 bootstrap1 m n sel.count readable
    simp only [hU, ↓reduceIte, Udp.prepare_unspecified, hSendable, bind_ok] at run
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at run
      cases (Prod.mk.inj (Library.ok_inj run)).1
    | true =>
      obtain ⟨hBoot, hNow, hFits⟩ := hIff.mp rfl
      simp only [↓reduceIte] at run
      obtain ⟨len, hAdd, run⟩ := Library.bind_ok_inv run
      obtain ⟨request, hRequest, run⟩ := Library.bind_ok_inv run
      obtain rfl := Option.some.inj (Prod.mk.inj (Library.ok_inj run)).1
      obtain ⟨isBoot, acquiring⟩ := (Bool.and_eq_true _ _).mp hBoot
      have isAcquiring : boot = .Acquiring := by cases boot <;> simp [acquiringOf] at acquiring ⊢
      refine ⟨noError, sel, rfl, fitsLen hFits hAdd, ⟨noError1, i, sock, met, pay, m, rest, m.local, true,
        rfl, lt, hRow, view, hFits, hAdd, hRequest, rfl, Or.inr ⟨rfl, rfl, isBoot, isAcquiring ▸ mode, hNow⟩⟩, ?_⟩
      intro at2 sock2 met2 pay2 m2 rest2 hAt h2 v2 notBoot
      subst hAt
      rw [sameHead h2 v2] at notBoot
      rw [show ({ s1 with chosen := i } : UdpState).bootstrap.mode = boot from bootstrap1, hU] at notBoot
      cases notBoot
  | false =>
    obtain ⟨b, hSendable, hIff⟩ := sendable_spec mem s1 m
    simp only [hU, Bool.false_eq_true, ↓reduceIte, hSendable, bind_ok] at run
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at run
      cases (Prod.mk.inj (Library.ok_inj run)).1
    | true =>
      obtain ⟨_, hFits⟩ := hIff.mp rfl
      simp only [↓reduceIte] at run
      obtain ⟨source, hSource, run⟩ := Library.bind_ok_inv run
      obtain ⟨len, hAdd, run⟩ := Library.bind_ok_inv run
      obtain ⟨request, hRequest, run⟩ := Library.bind_ok_inv run
      obtain rfl := Option.some.inj (Prod.mk.inj (Library.ok_inj run)).1
      refine ⟨noError, sel, rfl, fitsLen hFits hAdd, ⟨noError1, i, sock, met, pay, m, rest, source, false,
        rfl, lt, hRow, view, hFits, hAdd, hRequest, rfl, Or.inl ⟨rfl, fun b0 hb0 => ?_, hSource⟩⟩, ?_⟩
      · rw [← Library.ok_inj (mode.symm.trans hb0)]; exact hU
      · intro at2 sock2 met2 pay2 m2 rest2 hAt h2 v2 _
        subst hAt
        rw [sameHead h2 v2]; exact hSendable

end UdpPrepareNative

#print axioms udp_prepare_head_of_run

end StackGlue.Poll
