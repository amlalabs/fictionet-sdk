import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressFront
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressDeferred
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressNoSendWait

/-! # Every native UDP egress call returns

`prepare` from any reached table, and then `emit`, `unsent`, `deferred`, and
`waiting_for_v6` with `deferred`, from the state a `prepare` that answered left. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section Returns

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

private theorem datagram_length (len : Usize) :
    ∃ i, fictionet_interface_datagrams.length len = ok i := by
  unfold fictionet_interface_datagrams.length
  simp only [lift, Std.bind_ok]
  split <;> exact ⟨_, rfl⟩

private theorem send_of_returns (src dst : addresses.Address) (e : Entry) (len : Usize) (init : Bool) :
    ∃ rq, send_of src dst e len init = ok rq := by
  obtain ⟨i, length⟩ := datagram_length len
  unfold send_of
  cases e <;> simp only [length, Std.bind_ok] <;> exact ⟨_, rfl⟩

private theorem header_add {len : Usize} (small : len.val + 8 ≤ Udp.maxLength) :
    ∃ i, HEADER + len = ok i := by
  obtain ⟨i, add, _⟩ := Library.ok_of_spec (Usize.add_spec (x := HEADER) (y := len) (by
    simp only [Udp.maxLength] at small; simp only [HEADER]; scalar_tac))
  exact ⟨i, add⟩

theorem PublicSourceBody.prepare_returns {mem : memory.Memory UM U P Rows Addr}
    (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c : Cfg} {s : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {lookups : ColdWildcardLookups}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (b : PublicSourceBody mem c s q ups n tagged entries lookups refusal) (now : U64) :
    ∃ o s', udpPrepare mem s now = ok (o, s') := by
  unfold udpPrepare Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
  cases owed : s.send_error with
  | some _ => exact ⟨_, _, rfl⟩
  | none =>
    obtain ⟨s1, r, select⟩ := udp_select_run laws b.count now
    simp only []
    rw [select.run]
    simp only [Std.bind_ok, Std.uncurry_apply_pair]
    cases r with
    | none => exact ⟨_, _, rfl⟩
    | some i =>
      have frame := select.frame
      unfold UdpPullFrame at frame
      have mode1 : s1.bootstrap.mode = c.boot := by rw [frame]; exact b.bootstrapMode
      obtain ⟨inside, sock, read, live⟩ := select.chosen i rfl
      obtain ⟨m, first⟩ : ∃ m, Udp.first mem s1 i = ok (some m) := by
        obtain ⟨o, _, access⟩ := laws.law.agree s.rows i
        cases o with
        | none => cases Library.ok_inj (((select.rows i inside).1 access.row).symm.trans read)
        | some old =>
          obtain ⟨d, again⟩ := (select.rows i inside).2 old access.row
          obtain rfl := Option.some.inj (Library.ok_inj (again.symm.trans read))
          obtain ⟨es, met, pay, tx⟩ := (b.fifo i old inside access.row).tx
          cases es with
          | nil => exact (live (UScalar.eq_of_val_eq (by simpa using tx.view.len))).elim
          | cons m rest =>
            exact ⟨m, (first_effect mem _ _ _).mpr (.socket read (front_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
              mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
              mem.coreconvertAsMutSelf_PayloadSliceU8Inst tx.view))⟩
      have unspecified : unspecified_source mem m s1.bootstrap = ok (unspecOf m.entry && acquiringOf c.boot) := by
        rw [← UdpLayerMemory.with_boot mem b.boot.mode]; exact unspecified_source_spec mem c.boot m _ mode1
      simp only [first, Std.bind_ok, unspecified]
      obtain ⟨fits, size, small⟩ := fits_family_ok m.remote m.len s1.size4_max s1.size6_max
      cases unspecOf m.entry && acquiringOf c.boot with
      | true =>
        obtain ⟨may, check, may_iff⟩ : ∃ b', Udp.sendable_unspecified mem s1 m = ok b' ∧
            (b' = true → fits_family m.remote m.len s1.size4_max s1.size6_max = ok true) := by
          rw [← UdpLayerMemory.with_boot mem b.boot.mode]
          obtain ⟨b', run, iff_⟩ := sendable_unspecified_spec mem c.boot s1 mode1 m n select.count fun j =>
            let ⟨o, _, access⟩ := laws.law.agree s1.rows j; ⟨o, access.row⟩
          exact ⟨b', run, fun yes => (iff_.mp yes).2.2⟩
        simp only [↓reduceIte, Udp.prepare_unspecified, check, Std.bind_ok]
        cases may with
        | false => exact ⟨_, _, rfl⟩
        | true =>
          obtain rfl := Library.ok_inj (size.symm.trans (may_iff rfl))
          obtain ⟨total, add⟩ := header_add (small rfl)
          obtain ⟨request, made⟩ := send_of_returns m.local m.remote m.entry total true
          simp only [↓reduceIte, add, Std.bind_ok, made]
          exact ⟨_, _, rfl⟩
      | false =>
        obtain ⟨may, check, may_iff⟩ := sendable_spec mem s1 m
        simp only [Bool.false_eq_true, ↓reduceIte, check, Std.bind_ok]
        cases may with
        | false => exact ⟨_, _, rfl⟩
        | true =>
          obtain rfl := Library.ok_inj (size.symm.trans (may_iff.mp rfl).2)
          obtain ⟨total, add⟩ := header_add (small rfl)
          obtain ⟨source, resolves⟩ := resolved_spec m.local s1.source4 s1.source6
          obtain ⟨request, made⟩ := send_of_returns source m.remote m.entry total false
          simp only [↓reduceIte, resolves, add, Std.bind_ok, made]
          exact ⟨_, _, rfl⟩

theorem udp_unsent_returns {mem : memory.Memory UM U P Rows Addr}
    (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {n : Usize} {s : UdpState}
    {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)} (ready : RetainedReady mem s n unit)
    (now : U64) (why : fictionet_interface_datagrams.SendRefusal) : ∃ s', udpUnsent mem s now why = ok s' := by
  obtain ⟨_, _, sock, met, pay, m, rest, _, _, rfl, inside, read, view, _⟩ := ready.ready
  obtain ⟨_, back, access⟩ := laws.law.agree s.rows s.chosen
  obtain rfl := Library.ok_inj (access.row.symm.trans read)
  obtain ⟨tx', pop, _⟩ := pop_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
    mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
    mem.coreconvertAsMutSelf_PayloadSliceU8Inst view
  have refuse := refuse_spec mem { s with chosen := core.num.Usize.MAX } s.chosen sock back access.row_mut tx' pop
  obtain ⟨next, add, _⟩ := Library.ok_of_spec
    (Usize.add_spec (x := s.chosen) (y := 1#usize) (by have := n.hBounds; scalar_tac))
  unfold udpUnsent Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent
  simp only [refuse, Std.bind_ok, add]
  exact ⟨_, rfl⟩

end Returns

end StackGlue.Poll
