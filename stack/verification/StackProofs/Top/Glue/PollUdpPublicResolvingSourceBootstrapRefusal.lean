import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapRowCheck
import StackProofs.Top.Glue.PollUdpColdWildcardManySizePop
import UdpLayer.Top.UnsendableDropped
import FictionetLayerUdp.Groups.Udp_unsendable

/-! # The refusal of a datagram queued from 0.0.0.0

When such a head may not go, `pull` takes it off its row and reports it. It is
`SourceNotLocal` when the datagram fits, for an ended and a revoked permission and for
a remote other than 255.255.255.255 alike, and `DoesNotFit` when it does not. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec UdpEffect

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}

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
    report = .Up (.Unsent t.occ.slot (if fits then .SourceNotLocal else .DoesNotFit) (.V4 t.occ.remote)) ∧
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
  have first : Udp.first_copy mem u t.occ.slot = ok (some m) :=
    (first_copy_ok mem _ _ _).mpr ((first_effect mem _ _ _).mpr (.socket read
      (front_view mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst view)))
  obtain ⟨rfl, mid, rows', refuse, recheck, rfl⟩ :=
    udp_unsendable_dropped (.unspecified first unspecified fits_) ran
  obtain ⟨tx', taken⟩ := refuse_takes_head (udpRowsOkOfLawful laws) read view refuse
  have fields := taken.frame
  obtain ⟨o, back, read', mutable⟩ := laws.1 mid.rows t.occ.slot
  obtain rfl := Library.ok_inj (taken.rowAt.symm.trans read')
  cases recheck with
  | none absent => cases (Library.ok_pair_inj (mutable.symm.trans absent)).1
  | @some back' sk new there checked =>
  obtain ⟨same_, rfl⟩ := Library.ok_pair_inj (mutable.symm.trans there)
  obtain rfl := Option.some.inj same_
  have families : ∀ x ∈ es, same_family x.local x.remote = ok true := fun x h =>
    table.families _ row _ met pay read view x (List.mem_cons_of_mem _ h)
  obtain ⟨settled, _, checks⟩ := udpRowSettled_of_check storage (by rw [fields]; exact reads) ⟨_, _, _, taken.view⟩
    (fun es₁ met₁ pay₁ v x h => by
      obtain ⟨rfl, rfl⟩ := udpTxView_unique taken.view v
      exact families x h) checked
  obtain ⟨es', met', view', pairs⟩ := settled.views _ _ _ taken.view
  obtain ⟨count, each⟩ := laws.2.1 _ _ _ back mutable new
  refine ⟨?_, by rw [fields], table.pop (new := new) (count.trans taken.count) read ((each _).trans (ite_eq_left rfl))
    (fun j h => ((each j).trans (ite_eq_right h)).trans (taken.rowOther j h)) (by rw [fields]) settled.settings checks
    view view' (fun x there => ?_) (pairs.imp fun _ _ pair => ⟨pair.same_, pair.none_⟩)⟩
  · rw [answerOf, entry.remoteEq]; rfl
  · obtain ⟨k, at_'⟩ := List.mem_iff_getElem?.mp there
    obtain ⟨m₀, at₀, pair⟩ := (udpMetas_settled_at pairs).2 x at_'
    rw [pair.ends.1, pair.ends.2]
    exact families m₀ (List.mem_of_getElem? at₀)

end StackGlue.Poll
