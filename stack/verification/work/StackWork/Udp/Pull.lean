import UdpWork.Pull
import UdpLayer.Step.Pull
import UdpLayer.Lemmas.Sim.Deferred
import StackWork.Udp.Bounds
import StackWork.Udp.Addresses
import StackWork.Udp.Send

/-! # The work of `pull`

Under the layer's invariant, with the send queues of the rows at most `E`
long, `pull` returns, and its counted run takes at most `pullBound` steps. -/

open Aeneas Aeneas.Std Result Counted fictionet_layer_udp UdpLayerSim UdpLayerRfc UdpQueue

set_option autoImplicit false

namespace StackWork.Udp

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- What `next_sender_maybe_deferred` leaves has the rows, the address lists and
the send queues of a state under `Sim`. -/
theorem maybe_deferred_facts (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (hs : Sim mem c s q ups n) (now : U64) {E : Nat}
    (hE : ∀ j sk, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows j = ok (some sk) →
      sk.tx.len.val ≤ E) :
    ∀ o s2 w, (fictionet_layer_udp.Counted.Udp.next_sender_maybe_deferred mem s now).run =
      ok ((o, s2), w) →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s2.rows = ok n ∧
      (∀ sl, mem.AddressListInst.ipv4 s2.addresses = ok sl → (Slice.len sl).val ≤ addrLen c) ∧
      (∀ sl, mem.AddressListInst.ipv6 s2.addresses = ok sl → (Slice.len sl).val ≤ addrLen c) ∧
      (∀ j sk, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s2.rows j = ok (some sk) →
        sk.tx.len.val ≤ E) := by
  intro o s2 w h
  rcases fictionet_layer_udp.Counted.Udp.next_sender_maybe_deferred_rows mem s now h with
    rfl | ⟨w', h'⟩
  · exact ⟨hs.count, addr4_le mem hs, addr6_le mem hs, hE⟩
  · have hd := fictionet_layer_udp.Counted.Udp.clear_deferred.down mem s
    unfold Counted.Down at hd
    obtain ⟨s', hout⟩ := clear_deferred_spec mem hRows hs
    have he := (hd s2 w' h').symm.trans hout.clear
    rw [ok.injEq] at he
    subst he
    refine ⟨hout.sim.count, addr4_le mem hout.sim, addr6_le mem hout.sim, ?_⟩
    intro j sk hr
    by_cases hj : j.val < n.val
    · obtain ⟨o0, back0, hat⟩ := hRows.law.agree s.rows j
      cases o0 with
      | none =>
        rw [(hout.rows j hj).1 hat.row] at hr
        simp at hr
      | some sock =>
        rw [(hout.rows j hj).2 sock hat.row, ok.injEq, Option.some.injEq] at hr
        subst hr
        exact hE j sock hat.row
    · rw [hRows.past _ n j hout.sim.count (by omega)] at hr
      simp at hr

theorem udp_pull_work
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (hs : Sim mem c s q ups n) (now : U64) (facts : Udp.Host.Facts)
    (hsendFacts : facts.sendFacts = sendFactsOf c) {E : Nat}
    (hE : ∀ j sk, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows j = ok (some sk) →
      sk.tx.len.val ≤ E) :
    ∃ out w, (fictionet_layer_udp.Counted.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull mem s now).run = ok (out, w) ∧
      w ≤ pullBound n.val (addrLen c) E := by
  obtain ⟨p, s', hret⟩ := pull_sim mem hM hRows hs now facts hsendFacts
  obtain ⟨w, hw⟩ := (fictionet_layer_udp.Counted.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull.erase mem s now (p, s')).mp
    hret.returns
  refine ⟨(p, s'), w, hw, ?_⟩
  exact (fictionet_layer_udp.Counted.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull.work mem s now hRows hs.count (addr4_le mem hs)
    (addr6_le mem hs) hE (clear_deferred_count mem hRows hs)
    (maybe_deferred_facts mem hRows hs now hE)).run_le hw

end StackWork.Udp
