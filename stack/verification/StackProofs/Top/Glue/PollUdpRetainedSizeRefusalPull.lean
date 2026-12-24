import StackProofs.Top.Glue.PollUdpExplicitSourceRecheckRow
import StackProofs.Top.Glue.PollUdpRetainedBundleSelect
import StackProofs.Top.Glue.PollUdpRetainedSizeReport
import UdpLayer.Top.UnsendableDropped

/-! # One native pull that refuses a datagram for its size, in the retained log -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

/-- A native pull answers that a datagram of the socket `at_` to `remote` does not fit. Then no
report was owed, the datagram was the first queued on that socket, waiting for a lookup or not, and
the log grows by the pull and that datagram's refusal. All others stay queued. -/
theorem RetainedUdpBundleState.pull_size_refusal {UM U P Rows Addr : Type}
    {mem : memory.Memory UM U P Rows Addr}
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s s' : Udp UM U P Rows Addr}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {now : U64} {at_ : Usize}
    {remote : fictionet_core.addresses.Address}
    (st : RetainedUdpBundleState mem c₀ facts₀ n s l h q tagged)
    (facts : facts₀.sendFacts = sendFactsOf c₀)
    (run : udpPull mem s now = ok (.Up (.Unsent at_ .DoesNotFit remote), s')) :
    s.send_error = none ∧ ∃ earlier packet later,
      tagged = earlier ++ (at_, packet) :: later ∧ pendingAtRow at_ earlier = [] ∧
      packet.request.destination = toAddress remote ∧
      let f := sendFactsOf (cfgWithLive c₀ q.live) q.res.udp.host.ports q.res.udp.host.bootstrap packet.request
      let left := (earlier ++ later).map Prod.snd
      RetainedUdpBundleState mem c₀ facts₀ n s'
        (l ++ [.configured (.pull (.reportPull none)),
          .retainedRefuse f packet.request packet.taken.source packet.taken.ended .doesNotFit])
        (h ++ pullHistoryOfReports [.Unsent at_ .DoesNotFit remote])
        { q with res := { udp := { q.res.udp with sending := left.map Udp.Host.PendingSend.taken }, pending := left } }
        (earlier ++ later) := by
  have free : s.send_error = none := by
    cases owed : s.send_error with
    | none => rfl
    | some why =>
      have pulled := (pull_ip_refusal_effect mem s now owed).symm.trans run
      obtain ⟨_, _, pulled⟩ := Library.bind_ok_inv pulled
      cases (Library.ok_pair_inj pulled).1
  refine ⟨free, ?_⟩
  obtain ⟨s1, row, select, idle⟩ := udpPull_idle_cases free run
  obtain ⟨s2, row2, chose⟩ := select_sender_retained rows st.body now
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (select.symm.trans chose.sel)
  rcases idle with ⟨none_, _⟩ | ⟨i, m, rfl, first, _, ran⟩
  · cases none_
  obtain ⟨inside, sock, read, queued⟩ := chose.found
  obtain ⟨none_, _⟩ | ⟨held, notLocal, mid, rows', answer, verdict, drop, recheck, rfl⟩ :=
    udp_unsendable_head ((first_copy_ok mem _ _ _).mpr first) ran
  · cases none_
  cases drop with
  | kept => cases answer
  | dropped refused =>
  cases notLocal with
  | true => cases answer
  | false =>
  cases answer
  have free1 : s1.send_error = none := chose.send_error.trans free
  have noErrors : q.res.udp.errors = [] := by rw [st.body.errs, free]
  obtain ⟨earlier, packet, later, m', pay, split, noEarlier, _, front, send, bound, body, _⟩ :=
    chose.body.pop_at_row rows inside read queued refused none s1.send_error_at q.res.udp.host.sent [] rfl
      (Nat.zero_le _)
  obtain rfl : m' = m := by
    have named := (first_effect mem _ _ _).mpr (.socket read front)
    exact Option.some.inj (Library.ok_inj (named.symm.trans first))
  refine ⟨earlier, packet, later, split, noEarlier, send.destination.symm, ?_⟩
  have unfitNative : fits_family m'.remote m'.len s1.size4_max s1.size6_max = ok false := by
    generalize refusal : false = notLocal at verdict
    cases verdict with
    | unspecified _ _ fit => rw [refusal]; exact fit
    | @specified _ _ fits _ unspec _ _ fit =>
      cases fits with
      | false => exact fit
      | true =>
        have nonzero : (toAddress m'.local).zero = false := by
          rw [← UdpLayerMemory.with_boot mem chose.body.boot.mode,
            unspecified_source_spec mem _ m' s1.bootstrap chose.body.bootstrapMode] at unspec
          obtain ⟨_, entry, _, _, _, _, asked | revoked | ⟨_, _, nonzero, _⟩ | ⟨_, nonzero, _⟩⟩ := send.outbound
          · simp [entry, asked.unspecified, asked.acquiring, unspecOf, acquiringOf] at unspec
          · simp [entry, revoked.revoked, revoked.boot.acquiring, unspecOf, acquiringOf] at unspec
          · exact nonzero
          · exact nonzero
        simp [udp_namedOf_of_nonzero send.sameFamily nonzero] at refusal
  have unfit : ¬ Udp.Host.SendFits (sendFactsOf (cfgWithLive c₀ q.live) q.res.udp.host.ports
      q.res.udp.host.bootstrap packet.request) packet.request := fun fits => by
    have fits := (send.fits_family_iff bound).mpr fits
    rw [chose.body.config.size4_max, chose.body.config.size6_max, fits] at unfitNative
    cases Library.ok_inj unfitNative
  have splitPending : q.res.pending = earlier.map Prod.snd ++ packet :: later.map Prod.snd := by
    rw [← chose.body.queueMap, split, List.map_append, List.map_cons]
  have notFailed : packet.resolution.isFailed = false :=
    st.slotSound noErrors packet (splitPending ▸ List.mem_append_right _ List.mem_cons_self)
  obtain ⟨nextRun, nextKept, _⟩ := retained_history_of_size_refusal (at_ := at_) (remote := m'.remote)
    facts splitPending notFailed unfit st.body.agrees st.run st.kept
  obtain ⟨o1, back1, acc1⟩ := rows.law.agree s1.rows at_
  obtain rfl := Library.ok_inj (acc1.row.symm.trans read)
  obtain ⟨entries, _, _, tx⟩ := (chose.body.fifo at_ sock inside read).tx
  obtain ⟨qPop, popped⟩ : ∃ qPop, Queue.pop mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx = ok qPop := by
    cases entries with
    | nil => exact (queued (UScalar.eq_of_val_eq (by simpa using tx.view.len))).elim
    | cons => obtain ⟨qPop, popped, _⟩ := pop_view _ _ _ _ tx.view; exact ⟨qPop, popped⟩
  obtain rfl := Library.ok_inj (refused.symm.trans (refuse_spec mem s1 at_ sock back1 acc1.row_mut qPop popped))
  obtain ⟨o2, back2, acc2⟩ := rows.law.agree (back1 (some { sock with tx := qPop, wait_v6 := .None })) at_
  have readMid :=
    (rows.law.write s1.rows at_ sock back1 acc1.row_mut { sock with tx := qPop, wait_v6 := .None }).rows at_
  rw [ite_eq_left rfl] at readMid
  obtain rfl := Library.ok_inj (acc2.row.symm.trans readMid)
  obtain ⟨sock', checked, _, _, _, _, _, _, _, _, bodyChecked⟩ :=
    body.socket_check_source_row hM rows inside readMid acc2.row_mut
  have rowsEq : rows' = back2 (some sock') := by
    cases recheck with
    | none row => cases Library.ok_inj (row.symm.trans acc2.row_mut)
    | some row check =>
      cases Library.ok_inj (row.symm.trans acc2.row_mut)
      rw [Library.ok_inj (check.symm.trans checked)]
  subst rowsEq
  simp only [← List.map_append] at nextRun
  refine ⟨nextRun, nextKept, ?_, fun _ p hp => ?_⟩
  · have := bodyChecked.with_ups
      (ups' := ups (projectUdpHistory (h ++ pullHistoryOfReports [.Unsent at_ .DoesNotFit m'.remote]))) fun hd => by rw [projectUdpHistory_append, ups_append]; exact handlePort_append _ _ _
    simpa only [noErrors, free1] using this
  · refine st.slotSound noErrors p (splitPending ▸ ?_)
    rcases List.mem_append.mp (List.map_append ▸ hp) with hp | hp
    · exact List.mem_append_left _ hp
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hp)

#print axioms RetainedUdpBundleState.pull_size_refusal

end StackGlue.Poll
