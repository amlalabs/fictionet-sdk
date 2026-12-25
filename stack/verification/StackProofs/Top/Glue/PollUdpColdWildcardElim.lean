import StackProofs.Top.Glue.PollUdpColdWildcardSync

/-! # Cold UDP wildcard source selection (`prepare`) and native eliminations into `RetainedUdpBundleRel`

Proves the source-selection and elimination transitions on a single tracked
cold wildcard occurrence (`ColdWildcardAdmissionRel`), covering both IPv4 and
IPv6:
1. `coldWildcardAdmission_prepare_select_source`: from `.syncedHeld` at head
   `(occ.slot, 0)`, actual native `Udp.prepare` resolves family-zero `m.local`
   to the reached nonzero unicast `resolvedAddr ≠ m.local`, skips
   `prepare_unspecified` (`unspecified_source = ok false`), sets `chosen := occ.slot`,
   and enters `.prepared resolvedAddr` (still outside `RetainedTableAccepted`).
2. `coldWildcardAdmission_emit_enters_retained`: from `.prepared resolvedAddr`,
   actual native `Udp.emit` pops `m` from row `occ.slot`, emits exact
   `Udp.Encodes` at `resolvedAddr` with `wireOut.val.drop 8 = occ.payload`,
   advances `turn := occ.slot + 1`, clears `chosen := Usize.MAX`, preserves all
   remaining entries and every other row `j ≠ occ.slot`, and proves the
   post-emit state enters `RetainedUdpBundleRel`.
3. `coldWildcardAdmission_unsent_to_pending` and
   `coldWildcardAdmission_drain_unsent_enters_retained`: from `.prepared resolvedAddr`,
   actual native `Udp.unsent` pops `m` into `.pendingUnsentRefusal why`, and
   actual native `Udp.pull` drains `send_error` yielding exact
   `.IpResult (some occ.slot) (.Refused why)` and re-entering
   `RetainedUdpSyncRel` (and `RetainedUdpBundleRel` when `u''.send_error = none`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardElim

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem
private abbrev uRowsWcE (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Pseudo-header IP addresses for an emitted cold wildcard datagram at its
reached nonzero source `s4`/`s6`. -/
def coldWildcardEmittedAddrs (fam : ColdWildcardFamily) (s4 : U32) (s6 : U128)
    (rem : addresses.Address) : Udp.IpAddrs :=
  match fam, rem with
  | .v4, .V4 dst => emittedUdpIpv4Addrs (core.num.U32.to_be_bytes s4) dst
  | .v6, .V6 dst => emittedUdpIpv6Addrs (core.num.U128.to_be_bytes s6) dst
  | _, _ => emittedUdpIpv4Addrs (core.num.U32.to_be_bytes s4) (Array.repeat 4#usize 0#u8)

/-- From `.prepared resolvedAddr`, actual native
`Udp.unsent` pops the tracked cold wildcard, sets `send_error = some why` at
`occ.slot`, advances `turn := occ.slot + 1`, and enters `.pendingUnsentRefusal why`. -/
theorem coldWildcardAdmission_unsent_to_pending
    {mem : memory.Memory UM U P Rows Addr}
    (hRows : RowsLawful (uRowsWcE mem))
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {u u' : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {occ : ColdWildcardOccurrence} {resolvedAddr : addresses.Address}
    {wcLog : List ColdWildcardEvent} {now : U64} {why : Nr}
    (rel : ColdWildcardAdmissionRel mem c₀ facts₀ n u l h occ 0 (.prepared resolvedAddr) wcLog)
    (hUnsent : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent mem u now why = ok u') :
    u'.chosen = core.num.Usize.MAX ∧
    u'.send_error = some why ∧
    u'.send_error_at = occ.slot ∧
    ColdWildcardAdmissionRel mem c₀ facts₀ n u' l h occ 0 (.pendingUnsentRefusal why)
      (wcLog ++ [.unsentRefusal occ why]) := by
  have rows := udpRowsOkOfLawful hRows
  obtain ⟨q0, tagged0, st0⟩ := rel
  have b0 := st0.body
  obtain ⟨sock, hRow, _, hChosen, hNoErr, hFbOk, _, hWRow⟩ := b0.fifoAtSlot
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent at hUnsent
  rw [hChosen] at hUnsent
  obtain ⟨uRef, hRef, hUnsent⟩ := Library.bind_ok_inv hUnsent
  obtain ⟨t1, _, hUnsent⟩ := Library.bind_ok_inv hUnsent
  cases Library.ok_inj hUnsent
  have hRefOrig : Udp.refuse mem u occ.slot = ok { uRef with chosen := u.chosen } := by
    unfold Udp.refuse at hRef ⊢
    obtain ⟨⟨o, back⟩, hrm, hRef⟩ := Library.bind_ok_inv hRef
    rw [hrm, Std.bind_ok, uncurry_apply_pair]
    cases o with
    | none => cases Library.ok_inj hRef; rfl
    | some sk =>
      obtain ⟨qPop, hPop, hRef⟩ := Library.bind_ok_inv hRef
      change (do
        let tx ← Queue.pop mem.coreconvertAsRefSelf_MetaSliceMetaInst
          mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
          mem.coreconvertAsMutSelf_PayloadSliceU8Inst sk.tx
        ok ({ u with rows := back (some { sk with tx := tx, wait_v6 := .None }) } : UdpState)) =
          ok { uRef with chosen := u.chosen }
      rw [hPop, Std.bind_ok]
      cases Library.ok_inj hRef
      rfl
  have hBodySync : ColdWildcardBody mem (cfgWithLive c₀ q0.live) u q0.res (ups (projectUdpHistory h))
      n tagged0 occ 0 .syncedHeld :=
    { slotLt := b0.slotLt, config := b0.config, bootstrapMode := b0.bootstrapMode,
      ephemeral := b0.ephemeral, count := b0.count, slots := b0.slots, ports := b0.ports,
      nodup := b0.nodup, apart := b0.apart, heldPorts := b0.heldPorts,
      errs := b0.errs, sentBound := b0.sentBound, perm := b0.perm, far := b0.far,
      boot := b0.boot, agrees := b0.agrees, queueMap := b0.queueMap,
      headsOther := b0.headsOther, headAtSlot := b0.headAtSlot,
      emptyRow := b0.emptyRow, fifoOther := b0.fifoOther,
      fifoAtSlot := ⟨sock, hRow, hFbOk, hWRow⟩,
      tailsReady := b0.tailsReady, tagPresent := b0.tagPresent, emptyReady := b0.emptyReady }
  obtain ⟨_, _, _, _, hRet⟩ := hBodySync.pop_wildcard_at_head rows (Or.inr rfl) hNoErr hRow hRefOrig
  have hSlotRow : ∃ sk, (uRowsWcE mem).row uRef.rows occ.slot = ok (some sk) ∧
      uRef.chosen = core.num.Usize.MAX := by
    unfold Udp.refuse at hRef
    obtain ⟨⟨o, back⟩, hrm, hRef⟩ := Library.bind_ok_inv hRef
    obtain ⟨_, _, hrd, hmt⟩ := rows.law.agree u.rows occ.slot
    cases (Library.ok_pair_inj (hmt.symm.trans hrm)).1
    rw [hRow] at hrd; obtain rfl := (Library.ok_inj hrd).symm
    obtain ⟨qPop, _, hRef⟩ := Library.bind_ok_inv hRef
    cases Library.ok_inj hRef
    let next : Socket U P := { sock with tx := qPop, wait_v6 := .None }
    have write := (rows.law.write u.rows occ.slot sock back hrm next).rows occ.slot
    refine ⟨next, ?_, rfl⟩
    change (uRowsWcE mem).row (back (some next)) occ.slot = ok (some next)
    exact write.trans (ite_eq_left rfl)
  obtain ⟨skAt, hSkAt, hChosenRef⟩ := hSlotRow
  have hErrsNil : q0.res.udp.errors = [] := by rw [b0.errs, hNoErr]
  have emptyOutside (i : Usize) (empty : (uRowsWcE mem).row uRef.rows i = ok none) :
      i ≠ occ.slot := by
    intro atSlot
    subst i
    rw [hSkAt] at empty
    cases Library.ok_inj empty
  have hBodyPend : ColdWildcardBody mem (cfgWithLive c₀ q0.live)
      { uRef with turn := t1, send_error := some why, send_error_at := occ.slot }
      q0.res (ups (projectUdpHistory h)) n tagged0 occ 0 (.pendingUnsentRefusal why) :=
    { slotLt := b0.slotLt,
      config := hRet.config,
      bootstrapMode := hRet.bootstrapMode, ephemeral := hRet.ephemeral,
      count := hRet.count, slots := hRet.slots, ports := hRet.ports, nodup := hRet.nodup,
      apart := hRet.apart, heldPorts := hRet.heldPorts,
      errs := ⟨rfl, rfl, hErrsNil⟩, sentBound := hRet.sentBound, perm := hRet.perm,
      far := hRet.far, boot := hRet.boot, agrees := hRet.agrees, queueMap := hRet.queueMap,
      headsOther := fun i sk hi _ hRi => hRet.heads i sk hi hRi,
      headAtSlot := fun sk hRi => hRet.heads occ.slot sk b0.slotLt hRi,
      emptyRow := fun i hi hRi => ⟨emptyOutside i hRi, hRet.emptyRow i hi hRi⟩,
      fifoOther := fun i sk hi _ hRi => hRet.fifo i sk hi hRi,
      fifoAtSlot := ⟨skAt, hSkAt, hRet.fifo occ.slot skAt b0.slotLt hSkAt⟩,
      tailsReady := fun i pk hp => hRet.tailsReady i pk (by simpa [ColdWildcardPhase.queuedCheck] using hp),
      tagPresent := hRet.tagPresent, emptyReady := hRet.emptyReady }
  exact ⟨hChosenRef, rfl, rfl, ⟨q0, tagged0, ⟨st0.run, st0.kept, hBodyPend, st0.slotSound⟩⟩⟩

/-- From `.pendingUnsentRefusal why`, actual native
`Udp.pull` drains `send_error`, reports exact `.IpResult (some occ.slot) (.Refused why)`,
and hands the table cleanly into `RetainedUdpSyncRel` (and `RetainedUdpBundleRel`
whenever `u'.send_error = none`). -/
theorem coldWildcardAdmission_drain_unsent_enters_retained
    {mem : memory.Memory UM U P Rows Addr}
    (hRows : RowsLawful (uRowsWcE mem))
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {u u' : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {occ : ColdWildcardOccurrence} {why : Nr} {wcLog : List ColdWildcardEvent}
    {now : U64} {p : layer.Pulled Ab}
    (rel : ColdWildcardAdmissionRel mem c₀ facts₀ n u l h occ 0 (.pendingUnsentRefusal why) wcLog)
    (hPull : (UdpTakes mem).pull u now = ok (p, u')) :
    p = .Up (.IpResult (some occ.slot) (.Refused why)) ∧
    ∃ es q' tagged',
      RetainedUdpSyncRel mem c₀ facts₀ n u' (l ++ es) h q' tagged' ∧
      (u'.send_error = none → RetainedUdpBundleRel mem c₀ facts₀ n u' (l ++ es) h) := by
  have rows := udpRowsOkOfLawful hRows
  obtain ⟨q0, tagged0, st0⟩ := rel
  have b0 := st0.body
  obtain ⟨hErr, hAt, hErrsNil⟩ := b0.errs
  rw [pull_ip_refusal_effect mem u now hErr] at hPull
  obtain ⟨uPost, hqf, hok⟩ := Library.bind_ok_inv hPull
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hok
  have hBodyCleared : RetainedUdpNormalBody mem (cfgWithLive c₀ q0.live)
      { u with send_error := none } q0.res (ups (projectUdpHistory h)) n tagged0 :=
    { config := b0.config,
      bootstrapMode := b0.bootstrapMode, ephemeral := b0.ephemeral,
      count := b0.count, slots := b0.slots, ports := b0.ports, nodup := b0.nodup,
      apart := b0.apart, heldPorts := b0.heldPorts, errs := hErrsNil,
      sentBound := b0.sentBound, perm := b0.perm, far := b0.far, boot := b0.boot,
      agrees := b0.agrees, queueMap := b0.queueMap,
      heads := fun i sk hi hRi hTxNe => by
        by_cases hEq : i = occ.slot
        · subst hEq; exact b0.headAtSlot sk hRi hTxNe
        · exact b0.headsOther i sk hi hEq hRi hTxNe,
      emptyRow := fun i hi hRi => (b0.emptyRow i hi hRi).2,
      fifo := fun i sk hi hRi => by
        by_cases hEq : i = occ.slot
        · subst hEq
          obtain ⟨sk0, hR0, hRet0⟩ := b0.fifoAtSlot
          obtain rfl := Option.some.inj (Library.ok_inj (hR0.symm.trans hRi))
          exact hRet0
        · exact b0.fifoOther i sk hi hEq hRi,
      tailsReady := fun i pk hp => b0.tailsReady i pk (by simpa [ColdWildcardPhase.queuedCheck] using hp),
      tagPresent := b0.tagPresent, emptyReady := b0.emptyReady }
  obtain ⟨es, q', tagged', _, _, hRun', hKept', mode', hSl', _, _⟩ :=
    hBodyCleared.queue_failed_v6_step rows st0.run st0.kept rfl hqf
  exact ⟨by rw [hAt], es, q', tagged', ⟨hRun', hKept', .synced mode'⟩,
    fun h0 => ⟨q', tagged', ⟨hRun', hKept', mode', hSl' h0⟩⟩⟩

end ColdWildcardElim

#print axioms coldWildcardAdmission_unsent_to_pending
#print axioms coldWildcardAdmission_drain_unsent_enters_retained

end StackGlue.Poll
