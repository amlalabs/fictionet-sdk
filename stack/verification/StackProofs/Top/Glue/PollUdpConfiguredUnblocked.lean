import StackProofs.Top.Glue.PollUdpConfiguredSizeStep

/-! `UdpConfiguredRel` is kept when `too_big` is cleared, and by `unblocked`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section ConfiguredUnblocked

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

private abbrev uRows (mem : memory.Memory UM U P Rows Addr) := mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Local ordinary-call preservation: clearing `too_big` preserves `UdpConfiguredRel` verbatim. -/
theorem UdpConfiguredRel.clear_too_big
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (rel : UdpConfiguredRel mem c₀ facts₀ n s l h q tagged) :
    UdpConfiguredRel mem c₀ facts₀ n { s with too_big := none } l h q tagged := by
  have bodyTooBig : ∀ {c : Cfg} {u : UdpState} {qr : Udp.Host.RunWithResolution} {ups : List Up'}
      {tg : List (Usize × Udp.Host.PendingSend)},
      UdpSizeNormalBody mem c u qr ups n tg → UdpSizeNormalBody mem c { u with too_big := none } qr ups n tg := by
    intro c u qr ups tg b
    exact ⟨by cases b.sim; constructor <;> assumption, b.agrees, b.queueMap, b.heads, b.fifo, b.tailsReady, b.tagPresent, b.emptyReady⟩
  refine ⟨rel.run, rel.kept, ?_⟩
  cases rel.mode with
  | synced sm => exact .synced (bodyTooBig sm)
  | pendingCheck p sm => exact .pendingCheck ⟨p.raw4, p.raw6, p.rawAddrs, p.old4, p.old6, p.oldAddrs, p.targetAddrs,
      p.src4Eq, p.src6Eq, p.addrsEq, p.readsTarget, p.targetOk⟩ (bodyTooBig sm)

/-- Native unblocking preserves the configured UDP state and its pending error. -/
theorem UdpConfiguredRel.unblocked_normal_step
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (hRows : RowsLawful (uRows mem)) (rel : UdpConfiguredRel mem c₀ facts₀ n s l h q tagged)
    (body : UdpSizeNormalBody mem (cfgWithLive c₀ q.live) s q.res (ups (projectUdpHistory h)) n tagged) :
    ∃ s', Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked mem s = ok s' ∧
      UdpConfiguredRel mem c₀ facts₀ n s' l h q tagged ∧
      UdpSizeNormalBody mem (cfgWithLive c₀ q.live) s' q.res (ups (projectUdpHistory h)) n tagged ∧
      s'.send_error = s.send_error := by
  have rows := udpRowsOkOfLawful hRows
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
  by_cases quiet : s.deferred_at = core.num.U64.MAX
  · exact ⟨s, by simp [quiet], rel, body, rfl⟩
  · obtain ⟨next, cleared⟩ := clear_deferred_spec mem rows body.sim
    have original : ∀ {i nextSock}, i.val < n.val → (uRows mem).row next.rows i = ok (some nextSock) →
        ∃ sock, (uRows mem).row s.rows i = ok (some sock) ∧ nextSock = { sock with deferred := false } := by
      intro i nextSock inside slot; obtain ⟨old, _, access⟩ := rows.law.agree s.rows i
      cases old with
      | none => rw [(cleared.rows i inside).1 access.row] at slot; cases Library.ok_inj slot
      | some sock => rw [(cleared.rows i inside).2 sock access.row] at slot
                     exact ⟨sock, access.row, (Option.some.inj (Library.ok_inj slot)).symm⟩
    have mode : UdpSizeNormalBody mem (cfgWithLive c₀ q.live) next q.res (ups (projectUdpHistory h)) n tagged := by
      refine ⟨cleared.sim, body.agrees, body.queueMap, ?_, ?_, body.tailsReady, ?_, ?_⟩
      · intro i sock inside slot hne; obtain ⟨before, read, rfl⟩ := original inside slot; exact body.heads i before inside read hne
      · intro i sock inside slot; obtain ⟨before, read, rfl⟩ := original inside slot; exact row_deferred_congr (body.fifo i before inside read) false
      · intro entry present; obtain ⟨inside, sock, read⟩ := body.tagPresent entry present
        exact ⟨inside, { sock with deferred := false }, (cleared.rows entry.1 inside).2 sock read⟩
      · intro i sock inside slot hempty; obtain ⟨before, read, rfl⟩ := original inside slot; exact body.emptyReady i before inside read hempty
    exact ⟨next, by simp [quiet, cleared.clear], ⟨rel.run, rel.kept, .synced mode⟩, mode, cleared.send_error⟩

/-- Local ordinary-call preservation: `Layer.unblocked` preserves a checked `UdpConfiguredRel`. -/
theorem UdpConfiguredRel.unblocked_step
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (hRows : RowsLawful (uRows mem)) (rel : UdpConfiguredRel mem c₀ facts₀ n s l h q tagged)
    (hSynced : UdpSizeNormalBody mem (cfgWithLive c₀ q.live) s q.res (ups (projectUdpHistory h)) n tagged) :
    ∃ s', Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked mem s = ok s' ∧
      UdpConfiguredRel mem c₀ facts₀ n s' l h q tagged := by
  obtain ⟨s', returned, live, _, _⟩ := rel.unblocked_normal_step hRows hSynced
  exact ⟨s', returned, live⟩

end ConfiguredUnblocked

#print axioms UdpConfiguredRel.clear_too_big
#print axioms UdpConfiguredRel.unblocked_normal_step
#print axioms UdpConfiguredRel.unblocked_step

end StackGlue.Poll
