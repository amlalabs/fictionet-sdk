import StackProofs.Top.Glue.PollUdpConfiguredSyncSpec
import UdpLayer.Top.ResolutionDeferral

/-! Source-independence commutation for `Udp.drop_unfit`, `Udp.set_sizes`, and
pending-error `Udp.pull`, plus shared `UdpConfiguredRel` queue/drain helpers
and `UdpConfiguredRel.set_sizes_step` across `.synced` and `.pendingCheck`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section SourceCommutation

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem

private theorem udp_refuse_sources_commute_local
    (mem : memory.Memory UM U P Rows Addr) {u u' : UdpState} {v4 : U32} {v6 : U128}
    {addrs : Addr} {at_ : Usize}
    (run : Udp.refuse mem { u with source4 := v4, source6 := v6, addresses := addrs } at_ = ok u') :
    ∃ uOld, Udp.refuse mem u at_ = ok uOld ∧
      u' = { uOld with source4 := v4, source6 := v6, addresses := addrs } ∧
      uOld.source4 = u.source4 ∧ uOld.source6 = u.source6 ∧ uOld.addresses = u.addresses := by
  unfold Udp.refuse at run ⊢
  obtain ⟨⟨o, back⟩, hrm, run⟩ := Library.bind_ok_inv run; simp only [hrm, Std.bind_ok]
  cases o with
  | none => cases Library.ok_inj run; exact ⟨{ u with rows := back none }, rfl, rfl, rfl, rfl, rfl⟩
  | some s =>
    obtain ⟨q, hpop, run⟩ := Library.bind_ok_inv run; cases Library.ok_inj run
    exact ⟨{ u with rows := back (some { s with wait_v6 := .None, tx := q }) },
      by show Std.bind (Queue.pop _ _ _ _ s.tx) _ = _; rw [hpop, Std.bind_ok], rfl, rfl, rfl, rfl⟩

/-- `Udp.drop_unfit` never reads `source4`, `source6`, or `addresses`, so it
commutes with writing observed sources and addresses. -/
theorem udp_drop_unfit_sources_commute
    (mem : memory.Memory UM U P Rows Addr) {u u' : UdpState} {v4 : U32} {v6 : U128} {addrs : Addr}
    (run : Udp.drop_unfit mem { u with source4 := v4, source6 := v6, addresses := addrs } = ok u') :
    ∃ uOld, Udp.drop_unfit mem u = ok uOld ∧
      u' = { uOld with source4 := v4, source6 := v6, addresses := addrs } ∧
      uOld.source4 = u.source4 ∧ uOld.source6 = u.source6 ∧ uOld.addresses = u.addresses := by
  unfold Udp.drop_unfit at run ⊢
  obtain ⟨cnt, hcnt, run⟩ := Library.bind_ok_inv run
  obtain ⟨res, hloop, run⟩ := Library.bind_ok_inv run; cases Library.ok_inj run
  have hcomm : ∀ at_ res,
      Udp.drop_unfit_loop mem u.rows u.turn u.chosen v4 v6 addrs u.size4_max u.size6_max
        u.send_error u.send_error_at u.ephemeral_key u.ephemeral_binds u.deferred_at u.bootstrap
        u.too_big u.config cnt at_ = ok res →
      ∃ resOld,
        Udp.drop_unfit_loop mem u.rows u.turn u.chosen u.source4 u.source6 u.addresses u.size4_max
          u.size6_max u.send_error u.send_error_at u.ephemeral_key u.ephemeral_binds u.deferred_at
          u.bootstrap u.too_big u.config cnt at_ = ok resOld ∧
        resOld.2.2.2.1 = u.source4 ∧ resOld.2.2.2.2.1 = u.source6 ∧ resOld.2.2.2.2.2.1 = u.addresses ∧
        res = (resOld.1, resOld.2.1, resOld.2.2.1, v4, v6, addrs,
          resOld.2.2.2.2.2.2.1, resOld.2.2.2.2.2.2.2.1, resOld.2.2.2.2.2.2.2.2.1,
          resOld.2.2.2.2.2.2.2.2.2.1, resOld.2.2.2.2.2.2.2.2.2.2.1,
          resOld.2.2.2.2.2.2.2.2.2.2.2.1, resOld.2.2.2.2.2.2.2.2.2.2.2.2.1,
          resOld.2.2.2.2.2.2.2.2.2.2.2.2.2.1, resOld.2.2.2.2.2.2.2.2.2.2.2.2.2.2) := by
    apply Udp.drop_unfit_loop.fixpoint_induct mem u.rows u.turn u.chosen v4 v6 addrs u.size4_max
      u.size6_max u.send_error u.send_error_at u.ephemeral_key u.ephemeral_binds u.deferred_at
      u.bootstrap u.too_big u.config cnt
      (motive := fun loop => ∀ at_ res, loop at_ = ok res →
        ∃ resOld,
          Udp.drop_unfit_loop mem u.rows u.turn u.chosen u.source4 u.source6 u.addresses u.size4_max
            u.size6_max u.send_error u.send_error_at u.ephemeral_key u.ephemeral_binds u.deferred_at
            u.bootstrap u.too_big u.config cnt at_ = ok resOld ∧
          resOld.2.2.2.1 = u.source4 ∧ resOld.2.2.2.2.1 = u.source6 ∧ resOld.2.2.2.2.2.1 = u.addresses ∧
          res = (resOld.1, resOld.2.1, resOld.2.2.1, v4, v6, addrs,
            resOld.2.2.2.2.2.2.1, resOld.2.2.2.2.2.2.2.1, resOld.2.2.2.2.2.2.2.2.1,
            resOld.2.2.2.2.2.2.2.2.2.1, resOld.2.2.2.2.2.2.2.2.2.2.1,
            resOld.2.2.2.2.2.2.2.2.2.2.2.1, resOld.2.2.2.2.2.2.2.2.2.2.2.2.1,
            resOld.2.2.2.2.2.2.2.2.2.2.2.2.2.1, resOld.2.2.2.2.2.2.2.2.2.2.2.2.2.2))
    · exact Loop.answers_admissible1 _
    · intro loop ih at_ res hstep; dsimp only at hstep
      rw [Udp.drop_unfit_loop.eq_def]; split at hstep
      · rename_i hlt; simp only [hlt, ↓reduceIte]
        obtain ⟨o2, hrow, hstep⟩ := Library.bind_ok_inv hstep; simp only [hrow, Std.bind_ok]
        cases o2 with
        | none => obtain ⟨at1, hat1, hstep⟩ := Library.bind_ok_inv hstep; simp only [hat1, Std.bind_ok]; exact ih at1 res hstep
        | some s =>
          obtain ⟨b, hb, hstep⟩ := Library.bind_ok_inv hstep; simp only [hb, Std.bind_ok]
          split at hstep
          · rename_i hf; simp only [hf, ↓reduceIte]; obtain ⟨at1, hat1, hstep⟩ := Library.bind_ok_inv hstep
            simp only [hat1, Std.bind_ok]; exact ih at1 res hstep
          · rename_i hf; simp only [hf]
            obtain ⟨o3, hfr, hstep⟩ := Library.bind_ok_inv hstep; simp only [hfr, Std.bind_ok]
            cases o3 with
            | none => obtain ⟨at1, hat1, hstep⟩ := Library.bind_ok_inv hstep; simp only [hat1, Std.bind_ok]; exact ih at1 res hstep
            | some m =>
              obtain ⟨b1, hfit, hstep⟩ := Library.bind_ok_inv hstep; simp only [hfit, Std.bind_ok]
              split at hstep
              · rename_i hok; simp only [hok, ↓reduceIte]; obtain ⟨at1, hat1, hstep⟩ := Library.bind_ok_inv hstep
                simp only [hat1, Std.bind_ok]; exact ih at1 res hstep
              · rename_i hno; simp only [hno]
                obtain ⟨lim, hlim, hstep⟩ := Library.bind_ok_inv hstep
                obtain ⟨uRef, href, hstep⟩ := Library.bind_ok_inv hstep
                obtain ⟨lenLim, hlen, hstep⟩ := Library.bind_ok_inv hstep
                cases Library.ok_inj hstep
                obtain ⟨uRefOld, hrefOld, hRefEq, h4, h6, ha⟩ := udp_refuse_sources_commute_local mem href
                refine ⟨_, by simp only [hlim, hrefOld, hlen, Std.bind_ok]; rfl, h4, h6, ha, ?_⟩
                rw [hRefEq]
      · rename_i hlt; simp only [hlt, ↓reduceIte]; cases Library.ok_inj hstep; exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨resOld, hloopOld, h4, h6, ha, hresEq⟩ := hcomm 0#usize res hloop
  let uOld : UdpState :=
    { rows := resOld.1, turn := resOld.2.1, chosen := resOld.2.2.1,
      source4 := resOld.2.2.2.1, source6 := resOld.2.2.2.2.1, addresses := resOld.2.2.2.2.2.1,
      size4_max := resOld.2.2.2.2.2.2.1, size6_max := resOld.2.2.2.2.2.2.2.1,
      send_error := resOld.2.2.2.2.2.2.2.2.1, send_error_at := resOld.2.2.2.2.2.2.2.2.2.1,
      ephemeral_key := resOld.2.2.2.2.2.2.2.2.2.2.1, ephemeral_binds := resOld.2.2.2.2.2.2.2.2.2.2.2.1,
      deferred_at := resOld.2.2.2.2.2.2.2.2.2.2.2.2.1, bootstrap := resOld.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      too_big := resOld.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, config := resOld.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 }
  exact ⟨uOld, by simp only [hcnt, Std.bind_ok, hloopOld]; rfl, by rw [hresEq], h4, h6, ha⟩

/-- Rewrite a UDP state as overwriting temporary source fields back to its own fields. -/
theorem udp_eq_with_sources {u : UdpState} {v4 o4 : U32} {v6 o6 : U128} {a oa : Addr}
    (h4 : u.source4 = v4) (h6 : u.source6 = v6) (ha : u.addresses = a) :
    u = { ({ u with source4 := o4, source6 := o6, addresses := oa } : UdpState) with
      source4 := v4, source6 := v6, addresses := a } := by
  cases u; simp only at h4 h6 ha; subst h4; subst h6; subst ha; rfl

/-- Overwriting sources on `u` and restoring `u`'s original sources recovers `u`. -/
theorem udp_restore_sources {u : UdpState} {v4 o4 : U32} {v6 o6 : U128} {a oa : Addr}
    (h4 : u.source4 = o4) (h6 : u.source6 = o6) (ha : u.addresses = oa) :
    ({ ({ u with source4 := v4, source6 := v6, addresses := a } : UdpState) with
      source4 := o4, source6 := o6, addresses := oa } : UdpState) = u := by
  cases u; simp only at h4 h6 ha; subst h4; subst h6; subst ha; rfl

private theorem udp_with_sizes_sources_eq {u : UdpState} {v4 o4 : U32} {v6 o6 : U128} {a oa : Addr}
    {z4 z6 : Usize} (h4 : u.source4 = v4) (h6 : u.source6 = v6) (ha : u.addresses = a) :
    ({ ({ ({ u with source4 := o4, source6 := o6, addresses := oa } : UdpState) with
      size4_max := z4, size6_max := z6 } : UdpState) with
      source4 := v4, source6 := v6, addresses := a } : UdpState) =
    { u with size4_max := z4, size6_max := z6 } := by
  cases u; simp only at h4 h6 ha; subst h4; subst h6; subst ha; rfl

/-- `Udp.set_sizes` commutes with writing observed sources and addresses. -/
theorem udp_set_sizes_sources_commute
    (mem : memory.Memory UM U P Rows Addr) {u u' : UdpState} {v4 : U32} {v6 : U128}
    {addrs : Addr} {z4 z6 : Usize}
    (run : Udp.set_sizes mem { u with source4 := v4, source6 := v6, addresses := addrs } z4 z6 = ok u') :
    ∃ uOld, Udp.set_sizes mem u z4 z6 = ok uOld ∧
      u' = { uOld with source4 := v4, source6 := v6, addresses := addrs } ∧
      uOld.source4 = u.source4 ∧ uOld.source6 = u.source6 ∧ uOld.addresses = u.addresses := by
  unfold Udp.set_sizes at run ⊢
  cases hse : u.send_error with
  | none =>
    simp only [hse, core.option.Option.is_none, Option.isNone_none, ↓reduceIte] at run ⊢
    have hSwap :
        ({ u with source4 := v4, source6 := v6, addresses := addrs, size4_max := z4, size6_max := z6, send_error := none } : UdpState) =
        { ({ u with size4_max := z4, size6_max := z6 } : UdpState) with source4 := v4, source6 := v6, addresses := addrs } := by
      cases u; cases hse; rfl
    have hSwapGoal :
        ({ u with size4_max := z4, size6_max := z6, send_error := none } : UdpState) =
        { u with size4_max := z4, size6_max := z6 } := by
      cases u; cases hse; rfl
    rw [hSwap] at run; rw [hSwapGoal]
    exact udp_drop_unfit_sources_commute mem (u := { u with size4_max := z4, size6_max := z6 }) run
  | some _ =>
    simp only [hse, core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at run ⊢
    cases Library.ok_inj run; exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩

private theorem udp_queue_failed_v6_preserves_sources
    (mem : memory.Memory UM U P Rows Addr) {u u' : UdpState}
    (noErr : u.send_error = none) (run : Udp.queue_failed_v6 mem u = ok u') :
    u'.source4 = u.source4 ∧ u'.source6 = u.source6 ∧ u'.addresses = u.addresses := by
  unfold Udp.queue_failed_v6 at run
  simp only [noErr, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at run
  obtain ⟨cnt, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨res, hloop, hok⟩ := Library.bind_ok_inv run; cases Library.ok_inj hok
  have hkeep : ∀ at_ res,
      Udp.queue_failed_v6_loop mem u.rows u.turn u.chosen u.source4 u.source6 u.addresses u.size4_max
        u.size6_max none u.send_error_at u.ephemeral_key u.ephemeral_binds u.deferred_at u.bootstrap
        u.too_big u.config cnt at_ = ok res →
      res.2.2.2.1 = u.source4 ∧ res.2.2.2.2.1 = u.source6 ∧ res.2.2.2.2.2.1 = u.addresses := by
    apply Udp.queue_failed_v6_loop.fixpoint_induct mem u.rows u.turn u.chosen u.source4 u.source6
      u.addresses u.size4_max u.size6_max none u.send_error_at u.ephemeral_key u.ephemeral_binds
      u.deferred_at u.bootstrap u.too_big u.config cnt
      (motive := fun loop => ∀ at_ res, loop at_ = ok res →
        res.2.2.2.1 = u.source4 ∧ res.2.2.2.2.1 = u.source6 ∧ res.2.2.2.2.2.1 = u.addresses)
    · exact Loop.answers_admissible1 _
    · intro loop ih at_ res hstep; dsimp only at hstep; split at hstep
      · obtain ⟨o2, _, hstep⟩ := Library.bind_ok_inv hstep
        cases o2 with
        | none => obtain ⟨at1, _, hstep⟩ := Library.bind_ok_inv hstep; exact ih at1 res hstep
        | some s =>
          obtain ⟨b, _, hstep⟩ := Library.bind_ok_inv hstep; split at hstep
          · split at hstep
            · obtain ⟨uRef, href, hstep⟩ := Library.bind_ok_inv hstep; cases Library.ok_inj hstep
              unfold Udp.refuse at href
              obtain ⟨⟨o, back⟩, _, href⟩ := Library.bind_ok_inv href
              cases o with
              | none => cases Library.ok_inj href; exact ⟨rfl, rfl, rfl⟩
              | some _ =>
                obtain ⟨_, _, href⟩ := Library.bind_ok_inv href
                cases Library.ok_inj href; exact ⟨rfl, rfl, rfl⟩
            · obtain ⟨at1, _, hstep⟩ := Library.bind_ok_inv hstep; exact ih at1 res hstep
          · obtain ⟨at1, _, hstep⟩ := Library.bind_ok_inv hstep; exact ih at1 res hstep
      · cases Library.ok_inj hstep; exact ⟨rfl, rfl, rfl⟩
  exact hkeep 0#usize res hloop

/-- `Udp.pull` on any pending `send_error = some why` (both `UNFIT` and IP refusal)
commutes with writing observed sources and addresses. -/
theorem udp_pull_error_sources_commute
    (mem : memory.Memory UM U P Rows Addr) {u u' : UdpState} {v4 : U32} {v6 : U128}
    {addrs : Addr} {why : Nr} {now : U64} {p : layer.Pulled Ab}
    (hErr : u.send_error = some why)
    (run : (UdpTakes mem).pull { u with source4 := v4, source6 := v6, addresses := addrs } now = ok (p, u')) :
    ∃ uOld, (UdpTakes mem).pull u now = ok (p, uOld) ∧
      u' = { uOld with source4 := v4, source6 := v6, addresses := addrs } ∧
      uOld.source4 = u.source4 ∧ uOld.source6 = u.source6 ∧ uOld.addresses = u.addresses := by
  dsimp only [Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple] at run ⊢
  unfold Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull at run ⊢
  simp only [hErr] at run ⊢
  have hSwapErr :
      ({ u with source4 := v4, source6 := v6, addresses := addrs, send_error := none } : UdpState) =
      { ({ u with send_error := none } : UdpState) with source4 := v4, source6 := v6, addresses := addrs } := by
    cases u; rfl
  by_cases hUnfit : u.send_error_at = UNFIT
  · simp only [hUnfit, ↓reduceIte] at run ⊢
    obtain ⟨uMid, hdrop, run⟩ := Library.bind_ok_inv run
    obtain ⟨uPost, hqf, hok⟩ := Library.bind_ok_inv run; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hok
    have hSwapUnfit :
        ({ u with source4 := v4, source6 := v6, addresses := addrs, send_error := none, send_error_at := UNFIT } : UdpState) =
        { ({ u with send_error := none } : UdpState) with source4 := v4, source6 := v6, addresses := addrs } := by
      cases u; cases hUnfit; rfl
    have hGoalUnfit :
        ({ u with send_error := none, send_error_at := UNFIT } : UdpState) =
        { u with send_error := none } := by
      cases u; cases hUnfit; rfl
    rw [hSwapUnfit] at hdrop; rw [hGoalUnfit]
    obtain ⟨uMidOld, hdropOld, hMidEq, h4m, h6m, ham⟩ :=
      udp_drop_unfit_sources_commute mem (u := { u with send_error := none }) hdrop
    rw [hMidEq] at hqf
    cases hMidErr : uMidOld.send_error with
    | none =>
      obtain ⟨uOld, hqfOld, huEq, _⟩ := udp_queue_failed_v6_sources_commute mem hMidErr hqf
      obtain ⟨h4q, h6q, haq⟩ := udp_queue_failed_v6_preserves_sources mem hMidErr hqfOld
      exact ⟨uOld, by simp only [hdropOld, hqfOld, Std.bind_ok], huEq,
        h4q.trans h4m, h6q.trans h6m, haq.trans ham⟩
    | some _ =>
      unfold Udp.queue_failed_v6 at hqf; simp only [hMidErr, core.option.Option.is_some, Option.isSome_some, ↓reduceIte] at hqf
      cases Library.ok_inj hqf
      have hqfOld : Udp.queue_failed_v6 mem uMidOld = ok uMidOld := by
        unfold Udp.queue_failed_v6; simp only [hMidErr, core.option.Option.is_some, Option.isSome_some, ↓reduceIte]
      exact ⟨uMidOld, by simp only [hdropOld, hqfOld, Std.bind_ok], by rw [hMidErr], h4m, h6m, ham⟩
  · simp only [hUnfit, ↓reduceIte] at run ⊢
    obtain ⟨uPost, hqf, hok⟩ := Library.bind_ok_inv run; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hok
    rw [hSwapErr] at hqf
    obtain ⟨uOld, hqfOld, huEq, _⟩ :=
      udp_queue_failed_v6_sources_commute mem (u := { u with send_error := none }) rfl hqf
    obtain ⟨h4q, h6q, haq⟩ := udp_queue_failed_v6_preserves_sources mem (u := { u with send_error := none }) rfl hqfOld
    exact ⟨uOld, by simp only [hqfOld, Std.bind_ok], huEq, h4q, h6q, haq⟩

end SourceCommutation

section ConfiguredSizeStep

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem

private abbrev uRows (mem : memory.Memory UM U P Rows Addr) := mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Construct `RowsOk` from `RowsLawful` for UDP socket tables. -/
theorem udpRowsOkOfLawful {mem : memory.Memory UM U P Rows Addr}
    (hRows : RowsLawful (uRows mem)) : RowsOk (uRows mem) :=
  ⟨UdpLayerRfc.RowsLaw.of_chain _ ⟨hRows.1, hRows.2.1⟩, hRows.2.2.1, hRows.2.2.2⟩

theorem kept_append_cfg_events {facts₀ : Udp.Host.Facts} {c₀ : Cfg}
    {l events : List UdpConfiguredEvent} {h step : List UdpPullHistoryItem}
    (before : Kept (udpConfiguredForm facts₀ c₀) udpPullReading l h)
    (allowed : (udpConfiguredForm facts₀ c₀).Allowed (l ++ events))
    (below : events.flatMap (udpConfiguredForm facts₀ c₀).below = tookBelow udpPullReading h step)
    (above : events.flatMap (udpConfiguredForm facts₀ c₀).above = tookAbove udpPullReading h step)
    (up : List.Forall₂ udpPullReading.up (ups step) ((udpConfiguredForm facts₀ c₀).madeUp events))
    (down : List.Forall₂ udpPullReading.down (downs step) ((udpConfiguredForm facts₀ c₀).madeDown events)) :
    Kept (udpConfiguredForm facts₀ c₀) udpPullReading (l ++ events) (h ++ step) := by
  refine ⟨allowed, ?_, ?_, ?_, ?_⟩
  · rw [List.flatMap_append, before.below, below]; simpa only [List.nil_append] using (tookBelow_append (rd := udpPullReading) [] h step).symm
  · rw [List.flatMap_append, before.above, above]; simpa only [List.nil_append] using (tookAbove_append (rd := udpPullReading) [] h step).symm
  · rw [Rfc.madeUp, List.flatMap_append, ups_append]; exact forall₂_append before.up up
  · rw [Rfc.madeDown, List.flatMap_append, downs_append]; exact forall₂_append before.down down

theorem cfg_pop_at_row {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {s uRef : UdpState} {q : Udp.Host.RunWithResolution} {ups : List Up'} {n i : Usize}
    {sock : Socket U P} {tagged : List (Usize × Udp.Host.PendingSend)}
    (rows : RowsOk (uRows mem)) (b : UdpSizeNormalBody mem c s q ups n tagged)
    (inside : i.val < n.val) (hrow : (uRows mem).row s.rows i = ok (some sock))
    (hne : sock.tx.len ≠ 0#usize) (href : Udp.refuse mem s i = ok uRef)
    (se' : Option Nr) (sea' : Usize) (sent' : Nat) (errs' : List StackBoundary.SendRefusal)
    (herrs' : errs' = match se' with | none => [] | some f => [ipSendRefusalOf f])
    (hbound' : errs'.length ≤ sent') (hsea' : se' = none ∨ sea' ≠ UNFIT) :
    ∃ earlier packet later m, ∃ pay : Slice U8,
      tagged = earlier ++ (i, packet) :: later ∧ pendingAtRow i earlier = [] ∧
      HeadResolution sock.wait_v6 packet.resolution ∧
      Queue.front mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx = ok (some m) ∧
      SendOf c pay.val m packet.taken ∧ m.offset.val + m.len.val ≤ pay.length ∧
      let tagged' := earlier ++ later
      let q' : Udp.Host.RunWithResolution :=
        { udp := { q.udp with
            host := { q.udp.host with sent := sent' }
            sending := (tagged'.map Prod.snd).map Udp.Host.PendingSend.taken
            errors := errs' }
          pending := tagged'.map Prod.snd }
      UdpSizeNormalBody mem c { uRef with send_error := se', send_error_at := sea' } q' ups n tagged' := by
  obtain ⟨packet, head, status⟩ := b.heads i sock inside hrow hne
  obtain ⟨earlier, later, split, noEarlier, _⟩ := pendingAtRow_head_position head
  obtain ⟨g, canonical, rowView⟩ := b.row_witness
  obtain ⟨entries, met, pay, tx⟩ := (rowView.1 i sock inside hrow).tx
  cases entries with
  | nil => exact (hne (UScalar.eq_of_val_eq tx.view.len)).elim
  | cons m rest =>
    obtain ⟨slot, back, access⟩ := rows.law.agree s.rows i
    have hslot := Library.ok_inj (access.row.symm.trans hrow); subst slot
    have hfront := front_view mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst tx.view
    have hfitBuf : m.offset.val + m.len.val ≤ pay.length :=
      UdpRing.layout_bounds tx.view.layout (UdpQueue.run m) (List.mem_map.2 ⟨m, List.mem_cons_self, rfl⟩)
    obtain ⟨queue, pop, tail⟩ := pop_view mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst tx.view
    obtain rfl := Library.ok_inj (href.symm.trans (refuse_spec mem s i sock back access.row_mut queue pop))
    obtain ⟨removed, remaining, first, readback, afterRows⟩ :=
      sim_tx_pop_from_rows mem rows b.sim rowView inside hrow access.row_mut tx.view tail
        s.turn s.chosen se' sea' sent' errs' herrs' hbound' hsea'
    have pendingHead : pendingAtRow i tagged = packet :: pendingAtRow i later := by
      rw [split]; simp only [pendingAtRow, List.filterMap_append, List.filterMap_cons, ↓reduceIte]
      change pendingAtRow i earlier ++ packet :: pendingAtRow i later = _; rw [noEarlier]; rfl
    have firstSend : (⟨removed.req, removed.rep, removed.ended⟩ : Udp.Host.Taken) = packet.taken := by
      rw [canonical i, pendingHead, List.map_cons] at first; exact (List.cons.inj first).1.symm
    have fifoTail : remaining = (pendingAtRow i later).map Udp.Host.PendingSend.taken := by
      rw [canonical i, pendingHead, List.map_cons] at first; exact (List.cons.inj first).2.symm
    let tagged' := earlier ++ later
    let q' : Udp.Host.RunWithResolution :=
      { udp := { q.udp with
          host := { q.udp.host with sent := sent' }
          sending := (tagged'.map Prod.snd).map Udp.Host.PendingSend.taken
          errors := errs' }
        pending := tagged'.map Prod.snd }
    have reordered : (removed.pre ++ removed.post).Perm q'.udp.sending := by
      apply (List.perm_cons (⟨removed.req, removed.rep, removed.ended⟩ : Udp.Host.Taken)).1
      have actual := List.perm_middle (a := (⟨removed.req, removed.rep, removed.ended⟩ : Udp.Host.Taken)) (l₁ := removed.pre) (l₂ := removed.post)
      have selected := List.perm_middle (a := packet.taken)
        (l₁ := (earlier.map Prod.snd).map Udp.Host.PendingSend.taken) (l₂ := (later.map Prod.snd).map Udp.Host.PendingSend.taken)
      rw [← readback.split] at actual; rw [← firstSend] at selected
      have current : q.udp.sending = (earlier.map Prod.snd).map Udp.Host.PendingSend.taken ++
          (⟨removed.req, removed.rep, removed.ended⟩ : Udp.Host.Taken) :: (later.map Prod.snd).map Udp.Host.PendingSend.taken := by
        rw [← b.agrees, ← b.queueMap, split, List.map_append, List.map_cons, List.map_append, List.map_cons, firstSend]
      rw [← current] at selected; simpa only [q', tagged', List.map_append] using actual.symm.trans selected
    let newSock : Socket U P := { sock with tx := queue, wait_v6 := .None }
    have written := rows.law.write s.rows i sock back access.row_mut newSock
    have queues (j : Usize) := pendingAtRow_drop_head (j := j) split noEarlier
    have hfifo : ∀ j new, j.val < n.val → (uRows mem).row (back (some newSock)) j = ok (some new) →
        Row mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
          c q'.udp ups j new ((pendingAtRow j tagged').map Udp.Host.PendingSend.taken) := by
      intro j new hj hslot'; have queued := afterRows.1 j new hj hslot'
      by_cases selected : j = i
      · subst j; rw [queues, ite_eq_left rfl, pendingHead]
        simpa only [↓reduceIte, fifoTail, List.drop_succ_cons, List.drop_zero] using row_congr (q' := q'.udp) queued rfl rfl
      · have distinct : j.val ≠ i.val := fun eq => selected (UScalar.eq_of_val_eq eq)
        rw [queues, ite_eq_right selected, ← canonical]; simpa only [distinct, ↓reduceIte] using row_congr (q' := q'.udp) queued rfl rfl
    refine ⟨earlier, packet, later, m, pay, split, noEarlier, status, hfront, by rw [← firstSend]; exact readback.send, hfitBuf,
      sim_sending_perm readback.sim reordered, rfl, rfl, ?_, hfifo, ?_, ?_, ?_⟩
    · intro j new hj hslot' hne'; change ∃ entry, (pendingAtRow j tagged').head? = some entry ∧ HeadResolution new.wait_v6 entry.resolution
      by_cases selected : j = i
      · subst j; have queued := hfifo i new hj hslot'; rw [written.rows i, ite_eq_left rfl] at hslot'
        obtain rfl := (Option.some.inj (Library.ok_inj hslot')).symm
        cases atHead : pendingAtRow i tagged' with
        | nil => rw [atHead, List.map_nil] at queued; obtain ⟨_, _, _, tx'⟩ := queued.tx; cases tx'.sends; exact (hne' (UScalar.eq_of_val_eq tx'.view.len)).elim
        | cons fresh rest' =>
          have mem' : fresh ∈ (pendingAtRow i tagged).drop 1 := by rw [← (queues i).trans (ite_eq_left rfl), atHead]; exact List.mem_cons_self
          exact ⟨fresh, rfl, by rw [b.tailsReady i fresh mem']; exact HeadResolution.ready⟩
      · rw [written.rows j, ite_eq_right selected] at hslot'; rw [queues, ite_eq_right selected]; exact b.heads j new hj hslot' hne'
    · intro j p hp; rw [queues] at hp; split at hp
      · exact b.tailsReady j p (List.mem_of_mem_drop hp)
      · exact b.tailsReady j p hp
    · intro entry he
      have orig : entry ∈ tagged := by rw [split]; rcases List.mem_append.mp he with h1 | h2; exact List.mem_append_left _ h1; exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
      obtain ⟨within, old, hro⟩ := b.tagPresent entry orig; refine ⟨within, ?_⟩; rw [written.rows entry.1]
      by_cases selected : entry.1 = i
      · rw [ite_eq_left selected]; exact ⟨_, rfl⟩
      · rw [ite_eq_right selected]; exact ⟨old, hro⟩
    · intro j new hj hslot' hempty; rw [written.rows j] at hslot'
      by_cases selected : j = i
      · rw [ite_eq_left selected] at hslot'; obtain rfl := (Option.some.inj (Library.ok_inj hslot')).symm; rfl
      · rw [ite_eq_right selected] at hslot'; exact b.emptyReady j new hj hslot' hempty

private theorem cfg_notFits_of_unfit {c : Cfg} {pay : Slice U8} {m : Meta} {q : Udp.Host.Run} {p : Udp.Host.Taken}
    (hs : SendOf c pay.val m p) (hbuf : m.offset.val + m.len.val ≤ pay.length)
    (hunfit : fits_family m.remote m.len c.z4 c.z6 = ok false) :
    ¬ Udp.Host.SendFits (sendFactsOf c q.host.ports q.host.bootstrap p.req) p.req := by
  obtain ⟨ob, hob⟩ := hs.outbound
  have hdatalen : p.req.data.length = m.len.val := by
    have : m.offset.val + m.len.val ≤ pay.val.length := hbuf
    rw [← hs.data, octs_length, octetsOf, List.length_take, List.length_drop]; omega
  have hfam : p.req.destination.isV4 = (match m.remote with | .V4 _ => true | .V6 _ => false) := by
    rw [← hs.destination]; cases m.remote <;> rfl
  have hmms : (sendFactsOf c q.host.ports q.host.bootstrap p.req).mmsS =
      (match m.remote with | .V4 _ => c.z4.val | .V6 _ => c.z6.val) := by
    show (if p.req.destination.isV4 then c.z4.val else c.z6.val) = _; rw [hfam]; cases m.remote <;> rfl
  exact not_fits_rfc m.remote m.len c.z4 c.z6 (by rw [hunfit]; simp) _ p.req
    hfam hdatalen hs.no_options.1 (by rw [← hob.src_port]; scalar_tac) (by rw [← hs.dst_port]; scalar_tac) rfl rfl hmms

theorem cfg_drop_unfit_mode {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {s s' : UdpState} {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} (rows : RowsOk (uRows mem))
    (hNoErr : s.send_error = none) (b : UdpSizeNormalBody mem c s q ups n tagged)
    (run : Udp.drop_unfit mem s = ok s') :
    UdpSizeMode mem c s' q ups n tagged ∧
    (s'.send_error = none → AllFrontsFitBelow mem s'.rows s'.size4_max s'.size6_max n ∧ s' = s) := by
  cases drop_unfit_exact mem b.sim.count run with
  | none allFit heq => subst heq; exact ⟨.normal (Or.inl hNoErr) b, fun _ => ⟨allFit, rfl⟩⟩
  | dropped at_ sock m uRef lim lenLim within _ hunfit href _ _ hnextEq =>
    have hne : sock.tx.len ≠ 0#usize := by
      intro h0; have hf := hunfit.front; unfold Queue.front at hf; simp only [h0, ↓reduceIte] at hf; cases Library.ok_inj hf
    have hErrsNil : q.udp.errors = [] := by rw [b.sim.errs, hNoErr]
    obtain ⟨earlier, packet, later, m', pay, split, noEarlier, status, hfr', hSend, hbuf, body'⟩ :=
      cfg_pop_at_row rows b within hunfit.row hne href none UNFIT q.udp.host.sent [] rfl (Nat.zero_le _) (Or.inl rfl)
    obtain rfl := Option.some.inj (Library.ok_inj (hfr'.symm.trans hunfit.front))
    have hnotFailed : packet.resolution.isFailed = false := by
      generalize hre : packet.resolution = r at status ⊢
      cases hw : sock.wait_v6 with
      | Failed => exact (hunfit.notFailed hw).elim
      | None | Resolving _ => rw [hw] at status; cases status; rfl
    have hUnfitRfc : ¬ Udp.Host.SendFits (sendFactsOf c q.udp.host.ports q.udp.host.bootstrap packet.request) packet.request :=
      cfg_notFits_of_unfit hSend hbuf (by rw [← b.sim.config.size4_max, ← b.sim.config.size6_max]; exact hunfit.unfit)
    let st : StagedUnfit c q tagged := ⟨at_, packet, earlier, later, split, noEarlier, hnotFailed, hUnfitRfc, .TooLarge lenLim⟩
    refine ⟨?_, fun h0 => by rw [hnextEq] at h0; cases h0⟩
    rw [hnextEq]
    have hPopEq : st.poppedRun =
        { udp := { q.udp with
            host := { q.udp.host with sent := q.udp.host.sent }
            sending := ((earlier ++ later).map Prod.snd).map Udp.Host.PendingSend.taken
            errors := [] }
          pending := (earlier ++ later).map Prod.snd } := by
      rcases q with ⟨⟨⟨_, _, _, _⟩, _, errs, _⟩, _⟩; dsimp only at hErrsNil; subst hErrsNil; rfl
    exact .unfit st rfl rfl hErrsNil b.agrees b.queueMap (by rw [hPopEq]; exact body')

theorem cfg_queue_failed_v6_step {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s s' : UdpState}
    {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} (rows : RowsOk (uRows mem))
    (hRun : Rfc.Runs (udpConfiguredInit facts₀) (UdpConfiguredEvent.step facts₀ c₀) l q)
    (hKept : Kept (udpConfiguredForm facts₀ c₀) udpPullReading l h) (hNoErr : s.send_error = none)
    (b : UdpSizeNormalBody mem (cfgWithLive c₀ q.live) s q.res (ups (projectUdpHistory h)) n tagged)
    (run : Udp.queue_failed_v6 mem s = ok s') :
    ∃ es q' tagged',
      q'.live = q.live ∧ (∀ x, x ∈ q'.res.udp.sending → x ∈ q.res.udp.sending) ∧
      ((s' = s ∧ q'.res.pending.length = q.res.pending.length ∧ q'.res.udp.errors = []) ∨
        (q'.res.pending.length + 1 = q.res.pending.length ∧ q'.res.udp.errors = [.addressUnreachable6])) ∧
      Rfc.Runs (udpConfiguredInit facts₀) (UdpConfiguredEvent.step facts₀ c₀) (l ++ es) q' ∧
      Kept (udpConfiguredForm facts₀ c₀) udpPullReading (l ++ es) h ∧
      UdpSizeMode mem (cfgWithLive c₀ q'.live) s' q'.res (ups (projectUdpHistory h)) n tagged' ∧
      (s'.send_error = none → q'.res.ReportSlotSound) := by
  have hrb := queue_failed_resolution_readback mem s s' n b.sim.count run
  have hErrsNil : q.res.udp.errors = [] := by rw [b.sim.errs, hNoErr]
  cases hrb.1 with
  | unchanged =>
    exact ⟨[], q, tagged, rfl, fun _ hx => hx, Or.inl ⟨rfl, rfl, hErrsNil⟩, by simpa using hRun,
      by simpa using hKept, .normal (Or.inl hNoErr) b, fun h0 _ => b.no_debt (hrb.2 h0)⟩
  | @queued i sock popped inside hrow hfail hne href =>
    obtain ⟨earlier, packet, later, _, _, split, noEarlier, status, _, _, _, body'⟩ :=
      cfg_pop_at_row rows b inside hrow hne href (some .AddressUnreachable6) i
        (q.res.udp.host.sent + 1) [.addressUnreachable6] rfl (by simp) (Or.inr (ne_unfit inside))
    rw [hfail] at status; obtain ⟨token, hdebt⟩ := status.failed_token
    let tagged' := earlier ++ later
    let qRes' : Udp.Host.RunWithResolution :=
      { udp := { q.res.udp with
          host := { q.res.udp.host with sent := q.res.udp.host.sent + 1 }
          sending := (tagged'.map Prod.snd).map Udp.Host.PendingSend.taken
          errors := [.addressUnreachable6] }
        pending := tagged'.map Prod.snd }
    let q' : RunWithConfig := { res := qRes', live := q.live }
    have hpend : q.res.pending = earlier.map Prod.snd ++ packet :: later.map Prod.snd := by
      rw [← b.queueMap, split, List.map_append, List.map_cons]
    have hSub : ∀ x, x ∈ q'.res.udp.sending → x ∈ q.res.udp.sending := by
      intro x hx; rw [← b.agrees, hpend, List.map_append, List.map_cons]
      simp only [q', qRes', tagged', List.map_append, List.mem_append] at hx ⊢
      rcases hx with h1 | h2; exact Or.inl h1; exact Or.inr (List.mem_cons_of_mem _ h2)
    have hstep : Udp.Host.ResolutionEvent.step (Message := Msg) (effectiveConfigFacts facts₀ c₀ q.live) q.res .refill qRes' := by
      refine ⟨b.agrees, rfl, ?_⟩
      change Udp.Host.QueueResolutionError q.res.udp q.res.pending qRes'.udp qRes'.pending; rw [hpend]
      have hsends : q.res.udp.sending = (earlier.map Prod.snd ++ packet :: later.map Prod.snd).map Udp.Host.PendingSend.taken := by
        rw [← b.agrees, hpend]
      simpa only [qRes', tagged', List.map_append] using
        Udp.Host.QueueResolutionError.queue q.res.udp packet (earlier.map Prod.snd) (later.map Prod.snd) token hdebt hErrsNil hsends
    have hRun' := Rfc.Runs.snoc hRun (show UdpConfiguredEvent.step facts₀ c₀ q (.pull (.base .refill)) q' from ⟨rfl, hstep⟩)
    have hKept' : Kept (udpConfiguredForm facts₀ c₀) udpPullReading (l ++ [.pull (.base .refill)]) h := by
      simpa only [List.append_nil] using kept_append_cfg_events (step := []) hKept ⟨_, hRun'⟩ rfl rfl .nil .nil
    exact ⟨[.pull (.base .refill)], q', tagged', rfl, hSub,
      Or.inr ⟨by rw [hpend]; simp [q', qRes', tagged']; omega, rfl⟩,
      hRun', hKept', .normal (Or.inr (ne_unfit inside)) body', fun h0 => by cases h0⟩

/-- Predicate witnessing that `s` carries staged pending source check `(raw4, raw6, targetAddrs)`. -/
def HasPendingSources (mem : memory.Memory UM U P Rows Addr) (c₀ : Cfg) (s : UdpState)
    (q : RunWithConfig) (ups : List Up') (n : Usize) (tagged : List (Usize × Udp.Host.PendingSend))
    (raw4 : U32) (raw6 : U128) (targetAddrs : UdpEffect.AddressLists) : Prop :=
  ∃ p : PendingSourceCheck mem c₀ s q,
    p.raw4 = raw4 ∧ p.raw6 = raw6 ∧ p.targetAddrs = targetAddrs ∧
    UdpSizeMode mem (cfgWithLive c₀ q.live)
      { s with source4 := p.old4, source6 := p.old6, addresses := p.oldAddrs } q.res ups n tagged

/-- Exact `Udp.set_sizes` step on `UdpConfiguredRel` in BOTH `.synced` and `.pendingCheck` modes
(from `notUnfit`). Records `.configure` with updated `(z4, z6)` on unchanged boundary history `h`. -/
theorem UdpConfiguredRel.set_sizes_step
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s s' : UdpState} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)} (z4 z6 : Usize)
    (rows : RowsOk (uRows mem)) (rel : UdpConfiguredRel mem c₀ facts₀ n s l h q tagged)
    (notUnfit : s.send_error = none ∨ s.send_error_at ≠ UNFIT)
    (run : Udp.set_sizes mem s z4 z6 = ok s') :
    let lv' := (UdpLiveCfg.ofCfg (cfgWithLive c₀ q.live)).withSizes z4 z6
    UdpConfiguredRel mem c₀ facts₀ n s' (l ++ [.configure lv']) h { q with live := some lv' } tagged ∧
    (∀ raw4 raw6 ta, HasPendingSources mem c₀ s q (ups (projectUdpHistory h)) n tagged raw4 raw6 ta →
      HasPendingSources mem c₀ s' { q with live := some lv' } (ups (projectUdpHistory h)) n tagged raw4 raw6 ta) ∧
    (s.send_error = none → s'.send_error = none →
      AllFrontsFitBelow mem s'.rows z4 z6 n ∧ s' = { s with size4_max := z4, size6_max := z6 }) := by
  intro lv'
  obtain ⟨hRun', hKept'⟩ := udpConfiguredForm_configure_step lv' rel.run rel.kept
  have hCfgEq : cfgWithLive c₀ (some lv') = { cfgWithLive c₀ q.live with z4 := z4, z6 := z6 } := by
    cases hql : q.live <;> simp only [lv', hql, cfgWithLive, UdpLiveCfg.ofCfg, UdpLiveCfg.withSizes]
  have stepSizeMode : ∀ {u u' : UdpState}, (u.send_error = none ∨ u.send_error_at ≠ UNFIT) →
      UdpSizeMode mem (cfgWithLive c₀ q.live) u q.res (ups (projectUdpHistory h)) n tagged →
      Udp.set_sizes mem u z4 z6 = ok u' →
      UdpSizeMode mem (cfgWithLive c₀ (some lv')) u' q.res (ups (projectUdpHistory h)) n tagged ∧
      (u.send_error = none → u'.send_error = none →
        AllFrontsFitBelow mem u'.rows z4 z6 n ∧ u' = { u with size4_max := z4, size6_max := z6 }) := by
    intro u u' hNU sm hset
    have body : UdpSizeNormalBody mem (cfgWithLive c₀ q.live) u q.res (ups (projectUdpHistory h)) n tagged := by
      cases sm with
      | normal _ b => exact b
      | unfit _ err atU _ _ _ _ => cases hNU with | inl h0 => rw [err] at h0; cases h0 | inr hne => exact (hne atU).elim
    have body' : UdpSizeNormalBody mem (cfgWithLive c₀ (some lv')) { u with size4_max := z4, size6_max := z6 }
        q.res (ups (projectUdpHistory h)) n tagged := by rw [hCfgEq]; exact body.with_sizes z4 z6
    unfold Udp.set_sizes at hset
    cases hse : u.send_error with
    | none =>
      simp only [hse, core.option.Option.is_none, Option.isNone_none, ↓reduceIte] at hset
      have huEq : ({ u with size4_max := z4, size6_max := z6, send_error := none } : UdpState) =
          { u with size4_max := z4, size6_max := z6 } := by cases u; cases hse; rfl
      rw [huEq] at hset
      obtain ⟨mode', hfit⟩ := cfg_drop_unfit_mode rows (s := { u with size4_max := z4, size6_max := z6 }) hse body' hset
      refine ⟨mode', fun _ h0 => ?_⟩
      obtain ⟨hAll, hu'Eq⟩ := hfit h0; exact ⟨by rw [hu'Eq] at hAll ⊢; exact hAll, by rw [hu'Eq, huEq]⟩
    | some why =>
      simp only [hse, core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at hset
      have huEq : ({ u with size4_max := z4, size6_max := z6, send_error := some why } : UdpState) =
          { u with size4_max := z4, size6_max := z6 } := by cases u; cases hse; rfl
      rw [huEq] at hset
      obtain rfl := (Library.ok_inj hset).symm
      exact ⟨.normal hNU body', fun h0 => by cases h0⟩
  have keepPending : ∀ raw4 raw6 ta, HasPendingSources mem c₀ s q (ups (projectUdpHistory h)) n tagged raw4 raw6 ta →
      HasPendingSources mem c₀ s' { q with live := some lv' } (ups (projectUdpHistory h)) n tagged raw4 raw6 ta := by
    rintro raw4 raw6 ta ⟨p, rfl, rfl, rfl, sm⟩
    have hsEq := udp_eq_with_sources (o4 := p.old4) (o6 := p.old6) (oa := p.oldAddrs) p.src4Eq p.src6Eq p.addrsEq
    have hrun' := run; rw [hsEq] at hrun'
    obtain ⟨sOld', hsetOld, hs'Eq, h4o, h6o, hao⟩ := udp_set_sizes_sources_commute mem hrun'
    obtain ⟨mode', _⟩ := stepSizeMode (u := { s with source4 := p.old4, source6 := p.old6, addresses := p.oldAddrs })
      notUnfit sm hsetOld
    have hRest' : { s' with source4 := p.old4, source6 := p.old6, addresses := p.oldAddrs } = sOld' := by
      rw [hs'Eq]; exact udp_restore_sources h4o h6o hao
    exact ⟨⟨p.raw4, p.raw6, p.rawAddrs, p.old4, p.old6, p.oldAddrs, p.targetAddrs,
      by rw [hs'Eq], by rw [hs'Eq], by rw [hs'Eq], p.readsTarget,
      by rw [hCfgEq]; exact cfgWithSizes_ok (some (z4, z6)) p.targetOk⟩,
      rfl, rfl, rfl, by rw [hRest']; exact mode'⟩
  cases rel.mode with
  | synced sm =>
    obtain ⟨mode', hfit⟩ := stepSizeMode notUnfit sm run
    exact ⟨⟨hRun', hKept', .synced mode'⟩, keepPending, hfit⟩
  | pendingCheck p sm =>
    have hsEq := udp_eq_with_sources (o4 := p.old4) (o6 := p.old6) (oa := p.oldAddrs) p.src4Eq p.src6Eq p.addrsEq
    have hrun' := run; rw [hsEq] at hrun'
    obtain ⟨sOld', hsetOld, hs'Eq, _, _, _⟩ := udp_set_sizes_sources_commute mem hrun'
    obtain ⟨mode', hfit⟩ := stepSizeMode (u := { s with source4 := p.old4, source6 := p.old6, addresses := p.oldAddrs })
      notUnfit sm hsetOld
    obtain ⟨p', _, _, _, sm'⟩ := keepPending p.raw4 p.raw6 p.targetAddrs ⟨p, rfl, rfl, rfl, sm⟩
    refine ⟨⟨hRun', hKept', .pendingCheck p' sm'⟩, keepPending, fun h0 h0' => ?_⟩
    obtain ⟨hAll, hOldEq⟩ := hfit h0 (by rw [hs'Eq] at h0'; exact h0')
    exact ⟨by rw [hs'Eq]; exact hAll,
      by rw [hs'Eq, hOldEq]; exact udp_with_sizes_sources_eq p.src4Eq p.src6Eq p.addrsEq⟩

end ConfiguredSizeStep

#print axioms udp_drop_unfit_sources_commute
#print axioms udp_eq_with_sources
#print axioms udp_restore_sources
#print axioms udp_set_sizes_sources_commute
#print axioms udp_pull_error_sources_commute
#print axioms udpRowsOkOfLawful
#print axioms kept_append_cfg_events
#print axioms cfg_pop_at_row
#print axioms cfg_drop_unfit_mode
#print axioms cfg_queue_failed_v6_step
#print axioms UdpConfiguredRel.set_sizes_step

end StackGlue.Poll
