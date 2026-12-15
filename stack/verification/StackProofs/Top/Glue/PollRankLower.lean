import StackProofs.Top.Glue.PollRankLowerIp

/-! Concrete lower-drain rank and `EgressCalls.lower` discharge across Link
emits, ARP/ND resolution retries, `emit_link -> Ip.lower_progress`, and IP
emits. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack
open LinkLayerState

set_option autoImplicit false

namespace StackGlue.Poll

/-! ## Public lower-step frame, strict rank drop, and `LowerDrain` discharge -/

/-- `InterfaceOf.lower_step` preserves `last_now` and `link.nd.retrans_ms` on every outcome. -/
theorem lower_step_keeps_last_now
    {R MB : Usize} {D : Type}
    (driver : device.Device D) (now : time.Instant)
    {s next : Stack R MB} {dev nextDev : D} {ans : iface.Went}
    (step : iface.egress.InterfaceOf.lower_step driver s now dev = ok (ans, next, nextDev)) :
    next.last_now = s.last_now ∧ next.link.nd.retrans_ms = s.link.nd.retrans_ms := by
  unfold iface.egress.InterfaceOf.lower_step at step
  obtain ⟨⟨plan, mid⟩, hprep, step⟩ := Library.bind_ok_inv step
  simp only [Std.uncurry_apply_pair] at step
  obtain ⟨hMidN, hMidR⟩ := prepare_lower_keeps_last_now hprep
  cases plan with
  | none =>
    cases Library.ok_inj step
    exact ⟨hMidN, hMidR⟩
  | some lowerStep =>
    change iface.egress.InterfaceOf.lower_send driver mid now dev lowerStep = _ at step
    unfold iface.egress.InterfaceOf.lower_send at step
    obtain ⟨len, -, step⟩ := Library.bind_ok_inv step
    obtain ⟨⟨lent, back⟩, -, step⟩ := Library.bind_ok_inv step
    simp only [Std.uncurry_apply_pair] at step
    cases lent with
    | none =>
      cases Library.ok_inj step
      exact ⟨hMidN, hMidR⟩
    | some buf =>
      obtain ⟨⟨final, _⟩, hemit, step⟩ := Library.bind_ok_inv step
      simp only [Std.uncurry_apply_pair] at step
      obtain ⟨_, -, step⟩ := Library.bind_ok_inv step
      cases Library.ok_inj step
      unfold tx.Stack.emit_lower at hemit
      cases lowerStep with
      | Link lplan =>
        unfold tx.Stack.emit_link at hemit
        dsimp only at hemit
        split at hemit
        · obtain ⟨⟨_, _⟩, -, hemit⟩ := Library.bind_ok_inv hemit
          simp only [Std.uncurry_apply_pair] at hemit
          obtain ⟨⟨l2, _⟩, hlemit, hemit⟩ := Library.bind_ok_inv hemit
          simp only [Std.uncurry_apply_pair] at hemit
          obtain ⟨_, -, hemit⟩ := Library.bind_ok_inv hemit
          obtain ⟨_, -, hemit⟩ := Library.bind_ok_inv hemit
          obtain ⟨s1, hsync, hemit⟩ := Library.bind_ok_inv hemit
          have heq := (Prod.mk.inj (Library.ok_inj hemit)).1
          subst heq
          obtain ⟨hL, _, hN⟩ := sync_link_due_frame hsync
          -- `Link.emit` preserves `nd.retrans_ms`
          have hRet2 : l2.nd.retrans_ms = mid.link.nd.retrans_ms := by
            unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit at hlemit
            rw [LinkEffect.advance_eq, Std.bind_ok] at hlemit
            by_cases howed0 : (LinkEffect.advancedLink mid.link mid.last_now).owed_len = 0#usize
            · rw [ite_eq_left howed0] at hlemit
              obtain ⟨⟨wrote, sm, _⟩, hnd, hlemit⟩ := Library.bind_ok_inv hlemit
              simp only [Std.uncurry_apply_pair] at hlemit
              have hndRet : sm.nd.retrans_ms = mid.link.nd.retrans_ms := by
                unfold fictionet_layer_link.discovery.Link.write_nd_ready at hnd
                obtain ⟨_, -, hnd⟩ := Library.bind_ok_inv hnd
                split at hnd
                · obtain ⟨⟨s1, _⟩, hed, hnd⟩ := Library.bind_ok_inv hnd
                  simp only [Std.uncurry_apply_pair] at hnd
                  have hs1 := (Prod.mk.inj (Prod.mk.inj (Library.ok_inj hnd)).2).1
                  subst hs1
                  obtain ⟨_, _, _, _, _, _, _, hfr⟩ := LinkLayerNdWire.emit_dad_own_update hed
                  rw [← hfr]; rfl
                · obtain ⟨_, -, hnd⟩ := Library.bind_ok_inv hnd
                  obtain ⟨_, -, hnd⟩ := Library.bind_ok_inv hnd
                  split at hnd
                  · obtain ⟨⟨s1, _⟩, hens, hnd⟩ := Library.bind_ok_inv hnd
                    simp only [Std.uncurry_apply_pair] at hnd
                    have hs1 := (Prod.mk.inj (Prod.mk.inj (Library.ok_inj hnd)).2).1
                    subst hs1
                    unfold fictionet_layer_link.discovery.Link.emit_ns at hens
                    simp only [array_as_ref_eq, Std.bind_ok] at hens
                    obtain ⟨_, -, hens⟩ := Library.bind_ok_inv hens
                    obtain ⟨_, -, hens⟩ := Library.bind_ok_inv hens
                    obtain ⟨⟨_, _, _⟩, -, hens⟩ := Library.bind_ok_inv hens
                    simp only [Std.uncurry_apply_pair] at hens
                    obtain ⟨_, -, hens⟩ := Library.bind_ok_inv hens
                    obtain ⟨⟨_, _⟩, -, hens⟩ := Library.bind_ok_inv hens
                    simp only [Std.uncurry_apply_pair] at hens
                    obtain ⟨_, -, hens⟩ := Library.bind_ok_inv hens
                    obtain ⟨⟨_, _⟩, -, hens⟩ := Library.bind_ok_inv hens
                    simp only [Std.uncurry_apply_pair] at hens
                    simp only [array_as_mut_eq, Std.bind_ok, Std.uncurry_apply_pair] at hens
                    obtain ⟨⟨_, _⟩, -, hens⟩ := Library.bind_ok_inv hens
                    simp only [Std.uncurry_apply_pair, lift, Std.bind_ok] at hens
                    obtain ⟨_, -, hens⟩ := Library.bind_ok_inv hens
                    have hfr := (Prod.mk.inj (Library.ok_inj hens)).1
                    rw [← hfr]; rfl
                  · obtain ⟨_, -, hnd⟩ := Library.bind_ok_inv hnd
                    split at hnd
                    · obtain ⟨⟨s1, _⟩, hers, hnd⟩ := Library.bind_ok_inv hnd
                      simp only [Std.uncurry_apply_pair] at hnd
                      have hs1 := (Prod.mk.inj (Prod.mk.inj (Library.ok_inj hnd)).2).1
                      subst hs1
                      unfold fictionet_layer_link.discovery.Link.emit_rs at hers
                      obtain ⟨_, -, hers⟩ := Library.bind_ok_inv hers
                      obtain ⟨_, -, hers⟩ := Library.bind_ok_inv hers
                      obtain ⟨_, -, hers⟩ := Library.bind_ok_inv hers
                      obtain ⟨_, -, hers⟩ := Library.bind_ok_inv hers
                      obtain ⟨⟨_, _⟩, -, hers⟩ := Library.bind_ok_inv hers
                      simp only [Std.uncurry_apply_pair] at hers
                      obtain ⟨_, -, hers⟩ := Library.bind_ok_inv hers
                      obtain ⟨_, -, hers⟩ := Library.bind_ok_inv hers
                      obtain ⟨_, -, hers⟩ := Library.bind_ok_inv hers
                      obtain ⟨_, -, hers⟩ := Library.bind_ok_inv hers
                      have hfr := (Prod.mk.inj (Library.ok_inj hers)).1
                      rw [← hfr]; rfl
                    · have hs1 := (Prod.mk.inj (Prod.mk.inj (Library.ok_inj hnd)).2).1
                      subst hs1; rfl
              cases wrote with
              | true =>
                rw [ite_eq_left rfl] at hlemit
                have hl := (Prod.mk.inj (Library.ok_inj hlemit)).1
                subst hl; exact hndRet
              | false =>
                rw [ite_eq_right Bool.false_ne_true] at hlemit
                obtain ⟨at', count, _, _, hsame, hrow⟩ := LinkEffect.write_request_effect Mem hlemit
                by_cases hEq : at' = count
                · rw [hsame hEq]; exact hndRet
                · have hRet : l2.nd.retrans_ms = sm.nd.retrans_ms := by
                    simpa [LinkRecord.Part.Same] using (hrow hEq).keeps .ndRetransMs (by decide)
                  rw [hRet]; exact hndRet
            · rw [ite_eq_right howed0] at hlemit
              obtain ⟨⟨owed, sPop⟩, hpop, hlemit⟩ := Library.bind_ok_inv hlemit
              simp only [Std.uncurry_apply_pair] at hlemit
              have hNd := (LinkLayerResCap.pop_owed_fields hpop).2.1
              have hl2Pop : l2 = sPop := by
                cases owed with
                | Arp _ =>
                  obtain ⟨_, -, hlemit⟩ := Library.bind_ok_inv hlemit
                  exact (Prod.mk.inj (Library.ok_inj hlemit)).1.symm
                | Nd _ =>
                  obtain ⟨_, -, hlemit⟩ := Library.bind_ok_inv hlemit
                  obtain ⟨⟨_, _⟩, -, hlemit⟩ := Library.bind_ok_inv hlemit
                  simp only [Std.uncurry_apply_pair] at hlemit
                  obtain ⟨_, -, hlemit⟩ := Library.bind_ok_inv hlemit
                  exact (Prod.mk.inj (Library.ok_inj hlemit)).1.symm
              rw [hl2Pop, hNd]
              rfl
          exact ⟨hN.trans hMidN, by rw [hL, hRet2, hMidR]⟩
        · cases Library.ok_inj hemit
          exact ⟨hMidN, hMidR⟩
      | Ip iplan =>
        unfold tx.Stack.emit_ip at hemit
        dsimp only at hemit
        split at hemit
        · obtain ⟨⟨_, _⟩, -, hemit⟩ := Library.bind_ok_inv hemit
          simp only [Std.uncurry_apply_pair] at hemit
          obtain ⟨⟨_, _⟩, -, hemit⟩ := Library.bind_ok_inv hemit
          simp only [Std.uncurry_apply_pair] at hemit
          obtain ⟨⟨_, _⟩, -, hemit⟩ := Library.bind_ok_inv hemit
          simp only [Std.uncurry_apply_pair] at hemit
          obtain ⟨⟨l2, _⟩, hwrap, hemit⟩ := Library.bind_ok_inv hemit
          simp only [Std.uncurry_apply_pair] at hemit
          obtain ⟨_, -, hemit⟩ := Library.bind_ok_inv hemit
          obtain ⟨s1, hsync, hemit⟩ := Library.bind_ok_inv hemit
          have heq := (Prod.mk.inj (Library.ok_inj hemit)).1
          subst heq
          obtain ⟨hL, _, hN⟩ := sync_link_due_frame hsync
          exact ⟨hN.trans hMidN, by rw [hL, (link_wrap_work_le hwrap).2.2, hMidR]⟩
        · cases Library.ok_inj hemit
          exact ⟨hMidN, hMidR⟩

/-- Every `.Sent` step of `InterfaceOf.lower_step` strictly decreases `lowerDrainRank`. -/
theorem lower_step_sent_rank_lt
    {R MB : Usize} {D : Type}
    (driver : device.Device D) (now : time.Instant)
    {H : FictionetSpec.Ip.Host.Whole.Hosts}
    {c₀ : fictionet_layer_ip.Config}
    {e4 : List fictionet_layer_ip.Cidr4}
    {g4 : List U32} {g6 : List U128}
    {ct : FictionetSpec.Ip.Host.Whole.State → Prop}
    {s next : Stack R MB} {dev nextDev : D}
    (retransPos : 0 < s.link.nd.retrans_ms.val)
    (ipLive : IpLive H c₀ e4 g4 g6 ct s.ip)
    (step : iface.egress.InterfaceOf.lower_step driver s now dev = ok (.Sent, next, nextDev)) :
    lowerDrainRank next < lowerDrainRank s := by
  unfold iface.egress.InterfaceOf.lower_step at step
  obtain ⟨⟨plan, mid⟩, hprep, step⟩ := Library.bind_ok_inv step
  simp only [Std.uncurry_apply_pair] at step
  cases plan with
  | none =>
    cases Library.ok_inj step
  | some lowerStep =>
    have hPrep := prepare_lower_spec ipLive hprep
    change iface.egress.InterfaceOf.lower_send driver mid now dev lowerStep = _ at step
    unfold iface.egress.InterfaceOf.lower_send at step
    obtain ⟨len, hflen, step⟩ := Library.bind_ok_inv step
    obtain ⟨⟨lent, back⟩, hlent, step⟩ := Library.bind_ok_inv step
    simp only [Std.uncurry_apply_pair] at step
    cases lent with
    | none => cases Library.ok_inj step
    | some buf =>
      have hbufGe : len ≤ buf.len := by
        unfold iface.egress.lent at hlent
        obtain ⟨⟨o, _⟩, -, hlent⟩ := Library.bind_ok_inv hlent
        simp only [Std.uncurry_apply_pair] at hlent
        cases o with
        | none => cases Library.ok_inj hlent
        | some b =>
          dsimp only at hlent
          by_cases hge : b.len ≥ len
          · rw [ite_eq_left hge] at hlent
            have hbEq := Option.some.inj (Prod.mk.inj (Library.ok_inj hlent)).1
            subst hbEq; exact hge
          · rw [ite_eq_right hge] at hlent
            cases Library.ok_inj hlent
      obtain ⟨⟨final, out⟩, hemit, step⟩ := Library.bind_ok_inv step
      simp only [Std.uncurry_apply_pair] at step
      obtain ⟨_, -, step⟩ := Library.bind_ok_inv step
      have hfinalEq := (Prod.mk.inj (Prod.mk.inj (Library.ok_inj step)).2).1
      subst hfinalEq
      cases hPrep with
      | @link lplan lPre hd hMidN hEffPre hRetPre hWorkPre hIpLe hLinkPrep hPlanLen hPlanBnd =>
        unfold tx.LowerStep.frame_len at hflen
        cases Library.ok_inj hflen
        unfold tx.Stack.emit_lower tx.Stack.emit_link at hemit
        have hcond : ((lplan.len <= lplan.frame_len) && (lplan.frame_len <= Slice.len buf)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hPlanBnd, hbufGe⟩
        dsimp only at hemit
        rw [ite_eq_left hcond] at hemit
        obtain ⟨⟨sl, _⟩, -, hemit⟩ := Library.bind_ok_inv hemit
        simp only [Std.uncurry_apply_pair] at hemit
        obtain ⟨⟨l2, _⟩, hlemit, hemit⟩ := Library.bind_ok_inv hemit
        simp only [Std.uncurry_apply_pair] at hemit
        obtain ⟨ip2, hprog, hemit⟩ := Library.bind_ok_inv hemit
        obtain ⟨_, -, hemit⟩ := Library.bind_ok_inv hemit
        obtain ⟨s1, hsync, hemit⟩ := Library.bind_ok_inv hemit
        have heq := (Prod.mk.inj (Library.ok_inj hemit)).1
        subst heq
        obtain ⟨hL, hI, hN⟩ := sync_link_due_frame hsync
        rw [hMidN] at hlemit
        have hRetPosPre : 0 < lPre.nd.retrans_ms.val := by rw [hRetPre]; exact retransPos
        obtain ⟨hEmitLt, hNow2, _⟩ := link_emit_after_prepare_lowerLinkWork_lt hRetPosPre hLinkPrep hlemit
        rw [hEffPre] at hEmitLt hNow2
        have hEffFinal : lowerEffNow s1.last_now s1.link.now = lowerEffNow s.last_now s.link.now := by
          rw [hN, hMidN, hL, hNow2]
          exact lowerEffNow_idem s.last_now s.link.now
        have hIpFinal : IpLayerExpire.ipBurst (StackEffect.Tx.ipMem R MB) s1.ip ≤
            IpLayerExpire.ipBurst (StackEffect.Tx.ipMem R MB) s.ip := by
          rw [hI, ip_lower_progress_burst_eq hprog]
          exact hIpLe
        unfold lowerDrainRank
        rw [hEffFinal, hL]
        dsimp only
        have hLinkLt : lowerLinkWork (lowerEffNow s.last_now s.link.now) l2 <
            lowerLinkWork (lowerEffNow s.last_now s.link.now) s.link :=
          Nat.lt_of_lt_of_le hEmitLt hWorkPre
        omega
      | @ip iplan hd hMidN hEffMid hRetMid hLinkMid hIpPrep hPlanTot hPlanBnd =>
        unfold tx.LowerStep.frame_len at hflen
        cases Library.ok_inj hflen
        unfold tx.Stack.emit_lower tx.Stack.emit_ip at hemit
        have hcond : (((iplan.link_len <= iplan.total) && (iplan.total <= iplan.frame_len)) &&
            (iplan.frame_len <= Slice.len buf)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hPlanBnd, hbufGe⟩
        dsimp only at hemit
        rw [ite_eq_left hcond] at hemit
        obtain ⟨⟨body, _⟩, hslice, hemit⟩ := Library.bind_ok_inv hemit
        simp only [Std.uncurry_apply_pair] at hemit
        have hbodyLen : body.length = hd.len.val := by
          have hle : iplan.total.val ≤ buf.length := by
            have h1 : iplan.total.val ≤ iplan.frame_len.val := hPlanBnd.2
            have h2 : iplan.frame_len.val ≤ buf.len.val := hbufGe
            have h3 : buf.len.val = buf.length := by simp [Slice.len, Slice.length]
            omega
          obtain ⟨range, _, rangeRun, rangeVal, _⟩ :=
            Machines.Calls.index_range_mut buf iplan.link_len iplan.total ⟨hPlanBnd.1, hle⟩
          have hbodyEq : body = range :=
            (Prod.mk.inj (Library.ok_inj (hslice.symm.trans rangeRun))).1
          subst hbodyEq
          simp only [Slice.length, rangeVal, List.slice, List.length_take, List.length_drop]
          have hlenEq : buf.val.length = buf.length := rfl
          omega
        obtain ⟨⟨ip2, _⟩, hipEmit, hemit⟩ := Library.bind_ok_inv hemit
        simp only [Std.uncurry_apply_pair] at hemit
        obtain ⟨⟨_, _⟩, -, hemit⟩ := Library.bind_ok_inv hemit
        simp only [Std.uncurry_apply_pair] at hemit
        obtain ⟨⟨l2, _⟩, hwrap, hemit⟩ := Library.bind_ok_inv hemit
        simp only [Std.uncurry_apply_pair] at hemit
        obtain ⟨_, -, hemit⟩ := Library.bind_ok_inv hemit
        obtain ⟨s1, hsync, hemit⟩ := Library.bind_ok_inv hemit
        have heq := (Prod.mk.inj (Library.ok_inj hemit)).1
        subst heq
        obtain ⟨hL, hI, hN⟩ := sync_link_due_frame hsync
        rw [hMidN] at hipEmit hwrap
        have hIpLt := ip_emit_after_prepare_burst_lt ipLive hIpPrep hbodyLen hipEmit
        obtain ⟨hWrapLe, hWrapEff, _⟩ := link_wrap_work_le hwrap
        rw [hEffMid] at hWrapLe hWrapEff
        have hEffFinal : lowerEffNow s1.last_now s1.link.now = lowerEffNow s.last_now s.link.now := by
          rw [hN, hMidN, hL]
          exact hWrapEff
        unfold lowerDrainRank
        rw [hEffFinal, hL, hI]
        dsimp only
        have hLinkLe := hWrapLe.trans hLinkMid
        omega

/-- Discharge `LowerDrain` from one-step `lower_step` totality and preservation
using well-founded induction on `lowerDrainRank`. -/
theorem lower_drain_of_step_progress
    {R MB : Usize} {D : Type}
    (driver : device.Device D) (now : time.Instant)
    {H : FictionetSpec.Ip.Host.Whole.Hosts}
    {c₀ : fictionet_layer_ip.Config}
    {e4 : List fictionet_layer_ip.Cidr4}
    {g4 : List U32} {g6 : List U128}
    {ct : FictionetSpec.Ip.Host.Whole.State → Prop}
    {live : Stack R MB → D → Prop}
    (retransPos : ∀ s dev, live s dev → 0 < s.link.nd.retrans_ms.val)
    (ipLive : ∀ s dev, live s dev → IpLive H c₀ e4 g4 g6 ct s.ip)
    (stepOk : ∀ s dev, live s dev →
      ∃ answer next nextDev,
        iface.egress.InterfaceOf.lower_step driver s now dev = ok (answer, next, nextDev) ∧
        live next nextDev)
    {s : Stack R MB} {dev : D} (before : Bool) (initial : live s dev) :
    ∃ stack dev' continues changed,
      LowerDrain driver now s dev before stack dev' continues changed ∧
      live stack dev' := by
  have hrec : ∀ (k : Nat) (s : Stack R MB) (dev : D) (before : Bool),
      lowerDrainRank s = k → live s dev →
      ∃ stack dev' continues changed,
        LowerDrain driver now s dev before stack dev' continues changed ∧ live stack dev' := by
    intro k
    refine Nat.strongRecOn k ?_
    intro k ih s dev before hrank hlive
    obtain ⟨answer, next, nextDev, hstep, hnext⟩ := stepOk s dev hlive
    cases answer with
    | Nothing => exact ⟨next, nextDev, true, before, .idle hstep, hnext⟩
    | Retry => exact (lower_step_not_retry driver now s next dev nextDev hstep).elim
    | Full => exact ⟨next, nextDev, false, before, .blocked hstep, hnext⟩
    | Sent =>
      have hlt : lowerDrainRank next < k := by
        rw [← hrank]
        exact lower_step_sent_rank_lt driver now (retransPos s dev hlive) (ipLive s dev hlive) hstep
      obtain ⟨stack, dev', continues, changed, hrest, hfinal⟩ :=
        ih (lowerDrainRank next) hlt next nextDev true rfl hnext
      exact ⟨stack, dev', continues, changed, .sent hstep hrest, hfinal⟩
  exact hrec (lowerDrainRank s) s dev before rfl initial

/-- Direct discharge of `PollEgressProgress.EgressCalls.lower` from one-step
`lower_step` totality and preservation on `EgressState`. -/
theorem egressCalls_lower_of_step_progress
    {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
    (driver : device.Device D) (now : time.Instant)
    {H : FictionetSpec.Ip.Host.Whole.Hosts}
    {c₀ : fictionet_layer_ip.Config}
    {e4 : List fictionet_layer_ip.Cidr4}
    {g4 : List U32} {g6 : List U128}
    {ct : FictionetSpec.Ip.Host.Whole.State → Prop}
    {live : EgressState R MB D TM UM TE UE B G C O U P Rows Addr → Prop}
    (retransPos : ∀ st, live st → 0 < st.ifaceState.stack.link.nd.retrans_ms.val)
    (ipLive : ∀ st, live st → IpLive H c₀ e4 g4 g6 ct st.ifaceState.stack.ip)
    (stepOk : ∀ st, live st →
      ∃ answer next nextDev,
        iface.egress.InterfaceOf.lower_step driver st.ifaceState.stack now st.dev =
          ok (answer, next, nextDev) ∧
        live { st with ifaceState := { st.ifaceState with stack := next }, dev := nextDev })
    (start : EgressState R MB D TM UM TE UE B G C O U P Rows Addr)
    (before : Bool) (initial : live start) :
    ∃ stack dev continues changed,
      LowerDrain driver now start.ifaceState.stack start.dev before stack dev continues changed ∧
      live { start with ifaceState := { start.ifaceState with stack }, dev } :=
  lower_drain_of_step_progress driver now
    (live := fun s d => live { start with ifaceState := { start.ifaceState with stack := s }, dev := d })
    (fun _ _ h => retransPos _ h)
    (fun _ _ h => ipLive _ h)
    (fun _ _ h => stepOk _ h)
    before initial

#print axioms topRel_retrans_pos
#print axioms disabledV6EthRel_retrans_pos
#print axioms bareIpRel_retrans_pos
#print axioms lower_step_keeps_last_now
#print axioms lower_step_sent_rank_lt
#print axioms lower_drain_of_step_progress
#print axioms egressCalls_lower_of_step_progress

end StackGlue.Poll
