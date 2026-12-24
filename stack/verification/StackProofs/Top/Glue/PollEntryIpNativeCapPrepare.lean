import StackProofs.Top.Glue.PollEntryIpNativeCapPrepareStages

/-!
Native `Ip.prepare` specification over `IpNativeEmptyRoutesCapRel` across the
full `68..65535` device MTU range, preserving `host.six`, empty routes, and the
below-1280 zero-assigned IPv6 invariant.
-/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV4 IpLayerV6 IpLayerReassemble
open IpLayerFrontFitting IpLayerExpire IpLayerPmtu
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

section CapPrepare

variable {R MB : Usize}

private theorem cap_wire_injective : ∀ {a b : List U8}, wire a = wire b → a = b
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [wire, List.map_cons, List.cons.injEq] at h
    have hxy : x = y := UScalar.eq_of_val_eq (by simpa using congrArg UInt8.toNat h.1)
    rw [hxy, cap_wire_injective h.2]

private theorem cap_path_payload6_empty_clock
    (active : Slice Pmtu6) (link : U32) (d : U128) (t1 t2 expiry : U64)
    (hempty : active.length = 0) :
    path_payload6 active link d t1 expiry = path_payload6 active link d t2 expiry := by
  have his : core.slice.Slice.is_empty active = ok true := by
    unfold core.slice.Slice.is_empty; simp [hempty]
  unfold path_payload6; rw [his, bind_ok, bind_ok]; simp

private theorem cap_ipHeadFitsAt_of_same_first
    {q1 q2 : icmp.Icmp (IpArena R MB) (Std.Array Cidr4 4#usize) (Std.Array Cidr6 4#usize)
      (Std.Array routes.Route4 8#usize) (Std.Array routes.Route6 8#usize)
      (Std.Array reasm.Slot 4#usize) (Std.Array U8 R) (Std.Array icmp.Message 4#usize)
      (Std.Array U8 MB) (Std.Array PathMtu4 61#usize) (Std.Array Pmtu6 61#usize)}
    {active : Slice Pmtu6} {link : U32} {eff1 eff2 expiry : U64}
    {f : StackBoundary.Frame} {rest1 rest2 : List StackBoundary.Frame}
    (h1 : Owes (ipMem R MB) q1 (f :: rest1))
    (h2 : Owes (ipMem R MB) q2 (f :: rest2))
    (hFit : IpHeadFitsAt (ipMem R MB) q1 active link eff1 expiry)
    (hClock : eff1 = eff2 ∨ active.length = 0) :
    IpHeadFitsAt (ipMem R MB) q2 active link eff2 expiry := by
  rcases hFit with hlen0 | ⟨first1, _, hfirst1, hcheck1, _⟩
  · exfalso; have := h1.frames_len; rw [hlen0] at this; simp at this
  · obtain ⟨first1', hfb1', hw1⟩ := first_bytes_spec (ipMem R MB) q1 f rest1 h1
    obtain ⟨first2, hfb2, hw2⟩ := first_bytes_spec (ipMem R MB) q2 f rest2 h2
    have heq1 : first1' = first1 := Library.ok_inj (hfb1'.symm.trans hfirst1)
    subst heq1
    have hsame : first2 = first1' := Slice.ext first2 first1' (cap_wire_injective (hw2.trans hw1.symm))
    subst hsame
    obtain ⟨o2, hfront2, _, _⟩ := front_spec (ipMem R MB) q2 (f :: rest2) h2
    refine Or.inr ⟨first2, o2, hfb2, ?_, hfront2⟩
    rcases hClock with rfl | hlen
    · exact hcheck1
    · obtain ⟨ofix, hfix, _⟩ := ok_of_spec (Ipv6Write.ipv6_fixed_read Ipv6Walk.C first2)
      simp only [hfix, bind_ok] at hcheck1 ⊢
      cases ofix with
      | none => exact hcheck1
      | some v6 =>
        dsimp only at hcheck1 ⊢
        rw [← cap_path_payload6_empty_clock active link v6.destination eff1 eff2 expiry hlen]
        exact hcheck1



/-- Full native `Ip.prepare` specification over `IpNativeEmptyRoutesCapRel`
across the entire `68..65535` device MTU range. -/
theorem ipNativeEmptyRoutesCapRel_prepare_spec
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (now : U64)
    (rel : IpNativeEmptyRoutesCapRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (hClk : s.host.now.val ≤ callTime now) :
    let m := ipTakes R MB
    let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
    ∃ o s' es, m.LayerInst.prepare s now = ok (o, s') ∧
      IpNativeEmptyRoutesCapRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es) h ∧
      r.At (r.clock l now) es ∧
      (∀ hd, o = some hd →
        OnTime r l es (r.clock l now) (r.clock l now) ∧
        (1280 < s'.host.config.mtu.val → IpNativeCapPreparedFrameFits c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es) h)) ∧
      (o = none → OnTime r l es (r.clock l now + 1) (r.clock l now) ∧
        ((∃ s'', m.pull s' now = ok (.Nothing, s'')) →
          (∀ w : U64, m.LayerInst.wake s' = ok w → r.clock l now < w.val →
            ¬ r.Due (l ++ es) (r.clock l now)) ∧
          ∀ w : U64, m.LayerInst.wake s' = ok w → w.val = U64.max →
            r.Recoverable (l ++ es) (r.latest (l ++ es)) →
              QuietEnd true m s' (r.Finished (l ++ es)))) := by
  intro m r
  obtain ⟨⟨c, e4, e6, r4, r6, st, atSt⟩, hEmpty, hLowSix⟩ := rel
  have hr4 : r4 = [] := atSt.inv.shadowInv.routes4Take.symm.trans hEmpty.1
  have hr6 : r6 = [] := atSt.inv.shadowInv.routes6Take.symm.trans hEmpty.2
  subst hr4; subst hr6
  have hMtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
  have hcall_eq : (callNow now).val = callTime now := callNow_val now
  have hn_le : (callNow now).val ≤ U64.max - 1 := by rw [hcall_eq]; unfold callTime; omega
  have hclk : r.clock l now = (callNow now).val := by
    simp only [Machines.Rfc.clock, r, ← atSt.now_eq, ← hcall_eq]; omega
  have hmax64 : core.num.U64.MAX.val = U64.max := by simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
  obtain ⟨o, s3, st1, st2, E, sp⟩ := ipNativeCapEmptyRoutes_prepare_stages now atSt hClk
  obtain ⟨es, st_fin, hAtFin, hAt_es, hFinOwed, hFinReasm⟩ :=
    atSt.timed_tail hClk { sp with limits := (ip_prepare_keeps_six_fit sp.prep_ok).2.1 }
  have hOnTime0 : OnTime r l es (r.clock l now) (r.clock l now) :=
    ipNativeEvolved_onTime_of_runs atSt.runsInit (fun k r0 hm _ => atSt.inv.shadowInv.sound k r0 hm)
      hAtFin.runsInit hAtFin.inv.shadowInv.heldNone
      (fun f hf => by rw [← hMtu]; exact hAtFin.inv.shadowInv.owedWire f hf) hAt_es
  have hEmpty3 : IpNativeEmptyRoutes s3 :=
    ⟨hAtFin.inv.shadowInv.routes4Take, hAtFin.inv.shadowInv.routes6Take⟩
  refine ⟨o, s3, es, sp.prep_ok, ⟨⟨c, e4, e6, [], [], st_fin, hAtFin⟩, hEmpty3,
    fun hLt => by rw [sp.six_eq]; exact hLowSix hLt⟩, hAt_es, ?_, ?_⟩
  · intro hd ho
    refine ⟨hOnTime0, fun hgt1280 => ?_⟩
    cases hq1 : st1.q.owed with
    | nil =>
      obtain ⟨extra, hextra_eq, hextra_le⟩ := sp.owed_extra
      rw [hq1, List.nil_append] at hextra_eq
      cases hq2 : st2.q.owed with
      | nil => have hnone := sp.o_nil_if_owed_nil hq2; rw [ho] at hnone; cases hnone
      | cons f rest =>
        have hf1280 : f.bytes.length ≤ 1280 := hextra_le f (by rw [← hextra_eq, hq2]; exact List.mem_cons_self)
        intro c' e4' e6' r4' r6' state' related' frame rest' hq' _
        obtain ⟨fb1, hfb1, hw1⟩ := first_bytes_spec (ipMem R MB) s3.host.icmp f rest (hq2 ▸ sp.inv3.shadowInv.owed)
        obtain ⟨fb2, hfb2, hw2⟩ := first_bytes_spec (ipMem R MB) s3.host.icmp frame rest' (hq' ▸ related'.inv.shadowInv.owed)
        have hfbEq : fb1 = fb2 := Library.ok_inj (hfb1.symm.trans hfb2)
        have hbytesEq : frame.bytes = f.bytes := by rw [← hw2, ← hfbEq, hw1]
        have hCfg' : s3.host.config = c' := related'.inv.shadowInv.cfgEq
        have hmtu' : 1280 < c'.mtu.val := by rwa [hCfg'] at hgt1280
        have hfits := related'.inv.shadowInv.paths.fitsCurrentLink6 (q := state'.q) (k := Whole.key6 frame.bytes) rfl
          (show frame.bytes.length ≤ min c'.mtu.val 1280 by rw [hbytesEq]; omega)
          related'.inv.shadowInv.pmax.mtu6_floor related'.inv.shadowInv.pmax.mtu6_le
        rw [related'.hostConfig_eq]; exact Nat.le_min.mp hfits
    | cons f rest =>
      obtain ⟨q1, entries, active, how1, hEnt3, hAct3, hFits1, hClock⟩ := sp.head_fit f rest hq1
      obtain ⟨extra, hextra_eq, _⟩ := sp.owed_extra
      have how2 : Owes (ipMem R MB) s3.host.icmp (f :: (rest ++ extra)) := by
        have h : Owes (ipMem R MB) s3.host.icmp st2.q.owed := sp.inv3.shadowInv.owed
        rw [hextra_eq, hq1, List.cons_append] at h; exact h
      have hFits3 : IpHeadFitsAt (ipMem R MB) s3.host.icmp active s3.host.payload_max.2
          s3.host.now s3.host.config.path_mtu_expiry_ms.2 :=
        cap_ipHeadFitsAt_of_same_first how1 how2 hFits1 hClock
      intro c' e4' e6' r4' r6' state' rel' frame rest' hq' hv6'
      exact ipNativeCapPreparedFrameFits_of_head_check hEnt3 hAct3 hFits3 rel' frame rest' hq' hv6'
  · intro _
    refine ⟨fun hrec => ?_, fun _ => ⟨fun _ _ _ hdue => hdue, fun w hw_ok hw_max hrec => ?_⟩⟩
    · have hrec1 := hOnTime0 hrec
      obtain ⟨hlog1, _⟩ := ipNativeEvolved_not_overdue_of_recoverable hAtFin.runsInit
        (fun k r0 hm _ => hAtFin.inv.shadowInv.sound k r0 hm) (r.clock l now) hrec1
      refine ipNativeEvolved_recoverable_of_not_overdue hAtFin.runsInit hlog1 hAtFin.inv.shadowInv.heldNone
        (fun f hf => by rw [← hMtu]; exact hAtFin.inv.shadowInv.owedWire f hf) (r.clock l now + 1) ?_
      rintro ⟨k0, r0, hm0, _, hlt0⟩
      have hnd := sp.not_due (k0, r0) (by rw [← hFinReasm]; exact hm0)
      dsimp only at hnd; rw [hclk] at hlt0; omega
    · obtain ⟨w0, hwk⟩ := ipNativeEvolvedInv_wake_native hAtFin.inv.shadowInv
      have hw0_real : m.LayerInst.wake s3 = ok w0 :=
        sixLim_transport_read (f := fun s0 => m.LayerInst.wake s0)
          (fun s0 x lim => ip_layer_wake_sixLim (ipMem R MB) s0 x lim) hwk.wake_eq
      rw [hw_ok, Result.ok.injEq] at hw0_real; subst hw0_real
      show QuietEnd true m s3 (r.Finished (l ++ es))
      by_cases hnil_q : st_fin.q.owed = []
      · have hlog1 := (ipNativeEvolved_not_overdue_of_recoverable hAtFin.runsInit
          (fun k r0 hm _ => hAtFin.inv.shadowInv.sound k r0 hm) (r.latest (l ++ es)) hrec).1
        exact Or.inl (ipNativeEvolved_finished_of_nil hAtFin.runsInit hlog1 hnil_q
          (hwk.max_idle hnil_q hw_max).1 hAtFin.inv.shadowInv.heldNone)
      · have hpos : 0 < U64.max := by simp [U64.max, U64.numBits]
        cases hret3 : s3.retry with
        | none =>
          exfalso
          by_cases hl : IpEffect.DeferredLive (withShadowSix s3 e6)
          · have := (hwk.owed_deferred hnil_q hret3 hl).2; omega
          · have := hwk.owed_zero hnil_q hret3 hl; omega
        | some _ =>
          obtain ⟨w1, hwk1⟩ := ipNativeEvolvedInv_wake_native (hAtFin.inv.shadowInv.with_retry core.num.U64.MAX none)
          have hz := hwk1.owed_zero hnil_q rfl (fun hl => hl.1 hmax64)
          have hw1_real : m.LayerInst.wake { s3 with deferred_at := core.num.U64.MAX, retry := none } = ok w1 :=
            sixLim_transport_read (fun s0 x lim => ip_layer_wake_sixLim (ipMem R MB) s0 x lim) hwk1.wake_eq
          exact Or.inr ⟨_, w1, IpEffect.ip_unblocked_effect (ipMem R MB) s3, hw1_real, by omega⟩

end CapPrepare

end StackGlue.Poll
