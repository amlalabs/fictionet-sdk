import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalHistory
import StackProofs.Top.Glue.PollNativeUnifiedIpRel
import StackProofs.Top.Glue.PollNativeRoutedLiftOps
import StackProofs.Top.Glue.PollNativeRoutedLiftPreparedOps
import StackProofs.Top.Glue.PollNetTraceStepQuietIpCore

/-! Native path calls recorded on the unified routed relation. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerPmtu IpLayerPathReport IpLayerV4 IpLayerV6 IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerSix IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

section UnifiedIpCoreOps

variable {R MB : Usize}

theorem ipNativeUnifiedRel_call_maxSizes_quiet
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l₀ l : List IpNativeRoutedEv} {h : List IpEv}
    (now : U64) (query : U32 × U32 × U8)
    (rel : IpQuietFrom (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s l h) :
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    ∃ ans es, Ip.max_sizes4 (ipMem R MB) s now query = ok ans ∧
      IpQuietFrom (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s (l ++ es)
        (h ++ [.above (.call (.maxSizes query)), .up (.answer (.sizes ans))]) ∧
      r.At (r.clock l now) es ∧ Machines.Calls.OnTime r l es (r.clock l now) (r.clock l now) := by
  intro r
  obtain ⟨⟨c, e4, e6, r4, r6, st, atSt⟩, htail⟩ := rel
  obtain ⟨ans, hans, hstep⟩ :=
    ipNativeRoutedInv_max_sizes4 now query atSt.inv atSt.aged
  let ev : IpNativeRoutedEv :=
    .evolved (.normal (.maxSizes ⟨false, natBytes 4 query.1.val, natBytes 4 query.2.1.val, query.2.2.val⟩
      ans.1.val ans.2.val))
  have ids := CountedRun.one (c₀ := c₀) (i' := IpLayerId4.hostIds s.host)
    (atSt.step_normal hstep (by simp [Whole.Ev.Reconfig])) (.still rfl)
  have hAt : r.At (r.clock l now) [ev] := fun x hx _ ht => by
    simp only [List.mem_singleton] at hx; subst hx; cases ht
  have after := atSt.of_routed_suffix (xs := [.above (.call (.maxSizes query)), .up (.answer (.sizes ans))]) ids
    (atSt.hops_after ids.runs) atSt.inv (.refl _) rfl rfl rfl atSt.v6_entries
    (by rw [atSt.now_eq, IpLayerTop.latest_append, latest_singleton_none _ _ rfl, Nat.max_zero])
    atSt.aged rfl rfl (.cons ⟨rfl, rfl⟩ .nil) .nil
  exact ⟨ans, [ev], hans, ⟨⟨c, e4, e6, r4, r6, _, after⟩, htail.snoc (by simp [ev, IpEvQuiet])⟩, hAt,
    atSt.onTime after hAt⟩

theorem ipNativeUnifiedRel_call_maxSizes
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv}
    (now : U64) (query : U32 × U32 × U8)
    (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    ∃ ans es, Ip.max_sizes4 (ipMem R MB) s now query = ok ans ∧
      IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s (l ++ es)
        (h ++ [.above (.call (.maxSizes query)), .up (.answer (.sizes ans))]) ∧
      r.At (r.clock l now) es ∧ Machines.Calls.OnTime r l es (r.clock l now) (r.clock l now) := by
  obtain ⟨ans, es, hcall, hrel, hAt, hOn⟩ := ipNativeUnifiedRel_call_maxSizes_quiet now query ⟨rel, .refl⟩
  exact ⟨ans, es, hcall, hrel.1, hAt, hOn⟩

theorem ipNativeUnifiedRel_call_pathTooBig_quiet
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l₀ l : List IpNativeRoutedEv} {h : List IpEv}
    (now : U64) (t : fictionet_interface_datagrams.TooBig)
    (rel : IpQuietFrom (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s l h) :
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    ∃ s' es, Ip.path_too_big (ipMem R MB) s now t = ok s' ∧
      IpQuietFrom (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s' (l ++ es)
        (h ++ [.above (.call (.pathTooBig t)), .up (.answer .taken)]) ∧
      r.At (r.clock l now) es ∧ Machines.Calls.OnTime r l es (r.clock l now) (r.clock l now) := by
  intro r
  obtain ⟨⟨c, e4, e6, r4, r6, st, atSt⟩, htail⟩ := rel
  have hclk : r.clock l now = max (min now.val (U64.max - 1)) s.host.now.val := by
    simp only [Machines.Rfc.clock, Machines.callTime, r, atSt.now_eq]
  obtain ⟨eff, _, htickPost⟩ := host_tick_val (ipMem R MB) s.host now
  have htick_ok := htickPost.run
  have heff_v : eff.val = max s.host.now.val (min now.val (U64.max - 1)) := htickPost.eff_val
  have htick_eq := htickPost.host_eq; subst htick_eq
  have heff_ge : s.host.now.val ≤ eff.val := by omega
  have heff_clk : eff.val = r.clock l now := by rw [hclk, heff_v]; omega
  have hnowMax : s.host.now.val < U64.max := atSt.inv.nowBelowMax
  have hinvT := atSt.inv.with_now heff_ge (by omega)
  have hnowT : min now.val (U64.max - 1) ≤ eff.val := by omega
  obtain ⟨k4, k6, qa, hStepA, hInvA, hShapeA⟩ :=
    hinvT.age_step eff.val (by rw [atSt.aged]; exact heff_ge) (le_refl _)
  have htickT : Host.tick (ipMem R MB) { s.host with now := eff } now =
      ok (eff, { s.host with now := eff }) := by
    rw [host_tick_spec]
    have hng : ¬ (callNow now > eff) := fun hgt => by
      have h1 : eff.val < (callNow now).val := hgt; rw [callNow_val] at h1; omega
    simp [hng]
  have hsame : Ip.path_too_big (ipMem R MB) s now t =
      Ip.path_too_big (ipMem R MB) { s with host := { s.host with now := eff } } now t := by
    unfold Ip.path_too_big; rw [htick_ok, htickT]
  have hfam : ∃ s' q',
      Ip.path_too_big (ipMem R MB) { s with host := { s.host with now := eff } } now t = ok s' ∧
      s'.host.now = eff ∧ s'.host.ident4 = s.host.ident4 ∧
      Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices qa
        (.pathTooBig eff.val (RfcFormIpReading.ipReportOf t)) q' ∧
      IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 s' q' ∧
      q'.paths.routes = qa.paths.routes ∧ q'.reasm = qa.reasm ∧ q'.aged = qa.aged ∧
      redirOf s'.host = redirOf s.host := by
    cases hdest : t.destination with
    | V4 d => exact ipNativeRoutedInv_path_report_v4 now t d hdest hInvA (by rw [hShapeA]) hnowT
    | V6 d => exact ipNativeRoutedInv_path_report_v6 now t d hdest hInvA (by rw [hShapeA]) hnowT
  obtain ⟨s', q', hrunT, hnow', hident', hStepP, hInv', hroutes', hreasm', haged', hRedir'⟩ := hfam
  have hrun : Ip.path_too_big (ipMem R MB) s now t = ok s' := hsame.trans hrunT
  let eva : IpNativeRoutedEv := .evolved (.normal (.age eff.val k4 k6))
  let evp : IpNativeRoutedEv := .evolved (.normal (.pathTooBig eff.val (RfcFormIpReading.ipReportOf t)))
  have hHostA : ({ st with q := qa } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 :=
    (IpEvolvedState.hostConfig_of_now (q := st.q) (q' := qa) (by rw [hShapeA]) (by rw [hShapeA])
      (by rw [hShapeA]) (by rw [hShapeA])).trans atSt.hostConfig_eq
  have ids := (CountedRun.one (c₀ := c₀) (atSt.step_normal hStepA (by simp [Whole.Ev.Reconfig]))
    (.silent rfl (IpLayerId4.hostIds_idle (host' := s'.host) hident' (by rw [hnow']; exact heff_ge)))).snoc
    (ev := evp) (st' := { st with q := q' }) ⟨(IpEvolvedStep.normal id q' (by simp [Whole.Ev.Reconfig]) (by
      change Whole.Step (({ st with q := qa } : IpEvolvedState).hostConfig c₀) ipChoices qa _ q'
      rw [hHostA]; exact hStepP)), IpEvolvedEv.noEnd4 rfl⟩ (.still rfl)
  have hRoutesEq : q'.paths.routes = st.q.paths.routes := by
    rw [hroutes', hShapeA]
  have hAt : r.At (r.clock l now) [eva, evp] := by
    intro x hx tx htx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> (
      change some eff.val = some tx at htx; injection htx with htx; omega)
  have after := atSt.of_routed_suffix (xs := [.above (.call (.pathTooBig t)), .up (.answer .taken)]) ids
    (atSt.hops_after ids.runs) hInv' (by same_settled) (by keeps_limit4) hRedir' hRoutesEq
    (by rw [hreasm', hShapeA]; exact atSt.v6_entries)
    (by
      rw [IpLayerTop.latest_append, ← atSt.now_eq, hnow']
      change eff.val = max s.host.now.val (max eff.val (max eff.val 0))
      omega)
    (by rw [haged', hShapeA, hnow']) rfl rfl (.cons trivial .nil) .nil
  exact ⟨s', [eva, evp], hrun, ⟨⟨c, e4, e6, r4, r6, _, after⟩,
    htail.append (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> simp [eva, evp, IpEvQuiet])⟩, hAt, atSt.onTime after hAt⟩

theorem ipNativeUnifiedRel_call_pathTooBig
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv}
    (now : U64) (t : fictionet_interface_datagrams.TooBig)
    (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    ∃ s' es, Ip.path_too_big (ipMem R MB) s now t = ok s' ∧
      IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es)
        (h ++ [.above (.call (.pathTooBig t)), .up (.answer .taken)]) ∧
      r.At (r.clock l now) es ∧ Machines.Calls.OnTime r l es (r.clock l now) (r.clock l now) := by
  obtain ⟨s', es, hcall, hrel, hAt, hOn⟩ := ipNativeUnifiedRel_call_pathTooBig_quiet now t ⟨rel, .refl⟩
  exact ⟨s', es, hcall, hrel.1, hAt, hOn⟩

theorem ipNativeUnifiedRel_call_spec_quiet
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l₀ l : List IpNativeRoutedEv} {h : List IpEv}
    (now : U64) (q : RfcFormIpReading.IpCall)
    (rel : IpQuietFrom (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s l h)
    (adm : (StackIpLessons.ipApi (ipMem R MB)).admits s q) :
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    ∃ a s' es, (StackIpLessons.ipApi (ipMem R MB)).call s now q = ok (a, s') ∧
      IpQuietFrom (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s' (l ++ es)
        (h ++ [.above (.call q), .up (.answer a)]) ∧
      r.At (r.clock l now) es ∧ Machines.Calls.OnTime r l es (r.clock l now) (r.clock l now) := by
  cases q with
  | maxSizes query =>
    obtain ⟨ans, es, hcall, hrel', hAt, hOn⟩ := ipNativeUnifiedRel_call_maxSizes_quiet now query rel
    exact ⟨.sizes ans, s, es, by simp [StackIpLessons.ipApi, IpLayerTop.ipTransportApi, hcall],
      hrel', hAt, hOn⟩
  | pathTooBig report =>
    obtain ⟨s', es, hcall, hrel', hAt, hOn⟩ := ipNativeUnifiedRel_call_pathTooBig_quiet now report rel
    exact ⟨.taken, s', es, by simp [StackIpLessons.ipApi, IpLayerTop.ipTransportApi, hcall],
      hrel', hAt, hOn⟩
  | acquiring _ | loopback _ | reassemblyTimeout _ | anyIp _ | gateway4 _ _ => exact False.elim adm

theorem ipNativeUnifiedRel_call_spec
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv}
    (now : U64) (q : RfcFormIpReading.IpCall)
    (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (adm : (StackIpLessons.ipApi (ipMem R MB)).admits s q) :
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    ∃ a s' es, (StackIpLessons.ipApi (ipMem R MB)).call s now q = ok (a, s') ∧
      IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es)
        (h ++ [.above (.call q), .up (.answer a)]) ∧
      r.At (r.clock l now) es ∧ Machines.Calls.OnTime r l es (r.clock l now) (r.clock l now) := by
  obtain ⟨a, s', es, hcall, hrel', hAt, hOn⟩ := ipNativeUnifiedRel_call_spec_quiet now q ⟨rel, .refl⟩ adm
  exact ⟨a, s', es, hcall, hrel'.1, hAt, hOn⟩

end UnifiedIpCoreOps

end StackGlue.Poll
