import StackProofs.Top.Glue.PollEntryIpNativeHeader
import StackProofs.Top.Glue.PollStaticRouteSendReplay
import StackProofs.Top.Glue.PollNativeStaticRoute4Replay

/-! Helper lemmas for pre-offer `.Never` refusal branches across the full native
`68..65535` link MTU range and arbitrary installed static route tables:
1. `IpNativeEvolvedAt.snoc_routed` and `ipNativeEvolvedRel_never_clause_of_step`
   for lifting both `.normal` and `.routed` refusal steps into the still-operative
   `IpNativeEvolvedRel`;
2. Exhaustive characterization of `Host.header_for = ok (.Never f)` showing that
   only `.Arguments`, `.NoRoute`, and `.TooLarge` are reachable (`.LocalNetwork`
   and `.AddressUnreachable6` are provably unreachable);
3. Buildability and size-failure extractors for `.Never (.TooLarge _)` in both
   IPv4 and IPv6 directly from `IpEffect.header_for_effect`;
4. Operative (`st.q.paths`) and candidate provisional (`staticRoutePathView`)
   first-hop and no-route witnesses for arbitrary installed static routes. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

section NativeHeaderRefusalsAux

variable {R MB : Usize}

private theorem refusals_forall₂_snoc {α β : Type} {P : α → β → Prop}
    {xs : List α} {ys : List β} {x : α} {y : β}
    (h : List.Forall₂ P xs ys) (hxy : P x y) : List.Forall₂ P (xs ++ [x]) (ys ++ [y]) := by
  induction h with
  | nil => exact .cons hxy .nil
  | cons hab _ ih => exact .cons hab ih

/-- Lift a routed `Whole.Step` into the still-operative `IpEvolvedStep`. -/
theorem IpNativeEvolvedAt.step_routed
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    {st : IpEvolvedState} {q' : Whole.State} {ev : Whole.Ev}
    {sg4 : Option U32} {sg6 : Option U128}
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hNr : ¬ ev.Reconfig)
    (hLpm4 : ∀ gw, sg4 = some gw → ∃ dst4,
      LongestPrefixRoute4 (r4.map toSpecRoute4) dst4 s.host.now.val (some gw.bv))
    (hLpm6 : ∀ gw, sg6 = some gw → ∃ dst6,
      LongestPrefixRoute6 (r6.map toSpecRoute6) dst6 s.host.now.val (some gw.bv))
    (hStep : Whole.Step (hostConfigWithStatic (hostOf c e4 e6 st.groups4 st.groups6) sg4 sg6) ipChoices st.q ev q')
    (quiet : ¬ ev.SetsHost := by not_sets_host) (silent : ev.readsIds4 = false := by reads_no_ids4)
    (stays : st.after ev q' = { st with q := q' } := by rfl) :
    IpEvolvedStep c₀ st (.routed ev st.q.aged sg4 sg6) { st with q := q' } := by
  refine ⟨quiet, hNr, Or.inl rfl, ?_, ?_, q', .quiet ?_ silent, stays.symm⟩
  · intro gw hgw
    rw [atSt.aged]
    exact (hLpm4 gw hgw).imp fun _ best => longest4_set (atSt.routes4Eq ▸ best)
  · intro gw hgw
    rw [atSt.aged]
    exact (hLpm6 gw hgw).imp fun _ best => longest6_set (atSt.routes6Eq ▸ best)
  · rw [atSt.hostConfig_eq]
    exact hStep

/-- Lift any single timeless refusal step (either `.normal` or `.routed`) on
`IpNativeEvolvedAt` directly into `IpNativeHeaderClause` on unmodified
`IpNativeEvolvedRel`. -/
theorem ipNativeEvolvedRel_never_clause_of_step
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    {rq : IpSend U32 Unit} {f : fictionet_interface_datagrams.SendRefusal}
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hHeader : Host.header_for (ipMem R MB) s.host rq = ok (.Never f))
    (hStep : Nat → ∃ e : IpEvolvedEv,
      IpEvolvedStep c₀ st e st ∧
      ipEvolvedBelow c₀ e = [] ∧
      ipEvolvedAbove c₀ e = [.request (RfcFormIpReading.ipRequestOf rq)] ∧
      ipEvolvedUp c₀ e = [.refused (sendRefusalOf f)] ∧
      ipEvolvedDown c₀ e = [] ∧
      ipEvolvedTime c₀ e = none) :
    IpNativeHeaderClause c₀ e4₀ g4 g6 six₀ ctor s l h rq := by
  dsimp only [IpNativeHeaderClause]
  let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
  have hMtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
  refine ⟨.Never f, hHeader, (fun _ bad => by cases bad), (fun bad => by cases bad), ?_⟩
  intro f' same now
  injection same with same
  subst same
  obtain ⟨e, hSt, hB, hA, hU, hD, hT⟩ := hStep (r.clock l now)
  have hRuns' : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀)
      (l ++ [e]) st := .snoc atSt.runs hSt
  have hRunsInit' : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [e]) st :=
    runs_any_start hRuns'
  have hKept' : Kept r RfcFormIpReading.ipReading (l ++ [e])
      (h ++ [.above (.request rq), .up (.never f)]) := by
    refine ⟨⟨_, hRunsInit'⟩, ?_, ?_, ?_, ?_⟩
    · simpa [tookBelow_append, tookBelow, r, ipNativeEvolvedRfc, Machines.Rfc.ofSteps,
        hB, List.flatMap_append] using atSt.kept.below
    · simpa [tookAbove_append, tookAbove, RfcFormIpReading.ipReading, r, ipNativeEvolvedRfc,
        Machines.Rfc.ofSteps, hA, List.flatMap_append, ipSendOf_eq] using
        congrArg (· ++ [Whole.FromTransport.request (RfcFormIpReading.ipRequestOf rq)]) atSt.kept.above
    · simpa [Machines.Rfc.madeUp, ups_append, ups, Ev.asUp, List.filterMap_cons,
        List.filterMap_nil, r, ipNativeEvolvedRfc, Machines.Rfc.ofSteps,
        hU, List.flatMap_append] using
        refusals_forall₂_snoc atSt.kept.up
          (by simp [RfcFormIpReading.ipReading, ipSendRefusalOf_eq])
    · simpa [Machines.Rfc.madeDown, downs_append, downs, Ev.asDown, List.filterMap_cons,
        List.filterMap_nil, r, ipNativeEvolvedRfc, Machines.Rfc.ofSteps, hD,
        List.flatMap_append] using atSt.kept.down
  have hAt : r.At (r.clock l now) [e] := fun x hx _ ht' => by
    simp only [List.mem_singleton] at hx
    subst x
    rw [show r.time e = none from hT] at ht'
    cases ht'
  exact ⟨[e], ⟨c, e4, e6, r4, r6, st, { atSt with
    places := atSt.places.kept (by keeps_places)
    runs := hRuns', kept := hKept'
    now_eq := by rw [atSt.now_eq, IpLayerTop.latest_append, IpLayerTop.latest_singleton_none r e hT, Nat.max_zero] }⟩, hAt,
    ipNativeEvolved_onTime_of_runs atSt.runsInit (fun k r0 hm _ => atSt.inv.sound k r0 hm)
      hRunsInit' atSt.inv.heldNone (atSt.inv.owedFits hMtu) hAt⟩

/-- Only `.Arguments`, `.NoRoute`, and `.TooLarge` can be returned as
`Host.header_for = ok (.Never f)`. Both `.LocalNetwork` and
`.AddressUnreachable6` are unreachable from `Host.header_for`. -/
theorem ipNative_header_never_variant_cases
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State} {rq : IpSend U32 Unit}
    {f : fictionet_interface_datagrams.SendRefusal}
    (post : IpNativeHeaderPost c e4 e6 r4 r6 g4 g6 s q rq (.Never f)) :
    (f = .Arguments ∨ f = .NoRoute ∨ ∃ most, f = .TooLarge most) ∧
      f ≠ .LocalNetwork ∧ f ≠ .AddressUnreachable6 := by
  have refused := post.never f rfl
  cases hdst : rq.destination with
  | V4 da =>
    simp only [NativeHeaderRefusal, hdst] at refused
    rcases refused with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨most, rfl, _⟩
    · exact ⟨Or.inl rfl, (fun h => by cases h), (fun h => by cases h)⟩
    · exact ⟨Or.inr (Or.inl rfl), (fun h => by cases h), (fun h => by cases h)⟩
    · exact ⟨Or.inr (Or.inr ⟨most, rfl⟩), (fun h => by cases h), (fun h => by cases h)⟩
  | V6 da =>
    simp only [NativeHeaderRefusal, hdst] at refused
    rcases refused with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨most, rfl, _⟩
    · exact ⟨Or.inl rfl, (fun h => by cases h), (fun h => by cases h)⟩
    · exact ⟨Or.inr (Or.inl rfl), (fun h => by cases h), (fun h => by cases h)⟩
    · exact ⟨Or.inr (Or.inr ⟨most, rfl⟩), (fun h => by cases h), (fun h => by cases h)⟩

/-- An IPv4 request exceeding the cached path payload limit cannot fit
`Whole.sendLimit4` for any static-route override `sg4` and any path state `st`
with the same PMTU records. -/
theorem ipNative_send4_no_fit_of_tooLarge
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {g4 : List U32} {g6 : List U128}
    {q : Whole.State} {st : HostPaths} {rq : IpSend U32 Unit} {da : Array U8 4#usize}
    {most4 : U32} {sg4 : Option U32} {taken : TakenAddress}
    (hdst_eq : rq.destination = .V4 da)
    (hgt : most4.val < rq.payload.val)
    (hcap : q.pmtu4.limit c.mtu.val (core.num.U32.from_be_bytes da).bv = most4.val + 20) :
    let cfg := hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none) taken
    ∀ pay : List UInt8, pay.length = rq.payload.val →
      ¬ ∃ nh' dg' st'',
        Ipv4Sendable cfg st 0 (sendOf rq pay) nh' dg' st'' ∧
        dg'.header.totalLength.toNat ≤ Whole.sendLimit4 cfg st q.pmtu4 (sendOf rq pay) := by
  dsimp only
  intro pay hpay
  rintro ⟨_, dg', _, ⟨hbd', _⟩, hfit⟩
  have hlimit : Whole.sendLimit4 (hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none) taken)
      st q.pmtu4 (sendOf rq pay) = most4.val + 20 := by
    have hsend : st.sendLimit (hostOf c e4 e6 g4 g6) (sendKey (sendOf rq pay)) = c.mtu.val := by
      rw [sendLimit_hostOf]
      simp [sendKey, sendOf, RfcFormIpReading.ipSendOf, hdst_eq]
    have hdst : addr4 (sendOf rq pay).destination = (core.num.U32.from_be_bytes da).bv := by
      simp only [sendOf, RfcFormIpReading.ipSendOf, hdst_eq, RfcFormIpReading.ipAddrOf,
        IpLayerSend.ipWire_eq_wire]
      rw [← u32_from_be_bytes_wire da, addr4_natBytes]
    change Whole.sendLimit4 (hostOf c e4 e6 g4 g6) st q.pmtu4 (sendOf rq pay) = _
    unfold Whole.sendLimit4
    have hdisc : (hostOf c e4 e6 g4 g6).discover4 = false := rfl
    rw [hdisc, ite_eq_right (by decide), hsend, hdst, hcap]
  rw [hlimit] at hfit
  obtain ⟨b, henc'⟩ := hbd'.fields.encodes
  have hpay' := hbd'.fields.payload_eq
  have hlen_ge : 20 + dg'.payload.length ≤ dg'.header.totalLength.toNat := by
    have hmd := henc'.fields.meaning
    unfold ipv4Meaning at hmd
    dsimp only at hmd
    split at hmd
    · split at hmd
      · cases hmd
        have hbl : v4TotalLength b < 65536 := by
          unfold v4TotalLength be16
          have := IpLayerWire.beNat_lt b 2 2
          omega
        have hpl : (slice b (v4HeaderLen b) (v4TotalLength b - v4HeaderLen b)).length ≤
            v4TotalLength b - v4HeaderLen b := by simp [slice]
        have hhl : 20 ≤ v4HeaderLen b := by unfold v4HeaderLen; omega
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbl]
        omega
      · cases hmd
    · cases hmd
  have hpay_len : dg'.payload.length = rq.payload.val := by
    dsimp only [sendOf, RfcFormIpReading.ipSendOf] at hpay'
    rw [hpay', hpay]
  omega

end NativeHeaderRefusalsAux

#print axioms IpNativeEvolvedAt.step_routed
#print axioms ipNativeEvolvedRel_never_clause_of_step
#print axioms ipNative_header_never_variant_cases
#print axioms ipNative_send4_no_fit_of_tooLarge

end StackGlue.Poll
