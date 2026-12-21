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

/-- Convert `IpLast6FreshAtPollClock` into `Last6Fresh` for the live IPv6
static route list. -/
theorem last6Fresh_of_pollClock {s : Stack R MB} {r6 : List routes.Route6}
    (ready : IpLast6FreshAtPollClock s) (hRoutes6 : liveRoutes6 s.ip = r6) :
    Last6Fresh r6 s.ip := by
  intro nonempty hasHop
  have live : liveRoutes6 s.ip ≠ [] := by rwa [hRoutes6]
  exact (ready.2 live).resolve_left hasHop

/-- Lift a routed `Whole.Step` into the still-operative `IpNativeEvolvedStep`. -/
theorem IpNativeEvolvedAt.step_routed
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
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
    (quiet : ¬ ev.SetsHost := by not_sets_host) :
    IpNativeEvolvedStep c₀ st (.routed ev st.q.aged sg4 sg6) { st with q := q' } := by
  refine ⟨quiet, hNr, Or.inl rfl, ?_, ?_, q', ?_, rfl⟩
  · intro gw hgw
    rw [atSt.routes4Eq, atSt.aged]
    exact hLpm4 gw hgw
  · intro gw hgw
    rw [atSt.routes6Eq, atSt.aged]
    exact hLpm6 gw hgw
  · rw [atSt.hostConfig_eq]
    exact hStep

/-- Lift any single timeless refusal step (either `.normal` or `.routed`) on
`IpNativeEvolvedAt` directly into `IpNativeHeaderClause` on unmodified
`IpNativeEvolvedRel`. -/
theorem ipNativeEvolvedRel_never_clause_of_step
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    {rq : IpSend U32 Unit} {f : fictionet_interface_datagrams.SendRefusal}
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hHeader : Host.header_for (ipMem R MB) s.host rq = ok (.Never f))
    (hStep : Nat → ∃ e : IpEvolvedEv,
      IpNativeEvolvedStep c₀ st e st ∧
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
  have hRuns' : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeEvolvedStep c₀)
      (l ++ [e]) st := .snoc atSt.runs hSt
  have hRunsInit' : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [e]) st :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩)
      hRuns'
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
  exact ⟨[e], ⟨c, e4, e6, r4, r6, st, {
    cfgBase := atSt.cfgBase, addrs4Eq := atSt.addrs4Eq
    routes4Eq := atSt.routes4Eq, routes6Eq := atSt.routes6Eq
    runs := hRuns', inv := atSt.inv, v6_entries := atSt.v6_entries, kept := hKept'
    now_eq := by rw [atSt.now_eq, IpLayerTop.latest_append, IpLayerTop.latest_singleton_none r e hT, Nat.max_zero]
    aged := atSt.aged }⟩, hAt,
    ipNativeEvolved_onTime_of_runs atSt.runsInit (fun k r0 hm _ => atSt.inv.sound k r0 hm)
      hRunsInit' atSt.inv.heldNone (fun f0 hf0 => by rw [← hMtu]; exact atSt.inv.owedWire f0 hf0) hAt⟩

/-- Only `.Arguments`, `.NoRoute`, and `.TooLarge` can be returned as
`Host.header_for = ok (.Never f)`. Both `.LocalNetwork` and
`.AddressUnreachable6` are unreachable from `Host.header_for`. -/
theorem ipNative_header_never_variant_cases
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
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

/-- An IPv4 header result other than Arguments has passed the native
source, destination, and hop-limit checks. -/
theorem ipNative_header_v4_arguments
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    {rq : IpSend U32 Unit} {sa da : Array U8 4#usize} {answer : layer.Sending (Frame U32) fictionet_interface_datagrams.SendRefusal}
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (hdst_eq : rq.destination = .V4 da) (hsrc_eq : rq.source = .V4 sa)
    (header : Host.header_for (ipMem R MB) s.host rq = ok answer)
    (allowed : answer ≠ .Never .Arguments) :
    let src32 := core.num.U32.from_be_bytes sa
    let dst32 := core.num.U32.from_be_bytes da
    (rq.hop_limit.getD c.hop_limit).val ≠ 0 ∧
    (SendSource4 c e4 r4 s.host.now rq src32 dst32) ∧
    dst32.val / 2 ^ 24 ≠ 0 ∧ dst32.val / 2 ^ 24 ≠ 127 := by
  have hrun := (IpEffect.header_for_effect (ipMem R MB) s.host rq answer).mp header
  set src32 := core.num.U32.from_be_bytes sa
  set dst32 := core.num.U32.from_be_bytes da
  have extractRoute :
      ∀ {top : U32}, IpEffect.Route4 (ipMem R MB) s.host rq top src32 dst32 answer →
        dst32.val / 2 ^ 24 ≠ 0 ∧ dst32.val / 2 ^ 24 ≠ 127 := by
    intro top hroute
    cases hroute with
    | badDestination _ _ => exact (allowed rfl).elim
    | routed hdt hne0 hne127 _ _ _ =>
      obtain ⟨d24, hd24, hd24v⟩ := ok_of_spec (show dst32 >>> 24#i32 ⦃ r => r.val = dst32.val / 2 ^ 24 ⦄ by
        step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
      have hsame : _ = d24 := Library.ok_inj (hdt.symm.trans hd24)
      subst hsame
      exact ⟨fun h => hne0 (UScalar.eq_of_val_eq (by rw [hd24v, h]; rfl)),
        fun h => hne127 (UScalar.eq_of_val_eq (by rw [hd24v, h]; rfl))⟩
  cases hrun with
  | mixed _ source => rw [hsrc_eq] at source; cases source
  | zeroTtl _ _ _ => exact (allowed rfl).elim
  | unspecifiedRefused _ _ _ _ _ _ => exact (allowed rfl).elim
  | unowned _ _ _ _ _ _ _ => exact (allowed rfl).elim
  | unspecified hde hse httl hst htop0 hinit hroute =>
    have hda : _ = da := addresses.Address.V4.inj (hde.symm.trans hdst_eq)
    have hsa : _ = sa := addresses.Address.V4.inj (hse.symm.trans hsrc_eq)
    subst hda hsa
    obtain ⟨s24, hs24, hs24v⟩ := ok_of_spec (show src32 >>> 24#i32 ⦃ r => r.val = src32.val / 2 ^ 24 ⦄ by
      step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
    have hsEq : _ = s24 := Library.ok_inj (hst.symm.trans hs24)
    subst hsEq
    have hs0 : src32.val / 2 ^ 24 = 0 := by rw [← hs24v, htop0]; rfl
    rw [IpEffect.initialization4_eq] at hinit
    have hboot : (rq.initializing && decide (rq.protocol = UDP) &&
        decide (src32 = 0#u32) && decide (dst32 = core.num.U32.MAX)) = true := Library.ok_inj hinit
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hboot
    obtain ⟨⟨⟨hi, hp⟩, hsz⟩, hdm⟩ := hboot
    obtain ⟨hd0, hdlb⟩ := extractRoute hroute
    have httl' : (rq.hop_limit.getD c.hop_limit).val ≠ 0 := by
      intro h0
      apply httl
      unfold IpEffect.ttl4
      rw [hinv.cfgEq]
      exact UScalar.eq_of_val_eq (by rw [h0]; rfl)
    exact ⟨httl', Or.inl ⟨hs0, hi, by rw [hp]; unfold UDP; rfl, by rw [hsz]; rfl, by rw [hdm]; rfl⟩,
      hd0, hdlb⟩
  | held hde hse httl hst htopne hholds hroute =>
    have hda : _ = da := addresses.Address.V4.inj (hde.symm.trans hdst_eq)
    have hsa : _ = sa := addresses.Address.V4.inj (hse.symm.trans hsrc_eq)
    subst hda hsa
    obtain ⟨s24, hs24, hs24v⟩ := ok_of_spec (show src32 >>> 24#i32 ⦃ r => r.val = src32.val / 2 ^ 24 ⦄ by
      step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
    have hsEq : _ = s24 := Library.ok_inj (hst.symm.trans hs24)
    subst hsEq
    have hsne0 : src32.val / 2 ^ 24 ≠ 0 := fun h =>
      htopne (UScalar.eq_of_val_eq (by rw [hs24v, h]; rfl))
    obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
    obtain ⟨r, hr, hrv⟩ := ok_of_spec (holds4_spec (ipMem R MB) s.host s4 hs4 hs4le src32)
    have hrTrue : r = true := Library.ok_inj (hr.symm.trans hholds)
    rw [hrTrue, hs4eq] at hrv
    have hany : e4.any (fun e => e.address == src32) = true := by
      have hcongr : (e4.any fun e => e.address == src32) =
          (e4.any fun c => decide (c.address = src32)) :=
        List.any_congr rfl fun e => by by_cases h : e.address = src32 <;> simp [h]
      rw [hcongr, ← hrv]
    obtain ⟨hd0, hdlb⟩ := extractRoute hroute
    have httl' : (rq.hop_limit.getD c.hop_limit).val ≠ 0 := by
      intro h0
      apply httl
      unfold IpEffect.ttl4
      rw [hinv.cfgEq]
      exact UScalar.eq_of_val_eq (by rw [h0]; rfl)
    exact ⟨httl', Or.inr ⟨hsne0, .inl hany⟩, hd0, hdlb⟩
  | anyIp hde hse httl hst htopne hholds hours hheader =>
    have hda : _ = da := addresses.Address.V4.inj (hde.symm.trans hdst_eq)
    have hsa : _ = sa := addresses.Address.V4.inj (hse.symm.trans hsrc_eq)
    subst hda hsa
    obtain ⟨s24, hs24, hs24v⟩ := ok_of_spec (show src32 >>> 24#i32 ⦃ r => r.val = src32.val / 2 ^ 24 ⦄ by
      step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
    cases Library.ok_inj (hst.symm.trans hs24)
    obtain ⟨is, hroute⟩ := hinv.taken_of_anyIp (top := 0#u32) hholds hours hheader allowed
    obtain ⟨hd0, hdlb⟩ := extractRoute hroute
    have httl' : (rq.hop_limit.getD c.hop_limit).val ≠ 0 := by
      intro h0
      apply httl
      unfold IpEffect.ttl4
      rw [hinv.cfgEq]
      exact UScalar.eq_of_val_eq (by rw [h0]; rfl)
    exact ⟨httl', Or.inr ⟨fun h => htopne (UScalar.eq_of_val_eq (by rw [hs24v, h]; rfl)), .inr is⟩, hd0, hdlb⟩
  | v6 hde _ _ => rw [hdst_eq] at hde; cases hde
  | v6Refused hde _ => rw [hdst_eq] at hde; cases hde

/-- Any IPv4 `.Never (.TooLarge most4)` answer from `Host.header_for` passes
all IPv4 argument checks and therefore yields the `Ipv4Built` witness required
by `SendResultUp4 ... .tooLarge`. -/
theorem ipNative_header_tooLarge_v4_built
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    {rq : IpSend U32 Unit} {sa da : Array U8 4#usize} {most4 : U32}
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (hdst_eq : rq.destination = .V4 da) (hsrc_eq : rq.source = .V4 sa)
    (hHeader : Host.header_for (ipMem R MB) s.host rq = ok (.Never (.TooLarge most4)))
    (floorHeld : Bool) :
    ∀ pay : List UInt8, pay.length = rq.payload.val →
      (∃ dg, Ipv4Built (sendHost c e4 e6 g4 g6 r4 r6 s.host.now rq) 0 (sendOf rq pay) dg (floorHeld := floorHeld)) ∨
      (20 + (sendOf rq pay).payload.length > 65535 ∧
        ∃ dg, Ipv4Built (sendHost c e4 e6 g4 g6 r4 r6 s.host.now rq) 0
          { sendOf rq pay with payload := [] } dg (floorHeld := floorHeld)) := by
  obtain ⟨httl_nz, hsrc_ok, hdst0, hdst_nlb⟩ :=
    ipNative_header_v4_arguments hinv hdst_eq hsrc_eq hHeader (by intro impossible; cases impossible)
  intro pay hpay
  by_cases h65 : rq.payload.val ≤ 65515
  · left
    have hbuf_max : 20 + pay.length ≤ Usize.max := by
      rw [hpay]
      have h65u : (65535#usize : Usize).val ≤ Usize.max := by scalar_tac
      change 65535 ≤ Usize.max at h65u
      omega
    let buf := mkBuf 20 pay hbuf_max
    obtain ⟨_, dg, hwb⟩ := sender4_built_of_write (r4 := r4) (r6 := r6) (clock := s.host.now) hinv.cfgOk rq sa da buf 0
      hsrc_eq hdst_eq (by rw [mkBuf_length, hpay]; omega) (by rw [mkBuf_length, hpay]; omega)
      httl_nz hsrc_ok hdst0 hdst_nlb floorHeld
    have hbuilt_buf := hwb.built
    rw [show wire (buf.val.drop 20) = pay by rw [wire_drop]; exact mkBuf_drop 20 _ _] at hbuilt_buf
    exact ⟨dg, hbuilt_buf⟩
  · right
    refine ⟨by change 20 + pay.length > 65535; rw [hpay]; omega, ?_⟩
    have hbuf_max : 20 + ([] : List UInt8).length ≤ Usize.max := by
      have h20u : (20#usize : Usize).val ≤ Usize.max := by scalar_tac
      change 20 ≤ Usize.max at h20u
      simpa using h20u
    let buf := mkBuf 20 [] hbuf_max
    obtain ⟨_, dg, hwb⟩ := sender4_built_of_write (r4 := r4) (r6 := r6) (clock := s.host.now) hinv.cfgOk rq sa da buf 0
      hsrc_eq hdst_eq (by rw [mkBuf_length]; simp) (by rw [mkBuf_length]; simp)
      httl_nz hsrc_ok hdst0 hdst_nlb floorHeld
    have hbuilt_buf := hwb.built
    rw [show wire (buf.val.drop 20) = [] by rw [wire_drop]; exact mkBuf_drop 20 [] hbuf_max] at hbuilt_buf
    exact ⟨dg, hbuilt_buf⟩

/-- An IPv4 request exceeding the cached path payload limit cannot fit
`Whole.sendLimit4` for any static-route override `sg4` and any path state `st`
with the same PMTU records. -/
theorem ipNative_send4_no_fit_of_tooLarge
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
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

#print axioms last6Fresh_of_pollClock
#print axioms IpNativeEvolvedAt.step_routed
#print axioms ipNativeEvolvedRel_never_clause_of_step
#print axioms ipNative_header_never_variant_cases
#print axioms ipNative_header_v4_arguments
#print axioms ipNative_header_tooLarge_v4_built
#print axioms ipNative_send4_no_fit_of_tooLarge

end StackGlue.Poll
