import StackProofs.Top.Glue.PollNativeOrderedExpireSites
import StackProofs.Top.Glue.PollNativeIpv4RouteOrderWitness

/-! Concrete accepted-configuration expiry witnesses and tie-order separation
proofs:
1. Both accepted `Stack.configure` broadcast-tie route orders satisfy
   `IpNativeStaticRoutes4CacheClean` and `IpEvolvedArriveReadyOrdered` while
   refuting `Routes4NoBcastTie`.
2. On Order A (`[rowBcast, rowUnicast]`), `IpNativeOrderedEvolvedStep` admits
   silent native expiry `.configuredExpire4 eff k []` via ordered hop refusal,
   while legacy `IpNativeEvolvedStep` cannot allow `.configuredExpire4 eff k []`
   whenever `96 ≤ c₀.mtu.val` and an unordered `Expire4ReplyOk` frame exists
   (witnessed non-vacuously by swapping any Order B reply frame).
3. On Order B (`[rowUnicast, rowBcast]`), native `Ip.end_slot` emits the exact
   ordered reply frame with `nextHop = 10.0.0.2`, admitted by both
   `IpNativeOrderedEvolvedStep` and legacy `IpNativeEvolvedStep`, and projects
   to `Expire4ReplyOk` on Order A.
4. On two tied non-broadcast unicast static routes (`10.0.0.2` vs `10.0.0.3`
   under `10.0.0.1/24`), `Routes4NoBcastTie` holds and existence equivalence
   holds, yet `OrderedFirstHopWithStatic` / `OrderedExpire4ReplyOk` strictly
   reject `10.0.0.3` while legacy unordered `FirstHopWithStatic` admits it. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV4 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

section OrderedExpireWitness

variable {R MB : Usize}

def orderWitnessUnicastRouterAlt : U32 := 167772163#u32 -- 10.0.0.3
def orderWitnessRowUnicastAlt (exp : U64) : routes.Route4 :=
  ⟨orderWitnessPrefix4, 24#u8, orderWitnessUnicastRouterAlt, exp⟩

private theorem orderWitness_unicast_false' : bcastHop4 [orderWitnessCidr4] orderWitnessUnicastRouter = false := by
  decide

private theorem orderWitness_unicastAlt_false : bcastHop4 [orderWitnessCidr4] orderWitnessUnicastRouterAlt = false := by
  decide

private theorem orderWitness_bcast_true' : bcastHop4 [orderWitnessCidr4] orderWitnessBcastRouter = true := by
  decide

private theorem orderWitness_local4_src (c : Config) (g4 : List U32) (g6 : List U128) :
    (hostOf c [orderWitnessCidr4] [] g4 g6).local4 (natBytes 4 orderWitnessSrc4.val) = true := by
  unfold hostOf RfcFormIpReading.ipHostOf HostConfig.local4
  dsimp only [orderWitnessCidr4, orderWitnessSrc4]
  decide

private theorem orderWitness_not_direct' (c : Config) (g4 : List U32) (g6 : List U128) :
    direct4 (hostOf c [orderWitnessCidr4] [] g4 g6)
      (natBytes 4 orderWitnessSrc4.val) (natBytes 4 orderWitnessDst4.val) = false := by
  unfold direct4 connected4 sameNet4 broadcastTo4 hostOf RfcFormIpReading.ipHostOf
  dsimp only [orderWitnessCidr4, orderWitnessSrc4, orderWitnessDst4]
  decide

private theorem orderWitness_rowBcast_matches' (exp : U64) (now : Nat) (hnow : now < exp.val) :
    routeMatches4 now orderWitnessDst4.bv (toSpecRoute4 (orderWitnessRowBcast exp)) := by
  refine ⟨hnow, ?_, ?_, ?_⟩
  · simp [toSpecRoute4, orderWitnessRowBcast]
  · simp only [toSpecRoute4, orderWitnessRowBcast, orderWitnessBcastRouter]; decide
  · simp only [toSpecRoute4, orderWitnessRowBcast, orderWitnessPrefix4, orderWitnessDst4]; decide

private theorem orderWitness_rowUnicast_matches' (exp : U64) (now : Nat) (hnow : now < exp.val) :
    routeMatches4 now orderWitnessDst4.bv (toSpecRoute4 (orderWitnessRowUnicast exp)) := by
  refine ⟨hnow, ?_, ?_, ?_⟩
  · simp [toSpecRoute4, orderWitnessRowUnicast]
  · simp only [toSpecRoute4, orderWitnessRowUnicast, orderWitnessUnicastRouter]; decide
  · simp only [toSpecRoute4, orderWitnessRowUnicast, orderWitnessPrefix4, orderWitnessDst4]; decide

private theorem orderWitness_rowUnicastAlt_matches (exp : U64) (now : Nat) (hnow : now < exp.val) :
    routeMatches4 now orderWitnessDst4.bv (toSpecRoute4 (orderWitnessRowUnicastAlt exp)) := by
  refine ⟨hnow, ?_, ?_, ?_⟩
  · simp [toSpecRoute4, orderWitnessRowUnicastAlt]
  · simp only [toSpecRoute4, orderWitnessRowUnicastAlt, orderWitnessUnicastRouterAlt]; decide
  · simp only [toSpecRoute4, orderWitnessRowUnicastAlt, orderWitnessPrefix4, orderWitnessDst4]; decide

private theorem orderWitness_winner_bcast_first (exp : U64) (now : Nat) (hnow : now < exp.val) :
    OrderedRoute4Winner [orderWitnessRowBcast exp, orderWitnessRowUnicast exp]
      orderWitnessDst4.bv now 0 (orderWitnessRowBcast exp) := by
  refine ⟨by simp, rfl, orderWitness_rowBcast_matches' exp now hnow, ?_, fun j hj => by omega⟩
  intro j hj _
  match j with
  | 0 => simp [orderWitnessRowBcast]
  | 1 => simp [orderWitnessRowBcast, orderWitnessRowUnicast]
  | n + 2 => simp at hj

private theorem orderWitness_winner_unicast_first (exp : U64) (now : Nat) (hnow : now < exp.val) :
    OrderedRoute4Winner [orderWitnessRowUnicast exp, orderWitnessRowBcast exp]
      orderWitnessDst4.bv now 0 (orderWitnessRowUnicast exp) := by
  refine ⟨by simp, rfl, orderWitness_rowUnicast_matches' exp now hnow, ?_, fun j hj => by omega⟩
  intro j hj _
  match j with
  | 0 => simp [orderWitnessRowUnicast]
  | 1 => simp [orderWitnessRowUnicast, orderWitnessRowBcast]
  | n + 2 => simp at hj

private theorem orderWitness_winner_unicast_tied (exp : U64) (now : Nat) (hnow : now < exp.val) :
    OrderedRoute4Winner [orderWitnessRowUnicast exp, orderWitnessRowUnicastAlt exp]
      orderWitnessDst4.bv now 0 (orderWitnessRowUnicast exp) := by
  refine ⟨by simp, rfl, orderWitness_rowUnicast_matches' exp now hnow, ?_, fun j hj => by omega⟩
  intro j hj _
  match j with
  | 0 => simp [orderWitnessRowUnicast]
  | 1 => simp [orderWitnessRowUnicast, orderWitnessRowUnicastAlt]
  | n + 2 => simp at hj

/-- **Accepted broadcast-tie configurations satisfy `IpNativeStaticRoutes4CacheClean`
(and `NoStaleRoute4`) in both table orders** while refuting `Routes4NoBcastTie`
(and hence `IpNativeStaticRoutes4Clean`). -/
theorem orderWitness_cacheClean_both_orders
    {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {before outA outB : Stack R MB} {appliedA appliedB : Bool}
    {addrs6 : Array Cidr6 8#usize} {exp : U64}
    {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 before.ip l h st)
    (hlimA4 : 1 ≤ before.ip.host.address_limits.1.val)
    (hlimR4 : 2 ≤ before.ip.host.route_limits.1.val)
    (hnow : before.ip.host.now.val < exp.val)
    (hcfgA : Stack.configure before orderWitnessAddrs4 1#usize addrs6 0#usize
      (orderWitnessRoutingBcastFirst exp) = ok (appliedA, outA))
    (hcfgB : Stack.configure before orderWitnessAddrs4 1#usize addrs6 0#usize
      (orderWitnessRoutingUnicastFirst exp) = ok (appliedB, outB)) :
    appliedA = true ∧ appliedB = true ∧
    ¬ Routes4NoBcastTie (liveAddrs4 outA.ip) (liveRoutes4 outA.ip) ∧
    ¬ Routes4NoBcastTie (liveAddrs4 outB.ip) (liveRoutes4 outB.ip) ∧
    (∃ stA evA,
      IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor
        { c with gateway4 := 0#u32, gateway6 := IpLayerSix.gatewayOf outA.ip.host.six }
        [orderWitnessCidr4] [] [orderWitnessRowBcast exp, orderWitnessRowUnicast exp]
        (liveRoutes6 outA.ip) outA.ip (l ++ [evA]) h stA ∧
      IpNativeStaticRoutes4CacheClean [orderWitnessRowBcast exp, orderWitnessRowUnicast exp]
        outA.ip stA.q.paths ∧
      NoStaleRoute4 (redirOf outA.ip.host) stA.q.paths) ∧
    (∃ stB evB,
      IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor
        { c with gateway4 := 0#u32, gateway6 := IpLayerSix.gatewayOf outB.ip.host.six }
        [orderWitnessCidr4] [] [orderWitnessRowUnicast exp, orderWitnessRowBcast exp]
        (liveRoutes6 outB.ip) outB.ip (l ++ [evB]) h stB ∧
      IpNativeStaticRoutes4CacheClean [orderWitnessRowUnicast exp, orderWitnessRowBcast exp]
        outB.ip stB.q.paths ∧
      NoStaleRoute4 (redirOf outB.ip.host) stB.q.paths) := by
  obtain ⟨hA, hB, _, _, _, _, _, _, _, _, hNT_A, hNT_B,
    ⟨stA, evA, _, atA⟩, ⟨stB, evB, _, atB⟩⟩ :=
    orderWitness_configure_both_orders_accepted atSt hlimA4 hlimR4 hnow hcfgA hcfgB
  have freshA : NoStaleRoute4 (redirOf outA.ip.host) stA.q.paths := by
    intro entry member ipv4
    rcases atA.inv.paths.entries4 entry member ipv4 with redirect | ⟨gateway, _⟩
    · exact redirect
    · exact (gateway rfl).elim
  have freshB : NoStaleRoute4 (redirOf outB.ip.host) stB.q.paths := by
    intro entry member ipv4
    rcases atB.inv.paths.entries4 entry member ipv4 with redirect | ⟨gateway, _⟩
    · exact redirect
    · exact (gateway rfl).elim
  exact ⟨hA, hB, hNT_A, hNT_B,
    ⟨stA, evA, atA, ⟨fun _ => freshA⟩, freshA⟩,
    ⟨stB, evB, atB, ⟨fun _ => freshB⟩, freshB⟩⟩

/-- Order-independence of legacy unordered `Expire4ReplyOk`: any ordered reply
on Order B (`[rowUnicast, rowBcast]`) is automatically a legacy unordered
`Expire4ReplyOk` on Order A (`[rowBcast, rowUnicast]`). -/
theorem orderWitness_expire4ReplyOk_swap_orders
    {c₀ : Config} {cfg : HostConfig} {r6 : List routes.Route6}
    {paths : HostPaths} {now : Nat} {z : Zero} {owe : List StackBoundary.Frame} {exp : U64}
    (hrep : OrderedExpire4ReplyOk c₀ cfg
      [orderWitnessRowUnicast exp, orderWitnessRowBcast exp] r6 paths now z owe) :
    Expire4ReplyOk c₀ cfg [orderWitnessRowBcast exp, orderWitnessRowUnicast exp] r6 paths now z owe := by
  obtain ⟨hne, owed, out, x, herr, hcar, hfw⟩ := hrep.toExpire4ReplyOk
  refine ⟨hne, owed, out, x, herr, hcar, fun f hf => ⟨(hfw f hf).1, (hfw f hf).2.1, ?_⟩⟩
  have hfh := (hfw f hf).2.2
  generalize hhop : f.nextHop = hop at hfh ⊢
  cases hfh with
  | onLink here => exact .onLink here
  | cached e remote found usable legal => exact .cached e remote found usable legal
  | static6 nh v6 remote noEntry matched legal => exact .static6 nh v6 remote noEntry matched legal
  | static4 nh v4 remote noEntry matched legal =>
    refine .static4 nh v4 remote noEntry ?_ legal
    obtain ⟨r, hmem, hmat, hgw, hlong⟩ := matched
    refine ⟨r, ?_, hmat, hgw, ?_⟩
    · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
      exact hmem.symm
    · intro r' hr' hm'
      exact hlong r' (by simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr' ⊢; exact hr'.symm) hm'
  | byDefault _ remote noEntry noStatic listed usable legal =>
    refine .byDefault hop remote noEntry ?_ listed usable legal
    cases hk : (Whole.key4 f.bytes).ipv6 with
    | true => simpa [hk] using noStatic
    | false =>
      simp only [hk, Bool.false_eq_true, ↓reduceIte] at noStatic ⊢
      intro r hr
      exact noStatic r (by simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; exact hr.symm)

/-- On Order A (`[rowBcast, rowUnicast]`) with empty cached routes and
`now < exp.val`, no ordered reply frame can exist for a zero fragment from
`192.0.2.1` to `10.0.0.1`. -/
theorem orderWitness_bcast_first_no_orderedExpire4ReplyOk
    {c₀ c : Config} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {paths : HostPaths} {now : Nat} {z : Zero} {exp : U64}
    (hnow : now < exp.val) (hpaths : paths.routes = [])
    (hsrc_bv : BitVec.ofNat 32 (v4Src z.invoking) = orderWitnessDst4.bv) :
    ¬ ∃ fs, OrderedExpire4ReplyOk c₀ (hostOf c [orderWitnessCidr4] [] g4 g6)
      [orderWitnessRowBcast exp, orderWitnessRowUnicast exp] r6 paths now z fs := by
  rintro ⟨fs, hne, _, out, x, herr, hcar, hfw⟩
  obtain ⟨f0, hf0_mem⟩ := List.exists_mem_of_ne_nil fs hne
  have hf0_fh := (hfw f0 hf0_mem).2.2
  have hf0_tos := (hfw f0 hf0_mem).2.1
  have hown : (hostOf c [orderWitnessCidr4] [] g4 g6).local4 (natBytes 4 out.header.src.toNat) = true :=
    herr.fields.src_own
  let hsrc_u : U32 := UScalar.ofNat out.header.src.toNat
    (by have := out.header.src.isLt; change out.header.src.toNat ≤ 4294967295; omega)
  obtain ⟨e_src, he_mem, he_addr⟩ :=
    (local4_hostOf_iff c [orderWitnessCidr4] [] g4 g6 hsrc_u).mp (by simpa [hsrc_u] using hown)
  have he_eq : e_src = orderWitnessCidr4 := by simpa using he_mem
  subst he_eq
  have hdst_o : out.header.dst = BitVec.ofNat 32 (v4Src z.invoking) := herr.fields.dst_eq
  have hkey_f0 : Whole.key4 f0.bytes =
      ⟨false, natBytes 4 orderWitnessSrc4.val, natBytes 4 orderWitnessDst4.val, 0⟩ := by
    have hcar0 : ∃ d, Carries4 d f0 ∧ d.header.src = out.header.src ∧ d.header.dst = out.header.dst := by
      rcases hcar with ⟨f1, rfl, hc1, _⟩ | ⟨_, dgs, hfrag, hlen, hzip⟩
      · simp only [List.mem_singleton] at hf0_mem; subst hf0_mem; exact ⟨out, hc1, rfl, rfl⟩
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hf0_mem
        have hjl : j < dgs.length := by omega
        have hmem_zip : (dgs[j]'hjl, fs[j]'hj) ∈ dgs.zip fs := by
          have hzlen : j < (dgs.zip fs).length := by simp [List.length_zip, hlen]; omega
          rw [← List.getElem_zip (l := dgs) (l' := fs) (i := j) (h := hzlen)]
          exact List.getElem_mem hzlen
        have hcf := (hzip _ hmem_zip).1
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hsrc_f, hdst_f, _⟩ :=
          hfrag.2.2.2.2.2 j (dgs[j]'hjl) (List.getElem?_eq_getElem hjl)
        exact ⟨dgs[j]'hjl, hcf, hsrc_f, hdst_f⟩
    obtain ⟨d0, hd0_car, hd0_src, hd0_dst⟩ := hcar0
    rw [key4_of_carries4 hd0_car]; unfold Whole.key4Datagram
    have htos_d : d0.header.tos.toNat = 0 := by rw [← hd0_car.2, hf0_tos]
    have hsrc_val : out.header.src.toNat = orderWitnessSrc4.val := he_addr.symm
    rw [hd0_src, hd0_dst, htos_d, hsrc_val, hdst_o, hsrc_bv]
    rfl
  rw [hkey_f0] at hf0_fh
  have hord : OrderedRoute4Match [orderWitnessRowBcast exp, orderWitnessRowUnicast exp]
      (addr4 (natBytes 4 orderWitnessDst4.val)) now (some orderWitnessBcastRouter) := by
    rw [addr4_natBytes]
    exact ⟨0, orderWitnessRowBcast exp, orderWitness_winner_bcast_first exp now hnow, rfl⟩
  generalize hhop : f0.nextHop = hop at hf0_fh
  cases hf0_fh with
  | onLink here =>
    have hdir : direct4 (hostOf c [orderWitnessCidr4] [] g4 g6)
        (natBytes 4 orderWitnessSrc4.val) (natBytes 4 orderWitnessDst4.val) = true := by
      simpa [direct] using here
    rw [orderWitness_not_direct' c g4 g6] at hdir; cases hdir
  | cached e _ found _ _ =>
    unfold HostPaths.route at found; rw [hpaths] at found; simp at found
  | static6 _ hv6 => cases hv6
  | byDefault _ _ _ noStatic _ _ _ =>
    simp only [Bool.false_eq_true, ↓reduceIte] at noStatic
    have := noStatic.unique hord; cases this
  | static4 nh _ remote _ matched legal =>
    have hnh : some nh = some orderWitnessBcastRouter := matched.unique hord
    cases Option.some.inj hnh
    have hnb : bcastHop4 [orderWitnessCidr4] orderWitnessBcastRouter = false :=
      not_bcastHop4_of_legal c [orderWitnessCidr4] [] g4 g6
        ⟨false, natBytes 4 orderWitnessSrc4.val, natBytes 4 orderWitnessDst4.val, 0⟩ rfl remote
        orderWitnessBcastRouter legal
    rw [orderWitness_bcast_true'] at hnb; cases hnb

/-- On Order A (`[rowBcast, rowUnicast]`), at `96 ≤ c₀.mtu.val`, with an unfinished IPv4
zero-fragment from `192.0.2.1` to `10.0.0.1` for which an unordered `Expire4ReplyOk` frame
exists, the ordered steps admit the silent expiry `.configuredExpire4 eff k []` exactly when
the timeout they read has elapsed. The legacy steps refuse it. -/
theorem orderWitness_bcast_first_steps_iff_elapsed
    {c₀ c : Config} {g4 : List U32} {g6 : List U128}
    {st : IpEvolvedState} {eff : Nat} {k : Key} {r : Reassembly} {z : Zero} {exp : U64}
    (h96 : 96 ≤ c₀.mtu.val)
    (hhc : st.hostConfig c₀ = hostOf c [orderWitnessCidr4] [] g4 g6)
    (hr4 : st.routes4 = [orderWitnessRowBcast exp, orderWitnessRowUnicast exp])
    (hpaths : st.q.paths.routes = [])
    (hmem : (k, r) ∈ st.q.reasm)
    (huniq : ∀ r', (k, r') ∈ st.q.reasm → r' = r)
    (hk4 : ∃ sv dv pv iv, k = .v4 sv dv pv iv)
    (hunf : ¬ ∃ n z', Finished r n z')
    (hheld : st.q.held = none)
    (hzero : r.zero = some z)
    (hab : r.abandoned = false)
    (hring : st.q.owed.length < st.q.ring)
    (hdst : destination4 z.header = natBytes 4 orderWitnessSrc4.val)
    (hsrc_bv : BitVec.ofNat 32 (v4Src z.invoking) = orderWitnessDst4.bv)
    (hnow : eff < exp.val)
    (hexLegacy : ∃ fs, Expire4ReplyOk c₀ (hostOf c [orderWitnessCidr4] [] g4 g6)
      [orderWitnessRowBcast exp, orderWitnessRowUnicast exp] st.routes6 st.q.paths eff z fs) :
    let st' : IpEvolvedState :=
      { st with q := { st.q with
          owed := st.q.owed ++ [],
          reasm := st.q.reasm.filter (fun p => decide (p.1 ≠ k)) } }
    (¬ ∃ fs, OrderedExpire4ReplyOk c₀ (hostOf c [orderWitnessCidr4] [] g4 g6)
      [orderWitnessRowBcast exp, orderWitnessRowUnicast exp] st.routes6 st.q.paths eff z fs) ∧
    (IpNativeOrderedEvolvedStep c₀ st (.configuredExpire4 eff k []) st' ↔
      r.first + evolvedTimeout (st.settings c₀) k ≤ eff) ∧
    (IpOrderedEvolvedStep c₀ st (.configuredExpire4 eff k []) st' ↔
      r.first + evolvedTimeout (st.settings c₀) k ≤ eff) ∧
    ¬ IpNativeEvolvedStep c₀ st (.configuredExpire4 eff k []) st' ∧
    ¬ IpEvolvedStep c₀ st (.configuredExpire4 eff k []) st' := by
  intro st'
  have hNoOrd := orderWitness_bcast_first_no_orderedExpire4ReplyOk
    (c₀ := c₀) (c := c) (r6 := st.routes6) (g4 := g4) (g6 := g6) hnow hpaths hsrc_bv
  have hOrdStep (htime : r.first + evolvedTimeout (st.settings c₀) k ≤ eff) :
      IpOrderedEvolvedStep c₀ st (.configuredExpire4 eff k []) st' := by
    refine ⟨r, hmem, hk4, htime, hunf, Or.inl ⟨rfl, ?_⟩, by simp [st', hheld]⟩
    rw [hhc, hr4]
    exact Or.inr (Or.inr (Or.inr ⟨z, hzero, Or.inr hNoOrd⟩))
  have due (step : IpNativeOrderedEvolvedStep c₀ st (.configuredExpire4 eff k []) st') :
      r.first + evolvedTimeout (st.settings c₀) k ≤ eff := by
    obtain ⟨r', member, _, time, _, _, _⟩ := step
    rwa [huniq r' member] at time
  have hNotLegacy : ¬ IpNativeEvolvedStep c₀ st (.configuredExpire4 eff k []) st' := by
    intro hleg
    obtain ⟨r', hmem', _, _, _, hbody, _⟩ := hleg
    have hr_eq : r' = r := huniq r' hmem'
    subst hr_eq
    rw [hhc, hr4] at hbody
    rcases hbody with ⟨_, hsil⟩ | ⟨_, _, _, _, _, hrep⟩
    · rcases hsil with hnone | hab' | hring' | ⟨z', hz', hloc | hnat | hno⟩
      · rw [hzero] at hnone; cases hnone
      · rw [hab] at hab'; cases hab'
      · omega
      · rw [hzero, Option.some.injEq] at hz'; subst hz'
        rw [hdst, orderWitness_local4_src c g4 g6] at hloc; cases hloc
      · exact expire4NativeSilence_false_of_ge_96 h96 z' hnat
      · rw [hzero, Option.some.injEq] at hz'; subst hz'
        exact hno hexLegacy
    · exact hrep.1 rfl
  exact ⟨hNoOrd, ⟨due, fun time => ipOrderedEvolvedStep_imp_native (hOrdStep time)⟩,
    ⟨fun step => due (ipOrderedEvolvedStep_imp_native step), hOrdStep⟩,
    hNotLegacy, fun step => hNotLegacy (ipEvolvedStep_imp_native step)⟩

/-- **Exact operative separation on Order A (`[rowBcast, rowUnicast]`):**
at `96 ≤ c₀.mtu.val` with an expired IPv4 zero-fragment from `192.0.2.1` to
`10.0.0.1` (for which an unordered `Expire4ReplyOk` frame exists — witnessed
non-vacuously by any Order B reply via `orderWitness_expire4ReplyOk_swap_orders`),
`IpNativeOrderedEvolvedStep` and `IpOrderedEvolvedStep` ADMIT the silent native
expiry `.configuredExpire4 eff k []`, whereas legacy `IpNativeEvolvedStep` and
`IpEvolvedStep` REFUSE `.configuredExpire4 eff k []`. `life` is the timeout `r` was opened
under. It is never under the smallest one set so far, which the steps read. -/
theorem orderWitness_bcast_first_step_separates_ordered_from_legacy
    {c₀ c : Config} {g4 : List U32} {g6 : List U128}
    {st : IpEvolvedState} {eff : Nat} {k : Key} {r : Reassembly} {z : Zero} {exp : U64}
    (h96 : 96 ≤ c₀.mtu.val)
    (hhc : st.hostConfig c₀ = hostOf c [orderWitnessCidr4] [] g4 g6)
    (hr4 : st.routes4 = [orderWitnessRowBcast exp, orderWitnessRowUnicast exp])
    (hpaths : st.q.paths.routes = [])
    (hmem : (k, r) ∈ st.q.reasm)
    (huniq : ∀ r', (k, r') ∈ st.q.reasm → r' = r)
    (hk4 : ∃ sv dv pv iv, k = .v4 sv dv pv iv)
    {life : Nat} (least : evolvedTimeout (st.settings c₀) k ≤ life) (htime : r.first + life ≤ eff)
    (hunf : ¬ ∃ n z', Finished r n z')
    (hheld : st.q.held = none)
    (hzero : r.zero = some z)
    (hab : r.abandoned = false)
    (hring : st.q.owed.length < st.q.ring)
    (hdst : destination4 z.header = natBytes 4 orderWitnessSrc4.val)
    (hsrc_bv : BitVec.ofNat 32 (v4Src z.invoking) = orderWitnessDst4.bv)
    (hnow : eff < exp.val)
    (hexLegacy : ∃ fs, Expire4ReplyOk c₀ (hostOf c [orderWitnessCidr4] [] g4 g6)
      [orderWitnessRowBcast exp, orderWitnessRowUnicast exp] st.routes6 st.q.paths eff z fs) :
    let st' : IpEvolvedState :=
      { st with q := { st.q with
          owed := st.q.owed ++ [],
          reasm := st.q.reasm.filter (fun p => decide (p.1 ≠ k)) } }
    (¬ ∃ fs, OrderedExpire4ReplyOk c₀ (hostOf c [orderWitnessCidr4] [] g4 g6)
      [orderWitnessRowBcast exp, orderWitnessRowUnicast exp] st.routes6 st.q.paths eff z fs) ∧
    IpNativeOrderedEvolvedStep c₀ st (.configuredExpire4 eff k []) st' ∧
    IpOrderedEvolvedStep c₀ st (.configuredExpire4 eff k []) st' ∧
    ¬ IpNativeEvolvedStep c₀ st (.configuredExpire4 eff k []) st' ∧
    ¬ IpEvolvedStep c₀ st (.configuredExpire4 eff k []) st' := by
  intro st'
  obtain ⟨noReply, native, ordered, legacyNative, legacy⟩ := orderWitness_bcast_first_steps_iff_elapsed h96 hhc hr4
    hpaths hmem huniq hk4 hunf hheld hzero hab hring hdst hsrc_bv hnow hexLegacy
  have elapsed : r.first + evolvedTimeout (st.settings c₀) k ≤ eff := by omega
  exact ⟨noReply, native.mpr elapsed, ordered.mpr elapsed, legacyNative, legacy⟩

/-- **Order A (`[rowBcast, rowUnicast]`) native `Ip.end_slot` expiry witness:**
with zero `Routes4NoBcastTie`, `ipNativeEvolvedInv_end_slot4_ordered_of_cacheClean`
executes `Ip.end_slot` on an expired zero-fragment from `192.0.2.1` to `10.0.0.1`
with `owe = []` and `IpNativeOrderedEvolvedStep`, and at `96 ≤ c₀.mtu.val` (given
any unordered `Expire4ReplyOk`, e.g. via `orderWitness_expire4ReplyOk_swap_orders`),
proves legacy `IpNativeEvolvedStep` refuses that exact transition. -/
theorem orderWitness_bcast_first_end_slot4_silent_ordered
    {c₀ c : Config} {e4₀ : List Cidr4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    {exp : U64}
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c [orderWitnessCidr4] []
      [orderWitnessRowBcast exp, orderWitnessRowUnicast exp] r6 s l h st) (off : c.any_ip = false)
    (hmtu0 : c.mtu = c₀.mtu) (htimeout0 : c.reassembly_timeout_ms = c₀.reassembly_timeout_ms)
    (hpaths : st.q.paths.routes = [])
    {rCfg : HostConfig}
    (hto : ∀ k0, timeout rCfg k0 = timeout (hostOf c [orderWitnessCidr4] [] st.groups4 st.groups6) k0)
    (hreasm : ReasmInv (ipMem R MB) rCfg s.reasm st.q.reasm)
    (atIdx : Usize) (eff : U64) (heff_ge : s.host.now.val ≤ eff.val) (heff_lt : eff.val < U64.max)
    (heff_exp : eff.val < exp.val)
    (hat : atIdx.val < s.reasm.count.val)
    (ss : Slice reasm.Slot) (bs : Slice U8)
    (hss : (ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss)
    (hbs : (ipMem R MB).coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref s.reasm.memory = ok bs)
    (hvl : atIdx.val < ss.val.length)
    (hsl_act : (ss.val[atIdx.val]'hvl).phase.isActive = true)
    (hv4 : (ss.val[atIdx.val]'hvl).key.version = .V4)
    (r_ent : Reassembly) (z : Zero)
    (hmem : (keyOf (ss.val[atIdx.val]'hvl).key, r_ent) ∈ st.q.reasm)
    (huniq : ∀ r', (keyOf (ss.val[atIdx.val]'hvl).key, r') ∈ st.q.reasm → r' = r_ent)
    (hunf : ¬ ∃ n z', Finished r_ent n z')
    (hexp : r_ent.first + timeout (hostOf c [orderWitnessCidr4] [] st.groups4 st.groups6)
      (keyOf (ss.val[atIdx.val]'hvl).key) ≤ eff.val)
    (hmatch : SlotMatches rCfg s.reasm.data_max.val bs atIdx.val (ss.val[atIdx.val]'hvl)
      (keyOf (ss.val[atIdx.val]'hvl).key) r_ent)
    (hzero : r_ent.zero = some z)
    (hsrc_bv : BitVec.ofNat 32 (v4Src z.invoking) = orderWitnessDst4.bv) :
    let k := keyOf (ss.val[atIdx.val]'hvl).key
    let st' : IpEvolvedState :=
      { st with q := { st.q with
          owed := st.q.owed ++ [],
          reasm := st.q.reasm.filter (fun p => decide (p.1 ≠ k)) } }
    ∃ h1 r1 ev,
      NativeOrderedEndSlot4Post c₀ c [orderWitnessCidr4] []
        [orderWitnessRowBcast exp, orderWitnessRowUnicast exp] r6 st.groups4 st.groups6 s st.q
        atIdx eff ss hvl h1 r1 [] ev ∧
      IpNativeOrderedEvolvedStep c₀ st (.configuredExpire4 eff.val k []) st' := by
  intro k st'
  have hClean : IpNativeStaticRoutes4CacheClean
      [orderWitnessRowBcast exp, orderWitnessRowUnicast exp] s st.q.paths :=
    ⟨fun _ _ m => by rw [hpaths] at m; cases m⟩
  obtain ⟨h1, r1, owe, ev, post⟩ :=
    ipNativeEvolvedInv_end_slot4_ordered_of_cacheClean (plain4 := .inl off) atSt.inv hmtu0 htimeout0 hClean hto hreasm
      atIdx eff heff_ge heff_lt hat ss bs hss hbs hvl hsl_act hv4 r_ent hmem hunf hexp hmatch
  have hHost : st.hostConfig c₀ = hostOf c [orderWitnessCidr4] [] st.groups4 st.groups6 := by
    unfold IpEvolvedState.hostConfig IpEvolvedState.hosts
    rw [atSt.addrs4Eq]; exact hostsOfConfig_now atSt.cfgBase atSt.inv.six
  have hstStep := post.step st hHost atSt.routes4Eq atSt.routes6Eq rfl
  have hNoOrd := orderWitness_bcast_first_no_orderedExpire4ReplyOk
    (c₀ := c₀) (c := c) (r6 := r6) (g4 := st.groups4) (g6 := st.groups6) heff_exp hpaths hsrc_bv
  have howe_nil : owe = [] := by
    rcases post.ev_kind with rfl | ⟨rfl, rfl⟩
    · obtain ⟨r', hmem', _, _, _, hbody, _⟩ := hstStep
      have hr_eq : r' = r_ent := huniq r' hmem'
      subst hr_eq
      rw [hHost, atSt.routes4Eq, atSt.routes6Eq] at hbody
      rcases hbody with ⟨rfl, _⟩ | ⟨z', hz', _, _, _, hrep⟩
      · rfl
      · rw [hzero, Option.some.injEq] at hz'; subst hz'
        exact False.elim (hNoOrd ⟨owe, hrep⟩)
    · rfl
  subst howe_nil
  have hhk4 : ∃ sv dv pv iv, k = .v4 sv dv pv iv := by unfold k keyOf; rw [hv4]; exact ⟨_, _, _, _, rfl⟩
  have hordStep : IpNativeOrderedEvolvedStep c₀ st (.configuredExpire4 eff.val k []) st' := by
    refine ⟨r_ent, hmem, hhk4, ?_, hunf, Or.inl ⟨rfl, ?_⟩, by
      simp [st', atSt.inv.heldNone]⟩
    · rwa [← st.timeout_eq, hHost]
    rw [hHost, atSt.routes4Eq, atSt.routes6Eq]
    exact Or.inr (Or.inr (Or.inr ⟨z, hzero, Or.inr (Or.inr hNoOrd)⟩))
  exact ⟨h1, r1, ev, post, hordStep⟩

/-- **Order B (`[rowUnicast, rowBcast]`) native `Ip.end_slot` expiry witness:**
with zero `Routes4NoBcastTie`, `ipNativeEvolvedInv_end_slot4_ordered_of_cacheClean`
executes `Ip.end_slot` on an expired zero-fragment from `192.0.2.1` to `10.0.0.1`
with `IpNativeOrderedEvolvedStep`; whenever a reply frame is queued (`owe ≠ []`),
every frame uses `nextHop = 10.0.0.2`, `OrderedExpire4ReplyOk` holds on Order B,
legacy `IpNativeEvolvedStep` also admits `.configuredExpire4 eff.val k owe`, AND
the same `owe` witnesses legacy unordered `Expire4ReplyOk` on Order A via
`orderWitness_expire4ReplyOk_swap_orders`. -/
theorem orderWitness_unicast_first_end_slot4_ordered
    {c₀ c : Config} {e4₀ : List Cidr4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    {exp : U64}
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c [orderWitnessCidr4] []
      [orderWitnessRowUnicast exp, orderWitnessRowBcast exp] r6 s l h st) (off : c.any_ip = false)
    (hmtu0 : c.mtu = c₀.mtu) (htimeout0 : c.reassembly_timeout_ms = c₀.reassembly_timeout_ms)
    (hpaths : st.q.paths.routes = [])
    {rCfg : HostConfig}
    (hto : ∀ k0, timeout rCfg k0 = timeout (hostOf c [orderWitnessCidr4] [] st.groups4 st.groups6) k0)
    (hreasm : ReasmInv (ipMem R MB) rCfg s.reasm st.q.reasm)
    (atIdx : Usize) (eff : U64) (heff_ge : s.host.now.val ≤ eff.val) (heff_lt : eff.val < U64.max)
    (heff_exp : eff.val < exp.val)
    (hat : atIdx.val < s.reasm.count.val)
    (ss : Slice reasm.Slot) (bs : Slice U8)
    (hss : (ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss)
    (hbs : (ipMem R MB).coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref s.reasm.memory = ok bs)
    (hvl : atIdx.val < ss.val.length)
    (hsl_act : (ss.val[atIdx.val]'hvl).phase.isActive = true)
    (hv4 : (ss.val[atIdx.val]'hvl).key.version = .V4)
    (r_ent : Reassembly) (z : Zero)
    (hmem : (keyOf (ss.val[atIdx.val]'hvl).key, r_ent) ∈ st.q.reasm)
    (huniq : ∀ r', (keyOf (ss.val[atIdx.val]'hvl).key, r') ∈ st.q.reasm → r' = r_ent)
    (hunf : ¬ ∃ n z', Finished r_ent n z')
    (hexp : r_ent.first + timeout (hostOf c [orderWitnessCidr4] [] st.groups4 st.groups6)
      (keyOf (ss.val[atIdx.val]'hvl).key) ≤ eff.val)
    (hmatch : SlotMatches rCfg s.reasm.data_max.val bs atIdx.val (ss.val[atIdx.val]'hvl)
      (keyOf (ss.val[atIdx.val]'hvl).key) r_ent)
    (hzero : r_ent.zero = some z)
    (hsrc_bv : BitVec.ofNat 32 (v4Src z.invoking) = orderWitnessDst4.bv) :
    let k := keyOf (ss.val[atIdx.val]'hvl).key
    let st' (owe : List StackBoundary.Frame) : IpEvolvedState :=
      { st with q := { st.q with
          owed := st.q.owed ++ owe,
          reasm := st.q.reasm.filter (fun p => decide (p.1 ≠ k)) } }
    ∃ h1 r1 owe ev,
      NativeOrderedEndSlot4Post c₀ c [orderWitnessCidr4] []
        [orderWitnessRowUnicast exp, orderWitnessRowBcast exp] r6 st.groups4 st.groups6 s st.q
        atIdx eff ss hvl h1 r1 owe ev ∧
      (owe ≠ [] →
        ev = .configuredExpire4 eff.val k owe ∧
        OrderedExpire4ReplyOk c₀ (hostOf c [orderWitnessCidr4] [] st.groups4 st.groups6)
          [orderWitnessRowUnicast exp, orderWitnessRowBcast exp] r6 st.q.paths eff.val z owe ∧
        Expire4ReplyOk c₀ (hostOf c [orderWitnessCidr4] [] st.groups4 st.groups6)
          [orderWitnessRowBcast exp, orderWitnessRowUnicast exp] r6 st.q.paths eff.val z owe ∧
        IpNativeEvolvedStep c₀ st (.configuredExpire4 eff.val k owe) (st' owe) ∧
        ∀ f ∈ owe, f.nextHop = natBytes 4 orderWitnessUnicastRouter.val) := by
  intro k st'
  have hClean : IpNativeStaticRoutes4CacheClean
      [orderWitnessRowUnicast exp, orderWitnessRowBcast exp] s st.q.paths :=
    ⟨fun _ _ m => by rw [hpaths] at m; cases m⟩
  obtain ⟨h1, r1, owe, ev, post⟩ :=
    ipNativeEvolvedInv_end_slot4_ordered_of_cacheClean (plain4 := .inl off) atSt.inv hmtu0 htimeout0 hClean hto hreasm
      atIdx eff heff_ge heff_lt hat ss bs hss hbs hvl hsl_act hv4 r_ent hmem hunf hexp hmatch
  refine ⟨h1, r1, owe, ev, post, fun hne => ?_⟩
  rcases post.ev_kind with rfl | ⟨rfl, _⟩
  · have hHost : st.hostConfig c₀ = hostOf c [orderWitnessCidr4] [] st.groups4 st.groups6 := by
      unfold IpEvolvedState.hostConfig IpEvolvedState.hosts
      rw [atSt.addrs4Eq]; exact hostsOfConfig_now atSt.cfgBase atSt.inv.six
    have hstStep := post.step st hHost atSt.routes4Eq atSt.routes6Eq rfl
    obtain ⟨r', hmem', hk4', htime', hunf', hbody, hq'⟩ := hstStep
    have hr_eq : r' = r_ent := huniq r' hmem'
    subst r'
    rw [hHost, atSt.routes4Eq, atSt.routes6Eq] at hbody
    rcases hbody with ⟨rfl, _⟩ | ⟨z', hz', hab', hring', hloc', hrep⟩
    · exact False.elim (hne rfl)
    · rw [hzero, Option.some.injEq] at hz'; subst hz'
      have hSwap := orderWitness_expire4ReplyOk_swap_orders hrep
      have hLegacy : IpNativeEvolvedStep c₀ st (.configuredExpire4 eff.val k owe) (st' owe) := by
        refine ⟨r_ent, hmem', hk4', htime', hunf', ?_, hq'⟩
        rw [hHost, atSt.routes4Eq, atSt.routes6Eq]
        exact Or.inr ⟨z, hzero, hab', hring', hloc', hrep.toExpire4ReplyOk⟩
      have hHops : ∀ f ∈ owe, f.nextHop = natBytes 4 orderWitnessUnicastRouter.val := by
        intro f hf
        obtain ⟨_, _, out, _, herr, hcar, hfw⟩ := hrep
        have hown : (hostOf c [orderWitnessCidr4] [] st.groups4 st.groups6).local4 (natBytes 4 out.header.src.toNat) = true :=
          herr.fields.src_own
        let hsrc_u : U32 := UScalar.ofNat out.header.src.toNat
          (by have := out.header.src.isLt; change out.header.src.toNat ≤ 4294967295; omega)
        obtain ⟨e_src, he_mem, he_addr⟩ :=
          (local4_hostOf_iff c [orderWitnessCidr4] [] st.groups4 st.groups6 hsrc_u).mp (by simpa [hsrc_u] using hown)
        have he_eq : e_src = orderWitnessCidr4 := by simpa using he_mem
        subst he_eq
        have hdst_o : out.header.dst = BitVec.ofNat 32 (v4Src z.invoking) := herr.fields.dst_eq
        have hcar0 : ∃ d, Carries4 d f ∧ d.header.src = out.header.src ∧ d.header.dst = out.header.dst := by
          rcases hcar with ⟨f1, rfl, hc1, _⟩ | ⟨_, dgs, hfrag, hlen, hzip⟩
          · simp only [List.mem_singleton] at hf; subst hf; exact ⟨out, hc1, rfl, rfl⟩
          · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hf
            have hjl : j < dgs.length := by omega
            have hmem_zip : (dgs[j]'hjl, owe[j]'hj) ∈ dgs.zip owe := by
              have hzlen : j < (dgs.zip owe).length := by simp [List.length_zip, hlen]; omega
              rw [← List.getElem_zip (l := dgs) (l' := owe) (i := j) (h := hzlen)]
              exact List.getElem_mem hzlen
            have hcf := (hzip _ hmem_zip).1
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hsrc_f, hdst_f, _⟩ :=
              hfrag.2.2.2.2.2 j (dgs[j]'hjl) (List.getElem?_eq_getElem hjl)
            exact ⟨dgs[j]'hjl, hcf, hsrc_f, hdst_f⟩
        obtain ⟨d0, hd0_car, hd0_src, hd0_dst⟩ := hcar0
        have hkey_f : Whole.key4 f.bytes =
            ⟨false, natBytes 4 orderWitnessSrc4.val, natBytes 4 orderWitnessDst4.val, 0⟩ := by
          rw [key4_of_carries4 hd0_car]; unfold Whole.key4Datagram
          have htos_d : d0.header.tos.toNat = 0 := by rw [← hd0_car.2, (hfw f hf).2.1]
          have hsrc_val : out.header.src.toNat = orderWitnessSrc4.val := he_addr.symm
          rw [hd0_src, hd0_dst, htos_d, hsrc_val, hdst_o, hsrc_bv]
          rfl
        have hofh := (hfw f hf).2.2
        rw [hkey_f] at hofh
        have hord : OrderedRoute4Match [orderWitnessRowUnicast exp, orderWitnessRowBcast exp]
            (addr4 (natBytes 4 orderWitnessDst4.val)) eff.val (some orderWitnessUnicastRouter) := by
          rw [addr4_natBytes]
          exact ⟨0, orderWitnessRowUnicast exp, orderWitness_winner_unicast_first exp eff.val heff_exp, rfl⟩
        generalize hhop : f.nextHop = hop at hofh
        cases hofh with
        | onLink here =>
          have hdir : direct4 (hostOf c [orderWitnessCidr4] [] st.groups4 st.groups6)
              (natBytes 4 orderWitnessSrc4.val) (natBytes 4 orderWitnessDst4.val) = true := by
            simpa [direct] using here
          rw [orderWitness_not_direct' c st.groups4 st.groups6] at hdir; cases hdir
        | cached e _ found _ _ =>
          unfold HostPaths.route at found; rw [hpaths] at found; simp at found
        | static6 _ hv6 => cases hv6
        | byDefault _ _ _ noStatic _ _ _ =>
          simp only [Bool.false_eq_true, ↓reduceIte] at noStatic
          have := noStatic.unique hord; cases this
        | static4 nh _ _ _ matched _ =>
          have hnh : some nh = some orderWitnessUnicastRouter := matched.unique hord
          cases Option.some.inj hnh; rfl
      exact ⟨rfl, hrep, hSwap, hLegacy, hHops⟩
  · exact False.elim (hne rfl)

/-- **Tied non-broadcast unicast static routes (`[10.0.0.2, 10.0.0.3]`):**
`Routes4NoBcastTie` holds and existence equivalence
(`exists_orderedExpire4ReplyOk_iff_of_noBcastTie`) holds, yet
`OrderedFirstHopWithStatic` and `OrderedExpire4ReplyOk` strictly select ONLY
`10.0.0.2` and reject `10.0.0.3`, whereas legacy unordered `FirstHopWithStatic`
admits `10.0.0.3` — demonstrating frame-level non-equivalence under
`Routes4NoBcastTie`. -/
theorem orderWitness_tied_unicast_frame_separation
    {c₀ c : Config} {g4 : List U32} {g6 : List U128}
    {paths : HostPaths} {now : Nat} {exp : U64}
    (hnow : now < exp.val) (hpaths : paths.routes = []) :
    let r4 := [orderWitnessRowUnicast exp, orderWitnessRowUnicastAlt exp]
    let k : PathKey := ⟨false, natBytes 4 orderWitnessSrc4.val, natBytes 4 orderWitnessDst4.val, 0⟩
    Routes4NoBcastTie [orderWitnessCidr4] r4 ∧
    OrderedRoute4Winner r4 orderWitnessDst4.bv now 0 (orderWitnessRowUnicast exp) ∧
    OrderedFirstHopWithStatic (hostOf c [orderWitnessCidr4] [] g4 g6) r4 [] paths now k
      (natBytes 4 orderWitnessUnicastRouter.val) ∧
    (¬ OrderedFirstHopWithStatic (hostOf c [orderWitnessCidr4] [] g4 g6) r4 [] paths now k
      (natBytes 4 orderWitnessUnicastRouterAlt.val)) ∧
    FirstHopWithStatic (hostOf c [orderWitnessCidr4] [] g4 g6) r4 [] paths now k
      (natBytes 4 orderWitnessUnicastRouterAlt.val) ∧
    (∀ (z : Zero) (f : StackBoundary.Frame),
      Whole.key4 f.bytes = k → f.nextHop = natBytes 4 orderWitnessUnicastRouterAlt.val →
      ¬ OrderedExpire4ReplyOk c₀ (hostOf c [orderWitnessCidr4] [] g4 g6) r4 [] paths now z [f]) := by
  intro r4 k
  have hTie : Routes4NoBcastTie [orderWitnessCidr4] r4 := by
    intro dst t gw1 gw2 h1 h2
    obtain ⟨r1, hm1, _, hgw1, _⟩ := h1
    obtain ⟨r2, hm2, _, hgw2, _⟩ := h2
    have hMem : ∀ (gw : BitVec 32) r, r ∈ r4.map toSpecRoute4 → r.gateway = gw →
        bcastHop4 [orderWitnessCidr4] (UScalar.ofNat gw.toNat
          (by have := gw.isLt; change gw.toNat ≤ 4294967295; omega)) = false := by
      intro gw r hm hgw
      simp only [r4, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · subst hgw; exact orderWitness_unicast_false'
      · subst hgw; exact orderWitness_unicastAlt_false
    rw [hMem gw1 r1 hm1 hgw1, hMem gw2 r2 hm2 hgw2]
  have hWin := orderWitness_winner_unicast_tied exp now hnow
  have hOrd : OrderedRoute4Match r4 (addr4 k.destination) now (some orderWitnessUnicastRouter) := by
    rw [show k.destination = natBytes 4 orderWitnessDst4.val from rfl, addr4_natBytes]
    exact ⟨0, orderWitnessRowUnicast exp, hWin, rfl⟩
  have hNotDir : direct (hostOf c [orderWitnessCidr4] [] g4 g6) k.ipv6 k.source k.destination = false := by
    unfold direct; exact orderWitness_not_direct' c g4 g6
  have hNoCached : ∀ e, paths.route k ≠ some e := by
    intro e he; unfold HostPaths.route at he; rw [hpaths] at he; simp at he
  have hOrdYes : OrderedFirstHopWithStatic (hostOf c [orderWitnessCidr4] [] g4 g6) r4 [] paths now k
      (natBytes 4 orderWitnessUnicastRouter.val) :=
    .static4 orderWitnessUnicastRouter rfl hNotDir (fun e he => absurd he (hNoCached e)) hOrd
      (legal_of_not_bcastHop4 c [orderWitnessCidr4] [] g4 g6 k rfl orderWitnessUnicastRouter
        orderWitness_unicast_false')
  have hOrdNoAlt : ¬ OrderedFirstHopWithStatic (hostOf c [orderWitnessCidr4] [] g4 g6) r4 [] paths now k
      (natBytes 4 orderWitnessUnicastRouterAlt.val) := by
    intro hAlt
    generalize hhop : natBytes 4 orderWitnessUnicastRouterAlt.val = hop at hAlt
    cases hAlt with
    | onLink here => rw [hNotDir] at here; cases here
    | cached e _ found _ _ => exact hNoCached e found
    | static6 _ hv6 => cases hv6
    | byDefault _ _ _ noStatic _ _ _ =>
      have hno4 : OrderedRoute4Match r4 (addr4 k.destination) now none := by simpa [k] using noStatic
      have := hno4.unique hOrd; cases this
    | static4 nh _ _ _ matched _ =>
      have hnh : some nh = some orderWitnessUnicastRouter := matched.unique hOrd
      cases Option.some.inj hnh
      have hneq : natBytes 4 orderWitnessUnicastRouter.val ≠ natBytes 4 orderWitnessUnicastRouterAlt.val := by
        decide
      exact hneq hhop.symm
  have hUnordAlt : FirstHopWithStatic (hostOf c [orderWitnessCidr4] [] g4 g6) r4 [] paths now k
      (natBytes 4 orderWitnessUnicastRouterAlt.val) := by
    refine .static4 orderWitnessUnicastRouterAlt.bv rfl hNotDir (fun e he => absurd he (hNoCached e)) ?_
      (legal_of_not_bcastHop4 c [orderWitnessCidr4] [] g4 g6 k rfl orderWitnessUnicastRouterAlt
        orderWitness_unicastAlt_false)
    rw [show k.destination = natBytes 4 orderWitnessDst4.val from rfl, addr4_natBytes]
    refine ⟨toSpecRoute4 (orderWitnessRowUnicastAlt exp), by simp [r4],
      orderWitness_rowUnicastAlt_matches exp now hnow, rfl, ?_⟩
    intro r' hr' _
    simp only [r4, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl <;> simp [toSpecRoute4, orderWitnessRowUnicast, orderWitnessRowUnicastAlt]
  refine ⟨hTie, hWin, hOrdYes, hOrdNoAlt, hUnordAlt, fun z f hkf hfnh hrep => ?_⟩
  obtain ⟨_, _, _, _, _, _, hfw⟩ := hrep
  have hofh := (hfw f List.mem_cons_self).2.2
  rw [hkf, hfnh] at hofh
  exact hOrdNoAlt hofh

end OrderedExpireWitness

#print axioms orderWitness_cacheClean_both_orders
#print axioms orderWitness_expire4ReplyOk_swap_orders
#print axioms orderWitness_bcast_first_no_orderedExpire4ReplyOk
#print axioms orderWitness_bcast_first_steps_iff_elapsed
#print axioms orderWitness_bcast_first_step_separates_ordered_from_legacy
#print axioms orderWitness_bcast_first_end_slot4_silent_ordered
#print axioms orderWitness_unicast_first_end_slot4_ordered
#print axioms orderWitness_tied_unicast_frame_separation

end StackGlue.Poll
