import StackProofs.Top.Glue.PollTcpEgressSpecCore
import StackProofs.Top.Glue.PollLowerLive
import IpLayer.Effect.Host.HeaderFor
import LinkLayer.Effect.Header

/-! Unconditional native dispatch helpers for concrete active TCP steps:
IPv6-disabled next-hop classification, `Ip.want` preservation of
`Chain.resolving_v6 = none`, Ethernet `Link.prepare_header` header shape, and
network `prepare` totality from live Link + IP RFC relations without `ChainInv`
or any `deviceMtu` cap. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_link
open fictionet_interface_datagrams (IpSend SendRefusal)
open fictionet_interface_packets (Frame)
open StackDriven.Prepare (ipLayer ipTakes linkTakes networkTakes)
open StackEffect.Tx (ipMem linkMem)
open Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

private theorem address_v6_is_v6 {x : U128} {a : addresses.Address}
    (h : addresses.Address.v6 x = ok a) : ∃ bytes, a = .V6 bytes := by
  unfold addresses.Address.v6 at h
  simp only [lift, bind_ok, ok.injEq] at h
  exact ⟨_, h.symm⟩

private theorem next_hop6_at_loop_is_v6
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : fictionet_layer_ip.Config) (i i1 : Usize) (t : R6)
    (destination : U128) (tick : U64) (addrs : Slice fictionet_layer_ip.Cidr6)
    (idx : Usize) (hop : addresses.Address)
    (h : fictionet_layer_ip.Host.next_hop6_at_loop mem c i i1 t destination tick addrs idx =
      ok (some hop)) :
    ∃ bytes, hop = .V6 bytes := by
  have hGwV6 : ∀ (hRun :
      (if c.gateway6 = 0#u128 then ok none
       else do let a ← addresses.Address.v6 c.gateway6; ok (some a)) = ok (some hop)),
      ∃ bytes, hop = .V6 bytes := by
    intro hRun
    by_cases hGw : c.gateway6 = 0#u128
    · simp only [hGw, ↓reduceIte, ok.injEq] at hRun; cases hRun
    · simp only [hGw, ↓reduceIte] at hRun
      obtain ⟨a, hV6, hEq⟩ := Library.bind_ok_inv hRun
      cases Option.some.inj (Library.ok_inj hEq); exact address_v6_is_v6 hV6
  have hBase : ∀ (hRun :
      (if i1 > 0#usize then do
        let s ← mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref t
        let o ← fictionet_layer_ip.routes.lookup6 s i1 destination tick
        match o with
        | none =>
          if c.gateway6 = 0#u128 then ok none
          else do let a ← addresses.Address.v6 c.gateway6; ok (some a)
        | some gw => do let a ← addresses.Address.v6 gw; ok (some a)
      else
        if c.gateway6 = 0#u128 then ok none
        else do let a ← addresses.Address.v6 c.gateway6; ok (some a)) = ok (some hop)),
      ∃ bytes, hop = .V6 bytes := by
    intro hRun
    by_cases hR6 : i1 > 0#usize
    · simp only [hR6, ↓reduceIte] at hRun
      obtain ⟨_, _, hRun⟩ := Library.bind_ok_inv hRun
      obtain ⟨o, _, hRun⟩ := Library.bind_ok_inv hRun
      cases o with
      | none => exact hGwV6 hRun
      | some gw =>
        obtain ⟨a, hV6, hEq⟩ := Library.bind_ok_inv hRun
        cases Option.some.inj (Library.ok_inj hEq); exact address_v6_is_v6 hV6
    · simp only [hR6, ↓reduceIte] at hRun; exact hGwV6 hRun
  have hFuel : ∀ fuel idx, i.val - idx.val ≤ fuel →
      fictionet_layer_ip.Host.next_hop6_at_loop mem c i i1 t destination tick addrs idx =
        ok (some hop) → ∃ bytes, hop = .V6 bytes := by
    intro fuel
    induction fuel with
    | zero =>
      intro idx hLe hRun
      unfold fictionet_layer_ip.Host.next_hop6_at_loop at hRun
      have hNotLt : ¬ idx < i := by change ¬ idx.val < i.val; omega
      simp only [hNotLt, ↓reduceIte] at hRun
      exact hBase hRun
    | succ fuel ih =>
      intro idx hLe hRun
      unfold fictionet_layer_ip.Host.next_hop6_at_loop at hRun
      by_cases hLt : idx < i
      · simp only [hLt, ↓reduceIte] at hRun
        obtain ⟨_, _, hRun⟩ := Library.bind_ok_inv hRun
        obtain ⟨_, _, hRun⟩ := Library.bind_ok_inv hRun
        obtain ⟨i2, _, hRun⟩ := Library.bind_ok_inv hRun
        obtain ⟨i3, _, hRun⟩ := Library.bind_ok_inv hRun
        by_cases hEq23 : i2 = i3
        · simp only [hEq23, ↓reduceIte] at hRun
          obtain ⟨a, hV6, hEq⟩ := Library.bind_ok_inv hRun
          cases Option.some.inj (Library.ok_inj hEq)
          exact address_v6_is_v6 hV6
        · simp only [hEq23, ↓reduceIte] at hRun
          obtain ⟨idx1, hAdd, hRec⟩ := Library.bind_ok_inv hRun
          have hStep : idx1.val = idx.val + 1 := by
            have hVal : idx.val < i.val := hLt
            have hLeMax : idx.val + 1 ≤ Usize.max := by
              have hi : i.val ≤ Usize.max := by scalar_tac
              omega
            obtain ⟨sum, hSum, hSumVal⟩ :=
              Library.ok_of_spec (Usize.add_spec (x := idx) (y := 1#usize) hLeMax)
            cases Library.ok_inj (hSum.symm.trans hAdd)
            exact hSumVal
          exact ih idx1 (by have hVal : idx.val < i.val := hLt; omega) hRec
      · simp only [hLt, ↓reduceIte] at hRun
        exact hBase hRun
  exact hFuel (i.val - idx.val) idx (Nat.le_refl _) h

private theorem next_hop6_is_v6
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (destination : U128) (hop : addresses.Address)
    (h : fictionet_layer_ip.Host.next_hop6 mem host destination = ok (some hop)) :
    ∃ bytes, hop = .V6 bytes := by
  unfold fictionet_layer_ip.Host.next_hop6 fictionet_layer_ip.Host.next_hop6_at at h
  obtain ⟨i, _, h⟩ := Library.bind_ok_inv h
  by_cases hMc : i = 255#u128
  · simp only [hMc, ↓reduceIte] at h
    obtain ⟨a, hV6, hEq⟩ := Library.bind_ok_inv h
    cases Option.some.inj (Library.ok_inj hEq)
    exact address_v6_is_v6 hV6
  · simp only [hMc, ↓reduceIte] at h
    obtain ⟨i1, _, h⟩ := Library.bind_ok_inv h
    by_cases hLl : i1 = 1018#u128
    · simp only [hLl, ↓reduceIte] at h
      obtain ⟨a, hV6, hEq⟩ := Library.bind_ok_inv h
      cases Option.some.inj (Library.ok_inj hEq)
      exact address_v6_is_v6 hV6
    · simp only [hLl, ↓reduceIte] at h
      obtain ⟨addrs, _, hLoop⟩ := Library.bind_ok_inv h
      exact next_hop6_at_loop_is_v6 mem host.config host.v6_len host.routes6_len host.routes6
        destination host.now addrs 0#usize hop hLoop

/-- When `Link.supports_family` refuses an offer destination and IP produces a
ready header, both the destination and IP's chosen next hop are IPv6 addresses
on a link with IPv6 disabled (`v6DisabledHop`). -/
theorem ip_ready_v6_next_hop_disabled
    {s : Stack R MB} {request : IpSend U32 Unit} {header : layer.Header (Frame U32)}
    (notCarried : Link.supports_family linkMem s.link request.destination = ok false)
    (ipReady : (ipLayer R MB).header s.ip request = ok (.Now header, s.ip)) :
    LinkEffect.v6DisabledHop s.link request.destination ∧
    LinkEffect.v6DisabledHop s.link header.requested.next_hop := by
  have hDest : LinkEffect.v6DisabledHop s.link request.destination := by
    rw [LinkEffect.supports_family_eq] at notCarried
    cases hD : request.destination with
    | V4 _ => simp only [hD, ok.injEq, Bool.true_eq_false] at notCarried
    | V6 bytes =>
      simp only [hD, ok.injEq, Bool.not_eq_false', decide_eq_true_eq] at notCarried
      exact ⟨⟨bytes, rfl⟩, notCarried⟩
  refine ⟨hDest, ?_⟩
  obtain ⟨⟨dBytes, hD⟩, hMtu⟩ := hDest
  change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
    (ipMem R MB) s.ip request = _ at ipReady
  unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
    at ipReady
  obtain ⟨answer, read, returned⟩ := Library.bind_ok_inv ipReady
  obtain ⟨rfl, _⟩ := Library.ok_pair_inj returned
  cases (IpEffect.header_for_effect (ipMem R MB) _ _ _).mp read with
  | unspecified hV4 _ _ _ _ _ | held hV4 _ _ _ _ _ | anyIp hV4 _ _ _ _ _ _ =>
    rw [hD] at hV4; cases hV4
  | v6 _ found hdrTo =>
    cases IpEffect.header_to_to_run hdrTo
    cases (IpEffect.hop6_for_effect (ipMem R MB) _ _ _ _).mp found with
    | fits route _ _ =>
      cases (IpEffect.route6_for_effect (ipMem R MB) _ _ _ _).mp route with
      | checked _ _ _ _ _ _ _ pick =>
        cases pick with
        | unspecified _ _ hop6 =>
          exact ⟨next_hop6_is_v6 (ipMem R MB) _ _ _ hop6, hMtu⟩
        | cached _ _ made =>
          exact ⟨address_v6_is_v6 made, hMtu⟩
        | lookup _ _ lk =>
          cases lk with
          | held _ hop6 | anyIp _ _ hop6 =>
            exact ⟨next_hop6_is_v6 (ipMem R MB) _ _ _ hop6, hMtu⟩
  | v6Refused _ found =>
    cases (IpEffect.hop6_for_effect (ipMem R MB) _ _ _ _).mp found with
    | refused route =>
      cases (IpEffect.route6_for_effect (ipMem R MB) _ _ _ _).mp route with
      | checked _ _ _ _ _ _ _ pick =>
        cases pick with
        | lookup _ _ lk => cases lk

private theorem host_header4_with_wakes
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (send : IpSend U32 Unit) (src dst : U32) (hop : Option addresses.Address) (ww iw : U64) :
    fictionet_layer_ip.Host.header4 mem { h with want_wake := ww, ident4_wake := iw } send src dst hop =
      fictionet_layer_ip.Host.header4 mem h send src dst hop := by
  have hPm : fictionet_layer_ip.Host.payload_max4 mem { h with want_wake := ww, ident4_wake := iw } dst =
      fictionet_layer_ip.Host.payload_max4 mem h dst := rfl
  have hDf : fictionet_layer_ip.Host.send_df4 mem { h with want_wake := ww, ident4_wake := iw } send.df_mode dst =
      fictionet_layer_ip.Host.send_df4 mem h send.df_mode dst := rfl
  unfold fictionet_layer_ip.Host.header4
  simp only [hPm, hDf]

private theorem host_gateway4_hop_with_wakes
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (gw : U32) (ww iw : U64) :
    fictionet_layer_ip.Host.gateway4_hop mem { h with want_wake := ww, ident4_wake := iw } gw =
      fictionet_layer_ip.Host.gateway4_hop mem h gw := rfl

private theorem host_next_hop4_v4_at_loop_with_wakes
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (dst : U32) (tick : U64) (addrs : Slice fictionet_layer_ip.Cidr4) (idx : Usize) (ww iw : U64) :
    let run := fun w i k =>
      fictionet_layer_ip.Host.next_hop4_v4_at_loop mem h.config h.v4 h.v4_len h.v6 h.v6_len
        h.last4 h.last6 h.limit h.limit4 h.icmp h.payload_max h.routes4_len h.routes6_len
        h.now h.last4_until h.last6_until h.routes4 h.routes6 w h.redirect4_src
        h.redirect4_dst h.redirect4_tos h.redirect4_set h.redirect4_gw h.groups4_len
        h.groups6_len h.groups4 h.groups6 h.pmtu6 h.path_mtu_entries h.has_pmtu4 h.has_pmtu6
        h.ident4 i h.link_mtu6 h.six h.acquiring4 h.pmtu4 h.address_limits h.route_limits
        dst tick addrs k
    run ww iw idx = run h.want_wake h.ident4_wake idx := by
  intro run
  have hFuel : ∀ fuel idx, h.v4_len.val - idx.val ≤ fuel →
      run ww iw idx = run h.want_wake h.ident4_wake idx := by
    intro fuel
    induction fuel with
    | zero =>
      intro idx hLe
      dsimp only [run]
      unfold fictionet_layer_ip.Host.next_hop4_v4_at_loop
      have hNotLt : ¬ idx < h.v4_len := by change ¬ idx.val < h.v4_len.val; omega
      simp only [hNotLt, ↓reduceIte, host_gateway4_hop_with_wakes mem h _ ww iw]
    | succ fuel ih =>
      intro idx hLe
      dsimp only [run]
      unfold fictionet_layer_ip.Host.next_hop4_v4_at_loop
      by_cases hLt : idx < h.v4_len
      · simp only [hLt, ↓reduceIte]
        have hVal : idx.val < h.v4_len.val := hLt
        have hHi : h.v4_len.val ≤ Usize.max := by scalar_tac
        obtain ⟨idx1, hAddEq, hIdx1Val⟩ := Library.ok_of_spec
          (Usize.add_spec (x := idx) (y := 1#usize) (by change idx.val + 1 ≤ Usize.max; omega))
        have hRec := ih idx1 (by change idx1.val = idx.val + 1 at hIdx1Val; omega)
        simp only [hAddEq, bind_ok]
        exact congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
          congrArg _ (funext fun _ => congrArg _ (funext fun _ => by split <;> [rfl; exact hRec]))))
      · simp only [hLt, ↓reduceIte, host_gateway4_hop_with_wakes mem h _ ww iw]
  exact hFuel (h.v4_len.val - idx.val) idx (Nat.le_refl _)

private theorem host_header_any_ip4_with_wakes
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (send : IpSend U32 Unit) (src dst : U32) (ww iw : U64) :
    fictionet_layer_ip.Host.header_any_ip4 mem { h with want_wake := ww, ident4_wake := iw } send src dst =
      fictionet_layer_ip.Host.header_any_ip4 mem h send src dst := by
  have hNh : fictionet_layer_ip.Host.next_hop4_v4_at mem { h with want_wake := ww, ident4_wake := iw }
      dst h.now = fictionet_layer_ip.Host.next_hop4_v4_at mem h dst h.now := by
    unfold fictionet_layer_ip.Host.next_hop4_v4_at
    simp only [host_next_hop4_v4_at_loop_with_wakes mem h dst h.now _ 0#usize ww iw]
  unfold fictionet_layer_ip.Host.header_any_ip4
  simp only [hNh, host_header4_with_wakes]

private theorem host_hop6_for_with_wakes
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (send : IpSend U32 Unit) (dst : U128) (ww iw : U64) :
    fictionet_layer_ip.Host.hop6_for mem { h with want_wake := ww, ident4_wake := iw } send dst =
      fictionet_layer_ip.Host.hop6_for mem h send dst := by
  have hH6 : ∀ s, fictionet_layer_ip.Host.holds6 mem { h with want_wake := ww, ident4_wake := iw } s =
      fictionet_layer_ip.Host.holds6 mem h s := fun _ => rfl
  have hA6 : ∀ s, fictionet_layer_ip.v6.Host.any_ip_ours6 mem { h with want_wake := ww, ident4_wake := iw } s =
      fictionet_layer_ip.v6.Host.any_ip_ours6 mem h s := fun _ => rfl
  have hN6 : fictionet_layer_ip.Host.next_hop6 mem { h with want_wake := ww, ident4_wake := iw } dst =
      fictionet_layer_ip.Host.next_hop6 mem h dst := rfl
  have hP6 : fictionet_layer_ip.Host.payload_max6 mem { h with want_wake := ww, ident4_wake := iw } dst =
      fictionet_layer_ip.Host.payload_max6 mem h dst := rfl
  unfold fictionet_layer_ip.Host.hop6_for fictionet_layer_ip.Host.route6_for
  cases send.source <;> simp only [hH6, hA6, hN6, hP6]

private theorem host_header_for_with_wakes
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (req : IpSend U32 Unit) (ww iw : U64) :
    fictionet_layer_ip.Host.header_for mem { h with want_wake := ww, ident4_wake := iw } req =
      fictionet_layer_ip.Host.header_for mem h req := by
  have hH4 : ∀ s, fictionet_layer_ip.Host.holds4 mem { h with want_wake := ww, ident4_wake := iw } s =
      fictionet_layer_ip.Host.holds4 mem h s := fun _ => rfl
  have hA4 : ∀ s, fictionet_layer_ip.v4.Host.any_ip_ours4 mem { h with want_wake := ww, ident4_wake := iw } s =
      fictionet_layer_ip.v4.Host.any_ip_ours4 mem h s := fun _ => rfl
  have hN4 : ∀ s d t tk,
      fictionet_layer_ip.Host.next_hop4_for_at mem { h with want_wake := ww, ident4_wake := iw } s d t tk =
        fictionet_layer_ip.Host.next_hop4_for_at mem h s d t tk := fun _ _ _ _ => rfl
  have hH4L : ∀ (s : IpSend U32 Unit) (src dst : U32) (hop : Option addresses.Address) p,
      fictionet_layer_ip.Host.header4 mem
          { { h with want_wake := ww, ident4_wake := iw } with last4 := p } s src dst hop =
        fictionet_layer_ip.Host.header4 mem { h with last4 := p } s src dst hop :=
    fun s src dst hop p => host_header4_with_wakes mem { h with last4 := p } s src dst hop ww iw
  unfold fictionet_layer_ip.Host.header_for
  cases req.destination with
  | V6 _ => simp only [host_hop6_for_with_wakes]
  | V4 _ =>
    cases req.source with
    | V6 _ => rfl
    | V4 _ =>
      cases req.hop_limit <;>
        simp only [bind_ok, uncurry_apply_pair, hN4, hH4, hA4, host_header_any_ip4_with_wakes,
          hH4L]

private theorem ip_want_only_updates_wakes
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {s s' : fictionet_layer_ip.Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {tick : U64} {req : IpSend U32 Unit}
    (ran : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want
      mem s tick req = ok s') :
    ∃ ww iw, s' = { s with host := { s.host with want_wake := ww, ident4_wake := iw } } := by
  have hFallback : ∀ (h : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (eff : U64),
      (∃ iw, h = { s.host with ident4_wake := iw }) →
      (do
        let i3 ← core.num.U64.MAX - 1000#u64
        if eff < i3 then do
          let i4 ← eff + 1000#u64
          ok { s with host := { h with want_wake := i4 } }
        else ok { s with host := { h with want_wake := 0#u64 } }) = ok s' →
      ∃ ww iw, s' = { s with host := { s.host with want_wake := ww, ident4_wake := iw } } := by
    rintro h eff ⟨iw, rfl⟩ hRun
    obtain ⟨cut, _, hRun⟩ := Library.bind_ok_inv hRun
    by_cases hLt : eff < cut
    · simp only [hLt, ↓reduceIte] at hRun
      obtain ⟨w, _, hEq⟩ := Library.bind_ok_inv hRun
      exact ⟨w, iw, (Library.ok_inj hEq).symm⟩
    · simp only [hLt, ↓reduceIte] at hRun
      exact ⟨0#u64, iw, (Library.ok_inj hRun).symm⟩
  unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want
    at ran
  obtain ⟨now1, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨ans, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨b, _, ran⟩ := Library.bind_ok_inv ran
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at ran
    exact ⟨s.host.want_wake, s.host.ident4_wake, (Library.ok_inj ran).symm⟩
  | true =>
    simp only [↓reduceIte] at ran
    obtain ⟨eff, _, ran⟩ := Library.bind_ok_inv ran
    cases hSrc : req.source with
    | V6 _ =>
      simp only [hSrc] at ran
      exact hFallback s.host eff ⟨s.host.ident4_wake, rfl⟩ ran
    | V4 _ =>
      simp only [hSrc] at ran
      cases hDst : req.destination with
      | V6 _ =>
        simp only [hDst] at ran
        exact hFallback s.host eff ⟨s.host.ident4_wake, rfl⟩ ran
      | V4 _ =>
        simp only [hDst] at ran
        obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
        obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
        obtain ⟨o, _, ran⟩ := Library.bind_ok_inv ran
        obtain ⟨⟨c, p, i2⟩, hTriple, ran⟩ := Library.bind_ok_inv ran
        have hCP : c = s.host.config ∧ p = s.host.path_mtu_entries := by
          cases o with
          | none =>
            obtain ⟨hc, hpi⟩ := Prod.mk.inj (Library.ok_inj hTriple)
            exact ⟨hc.symm, (Prod.mk.inj hpi).1.symm⟩
          | some wake =>
            rcases hPmtu : s.host.path_mtu_entries with ⟨count, count6⟩
            simp only [hPmtu] at hTriple
            obtain ⟨b1, _, hTriple⟩ := Library.bind_ok_inv hTriple
            obtain ⟨⟨c1, wake1⟩, hC1, hTriple⟩ := Library.bind_ok_inv hTriple
            obtain ⟨i3, _, hEq⟩ := Library.bind_ok_inv hTriple
            obtain ⟨hc, hpi⟩ := Prod.mk.inj (Library.ok_inj hEq)
            have hp : (count, count6) = p := (Prod.mk.inj hpi).1
            have hC1Eq : c1 = s.host.config := by
              cases b1 with
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hC1
                exact (Prod.mk.inj (Library.ok_inj hC1)).1.symm
              | true =>
                simp only [↓reduceIte] at hC1
                by_cases hCnt : (count != 0#usize) = true
                · simp only [hCnt, ↓reduceIte] at hC1
                  obtain ⟨_, _, hC1⟩ := Library.bind_ok_inv hC1; obtain ⟨_, _, hC1⟩ := Library.bind_ok_inv hC1
                  obtain ⟨_, _, hC1⟩ := Library.bind_ok_inv hC1; obtain ⟨_, _, hC1⟩ := Library.bind_ok_inv hC1
                  obtain ⟨_, _, hC1⟩ := Library.bind_ok_inv hC1; obtain ⟨_, _, hC1⟩ := Library.bind_ok_inv hC1
                  exact (Prod.mk.inj (Library.ok_inj hC1)).1.symm
                · simp only [hCnt] at hC1; exact (Prod.mk.inj (Library.ok_inj hC1)).1.symm
            exact ⟨hc.symm.trans hC1Eq, hp.symm⟩
        obtain ⟨rfl, rfl⟩ := hCP
        by_cases hEff : eff < i2
        · simp only [uncurry_apply_pair, hEff, ↓reduceIte] at ran
          exact ⟨s.host.want_wake, i2, (Library.ok_inj ran).symm⟩
        · simp only [uncurry_apply_pair, hEff, ↓reduceIte] at ran
          exact hFallback { s.host with ident4_wake := i2 } eff ⟨i2, rfl⟩ ran

/-- After an IP `.Later` header answer, `Ip.want` updates only wake fields, so
`Chain.resolving_v6` on `(Link, waitingIp)` still sees `.Later` from IP and
returns `none` without modifying state. -/
theorem ip_want_keeps_resolving_v6_none
    {link : StackDriven.LinkState} {ip waitingIp : StackDriven.IpState R MB}
    {pending : layer.Pending (Frame U32)} {tick : U64} {req : IpSend U32 Unit}
    (waiting : (ipLayer R MB).header ip req = ok (.Later, ip))
    (want : (ipLayer R MB).want ip tick req = ok waitingIp) :
    (networkTakes R MB).LayerInst.resolving_v6 ⟨link, waitingIp, pending⟩ req =
      ok (none, ⟨link, waitingIp, pending⟩) := by
  obtain ⟨ww, iw, rfl⟩ := ip_want_only_updates_wakes (ipMem R MB) want
  have hStillLater : (ipLayer R MB).header
      { ip with host := { ip.host with want_wake := ww, ident4_wake := iw } } req =
      ok (.Later, { ip with host := { ip.host with want_wake := ww, ident4_wake := iw } }) := by
    change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
      (ipMem R MB) ip req = _ at waiting
    unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
      at waiting
    obtain ⟨ans, hFor, hEq⟩ := Library.bind_ok_inv waiting
    cases (Prod.mk.inj (Library.ok_inj hEq)).1
    change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
      (ipMem R MB) _ req = _
    unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
    rw [host_header_for_with_wakes, hFor, bind_ok]
  change layer.Chain.Insts.Fictionet_coreLayerLayer.resolving_v6 (ipTakes R MB) (ipLayer R MB)
    linkTakes StackDriven.Prepare.linkTold (StackDriven.Prepare.ipLearns R MB)
    ⟨link, _, pending⟩ req = _
  unfold layer.Chain.Insts.Fictionet_coreLayerLayer.resolving_v6
  rw [hStillLater, bind_ok]
  simp only [layer.Layer.resolving_v6.default, bind_ok, uncurry_apply_pair]

private theorem link_prepare_header_of_decide_now
    {link link' : StackDriven.LinkState} {req : Frame U32}
    {dHdr : layer.Header (Std.Array U8 6#usize × Usize)}
    {ans : layer.Sending (Std.Array U8 6#usize) SendRefusal}
    (hDec : Link.decide linkMem link req = ok (.Now dHdr))
    (h : Link.prepare_header linkMem link req = ok (ans, link')) :
    ans = .Now { len := dHdr.len, requested := dHdr.requested.1, least := dHdr.least } := by
  unfold Link.prepare_header at h
  rw [hDec, bind_ok] at h
  rcases hReq : dHdr.requested with ⟨toMac, slot⟩
  change (let («to», s) := dHdr.requested;
    if (s != core.num.Usize.MAX) = true then do
      let self1 ← Link.remember_neighbour linkMem link s
      ok (.Now { len := dHdr.len, requested := «to», least := dHdr.least }, self1)
    else ok (.Now { len := dHdr.len, requested := «to», least := dHdr.least }, link)) =
    ok (ans, link') at h
  rw [hReq] at h
  dsimp only at h
  by_cases hSlot : (slot != core.num.Usize.MAX) = true
  · simp only [hSlot, ↓reduceIte] at h
    obtain ⟨_, _, hEq⟩ := Library.bind_ok_inv h
    exact (Prod.mk.inj (Library.ok_inj hEq)).1.symm
  · simp only [hSlot] at h
    exact (Prod.mk.inj (Library.ok_inj h)).1.symm

/-- On an Ethernet link, any `.Now` answer from `Link.prepare_header` has exact
length `HEADER` and minimum frame `MIN_FRAME`. -/
theorem link_prepare_header_ethernet_now
    {link link' : StackDriven.LinkState} {req : Frame U32}
    {hdr : layer.Header (Std.Array U8 6#usize)}
    (medium : link.medium = .Ethernet)
    (ready : Link.prepare_header linkMem link req = ok (.Now hdr, link')) :
    hdr = ⟨HEADER, hdr.requested, MIN_FRAME⟩ := by
  have hOrig := ready
  unfold Link.prepare_header at ready
  obtain ⟨dec, hDec, hTail⟩ := Library.bind_ok_inv ready
  cases dec with
  | Later | Never _ => cases (Prod.mk.inj (Library.ok_inj hTail)).1
  | Now dHdr =>
    have hAns := link_prepare_header_of_decide_now hDec hOrig
    cases layer.Sending.Now.inj hAns
    have hRun := (LinkEffect.decide_effect linkMem link req (.Now dHdr)).mp hDec
    generalize hDecEq : layer.Sending.Now dHdr = decVal at hRun
    cases hRun with
    | @answer o _ noDest =>
      cases o with
      | Now hd =>
        rw [noDest hd rfl] at medium
        cases medium
      | Later | Never _ => cases hDecEq
    | now _ _ _ =>
      cases layer.Sending.Now.inj hDecEq
      rfl

theorem ip_header_of_host_header_for
    {ip : StackDriven.IpState R MB} {req : IpSend U32 Unit}
    {ans : layer.Sending (Frame U32) SendRefusal}
    (h : fictionet_layer_ip.Host.header_for (ipMem R MB) ip.host { req with options := () } = ok ans) :
    (ipLayer R MB).header ip req = ok (ans, ip) := by
  have hOpt : { req with options := () } = req := by
    cases req with
    | mk _ _ _ _ _ _ opts _ _ _ => cases opts; rfl
  rw [hOpt] at h
  change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
    (ipMem R MB) ip req = ok (ans, ip)
  unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
  rw [h, bind_ok]

theorem link_prepare_header_never_eq
    {link link' : StackDriven.LinkState} {req : Frame U32} {why : SendRefusal}
    (h : Link.prepare_header linkMem link req = ok (.Never why, link')) :
    link' = link := by
  have hOrig := h
  unfold Link.prepare_header at h
  obtain ⟨dec, hDec, hTail⟩ := Library.bind_ok_inv h
  cases dec with
  | Now dHdr => cases link_prepare_header_of_decide_now hDec hOrig
  | Later => cases (Prod.mk.inj (Library.ok_inj hTail)).1
  | Never _ => exact (Prod.mk.inj (Library.ok_inj hTail)).2.symm

theorem link_prepare_header_later_eq
    {link link' : StackDriven.LinkState} {req : Frame U32}
    (h : Link.prepare_header linkMem link req = ok (.Later, link')) :
    link' = link := by
  have hOrig := h
  unfold Link.prepare_header at h
  obtain ⟨dec, hDec, hTail⟩ := Library.bind_ok_inv h
  cases dec with
  | Now dHdr => cases link_prepare_header_of_decide_now hDec hOrig
  | Later => exact (Prod.mk.inj (Library.ok_inj hTail)).2.symm
  | Never _ => cases (Prod.mk.inj (Library.ok_inj hTail)).1

private theorem link_header_len_le_header
    {link headed : StackDriven.LinkState} {req : Frame U32}
    {offer : layer.Header fictionet_interface_frames.Device}
    (h : linkTakes.LayerInst.header link req = ok (.Now offer, headed)) :
    offer.len.val ≤ HEADER.val := by
  have hRead := LinkEffect.header_answer_of_ok linkMem link headed req (.Now offer) h
  cases (LinkEffect.header_effect linkMem link req (.Now offer)).mp hRead with
  | bare _ _ _ => simp [HEADER]
  | v4 _ _ _ hV4 => cases hV4; exact Nat.le_refl _
  | v6 _ _ _ _ hV6 => cases hV6; exact Nat.le_refl _

private theorem link_want_retry_of_live
    {s waiting : StackDriven.LinkState} {tick wake : U64} {request : Frame U32}
    (want : linkTakes.LayerInst.want s tick request = ok waiting)
    (wakes : linkTakes.LayerInst.wake waiting = ok wake) :
    ∃ retry, linkTakes.LayerInst.want_retry s tick request = ok (some retry, waiting) := by
  change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want linkMem s tick request = _ at want
  change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake linkMem waiting = _ at wakes
  change ∃ retry, Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want_retry
    linkMem s tick request = ok (some retry, waiting)
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want_retry
  rw [want, bind_ok, wakes, bind_ok]
  split
  · split <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- Live Link and IP RFC relations with `HEADER.val + ipBound ≤ Usize.max`
guarantee that the composed network chain's `prepare` succeeds on any pending
tag and tick (discharging the post-retry `lower` obligation in all five TCP
retry cases without `ChainInv` or any `deviceMtu` cap). -/
theorem network_prepare_ok_of_live
    {LE LF LU LW LN LQ LA : Type} {linkApi : Api StackDriven.LinkState LQ LA}
    {linkRfc : Machines.Rfc LE LF LU LW LN}
    {linkReading linkBound linkBack linkBackUp linkRel linkSized linkSizedDown linkLogs linkHistory}
    {IE IF IU IW IN IQ IA : Type} {ipApi : Api (StackDriven.IpState R MB) IQ IA}
    {ipRfc : Machines.Rfc IE IF IU IW IN}
    {ipReading ipBound ipBack ipBackUp ipRel ipSized ipSizedDown ipWait ipArrival ipLogs ipHistory}
    (linkSpec : MeetsRfc linkTakes linkApi linkRfc
      linkReading linkBound linkBack linkBackUp linkRel linkSized linkSizedDown)
    (ipSpec : MeetsRfc (ipTakes R MB) ipApi ipRfc
      ipReading ipBound ipBack ipBackUp ipRel ipSized ipSizedDown ipWait ipArrival)
    (retryCalls : JoinCalls linkTakes.LayerInst (ipLayer R MB)
      (fun state history => ∃ log, ipRel state log history))
    (bound : HEADER.val + ipBound ≤ Usize.max)
    {link : StackDriven.LinkState} {ip : StackDriven.IpState R MB}
    (linkLive : linkRel link linkLogs linkHistory)
    (ipLive : ipRel ip ipLogs ipHistory)
    (pending : layer.Pending (Frame U32)) (tick : U64) :
    ∃ lowerOffer finalNetwork,
      (networkTakes R MB).LayerInst.prepare ⟨link, ip, pending⟩ tick =
        ok (lowerOffer, finalNetwork) := by
  suffices ∀ (L : layer.Layer StackDriven.LinkState (Frame U32) fictionet_interface_frames.Device SendRefusal)
      (U : layer.Layer (StackDriven.IpState R MB) (IpSend U32 Unit) (Frame U32) SendRefusal),
      L = linkTakes.LayerInst → U = ipLayer R MB →
      ∃ o l' ip' p', layer.prepare_through L U link ip pending tick = ok (o, l', ip', p') by
    obtain ⟨o, l', ip', p', h⟩ := this linkTakes.LayerInst (ipLayer R MB) rfl rfl
    refine ⟨o, ⟨l', ip', p'⟩, ?_⟩
    change layer.Chain.Insts.Fictionet_coreLayerLayer.prepare (ipTakes R MB) (ipLayer R MB)
      linkTakes StackDriven.Prepare.linkTold (StackDriven.Prepare.ipLearns R MB)
      ⟨link, ip, pending⟩ tick = _
    unfold layer.Chain.Insts.Fictionet_coreLayerLayer.prepare
    rw [h, bind_ok]
    rfl
  intro L U hL hU
  unfold layer.prepare_through
  obtain ⟨oLink, link1, _, hLinkPrep, link1Live, _⟩ := linkSpec.prepare tick linkLive
  rw [← hL] at hLinkPrep
  simp only [hLinkPrep, bind_ok, uncurry_apply_pair]
  cases oLink with
  | some hdr => exact ⟨some hdr, link1, ip, .Lower, rfl⟩
  | none =>
    obtain ⟨oIp, ip1, _, hIpPrep, _, _, ipOffers, _⟩ := ipSpec.prepare tick ipLive
    change (ipLayer R MB).prepare ip tick = ok (oIp, ip1) at hIpPrep
    rw [← hU] at hIpPrep
    simp only [hIpPrep, bind_ok, uncurry_apply_pair]
    cases oIp with
    | none => exact ⟨none, link1, ip1, .Nothing, rfl⟩
    | some unit =>
      obtain ⟨ans, link2, hLinkHdr, link2Live, _, _, _⟩ := linkSpec.header unit.requested link1Live
      have hLinkHdrL : L.header link1 unit.requested = ok (ans, link2) := hL ▸ hLinkHdr
      simp only [hLinkHdrL, bind_ok, uncurry_apply_pair]
      cases ans with
      | Now outer =>
        have hOuterLen := link_header_len_le_header hLinkHdr
        have hUnitLen := (ipOffers unit rfl).1
        obtain ⟨endLen, hAdd, _⟩ := Library.ok_of_spec
          (Usize.add_spec (x := outer.len) (y := unit.len) (by omega))
        simp only [hAdd, bind_ok]
        by_cases hLt : endLen < outer.least
        · simp only [hLt, ↓reduceIte]; exact ⟨_, _, _, _, rfl⟩
        · simp only [hLt, ↓reduceIte]; exact ⟨_, _, _, _, rfl⟩
      | Never why =>
        obtain ⟨ip2, _, hUnsent, _⟩ := (ipOffers unit rfl).2.2.2.2.1 why
        change (ipLayer R MB).unsent ip1 tick why = ok ip2 at hUnsent
        rw [← hU] at hUnsent
        obtain ⟨oNext, link3, _, hLinkPrep2, _, _⟩ := linkSpec.prepare tick link2Live
        rw [← hL] at hLinkPrep2
        unfold layer.prepare_lower
        simp only [hUnsent, hLinkPrep2, bind_ok, uncurry_apply_pair]
        cases oNext <;> simp only [bind_ok, uncurry_apply_pair] <;> exact ⟨_, _, _, _, rfl⟩
      | Later =>
        obtain ⟨waiting, _, hWant, waitingLive, _⟩ := linkSpec.want tick unit.requested link2Live
        obtain ⟨firstWake, hWakes, _⟩ := linkSpec.wake waitingLive
        obtain ⟨retry, hWantRetry⟩ := link_want_retry_of_live hWant hWakes
        obtain ⟨token, hResolving, _⟩ := LinkEffect.resolving_v6_read waiting unit.requested
        change linkTakes.LayerInst.resolving_v6 waiting unit.requested =
          ok (token, waiting) at hResolving
        obtain ⟨oNext, link5, _, hLinkPrep2, link5Live, _⟩ := linkSpec.prepare tick waitingLive
        obtain ⟨finalWake, hFinalWake, _⟩ := linkSpec.wake link5Live
        obtain ⟨deferredIp, _, hDeferred, deferredRel, _⟩ := (ipOffers unit rfl).2.2.2.2.2
        have hWaitV6 : ∀ hop, U.waiting_for_v6 ip1 hop = ok ip1 := fun _ => by rw [hU]; rfl
        have hDeferFor : ∀ r, ∃ ip3, U.deferred_for ip1 tick r = ok ip3 := fun r => by
          rw [hU]
          obtain ⟨ip3, hDf, _⟩ := retryCalls.defer hDeferred ⟨_, deferredRel.1⟩ r
          exact ⟨ip3, hDf⟩
        rw [← hL] at hWantRetry hResolving hLinkPrep2 hFinalWake
        unfold layer.prepare_lower
        simp only [hWantRetry, hResolving, hLinkPrep2, bind_ok, uncurry_apply_pair]
        have hDeferGoal : ∀ {o' : Option (layer.Header fictionet_interface_frames.Device)}
            {p'' : layer.Pending (Frame U32)} (r : layer.Retry),
            ∃ (o : Option (layer.Header fictionet_interface_frames.Device))
              (l' : StackDriven.LinkState) (ip' : StackDriven.IpState R MB)
              (p' : layer.Pending (Frame U32)),
              (do let upper3 ← U.deferred_for ip1 tick r; ok (o', link5, upper3, p'')) =
                ok (o, l', ip', p') := by
          intro o' p'' r; obtain ⟨ip3, hDf⟩ := hDeferFor r
          simp only [hDf, bind_ok]; exact ⟨_, _, _, _, rfl⟩
        cases token <;>
        · (try simp only [hWaitV6])
          simp only [bind_ok]
          cases oNext with
          | some hdr =>
            simp only [bind_ok, uncurry_apply_pair]
            cases retry with
            | At w => exact hDeferGoal (.At w)
            | OnLowerProgress =>
              simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
              exact hDeferGoal .OnLowerProgress
          | none =>
            simp only [bind_ok, uncurry_apply_pair]
            cases retry with
            | At w => exact hDeferGoal (.At w)
            | OnLowerProgress =>
              simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte, hFinalWake, bind_ok]
              by_cases hGt : finalWake > tick
              · simp only [hGt, ↓reduceIte]
                by_cases hNeMax : (finalWake != core.num.U64.MAX) = true
                · simp only [hNeMax, ↓reduceIte]; exact hDeferGoal (.At finalWake)
                · simp only [hNeMax]; exact hDeferGoal .OnLowerProgress
              · simp only [hGt, ↓reduceIte]; exact hDeferGoal .OnLowerProgress

end StackGlue.Poll
