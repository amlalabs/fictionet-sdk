import StackProofs.Top.Glue.PollEntryLinkClockLeaves
import StackProofs.Top.Glue.PollEgressIpClockLeaves
import StackProofs.Lemmas.StackMemory
import IpLayer.Effect.Configured
import IpLayer.Effect.Host.Add4
import IpLayer.Effect.Host.Add6
import IpLayer.Effect.Ip.Unblocked
import IpLayer.Top.Join.RefusedOwedOnly
import IpLayer.Top.Join.ToldPathsOnly
import FictionetStack.Groups.Stack_configure_loop0
import FictionetLayerIp.Groups.reasm_Reassembly_release
import FictionetLayerIp.Groups.Ip_Insts_Fictionet_coreLayerHoldsOptionRefused_release

/-! Pure native IP clock-bound leaves for configuration, route installation,
unblocking, refusals, path-MTU updates, and reassembly hold release. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open LinkLayerState

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev ipMem (R MB : Usize) :=
  IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage4ArrayU8MBArrayPathMtu461ArrayPmtu661
    R MB

abbrev StackIpHost (R MB : Usize) :=
  fictionet_layer_ip.Host (IpArena R MB)
    (Std.Array fictionet_layer_ip.Cidr4 4#usize)
    (Std.Array fictionet_layer_ip.Cidr6 4#usize)
    (Std.Array fictionet_layer_ip.routes.Route4 8#usize)
    (Std.Array fictionet_layer_ip.routes.Route6 8#usize)
    (Std.Array fictionet_layer_ip.reasm.Slot 4#usize)
    (Std.Array U8 R)
    (Std.Array fictionet_layer_ip.icmp.Message 4#usize)
    (Std.Array U8 MB)
    (Std.Array fictionet_layer_ip.PathMtu4 61#usize)
    (Std.Array fictionet_layer_ip.Pmtu6 61#usize)

theorem host_tick_clock_le {R MB : Usize}
    {h h' : StackIpHost R MB} {now t bound : U64}
    (ht : fictionet_layer_ip.Host.tick (ipMem R MB) h now = ok (t, h'))
    (hcur : h.now.val ≤ bound.val) (hnow : now.val ≤ bound.val) :
    t.val ≤ bound.val ∧ h'.now.val ≤ bound.val := by
  unfold fictionet_layer_ip.Host.tick at ht
  obtain ⟨now1, hct, ht⟩ := Library.bind_ok_inv ht
  have h1 : now1.val ≤ bound.val := (call_time_val_le hct).trans hnow
  split at ht
  · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ht
    exact ⟨h1, h1⟩
  · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ht
    exact ⟨hcur, hcur⟩

theorem host_set_now_clock_le {R MB : Usize}
    {h h' : StackIpHost R MB} {now bound : U64}
    (hs : fictionet_layer_ip.Host.set_now (ipMem R MB) h now = ok h')
    (hcur : h.now.val ≤ bound.val) (hnow : now.val ≤ bound.val) : h'.now.val ≤ bound.val := by
  unfold fictionet_layer_ip.Host.set_now at hs
  obtain ⟨now1, hct, hs⟩ := Library.bind_ok_inv hs
  have h1 : now1.val ≤ bound.val := (call_time_val_le hct).trans hnow
  obtain ⟨clock, pick, hs⟩ := Library.bind_ok_inv hs
  have hclock : clock.val ≤ bound.val := by
    split at pick <;> (cases Library.ok_inj pick; assumption)
  obtain ⟨⟨_, _⟩, -, hs⟩ := Library.bind_ok_inv hs
  simp only [Std.uncurry_apply_pair] at hs
  split at hs <;> (cases Library.ok_inj hs; exact hclock)

theorem host_settle_owed_clock_le {R MB : Usize}
    {h h' : StackIpHost R MB} {now bound : U64}
    (hs : fictionet_layer_ip.Host.settle_owed (ipMem R MB) h now = ok h')
    (hcur : h.now.val ≤ bound.val) (hnow : now.val ≤ bound.val) :
    h'.now.val ≤ bound.val := by
  unfold fictionet_layer_ip.Host.settle_owed at hs
  obtain ⟨⟨_, _⟩, -, hs⟩ := Library.bind_ok_inv hs
  simp only [Std.uncurry_apply_pair] at hs
  iterate 3 obtain ⟨_, -, hs⟩ := Library.bind_ok_inv hs
  obtain ⟨⟨_, _⟩, -, hs⟩ := Library.bind_ok_inv hs
  simp only [Std.uncurry_apply_pair] at hs
  split at hs
  · obtain ⟨⟨_, h1⟩, htick, hs⟩ := Library.bind_ok_inv hs
    cases Library.ok_inj hs
    exact (host_tick_clock_le htick hcur hnow).2
  · cases Library.ok_inj hs; exact hcur

theorem host_add4_keeps_now {R MB : Usize}
    {h h' : StackIpHost R MB} {cidr : fictionet_layer_ip.Cidr4} {b : Bool}
    (ha : fictionet_layer_ip.Host.add4 (ipMem R MB) h cidr = ok (b, h')) : h'.now = h.now := by
  rw [IpEffect.add4_eq] at ha
  obtain ⟨⟨_, _⟩, -, ha⟩ := Library.bind_ok_inv ha
  simp only [Std.uncurry_apply_pair] at ha
  split at ha
  · cases (Library.ok_pair_inj ha).2; rfl
  · iterate 4 obtain ⟨_, -, ha⟩ := Library.bind_ok_inv ha
    obtain ⟨valid, -, ha⟩ := Library.bind_ok_inv ha
    cases valid with
    | true => cases (Library.ok_pair_inj ha).2; rfl
    | false =>
      obtain ⟨_, -, ha⟩ := Library.bind_ok_inv ha
      cases (Library.ok_pair_inj ha).2; rfl

private theorem host_add6_keeps_now {R MB : Usize}
    {h h' : StackIpHost R MB} {cidr : fictionet_layer_ip.Cidr6} {b : Bool}
    (ha : fictionet_layer_ip.Host.add6 (ipMem R MB) h cidr = ok (b, h')) : h'.now = h.now := by
  rw [IpEffect.add6_eq] at ha
  obtain ⟨_, -, ha⟩ := Library.bind_ok_inv ha
  split at ha
  · obtain ⟨⟨_, _⟩, -, ha⟩ := Library.bind_ok_inv ha
    simp only [Std.uncurry_apply_pair] at ha
    split at ha
    · cases (Library.ok_pair_inj ha).2; rfl
    · iterate 2 obtain ⟨_, -, ha⟩ := Library.bind_ok_inv ha
      cases (Library.ok_pair_inj ha).2; rfl
  · cases (Library.ok_pair_inj ha).2; rfl

private theorem host_hold6_loop_keeps_now {R MB : Usize}
    {h : StackIpHost R MB} {dep : Bool} {at_ : Usize} {res}
    (hl : fictionet_layer_ip.Host.hold6_loop (ipMem R MB) h dep at_ = ok res) :
    res.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = h.now := by
  revert h at_ res hl
  apply fictionet_layer_ip.Host.hold6_loop.fixpoint_induct
    (motive := fun f => ∀ h at_ res, f h at_ = ok res →
      res.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = h.now)
  · exact Loop.answers_admissible2 _
  · intro f ih h at_ res hl
    dsimp only at hl
    split at hl
    · iterate 2 obtain ⟨_, -, hl⟩ := Library.bind_ok_inv hl
      obtain ⟨h1, hh1, hl⟩ := Library.bind_ok_inv hl
      have hnow : h1.now = h.now := by
        split at hh1
        · obtain ⟨_, -, hh1⟩ := Library.bind_ok_inv hh1
          obtain ⟨⟨_, h2⟩, hadd, hh1⟩ := Library.bind_ok_inv hh1
          cases Library.ok_inj hh1
          exact host_add6_keeps_now hadd
        · cases Library.ok_inj hh1; rfl
      obtain ⟨at1, -, hl⟩ := Library.bind_ok_inv hl
      exact (ih h1 at1 res hl).trans hnow
    · cases Library.ok_inj hl; rfl

private theorem host_hold6_keeps_now {R MB : Usize}
    {h h' : StackIpHost R MB} {dep : Bool}
    (hh : fictionet_layer_ip.Host.hold6 (ipMem R MB) h dep = ok h') : h'.now = h.now := by
  unfold fictionet_layer_ip.Host.hold6 at hh
  obtain ⟨res, hloop, hh⟩ := Library.bind_ok_inv hh
  cases Library.ok_inj hh
  exact host_hold6_loop_keeps_now hloop

private theorem host_revalidate_owed_keeps_now {R MB : Usize}
    {h h' : StackIpHost R MB} {now : U64} {family : fictionet_layer_ip.reasm.Version}
    (hr : fictionet_layer_ip.Host.revalidate_owed (ipMem R MB) h now family = ok h') :
    h'.now = h.now := by
  unfold fictionet_layer_ip.Host.revalidate_owed at hr
  obtain ⟨_, -, hr⟩ := Library.bind_ok_inv hr
  obtain ⟨⟨_, _, _, _, _, _⟩, -, hr⟩ := Library.bind_ok_inv hr
  cases Library.ok_inj hr; rfl

theorem ip_apply6_keeps_now {R MB : Usize}
    {ip ip' : StackEffect.StackIp R MB} {now : U64}
    (ha : fictionet_layer_ip.Ip.apply6 (ipMem R MB) ip now = ok ip') : ip'.host.now = ip.host.now := by
  unfold fictionet_layer_ip.Ip.apply6 at ha
  obtain ⟨h1, hh1, ha⟩ := Library.bind_ok_inv ha
  obtain ⟨h2, hh2, ha⟩ := Library.bind_ok_inv ha
  obtain ⟨_, -, ha⟩ := Library.bind_ok_inv ha
  obtain ⟨h3, hh3, ha⟩ := Library.bind_ok_inv ha
  obtain ⟨_, -, ha⟩ := Library.bind_ok_inv ha
  cases Library.ok_inj ha
  have h12 : h2.now = ip.host.now := by
    have h1 := host_hold6_keeps_now hh1
    exact (host_hold6_keeps_now hh2).trans h1
  split at hh3
  · exact (host_revalidate_owed_keeps_now hh3).trans h12
  · cases Library.ok_inj hh3; exact h12

theorem ip_configure6_keeps_now {R MB : Usize}
    {ip ip' : StackEffect.StackIp R MB} {now : U64}
    {addrs : Slice fictionet_layer_ip.Cidr6} {gw : U128}
    (hc : fictionet_layer_ip.Ip.configure6 (ipMem R MB) ip now addrs gw = ok ip') :
    ip'.host.now = ip.host.now := by
  unfold fictionet_layer_ip.Ip.configure6 at hc
  obtain ⟨⟨_, _⟩, -, hc⟩ := Library.bind_ok_inv hc
  simp only [Std.uncurry_apply_pair] at hc
  have h := ip_apply6_keeps_now hc
  exact h

theorem ip_configured_keeps_now {R MB : Usize}
    {ip ip' : StackEffect.StackIp R MB}
    (hc : fictionet_layer_ip.Ip.configured (ipMem R MB) ip = ok ip') :
    ip'.host.now = ip.host.now := by
  obtain ⟨_, run⟩ := (IpEffect.configured_effect (ipMem R MB) ip ip').mp hc
  rw [run.outEq]; rfl

theorem install_routes_keeps_now {R MB : Usize}
    {h h' : StackIpHost R MB} {routing : fictionet_layer_ip.given.Routing}
    (hi : install_routes h routing = ok h') : h'.now = h.now := by
  have hadd4 : ∀ {a b : StackIpHost R MB} {r okB},
      fictionet_layer_ip.Host.add_route4 (ipMem R MB) a r = ok (okB, b) → b.now = a.now := by
    intro a b r okB ha
    unfold fictionet_layer_ip.Host.add_route4 at ha
    obtain ⟨⟨places, back⟩, -, ha⟩ := Library.bind_ok_inv ha
    simp only [Std.uncurry_apply_pair] at ha
    change (if ((a.routes4_len >= Slice.len places) || (a.routes4_len >= a.route_limits.1)) = true
      then ok (false, { a with routes4 := back places })
      else do
        let places1 ← Slice.update places a.routes4_len r
        let i2 ← a.routes4_len + 1#usize
        ok (true,
          { a with
            last4 := (0#u32, none), routes4_len := i2,
            last4_until := core.num.U64.MAX, routes4 := back places1 })) = ok (okB, b) at ha
    split at ha
    · cases (Library.ok_pair_inj ha).2; rfl
    · iterate 2 obtain ⟨_, -, ha⟩ := Library.bind_ok_inv ha
      cases (Library.ok_pair_inj ha).2; rfl
  have hadd6 : ∀ {a b : StackIpHost R MB} {r okB},
      fictionet_layer_ip.Host.add_route6 (ipMem R MB) a r = ok (okB, b) → b.now = a.now := by
    intro a b r okB ha
    unfold fictionet_layer_ip.Host.add_route6 at ha
    obtain ⟨⟨places, back⟩, -, ha⟩ := Library.bind_ok_inv ha
    simp only [Std.uncurry_apply_pair] at ha
    change (if ((a.routes6_len >= Slice.len places) || (a.routes6_len >= a.route_limits.2)) = true
      then ok (false, { a with routes6 := back places })
      else do
        let places1 ← Slice.update places a.routes6_len r
        let i2 ← a.routes6_len + 1#usize
        ok (true,
          { a with
            last6 := (0#u128, 0#u128, none), routes6_len := i2,
            last6_until := core.num.U64.MAX, routes6 := back places1 })) = ok (okB, b) at ha
    split at ha
    · cases (Library.ok_pair_inj ha).2; rfl
    · iterate 2 obtain ⟨_, -, ha⟩ := Library.bind_ok_inv ha
      cases (Library.ok_pair_inj ha).2; rfl
  have hloop0 : ∀ (a : StackIpHost R MB) at_ res,
      install_routes_loop0 a routing at_ = ok res → res.1.now = a.now := by
    apply install_routes_loop0.fixpoint_induct
      (motive := fun f => ∀ a at_ res, f a at_ = ok res → res.1.now = a.now)
    · exact Loop.answers_admissible2 _
    · intro f ih a at_ res hl
      dsimp only at hl
      split at hl
      · obtain ⟨_, -, hl⟩ := Library.bind_ok_inv hl
        obtain ⟨⟨_, a1⟩, ha, hl⟩ := Library.bind_ok_inv hl
        simp only [Std.uncurry_apply_pair] at hl
        obtain ⟨at1, -, hl⟩ := Library.bind_ok_inv hl
        exact (ih a1 at1 res hl).trans (hadd4 ha)
      · cases Library.ok_inj hl; rfl
  have hloop1 : ∀ (a : StackIpHost R MB) rs len at_ b,
      install_routes_loop1 a rs len at_ = ok b → b.now = a.now := by
    intro a rs len at_ b hl
    revert a at_ b hl
    apply install_routes_loop1.fixpoint_induct
      (motive := fun f => ∀ a at_ b, f a at_ = ok b → b.now = a.now)
    · exact Loop.answers_admissible2 _
    · intro f ih a at_ b hl
      dsimp only at hl
      split at hl
      · obtain ⟨_, -, hl⟩ := Library.bind_ok_inv hl
        obtain ⟨⟨_, a1⟩, ha, hl⟩ := Library.bind_ok_inv hl
        simp only [Std.uncurry_apply_pair] at hl
        obtain ⟨at1, -, hl⟩ := Library.bind_ok_inv hl
        exact (ih a1 at1 b hl).trans (hadd6 ha)
      · cases Library.ok_inj hl; rfl
  unfold install_routes at hi
  obtain ⟨h1, hc4, hi⟩ := Library.bind_ok_inv hi
  have h1eq : h1.now = h.now := by
    unfold fictionet_layer_ip.Host.clear_routes4 at hc4
    cases Library.ok_inj hc4; rfl
  obtain ⟨⟨h2, r6, n6⟩, hl0, hi⟩ := Library.bind_ok_inv hi
  simp only [Std.uncurry_apply_pair] at hi
  have h2eq : h2.now = h.now := (hloop0 h1 0#usize (h2, r6, n6) hl0).trans h1eq
  obtain ⟨h3, hc6, hi⟩ := Library.bind_ok_inv hi
  have h3eq : h3.now = h.now := by
    unfold fictionet_layer_ip.Host.clear_routes6 at hc6
    cases Library.ok_inj hc6; exact h2eq
  exact (hloop1 h3 r6 n6 0#usize h' hi).trans h3eq

theorem stack_configure_loops_keep_now {R MB : Usize} :
    (∀ (addrs4 : Std.Array fictionet_layer_ip.Cidr4 8#usize) (len4 : Usize) (l : ArrayLink) (at_ : Usize) res,
      Stack.configure_loop0 addrs4 len4 l at_ = ok res →
      res.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = l.now) ∧
    (∀ (addrs4 : Std.Array fictionet_layer_ip.Cidr4 8#usize) (len4 : Usize)
        (h : StackIpHost R MB) (l : ArrayLink)
        (bc : Std.Array U32 4#usize) (bcN i : Usize) res,
      Stack.configure_loop1 addrs4 len4 h l bc bcN i = ok res →
      res.1.now = h.now ∧ res.2.1.now = l.now) ∧
    (∀ (addrs6 : Std.Array fictionet_layer_ip.Cidr6 8#usize) (now : U64) (len6 : Usize)
        (l : ArrayLink) (at_ : Usize) res,
      Stack.configure_loop2 addrs6 now len6 l at_ = ok res →
      res.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = l.now) ∧
    (∀ (addrs6 : Std.Array fictionet_layer_ip.Cidr6 8#usize) (now : U64) (len6 : Usize)
        (l : ArrayLink) (j : Usize) (l' : ArrayLink),
      Stack.configure_loop3 addrs6 now len6 l j = ok l' → l'.now = l.now) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro addrs4 len4
    apply Stack.configure_loop0.fixpoint_induct addrs4 len4
      (motive := fun f => ∀ l at_ res, f l at_ = ok res →
        res.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = l.now)
    · exact Loop.answers_admissible2 _
    · intro f ih l at_ res hl
      dsimp only at hl
      split at hl
      · obtain ⟨_, -, hl⟩ := Library.bind_ok_inv hl
        obtain ⟨_, -, hl⟩ := Library.bind_ok_inv hl
        split at hl
        · obtain ⟨at1, -, hl⟩ := Library.bind_ok_inv hl
          exact ih l at1 res hl
        · obtain ⟨l1, haddr, hl⟩ := Library.bind_ok_inv hl
          exact (ih l1 at_ res hl).trans (link_address4_keeps_now haddr)
      · cases Library.ok_inj hl; rfl
  · intro addrs4 len4 h l bc bcN i res hl
    revert h l bc bcN i res hl
    apply Stack.configure_loop1.fixpoint_induct
      (motive := fun f => ∀ h l bc bcN i res, f h l bc bcN i = ok res →
        res.1.now = h.now ∧ res.2.1.now = l.now)
    · exact Loop.answers_admissible5 _
    · intro f ih h l bc bcN i res hl
      dsimp only at hl
      split at hl
      · obtain ⟨_, -, hl⟩ := Library.bind_ok_inv hl
        obtain ⟨⟨added, h1⟩, hadd, hl⟩ := Library.bind_ok_inv hl
        simp only [Std.uncurry_apply_pair] at hl
        have h1now : h1.now = h.now := host_add4_keeps_now hadd
        obtain ⟨⟨h2, bc1, bcN1, _⟩, hbranch, hl⟩ := Library.bind_ok_inv hl
        simp only [Std.uncurry_apply_pair] at hl
        have h2eq : h2 = h1 := by
          cases added with
          | false => cases Library.ok_inj hbranch; rfl
          | true =>
            obtain ⟨⟨h3, _, _⟩, hsub, hbranch⟩ := Library.bind_ok_inv hbranch
            cases Library.ok_inj hbranch
            split at hsub
            · obtain ⟨_, -, hsub⟩ := Library.bind_ok_inv hsub
              obtain ⟨⟨_, _⟩, -, hsub⟩ := Library.bind_ok_inv hsub
              cases Library.ok_inj hsub; rfl
            · cases Library.ok_inj hsub; rfl
        rw [h2eq] at hl
        obtain ⟨_, -, hl⟩ := Library.bind_ok_inv hl
        obtain ⟨l1, haddr, hl⟩ := Library.bind_ok_inv hl
        have l1now : l1.now = l.now := by
          split at haddr
          · cases Library.ok_inj haddr; rfl
          · exact link_address4_keeps_now haddr
        obtain ⟨i1, -, hl⟩ := Library.bind_ok_inv hl
        obtain ⟨hrecH, hrecL⟩ := ih h1 l1 bc1 bcN1 i1 res hl
        exact ⟨hrecH.trans h1now, hrecL.trans l1now⟩
      · cases Library.ok_inj hl; exact ⟨rfl, rfl⟩
  · intro addrs6 now len6 l at_ res hl
    revert l at_ res hl
    apply Stack.configure_loop2.fixpoint_induct
      (motive := fun f => ∀ l at_ res, f l at_ = ok res →
        res.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = l.now)
    · exact Loop.answers_admissible2 _
    · intro f ih l at_ res hl
      dsimp only at hl
      split at hl
      · obtain ⟨_, -, hl⟩ := Library.bind_ok_inv hl
        obtain ⟨b, -, hl⟩ := Library.bind_ok_inv hl
        cases b with
        | true =>
          obtain ⟨at1, -, hl⟩ := Library.bind_ok_inv hl
          exact ih l at1 res hl
        | false =>
          obtain ⟨l1, hreq, hl⟩ := Library.bind_ok_inv hl
          exact (ih l1 at_ res hl).trans (link_request_keeps_now hreq)
      · cases Library.ok_inj hl; rfl
  · intro addrs6 now len6 l j l' hl
    revert l j l' hl
    apply Stack.configure_loop3.fixpoint_induct addrs6 now len6
      (motive := fun f => ∀ l j l', f l j = ok l' → l'.now = l.now)
    · exact Loop.answers_admissible2 _
    · intro f ih l j l' hl
      dsimp only at hl
      split at hl
      · iterate 2 obtain ⟨_, -, hl⟩ := Library.bind_ok_inv hl
        obtain ⟨l1, hreq, hl⟩ := Library.bind_ok_inv hl
        obtain ⟨j1, -, hl⟩ := Library.bind_ok_inv hl
        have kept : l1.now = l.now := by
          split at hreq
          · exact link_request_keeps_now hreq
          · cases Library.ok_inj hreq; rfl
        exact (ih l1 j1 l' hl).trans kept
      · cases Library.ok_inj hl; rfl

theorem ip_unblocked_keeps_now {R MB : Usize} {ip ip' : StackEffect.StackIp R MB}
    (h : (StackDriven.Prepare.ipTakes R MB).LayerInst.unblocked ip = ok ip') :
    ip'.host = ip.host := by
  have heq := IpEffect.ip_unblocked_effect (ipMem R MB) ip
  have h' : ip' = { ip with deferred_at := core.num.U64.MAX, retry := none } :=
    Library.ok_inj (h.symm.trans heq)
  rw [h']

theorem ip_take_failed_v6_keeps_now {R MB : Usize} {ip ip' : StackEffect.StackIp R MB}
    {failure : Option U64}
    (h : (StackDriven.Prepare.ipTakes R MB).LayerInst.take_failed_v6 ip = ok (failure, ip')) :
    ip'.host = ip.host := by
  have heq := IpEffect.ip_take_failed_v6_effect (ipMem R MB) ip
  have h' := (Library.ok_pair_inj (h.symm.trans heq)).2
  rw [h']

theorem owed_only_keeps_now {R MB : Usize}
    {h h' : StackIpHost R MB} {x : Result (StackIpHost R MB)}
    (hf : x = Std.bind x (fun r => ok (IpLayerTop.withOwed h (IpLayerTop.hostOwed r))))
    (hx : x = ok h') : h'.now = h.now := by
  rw [hx, Std.bind_ok, ok.injEq] at hf
  exact congrArg (·.now) hf

theorem paths_only_keeps_now {R MB : Usize}
    {h h' : StackIpHost R MB} {x : Result (StackIpHost R MB)}
    (hf : x = Std.bind x (fun r => ok (IpLayerTop.withPaths h (IpLayerTop.hostPaths r))))
    (hx : x = ok h') : h'.now = h.now := by
  rw [hx, Std.bind_ok, ok.injEq] at hf
  exact congrArg (·.now) hf

theorem ip_refused_clock_le {R MB : Usize}
    {ip ip' : StackEffect.StackIp R MB} {now bound : U64} {why}
    (hr : (StackDriven.Prepare.ipTakes R MB).refused ip now why = ok ip')
    (hcur : ip.host.now.val ≤ bound.val) (hnow : now.val ≤ bound.val) :
    ip'.host.now.val ≤ bound.val := by
  dsimp only [StackDriven.Prepare.ipTakes] at hr
  unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused at hr
  obtain ⟨o, -, hr⟩ := Library.bind_ok_inv hr
  cases o with
  | none => cases Library.ok_inj hr; exact hcur
  | some p =>
    rcases p with ⟨d, which⟩
    obtain ⟨⟨now1, h1⟩, htick, hr⟩ := Library.bind_ok_inv hr
    simp only [Std.uncurry_apply_pair] at hr
    have h1le := (host_tick_clock_le htick hcur hnow).2
    iterate 2 obtain ⟨_, -, hr⟩ := Library.bind_ok_inv hr
    split at hr
    · obtain ⟨h2, href, hr⟩ := Library.bind_ok_inv hr
      cases Library.ok_inj hr
      rw [owed_only_keeps_now (IpLayerTop.v6_refused_owed (ipMem R MB) h1 now1 d.link d.packet which) href]
      exact h1le
    · obtain ⟨h2, href, hr⟩ := Library.bind_ok_inv hr
      cases Library.ok_inj hr
      rw [owed_only_keeps_now (IpLayerTop.v4_refused_owed (ipMem R MB) h1 now1 d.link d.packet which) href]
      exact h1le

theorem ip_path_too_big_clock_le {R MB : Usize}
    {ip ip' : StackEffect.StackIp R MB} {now bound : U64}
    {t : fictionet_interface_datagrams.TooBig}
    (hp : fictionet_layer_ip.Ip.path_too_big (ipMem R MB) ip now t = ok ip')
    (hcur : ip.host.now.val ≤ bound.val) (hnow : now.val ≤ bound.val) :
    ip'.host.now.val ≤ bound.val := by
  unfold fictionet_layer_ip.Ip.path_too_big at hp
  obtain ⟨⟨now1, h1⟩, htick, hp⟩ := Library.bind_ok_inv hp
  simp only [Std.uncurry_apply_pair] at hp
  have h1le := (host_tick_clock_le htick hcur hnow).2
  cases hdest : t.destination with
  | V4 d =>
    simp only [hdest] at hp
    obtain ⟨_, -, hp⟩ := Library.bind_ok_inv hp
    obtain ⟨h2, hlp, hp⟩ := Library.bind_ok_inv hp
    cases Library.ok_inj hp
    rw [paths_only_keeps_now (IpLayerTop.lower_path_paths_only (ipMem R MB) h1 _ t) hlp]
    exact h1le
  | V6 d =>
    simp only [hdest] at hp
    obtain ⟨_, -, hp⟩ := Library.bind_ok_inv hp
    split at hp
    · obtain ⟨_, -, hp⟩ := Library.bind_ok_inv hp
      obtain ⟨h2, htb, hp⟩ := Library.bind_ok_inv hp
      cases Library.ok_inj hp
      rw [paths_only_keeps_now (IpLayerTop.too_big6_paths_only (ipMem R MB) h1 now1 _ t.mtu) htb]
      exact h1le
    · cases Library.ok_inj hp; exact h1le

theorem ip_release_clock_le {R MB : Usize}
    {ip ip' : StackEffect.StackIp R MB} {now bound : U64}
    {refused : Option (Option fictionet_layer_ip.Refused)}
    (hr : (StackDriven.Prepare.ipTakes R MB).HoldsInst.release ip now refused = ok ip')
    (hcur : ip.host.now.val ≤ bound.val) (hnow : now.val ≤ bound.val) :
    ip'.host.now.val ≤ bound.val := by
  dsimp only [StackDriven.Prepare.ipTakes] at hr
  unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release at hr
  obtain ⟨h1, hh1, hr⟩ := Library.bind_ok_inv hr
  obtain ⟨_, -, hr⟩ := Library.bind_ok_inv hr
  cases Library.ok_inj hr
  split at hh1
  · obtain ⟨slot, -, hh1⟩ := Library.bind_ok_inv hh1
    obtain ⟨unit, -, hh1⟩ := Library.bind_ok_inv hh1
    cases refused with
    | none => cases Library.ok_inj hh1; exact hcur
    | some o =>
      cases o with
      | none => cases Library.ok_inj hh1; exact hcur
      | some which =>
        obtain ⟨⟨now1, h2⟩, htick, hh1⟩ := Library.bind_ok_inv hh1
        simp only [Std.uncurry_apply_pair] at hh1
        have h2le := (host_tick_clock_le htick hcur hnow).2
        cases hver : slot.key.version with
        | V4 =>
          simp only [hver] at hh1
          rw [owed_only_keeps_now (IpLayerTop.v4_refused_owed (ipMem R MB) h2 now1 slot.cast unit which) hh1]
          exact h2le
        | V6 =>
          simp only [hver] at hh1
          rw [owed_only_keeps_now (IpLayerTop.v6_refused_owed (ipMem R MB) h2 now1 slot.cast unit which) hh1]
          exact h2le
  · cases Library.ok_inj hh1; exact hcur

end StackGlue.Poll
