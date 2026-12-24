import StackProofs.Top.Glue.PollEntryIpArriveClockLeaves
import StackProofs.Top.Glue.PollNativeRoutedLiftExpire
import IpLayer.Lemmas.Expire

/-! Native expiry before a fragment of one IPv4 datagram on the routed native IP invariant,
with arbitrary static routes, broadcast ties and Redirect state. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)
open scoped Classical

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

private theorem ek4_routed_bind {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (hx : x = ok a) (hf : f a = r) : (do let y ← x; f y) = r := by
  rw [hx, bind_ok, hf]

/-- The event shows nothing at the layer boundaries and happens at `t`. -/
def _root_.IpLayerTop.IpNativeRoutedEv.SilentAt (c₀ : Config) (t : Nat) (ev : IpNativeRoutedEv) : Prop :=
  ipNativeRoutedBelow c₀ ev = [] ∧ ipNativeRoutedAbove c₀ ev = [] ∧
    ipNativeRoutedUp c₀ ev = [] ∧ ipNativeRoutedDown c₀ ev = [] ∧ ipNativeRoutedTime c₀ ev = some t

/-- What `Ip.expire_key` does at `t` before a fragment of the datagram `k`, on the routed relation. -/
abbrev RoutedKeyEnds (c₀ : Config) (k : Key) (t : Nat) (s : StackDriven.IpState R MB) (st : IpEvolvedState)
    (s1 : StackDriven.IpState R MB) (q0 : Whole.State) (pre : List IpNativeRoutedEv) : Prop :=
  KeyEnds (IpNativeRoutedStep c₀) (·.SilentAt c₀ t) (·.reasmEnd) k t s st s1 q0 pre

/-- What `v4.fragment` does at `t` before it looks for the slot of the datagram `k`; `dropped` is the
fragment's drop before `Ip.expire_key`. -/
abbrev RoutedFragmentEnds (c₀ : Config) (dropped : Prop) (k : Key) (t : Nat) (s : StackDriven.IpState R MB)
    (st : IpEvolvedState) (s1 : StackDriven.IpState R MB) (q0 : Whole.State) (pre : List IpNativeRoutedEv) : Prop :=
  FragmentEnds (IpNativeRoutedStep c₀) (·.SilentAt c₀ t) (·.reasmEnd) dropped k t s st s1 q0 pre

/-- Postcondition of `Ip.expire_key` on a `.V4` key in `IpNativeRoutedInv`. -/
structure ExpireKey4RoutedPost
    (c₀ c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (st : IpEvolvedState) (key : reasm.Key) (eff : U64)
    (s1 : StackDriven.IpState R MB) (q0 : Whole.State) (pre : List IpNativeRoutedEv) : Prop where
  run : Ip.expire_key (ipMem R MB) s key eff = ok s1
  ends : RoutedKeyEnds c₀ (keyOf key) eff.val s st s1 q0 pre
  inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s1 q0
  v6_entries : ReasmV6Inv (hostOf c e4 e6 g4 g6) q0.reasm
  count : s1.reasm.count = s.reasm.count
  data_max : s1.reasm.data_max = s.reasm.data_max
  holding : s1.reasm.holding = s.reasm.holding
  now_ge : s.host.now.val ≤ s1.host.now.val
  now_le : s1.host.now.val ≤ eff.val
  limit_last : NoSweep6 st.q (keyOf key) eff.val → s1.host.limit.last = s.host.limit.last
  sent4 : q0.sent4 = st.q.sent4
  aged_eq : q0.aged = st.q.aged
  paths_eq : q0.paths = st.q.paths
  redir_eq : redirOf s1.host = redirOf s.host
  reasm_subset : ∀ e ∈ q0.reasm, e ∈ st.q.reasm
  /-- Each end of an IPv6 reassembly has its reason, or its route. -/
  explained : IpNativeStaticRoutes6Clean r6 st.q.paths → TimerRun c₀ st pre { st with q := q0 }

/-- Native `Ip.expire_key` on any `.V4` key in `IpNativeRoutedInv` across all
`68..65535` device MTUs. -/
theorem expire_key4_routed
    {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {st : IpEvolvedState}
    (hHost : st.hostConfig c₀ = hostOf c e4 e6 g4 g6)
    (hAny : st.anyIp = c.any_ip) (hA4 : st.addrs4 = e4)
    (hR4Eq : st.routes4 = r4) (hR6Eq : st.routes6 = r6)
    (hinv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s st.q)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) st.q.reasm)
    (hunf : ∀ e ∈ st.q.reasm, ¬ ∃ n z, Finished e.2 n z)
    (hmtu0 : c.mtu = c₀.mtu)
    (hns : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) st.q.paths)
    (key : reasm.Key) (hcanon : KeyCanonical key) (hv4 : key.version = .V4)
    (eff : U64) (heff_ge : s.host.now.val ≤ eff.val) (heff_lt : eff.val < U64.max) :
    ∃ s1 q0 pre, ExpireKey4RoutedPost c₀ c e4 e6 r4 r6 g4 g6 s st key eff s1 q0 pre := by
  let mem := ipMem R MB
  obtain ⟨rCfg, hreasm⟩ := hinv.reasm
  obtain ⟨ss, bs, idx, hfind⟩ := reasm_find_spec mem rCfg s.reasm st.q.reasm key hreasm hcanon
  by_cases hlt : idx.val < s.reasm.count.val
  · obtain ⟨hvl, r_ent, hact, hkey, hmemq, hmatch⟩ := hfind.found hlt
    obtain ⟨ss', bs', hvl', b, hexp⟩ := reasm_expired_spec mem rCfg s.reasm st.q.reasm idx eff hreasm hlt
    have hss_eq : ss = ss' := Result.ok_injective (hfind.slots_ref.symm.trans hexp.slots_ref)
    have hbs_eq : bs = bs' := Result.ok_injective (hfind.memory_ref.symm.trans hexp.memory_ref)
    subst hss_eq; subst hbs_eq
    cases b with
    | false =>
      have hnot : ¬ ((ss.val[idx.val]'hvl').phase.isActive = true ∧
          (ss.val[idx.val]'hvl').first.val + (ss.val[idx.val]'hvl').timeout_ms.val ≤ eff.val) :=
        fun h => by have := hexp.expired_iff.mpr h; cases this
      refine ⟨s, st.q, [], {
        run := by
          rw [ip_expire_key_run _ _ _ _ _ hfind.ok_eq, ite_eq_right fun same => by rw [same] at hlt; omega]
          exact ek4_routed_bind hexp.ok_eq (by simp)
        ends := .refl (.inl ⟨_, hmemq⟩) fun r hr => by
          have hq_eq : r = r_ent := pairwise_unique_val hreasm.pairwise hr hmemq; subst hq_eq
          have h1 := hmatch.firstEq; have h2 := hmatch.timeoutEq
          have hn2 : ¬ ((ss.val[idx.val]'hvl').first.val + (ss.val[idx.val]'hvl').timeout_ms.val ≤ eff.val) :=
            fun h => hnot ⟨hact, h⟩
          omega
        inv := hinv, v6_entries := hinv6
        count := rfl, data_max := rfl, holding := rfl, now_ge := le_refl _, now_le := heff_ge
        limit_last := fun _ => rfl, sent4 := rfl, aged_eq := rfl, paths_eq := rfl, redir_eq := rfl
        reasm_subset := fun _ h => h, explained := fun _ => .nil rfl }⟩
    | true =>
      obtain ⟨hsl_act, hdead_le⟩ := hexp.expired_iff.mp rfl
      have hv4' : (ss.val[idx.val]'hvl').key.version = .V4 := by rw [hkey]; exact hv4
      have hmatch' : SlotMatches rCfg s.reasm.data_max.val bs idx.val (ss.val[idx.val]'hvl')
          (keyOf (ss.val[idx.val]'hvl').key) r_ent := by simpa [hkey] using hmatch
      have hexp_r : r_ent.deadline ≤ eff.val := by
        have h1 := hmatch'.firstEq; have h2 := hmatch'.timeoutEq; omega
      obtain ⟨h1, r1, owe, ev, hend⟩ := ipNativeRoutedInv_end_slot4_ordered hHost hmtu0 hAny hA4 hR4Eq hR6Eq hinv hns idx eff heff_ge heff_lt
        hlt ss bs hfind.slots_ref hfind.memory_ref hvl' hsl_act hv4' r_ent
        (by rw [hkey]; exact hmemq) (hunf _ hmemq) hexp_r hreasm hmatch'
      let qr' := st.q.reasm.filter (fun p => decide (p.1 ≠ keyOf key))
      have hqr'_eq : st.q.reasm.filter (fun p => decide (p.1 ≠ keyOf (ss.val[idx.val]'hvl').key)) = qr' := by rw [hkey]
      refine ⟨{ s with host := h1, reasm := r1 }, { st.q with owed := st.q.owed ++ owe, reasm := qr' },
        [ev], {
        run := by
          rw [ip_expire_key_run _ _ _ _ _ hfind.ok_eq, ite_eq_right fun same => by rw [same] at hlt; omega]
          refine ek4_routed_bind hexp.ok_eq ?_; simp only [↓reduceIte]; exact hend.run
        ends := .one (by have hst := hend.step; rw [hqr'_eq] at hst; exact hst) hend.silent
          (by rw [hend.now_eq]) (by rw [hend.ends, hkey]) hmemq hexp_r rfl
        inv := by rw [← hqr'_eq]; exact hend.inv
        v6_entries := fun k0 r0 hm hk0 => hinv6 k0 r0 (List.mem_filter.mp hm).1 hk0
        count := hend.count, data_max := hend.data_max, holding := hend.holding
        now_ge := by rw [hend.now_eq]; exact heff_ge, now_le := by rw [hend.now_eq]
        limit_last := fun _ => hend.limit_last, sent4 := rfl, aged_eq := rfl, paths_eq := rfl
        redir_eq := hend.redir_eq
        reasm_subset := fun _ he => (List.mem_filter.mp he).1
        explained := fun _ => (Machines.Rfc.Runs.nil (init := (· = st)) rfl).snoc (log := [])
          ⟨by have hst := hend.step; rw [hqr'_eq] at hst; exact hst,
            .end4 hend.ends fun _ _ _ => by unfold keyOf; rw [hv4']; exact nofun⟩ }⟩
  · have absent := hfind.missing (UScalar.eq_of_val_eq (Nat.le_antisymm hfind.le_count (Nat.le_of_not_lt hlt)))
    obtain ⟨s1, st1, pre, all⟩ := ipNativeRoutedInv_expire eff hmtu0 hAny hHost hA4 hR4Eq hR6Eq hinv hinv6 hns hunf
      heff_ge heff_lt
    have ends : RoutedKeyEnds c₀ (keyOf key) eff.val s st s1 st1.q pre :=
      .sweep absent all.runs all.silent all.none_expired (fun some => by rw [all.now_eq some]) all.swept all.not_due
    exact ⟨s1, st1.q, pre, {
      run := by
        rw [ip_expire_key_run _ _ _ _ _ hfind.ok_eq,
          ite_eq_left (UScalar.eq_of_val_eq (Nat.le_antisymm hfind.le_count (Nat.le_of_not_lt hlt)))]
        exact all.run
      ends := ends, inv := all.inv, v6_entries := all.inv6
      count := all.swept.count, data_max := all.swept.data_max, holding := all.swept.holding
      now_ge := (ends.clock heff_ge).1, now_le := (ends.clock heff_ge).2
      limit_last := all.swept.limit_of_noSweep6 absent
      sent4 := all.swept.sent4, aged_eq := all.sameMeta.2.2.2.2.2.1, paths_eq := all.sameMeta.2.2.2.2.2.2
      redir_eq := all.redir_eq
      reasm_subset := all.swept.reasm_subset
      explained := fun clean => all.swept.settings ▸ all.explained clean }⟩

#print axioms expire_key4_routed

end StackGlue.Poll
