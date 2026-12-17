import StackProofs.Top.Glue.PollNativeRoutedLiftExpire4

/-! Native expiry of one IPv4 reassembly key on the routed native IP invariant,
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

/-- Postcondition of `Ip.expire_key` on a `.V4` key in `IpNativeRoutedInv`, producing
either no event or one silent IPv4 reassembly expiry at `eff.val`. -/
structure ExpireKey4RoutedPost
    (c₀ c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (st : IpEvolvedState) (key : reasm.Key) (eff : U64)
    (s1 : StackDriven.IpState R MB) (q0 : Whole.State) (pre : List IpNativeRoutedEv) : Prop where
  run : Ip.expire_key (ipMem R MB) s key eff = ok s1
  pre_cases :
    (pre = [] ∧ s1 = s ∧ q0 = st.q) ∨
    (∃ ev, pre = [ev] ∧
      IpNativeRoutedStep c₀ st ev { st with q := q0 } ∧
      (ipNativeRoutedBelow c₀ ev = [] ∧ ipNativeRoutedAbove c₀ ev = [] ∧
        ipNativeRoutedUp c₀ ev = [] ∧ ipNativeRoutedDown c₀ ev = [] ∧ ipNativeRoutedTime c₀ ev = some eff.val) ∧
      s1.host.now = eff)
  inv : IpNativeRoutedInv (times := st.times) c e4 e6 r4 r6 g4 g6 s1 q0
  v6_entries : ReasmV6Inv (hostOf c e4 e6 g4 g6) q0.reasm
  count : s1.reasm.count = s.reasm.count
  data_max : s1.reasm.data_max = s.reasm.data_max
  holding : s1.reasm.holding = s.reasm.holding
  now_ge : s.host.now.val ≤ s1.host.now.val
  now_le : s1.host.now.val ≤ eff.val
  limit_last : s1.host.limit.last = s.host.limit.last
  sent4 : q0.sent4 = st.q.sent4
  aged_eq : q0.aged = st.q.aged
  paths_eq : q0.paths = st.q.paths
  redir_eq : redirOf s1.host = redirOf s.host
  unexpired : ∀ r, (keyOf key, r) ∈ q0.reasm → eff.val < r.first + st.lifetime (keyOf key) r.first
  reasm_subset : ∀ e ∈ q0.reasm, e ∈ st.q.reasm

/-- Native `Ip.expire_key` on any `.V4` key in `IpNativeRoutedInv` across all
`68..65535` device MTUs. -/
theorem expire_key4_routed
    {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {st : IpEvolvedState}
    (hHost : st.hostConfig c₀ = hostOf c e4 e6 g4 g6)
    (hAny : st.anyIp = c.any_ip) (hA4 : st.addrs4 = e4)
    (hR4Eq : st.routes4 = r4) (hR6Eq : st.routes6 = r6)
    (hinv : IpNativeRoutedInv (times := st.times) c e4 e6 r4 r6 g4 g6 s st.q)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) st.q.reasm)
    (hunf : ∀ e ∈ st.q.reasm, ¬ ∃ n z, Finished e.2 n z)
    (hmtu0 : c.mtu = c₀.mtu)
    (hns : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) st.q.paths)
    (key : reasm.Key) (hcanon : KeyCanonical key) (hv4 : key.version = .V4)
    (eff : U64) (heff_ge : s.host.now.val ≤ eff.val) (heff_lt : eff.val < U64.max) :
    ∃ s1 q0 pre, ExpireKey4RoutedPost c₀ c e4 e6 r4 r6 g4 g6 s st key eff s1 q0 pre := by
  let mem := ipMem R MB
  obtain ⟨rCfg, life, hto, hreasm⟩ := hinv.slots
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
          unfold Ip.expire_key; refine ek4_routed_bind hfind.ok_eq ?_
          simp only [show idx < s.reasm.count from by scalar_tac, ↓reduceIte]
          exact ek4_routed_bind hexp.ok_eq (by simp)
        pre_cases := Or.inl ⟨rfl, rfl, rfl⟩, inv := hinv, v6_entries := hinv6
        count := rfl, data_max := rfl, holding := rfl, now_ge := le_refl _, now_le := heff_ge
        limit_last := rfl, sent4 := rfl, aged_eq := rfl, paths_eq := rfl, redir_eq := rfl
        unexpired := fun r hr => by
          have hq_eq : r = r_ent := pairwise_unique_val hreasm.pairwise hr hmemq; subst hq_eq
          have h1 := hmatch.firstEq; have h2 := hmatch.timeoutEq; rw [hto _ _ hmemq] at h2; change _ = st.lifetime _ _ at h2
          have hn2 : ¬ ((ss.val[idx.val]'hvl').first.val + (ss.val[idx.val]'hvl').timeout_ms.val ≤ eff.val) :=
            fun h => hnot ⟨hact, h⟩
          omega
        reasm_subset := fun _ h => h }⟩
    | true =>
      obtain ⟨hsl_act, hdead_le⟩ := hexp.expired_iff.mp rfl
      have hv4' : (ss.val[idx.val]'hvl').key.version = .V4 := by rw [hkey]; exact hv4
      have hmatch' : SlotMatches (life := life) rCfg s.reasm.data_max.val bs idx.val (ss.val[idx.val]'hvl')
          (keyOf (ss.val[idx.val]'hvl').key) r_ent := by simpa [hkey] using hmatch
      have hexp_r : r_ent.first + st.lifetime (keyOf (ss.val[idx.val]'hvl').key) r_ent.first ≤ eff.val := by
        have h1 := hmatch'.firstEq; have h2 := hmatch'.timeoutEq; rw [hto _ r_ent (by rw [hkey]; exact hmemq)] at h2
        change _ = st.lifetime _ _ at h2; omega
      obtain ⟨h1, r1, owe, ev, hend⟩ := ipNativeRoutedInv_end_slot4_ordered hHost hmtu0 hAny hA4 hR4Eq hR6Eq hinv hns idx eff heff_ge heff_lt
        hlt ss bs hfind.slots_ref hfind.memory_ref hvl' hsl_act hv4' r_ent
        (by rw [hkey]; exact hmemq) (hunf _ hmemq) hexp_r hto hreasm hmatch'
      let qr' := st.q.reasm.filter (fun p => decide (p.1 ≠ keyOf key))
      have hqr'_eq : st.q.reasm.filter (fun p => decide (p.1 ≠ keyOf (ss.val[idx.val]'hvl').key)) = qr' := by rw [hkey]
      refine ⟨{ s with host := h1, reasm := r1 }, { st.q with owed := st.q.owed ++ owe, reasm := qr' },
        [ev], {
        run := by
          unfold Ip.expire_key; refine ek4_routed_bind hfind.ok_eq ?_
          simp only [show idx < s.reasm.count from by scalar_tac, ↓reduceIte]
          refine ek4_routed_bind hexp.ok_eq ?_; simp only [↓reduceIte]; exact hend.run
        pre_cases := Or.inr ⟨ev, rfl, by have hst := hend.step; rw [hqr'_eq] at hst; exact hst,
          hend.silent, hend.now_eq⟩
        inv := by rw [← hqr'_eq]; exact hend.inv
        v6_entries := fun k0 r0 hm hk0 => hinv6 k0 r0 (List.mem_filter.mp hm).1 hk0
        count := hend.count, data_max := hend.data_max, holding := hend.holding
        now_ge := by rw [hend.now_eq]; exact heff_ge, now_le := by rw [hend.now_eq]
        limit_last := hend.limit_last, sent4 := rfl, aged_eq := rfl, paths_eq := rfl, redir_eq := hend.redir_eq
        unexpired := fun r hr => by simp only [qr', List.mem_filter, decide_eq_true_eq] at hr; exact absurd rfl hr.2
        reasm_subset := fun _ he => (List.mem_filter.mp he).1 }⟩
  · have hge : s.reasm.count.val ≤ idx.val := Nat.le_of_not_lt hlt
    have hlt_f : ¬ (idx < s.reasm.count) := by scalar_tac
    refine ⟨s, st.q, [], {
      run := by unfold Ip.expire_key; refine ek4_routed_bind hfind.ok_eq ?_; simp [hlt_f]
      pre_cases := Or.inl ⟨rfl, rfl, rfl⟩, inv := hinv, v6_entries := hinv6
      count := rfl, data_max := rfl, holding := rfl, now_ge := le_refl _, now_le := heff_ge
      limit_last := rfl, sent4 := rfl, aged_eq := rfl, paths_eq := rfl, redir_eq := rfl
      unexpired := fun r hr => False.elim (hfind.missing (UScalar.eq_of_val_eq (Nat.le_antisymm hfind.le_count hge)) r hr)
      reasm_subset := fun _ h => h }⟩

#print axioms expire_key4_routed

end StackGlue.Poll
