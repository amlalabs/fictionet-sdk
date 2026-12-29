import LinkLayer.Lemmas.Nd.Recv.RecvClean

/-! # Link layer Neighbor Discovery `owe_nd_spec` and `advertised_cache_branch`

This file: `owe_nd_spec`, `AdvertisedCacheBranchPost`, `advertised_cache_branch`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link LinkLayerState
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerNdRecv

variable {lm : _root_.Link.Calls.LinkMemory}

/-! ## Section 3: `owe_nd_spec`, `advertised_spec`, and `redirected_spec` -/

/-- `discovery.Link.owe_nd` queues an NA `out` matching `sol` when `s.owed_len < 8`. -/
theorem owe_nd_spec {c : _root_.Link.Calls.Config} (deps : NdRecvDeps (lm := lm) c)
    {s : lm.State} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (out : ndwire.NdOut) (sol : _root_.Link.Calls.Solicited)
    (hlen : s.owed_len.val < 8)
    (hrel : NdNaRel c q s.address out sol)
    (hfresh : ∀ t0 : U64, out.anycast_at = .At t0 → s.now.val ≤ t0.val) :
    ∃ s', discovery.Link.owe_nd lm.mem s out = ok (true, s') ∧
      s' = { s with owed := s'.owed, owed_len := s'.owed_len } ∧
      StateInv c s' { q with nd := { q.nd with owedNa := q.nd.owedNa ++ [sol] } } := by
  unfold discovery.Link.owe_nd
  have hwr := deps.owe_nd_na_writable inv out sol hrel
  rw [hwr, Std.bind_ok]
  simp only [↓reduceIte]
  obtain ⟨s', owe_post⟩ :=
    LinkLayerArp.owe_spec s (Owed.Nd out) inv.owed_start_lt hlen
  have howe := owe_post.run
  have hst' := owe_post.owed_start_eq
  have hlen' := owe_post.len_inc
  have hs'_eq := owe_post.frame
  have hring' := owe_post.ring
  refine ⟨s', howe, hs'_eq, ?_⟩
  have hf : LinkRecord.Keeps [.owed, .owedLen] s s' := by frame_same [hs'_eq, hst']
  refine
    (LinkStateFrame.inv_frame inv [.owed, .owedLen] [.ndOwedNa]
      (by frame_same using hf)
      (by frame_same)
      (by
        state_frame_rest
        case owedLenLe =>
          omega
        case deferredNowFresh =>
          exact deferredNowFresh_push inv.deferred_now_fresh hf.now hf.last_deferral hf.prior_deferral
            (.Nd out) hring' (fun o ho t0 hat => by cases ho; exact hfresh t0 hat)
        case owedArpRel =>
          rw [hf.address, hring']
          have : owedArps (ringElems s.owed.val s.owed_start.val s.owed_len.val 8 ++ [Owed.Nd out]) =
              owedArps (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) := by
            simp [owedArps]
          rw [this]; exact inv.owed_arp_rel
        case owedNdRel =>
          obtain ⟨dr, lv, hperm, hdrop, hlive⟩ := inv.owed_nd_rel
          refine ⟨dr, lv ++ [sol], ?_, ?_, ?_⟩
          · rw [← List.append_assoc]
            exact hperm.append_right [sol]
          · rw [hf.now]; exact hdrop
          · rw [hf.address, hring']
            have : owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8 ++ [Owed.Nd out]) =
                owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) ++ [out] := by
              simp [owedNds]
            rw [this]
            have happ2 : ∀ {α β : Type} {R : α → β → Prop} {l1 l2 : List α} {r1 r2 : List β},
                List.Forall₂ R l1 r1 → List.Forall₂ R l2 r2 → List.Forall₂ R (l1 ++ l2) (r1 ++ r2) := by
              intro α β R l1 l2 r1 r2 h1 h2
              induction h1 with
              | nil => exact h2
              | cons hx _ ih => exact .cons hx ih
            exact happ2 (hlive.imp fun _ _ h => by simpa [NdNaRel, _root_.Link.Calls.NdState.assigned] using h)
              (.cons (by simpa [NdNaRel, _root_.Link.Calls.NdState.assigned] using hrel) .nil)))

private theorem naUpdate_reach_nonact (router solicited overrides : Bool)
    (tlla : Option _root_.Link.Eth.Mac) (en0 en : _root_.Link.Nd.Host.Entry)
    (hrs : en0.reach = .reachable ∨ en0.reach = .stale)
    (h : (_root_.Link.Nd.Host.naUpdate router solicited overrides tlla (some en0)).1 = some en) :
    en.reach = .reachable ∨ en.reach = .stale := by
  unfold _root_.Link.Nd.Host.naUpdate at h
  cases tlla with
  | none =>
    rcases hrs with hr0 | hr0 <;> cases solicited <;>
      simp only [hr0, Option.isSome_none, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        Option.some.injEq] at h <;>
      (rw [← h]; simp)
  | some m =>
    cases hne : (some m != en0.linkAddr) <;> cases overrides <;> cases solicited <;>
      rcases hrs with hr0 | hr0 <;>
      simp only [hr0, hne, Option.isSome_some, Bool.and_false,
        Bool.and_true, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        reduceCtorEq, Option.some.injEq] at h <;>
      (rw [← h]; simp [hr0])

private theorem setEntry_act_missed (n : _root_.Link.Calls.NdState) (t : Nat)
    (a : _root_.Link.Nd.Ip6) (e : Option _root_.Link.Nd.Host.Entry) (conf : Bool)
    (acts : List _root_.Link.Nd.Host.Action) (m : Bool) (hm : n.missedDeadline = true → m = true) :
    { ((n.setObservedEntry t a e conf).act a acts) with
      missedDeadline := ((n.setObservedEntry t a e conf).act a acts).missedDeadline || m } =
    (({ n with missedDeadline := m } : _root_.Link.Calls.NdState).setObservedEntry t a e conf).act a acts := by
  have hm_or : (n.missedDeadline || m) = m := by cases h : n.missedDeadline <;> simp [hm, h]
  simp [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry, hm_or]

private theorem na_update_after_lb {c : _root_.Link.Calls.Config}
    {s : lm.State} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (router solicited overrides : Bool) (target : U128)
    (tlla : Option _root_.Link.Eth.Mac) (after : Option nd.Entry) (acts : nd.Actions)
    (hna_eq : (after.map readEntry, readActions acts) =
      _root_.Link.Nd.Host.naUpdate router solicited overrides tlla (q.nd.cache (ip6Of target))) :
    ∀ en, after = some en →
      (en.reach = .Incomplete ∨ en.reach = .Delay ∨ en.reach = .Probe) → target ≠ 1#u128 := by
  intro en ha hact h1; subst h1
  have hbefore_nonact : ∀ en0, q.nd.cache (ip6Of 1#u128) = some en0 →
      en0.reach = .reachable ∨ en0.reach = .stale := by
    intro en0 hc1
    rw [inv.cache_eq] at hc1
    cases hf : s.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = ip6Of 1#u128)) with
    | none => rw [hf] at hc1; cases hc1
    | some nb =>
      rw [hf] at hc1; simp only [Option.bind_some] at hc1
      split at hc1
      · cases hc1
      simp only [Option.some.injEq] at hc1
      have hmem := List.mem_of_find?_eq_some hf
      have hpred := List.find?_some hf
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hpred
      have hnb1 : nb.address = 1#u128 := ip6Of_inj hpred.2
      have hcf := inv.cache_fields nb hmem hpred.1
      have hna_lb := hcf.not_loopback
      rw [← hc1]
      cases hr : nb.entry.reach with
      | Reachable => exact Or.inl (by simp [readEntry, readReach, hr])
      | Stale => exact Or.inr (by simp [readEntry, readReach, hr])
      | Incomplete => exact absurd hnb1 (hna_lb (Or.inl hr))
      | Delay => exact absurd hnb1 (hna_lb (Or.inr (Or.inl hr)))
      | Probe => exact absurd hnb1 (hna_lb (Or.inr (Or.inr hr)))
  have hna_r := congrArg Prod.fst hna_eq
  rw [ha] at hna_r
  cases hc1 : q.nd.cache (ip6Of 1#u128) with
  | none =>
    rw [hc1] at hna_r; simp only [_root_.Link.Nd.Host.naUpdate, Option.map_some] at hna_r; cases hna_r
  | some en0 =>
    have hrs := hbefore_nonact en0 hc1
    rw [hc1] at hna_r
    have hre_not : (readEntry en).reach = .reachable ∨ (readEntry en).reach = .stale :=
      naUpdate_reach_nonact router solicited overrides tlla en0 (readEntry en) hrs hna_r.symm
    simp only [readEntry, readReach] at hre_not
    rcases hact with h | h | h <;> rw [h] at hre_not <;> simp at hre_not

private theorem setEntry_act_ipv6Disabled (n : _root_.Link.Calls.NdState) (t : Nat)
    (a : _root_.Link.Nd.Ip6) (e : Option _root_.Link.Nd.Host.Entry) (conf : Bool)
    (acts : List _root_.Link.Nd.Host.Action) :
    ((n.setObservedEntry t a e conf).act a acts).ipv6Disabled = n.ipv6Disabled := by
  simp [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry]

private theorem accepts_na_cache {c : _root_.Link.Calls.Config} {n : _root_.Link.Calls.NdState}
    {t : Nat} {ip : _root_.Link.Nd.IpFields} {icmp : _root_.Link.Bytes}
    {router solicited overrides : Bool}
    {target : _root_.Link.Nd.Ip6} {os : List _root_.Link.Nd.Option'}
    {e : Option _root_.Link.Nd.Host.Entry} {acts : List _root_.Link.Nd.Host.Action}
    {d : Option _root_.Link.Nd.Ip6}
    (htest : n.test target = none) (hass : n.assigned target = false)
    (hna : (e, acts) = _root_.Link.Nd.Host.naUpdate router solicited overrides (_root_.Link.Calls.tlla os) (n.cache target))
    (hd : acts.contains .removeRouter = true →
      ((n.setObservedEntry t target e (solicited && e.any (·.reach == .reachable))).act target acts).DefaultRouter d) :
    _root_.Link.Calls.Accepts c n t ip icmp (.na router solicited overrides target) os
      (if acts.contains .removeRouter = true then
        LinkLayerNdCore.toldOf c.maxOwedUp
          ((n.setObservedEntry t target e (solicited && e.any (·.reach == .reachable))).act target acts) d
      else (n.setObservedEntry t target e (solicited && e.any (·.reach == .reachable))).act target acts)
      false d := by
  simp only [_root_.Link.Calls.Accepts, htest, hass, Bool.false_eq_true, ↓reduceIte]
  rw [← hna]
  dsimp only
  by_cases hrm : acts.contains .removeRouter = true
  · rw [ite_eq_left hrm, ite_eq_left hrm]
    exact ⟨hd hrm, rfl⟩
  · rw [ite_eq_right hrm, ite_eq_right hrm]

/-- Telling IP of a router keeps the missed-deadline latch. -/
private theorem toldOf_missed (cap : Option Nat) (n : _root_.Link.Calls.NdState) (d : Option _root_.Link.Nd.Ip6)
    (m : Bool) :
    { LinkLayerNdCore.toldOf cap n d with missedDeadline := m } =
      LinkLayerNdCore.toldOf cap { n with missedDeadline := m } d := by
  unfold LinkLayerNdCore.toldOf _root_.Link.Calls.NdState.tell
  dsimp only
  split
  · rfl
  · split <;> rfl

/-- What `advertised_cache_branch` gives about `s'`, `es`, `q'`. -/
structure AdvertisedCacheBranchPost (c : _root_.Link.Calls.Config) (s : lm.State) (q : _root_.Link.Calls.State) (b : _root_.Link.Bytes) (router : Bool) (solicited : Bool) (overrides : Bool) (target : U128) (tlla : Option (Std.Array U8 6#usize)) (s' : lm.State) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  run : (do
      let before ← nd.Nd.entry lm.mem s.nd target
      let (after1, actions) ← nd.na_update router solicited overrides tlla before
      let confirmed ← if solicited then ok discovery.Confirmed.Yes else ok discovery.Confirmed.No
      discovery.Link.apply6 lm.mem s s.now target after1 actions confirmed) = ok s'
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q'
  below_eq : es.flatMap (_root_.Link.Calls.rfc c).below = [.frame b]
  above_nil : es.flatMap (_root_.Link.Calls.rfc c).above = []
  up_nil : es.flatMap (_root_.Link.Calls.rfc c).up = []
  down_nil : es.flatMap (_root_.Link.Calls.rfc c).down = []
  time_ok : (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
      (_root_.Link.Calls.rfc c).time e = some s.now.val)
  clean : (∀ e ∈ es, IsRecvCleanEv s.now.val e)
  inv : StateInv c s' q'
  places : PlacesForHeard (AbsentAfter c q) es := by exact .inl (by simp [KeepsPlaces])

theorem advertised_cache_branch {c : _root_.Link.Calls.Config} (deps : NdRecvDeps (lm := lm) c)
    {s : lm.State} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (late_accounted : Late c q.nd s.now.val → q.nd.missedDeadline = true ∨ q.nd.Overdue c s.now.val)
    (b : _root_.Link.Bytes) (f : _root_.Link.Eth.Frame)
    (ip : _root_.Link.Nd.IpFields) (icmp : _root_.Link.Bytes)
    (router solicited overrides : Bool) (target : U128)
    (tlla : Option (Std.Array U8 6#usize)) (os : List _root_.Link.Nd.Option')
    (hcarries : _root_.Link.Calls.CarriesNd b f ip icmp)
    (hrecog : c.station.recog.Recognizes f.dst)
    (hident : _root_.Link.Nd.Host.Identifies q.nd.own (fun _ => false) ip.dst)
    (hnlb : _root_.Link.Nd.isLoopback ip.src = false)
    (hnmc : _root_.Link.Nd.isMulticast ip.src = false)
    (hrec : _root_.Link.Nd.ReceivesConfiguredFor true (q.nd.rx c s.now.val) ip icmp
      (.accept (.na router solicited overrides (ip6Of target)) os))
    (htlla : tlla.map macOf = _root_.Link.Calls.tlla os)
    (htest_none : q.nd.test (ip6Of target) = none)
    (hass_false : q.nd.assigned (ip6Of target) = false) :
    ∃ s' es q', AdvertisedCacheBranchPost c s q b router solicited overrides target tlla s' es q' := by
  have htar_nm : target.val / 2 ^ 120 ≠ 0xff :=
    (ip6Of_not_multicast_iff target).mp (receives_accept_na hrec)
  obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
  have hm_mono : q.nd.missedDeadline = true → m = true := fun h => hm.mpr (Or.inl h)
  have hqat : q.at s.now.val = q := state_at_eq inv.clock_eq
  have hcond_nd : q.nd.ipv6Disabled = false ∧ _root_.Link.Nd.Host.Identifies q.nd.own (fun _ => false) ip.dst ∧
      _root_.Link.Nd.isLoopback ip.src = false ∧ _root_.Link.Nd.isMulticast ip.src = false :=
    ⟨inv.ipv6_enabled, hident, hnlb, hnmc⟩
  obtain ⟨before, hbefore_ok, hbefore_eq⟩ := deps.entry_spec s.nd target
  have hbefore_map : before.map readEntry = q.nd.cache (ip6Of target) := by
    rw [hbefore_eq, inv.cache_eq]
    cases (s.nd.cache.val.find? (fun nb => nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of target))) with
    | none => rfl
    | some nb => cases h : nb.failed <;> simp [h]
  obtain ⟨after, acts, na_update_ok_post⟩ :=
    na_update_ok router solicited overrides tlla before
  have hna_ok := na_update_ok_post.run
  have hna_eq := na_update_ok_post.read_eq
  have hno_sol := na_update_ok_post.no_solicit
  have hno_unreach := na_update_ok_post.no_unreach
  rw [hbefore_map, htlla] at hna_eq
  have hafter_nz : after.isSome → target ≠ 0#u128 ∧ target.val / 2 ^ 120 ≠ 0xff := by
    intro hsome
    refine ⟨?_, htar_nm⟩
    intro h0; subst h0
    have hnone : q.nd.cache (ip6Of 0#u128) = none := by
      rw [inv.cache_eq]
      have hf : s.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = ip6Of 0#u128)) = none := by
        rw [List.find?_eq_none]
        intro nb _ h; simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h
        exact h.1 (ip6Of_inj h.2)
      rw [hf]; rfl
    rw [hnone] at hna_eq
    have h1 := congrArg Prod.fst hna_eq
    simp only [_root_.Link.Nd.Host.naUpdate] at h1
    cases h : after <;> simp [h] at hsome h1
  have hafter_lb := na_update_after_lb inv router solicited overrides target (_root_.Link.Calls.tlla os) after acts hna_eq
  have hafter_existing : ∀ en, after = some en →
      (en.reach = .Incomplete ∨ en.reach = .Delay ∨ en.reach = .Probe) →
      ∃ nb ∈ s.nd.cache.val, nb.address = target ∧ nb.failed = false ∧ nb.entry.reach = en.reach := by
    apply active_existing_of_find
    intro en ha
    have hreach_inj : ∀ r1 r2 : nd.Reach, readReach r1 = readReach r2 → r1 = r2 := by
      intro r1 r2 h; cases r1 <;> cases r2 <;> simp [readReach] at h <;> rfl
    have h1 := congrArg Prod.fst hna_eq
    rw [ha, Option.map_some] at h1
    rcases naUpdate_reach_stable router solicited overrides (_root_.Link.Calls.tlla os) (q.nd.cache (ip6Of target)) (readEntry en) h1.symm with
      hst | hrch | ⟨en0', hca0, hr0⟩
    · exact Or.inl (hreach_inj en.reach .Stale hst)
    · exact Or.inr (Or.inl (hreach_inj en.reach .Reachable hrch))
    · rw [← hbefore_map, Option.map_eq_some_iff] at hca0
      obtain ⟨en0, hb0, rfl⟩ := hca0
      exact Or.inr (Or.inr ⟨en0, by rw [← hbefore_eq, hb0], hreach_inj en0.reach en.reach hr0⟩)
  let conf : discovery.Confirmed := if solicited then .Yes else .No
  let q_m : _root_.Link.Calls.State := { q with nd := { q.nd with missedDeadline := m } }
  have inv_m : StateInv c s q_m := inv.with_missedDeadline m hm_mono
  have hrm_ok : acts.routers = .Remove → target ≠ 0#u128 ∧ ∃ nb ∈ s.nd.cache.val, nb.address = target := by
    intro hR
    have hin : _root_.Link.Nd.Host.Action.removeRouter ∈ readActions acts := by simp [readActions, hR]
    have h2 := congrArg Prod.snd hna_eq
    cases hc : q.nd.cache (ip6Of target) with
    | none =>
      rw [hc] at h2; simp only [_root_.Link.Nd.Host.naUpdate] at h2; rw [h2] at hin; cases hin
    | some en =>
      rw [inv.cache_eq] at hc
      cases hf : s.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = ip6Of target)) with
      | none => rw [hf] at hc; cases hc
      | some nb =>
        have hp := List.find?_some hf
        simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hp
        have heq := ip6Of_inj hp.2
        exact ⟨heq ▸ hp.1, nb, List.mem_of_find?_eq_some hf, heq⟩
  obtain ⟨d, s', es2, q', hd_def, happ_ok, hs'_eq, _, hrun2, hkind2, _, _, inv'⟩ :=
    deps.apply6_spec inv_m (fun h => hm.mpr (late_accounted h)) target after acts conf hafter_nz hafter_lb
      hno_unreach hno_sol hafter_existing (fun en ha hnorow => by
        exfalso
        have hnone : q.nd.cache (ip6Of target) = none := by
          rw [inv.cache_eq]
          have hf : s.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = ip6Of target)) = none := by
            rw [List.find?_eq_none]
            intro nb hnb h; simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h
            exact hnorow nb hnb (ip6Of_inj h.2)
          rw [hf]; rfl
        have h1 := congrArg Prod.fst hna_eq
        rw [hnone] at h1
        simp only [_root_.Link.Nd.Host.naUpdate] at h1
        rw [ha] at h1; simp at h1) hrm_ok
  have hrun2 := hrun2.resolve_right (fun refused => by
    have hnone : q.nd.cache (ip6Of target) = none := refused.canDecline.2.1
    obtain ⟨_, proposal, _⟩ := refused.canDecline.2.2.1
    have shape := congrArg Prod.fst hna_eq
    rw [hnone, proposal] at shape
    simp [_root_.Link.Nd.Host.naUpdate] at shape)
  let confBool : Bool := (match (generalizing := false) conf with | .Yes => true | .No => false) &&
    after.any (fun e => match e.reach with | .Reachable => true | _ => false)
  have hconf_eq : confBool = (solicited && (after.map readEntry).any (·.reach == .reachable)) := by
    have hany : after.any (fun e => match e.reach with | .Reachable => true | _ => false) =
        (after.map readEntry).any (·.reach == .reachable) := by
      cases after with
      | none => rfl
      | some en => cases hr : en.reach <;> simp [readEntry, readReach, hr]
    cases solicited <;> simp [confBool, conf, hany]
  let rm := (readActions acts).contains .removeRouter
  let n0 : _root_.Link.Calls.NdState :=
    (q.nd.setObservedEntry s.now.val (ip6Of target) (after.map readEntry)
      (solicited && (after.map readEntry).any (·.reach == .reachable))).act
      (ip6Of target) (readActions acts)
  let n_nd : _root_.Link.Calls.NdState := if rm = true then LinkLayerNdCore.toldOf c.maxOwedUp n0 d else n0
  let nm : _root_.Link.Calls.NdState :=
    (q_m.nd.setObservedEntry s.now.val (ip6Of target) (after.map readEntry) confBool).act
      (ip6Of target) (readActions acts)
  let q_app : _root_.Link.Calls.State :=
    { q_m with nd := if rm = true then LinkLayerNdCore.toldOf c.maxOwedUp nm d else nm }
  have hnm : { n0 with missedDeadline := n0.missedDeadline || m } = nm := by
    dsimp only [nm, q_m]
    rw [hconf_eq]
    exact setEntry_act_missed q.nd s.now.val (ip6Of target) (after.map readEntry)
      (solicited && (after.map readEntry).any (·.reach == .reachable)) (readActions acts) m hm_mono
  have hnd_eq_qapp :
      { q.at s.now.val with nd := { n_nd with missedDeadline := n_nd.missedDeadline || m } } = q_app := by
    rw [hqat]
    dsimp only [q_app, n_nd]
    by_cases hrm : rm = true
    · rw [ite_eq_left hrm, ite_eq_left hrm]
      obtain ⟨_, _, he⟩ := LinkLayerNdCore.toldOf_eq c.maxOwedUp n0 d
      have hmd : (LinkLayerNdCore.toldOf c.maxOwedUp n0 d).missedDeadline = n0.missedDeadline := by rw [he]
      rw [hmd, toldOf_missed, hnm]
    · rw [ite_eq_right hrm, ite_eq_right hrm, hnm]
  have hacc_nd : _root_.Link.Calls.Accepts c q.nd s.now.val ip icmp
      (.na router solicited overrides (ip6Of target)) os n_nd false d :=
    accepts_na_cache htest_none hass_false hna_eq (fun hrm => by
      have hd : nm.DefaultRouter d := hd_def hrm
      rw [← hnm] at hd
      exact LinkLayerNdCore.defaultRouter_congr hd rfl (fun _ _ => rfl) rfl rfl)
  have hstep_nd : _root_.Link.Calls.Step c q
      (.nd b f s.now.val ip icmp (.accept (.na router solicited overrides (ip6Of target)) os) false false d) q_app := by
    refine LinkStep.nd_iff.mpr ⟨m, { clock_le := by rw [inv.clock_eq], ethernet := inv.bareIp_false, carries := hcarries, recognized := hrecog, receives := ?_, missed := hm, outcome := ⟨n_nd, hacc_nd, ?_, ?_⟩ }⟩
    · simp only [hcond_nd, inv.configured_mtu_bound, inv.enhancedDad_c, Bool.true_or, and_self, ↓reduceIte]; exact hrec
    · rw [Bool.or_false]
      have h0 := setEntry_act_ipv6Disabled q.nd s.now.val (ip6Of target) (after.map readEntry)
        (solicited && (after.map readEntry).any (·.reach == .reachable)) (readActions acts)
      dsimp only [n_nd]
      split
      · obtain ⟨_, _, he⟩ := LinkLayerNdCore.toldOf_eq c.maxOwedUp n0 d
        rw [he]; exact h0
      · exact h0
    · simp only [_root_.Link.Calls.NdState.tentative, htest_none, Option.isSome_none,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact hnd_eq_qapp.symm
  have hsil2 : ∀ e ∈ es2, SilentAt c s.now.val e := by
    intro e he
    rcases hkind2 e he with ⟨cl, a, _, rfl⟩ | ⟨sol, mac, rfl⟩
    · exact nd_step_silent_of_evict
    · exact nd_step_silent_of_retargetNa
  have keeps : ∀ e ∈ es2, KeepsPlaces e := fun e member => by
    rcases hkind2 e member with ⟨_, _, taken, rfl⟩ | ⟨_, _, rfl⟩
    · have shape := congrArg Prod.fst hna_eq
      rw [show q.nd.cache (ip6Of target) = none from taken.absent] at shape
      exact absurd (by simpa [_root_.Link.Nd.Host.naUpdate] using shape) taken.learned
    · trivial
  let ev_nd := _root_.Link.Calls.Ev.nd b f s.now.val ip icmp
    (.accept (.na router solicited overrides (ip6Of target)) os) false false d
  have hconf_ok : (if solicited then ok discovery.Confirmed.Yes else ok discovery.Confirmed.No) = ok conf := by
    cases solicited <;> rfl
  have hrun2' : Machines.Rfc.Runs (fun x => x = q_app) (_root_.Link.Calls.Step c) es2 q' := by
    with_unfolding_all exact hrun2
  refine ⟨s', [ev_nd] ++ es2, q', { run := ?_,
                                    runs := runs_append (runs_single hstep_nd) hrun2',
                                    below_eq := by rw [List.flatMap_append, flatMap_silent_below hsil2]; rfl,
                                    above_nil := by rw [List.flatMap_append, flatMap_silent_above hsil2]; rfl,
                                    up_nil := by rw [List.flatMap_append, flatMap_silent_up hsil2]; rfl,
                                    down_nil := by rw [List.flatMap_append, flatMap_silent_down hsil2]; rfl,
                                    time_ok := ?_,
                                    clean := ?_,
                                    inv := inv'
                                    places := .inl (List.forall_mem_cons.mpr ⟨trivial, keeps⟩) }⟩
  · rw [hbefore_ok, Std.bind_ok, hna_ok, bind_ok_pair, hconf_ok, Std.bind_ok]
    exact happ_ok
  · intro e he
    rcases List.mem_append.mp he with h1 | h2
    · simp only [List.mem_singleton] at h1; subst h1; exact Or.inr rfl
    · exact (hsil2 e h2).time_eq
  · intro e he
    rcases List.mem_append.mp he with h1 | h2
    · simp only [List.mem_singleton] at h1; subst h1; rfl
    · rcases hkind2 e h2 with ⟨cl, a, _, rfl⟩ | ⟨sol, mac, rfl⟩ <;> first | rfl | trivial

end LinkLayerNdRecv
