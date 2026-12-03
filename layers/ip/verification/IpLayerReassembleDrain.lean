import IpLayerReassembleKeys

/-! # Reassembly: draining `Whole.State.reasm` by `expireReasm4`/`expireReasm6` -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerReassemble

open IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host

/-- Condition under which an IPv4 reassembly entry may expire silently (`owe = []`)
in `Whole.Step.expireReasm4`: no offset-zero fragment, abandoned, ICMPv4 error
suppressed by RFC 1122 section 3.2.2, directed broadcast, or no route back to source. -/
def V4SilentExpire (cfg : HostConfig) (paths : HostPaths)
    (r : FictionetSpec.Ip.Host.Reassembly) : Prop :=
  r.zero = none ∨ r.abandoned = true ∨
  ∃ z, r.zero = some z ∧
    (FictionetSpec.Ip.Icmp4ErrorSuppressed false
      (fun a => cfg.broadcast4 (natBytes 4 a.toNat) = true)
      ⟨z.invoking, if z.linkGroup then .broadcast else .unicast,
        broadcastTo4 cfg (destination4 z.header)⟩ ∨
     (hostAddresses cfg).directedBroadcast (addr4 (destination4 z.header)) ∨
     (∀ out x, FictionetSpec.Ip.Icmp4ErrorResponse (Whole.errorContext4 cfg cfg.upper4)
        ⟨z.invoking, if z.linkGroup then .broadcast else .unicast,
          broadcastTo4 cfg (destination4 z.header)⟩
        .reassemblyTimeout out x →
        ¬ ∃ hop, FirstHop cfg paths (Whole.key4Datagram out) hop))

/-- Condition under which an IPv4 reassembly entry can expire in `Whole.Step.expireReasm4`,
either silently (`owe = []`) or emitting frames `owe ≠ []` all satisfying `P`. -/
def V4ExpirableWith (cfg : HostConfig) (paths : HostPaths)
    (P : StackBoundary.Frame → Prop) (r : FictionetSpec.Ip.Host.Reassembly) : Prop :=
  V4SilentExpire cfg paths r ∨
  ∃ owe z out x,
    owe ≠ [] ∧ (∀ f ∈ owe, P f) ∧
    r.zero = some z ∧ r.abandoned = false ∧
    Whole.Carries4Reply (min cfg.mtu4 (paths.sendLimit cfg (Whole.key4Datagram out))) out owe ∧
    FictionetSpec.Ip.Icmp4ErrorResponse (Whole.errorContext4 cfg cfg.upper4)
      ⟨z.invoking, if z.linkGroup then .broadcast else .unicast,
        broadcastTo4 cfg (destination4 z.header)⟩
      .reassemblyTimeout out x

theorem max_deadline_ge (cfg : HostConfig)
    (entries : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)) (t : Nat) :
    let t' := entries.foldl (fun acc e => max acc (e.2.first + timeout cfg e.1)) t
    t ≤ t' ∧ ∀ e ∈ entries, e.2.first + timeout cfg e.1 ≤ t' := by
  induction entries generalizing t with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    obtain ⟨h1, h2⟩ := ih (max t (a.2.first + timeout cfg a.1))
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, ?_⟩
    intro e he
    rcases he with rfl | hmem
    · exact Nat.le_trans (Nat.le_max_right _ _) h1
    · exact h2 e hmem

/-- Some entry of a nonempty table has the earliest deadline. -/
theorem exists_min_deadline (cfg : HostConfig)
    (l : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)) (h : l ≠ []) :
    ∃ x ∈ l, ∀ y ∈ l, x.2.first + timeout cfg x.1 ≤ y.2.first + timeout cfg y.1 := by
  induction l with
  | nil => exact absurd rfl h
  | cons a rest ih =>
    by_cases hr : rest = []
    · subst hr
      exact ⟨a, List.mem_cons_self, by simp⟩
    · obtain ⟨x, hx, hmin⟩ := ih hr
      by_cases hle : a.2.first + timeout cfg a.1 ≤ x.2.first + timeout cfg x.1
      · refine ⟨a, List.mem_cons_self, ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact Nat.le_refl _
        · exact Nat.le_trans hle (hmin y hy)
      · refine ⟨x, List.mem_cons_of_mem _ hx, ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · omega
        · exact hmin y hy

/-- Expire the reassemblies one by one, the earliest deadline first, each at its own deadline (so no
other one is past its deadline at that moment): `OnTimeLog` stays, every event is timed between the
earliest deadline `t0` and the latest `T`, and nothing crosses the layer's edges. -/
theorem drain_reasm_aux (cfg : HostConfig) (ch : Whole.Choices)
    (P : StackBoundary.Frame → Prop) (t0 T : Nat) :
    ∀ (n : Nat) (l : List Whole.Ev) (q : Whole.State),
      q.reasm.length ≤ n →
      q.held = none →
      IpLayerRuns.Runs cfg ch l q →
      Whole.OnTimeLog cfg ch (Whole.whole cfg ch).time l →
      (∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z) →
      (∀ e ∈ q.reasm, t0 ≤ e.2.first + timeout cfg e.1 ∧ e.2.first + timeout cfg e.1 ≤ T) →
      (∀ k r, (k, r) ∈ q.reasm → (∃ s d p i, k = .v4 s d p i) → V4ExpirableWith cfg q.paths P r) →
      ∃ (ext : List Whole.Ev) (added : List StackBoundary.Frame) (q' : Whole.State),
        IpLayerRuns.Runs cfg ch (l ++ ext) q' ∧
        Whole.OnTimeLog cfg ch (Whole.whole cfg ch).time (l ++ ext) ∧
        (∀ e ∈ ext, (Whole.whole cfg ch).below e = [] ∧ (Whole.whole cfg ch).above e = [] ∧
          (Whole.whole cfg ch).up e = [] ∧ (Whole.whole cfg ch).down e = [] ∧
          ∃ te, (Whole.whole cfg ch).time e = some te ∧ t0 ≤ te ∧ te ≤ T) ∧
        (∀ f ∈ added, P f) ∧
        q'.reasm = [] ∧
        q'.owed = q.owed ++ added ∧
        q'.paths = q.paths ∧
        q'.errors6 = q.errors6 ∧
        q'.sent4 = q.sent4 ∧
        q'.sent6 = q.sent6 ∧
        q'.sent6Frag = q.sent6Frag ∧
        q'.held = none := by
  intro n
  induction n with
  | zero =>
    intro l q hlen hheld hrun hlog _ _ _
    have hnil : q.reasm = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    exact ⟨[], [], q, (by rw [List.append_nil]; exact hrun), (by rw [List.append_nil]; exact hlog),
      (fun _ h => nomatch h), (fun _ h => nomatch h), hnil, by simp, rfl, rfl, rfl, rfl, rfl, hheld⟩
  | succ n ih =>
    intro l q hlen hheld hrun hlog hunf hdl hv4
    by_cases hne : q.reasm = []
    · exact ⟨[], [], q, (by rw [List.append_nil]; exact hrun), (by rw [List.append_nil]; exact hlog),
        (fun _ h => nomatch h), (fun _ h => nomatch h), hne, by simp, rfl, rfl, rfl, rfl, rfl, hheld⟩
    obtain ⟨⟨k, r⟩, hmem, hmin⟩ := exists_min_deadline cfg q.reasm hne
    have hunf_r : ¬ ∃ n z, Finished r n z := hunf (k, r) hmem
    obtain ⟨hdl_lo, hdl_hi⟩ := hdl (k, r) hmem
    have hfilt_len : (q.reasm.filter (fun p => decide (p.1 ≠ k))).length ≤ n := by
      have hlt : (q.reasm.filter (fun p => decide (p.1 ≠ k))).length < q.reasm.length := by
        apply List.length_filter_lt_length_iff_exists.mpr
        exact ⟨(k, r), hmem, by simp⟩
      omega
    have hstep_ex : ∃ (ev : Whole.Ev) (owe : List StackBoundary.Frame) (q1 : Whole.State),
        Whole.Step cfg ch q ev q1 ∧
        (Whole.whole cfg ch).below ev = [] ∧ (Whole.whole cfg ch).above ev = [] ∧
        (Whole.whole cfg ch).up ev = [] ∧ (Whole.whole cfg ch).down ev = [] ∧
        (Whole.whole cfg ch).time ev = some (r.first + timeout cfg k) ∧
        (∀ f ∈ owe, P f) ∧
        q1 = { q with owed := q.owed ++ owe, reasm := q.reasm.filter (fun p => decide (p.1 ≠ k)) } := by
      cases hk : k with
      | v4 s d p i =>
        subst hk
        rcases hv4 (.v4 s d p i) r hmem ⟨s, d, p, i, rfl⟩ with hsil | ⟨owe, z, out, x, hne', hP, hz, hab, hcar, herr⟩
        · refine ⟨.expireReasm4 (r.first + timeout cfg (.v4 s d p i)) (.v4 s d p i) [], [], _, ?_,
            rfl, rfl, rfl, rfl, rfl, (fun _ h => nomatch h), rfl⟩
          refine ⟨r, hmem, ⟨s, d, p, i, rfl⟩, Nat.le_refl _, hunf_r, Or.inl ⟨rfl, ?_⟩, ?_⟩
          · rcases hsil with h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inr h))
          · cases q; simp_all
        · refine ⟨.expireReasm4 (r.first + timeout cfg (.v4 s d p i)) (.v4 s d p i) owe, owe, _, ?_,
            rfl, rfl, rfl, rfl, rfl, hP, rfl⟩
          refine ⟨r, hmem, ⟨s, d, p, i, rfl⟩, Nat.le_refl _, hunf_r,
            Or.inr ⟨hne', z, out, x, hz, hab, hcar, herr⟩, ?_⟩
          cases q; simp_all
      | v6 s d i =>
        subst hk
        refine ⟨.expireReasm6 (r.first + timeout cfg (.v6 s d i)) (.v6 s d i) none, [], _, ?_,
          rfl, rfl, rfl, rfl, rfl, (fun _ h => nomatch h), rfl⟩
        refine ⟨r, hmem, ⟨s, d, i, rfl⟩, Nat.le_refl _, hunf_r, trivial, ?_⟩
        cases q; simp_all [Whole.State.owe]
    obtain ⟨ev, owe, q1, hstep, hbel, habv, hup, hdn, htm, hPowe, hq1⟩ := hstep_ex
    have hrun1 : IpLayerRuns.Runs cfg ch (l ++ [ev]) q1 := Machines.Rfc.Runs.snoc hrun hstep
    have hlog1 : Whole.OnTimeLog cfg ch (Whole.whole cfg ch).time (l ++ [ev]) := by
      refine IpLayerRuns.onTimeLog_snoc hlog hrun ?_
      rintro t ht ⟨k', r', hm', _, hlt⟩
      rw [htm, Option.some.injEq] at ht
      have := hmin (k', r') hm'
      simp only at this
      omega
    have hunf1 : ∀ e ∈ q1.reasm, ¬ ∃ n z, Finished e.2 n z := by
      intro e he; rw [hq1] at he
      exact hunf e (List.mem_of_mem_filter he)
    have hdl1 : ∀ e ∈ q1.reasm, t0 ≤ e.2.first + timeout cfg e.1 ∧ e.2.first + timeout cfg e.1 ≤ T := by
      intro e he; rw [hq1] at he
      exact hdl e (List.mem_of_mem_filter he)
    have hv4_1 : ∀ k' r', (k', r') ∈ q1.reasm → (∃ s d p i, k' = .v4 s d p i) →
        V4ExpirableWith cfg q1.paths P r' := by
      intro k' r' hmem' hk'
      rw [hq1] at hmem' ⊢
      exact hv4 k' r' (List.mem_of_mem_filter hmem') hk'
    obtain ⟨ext, added, q', hrun', hlog', hio', hPadd, hreasm', howed', hpaths', herr6', hs4', hs6', hs6f',
      hheld'⟩ :=
      ih (l ++ [ev]) q1 (by rw [hq1]; exact hfilt_len) (by rw [hq1]; exact hheld) hrun1 hlog1 hunf1 hdl1 hv4_1
    refine ⟨ev :: ext, owe ++ added, q', ?_, ?_, ?_, ?_, hreasm', ?_,
      by rw [hpaths', hq1], by rw [herr6', hq1], by rw [hs4', hq1],
      by rw [hs6', hq1], by rw [hs6f', hq1], hheld'⟩
    · simpa only [List.append_assoc, List.cons_append, List.nil_append] using hrun'
    · simpa only [List.append_assoc, List.cons_append, List.nil_append] using hlog'
    · intro e he
      rcases List.mem_cons.mp he with rfl | hmem'
      · exact ⟨hbel, habv, hup, hdn, _, htm, hdl_lo, hdl_hi⟩
      · exact hio' e hmem'
    · intro f hf
      rcases List.mem_append.mp hf with h1 | h2
      · exact hPowe f h1
      · exact hPadd f h2
    · rw [howed', hq1, List.append_assoc]

/-- General reassembly drain: a run's state `q` with `q.held = none`, every slot unfinished and not past
its deadline at `t` (`t ≤ first + timeout`), and IPv4 slots expirable with `P`-frames: expiring the
slots in order of deadline, each at its own deadline, empties `q.reasm`, keeps the log on time, and
appends only `P`-satisfying frames to `q.owed`. Every event is timed at some `te` with `t ≤ te ≤ T`. -/
theorem reasm_drain_recoverable_with_owe (cfg : HostConfig) (ch : Whole.Choices)
    (P : StackBoundary.Frame → Prop) (l : List Whole.Ev) (q : Whole.State) (t : Nat)
    (hheld : q.held = none)
    (hrun : IpLayerRuns.Runs cfg ch l q)
    (hlog : Whole.OnTimeLog cfg ch (Whole.whole cfg ch).time l)
    (hunf : ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z)
    (hdl : ∀ e ∈ q.reasm, t ≤ e.2.first + timeout cfg e.1)
    (hv4 : ∀ k r, (k, r) ∈ q.reasm → (∃ s d p i, k = .v4 s d p i) → V4ExpirableWith cfg q.paths P r) :
    ∃ (T : Nat) (ext : List Whole.Ev) (added : List StackBoundary.Frame) (q' : Whole.State),
      t ≤ T ∧
      IpLayerRuns.Runs cfg ch (l ++ ext) q' ∧
      Whole.OnTimeLog cfg ch (Whole.whole cfg ch).time (l ++ ext) ∧
      (∀ e ∈ ext, (Whole.whole cfg ch).below e = [] ∧ (Whole.whole cfg ch).above e = [] ∧
        (Whole.whole cfg ch).up e = [] ∧ (Whole.whole cfg ch).down e = [] ∧
        ∃ te, (Whole.whole cfg ch).time e = some te ∧ t ≤ te ∧ te ≤ T) ∧
      (∀ f ∈ added, P f) ∧
      q'.reasm = [] ∧
      q'.owed = q.owed ++ added ∧
      q'.paths = q.paths ∧
      q'.errors6 = q.errors6 ∧
      q'.sent4 = q.sent4 ∧
      q'.sent6 = q.sent6 ∧
      q'.sent6Frag = q.sent6Frag ∧
      q'.held = none := by
  obtain ⟨ht_le, hbound⟩ := max_deadline_ge cfg q.reasm t
  obtain ⟨ext, added, q', hrun', hlog', hio', hP, hreasm', howed', hpaths', herr6', hs4', hs6', hs6f', hheld'⟩ :=
    drain_reasm_aux cfg ch P t (q.reasm.foldl (fun acc e => max acc (e.2.first + timeout cfg e.1)) t)
      q.reasm.length l q (Nat.le_refl _) hheld hrun hlog hunf
      (fun e he => ⟨hdl e he, hbound e he⟩) hv4
  exact ⟨_, ext, added, q', ht_le, hrun', hlog', hio', hP, hreasm', howed', hpaths', herr6', hs4', hs6', hs6f',
    hheld'⟩

end IpLayerReassemble
