import IpLayerPrepare

/-! # IP layer initialization (`Ip.build`) and initial recoverability

Proves:
* `initialWholeState` and `initialWholeState_initial`: the concrete initial
  `FictionetSpec.Ip.Host.Whole.State`;
* `ip_recoverable_empty`: `(Whole.whole cfg ch).Recoverable [] 0` (universal);
* `ip_build_spec`: full specification of `Ip.build` over arbitrary universal
  configurations (`Config`, `Limits`, `Arenas`, `addrs4`, `addrs6`, `groups4`,
  `groups6`) whenever `Ip.build ... = ok (some s₀)`, establishing `IpInv`,
  `ReasmV6Inv`, `s₀.host.now = 0`, `s₀.host.want_wake = U64.MAX`,
  `0 < s₀.host.icmp.count.val`, `s₀.reasm.holding = s₀.reasm.count`, and
  `config.reassembly_timeout_ms.val ≤ U64.max / 2`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble IpLayerSend
open IpLayerV4 IpLayerV6 IpLayerExpire
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IpLayerBuild

/-- Concrete initial `Whole.State` with empty paths, queues, histories, and reassembly, and the
slot count and reply ring of the host. -/
def initialWholeState (slots ring : Nat) : Whole.State where
  paths := { routes := [], failed := [], positive := [], paths := [] }
  owed := []
  errors6 := []
  sent4 := []
  sent6 := []
  sent6Frag := []
  reasm := []
  slots := slots
  ring := ring

theorem initialWholeState_initial {slots ring : Nat} (hs : 1 ≤ slots) (hr : 1 ≤ ring) :
    (initialWholeState slots ring).Initial :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hs, hr, rfl, rfl, rfl⟩

/-- The empty log is recoverable from time `0` under `Whole.whole` for any host
configuration and choices. -/
theorem ip_recoverable_empty (cfg : HostConfig) (ch : Whole.Choices) :
    (Whole.whole cfg ch).Recoverable [] 0 :=
  ⟨[], (fun _ h => by cases h), (fun _ h => by cases h),
    ⟨initialWholeState 1 1, Machines.Rfc.Runs.nil (initialWholeState_initial le_rfl le_rfl), rfl, rfl, rfl⟩,
    IpLayerRuns.onTimeLog_nil⟩

/-! ## Helper lemmas for `Ip.build` -/

private theorem bind_pair_ok {α β γ : Type} {m : Result (α × β)} {a : α} {b : β}
    {f : α → β → Result γ} (hm : m = ok (a, b)) :
    (do let (x, y) ← m; f x y) = f a b := by
  rw [hm, bind_ok]; rfl

private theorem usize_add_ok_val {x y z : Usize} (h : x + y = ok z) : z.val = x.val + y.val := by
  change UScalar.add x y = ok z at h
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt at h
  split_ifs at h
  · simp [Result.ofOption] at h; rw [← h]; simp
  · simp [Result.ofOption] at h

private theorem usize_mul_ok_val {x y z : Usize} (h : x * y = ok z) : z.val = x.val * y.val := by
  change UScalar.mul x y = ok z at h
  unfold UScalar.mul UScalar.tryMk UScalar.tryMkOpt at h
  split_ifs at h
  · simp [Result.ofOption] at h; rw [← h]; simp
  · simp [Result.ofOption] at h

private theorem mem_of_any_eq {α : Type} [DecidableEq α] {l1 l2 : List α}
    (h : ∀ x, l1.any (fun g => decide (g = x)) = l2.any (fun g => decide (g = x)))
    (x : α) : x ∈ l1 ↔ x ∈ l2 := by
  constructor
  · intro hm
    have h1 : ∃ g ∈ l1, g = x := ⟨x, hm, rfl⟩
    have h2 : (l1.any fun g => decide (g = x)) = true := by
      simp only [List.any_eq_true, decide_eq_true_eq]; exact h1
    rw [h x, List.any_eq_true] at h2
    obtain ⟨g, hg, hgx⟩ := h2
    rw [decide_eq_true_eq] at hgx; subst hgx; exact hg
  · intro hm
    have h2 : (l2.any fun g => decide (g = x)) = true := by
      simp only [List.any_eq_true, decide_eq_true_eq]; exact ⟨x, hm, rfl⟩
    rw [← h x, List.any_eq_true] at h2
    obtain ⟨g, hg, hgx⟩ := h2
    rw [decide_eq_true_eq] at hgx; subst hgx; exact hg

private theorem any_congr_of_mem_iff {α : Type} {l1 l2 : List α}
    (h : ∀ x, x ∈ l1 ↔ x ∈ l2) (p : α → Bool) : l1.any p = l2.any p := by
  cases h1 : l1.any p with
  | true =>
    obtain ⟨x, hx, hpx⟩ := List.any_eq_true.mp h1
    exact (List.any_eq_true.mpr ⟨x, (h x).mp hx, hpx⟩).symm
  | false =>
    cases h2 : l2.any p with
    | false => rfl
    | true =>
      obtain ⟨x, hx, hpx⟩ := List.any_eq_true.mp h2
      have := List.any_eq_true.mpr ⟨x, (h x).mpr hx, hpx⟩
      rw [h1] at this; cases this

private theorem hostOf_groups_congr (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 g4' : List U32) (g6 g6' : List U128)
    (h4 : ∀ x, g4.any (fun g => decide (g = x)) = g4'.any (fun g => decide (g = x)))
    (h6 : ∀ x, g6.any (fun g => decide (g = x)) = g6'.any (fun g => decide (g = x))) :
    hostOf c e4 e6 g4 g6 = hostOf c e4 e6 g4' g6' := by
  unfold hostOf RfcFormIpReading.ipHostOf
  congr 1
  · funext a
    congr 1
    exact any_congr_of_mem_iff (mem_of_any_eq h4) _
  · funext a
    congr 1
    exact any_congr_of_mem_iff (mem_of_any_eq h6) _

private theorem slice_fill_len {α : Type} (inst : core.clone.Clone α)
    (hclone : ∀ v : α, inst.clone v = ok v) (s : Slice α) (v : α) :
    ∃ s', core.slice.Slice.fill inst s v = ok s' ∧ s'.length = s.length := by
  obtain ⟨s', hs', hl, _⟩ := ok_of_spec
    (core.slice.Slice.fill.spec inst s v (by rw [hclone v, WP.spec_ok]))
  exact ⟨s', hs', hl⟩

/-- Entries that learned nothing (`NO_PMTU6`) stand for no path records. -/
private theorem pmtuPathsFrom_none : ∀ (n j : Nat),
    IpLayerPmtu.pmtuPathsFrom j (List.replicate n NO_PMTU6) = []
  | 0, _ => rfl
  | n + 1, j => by
    have ih := pmtuPathsFrom_none n (j + 1)
    simp only [List.replicate_succ, IpLayerPmtu.pmtuPathsFrom, ih, List.append_nil]
    simp [IpLayerPmtu.entryOf, NO_PMTU6]

/-- Entries that learned nothing bound nothing. -/
private theorem tableOk_none (mtu n : Nat) : IpLayerPmtu.TableOk mtu (List.replicate n NO_PMTU6) := by
  intro e he hne
  rw [(List.mem_replicate.mp he).2] at hne
  exact (hne (by simp [NO_PMTU6])).elim

private theorem build_loop0_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (hlaws : MemLaws mem) (addrs4 : Slice Cidr4) :
    ∀ (fuel : Nat) (ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (ok1 : Bool) (a4 : Usize) (acc4 : List Cidr4),
      addrs4.length - a4.val ≤ fuel →
      a4.val ≤ addrs4.length →
      (∃ s4, mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref ip.host.v4 = ok s4 ∧
        ip.host.v4_len.val ≤ s4.length ∧ s4.val.take ip.host.v4_len.val = acc4) →
      ∃ ip' ok', Ip.build_loop0 mem addrs4 ip ok1 a4 = ok (ip', ok') ∧
        ip'.reasm = ip.reasm ∧
        (ip'.host.config = ip.host.config ∧ ip'.host.link_mtu6 = ip.host.link_mtu6) ∧
        ip'.host.v6 = ip.host.v6 ∧ ip'.host.v6_len = ip.host.v6_len ∧
        ip'.host.limit = ip.host.limit ∧ ip'.host.limit4 = ip.host.limit4 ∧
        ip'.host.icmp = ip.host.icmp ∧
        ip'.host.routes4_len = ip.host.routes4_len ∧ ip'.host.routes6_len = ip.host.routes6_len ∧
        ip'.host.now = ip.host.now ∧ ip'.host.want_wake = ip.host.want_wake ∧ ip'.host.pmtu6 = ip.host.pmtu6 ∧
        ip'.host.groups4_len = ip.host.groups4_len ∧ ip'.host.groups6_len = ip.host.groups6_len ∧
        ip'.host.groups4 = ip.host.groups4 ∧ ip'.host.groups6 = ip.host.groups6 ∧
        ip'.host.acquiring4 = ip.host.acquiring4 ∧
        (ok' = true → ok1 = true ∧
          ∃ s4', mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref ip'.host.v4 = ok s4' ∧
            ip'.host.v4_len.val ≤ s4'.length ∧
            s4'.val.take ip'.host.v4_len.val = acc4 ++ addrs4.val.drop a4.val)
  | 0, ip, ok1, a4, acc4, hfuel, hle, haddr4 => by
    have heq : a4.val = addrs4.length := by omega
    have hnot : ¬ (a4 < Slice.len addrs4) := by scalar_tac
    have hdrop : addrs4.val.drop a4.val = [] := List.drop_eq_nil_iff.mpr (by rw [heq])
    refine ⟨ip, ok1, by rw [Ip.build_loop0]; simp [hnot], rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => ⟨h, ?_⟩⟩
    rw [hdrop, List.append_nil]; exact haddr4
  | fuel + 1, ip, ok1, a4, acc4, hfuel, hle, haddr4 => by
    by_cases hcond : ((a4 < Slice.len addrs4) && ok1) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨hlt_s, hok1⟩ := hcond
      have hlt : a4.val < addrs4.length := by scalar_tac
      obtain ⟨cidr, hidx, hcidr⟩ := ok_of_spec (Slice.index_usize_spec addrs4 a4 hlt)
      obtain ⟨b, h', hadd, hc, hv6, hv6l, _, _, hlim, hlim4, hicmp, _, hr4l, hr6l, hnow, hww, hpm,
        _, _, hg4l, hg6l, hg4, hg6, hacquiring, hpost⟩ := host_add4_spec mem hlaws ip.host acc4 cidr haddr4
      obtain ⟨a41, ha41, ha41v⟩ := ok_of_spec
        (Usize.add_spec (x := a4) (y := 1#usize) (by have := addrs4.property; scalar_tac))
      have ha41_v : a41.val = a4.val + 1 := by
        have h1 : (1#usize : Usize).val = 1 := rfl
        rw [ha41v, h1]
      let ok2 : Bool := if b then ok1 else false
      have hok2_ok : (if b then ok ok1 else ok false) = ok ok2 := by dsimp only [ok2]; cases b <;> rfl
      cases hb : b with
      | false =>
        have hok2_f : ok2 = false := by simp [ok2, hb]
        have hrun : Ip.build_loop0 mem addrs4 ip ok1 a4 = ok ({ ip with host := h' }, false) := by
          rw [Ip.build_loop0]
          have hct : ((a4 < Slice.len addrs4) && ok1) = true := by simp [hlt_s, hok1]
          change (if ((a4 < Slice.len addrs4) && ok1) = true then _ else _) = _
          simp only [hct, ↓reduceIte]
          rw [hidx, bind_ok, bind_pair_ok hadd]
          rw [hok2_ok, bind_ok, hok2_f, ha41, bind_ok]
          rw [Ip.build_loop0]
          change (if ((a41 < Slice.len addrs4) && false) = true then _ else _) = _
          simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact ⟨{ ip with host := h' }, false, hrun, rfl, hc, hv6, hv6l, hlim, hlim4, hicmp,
          hr4l, hr6l, hnow, hww, hpm, hg4l, hg6l, hg4, hg6, hacquiring, fun hc => Bool.noConfusion hc⟩
      | true =>
        have hok2_t : ok2 = true := by simp [ok2, hb, hok1]
        have haddr4' := hpost hb
        obtain ⟨ip', ok', hloop, hr', hc', hv6', hv6l', hlim', hlim4', hicmp', hr4l', hr6l',
          hnow', hww', hpm', hg4l', hg6l', hg4', hg6', hacquiring', hpost'⟩ :=
          build_loop0_spec mem hlaws addrs4 fuel { ip with host := h' } ok2 a41 (acc4 ++ [cidr])
            (by omega) (by omega) haddr4'
        have hrun : Ip.build_loop0 mem addrs4 ip ok1 a4 = ok (ip', ok') := by
          rw [Ip.build_loop0]
          have hct : ((a4 < Slice.len addrs4) && ok1) = true := by simp [hlt_s, hok1]
          change (if ((a4 < Slice.len addrs4) && ok1) = true then _ else _) = _
          simp only [hct, ↓reduceIte]
          rw [hidx, bind_ok, bind_pair_ok hadd]
          rw [hok2_ok, bind_ok, ha41, bind_ok, hloop]
        refine ⟨ip', ok', hrun, hr', ⟨hc'.1.trans hc.1, hc'.2.trans hc.2⟩, hv6'.trans hv6, hv6l'.trans hv6l,
          hlim'.trans hlim, hlim4'.trans hlim4, hicmp'.trans hicmp,
          hr4l'.trans hr4l, hr6l'.trans hr6l, hnow'.trans hnow, hww'.trans hww, hpm'.trans hpm,
          hg4l'.trans hg4l, hg6l'.trans hg6l, hg4'.trans hg4, hg6'.trans hg6,
          hacquiring'.trans hacquiring, fun hok' => ?_⟩
        obtain ⟨_, hfin⟩ := hpost' hok'
        refine ⟨hok1, ?_⟩
        have hdrop_eq : acc4 ++ [cidr] ++ addrs4.val.drop a41.val = acc4 ++ addrs4.val.drop a4.val := by
          rw [List.append_assoc, ha41_v, hcidr]
          have hcons : addrs4.val[a4.val]'hlt :: addrs4.val.drop (a4.val + 1) = addrs4.val.drop a4.val :=
            (List.cons_getElem_drop_succ (h := hlt))
          rw [List.singleton_append, hcons]
        rw [← hdrop_eq]; exact hfin
    · have hcf : ((a4 < Slice.len addrs4) && ok1) = false := Bool.eq_false_iff.mpr hcond
      refine ⟨ip, ok1, by
        rw [Ip.build_loop0]
        simp only [hcf, Bool.false_eq_true, ↓reduceIte], rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun hok1 => ⟨hok1, ?_⟩⟩
      have hnot : ¬ (a4 < Slice.len addrs4) := fun hlt => hcond (by simp [hlt, hok1])
      have hge : addrs4.length ≤ a4.val := by scalar_tac
      have hdrop : addrs4.val.drop a4.val = [] := List.drop_eq_nil_iff.mpr (by simpa [Slice.length] using hge)
      rw [hdrop, List.append_nil]; exact haddr4

private theorem build_loop1_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (hlaws : MemLaws mem) (addrs6 : Slice Cidr6) :
    ∀ (fuel : Nat) (ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (ok1 : Bool) (a6 : Usize) (acc6 : List Cidr6),
      addrs6.length - a6.val ≤ fuel →
      a6.val ≤ addrs6.length →
      (∃ s6, mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref ip.host.v6 = ok s6 ∧
        ip.host.v6_len.val ≤ s6.length ∧ s6.val.take ip.host.v6_len.val = acc6) →
      ∃ ip' ok', Ip.build_loop1 mem addrs6 ip ok1 a6 = ok (ip', ok') ∧
        ip'.reasm = ip.reasm ∧
        (ip'.host.config = ip.host.config ∧ ip'.host.link_mtu6 = ip.host.link_mtu6) ∧
        ip'.host.v4 = ip.host.v4 ∧ ip'.host.v4_len = ip.host.v4_len ∧
        ip'.host.limit = ip.host.limit ∧ ip'.host.limit4 = ip.host.limit4 ∧
        ip'.host.icmp = ip.host.icmp ∧
        ip'.host.routes4_len = ip.host.routes4_len ∧ ip'.host.routes6_len = ip.host.routes6_len ∧
        ip'.host.now = ip.host.now ∧ ip'.host.want_wake = ip.host.want_wake ∧ ip'.host.pmtu6 = ip.host.pmtu6 ∧
        ip'.host.groups4_len = ip.host.groups4_len ∧ ip'.host.groups6_len = ip.host.groups6_len ∧
        ip'.host.groups4 = ip.host.groups4 ∧ ip'.host.groups6 = ip.host.groups6 ∧
        ip'.host.acquiring4 = ip.host.acquiring4 ∧
        (ok' = true → ok1 = true ∧
          ∃ s6', mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref ip'.host.v6 = ok s6' ∧
            ip'.host.v6_len.val ≤ s6'.length ∧
            s6'.val.take ip'.host.v6_len.val = acc6 ++ addrs6.val.drop a6.val)
  | 0, ip, ok1, a6, acc6, hfuel, hle, haddr6 => by
    have heq : a6.val = addrs6.length := by omega
    have hnot : ¬ (a6 < Slice.len addrs6) := by scalar_tac
    have hdrop : addrs6.val.drop a6.val = [] := List.drop_eq_nil_iff.mpr (by rw [heq])
    refine ⟨ip, ok1, by rw [Ip.build_loop1]; simp [hnot], rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => ⟨h, ?_⟩⟩
    rw [hdrop, List.append_nil]; exact haddr6
  | fuel + 1, ip, ok1, a6, acc6, hfuel, hle, haddr6 => by
    by_cases hcond : ((a6 < Slice.len addrs6) && ok1) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨hlt_s, hok1⟩ := hcond
      have hlt : a6.val < addrs6.length := by scalar_tac
      obtain ⟨cidr, hidx, hcidr⟩ := ok_of_spec (Slice.index_usize_spec addrs6 a6 hlt)
      obtain ⟨b, h', hadd, hc, hv4, hv4l, _, _, hlim, hlim4, hicmp, _, hr4l, hr6l, hnow, hww, hpm,
        _, _, hg4l, hg6l, hg4, hg6, hacquiring, hpost⟩ := host_add6_spec mem hlaws ip.host acc6 cidr haddr6
      obtain ⟨a61, ha61, ha61v⟩ := ok_of_spec
        (Usize.add_spec (x := a6) (y := 1#usize) (by have := addrs6.property; scalar_tac))
      have ha61_v : a61.val = a6.val + 1 := by
        have h1 : (1#usize : Usize).val = 1 := rfl
        rw [ha61v, h1]
      let ok2 : Bool := if b then ok1 else false
      have hok2_ok : (if b then ok ok1 else ok false) = ok ok2 := by dsimp only [ok2]; cases b <;> rfl
      cases hb : b with
      | false =>
        have hok2_f : ok2 = false := by simp [ok2, hb]
        have hrun : Ip.build_loop1 mem addrs6 ip ok1 a6 = ok ({ ip with host := h' }, false) := by
          rw [Ip.build_loop1]
          have hct : ((a6 < Slice.len addrs6) && ok1) = true := by simp [hlt_s, hok1]
          change (if ((a6 < Slice.len addrs6) && ok1) = true then _ else _) = _
          simp only [hct, ↓reduceIte]
          rw [hidx, bind_ok, bind_pair_ok hadd]
          rw [hok2_ok, bind_ok, hok2_f, ha61, bind_ok]
          rw [Ip.build_loop1]
          change (if ((a61 < Slice.len addrs6) && false) = true then _ else _) = _
          simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact ⟨{ ip with host := h' }, false, hrun, rfl, hc, hv4, hv4l, hlim, hlim4, hicmp,
          hr4l, hr6l, hnow, hww, hpm, hg4l, hg6l, hg4, hg6, hacquiring, fun hc => Bool.noConfusion hc⟩
      | true =>
        have hok2_t : ok2 = true := by simp [ok2, hb, hok1]
        have haddr6' := hpost hb
        obtain ⟨ip', ok', hloop, hr', hc', hv4', hv4l', hlim', hlim4', hicmp', hr4l', hr6l',
          hnow', hww', hpm', hg4l', hg6l', hg4', hg6', hacquiring', hpost'⟩ :=
          build_loop1_spec mem hlaws addrs6 fuel { ip with host := h' } ok2 a61 (acc6 ++ [cidr])
            (by omega) (by omega) haddr6'
        have hrun : Ip.build_loop1 mem addrs6 ip ok1 a6 = ok (ip', ok') := by
          rw [Ip.build_loop1]
          have hct : ((a6 < Slice.len addrs6) && ok1) = true := by simp [hlt_s, hok1]
          change (if ((a6 < Slice.len addrs6) && ok1) = true then _ else _) = _
          simp only [hct, ↓reduceIte]
          rw [hidx, bind_ok, bind_pair_ok hadd]
          rw [hok2_ok, bind_ok, ha61, bind_ok, hloop]
        refine ⟨ip', ok', hrun, hr', ⟨hc'.1.trans hc.1, hc'.2.trans hc.2⟩, hv4'.trans hv4, hv4l'.trans hv4l,
          hlim'.trans hlim, hlim4'.trans hlim4, hicmp'.trans hicmp,
          hr4l'.trans hr4l, hr6l'.trans hr6l, hnow'.trans hnow, hww'.trans hww, hpm'.trans hpm,
          hg4l'.trans hg4l, hg6l'.trans hg6l, hg4'.trans hg4, hg6'.trans hg6,
          hacquiring'.trans hacquiring, fun hok' => ?_⟩
        obtain ⟨_, hfin⟩ := hpost' hok'
        refine ⟨hok1, ?_⟩
        have hdrop_eq : acc6 ++ [cidr] ++ addrs6.val.drop a61.val = acc6 ++ addrs6.val.drop a6.val := by
          rw [List.append_assoc, ha61_v, hcidr]
          have hcons : addrs6.val[a6.val]'hlt :: addrs6.val.drop (a6.val + 1) = addrs6.val.drop a6.val :=
            (List.cons_getElem_drop_succ (h := hlt))
          rw [List.singleton_append, hcons]
        rw [← hdrop_eq]; exact hfin
    · have hcf : ((a6 < Slice.len addrs6) && ok1) = false := Bool.eq_false_iff.mpr hcond
      refine ⟨ip, ok1, by
        rw [Ip.build_loop1]
        simp only [hcf, Bool.false_eq_true, ↓reduceIte], rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun hok1 => ⟨hok1, ?_⟩⟩
      have hnot : ¬ (a6 < Slice.len addrs6) := fun hlt => hcond (by simp [hlt, hok1])
      have hge : addrs6.length ≤ a6.val := by scalar_tac
      have hdrop : addrs6.val.drop a6.val = [] := List.drop_eq_nil_iff.mpr (by simpa [Slice.length] using hge)
      rw [hdrop, List.append_nil]; exact haddr6

/-- `Ip::build`'s group loop over the arena `s`: each call is `Host.join_group4`, so only
`groups4_len` and `groups4` change, the count stays within `multicast_groups.1`, and on
success every configured group is reportable and the joined groups are `acc ++` the rest. -/
private theorem build_loop2_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (groups4 : Slice U32)
    (law : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_Groups4SliceU32Inst
      mem.coreconvertAsMutSelf_Groups4SliceU32Inst) :
    ∀ (fuel : Nat) (ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (ok1 : Bool) (gi : Usize)
      (acc : List U32) (s : Slice U32),
      groups4.length - gi.val ≤ fuel →
      gi.val ≤ groups4.length →
      mem.coreconvertAsRefSelf_Groups4SliceU32Inst.as_ref ip.host.groups4 = ok s →
      ip.host.multicast_groups.1.val ≤ s.length →
      ip.host.groups4_len.val ≤ ip.host.multicast_groups.1.val →
      (∀ x, (s.val.take ip.host.groups4_len.val).any (fun g => decide (g = x)) =
        acc.any (fun g => decide (g = x))) →
      ∃ ip' ok', Ip.build_loop2 mem groups4 ip ok1 gi = ok (ip', ok') ∧
        ip' = { ip with host := { ip.host with groups4_len := ip'.host.groups4_len, groups4 := ip'.host.groups4 } } ∧
        ip'.host.groups4_len.val ≤ ip.host.multicast_groups.1.val ∧
        ∃ s', mem.coreconvertAsRefSelf_Groups4SliceU32Inst.as_ref ip'.host.groups4 = ok s' ∧
          s'.length = s.length ∧
          (ok' = true → ok1 = true ∧
            (∀ g ∈ groups4.val.drop gi.val, g.val / 2 ^ 28 = 14 ∧ g ≠ 0xe0000001#u32) ∧
            ∀ x, (s'.val.take ip'.host.groups4_len.val).any (fun g => decide (g = x)) =
              (acc ++ groups4.val.drop gi.val).any (fun g => decide (g = x)))
  | 0, ip, ok1, gi, acc, s, hfuel, hle, hs, hcap, hgle, hmem => by
    have heq : gi.val = groups4.length := by omega
    have hnot : ¬ (gi < Slice.len groups4) := by scalar_tac
    have hdrop : groups4.val.drop gi.val = [] := List.drop_eq_nil_iff.mpr (by rw [heq])
    have hcf : ((gi < Slice.len groups4) && ok1) = false := by simp [hnot]
    refine ⟨ip, ok1, by rw [Ip.build_loop2]; simp only [hcf, Bool.false_eq_true, ↓reduceIte], rfl, hgle, s, hs, rfl,
      fun h => ⟨h, ?_, ?_⟩⟩
    · rw [hdrop]; intro _ hm; cases hm
    · rw [hdrop, List.append_nil]; exact hmem
  | fuel + 1, ip, ok1, gi, acc, s, hfuel, hle, hs, hcap, hgle, hmem => by
    by_cases hcond : ((gi < Slice.len groups4) && ok1) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨hlt_s, hok1⟩ := hcond
      have hlt : gi.val < groups4.length := by scalar_tac
      obtain ⟨grp, hidx, hgrp⟩ := ok_of_spec (Slice.index_usize_spec groups4 gi hlt)
      obtain ⟨gi1, hgi1, hgi1v⟩ := ok_of_spec
        (Usize.add_spec (x := gi) (y := 1#usize) (by have := groups4.property; scalar_tac))
      obtain ⟨b, h', hjoin, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        hgle', _, hframe, s1, hs1, hs1l, hpost⟩ :=
        host_join_group4_spec mem ip.host acc grp law hs hcap hgle hmem
      have hmg : h'.multicast_groups = ip.host.multicast_groups := by rw [hframe]
      have hgi1_v : gi1.val = gi.val + 1 := by
        have h1 : (1#usize : Usize).val = 1 := rfl
        rw [hgi1v, h1]
      let ok2 : Bool := if b then ok1 else false
      have hok2_ok : (if b then ok ok1 else ok false) = ok ok2 := by dsimp only [ok2]; cases b <;> rfl
      cases hb : b with
      | false =>
        have hok2_f : ok2 = false := by simp [ok2, hb]
        have hrun : Ip.build_loop2 mem groups4 ip ok1 gi = ok ({ ip with host := h' }, false) := by
          rw [Ip.build_loop2]
          have hct : ((gi < Slice.len groups4) && ok1) = true := by simp [hlt_s, hok1]
          change (if ((gi < Slice.len groups4) && ok1) = true then _ else _) = _
          simp only [hct, ↓reduceIte]
          rw [hidx, bind_ok, bind_pair_ok hjoin]
          rw [hok2_ok, bind_ok, hok2_f, hgi1, bind_ok]
          rw [Ip.build_loop2]
          change (if ((gi1 < Slice.len groups4) && false) = true then _ else _) = _
          simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        refine ⟨{ ip with host := h' }, false, hrun, ?_, hgle', s1, hs1, hs1l, fun hc => Bool.noConfusion hc⟩
        show { ip with host := h' } = { ip with host := { ip.host with groups4_len := h'.groups4_len, groups4 := h'.groups4 } }
        conv_lhs => rw [hframe]
      | true =>
        obtain ⟨hgd, hgne, hmem'⟩ := hpost hb
        obtain ⟨ip', ok', hloop, hip', hgle'', s2, hs2, hs2l, hpost'⟩ :=
          build_loop2_spec mem groups4 law fuel { ip with host := h' } ok2 gi1 (acc ++ [grp]) s1
            (by omega) (by omega) hs1 (by show h'.multicast_groups.1.val ≤ _; rw [hmg, hs1l]; exact hcap)
            (by show h'.groups4_len.val ≤ h'.multicast_groups.1.val; rw [hmg]; exact hgle') hmem'
        have hrun : Ip.build_loop2 mem groups4 ip ok1 gi = ok (ip', ok') := by
          rw [Ip.build_loop2]
          have hct : ((gi < Slice.len groups4) && ok1) = true := by simp [hlt_s, hok1]
          change (if ((gi < Slice.len groups4) && ok1) = true then _ else _) = _
          simp only [hct, ↓reduceIte]
          rw [hidx, bind_ok, bind_pair_ok hjoin]
          rw [hok2_ok, bind_ok, hgi1, bind_ok, hloop]
        refine ⟨ip', ok', hrun, ?_, ?_, s2, hs2, hs2l.trans hs1l, fun hok' => ?_⟩
        · refine hip'.trans ?_
          show { ip with host := { h' with groups4_len := ip'.host.groups4_len, groups4 := ip'.host.groups4 } } = _
          rw [hframe]
        · have := hgle''
          rw [show ({ ip with host := h' } : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe).host.multicast_groups =
            ip.host.multicast_groups from hmg] at this
          exact this
        obtain ⟨_, hrest_ok, hfin⟩ := hpost' hok'
        have hcons : grp :: groups4.val.drop gi1.val = groups4.val.drop gi.val := by
          rw [hgi1_v, hgrp]; exact List.cons_getElem_drop_succ (h := hlt)
        refine ⟨hok1, fun g hg => ?_, fun x => ?_⟩
        · rw [← hcons, List.mem_cons] at hg
          rcases hg with rfl | htl
          · exact ⟨hgd, hgne⟩
          · exact hrest_ok g htl
        · rw [hfin x, List.append_assoc, List.singleton_append, hcons]
    · have hcf : ((gi < Slice.len groups4) && ok1) = false := Bool.eq_false_iff.mpr hcond
      refine ⟨ip, ok1, by
        rw [Ip.build_loop2]
        simp only [hcf, Bool.false_eq_true, ↓reduceIte], rfl, hgle, s, hs, rfl, fun hok1 => ⟨hok1, ?_, ?_⟩⟩
      · have hnot : ¬ (gi < Slice.len groups4) := fun hlt => hcond (by simp [hlt, hok1])
        have hge : groups4.length ≤ gi.val := by scalar_tac
        have hdrop : groups4.val.drop gi.val = [] := List.drop_eq_nil_iff.mpr (by simpa [Slice.length] using hge)
        rw [hdrop]; intro _ hm; cases hm
      · have hnot : ¬ (gi < Slice.len groups4) := fun hlt => hcond (by simp [hlt, hok1])
        have hge : groups4.length ≤ gi.val := by scalar_tac
        have hdrop : groups4.val.drop gi.val = [] := List.drop_eq_nil_iff.mpr (by simpa [Slice.length] using hge)
        rw [hdrop, List.append_nil]; exact hmem

/-- `Ip::build`'s group loop over the arena `s`: each call is `Host.join_group6`, so only
`groups6_len` and `groups6` change, the count stays within `multicast_groups.2`, and on
success every configured group is reportable and the joined groups are `acc ++` the rest. -/
private theorem build_loop3_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (groups6 : Slice U128)
    (law : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_Groups6SliceU128Inst
      mem.coreconvertAsMutSelf_Groups6SliceU128Inst) :
    ∀ (fuel : Nat) (ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (ok1 : Bool) (gi : Usize)
      (acc : List U128) (s : Slice U128),
      groups6.length - gi.val ≤ fuel →
      gi.val ≤ groups6.length →
      mem.coreconvertAsRefSelf_Groups6SliceU128Inst.as_ref ip.host.groups6 = ok s →
      ip.host.multicast_groups.2.val ≤ s.length →
      ip.host.groups6_len.val ≤ ip.host.multicast_groups.2.val →
      (∀ x, (s.val.take ip.host.groups6_len.val).any (fun g => decide (g = x)) =
        acc.any (fun g => decide (g = x))) →
      ∃ ip' ok', Ip.build_loop3 mem groups6 ip ok1 gi = ok (ip', ok') ∧
        ip' = { ip with host := { ip.host with groups6_len := ip'.host.groups6_len, groups6 := ip'.host.groups6 } } ∧
        ip'.host.groups6_len.val ≤ ip.host.multicast_groups.2.val ∧
        ∃ s', mem.coreconvertAsRefSelf_Groups6SliceU128Inst.as_ref ip'.host.groups6 = ok s' ∧
          s'.length = s.length ∧
          (ok' = true → ok1 = true ∧
            (∀ g ∈ groups6.val.drop gi.val, g.val / 2 ^ 120 = 255 ∧ 2 ≤ (g.val / 2 ^ 112) % 16 ∧ g ≠ mld.ALL_NODES) ∧
            ∀ x, (s'.val.take ip'.host.groups6_len.val).any (fun g => decide (g = x)) =
              (acc ++ groups6.val.drop gi.val).any (fun g => decide (g = x)))
  | 0, ip, ok1, gi, acc, s, hfuel, hle, hs, hcap, hgle, hmem => by
    have heq : gi.val = groups6.length := by omega
    have hnot : ¬ (gi < Slice.len groups6) := by scalar_tac
    have hdrop : groups6.val.drop gi.val = [] := List.drop_eq_nil_iff.mpr (by rw [heq])
    have hcf : ((gi < Slice.len groups6) && ok1) = false := by simp [hnot]
    refine ⟨ip, ok1, by rw [Ip.build_loop3]; simp only [hcf, Bool.false_eq_true, ↓reduceIte], rfl, hgle, s, hs, rfl,
      fun h => ⟨h, ?_, ?_⟩⟩
    · rw [hdrop]; intro _ hm; cases hm
    · rw [hdrop, List.append_nil]; exact hmem
  | fuel + 1, ip, ok1, gi, acc, s, hfuel, hle, hs, hcap, hgle, hmem => by
    by_cases hcond : ((gi < Slice.len groups6) && ok1) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨hlt_s, hok1⟩ := hcond
      have hlt : gi.val < groups6.length := by scalar_tac
      obtain ⟨grp, hidx, hgrp⟩ := ok_of_spec (Slice.index_usize_spec groups6 gi hlt)
      obtain ⟨gi1, hgi1, hgi1v⟩ := ok_of_spec
        (Usize.add_spec (x := gi) (y := 1#usize) (by have := groups6.property; scalar_tac))
      obtain ⟨b, h', hjoin, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        hgle', _, hframe, s1, hs1, hs1l, hpost⟩ :=
        host_join_group6_spec mem ip.host acc grp law hs hcap hgle hmem
      have hmg : h'.multicast_groups = ip.host.multicast_groups := by rw [hframe]
      have hgi1_v : gi1.val = gi.val + 1 := by
        have h1 : (1#usize : Usize).val = 1 := rfl
        rw [hgi1v, h1]
      let ok2 : Bool := if b then ok1 else false
      have hok2_ok : (if b then ok ok1 else ok false) = ok ok2 := by dsimp only [ok2]; cases b <;> rfl
      cases hb : b with
      | false =>
        have hok2_f : ok2 = false := by simp [ok2, hb]
        have hrun : Ip.build_loop3 mem groups6 ip ok1 gi = ok ({ ip with host := h' }, false) := by
          rw [Ip.build_loop3]
          have hct : ((gi < Slice.len groups6) && ok1) = true := by simp [hlt_s, hok1]
          change (if ((gi < Slice.len groups6) && ok1) = true then _ else _) = _
          simp only [hct, ↓reduceIte]
          rw [hidx, bind_ok, bind_pair_ok hjoin]
          rw [hok2_ok, bind_ok, hok2_f, hgi1, bind_ok]
          rw [Ip.build_loop3]
          change (if ((gi1 < Slice.len groups6) && false) = true then _ else _) = _
          simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        refine ⟨{ ip with host := h' }, false, hrun, ?_, hgle', s1, hs1, hs1l, fun hc => Bool.noConfusion hc⟩
        show { ip with host := h' } = { ip with host := { ip.host with groups6_len := h'.groups6_len, groups6 := h'.groups6 } }
        conv_lhs => rw [hframe]
      | true =>
        obtain ⟨hgd, hgne, hgall, hmem'⟩ := hpost hb
        obtain ⟨ip', ok', hloop, hip', hgle'', s2, hs2, hs2l, hpost'⟩ :=
          build_loop3_spec mem groups6 law fuel { ip with host := h' } ok2 gi1 (acc ++ [grp]) s1
            (by omega) (by omega) hs1 (by show h'.multicast_groups.2.val ≤ _; rw [hmg, hs1l]; exact hcap)
            (by show h'.groups6_len.val ≤ h'.multicast_groups.2.val; rw [hmg]; exact hgle') hmem'
        have hrun : Ip.build_loop3 mem groups6 ip ok1 gi = ok (ip', ok') := by
          rw [Ip.build_loop3]
          have hct : ((gi < Slice.len groups6) && ok1) = true := by simp [hlt_s, hok1]
          change (if ((gi < Slice.len groups6) && ok1) = true then _ else _) = _
          simp only [hct, ↓reduceIte]
          rw [hidx, bind_ok, bind_pair_ok hjoin]
          rw [hok2_ok, bind_ok, hgi1, bind_ok, hloop]
        refine ⟨ip', ok', hrun, ?_, ?_, s2, hs2, hs2l.trans hs1l, fun hok' => ?_⟩
        · refine hip'.trans ?_
          show { ip with host := { h' with groups6_len := ip'.host.groups6_len, groups6 := ip'.host.groups6 } } = _
          rw [hframe]
        · have := hgle''
          rw [show ({ ip with host := h' } : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe).host.multicast_groups =
            ip.host.multicast_groups from hmg] at this
          exact this
        obtain ⟨_, hrest_ok, hfin⟩ := hpost' hok'
        have hcons : grp :: groups6.val.drop gi1.val = groups6.val.drop gi.val := by
          rw [hgi1_v, hgrp]; exact List.cons_getElem_drop_succ (h := hlt)
        refine ⟨hok1, fun g hg => ?_, fun x => ?_⟩
        · rw [← hcons, List.mem_cons] at hg
          rcases hg with rfl | htl
          · exact ⟨hgd, hgne, hgall⟩
          · exact hrest_ok g htl
        · rw [hfin x, List.append_assoc, List.singleton_append, hcons]
    · have hcf : ((gi < Slice.len groups6) && ok1) = false := Bool.eq_false_iff.mpr hcond
      refine ⟨ip, ok1, by
        rw [Ip.build_loop3]
        simp only [hcf, Bool.false_eq_true, ↓reduceIte], rfl, hgle, s, hs, rfl, fun hok1 => ⟨hok1, ?_, ?_⟩⟩
      · have hnot : ¬ (gi < Slice.len groups6) := fun hlt => hcond (by simp [hlt, hok1])
        have hge : groups6.length ≤ gi.val := by scalar_tac
        have hdrop : groups6.val.drop gi.val = [] := List.drop_eq_nil_iff.mpr (by simpa [Slice.length] using hge)
        rw [hdrop]; intro _ hm; cases hm
      · have hnot : ¬ (gi < Slice.len groups6) := fun hlt => hcond (by simp [hlt, hok1])
        have hge : groups6.length ≤ gi.val := by scalar_tac
        have hdrop : groups6.val.drop gi.val = [] := List.drop_eq_nil_iff.mpr (by simpa [Slice.length] using hge)
        rw [hdrop, List.append_nil]; exact hmem

/-- Full initialization specification of `Ip.build` over arbitrary valid configurations. -/
theorem ip_build_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (hlaws : MemLaws mem)
    (config : Config) (limits : memory.Limits)
    (arenas : memory.Arenas M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (addrs4 : Slice Cidr4) (addrs6 : Slice Cidr6)
    (groups4 : Slice U32) (groups6 : Slice U128)
    (s₀ : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (start : Ip.build mem config limits arenas addrs4 addrs6 groups4 groups6 = ok (some s₀)) :
    ∃ (g4' : List U32) (g6' : List U128),
      hostOf config addrs4.val addrs6.val g4' g6' =
        RfcFormIpReading.ipHostOf config.gateway4 config.gateway6 config.hop_limit config.mtu
          config.reassembly_timeout_ms
          (addrs4.val.map fun e => (e.address, e.«prefix»))
          (addrs6.val.map fun e => (e.address, e.«prefix»))
          groups4.val groups6.val ∧
      IpInv mem config addrs4.val addrs6.val g4' g6' s₀
        (initialWholeState s₀.reasm.count.val s₀.host.icmp.count.val) ∧
      ReasmV6Inv (hostOf config addrs4.val addrs6.val g4' g6') [] ∧
      s₀.host.now = 0#u64 ∧
      s₀.host.want_wake = core.num.U64.MAX ∧
      0 < s₀.host.icmp.count.val ∧
      0 < s₀.reasm.count.val ∧
      s₀.reasm.holding = s₀.reasm.count ∧
      config.reassembly_timeout_ms.val ≤ U64.max / 2 := by
  unfold Ip.build at start
  obtain ⟨half64, hhalf64, hhalf64v⟩ := ok_of_spec
    (U64.div_spec (x := core.num.U64.MAX) (y := 2#u64) (by decide))
  have hmax64 : core.num.U64.MAX.val = U64.max := by simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
  rw [hhalf64, bind_ok] at start
  by_cases h1 : (((config.hop_limit = 0#u8) || (config.reassembly_timeout_ms = 0#u64)) ||
      (config.reassembly_timeout_ms > half64)) = true
  · simp only [h1, ↓reduceIte] at start; rw [Result.ok.injEq] at start; cases start
  have h1f : (((config.hop_limit = 0#u8) || (config.reassembly_timeout_ms = 0#u64)) ||
      (config.reassembly_timeout_ms > half64)) = false := Bool.eq_false_iff.mpr h1
  simp only [h1f, Bool.false_eq_true, ↓reduceIte] at start
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h1f
  have hhop_pos : 0 < config.hop_limit.val := by
    have : config.hop_limit.val ≠ 0 := fun e => h1f.1.1 (UScalar.eq_of_val_eq (by rw [e]; rfl))
    omega
  have hto_pos : 0 < config.reassembly_timeout_ms.val := by
    have : config.reassembly_timeout_ms.val ≠ 0 := fun e => h1f.1.2 (UScalar.eq_of_val_eq (by rw [e]; rfl))
    omega
  have hto_half : config.reassembly_timeout_ms.val ≤ U64.max / 2 := by
    have : config.reassembly_timeout_ms.val ≤ half64.val := by scalar_tac
    have h2v : (2#u64 : U64).val = 2 := rfl
    rw [hhalf64v, hmax64, h2v] at this; exact this
  -- Slice.is_empty addrs6
  have his_empty : core.slice.Slice.is_empty addrs6 = ok addrs6.val.isEmpty := by
    unfold core.slice.Slice.is_empty
    simp only [Slice.len, Slice.length, Result.ok.injEq]
    have haux : ∀ l : List Cidr6, decide (l.length = 0) = l.isEmpty := fun l => by cases l <;> rfl
    exact haux addrs6.val
  rw [his_empty, bind_ok] at start
  let min_mtu : Usize := if addrs6.val.isEmpty then 576#usize else v6.MTU_MIN
  have hmin_mtu_ok : (if addrs6.val.isEmpty = true then ok 576#usize else ok v6.MTU_MIN) = ok min_mtu := by
    dsimp only [min_mtu]; split_ifs <;> rfl
  rw [hmin_mtu_ok, bind_ok] at start
  by_cases h2 : ((config.mtu < min_mtu) || (config.mtu > LENGTH_MAX)) = true
  · simp only [h2, ↓reduceIte] at start; rw [Result.ok.injEq] at start; cases start
  have h2f : ((config.mtu < min_mtu) || (config.mtu > LENGTH_MAX)) = false := Bool.eq_false_iff.mpr h2
  simp only [h2f, Bool.false_eq_true, ↓reduceIte] at start
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h2f
  have hv6mtu : v6.MTU_MIN = 1280#usize := by unfold v6.MTU_MIN; rfl
  have hlmax : LENGTH_MAX = 65535#usize := by unfold LENGTH_MAX; rfl
  have hmtu_lo : (if addrs6.val = [] then 576 else 1280) ≤ config.mtu.val := by
    have hge : min_mtu.val ≤ config.mtu.val := by scalar_tac
    by_cases he : addrs6.val = []
    · simp only [he, ↓reduceIte]; simp only [min_mtu, he, List.isEmpty_nil, ↓reduceIte] at hge; exact hge
    · simp only [he, ↓reduceIte]
      have hne : addrs6.val.isEmpty = false := List.isEmpty_eq_false_iff.mpr he
      simp only [min_mtu, hne, Bool.false_eq_true, ↓reduceIte, hv6mtu] at hge; exact hge
  have hmtu_576 : 576 ≤ config.mtu.val := by split_ifs at hmtu_lo <;> omega
  have hmtu_hi : config.mtu.val ≤ 65535 := by
    have : config.mtu.val ≤ LENGTH_MAX.val := by scalar_tac
    rw [hlmax] at this; exact this
  -- messages limits
  obtain ⟨halfU, hhalfU, hhalfUv⟩ := ok_of_spec
    (Usize.div_spec (x := core.num.Usize.MAX) (y := 2#usize) (by decide))
  have hmaxU : core.num.Usize.MAX.val = Usize.max := by
    unfold core.num.Usize.MAX; simp only [UScalar.ofNatCore_val_eq]
  rw [hhalfU, bind_ok] at start
  by_cases h3 : ((limits.messages = 0#usize) || (limits.messages > halfU)) = true
  · simp only [h3, ↓reduceIte] at start; rw [Result.ok.injEq] at start; cases start
  have h3f : ((limits.messages = 0#usize) || (limits.messages > halfU)) = false := Bool.eq_false_iff.mpr h3
  simp only [h3f, Bool.false_eq_true, ↓reduceIte] at start
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h3f
  have hmsg_pos : 0 < limits.messages.val := by
    have : limits.messages.val ≠ 0 := fun e => h3f.1 (UScalar.eq_of_val_eq (by rw [e]; rfl))
    omega
  have hmsg_half : limits.messages.val + limits.messages.val ≤ Usize.max := by
    have : limits.messages.val ≤ halfU.val := by scalar_tac
    have h2u : (2#usize : Usize).val = 2 := rfl
    rw [hhalfUv, hmaxU, h2u] at this; omega
  -- message_bytes limits
  by_cases h4 : ((limits.message_bytes < config.mtu) || (limits.message_bytes > LENGTH_MAX)) = true
  · simp only [h4, ↓reduceIte] at start; rw [Result.ok.injEq] at start; cases start
  have h4f : ((limits.message_bytes < config.mtu) || (limits.message_bytes > LENGTH_MAX)) = false :=
    Bool.eq_false_iff.mpr h4
  simp only [h4f, Bool.false_eq_true, ↓reduceIte] at start
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h4f
  have hmb_lo : config.mtu.val ≤ limits.message_bytes.val := by scalar_tac
  have hmb_hi : limits.message_bytes.val ≤ 65535 := by
    have : limits.message_bytes.val ≤ LENGTH_MAX.val := by scalar_tac
    rw [hlmax] at this; exact this
  -- room to reassemble a datagram of `EMTU_R` octets, and at least one slot (RFC 1122 3.3.2)
  have hmtu576 : (576#usize : Usize).val = 576 := rfl
  obtain ⟨emtu, hemtu, hemtu_v⟩ : ∃ emtu : Usize,
      (if config.mtu > 576#usize then ok config.mtu else ok 576#usize) = ok emtu ∧
      emtu.val = max config.mtu.val 576 := by
    by_cases hgt : config.mtu > 576#usize
    · have : 576 < config.mtu.val := by scalar_tac
      exact ⟨config.mtu, by simp only [hgt, ↓reduceIte], by omega⟩
    · have : config.mtu.val ≤ 576 := by scalar_tac
      exact ⟨576#usize, by simp only [hgt, ↓reduceIte], by rw [hmtu576]; omega⟩
  rw [hemtu, bind_ok] at start
  obtain ⟨lay0, hlay0, start⟩ := bind_eq_ok_elim start
  obtain ⟨i2, hi2, start⟩ := bind_eq_ok_elim start
  by_cases h5 : ((limits.slots = 0#usize) || (i2 < emtu)) = true
  · simp only [h5, ↓reduceIte] at start; rw [Result.ok.injEq] at start; cases start
  have h5f : ((limits.slots = 0#usize) || (i2 < emtu)) = false := Bool.eq_false_iff.mpr h5
  simp only [h5f, Bool.false_eq_true, ↓reduceIte] at start
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h5f
  have hslots_pos : 0 < limits.slots.val := by
    have : limits.slots.val ≠ 0 := fun e => h5f.1 (UScalar.eq_of_val_eq (by rw [e]; rfl))
    omega
  have hi2_val : i2.val = lay0.data_max.val + 20 := by
    have hh20 : v4.HEADER = 20#usize := by unfold v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl
    have hh : v4.HEADER.val = 20 := by rw [hh20]; rfl
    rw [usize_add_ok_val hi2, hh]
  have hroom : max config.mtu.val 576 ≤ lay0.data_max.val + 20 := by
    have : emtu.val ≤ i2.val := by scalar_tac
    rw [hemtu_v, hi2_val] at this; exact this
  -- any_ip = false
  cases hany : config.any_ip with
  | true => simp only [hany, ↓reduceIte] at start; rw [Result.ok.injEq] at start; cases start
  | false =>
  simp only [hany, Bool.false_eq_true, ↓reduceIte] at start
  -- addrs_valid
  obtain ⟨b1, hb1_ok, hb1_spec⟩ := ok_of_spec (addrs_valid_spec mem addrs4 addrs6)
  rw [hb1_ok, bind_ok] at start
  cases b1 with
  | false => simp only [Bool.false_eq_true, ↓reduceIte] at start; rw [Result.ok.injEq] at start; cases start
  | true =>
  simp only [↓reduceIte] at start
  obtain ⟨hv4_ok, hv6_ok⟩ := hb1_spec rfl
  -- Unpack `Ip.new`
  obtain ⟨opt_ip, hnew, start⟩ := bind_eq_ok_elim start
  cases opt_ip with
  | none => rw [Result.ok.injEq] at start; cases start
  | some ip0 =>
  -- Extract layout, fit, owed, host, reasm from `Ip.new = ok (some ip0)`
  unfold Ip.new at hnew
  obtain ⟨need, hlay, hnew⟩ := bind_eq_ok_elim hnew
  have hlay_eq : need = lay0 := by
    have := hlay0.symm.trans hlay
    rw [Result.ok.injEq] at this
    exact this.symm
  subst hlay_eq
  obtain ⟨bfit, hfit, hnew⟩ := bind_eq_ok_elim hnew
  cases bfit with
  | false => simp only [Bool.false_eq_true, ↓reduceIte] at hnew; rw [Result.ok.injEq] at hnew; cases hnew
  | true =>
  simp only [↓reduceIte] at hnew
  -- Unpack `memory.layout`
  have hlay_facts : need.slots = limits.slots ∧
      need.data_max.val ≤ 65472 ∧ need.data_max.val % 8 = 0 ∧
      need.reassembly_bytes.val = limits.slots.val * slotBytesNat need.data_max.val ∧
      need.messages = limits.messages ∧ need.message_bytes = limits.message_bytes ∧
      need.messages_bytes.val = limits.messages.val * limits.message_bytes.val := by
    unfold memory.layout at hlay
    have hdmax : reasm.DATA_MAX = 65472#usize := by unfold reasm.DATA_MAX; rfl
    let capped : Usize := if limits.data_max > reasm.DATA_MAX then reasm.DATA_MAX else limits.data_max
    have hcap_ok : (if limits.data_max > reasm.DATA_MAX then ok reasm.DATA_MAX else ok limits.data_max) = ok capped := by
      dsimp only [capped]; split_ifs <;> rfl
    have hcap_le : capped.val ≤ 65472 := by
      dsimp only [capped]; split_ifs with hgt
      · rw [hdmax]; decide
      · have : limits.data_max.val ≤ reasm.DATA_MAX.val := by scalar_tac
        rw [hdmax] at this; exact this
    rw [hcap_ok, bind_ok] at hlay
    obtain ⟨q8, hq8, hq8v⟩ := ok_of_spec (Usize.div_spec (x := capped) (y := 8#usize) (by decide))
    rw [hq8, bind_ok] at hlay
    obtain ⟨dm, hdm, hdmv⟩ := ok_of_spec (Usize.mul_spec (x := q8) (y := 8#usize) (by scalar_tac))
    rw [hdm, bind_ok] at hlay
    have h8u : (8#usize : Usize).val = 8 := rfl
    have hdm_le : dm.val ≤ 65472 := by rw [hdmv, hq8v, h8u]; omega
    have hdm_mod : dm.val % 8 = 0 := by rw [hdmv, h8u]; omega
    obtain ⟨sb, hsb, hsbv⟩ := slot_bytes_spec dm hdm_le
    rw [hsb, bind_ok] at hlay
    obtain ⟨rb, hmul1, hlay⟩ := bind_eq_ok_elim hlay
    have hrbv : rb.val = limits.slots.val * slotBytesNat dm.val := by
      rw [usize_mul_ok_val hmul1, hsbv]
    obtain ⟨mb, hmul2, hlay⟩ := bind_eq_ok_elim hlay
    rw [Result.ok.injEq] at hlay
    subst hlay
    have hmbv : mb.val = limits.messages.val * limits.message_bytes.val := usize_mul_ok_val hmul2
    exact ⟨rfl, hdm_le, hdm_mod, hrbv, rfl, rfl, hmbv⟩
  obtain ⟨hneed_sl, hneed_dm_le, hneed_dm_mod, hneed_rb, hneed_msg, hneed_mbytes, hneed_mb⟩ := hlay_facts
  -- Unpack `memory.Arenas.fit = ok true`
  obtain ⟨sa4, hsa4⟩ := hlaws.ref4 arenas.addresses4
  obtain ⟨sa6, hsa6⟩ := hlaws.ref6 arenas.addresses6
  obtain ⟨sr4, backR4, hsr4, hmutR4, _⟩ := hlaws.lawR4 arenas.routes4
  obtain ⟨sr6, backR6, hsr6, hmutR6, _⟩ := hlaws.lawR6 arenas.routes6
  obtain ⟨ssl, hssl⟩ := hlaws.refSl arenas.slots
  obtain ⟨sre, hsre⟩ := hlaws.refRe arenas.reassembly
  obtain ⟨sms, hsms⟩ := hlaws.refM arenas.messages
  obtain ⟨smb, hsmb⟩ := hlaws.refB arenas.message_bytes
  have hfit_facts : need.slots.val ≤ ssl.length ∧ need.reassembly_bytes.val ≤ sre.length ∧
      need.messages.val ≤ sms.length ∧ need.messages_bytes.val ≤ smb.length := by
    unfold memory.Arenas.fit at hfit
    rw [hsa4, bind_ok] at hfit
    by_cases c1 : Slice.len sa4 < need.addresses4; · simp [c1] at hfit
    simp only [c1, ↓reduceIte, hsa6, bind_ok] at hfit
    by_cases c2 : Slice.len sa6 < need.addresses6; · simp [c2] at hfit
    simp only [c2, ↓reduceIte, hsr4, bind_ok] at hfit
    by_cases c3 : Slice.len sr4 < need.routes4; · simp [c3] at hfit
    simp only [c3, ↓reduceIte, hsr6, bind_ok] at hfit
    by_cases c4 : Slice.len sr6 < need.routes6; · simp [c4] at hfit
    simp only [c4, ↓reduceIte, hssl, bind_ok] at hfit
    by_cases c5 : Slice.len ssl < need.slots; · simp [c5] at hfit
    simp only [c5, ↓reduceIte, hsre, bind_ok] at hfit
    by_cases c6 : Slice.len sre < need.reassembly_bytes; · simp [c6] at hfit
    simp only [c6, ↓reduceIte, hsms, bind_ok] at hfit
    by_cases c7 : Slice.len sms < need.messages; · simp [c7] at hfit
    simp only [c7, ↓reduceIte, hsmb, bind_ok, Result.ok.injEq, decide_eq_true_eq] at hfit
    exact ⟨by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac⟩
  obtain ⟨hssl_len, hsre_len, hsms_len, hsmb_len⟩ := hfit_facts
  -- Evaluate `icmp.Icmp.new`
  obtain ⟨backMs, hmutMs, hbackMs⟩ := hlaws.mutM arenas.messages sms hsms
  obtain ⟨sms1, hfillMs, hsms1_len⟩ := slice_fill_len icmp.Message.Insts.CoreCloneClone
    (fun _ => rfl) sms icmp.NO_MESSAGE
  let owed0 : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe :=
    { queue := backMs sms1, bytes := arenas.message_bytes,
      count := need.messages, size := need.message_bytes, start := 0#usize, len := 0#usize }
  have howed_ok : icmp.Icmp.new mem arenas.messages arenas.message_bytes need = ok owed0 := by
    unfold icmp.Icmp.new; rw [bind_pair_ok hmutMs, hfillMs, bind_ok]
  have howes0 : Owes mem owed0 [] := by
    dsimp only [owed0]
    refine ⟨by rw [hneed_msg]; exact hmsg_pos, by rw [hneed_msg]; exact hmsg_pos,
      by simp, by rw [hneed_msg, hneed_mbytes, ← hneed_mb]; scalar_tac,
      by rw [hneed_mbytes]
         have h32 : 65535 ≤ U32.max := by simp [U32.max, U32.numBits]
         exact Nat.le_trans hmb_hi h32, rfl,
      sms1, smb, hbackMs sms1 hsms1_len, hsmb, by rw [hsms1_len]; exact hsms_len,
      by rw [hneed_msg, hneed_mbytes, ← hneed_mb]; exact hsmb_len, fun _ hi => by simp at hi⟩
  -- Evaluate `Host.new`
  obtain ⟨hlim_new, hlimInv0⟩ := limitInv_new
  obtain ⟨p0, hp0_ok, hp0_v⟩ := ok_of_spec (payload_limits_spec config.mtu hmtu_576 hmtu_hi)
  obtain ⟨back4, hmut4, hback4⟩ := hlaws.mut4 arenas.addresses4 sa4 hsa4
  obtain ⟨sa4', hfill4, hsa4'_len⟩ := slice_fill_len Cidr4.Insts.CoreCloneClone (fun _ => rfl) sa4 NO_CIDR4
  obtain ⟨back6, hmut6, hback6⟩ := hlaws.mut6 arenas.addresses6 sa6 hsa6
  obtain ⟨sa6', hfill6, hsa6'_len⟩ := slice_fill_len Cidr6.Insts.CoreCloneClone (fun _ => rfl) sa6 NO_CIDR6
  obtain ⟨sr4', hfillR4, _⟩ := slice_fill_len routes.Route4.Insts.CoreCloneClone (fun _ => rfl) sr4 routes.NO_ROUTE4
  obtain ⟨sr6', hfillR6, _⟩ := slice_fill_len routes.Route6.Insts.CoreCloneClone (fun _ => rfl) sr6 routes.NO_ROUTE6
  let h0 : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe :=
    { config := config, v4 := back4 sa4', v4_len := 0#usize, v6 := back6 sa6', v6_len := 0#usize,
      last4 := (0#u32, none), last6 := (0#u128, 0#u128, none),
      limit := { tokens := 10#u64, last := 0#u64 }, limit4 := { tokens := 10#u64, last := 0#u64 },
      icmp := owed0, payload_max := p0, routes4_len := 0#usize, routes6_len := 0#usize,
      now := 0#u64, last4_until := core.num.U64.MAX, last6_until := core.num.U64.MAX,
      routes4 := backR4 sr4', routes6 := backR6 sr6', want_wake := core.num.U64.MAX,
      redirect4_src := 0#u32, redirect4_dst := 0#u32, redirect4_tos := 0#u8,
      redirect4_set := false, redirect4_gw := 0#u32,
      groups4_len := 0#usize, groups6_len := 0#usize,
      groups4 := Array.repeat 8#usize multicast.NO_GROUP4,
      groups6 := Array.repeat 8#usize multicast.NO_GROUP6,
      pmtu6 := Array.repeat 61#usize NO_PMTU6,
      link_mtu6 := 0#u32, acquiring4 := .No, pmtu4 := Array.repeat 61#usize NO_PMTU4 }
  have hh0_ok : Host.new mem config arenas.addresses4 arenas.addresses6 arenas.routes4 arenas.routes6 owed0 = ok h0 := by
    unfold Host.new
    rw [hlim_new, bind_ok, hp0_ok, bind_ok, bind_pair_ok hmut4, hfill4, bind_ok,
      bind_pair_ok hmut6, hfill6, bind_ok, bind_pair_ok hmutR4, hfillR4, bind_ok,
      bind_pair_ok hmutR6, hfillR6, bind_ok]
  -- Evaluate `reasm.Reassembly.new` (keep polymorphic in `cfg`!)
  have hreasm_all := reasm_new_spec mem ⟨hlaws.lawSl, hlaws.lawRe⟩ arenas.reassembly arenas.slots need
    hneed_dm_le hneed_dm_mod ⟨ssl, hssl, hssl_len⟩
    ⟨sre, hsre, by rw [hneed_sl, ← hneed_rb]; exact hsre_len⟩
  obtain ⟨r0, hr0_ok, _, hr0_cnt, hr0_dm, hr0_hold⟩ := hreasm_all (hostOf config addrs4.val addrs6.val [] [])
  rw [howed_ok, bind_ok, hh0_ok, bind_ok, hr0_ok, bind_ok, Result.ok.injEq, Option.some.injEq] at hnew
  subst hnew
  dsimp only at start
  -- Run the 4 build loops!
  obtain ⟨ip1, ok1, hl0, hr1, hc1, hv6_1, hv6l_1, hlim1, hlim4_1, hicmp1, hr4l1, hr6l1, hnow1, hww1, hpm1,
    hg4l1, hg6l1, hg4_1, hg6_1, hacquiring1, hpost0⟩ :=
    build_loop0_spec mem hlaws addrs4 addrs4.length { host := h0, reasm := r0 } true 0#usize []
      (by simp) (by simp) ⟨sa4', hback4 sa4' hsa4'_len, by simp [h0], by simp [h0]⟩
  rw [bind_pair_ok hl0] at start
  obtain ⟨ip2, ok2, hl1, hr2, hc2, hv4_2, hv4l_2, hlim2, hlim4_2, hicmp2, hr4l2, hr6l2, hnow2, hww2, hpm2,
    hg4l2, hg6l2, hg4_2, hg6_2, hacquiring2, hpost1⟩ :=
    build_loop1_spec mem hlaws addrs6 addrs6.length ip1 ok1 0#usize []
      (by simp) (by simp) ⟨sa6', by rw [hv6_1]; exact hback6 sa6' hsa6'_len,
        by rw [hv6l_1]; simp [h0], by rw [hv6l_1]; simp [h0]⟩
  rw [bind_pair_ok hl1] at start
  obtain ⟨ip3, ok3, hl2, hr3, hc3, hv4_3, hv4l_3, hv6_3, hv6l_3, hlim3, hlim4_3, hicmp3, hr4l3, hr6l3,
    hnow3, hww3, hpm3, hg6l3, hg6_3, hg4le3, hacquiring3, hpost2⟩ :=
    build_loop2_spec mem groups4 groups4.length ip2 ok2 0#usize []
      (by simp) (by simp) (by rw [hg4l2, hg4l1]; simp [h0]) (by rw [hg4l2, hg4l1]; simp [h0])
  rw [bind_pair_ok hl2] at start
  obtain ⟨ip4, ok4, hl3, hr4, hc4, hv4_4, hv4l_4, hv6_4, hv6l_4, hlim4_f, hlim44_f, hicmp4, hr4l4, hr6l4,
    hnow4, hww4, hpm4, hg4l4, hg4_4, hg6le4, hacquiring4, hpost3⟩ :=
    build_loop3_spec mem groups6 groups6.length ip3 ok3 0#usize []
      (by simp) (by simp) (by rw [hg6l3, hg6l2, hg6l1]; simp [h0]) (by rw [hg6l3, hg6l2, hg6l1]; simp [h0])
  rw [bind_pair_ok hl3] at start
  cases ok4 with
  | false => simp at start
  | true =>
  simp only [↓reduceIte] at start
  obtain ⟨hok3, hgrp6_ok, hgrp6_any⟩ := hpost3 rfl
  obtain ⟨hok2, hgrp4_ok, hgrp4_any⟩ := hpost2 hok3
  obtain ⟨hok1, haddr6_fin⟩ := hpost1 hok2
  obtain ⟨_, haddr4_fin⟩ := hpost0 hok1
  have hz0 : (0#usize : Usize).val = 0 := rfl
  simp only [hz0, List.drop_zero, List.nil_append] at hgrp6_ok hgrp6_any hgrp4_ok hgrp4_any haddr6_fin haddr4_fin
  -- Unpack `Ip.configured`
  unfold Ip.configured at start
  have hcfg4 : ip4.host.config = config := hc4.1.trans (hc3.1.trans (hc2.1.trans hc1.1))
  have hlink4 : ip4.host.link_mtu6 = 0#u32 := hc4.2.trans (hc3.2.trans (hc2.2.trans hc1.2))
  have mtu : Host.mtu6 mem { ip4.host with
      config := config, last4 := (0#u32, none), last6 := (0#u128, 0#u128, none),
      last4_until := core.num.U64.MAX, last6_until := core.num.U64.MAX,
      redirect4_set := false, redirect4_gw := 0#u32,
      pmtu4 := Array.repeat 61#usize NO_PMTU4 } = ok config.mtu := by
    unfold Host.mtu6
    simp only [hlink4, ↓reduceIte]
  rcases p0 with ⟨p4, p6⟩
  simp only [hcfg4, hp0_ok, bind_ok, uncurry_apply_pair, mtu, Result.ok.injEq,
    Option.some.injEq] at start
  subst start
  let g4' : List U32 := ip4.host.groups4.val.take ip4.host.groups4_len.val
  let g6' : List U128 := ip4.host.groups6.val.take ip4.host.groups6_len.val
  have hg4'_any : ∀ x, g4'.any (fun g => decide (g = x)) = groups4.val.any (fun g => decide (g = x)) := by
    intro x; dsimp only [g4']; rw [hg4_4, hg4l4]; exact hgrp4_any x
  have hg6'_any : ∀ x, g6'.any (fun g => decide (g = x)) = groups6.val.any (fun g => decide (g = x)) := hgrp6_any
  have hcfg_eq_host : hostOf config addrs4.val addrs6.val g4' g6' =
      RfcFormIpReading.ipHostOf config.gateway4 config.gateway6 config.hop_limit config.mtu
        config.reassembly_timeout_ms
        (addrs4.val.map fun e => (e.address, e.«prefix»))
        (addrs6.val.map fun e => (e.address, e.«prefix»))
        groups4.val groups6.val :=
    hostOf_groups_congr config addrs4.val addrs6.val g4' groups4.val g6' groups6.val hg4'_any hg6'_any
  have hcfgOk : ConfigOk config addrs4.val addrs6.val g4' g6' :=
    ⟨hmtu_lo, hmtu_hi, hhop_pos, hto_pos, hany, hv4_ok, hv6_ok,
      fun g hg => hgrp4_ok g ((mem_of_any_eq hg4'_any g).mp hg),
      fun g hg => hgrp6_ok g ((mem_of_any_eq hg6'_any g).mp hg)⟩
  obtain ⟨r0', hr0'_ok, hrinv0', _, _, _⟩ := hreasm_all (hostOf config addrs4.val addrs6.val g4' g6')
  rw [hr0_ok, Result.ok.injEq] at hr0'_ok; subst hr0'_ok
  have hr4_eq : ip4.reasm = r0 := hr4.trans (hr3.trans (hr2.trans hr1))
  have hicmp_eq : ip4.host.icmp = owed0 := hicmp4.trans (hicmp3.trans (hicmp2.trans hicmp1))
  have hlim_eq : ip4.host.limit = { tokens := 10#u64, last := 0#u64 } := hlim4_f.trans (hlim3.trans (hlim2.trans hlim1))
  have hlim4_eq : ip4.host.limit4 = { tokens := 10#u64, last := 0#u64 } := hlim44_f.trans (hlim4_3.trans (hlim4_2.trans hlim4_1))
  have hnow_eq : ip4.host.now = 0#u64 := hnow4.trans (hnow3.trans (hnow2.trans hnow1))
  have hww_eq : ip4.host.want_wake = core.num.U64.MAX := hww4.trans (hww3.trans (hww2.trans hww1))
  have hr4l_eq : ip4.host.routes4_len = 0#usize := hr4l4.trans (hr4l3.trans (hr4l2.trans hr4l1))
  have hr6l_eq : ip4.host.routes6_len = 0#usize := hr6l4.trans (hr6l3.trans (hr6l2.trans hr6l1))
  refine ⟨g4', g6', hcfg_eq_host, ?_, (fun _ _ h => by cases h), hnow_eq, hww_eq,
    (by show 0 < ip4.host.icmp.count.val; rw [hicmp_eq]; show 0 < need.messages.val; rw [hneed_msg]; exact hmsg_pos),
    (by show 0 < ip4.reasm.count.val; rw [hr4_eq, hr0_cnt, hneed_sl]; exact hslots_pos),
    (by show ip4.reasm.holding = ip4.reasm.count; rw [hr4_eq, hr0_hold, hr0_cnt]), hto_half⟩
  exact
    { memLaws := hlaws
      cfgEq := rfl
      cfgOk := hcfgOk
      pmax := by
        refine ⟨hp0_v.1, ?_, ?_, Nat.min_le_left _ _, le_rfl⟩
        · change _ = min (config.mtu.val - 40) 65535
          rw [Nat.min_eq_left (by omega)]
          exact hp0_v.2
        · change config.mtu.val =
            (if ip4.host.link_mtu6 = 0#u32 then config.mtu.val else ip4.host.link_mtu6.val)
          simp only [hlink4, ↓reduceIte]
      addr4 := by show ∃ s4 : Slice Cidr4, _ ∧ ip4.host.v4_len.val ≤ s4.length ∧ _; rw [hv4_4, hv4_3, hv4_2, hv4l_4, hv4l_3, hv4l_2]; exact haddr4_fin
      addr6 := by show ∃ s6 : Slice Cidr6, _ ∧ ip4.host.v6_len.val ≤ s6.length ∧ _; rw [hv6_4, hv6_3, hv6l_4, hv6l_3]; exact haddr6_fin
      groups4 := ⟨by rw [hg4l4]; exact hg4le3, rfl⟩
      groups6 := ⟨hg6le4, rfl⟩
      last4 := fun _ _ h => by cases h
      last4Redir := fun h => by cases h
      last6 := fun _ _ _ h => by cases h
      reasm := by show ReasmInv mem _ ip4.reasm []; rw [hr4_eq]; exact hrinv0'
      reasmV4Ok := fun _ _ h => nomatch h
      owed := by show Owes mem ip4.host.icmp []; rw [hicmp_eq]; exact howes0
      icmpCountHalf := by show ip4.host.icmp.count.val + ip4.host.icmp.count.val ≤ Usize.max; rw [hicmp_eq]; show need.messages.val + need.messages.val ≤ Usize.max; rw [hneed_msg]; exact hmsg_half
      icmpSize := by show config.mtu.val ≤ ip4.host.icmp.size.val ∧ ip4.host.icmp.size.val ≤ 65535; rw [hicmp_eq]; show config.mtu.val ≤ need.message_bytes.val ∧ need.message_bytes.val ≤ 65535; rw [hneed_mbytes]; exact ⟨hmb_lo, hmb_hi⟩
      owedOk := fun _ h => nomatch h
      limit := by show LimitInv ip4.host.limit []; rw [hlim_eq]; exact hlimInv0
      limit4 := by show ip4.host.limit4.tokens.val ≤ 10; rw [hlim4_eq]; decide
      limitNow := by show ip4.host.limit.last.val ≤ ip4.host.now.val; rw [hlim_eq, hnow_eq]
      paths := pathsInv_initial config (initialWholeState _ _).paths
        (initialWholeState_initial (slots := ip4.reasm.count.val) (ring := ip4.host.icmp.count.val)
          (by rw [hr4_eq, hr0_cnt, hneed_sl]; exact hslots_pos)
          (by rw [hicmp_eq]; show 1 ≤ need.messages.val; rw [hneed_msg]; exact hmsg_pos)).1
      sent4Atomic := fun _ h => nomatch h
      heldNone := rfl
      holdNone := by show ip4.reasm.holding = ip4.reasm.count; rw [hr4_eq, hr0_hold, hr0_cnt]
      defaults := ⟨hany, hr4l_eq, hr6l_eq⟩
      frozen := ⟨rfl, rfl, by
        rw [hr4_eq, hr0_dm]
        unfold FictionetSpec.Ip.Host.limit4 hostOf RfcFormIpReading.ipHostOf
        dsimp only [ipv4MinReassembly]
        omega⟩
      sound := fun _ _ h => nomatch h
      v4Live := fun _ _ _ _ _ h => nomatch h
      pmtu := by
        have hpm_eq : ip4.host.pmtu6 = Array.repeat 61#usize NO_PMTU6 := hpm4.trans (hpm3.trans (hpm2.trans hpm1))
        show (initialWholeState ip4.reasm.count.val ip4.host.icmp.count.val).paths.paths = IpLayerPmtu.pmtuPaths ip4.host.pmtu6.val ∧
          IpLayerPmtu.TableOk config.mtu.val ip4.host.pmtu6.val
        rw [hpm_eq, Array.repeat_val]
        exact ⟨(pmtuPathsFrom_none _ 0).symm, tableOk_none _ _⟩
      pmtu4 := by
        change (fun _ => none) = IpLayerPmtu.ipv4CacheOf (Array.repeat 61#usize NO_PMTU4) ∧
          (∀ row ∈ (Array.repeat 61#usize NO_PMTU4).val, row.mtu ≠ 0#u16 → 68 ≤ row.mtu.val)
        constructor
        · funext j
          simp only [IpLayerPmtu.ipv4CacheOf, Array.repeat_val, List.getElem_replicate, NO_PMTU4, ↓reduceIte]
        · intro row hrow
          rw [Array.repeat_val, List.mem_replicate] at hrow
          simp [hrow.2, NO_PMTU4]
      acquiring4 := by
        have initialMode := hacquiring4.trans (hacquiring3.trans (hacquiring2.trans hacquiring1))
        change _ = (match ip4.host.acquiring4 with | .No => false | .OnLink => true)
        simp only [initialMode, h0, initialWholeState] }

end IpLayerBuild
