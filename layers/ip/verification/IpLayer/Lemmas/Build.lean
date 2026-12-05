import IpLayer.Lemmas.Host.HostJoinGroup6
import IpLayer.Lemmas.Redirect
import IpLayer.Lemmas.SpecFields.HostState

/-! # IP layer initialization (`Ip.build`) and initial recoverability

This file: `initialWholeState`, `initialWholeState_initial`, `bind_pair_ok`, `usize_add_ok_val`, `usize_mul_ok_val`, `mem_of_any_eq`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IpLayerBuild

variable {M A4 A6 R4 R6 Sl Re Ms Mb : Type}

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
  Whole.State.InitialFields.spec
    { paths_initial := ⟨rfl, rfl, rfl, rfl⟩, owed_nil := rfl, errors6_nil := rfl, sent4_nil := rfl,
      sent6_nil := rfl, sent6_frag_nil := rfl, reasm_nil := rfl, held_none := rfl, slots_pos := hs,
      ring_pos := hr, not_acquiring := rfl, pmtu4_empty := rfl, link_mtu6_none := rfl }

/-! ## Helper lemmas for `Ip.build` -/

theorem bind_pair_ok {α β γ : Type} {m : Result (α × β)} {a : α} {b : β}
    {f : α → β → Result γ} (hm : m = ok (a, b)) :
    (do let (x, y) ← m; f x y) = f a b := by
  rw [hm, bind_ok]; rfl

theorem usize_add_ok_val {x y z : Usize} (h : x + y = ok z) : z.val = x.val + y.val := by
  change UScalar.add x y = ok z at h
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt at h
  split_ifs at h
  · simp [Result.ofOption] at h; rw [← h]; simp
  · simp [Result.ofOption] at h

theorem usize_mul_ok_val {x y z : Usize} (h : x * y = ok z) : z.val = x.val * y.val := by
  change UScalar.mul x y = ok z at h
  unfold UScalar.mul UScalar.tryMk UScalar.tryMkOpt at h
  split_ifs at h
  · simp [Result.ofOption] at h; rw [← h]; simp
  · simp [Result.ofOption] at h

theorem mem_of_any_eq {α : Type} [DecidableEq α] {l1 l2 : List α}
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

theorem hostOf_groups_congr (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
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

theorem slice_fill_len {α : Type} (inst : core.clone.Clone α)
    (hclone : ∀ v : α, inst.clone v = ok v) (s : Slice α) (v : α) :
    ∃ s', core.slice.Slice.fill inst s v = ok s' ∧ s'.length = s.length := by
  obtain ⟨s', hs', hl, _⟩ := ok_of_spec
    (core.slice.Slice.fill.spec inst s v (by rw [hclone v, WP.spec_ok]))
  exact ⟨s', hs', hl⟩

/-- Entries that learned nothing (`NO_PMTU6`) stand for no path records. -/
theorem pmtuPathsFrom_none : ∀ (n j : Nat),
    IpLayerPmtu.pmtuPathsFrom j (List.replicate n NO_PMTU6) = []
  | 0, _ => rfl
  | n + 1, j => by
    have ih := pmtuPathsFrom_none n (j + 1)
    simp only [List.replicate_succ, IpLayerPmtu.pmtuPathsFrom, ih, List.append_nil]
    simp [IpLayerPmtu.entryOf, NO_PMTU6]

/-- Entries that learned nothing bound nothing. -/
theorem tableOk_none (mtu n : Nat) : IpLayerPmtu.TableOk mtu (List.replicate n NO_PMTU6) := by
  intro e he hne
  rw [(List.mem_replicate.mp he).2] at hne
  exact (hne (by simp [NO_PMTU6])).elim

/-- What `Ip.build_loop0` answers from address `a4` on: the IP `ip'` after and whether every
address was added (`ok'`). -/
structure BuildLoop0Post
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb) (addrs4 : Slice Cidr4)
    (ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (ok1 : Bool) (a4 : Usize) (acc4 : List Cidr4)
    (ip' : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (ok' : Bool) : Prop where
  run : Ip.build_loop0 mem addrs4 ip ok1 a4 = ok (ip', ok')
  reasm_eq : ip'.reasm = ip.reasm
  /-- The configuration and the link MTU are kept. -/
  config_mtu : ip'.host.config = ip.host.config ∧ ip'.host.link_mtu6 = ip.host.link_mtu6
  v6_eq : ip'.host.v6 = ip.host.v6
  v6_len_eq : ip'.host.v6_len = ip.host.v6_len
  limit_eq : ip'.host.limit = ip.host.limit
  limit4_eq : ip'.host.limit4 = ip.host.limit4
  icmp_eq : ip'.host.icmp = ip.host.icmp
  routes4_len_eq : ip'.host.routes4_len = ip.host.routes4_len
  routes6_len_eq : ip'.host.routes6_len = ip.host.routes6_len
  now_eq : ip'.host.now = ip.host.now
  want_wake_eq : ip'.host.want_wake = ip.host.want_wake
  pmtu6_eq : ip'.host.pmtu6 = ip.host.pmtu6
  groups4_len_eq : ip'.host.groups4_len = ip.host.groups4_len
  groups6_len_eq : ip'.host.groups6_len = ip.host.groups6_len
  groups4_eq : ip'.host.groups4 = ip.host.groups4
  groups6_eq : ip'.host.groups6 = ip.host.groups6
  acquiring4_eq : ip'.host.acquiring4 = ip.host.acquiring4
  /-- When the loop answers `true`, it was entered with `true` and the address arena reads back with
    the rest of the addresses appended. -/
  added : ok' = true → ok1 = true ∧
    ∃ s4', mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref ip'.host.v4 = ok s4' ∧
      ip'.host.v4_len.val ≤ s4'.length ∧
      s4'.val.take ip'.host.v4_len.val = acc4 ++ addrs4.val.drop a4.val

theorem build_loop0_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (hlaws : MemLaws mem) (addrs4 : Slice Cidr4) :
    ∀ (fuel : Nat) (ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (ok1 : Bool) (a4 : Usize) (acc4 : List Cidr4),
      addrs4.length - a4.val ≤ fuel →
      a4.val ≤ addrs4.length →
      (∃ s4, mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref ip.host.v4 = ok s4 ∧
        ip.host.v4_len.val ≤ s4.length ∧ s4.val.take ip.host.v4_len.val = acc4) →
      ∃ ip' ok', BuildLoop0Post mem addrs4 ip ok1 a4 acc4 ip' ok'
  | 0, ip, ok1, a4, acc4, hfuel, hle, haddr4 => by
    have heq : a4.val = addrs4.length := by omega
    have hnot : ¬ (a4 < Slice.len addrs4) := by scalar_tac
    have hdrop : addrs4.val.drop a4.val = [] := List.drop_eq_nil_iff.mpr (by rw [heq])
    refine ⟨ip, ok1,
        { run := by rw [Ip.build_loop0]; simp [hnot], reasm_eq := rfl, config_mtu := ⟨rfl, rfl⟩,
          v6_eq := rfl, v6_len_eq := rfl, limit_eq := rfl, limit4_eq := rfl, icmp_eq := rfl,
          routes4_len_eq := rfl, routes6_len_eq := rfl, now_eq := rfl, want_wake_eq := rfl,
          pmtu6_eq := rfl, groups4_len_eq := rfl, groups6_len_eq := rfl, groups4_eq := rfl,
          groups6_eq := rfl, acquiring4_eq := rfl, added := fun h => ⟨h, ?_⟩ }⟩
    rw [hdrop, List.append_nil]; exact haddr4
  | fuel + 1, ip, ok1, a4, acc4, hfuel, hle, haddr4 => by
    by_cases hcond : ((a4 < Slice.len addrs4) && ok1) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨hlt_s, hok1⟩ := hcond
      have hlt : a4.val < addrs4.length := by scalar_tac
      obtain ⟨cidr, hidx, hcidr⟩ := ok_of_spec (Slice.index_usize_spec addrs4 a4 hlt)
      obtain ⟨b, h', hhostPost⟩ := host_add4_spec mem hlaws ip.host acc4 cidr haddr4
      have hadd := hhostPost.run; have hc := hhostPost.config_mtu; have hv6 := hhostPost.v6_eq
      have hv6l := hhostPost.v6_len_eq; have hlim := hhostPost.limit_eq
      have hlim4 := hhostPost.limit4_eq; have hicmp := hhostPost.icmp_eq
      have hr4l := hhostPost.routes4_len_eq; have hr6l := hhostPost.routes6_len_eq
      have hnow := hhostPost.now_eq; have hww := hhostPost.want_wake_eq
      have hpm := hhostPost.pmtu6_eq; have hg4l := hhostPost.groups4_len_eq
      have hg6l := hhostPost.groups6_len_eq; have hg4 := hhostPost.groups4_eq
      have hg6 := hhostPost.groups6_eq; have hacquiring := hhostPost.acquiring4_eq
      have hpost := hhostPost.added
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
        exact ⟨{ ip with host := h' }, false,
            { run := hrun, reasm_eq := rfl, config_mtu := hc, v6_eq := hv6, v6_len_eq := hv6l,
              limit_eq := hlim, limit4_eq := hlim4, icmp_eq := hicmp, routes4_len_eq := hr4l,
              routes6_len_eq := hr6l, now_eq := hnow, want_wake_eq := hww, pmtu6_eq := hpm,
              groups4_len_eq := hg4l, groups6_len_eq := hg6l, groups4_eq := hg4, groups6_eq := hg6,
              acquiring4_eq := hacquiring, added := fun hc => Bool.noConfusion hc }⟩
      | true =>
        have hok2_t : ok2 = true := by simp [ok2, hb, hok1]
        have haddr4' := hpost hb
        obtain ⟨ip', ok', hloopPost⟩ :=
          build_loop0_spec mem hlaws addrs4 fuel { ip with host := h' } ok2 a41 (acc4 ++ [cidr])
            (by omega) (by omega) haddr4'
        have hloop := hloopPost.run; have hr' := hloopPost.reasm_eq
        have hc' := hloopPost.config_mtu; have hv6' := hloopPost.v6_eq
        have hv6l' := hloopPost.v6_len_eq; have hlim' := hloopPost.limit_eq
        have hlim4' := hloopPost.limit4_eq; have hicmp' := hloopPost.icmp_eq
        have hr4l' := hloopPost.routes4_len_eq; have hr6l' := hloopPost.routes6_len_eq
        have hnow' := hloopPost.now_eq; have hww' := hloopPost.want_wake_eq
        have hpm' := hloopPost.pmtu6_eq; have hg4l' := hloopPost.groups4_len_eq
        have hg6l' := hloopPost.groups6_len_eq; have hg4' := hloopPost.groups4_eq
        have hg6' := hloopPost.groups6_eq; have hacquiring' := hloopPost.acquiring4_eq
        have hpost' := hloopPost.added
        have hrun : Ip.build_loop0 mem addrs4 ip ok1 a4 = ok (ip', ok') := by
          rw [Ip.build_loop0]
          have hct : ((a4 < Slice.len addrs4) && ok1) = true := by simp [hlt_s, hok1]
          change (if ((a4 < Slice.len addrs4) && ok1) = true then _ else _) = _
          simp only [hct, ↓reduceIte]
          rw [hidx, bind_ok, bind_pair_ok hadd]
          rw [hok2_ok, bind_ok, ha41, bind_ok, hloop]
        refine ⟨ip', ok',
            { run := hrun, reasm_eq := hr', config_mtu := ⟨hc'.1.trans hc.1, hc'.2.trans hc.2⟩,
              v6_eq := hv6'.trans hv6, v6_len_eq := hv6l'.trans hv6l, limit_eq := hlim'.trans hlim,
              limit4_eq := hlim4'.trans hlim4, icmp_eq := hicmp'.trans hicmp,
              routes4_len_eq := hr4l'.trans hr4l, routes6_len_eq := hr6l'.trans hr6l,
              now_eq := hnow'.trans hnow, want_wake_eq := hww'.trans hww,
              pmtu6_eq := hpm'.trans hpm, groups4_len_eq := hg4l'.trans hg4l,
              groups6_len_eq := hg6l'.trans hg6l, groups4_eq := hg4'.trans hg4,
              groups6_eq := hg6'.trans hg6, acquiring4_eq := hacquiring'.trans hacquiring,
              added := fun hok' => ?_ }⟩
        obtain ⟨_, hfin⟩ := hpost' hok'
        refine ⟨hok1, ?_⟩
        have hdrop_eq : acc4 ++ [cidr] ++ addrs4.val.drop a41.val = acc4 ++ addrs4.val.drop a4.val := by
          rw [List.append_assoc, ha41_v, hcidr]
          have hcons : addrs4.val[a4.val]'hlt :: addrs4.val.drop (a4.val + 1) = addrs4.val.drop a4.val :=
            (List.cons_getElem_drop_succ (h := hlt))
          rw [List.singleton_append, hcons]
        rw [← hdrop_eq]; exact hfin
    · have hcf : ((a4 < Slice.len addrs4) && ok1) = false := Bool.eq_false_iff.mpr hcond
      refine ⟨ip, ok1,
          { run := by
              rw [Ip.build_loop0]
              simp only [hcf, Bool.false_eq_true, ↓reduceIte],
            reasm_eq := rfl, config_mtu := ⟨rfl, rfl⟩, v6_eq := rfl, v6_len_eq := rfl,
            limit_eq := rfl, limit4_eq := rfl, icmp_eq := rfl, routes4_len_eq := rfl,
            routes6_len_eq := rfl, now_eq := rfl, want_wake_eq := rfl, pmtu6_eq := rfl,
            groups4_len_eq := rfl, groups6_len_eq := rfl, groups4_eq := rfl, groups6_eq := rfl,
            acquiring4_eq := rfl, added := fun hok1 => ⟨hok1, ?_⟩ }⟩
      have hnot : ¬ (a4 < Slice.len addrs4) := fun hlt => hcond (by simp [hlt, hok1])
      have hge : addrs4.length ≤ a4.val := by scalar_tac
      have hdrop : addrs4.val.drop a4.val = [] := List.drop_eq_nil_iff.mpr (by simpa [Slice.length] using hge)
      rw [hdrop, List.append_nil]; exact haddr4

/-- What `Ip.build_loop1` answers from address `a6` on: the IP `ip'` after and whether every
address was added (`ok'`). -/
structure BuildLoop1Post
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb) (addrs6 : Slice Cidr6)
    (ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (ok1 : Bool) (a6 : Usize) (acc6 : List Cidr6)
    (ip' : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (ok' : Bool) : Prop where
  run : Ip.build_loop1 mem addrs6 ip ok1 a6 = ok (ip', ok')
  reasm_eq : ip'.reasm = ip.reasm
  /-- The configuration and the link MTU are kept. -/
  config_mtu : ip'.host.config = ip.host.config ∧ ip'.host.link_mtu6 = ip.host.link_mtu6
  v4_eq : ip'.host.v4 = ip.host.v4
  v4_len_eq : ip'.host.v4_len = ip.host.v4_len
  limit_eq : ip'.host.limit = ip.host.limit
  limit4_eq : ip'.host.limit4 = ip.host.limit4
  icmp_eq : ip'.host.icmp = ip.host.icmp
  routes4_len_eq : ip'.host.routes4_len = ip.host.routes4_len
  routes6_len_eq : ip'.host.routes6_len = ip.host.routes6_len
  now_eq : ip'.host.now = ip.host.now
  want_wake_eq : ip'.host.want_wake = ip.host.want_wake
  pmtu6_eq : ip'.host.pmtu6 = ip.host.pmtu6
  groups4_len_eq : ip'.host.groups4_len = ip.host.groups4_len
  groups6_len_eq : ip'.host.groups6_len = ip.host.groups6_len
  groups4_eq : ip'.host.groups4 = ip.host.groups4
  groups6_eq : ip'.host.groups6 = ip.host.groups6
  acquiring4_eq : ip'.host.acquiring4 = ip.host.acquiring4
  /-- When the loop answers `true`, it was entered with `true` and the address arena reads back with
    the rest of the addresses appended. -/
  added : ok' = true → ok1 = true ∧
    ∃ s6', mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref ip'.host.v6 = ok s6' ∧
      ip'.host.v6_len.val ≤ s6'.length ∧
      s6'.val.take ip'.host.v6_len.val = acc6 ++ addrs6.val.drop a6.val

theorem build_loop1_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (hlaws : MemLaws mem) (addrs6 : Slice Cidr6) :
    ∀ (fuel : Nat) (ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (ok1 : Bool) (a6 : Usize) (acc6 : List Cidr6),
      addrs6.length - a6.val ≤ fuel →
      a6.val ≤ addrs6.length →
      (∃ s6, mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref ip.host.v6 = ok s6 ∧
        ip.host.v6_len.val ≤ s6.length ∧ s6.val.take ip.host.v6_len.val = acc6) →
      ∃ ip' ok', BuildLoop1Post mem addrs6 ip ok1 a6 acc6 ip' ok'
  | 0, ip, ok1, a6, acc6, hfuel, hle, haddr6 => by
    have heq : a6.val = addrs6.length := by omega
    have hnot : ¬ (a6 < Slice.len addrs6) := by scalar_tac
    have hdrop : addrs6.val.drop a6.val = [] := List.drop_eq_nil_iff.mpr (by rw [heq])
    refine ⟨ip, ok1,
        { run := by rw [Ip.build_loop1]; simp [hnot], reasm_eq := rfl, config_mtu := ⟨rfl, rfl⟩,
          v4_eq := rfl, v4_len_eq := rfl, limit_eq := rfl, limit4_eq := rfl, icmp_eq := rfl,
          routes4_len_eq := rfl, routes6_len_eq := rfl, now_eq := rfl, want_wake_eq := rfl,
          pmtu6_eq := rfl, groups4_len_eq := rfl, groups6_len_eq := rfl, groups4_eq := rfl,
          groups6_eq := rfl, acquiring4_eq := rfl, added := fun h => ⟨h, ?_⟩ }⟩
    rw [hdrop, List.append_nil]; exact haddr6
  | fuel + 1, ip, ok1, a6, acc6, hfuel, hle, haddr6 => by
    by_cases hcond : ((a6 < Slice.len addrs6) && ok1) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨hlt_s, hok1⟩ := hcond
      have hlt : a6.val < addrs6.length := by scalar_tac
      obtain ⟨cidr, hidx, hcidr⟩ := ok_of_spec (Slice.index_usize_spec addrs6 a6 hlt)
      obtain ⟨b, h', hhostPost⟩ := host_add6_spec mem hlaws ip.host acc6 cidr haddr6
      have hadd := hhostPost.run; have hc := hhostPost.config_mtu; have hv4 := hhostPost.v4_eq
      have hv4l := hhostPost.v4_len_eq; have hlim := hhostPost.limit_eq
      have hlim4 := hhostPost.limit4_eq; have hicmp := hhostPost.icmp_eq
      have hr4l := hhostPost.routes4_len_eq; have hr6l := hhostPost.routes6_len_eq
      have hnow := hhostPost.now_eq; have hww := hhostPost.want_wake_eq
      have hpm := hhostPost.pmtu6_eq; have hg4l := hhostPost.groups4_len_eq
      have hg6l := hhostPost.groups6_len_eq; have hg4 := hhostPost.groups4_eq
      have hg6 := hhostPost.groups6_eq; have hacquiring := hhostPost.acquiring4_eq
      have hpost := hhostPost.added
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
        exact ⟨{ ip with host := h' }, false,
            { run := hrun, reasm_eq := rfl, config_mtu := hc, v4_eq := hv4, v4_len_eq := hv4l,
              limit_eq := hlim, limit4_eq := hlim4, icmp_eq := hicmp, routes4_len_eq := hr4l,
              routes6_len_eq := hr6l, now_eq := hnow, want_wake_eq := hww, pmtu6_eq := hpm,
              groups4_len_eq := hg4l, groups6_len_eq := hg6l, groups4_eq := hg4, groups6_eq := hg6,
              acquiring4_eq := hacquiring, added := fun hc => Bool.noConfusion hc }⟩
      | true =>
        have hok2_t : ok2 = true := by simp [ok2, hb, hok1]
        have haddr6' := hpost hb
        obtain ⟨ip', ok', hloopPost⟩ :=
          build_loop1_spec mem hlaws addrs6 fuel { ip with host := h' } ok2 a61 (acc6 ++ [cidr])
            (by omega) (by omega) haddr6'
        have hloop := hloopPost.run; have hr' := hloopPost.reasm_eq
        have hc' := hloopPost.config_mtu; have hv4' := hloopPost.v4_eq
        have hv4l' := hloopPost.v4_len_eq; have hlim' := hloopPost.limit_eq
        have hlim4' := hloopPost.limit4_eq; have hicmp' := hloopPost.icmp_eq
        have hr4l' := hloopPost.routes4_len_eq; have hr6l' := hloopPost.routes6_len_eq
        have hnow' := hloopPost.now_eq; have hww' := hloopPost.want_wake_eq
        have hpm' := hloopPost.pmtu6_eq; have hg4l' := hloopPost.groups4_len_eq
        have hg6l' := hloopPost.groups6_len_eq; have hg4' := hloopPost.groups4_eq
        have hg6' := hloopPost.groups6_eq; have hacquiring' := hloopPost.acquiring4_eq
        have hpost' := hloopPost.added
        have hrun : Ip.build_loop1 mem addrs6 ip ok1 a6 = ok (ip', ok') := by
          rw [Ip.build_loop1]
          have hct : ((a6 < Slice.len addrs6) && ok1) = true := by simp [hlt_s, hok1]
          change (if ((a6 < Slice.len addrs6) && ok1) = true then _ else _) = _
          simp only [hct, ↓reduceIte]
          rw [hidx, bind_ok, bind_pair_ok hadd]
          rw [hok2_ok, bind_ok, ha61, bind_ok, hloop]
        refine ⟨ip', ok',
            { run := hrun, reasm_eq := hr', config_mtu := ⟨hc'.1.trans hc.1, hc'.2.trans hc.2⟩,
              v4_eq := hv4'.trans hv4, v4_len_eq := hv4l'.trans hv4l, limit_eq := hlim'.trans hlim,
              limit4_eq := hlim4'.trans hlim4, icmp_eq := hicmp'.trans hicmp,
              routes4_len_eq := hr4l'.trans hr4l, routes6_len_eq := hr6l'.trans hr6l,
              now_eq := hnow'.trans hnow, want_wake_eq := hww'.trans hww,
              pmtu6_eq := hpm'.trans hpm, groups4_len_eq := hg4l'.trans hg4l,
              groups6_len_eq := hg6l'.trans hg6l, groups4_eq := hg4'.trans hg4,
              groups6_eq := hg6'.trans hg6, acquiring4_eq := hacquiring'.trans hacquiring,
              added := fun hok' => ?_ }⟩
        obtain ⟨_, hfin⟩ := hpost' hok'
        refine ⟨hok1, ?_⟩
        have hdrop_eq : acc6 ++ [cidr] ++ addrs6.val.drop a61.val = acc6 ++ addrs6.val.drop a6.val := by
          rw [List.append_assoc, ha61_v, hcidr]
          have hcons : addrs6.val[a6.val]'hlt :: addrs6.val.drop (a6.val + 1) = addrs6.val.drop a6.val :=
            (List.cons_getElem_drop_succ (h := hlt))
          rw [List.singleton_append, hcons]
        rw [← hdrop_eq]; exact hfin
    · have hcf : ((a6 < Slice.len addrs6) && ok1) = false := Bool.eq_false_iff.mpr hcond
      refine ⟨ip, ok1,
          { run := by
              rw [Ip.build_loop1]
              simp only [hcf, Bool.false_eq_true, ↓reduceIte],
            reasm_eq := rfl, config_mtu := ⟨rfl, rfl⟩, v4_eq := rfl, v4_len_eq := rfl,
            limit_eq := rfl, limit4_eq := rfl, icmp_eq := rfl, routes4_len_eq := rfl,
            routes6_len_eq := rfl, now_eq := rfl, want_wake_eq := rfl, pmtu6_eq := rfl,
            groups4_len_eq := rfl, groups6_len_eq := rfl, groups4_eq := rfl, groups6_eq := rfl,
            acquiring4_eq := rfl, added := fun hok1 => ⟨hok1, ?_⟩ }⟩
      have hnot : ¬ (a6 < Slice.len addrs6) := fun hlt => hcond (by simp [hlt, hok1])
      have hge : addrs6.length ≤ a6.val := by scalar_tac
      have hdrop : addrs6.val.drop a6.val = [] := List.drop_eq_nil_iff.mpr (by simpa [Slice.length] using hge)
      rw [hdrop, List.append_nil]; exact haddr6

/-- What `Ip.build_loop2` answers from group `g4i` on: the IP `ip'` after and whether every
group was joined (`ok'`). -/
structure BuildLoop2Post
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb) (groups4 : Slice U32)
    (ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (ok1 : Bool) (g4i : Usize) (acc4 : List U32)
    (ip' : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (ok' : Bool) : Prop where
  run : Ip.build_loop2 mem groups4 ip ok1 g4i = ok (ip', ok')
  reasm_eq : ip'.reasm = ip.reasm
  /-- The configuration and the link MTU are kept. -/
  config_mtu : ip'.host.config = ip.host.config ∧ ip'.host.link_mtu6 = ip.host.link_mtu6
  v4_eq : ip'.host.v4 = ip.host.v4
  v4_len_eq : ip'.host.v4_len = ip.host.v4_len
  v6_eq : ip'.host.v6 = ip.host.v6
  v6_len_eq : ip'.host.v6_len = ip.host.v6_len
  limit_eq : ip'.host.limit = ip.host.limit
  limit4_eq : ip'.host.limit4 = ip.host.limit4
  icmp_eq : ip'.host.icmp = ip.host.icmp
  routes4_len_eq : ip'.host.routes4_len = ip.host.routes4_len
  routes6_len_eq : ip'.host.routes6_len = ip.host.routes6_len
  now_eq : ip'.host.now = ip.host.now
  want_wake_eq : ip'.host.want_wake = ip.host.want_wake
  pmtu6_eq : ip'.host.pmtu6 = ip.host.pmtu6
  groups6_len_eq : ip'.host.groups6_len = ip.host.groups6_len
  groups6_eq : ip'.host.groups6 = ip.host.groups6
  /-- At most 8 IPv4 groups are joined. -/
  groups4_len_le : ip'.host.groups4_len.val ≤ 8
  acquiring4_eq : ip'.host.acquiring4 = ip.host.acquiring4
  /-- When the loop answers `true`, it was entered with `true`, the rest of the groups are
    reportable, and the group list reads back with them appended. -/
  joined : ok' = true → ok1 = true ∧
    (∀ g ∈ groups4.val.drop g4i.val, g.val / 2 ^ 28 = 14 ∧ g ≠ 0xe0000001#u32) ∧
    ∀ x, (ip'.host.groups4.val.take ip'.host.groups4_len.val).any (fun g => decide (g = x)) =
      (acc4 ++ groups4.val.drop g4i.val).any (fun g => decide (g = x))

theorem build_loop2_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb) (groups4 : Slice U32) :
    ∀ (fuel : Nat) (ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (ok1 : Bool) (g4i : Usize) (acc4 : List U32),
      groups4.length - g4i.val ≤ fuel →
      g4i.val ≤ groups4.length →
      ip.host.groups4_len.val ≤ 8 →
      (∀ x, (ip.host.groups4.val.take ip.host.groups4_len.val).any (fun g => decide (g = x)) =
        acc4.any (fun g => decide (g = x))) →
      ∃ ip' ok', BuildLoop2Post mem groups4 ip ok1 g4i acc4 ip' ok'
  | 0, ip, ok1, g4i, acc4, hfuel, hle, hg4le, hmem => by
    have heq : g4i.val = groups4.length := by omega
    have hnot : ¬ (g4i < Slice.len groups4) := by scalar_tac
    have hdrop : groups4.val.drop g4i.val = [] := List.drop_eq_nil_iff.mpr (by rw [heq])
    refine ⟨ip, ok1,
        { run := by rw [Ip.build_loop2]; simp [hnot], reasm_eq := rfl, config_mtu := ⟨rfl, rfl⟩,
          v4_eq := rfl, v4_len_eq := rfl, v6_eq := rfl, v6_len_eq := rfl, limit_eq := rfl,
          limit4_eq := rfl, icmp_eq := rfl, routes4_len_eq := rfl, routes6_len_eq := rfl,
          now_eq := rfl, want_wake_eq := rfl, pmtu6_eq := rfl, groups6_len_eq := rfl,
          groups6_eq := rfl, groups4_len_le := hg4le, acquiring4_eq := rfl,
          joined := fun h => ⟨h, ?_, ?_⟩ }⟩
    · rw [hdrop]; intro _ hm; cases hm
    · rw [hdrop, List.append_nil]; exact hmem
  | fuel + 1, ip, ok1, g4i, acc4, hfuel, hle, hg4le, hmem => by
    by_cases hcond : ((g4i < Slice.len groups4) && ok1) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨hlt_s, hok1⟩ := hcond
      have hlt : g4i.val < groups4.length := by scalar_tac
      obtain ⟨grp, hidx, hgrp⟩ := ok_of_spec (Slice.index_usize_spec groups4 g4i hlt)
      obtain ⟨b, h', hhostPost⟩ :=
        host_join_group4_spec mem ip.host acc4 grp hg4le hmem
      have hjoin := hhostPost.run; have hc := hhostPost.config_mtu; have hv4 := hhostPost.v4_eq
      have hv4l := hhostPost.v4_len_eq; have hv6 := hhostPost.v6_eq
      have hv6l := hhostPost.v6_len_eq; have hlim := hhostPost.limit_eq
      have hlim4 := hhostPost.limit4_eq; have hicmp := hhostPost.icmp_eq
      have hr4l := hhostPost.routes4_len_eq; have hr6l := hhostPost.routes6_len_eq
      have hnow := hhostPost.now_eq; have hww := hhostPost.want_wake_eq
      have hpm := hhostPost.pmtu6_eq; have hg6l := hhostPost.groups6_len_eq
      have hg6 := hhostPost.groups6_eq; have hg4le' := hhostPost.groups4_len_le
      have hacquiring := hhostPost.acquiring4_eq; have hpost := hhostPost.joined
      obtain ⟨g41, hg41, hg41v⟩ := ok_of_spec
        (Usize.add_spec (x := g4i) (y := 1#usize) (by have := groups4.property; scalar_tac))
      have hg41_v : g41.val = g4i.val + 1 := by
        have h1 : (1#usize : Usize).val = 1 := rfl
        rw [hg41v, h1]
      let ok2 : Bool := if b then ok1 else false
      have hok2_ok : (if b then ok ok1 else ok false) = ok ok2 := by dsimp only [ok2]; cases b <;> rfl
      cases hb : b with
      | false =>
        have hok2_f : ok2 = false := by simp [ok2, hb]
        have hrun : Ip.build_loop2 mem groups4 ip ok1 g4i = ok ({ ip with host := h' }, false) := by
          rw [Ip.build_loop2]
          have hct : ((g4i < Slice.len groups4) && ok1) = true := by simp [hlt_s, hok1]
          change (if ((g4i < Slice.len groups4) && ok1) = true then _ else _) = _
          simp only [hct, ↓reduceIte]
          rw [hidx, bind_ok, bind_pair_ok hjoin]
          rw [hok2_ok, bind_ok, hok2_f, hg41, bind_ok]
          rw [Ip.build_loop2]
          change (if ((g41 < Slice.len groups4) && false) = true then _ else _) = _
          simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact ⟨{ ip with host := h' }, false,
            { run := hrun, reasm_eq := rfl, config_mtu := hc, v4_eq := hv4, v4_len_eq := hv4l,
              v6_eq := hv6, v6_len_eq := hv6l, limit_eq := hlim, limit4_eq := hlim4,
              icmp_eq := hicmp, routes4_len_eq := hr4l, routes6_len_eq := hr6l, now_eq := hnow,
              want_wake_eq := hww, pmtu6_eq := hpm, groups6_len_eq := hg6l, groups6_eq := hg6,
              groups4_len_le := hg4le', acquiring4_eq := hacquiring,
              joined := fun hc => Bool.noConfusion hc }⟩
      | true =>
        obtain ⟨hgd, hgne, hmem'⟩ := hpost hb
        obtain ⟨ip', ok', hloopPost⟩ :=
          build_loop2_spec mem groups4 fuel { ip with host := h' } ok2 g41 (acc4 ++ [grp])
            (by omega) (by omega) hg4le' hmem'
        have hloop := hloopPost.run; have hr' := hloopPost.reasm_eq
        have hc' := hloopPost.config_mtu; have hv4' := hloopPost.v4_eq
        have hv4l' := hloopPost.v4_len_eq; have hv6' := hloopPost.v6_eq
        have hv6l' := hloopPost.v6_len_eq; have hlim' := hloopPost.limit_eq
        have hlim4' := hloopPost.limit4_eq; have hicmp' := hloopPost.icmp_eq
        have hr4l' := hloopPost.routes4_len_eq; have hr6l' := hloopPost.routes6_len_eq
        have hnow' := hloopPost.now_eq; have hww' := hloopPost.want_wake_eq
        have hpm' := hloopPost.pmtu6_eq; have hg6l' := hloopPost.groups6_len_eq
        have hg6' := hloopPost.groups6_eq; have hg4le'' := hloopPost.groups4_len_le
        have hacquiring' := hloopPost.acquiring4_eq; have hpost' := hloopPost.joined
        have hrun : Ip.build_loop2 mem groups4 ip ok1 g4i = ok (ip', ok') := by
          rw [Ip.build_loop2]
          have hct : ((g4i < Slice.len groups4) && ok1) = true := by simp [hlt_s, hok1]
          change (if ((g4i < Slice.len groups4) && ok1) = true then _ else _) = _
          simp only [hct, ↓reduceIte]
          rw [hidx, bind_ok, bind_pair_ok hjoin]
          rw [hok2_ok, bind_ok, hg41, bind_ok, hloop]
        refine ⟨ip', ok',
            { run := hrun, reasm_eq := hr', config_mtu := ⟨hc'.1.trans hc.1, hc'.2.trans hc.2⟩,
              v4_eq := hv4'.trans hv4, v4_len_eq := hv4l'.trans hv4l, v6_eq := hv6'.trans hv6,
              v6_len_eq := hv6l'.trans hv6l, limit_eq := hlim'.trans hlim,
              limit4_eq := hlim4'.trans hlim4, icmp_eq := hicmp'.trans hicmp,
              routes4_len_eq := hr4l'.trans hr4l, routes6_len_eq := hr6l'.trans hr6l,
              now_eq := hnow'.trans hnow, want_wake_eq := hww'.trans hww,
              pmtu6_eq := hpm'.trans hpm, groups6_len_eq := hg6l'.trans hg6l,
              groups6_eq := hg6'.trans hg6, groups4_len_le := hg4le'',
              acquiring4_eq := hacquiring'.trans hacquiring, joined := fun hok' => ?_ }⟩
        obtain ⟨_, hrest_ok, hfin⟩ := hpost' hok'
        have hcons : grp :: groups4.val.drop g41.val = groups4.val.drop g4i.val := by
          rw [hg41_v, hgrp]; exact List.cons_getElem_drop_succ (h := hlt)
        refine ⟨hok1, fun g hg => ?_, fun x => ?_⟩
        · rw [← hcons, List.mem_cons] at hg
          rcases hg with rfl | htl
          · exact ⟨hgd, hgne⟩
          · exact hrest_ok g htl
        · rw [hfin x, List.append_assoc, List.singleton_append, hcons]
    · have hcf : ((g4i < Slice.len groups4) && ok1) = false := Bool.eq_false_iff.mpr hcond
      refine ⟨ip, ok1,
          { run := by
              rw [Ip.build_loop2]
              simp only [hcf, Bool.false_eq_true, ↓reduceIte],
            reasm_eq := rfl, config_mtu := ⟨rfl, rfl⟩, v4_eq := rfl, v4_len_eq := rfl, v6_eq := rfl,
            v6_len_eq := rfl, limit_eq := rfl, limit4_eq := rfl, icmp_eq := rfl,
            routes4_len_eq := rfl, routes6_len_eq := rfl, now_eq := rfl, want_wake_eq := rfl,
            pmtu6_eq := rfl, groups6_len_eq := rfl, groups6_eq := rfl, groups4_len_le := hg4le,
            acquiring4_eq := rfl, joined := fun hok1 => ⟨hok1, ?_, ?_⟩ }⟩
      · have hnot : ¬ (g4i < Slice.len groups4) := fun hlt => hcond (by simp [hlt, hok1])
        have hge : groups4.length ≤ g4i.val := by scalar_tac
        have hdrop : groups4.val.drop g4i.val = [] := List.drop_eq_nil_iff.mpr (by simpa [Slice.length] using hge)
        rw [hdrop]; intro _ hm; cases hm
      · have hnot : ¬ (g4i < Slice.len groups4) := fun hlt => hcond (by simp [hlt, hok1])
        have hge : groups4.length ≤ g4i.val := by scalar_tac
        have hdrop : groups4.val.drop g4i.val = [] := List.drop_eq_nil_iff.mpr (by simpa [Slice.length] using hge)
        rw [hdrop, List.append_nil]; exact hmem

/-- What `Ip.build_loop3` answers from group `g6i` on: the IP `ip'` after and whether every
group was joined (`ok'`). -/
structure BuildLoop3Post
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb) (groups6 : Slice U128)
    (ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (ok1 : Bool) (g6i : Usize) (acc6 : List U128)
    (ip' : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (ok' : Bool) : Prop where
  run : Ip.build_loop3 mem groups6 ip ok1 g6i = ok (ip', ok')
  reasm_eq : ip'.reasm = ip.reasm
  /-- The configuration and the link MTU are kept. -/
  config_mtu : ip'.host.config = ip.host.config ∧ ip'.host.link_mtu6 = ip.host.link_mtu6
  v4_eq : ip'.host.v4 = ip.host.v4
  v4_len_eq : ip'.host.v4_len = ip.host.v4_len
  v6_eq : ip'.host.v6 = ip.host.v6
  v6_len_eq : ip'.host.v6_len = ip.host.v6_len
  limit_eq : ip'.host.limit = ip.host.limit
  limit4_eq : ip'.host.limit4 = ip.host.limit4
  icmp_eq : ip'.host.icmp = ip.host.icmp
  routes4_len_eq : ip'.host.routes4_len = ip.host.routes4_len
  routes6_len_eq : ip'.host.routes6_len = ip.host.routes6_len
  now_eq : ip'.host.now = ip.host.now
  want_wake_eq : ip'.host.want_wake = ip.host.want_wake
  pmtu6_eq : ip'.host.pmtu6 = ip.host.pmtu6
  groups4_len_eq : ip'.host.groups4_len = ip.host.groups4_len
  groups4_eq : ip'.host.groups4 = ip.host.groups4
  /-- At most 8 IPv6 groups are joined. -/
  groups6_len_le : ip'.host.groups6_len.val ≤ 8
  acquiring4_eq : ip'.host.acquiring4 = ip.host.acquiring4
  /-- When the loop answers `true`, it was entered with `true`, the rest of the groups are
    reportable, and the group list reads back with them appended. -/
  joined : ok' = true → ok1 = true ∧
    (∀ g ∈ groups6.val.drop g6i.val, g.val / 2 ^ 120 = 255 ∧ 2 ≤ (g.val / 2 ^ 112) % 16 ∧ g ≠ mld.ALL_NODES) ∧
    ∀ x, (ip'.host.groups6.val.take ip'.host.groups6_len.val).any (fun g => decide (g = x)) =
      (acc6 ++ groups6.val.drop g6i.val).any (fun g => decide (g = x))

theorem build_loop3_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb) (groups6 : Slice U128) :
    ∀ (fuel : Nat) (ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (ok1 : Bool) (g6i : Usize) (acc6 : List U128),
      groups6.length - g6i.val ≤ fuel →
      g6i.val ≤ groups6.length →
      ip.host.groups6_len.val ≤ 8 →
      (∀ x, (ip.host.groups6.val.take ip.host.groups6_len.val).any (fun g => decide (g = x)) =
        acc6.any (fun g => decide (g = x))) →
      ∃ ip' ok', BuildLoop3Post mem groups6 ip ok1 g6i acc6 ip' ok'
  | 0, ip, ok1, g6i, acc6, hfuel, hle, hg6le, hmem => by
    have heq : g6i.val = groups6.length := by omega
    have hnot : ¬ (g6i < Slice.len groups6) := by scalar_tac
    have hdrop : groups6.val.drop g6i.val = [] := List.drop_eq_nil_iff.mpr (by rw [heq])
    refine ⟨ip, ok1,
        { run := by rw [Ip.build_loop3]; simp [hnot], reasm_eq := rfl, config_mtu := ⟨rfl, rfl⟩,
          v4_eq := rfl, v4_len_eq := rfl, v6_eq := rfl, v6_len_eq := rfl, limit_eq := rfl,
          limit4_eq := rfl, icmp_eq := rfl, routes4_len_eq := rfl, routes6_len_eq := rfl,
          now_eq := rfl, want_wake_eq := rfl, pmtu6_eq := rfl, groups4_len_eq := rfl,
          groups4_eq := rfl, groups6_len_le := hg6le, acquiring4_eq := rfl,
          joined := fun h => ⟨h, ?_, ?_⟩ }⟩
    · rw [hdrop]; intro _ hm; cases hm
    · rw [hdrop, List.append_nil]; exact hmem
  | fuel + 1, ip, ok1, g6i, acc6, hfuel, hle, hg6le, hmem => by
    by_cases hcond : ((g6i < Slice.len groups6) && ok1) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨hlt_s, hok1⟩ := hcond
      have hlt : g6i.val < groups6.length := by scalar_tac
      obtain ⟨grp, hidx, hgrp⟩ := ok_of_spec (Slice.index_usize_spec groups6 g6i hlt)
      obtain ⟨b, h', hhostPost⟩ :=
        host_join_group6_spec mem ip.host acc6 grp hg6le hmem
      have hjoin := hhostPost.run; have hc := hhostPost.config_mtu; have hv4 := hhostPost.v4_eq
      have hv4l := hhostPost.v4_len_eq; have hv6 := hhostPost.v6_eq
      have hv6l := hhostPost.v6_len_eq; have hlim := hhostPost.limit_eq
      have hlim4 := hhostPost.limit4_eq; have hicmp := hhostPost.icmp_eq
      have hr4l := hhostPost.routes4_len_eq; have hr6l := hhostPost.routes6_len_eq
      have hnow := hhostPost.now_eq; have hww := hhostPost.want_wake_eq
      have hpm := hhostPost.pmtu6_eq; have hg4l := hhostPost.groups4_len_eq
      have hg4 := hhostPost.groups4_eq; have hg6le' := hhostPost.groups6_len_le
      have hacquiring := hhostPost.acquiring4_eq; have hpost := hhostPost.joined
      obtain ⟨g61, hg61, hg61v⟩ := ok_of_spec
        (Usize.add_spec (x := g6i) (y := 1#usize) (by have := groups6.property; scalar_tac))
      have hg61_v : g61.val = g6i.val + 1 := by
        have h1 : (1#usize : Usize).val = 1 := rfl
        rw [hg61v, h1]
      let ok2 : Bool := if b then ok1 else false
      have hok2_ok : (if b then ok ok1 else ok false) = ok ok2 := by dsimp only [ok2]; cases b <;> rfl
      cases hb : b with
      | false =>
        have hok2_f : ok2 = false := by simp [ok2, hb]
        have hrun : Ip.build_loop3 mem groups6 ip ok1 g6i = ok ({ ip with host := h' }, false) := by
          rw [Ip.build_loop3]
          have hct : ((g6i < Slice.len groups6) && ok1) = true := by simp [hlt_s, hok1]
          change (if ((g6i < Slice.len groups6) && ok1) = true then _ else _) = _
          simp only [hct, ↓reduceIte]
          rw [hidx, bind_ok, bind_pair_ok hjoin]
          rw [hok2_ok, bind_ok, hok2_f, hg61, bind_ok]
          rw [Ip.build_loop3]
          change (if ((g61 < Slice.len groups6) && false) = true then _ else _) = _
          simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact ⟨{ ip with host := h' }, false,
            { run := hrun, reasm_eq := rfl, config_mtu := hc, v4_eq := hv4, v4_len_eq := hv4l,
              v6_eq := hv6, v6_len_eq := hv6l, limit_eq := hlim, limit4_eq := hlim4,
              icmp_eq := hicmp, routes4_len_eq := hr4l, routes6_len_eq := hr6l, now_eq := hnow,
              want_wake_eq := hww, pmtu6_eq := hpm, groups4_len_eq := hg4l, groups4_eq := hg4,
              groups6_len_le := hg6le', acquiring4_eq := hacquiring,
              joined := fun hc => Bool.noConfusion hc }⟩
      | true =>
        obtain ⟨hff, hsc2, hgne, hmem'⟩ := hpost hb
        obtain ⟨ip', ok', hloopPost⟩ :=
          build_loop3_spec mem groups6 fuel { ip with host := h' } ok2 g61 (acc6 ++ [grp])
            (by omega) (by omega) hg6le' hmem'
        have hloop := hloopPost.run; have hr' := hloopPost.reasm_eq
        have hc' := hloopPost.config_mtu; have hv4' := hloopPost.v4_eq
        have hv4l' := hloopPost.v4_len_eq; have hv6' := hloopPost.v6_eq
        have hv6l' := hloopPost.v6_len_eq; have hlim' := hloopPost.limit_eq
        have hlim4' := hloopPost.limit4_eq; have hicmp' := hloopPost.icmp_eq
        have hr4l' := hloopPost.routes4_len_eq; have hr6l' := hloopPost.routes6_len_eq
        have hnow' := hloopPost.now_eq; have hww' := hloopPost.want_wake_eq
        have hpm' := hloopPost.pmtu6_eq; have hg4l' := hloopPost.groups4_len_eq
        have hg4' := hloopPost.groups4_eq; have hg6le'' := hloopPost.groups6_len_le
        have hacquiring' := hloopPost.acquiring4_eq; have hpost' := hloopPost.joined
        have hrun : Ip.build_loop3 mem groups6 ip ok1 g6i = ok (ip', ok') := by
          rw [Ip.build_loop3]
          have hct : ((g6i < Slice.len groups6) && ok1) = true := by simp [hlt_s, hok1]
          change (if ((g6i < Slice.len groups6) && ok1) = true then _ else _) = _
          simp only [hct, ↓reduceIte]
          rw [hidx, bind_ok, bind_pair_ok hjoin]
          rw [hok2_ok, bind_ok, hg61, bind_ok, hloop]
        refine ⟨ip', ok',
            { run := hrun, reasm_eq := hr', config_mtu := ⟨hc'.1.trans hc.1, hc'.2.trans hc.2⟩,
              v4_eq := hv4'.trans hv4, v4_len_eq := hv4l'.trans hv4l, v6_eq := hv6'.trans hv6,
              v6_len_eq := hv6l'.trans hv6l, limit_eq := hlim'.trans hlim,
              limit4_eq := hlim4'.trans hlim4, icmp_eq := hicmp'.trans hicmp,
              routes4_len_eq := hr4l'.trans hr4l, routes6_len_eq := hr6l'.trans hr6l,
              now_eq := hnow'.trans hnow, want_wake_eq := hww'.trans hww,
              pmtu6_eq := hpm'.trans hpm, groups4_len_eq := hg4l'.trans hg4l,
              groups4_eq := hg4'.trans hg4, groups6_len_le := hg6le'',
              acquiring4_eq := hacquiring'.trans hacquiring, joined := fun hok' => ?_ }⟩
        obtain ⟨_, hrest_ok, hfin⟩ := hpost' hok'
        have hcons : grp :: groups6.val.drop g61.val = groups6.val.drop g6i.val := by
          rw [hg61_v, hgrp]; exact List.cons_getElem_drop_succ (h := hlt)
        refine ⟨hok1, fun g hg => ?_, fun x => ?_⟩
        · rw [← hcons, List.mem_cons] at hg
          rcases hg with rfl | htl
          · exact ⟨hff, hsc2, hgne⟩
          · exact hrest_ok g htl
        · rw [hfin x, List.append_assoc, List.singleton_append, hcons]
    · have hcf : ((g6i < Slice.len groups6) && ok1) = false := Bool.eq_false_iff.mpr hcond
      refine ⟨ip, ok1,
          { run := by
              rw [Ip.build_loop3]
              simp only [hcf, Bool.false_eq_true, ↓reduceIte],
            reasm_eq := rfl, config_mtu := ⟨rfl, rfl⟩, v4_eq := rfl, v4_len_eq := rfl, v6_eq := rfl,
            v6_len_eq := rfl, limit_eq := rfl, limit4_eq := rfl, icmp_eq := rfl,
            routes4_len_eq := rfl, routes6_len_eq := rfl, now_eq := rfl, want_wake_eq := rfl,
            pmtu6_eq := rfl, groups4_len_eq := rfl, groups4_eq := rfl, groups6_len_le := hg6le,
            acquiring4_eq := rfl, joined := fun hok1 => ⟨hok1, ?_, ?_⟩ }⟩
      · have hnot : ¬ (g6i < Slice.len groups6) := fun hlt => hcond (by simp [hlt, hok1])
        have hge : groups6.length ≤ g6i.val := by scalar_tac
        have hdrop : groups6.val.drop g6i.val = [] := List.drop_eq_nil_iff.mpr (by simpa [Slice.length] using hge)
        rw [hdrop]; intro _ hm; cases hm
      · have hnot : ¬ (g6i < Slice.len groups6) := fun hlt => hcond (by simp [hlt, hok1])
        have hge : groups6.length ≤ g6i.val := by scalar_tac
        have hdrop : groups6.val.drop g6i.val = [] := List.drop_eq_nil_iff.mpr (by simpa [Slice.length] using hge)
        rw [hdrop, List.append_nil]; exact hmem

end IpLayerBuild
