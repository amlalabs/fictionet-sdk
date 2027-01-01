import IpLayer.Lemmas.Host.HostJoinGroup6
import IpLayer.Lemmas.Redirect
import IpLayer.Top.InitialState
import IpLayer.Effect.Build

/-! # IP layer initialization (`Ip.build`) and initial recoverability

This file: `usize_add_ok_val`, `mem_of_any_eq`, and what a run of each of `Ip.build`'s four install loops gives (`build_add4_post`,
`build_add6_post`, `build_group4_post`, `build_group6_post`), read from its effect relation. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerBuild

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-! ## Helper lemmas for `Ip.build` -/

theorem usize_add_ok_val {x y z : Usize} (h : x + y = ok z) : z.val = x.val + y.val := by
  change UScalar.add x y = ok z at h
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt at h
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

theorem any_congr_of_mem_iff {α : Type} {l1 l2 : List α}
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

theorem hostOf_groups_congr (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (g4 g4' : List U32) (g6 g6' : List U128)
    (h4 : ∀ x, g4.any (fun g => decide (g = x)) = g4'.any (fun g => decide (g = x)))
    (h6 : ∀ x, g6.any (fun g => decide (g = x)) = g6'.any (fun g => decide (g = x))) :
    hostOf c e4 e6 g4 g6 = hostOf c e4 e6 g4' g6' := by
  have plain : RfcFormIpReading.ipHostOf c.gateway4 c.gateway6 c.hop_limit c.mtu c.reassembly_timeout_ms c.loopback
        (e4.map fun e => (e.address, e.«prefix»)) (e6.held.map fun e => (e.address, e.«prefix»)) g4 g6 =
      RfcFormIpReading.ipHostOf c.gateway4 c.gateway6 c.hop_limit c.mtu c.reassembly_timeout_ms c.loopback
        (e4.map fun e => (e.address, e.«prefix»)) (e6.held.map fun e => (e.address, e.«prefix»)) g4' g6' := by
    unfold RfcFormIpReading.ipHostOf
    congr 1
    · funext a
      congr 1
      exact any_congr_of_mem_iff (mem_of_any_eq h4) _
    · funext a
      congr 1
      exact any_congr_of_mem_iff (mem_of_any_eq h6) _
  unfold hostOf
  rw [plain]

/-- Where IP holds every address configured, as it does when it starts, `hostOf` is the plain
host of the addresses. -/
theorem hostOf_all_held (c : Config) (e4 : List Cidr4) (all : List Cidr6) (g4 : List U32) (g6 : List U128) :
    hostOf c e4 ⟨all, all, []⟩ g4 g6 =
      RfcFormIpReading.ipHostOf c.gateway4 c.gateway6 c.hop_limit c.mtu c.reassembly_timeout_ms c.loopback
        (e4.map fun e => (e.address, e.«prefix»)) (all.map fun e => (e.address, e.«prefix»)) g4 g6 := by
  have networks : (fun a => (Addresses6.networks ⟨all, all, []⟩).any fun e =>
      (BitVec.ofNat 128 (beNat a 0 16) &&& mask6Of e.«prefix».val) == (e.address.bv &&& mask6Of e.«prefix».val)) =
      fun a => (all.map fun e => (e.address, e.«prefix»)).any fun e =>
        (BitVec.ofNat 128 (beNat a 0 16) &&& mask6Of e.2.val) == (e.1.bv &&& mask6Of e.2.val) := by
    funext a
    simp only [Addresses6.networks, List.any_append, Bool.or_self, List.any_map, Function.comp_def]
  unfold hostOf
  rw [networks]
  rfl

/-- `ipHostAt` reads its groups only through membership. -/
theorem ipHostAt_groups_congr (hl : U8) (mtu : Usize) (rm : Nat) (lb : Bool)
    (e4 : List (U32 × U8)) (g4 g4' : List U32) (g6 g6' : List U128)
    (h4 : ∀ x, g4.any (fun g => decide (g = x)) = g4'.any (fun g => decide (g = x)))
    (h6 : ∀ x, g6.any (fun g => decide (g = x)) = g6'.any (fun g => decide (g = x)))
    (held : List (List UInt8 × Nat)) (router gateway4 : Option (List UInt8)) :
    RfcFormIpReading.ipHostAt hl mtu e4 g4 g6 held router gateway4 lb rm =
      RfcFormIpReading.ipHostAt hl mtu e4 g4' g6' held router gateway4 lb rm := by
  unfold RfcFormIpReading.ipHostAt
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

/-- What a run of the IPv4 address loop of `Ip.build` (`IpEffect.BuildAdd4Run`) from address `a4` on
gives: the IP `ip'` after and whether every address was added (`ok'`). -/
structure BuildAdd4Post
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (addrs4 : Slice Cidr4)
    (ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (ok1 : Bool) (a4 : Usize) (acc4 : List Cidr4)
    (ip' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (ok' : Bool) : Prop where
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
  reports_eq : ip'.host.reports = ip.host.reports
  now_eq : ip'.host.now = ip.host.now
  want_wake_eq : ip'.host.want_wake = ip.host.want_wake
  path_mtu_eq : pathMtuState ip'.host = pathMtuState ip.host
  groups4_len_eq : ip'.host.groups4_len = ip.host.groups4_len
  groups6_len_eq : ip'.host.groups6_len = ip.host.groups6_len
  groups4_eq : ip'.host.groups4 = ip.host.groups4
  groups6_eq : ip'.host.groups6 = ip.host.groups6
  ident4_eq : ip'.host.ident4 = ip.host.ident4
  ident6_eq : ip'.host.ident6 = ip.host.ident6
  acquiring4_eq : ip'.host.acquiring4 = ip.host.acquiring4
  /-- When the loop answers `true`, it was entered with `true` and the address arena reads back with
    the rest of the addresses appended. -/
  added : ok' = true → ok1 = true ∧
    ∃ s4', mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref ip'.host.v4 = ok s4' ∧
      ip'.host.v4_len.val ≤ s4'.length ∧
      s4'.val.take ip'.host.v4_len.val = acc4 ++ addrs4.val.drop a4.val

theorem build_add4_post
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (hlaws : MemLaws mem) {addrs4 : Slice Cidr4}
    {ip ip' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {ok1 ok' : Bool} {a4 : Usize}
    (run : IpEffect.BuildAdd4Run mem addrs4 ip ok1 a4 ip' ok') :
    ∀ (acc4 : List Cidr4),
      (∃ s4, mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref ip.host.v4 = ok s4 ∧
        ip.host.v4_len.val ≤ s4.length ∧ s4.val.take ip.host.v4_len.val = acc4) →
      BuildAdd4Post mem addrs4 ip ok1 a4 acc4 ip' ok' := by
  induction run with
  | @done ip ok1 i past =>
    intro acc4 haddr4
    refine { reasm_eq := rfl, config_mtu := ⟨rfl, rfl⟩, v6_eq := rfl, v6_len_eq := rfl,
             limit_eq := rfl, limit4_eq := rfl, icmp_eq := rfl, routes4_len_eq := rfl,
             routes6_len_eq := rfl, reports_eq := rfl, now_eq := rfl, want_wake_eq := rfl, path_mtu_eq := rfl,
             groups4_len_eq := rfl, groups6_len_eq := rfl, groups4_eq := rfl, groups6_eq := rfl,
             ident4_eq := rfl, ident6_eq := rfl, acquiring4_eq := rfl, added := fun hok => ⟨hok, ?_⟩ }
    have hnot : ¬ (i < Slice.len addrs4) := fun hlt => by simp [hlt, hok] at past
    have hge : addrs4.length ≤ i.val := by scalar_tac
    have hdrop : addrs4.val.drop i.val = [] := List.drop_eq_nil_iff.mpr (by simpa [Slice.length] using hge)
    rw [hdrop, List.append_nil]; exact haddr4
  | @step ip ipFinal h ok1 okFinal added i iNext c below entered index add next rest ih =>
    intro acc4 haddr4
    subst entered
    have hlt : i.val < addrs4.length := by scalar_tac
    obtain ⟨cidr, hcidr_ok, hcidr⟩ := ok_of_spec (Slice.index_usize_spec addrs4 i hlt)
    have hc : c = cidr := by rw [index, ok.injEq] at hcidr_ok; exact hcidr_ok
    subst hc
    obtain ⟨b, h', hostPost⟩ := host_add4_spec mem hlaws ip.host acc4 c haddr4
    have hsame := add.symm.trans hostPost.run
    simp only [ok.injEq, Prod.mk.injEq] at hsame
    obtain ⟨hb, hh⟩ := hsame
    subst hb hh
    cases added with
    | false =>
      cases rest with
      | done _ =>
        exact { reasm_eq := rfl, config_mtu := hostPost.config_mtu, v6_eq := hostPost.v6_eq,
                v6_len_eq := hostPost.v6_len_eq, limit_eq := hostPost.limit_eq,
                limit4_eq := hostPost.limit4_eq, icmp_eq := hostPost.icmp_eq,
                routes4_len_eq := hostPost.routes4_len_eq, routes6_len_eq := hostPost.routes6_len_eq, reports_eq := hostPost.reports_eq,
                now_eq := hostPost.now_eq, want_wake_eq := hostPost.want_wake_eq,
                path_mtu_eq := hostPost.path_mtu_eq, groups4_len_eq := hostPost.groups4_len_eq,
                groups6_len_eq := hostPost.groups6_len_eq, groups4_eq := hostPost.groups4_eq,
                groups6_eq := hostPost.groups6_eq, ident4_eq := hostPost.ident4_eq,
                ident6_eq := hostPost.ident6_eq,
                acquiring4_eq := hostPost.acquiring4_eq,
                added := fun hok => Bool.noConfusion hok }
      | step _ entered' _ _ _ _ => exact absurd entered' (by decide)
    | true =>
      have post := ih (acc4 ++ [c]) (hostPost.added rfl)
      refine { reasm_eq := post.reasm_eq,
               config_mtu := ⟨post.config_mtu.1.trans hostPost.config_mtu.1,
          post.config_mtu.2.trans hostPost.config_mtu.2⟩,
               v6_eq := post.v6_eq.trans hostPost.v6_eq, v6_len_eq := post.v6_len_eq.trans hostPost.v6_len_eq,
               limit_eq := post.limit_eq.trans hostPost.limit_eq,
               limit4_eq := post.limit4_eq.trans hostPost.limit4_eq,
               icmp_eq := post.icmp_eq.trans hostPost.icmp_eq,
               routes4_len_eq := post.routes4_len_eq.trans hostPost.routes4_len_eq,
               routes6_len_eq := post.routes6_len_eq.trans hostPost.routes6_len_eq, reports_eq := post.reports_eq.trans hostPost.reports_eq,
               now_eq := post.now_eq.trans hostPost.now_eq,
               want_wake_eq := post.want_wake_eq.trans hostPost.want_wake_eq,
               path_mtu_eq := post.path_mtu_eq.trans hostPost.path_mtu_eq,
               groups4_len_eq := post.groups4_len_eq.trans hostPost.groups4_len_eq,
               groups6_len_eq := post.groups6_len_eq.trans hostPost.groups6_len_eq,
               groups4_eq := post.groups4_eq.trans hostPost.groups4_eq,
               groups6_eq := post.groups6_eq.trans hostPost.groups6_eq,
               ident4_eq := post.ident4_eq.trans hostPost.ident4_eq,
               ident6_eq := post.ident6_eq.trans hostPost.ident6_eq,
               acquiring4_eq := post.acquiring4_eq.trans hostPost.acquiring4_eq,
               added := fun hok => ⟨rfl, ?_⟩ }
      obtain ⟨_, hfin⟩ := post.added hok
      have h1 : (1#usize : Usize).val = 1 := rfl
      have hnext : iNext.val = i.val + 1 := by rw [usize_add_ok_val next, h1]
      have hdrop_eq : acc4 ++ [c] ++ addrs4.val.drop iNext.val = acc4 ++ addrs4.val.drop i.val := by
        rw [List.append_assoc, hnext, hcidr]
        have hcons : addrs4.val[i.val]'hlt :: addrs4.val.drop (i.val + 1) = addrs4.val.drop i.val :=
          (List.cons_getElem_drop_succ (h := hlt))
        rw [List.singleton_append, hcons]
      rw [← hdrop_eq]; exact hfin

/-- What a run of the IPv6 address loop of `Ip.build` (`IpEffect.BuildAdd6Run`) from address `a6` on
gives: the IP `ip'` after and whether every address was added (`ok'`). -/
structure BuildAdd6Post
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (addrs6 : Slice Cidr6)
    (ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (ok1 : Bool) (a6 : Usize) (acc6 : List Cidr6)
    (ip' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (ok' : Bool) : Prop where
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
  reports_eq : ip'.host.reports = ip.host.reports
  now_eq : ip'.host.now = ip.host.now
  want_wake_eq : ip'.host.want_wake = ip.host.want_wake
  path_mtu_eq : pathMtuState ip'.host = pathMtuState ip.host
  groups4_len_eq : ip'.host.groups4_len = ip.host.groups4_len
  groups6_len_eq : ip'.host.groups6_len = ip.host.groups6_len
  groups4_eq : ip'.host.groups4 = ip.host.groups4
  groups6_eq : ip'.host.groups6 = ip.host.groups6
  ident4_eq : ip'.host.ident4 = ip.host.ident4
  ident6_eq : ip'.host.ident6 = ip.host.ident6
  acquiring4_eq : ip'.host.acquiring4 = ip.host.acquiring4
  /-- When the loop answers `true`, it was entered with `true` and the address arena reads back with
    the rest of the addresses appended. -/
  added : ok' = true → ok1 = true ∧
    ∃ s6', mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref ip'.host.v6 = ok s6' ∧
      ip'.host.v6_len.val ≤ s6'.length ∧
      s6'.val.take ip'.host.v6_len.val = acc6 ++ addrs6.val.drop a6.val

theorem build_add6_post
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (hlaws : MemLaws mem) {addrs6 : Slice Cidr6}
    {ip ip' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {ok1 ok' : Bool} {a6 : Usize}
    (run : IpEffect.BuildAdd6Run mem addrs6 ip ok1 a6 ip' ok') :
    ∀ (acc6 : List Cidr6),
      (∃ s6, mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref ip.host.v6 = ok s6 ∧
        ip.host.v6_len.val ≤ s6.length ∧ s6.val.take ip.host.v6_len.val = acc6) →
      BuildAdd6Post mem addrs6 ip ok1 a6 acc6 ip' ok' := by
  induction run with
  | @done ip ok1 i past =>
    intro acc6 haddr6
    refine { reasm_eq := rfl, config_mtu := ⟨rfl, rfl⟩, v4_eq := rfl, v4_len_eq := rfl,
             limit_eq := rfl, limit4_eq := rfl, icmp_eq := rfl, routes4_len_eq := rfl,
             routes6_len_eq := rfl, reports_eq := rfl, now_eq := rfl, want_wake_eq := rfl, path_mtu_eq := rfl,
             groups4_len_eq := rfl, groups6_len_eq := rfl, groups4_eq := rfl, groups6_eq := rfl,
             ident4_eq := rfl, ident6_eq := rfl, acquiring4_eq := rfl, added := fun hok => ⟨hok, ?_⟩ }
    have hnot : ¬ (i < Slice.len addrs6) := fun hlt => by simp [hlt, hok] at past
    have hge : addrs6.length ≤ i.val := by scalar_tac
    have hdrop : addrs6.val.drop i.val = [] := List.drop_eq_nil_iff.mpr (by simpa [Slice.length] using hge)
    rw [hdrop, List.append_nil]; exact haddr6
  | @step ip ipFinal h ok1 okFinal added i iNext c below entered index add next rest ih =>
    intro acc6 haddr6
    subst entered
    have hlt : i.val < addrs6.length := by scalar_tac
    obtain ⟨cidr, hcidr_ok, hcidr⟩ := ok_of_spec (Slice.index_usize_spec addrs6 i hlt)
    have hc : c = cidr := by rw [index, ok.injEq] at hcidr_ok; exact hcidr_ok
    subst hc
    obtain ⟨b, h', hostPost⟩ := host_add6_spec mem hlaws ip.host acc6 c haddr6
    have hsame := add.symm.trans hostPost.run
    simp only [ok.injEq, Prod.mk.injEq] at hsame
    obtain ⟨hb, hh⟩ := hsame
    subst hb hh
    cases added with
    | false =>
      cases rest with
      | done _ =>
        exact { reasm_eq := rfl, config_mtu := hostPost.config_mtu, v4_eq := hostPost.v4_eq,
                v4_len_eq := hostPost.v4_len_eq, limit_eq := hostPost.limit_eq,
                limit4_eq := hostPost.limit4_eq, icmp_eq := hostPost.icmp_eq,
                routes4_len_eq := hostPost.routes4_len_eq, routes6_len_eq := hostPost.routes6_len_eq, reports_eq := hostPost.reports_eq,
                now_eq := hostPost.now_eq, want_wake_eq := hostPost.want_wake_eq,
                path_mtu_eq := hostPost.path_mtu_eq, groups4_len_eq := hostPost.groups4_len_eq,
                groups6_len_eq := hostPost.groups6_len_eq, groups4_eq := hostPost.groups4_eq,
                groups6_eq := hostPost.groups6_eq, ident4_eq := hostPost.ident4_eq,
                ident6_eq := hostPost.ident6_eq,
                acquiring4_eq := hostPost.acquiring4_eq,
                added := fun hok => Bool.noConfusion hok }
      | step _ entered' _ _ _ _ => exact absurd entered' (by decide)
    | true =>
      have post := ih (acc6 ++ [c]) (hostPost.added rfl)
      refine { reasm_eq := post.reasm_eq,
               config_mtu := ⟨post.config_mtu.1.trans hostPost.config_mtu.1,
          post.config_mtu.2.trans hostPost.config_mtu.2⟩,
               v4_eq := post.v4_eq.trans hostPost.v4_eq, v4_len_eq := post.v4_len_eq.trans hostPost.v4_len_eq,
               limit_eq := post.limit_eq.trans hostPost.limit_eq,
               limit4_eq := post.limit4_eq.trans hostPost.limit4_eq,
               icmp_eq := post.icmp_eq.trans hostPost.icmp_eq,
               routes4_len_eq := post.routes4_len_eq.trans hostPost.routes4_len_eq,
               routes6_len_eq := post.routes6_len_eq.trans hostPost.routes6_len_eq, reports_eq := post.reports_eq.trans hostPost.reports_eq,
               now_eq := post.now_eq.trans hostPost.now_eq,
               want_wake_eq := post.want_wake_eq.trans hostPost.want_wake_eq,
               path_mtu_eq := post.path_mtu_eq.trans hostPost.path_mtu_eq,
               groups4_len_eq := post.groups4_len_eq.trans hostPost.groups4_len_eq,
               groups6_len_eq := post.groups6_len_eq.trans hostPost.groups6_len_eq,
               groups4_eq := post.groups4_eq.trans hostPost.groups4_eq,
               groups6_eq := post.groups6_eq.trans hostPost.groups6_eq,
               ident4_eq := post.ident4_eq.trans hostPost.ident4_eq,
               ident6_eq := post.ident6_eq.trans hostPost.ident6_eq,
               acquiring4_eq := post.acquiring4_eq.trans hostPost.acquiring4_eq,
               added := fun hok => ⟨rfl, ?_⟩ }
      obtain ⟨_, hfin⟩ := post.added hok
      have h1 : (1#usize : Usize).val = 1 := rfl
      have hnext : iNext.val = i.val + 1 := by rw [usize_add_ok_val next, h1]
      have hdrop_eq : acc6 ++ [c] ++ addrs6.val.drop iNext.val = acc6 ++ addrs6.val.drop i.val := by
        rw [List.append_assoc, hnext, hcidr]
        have hcons : addrs6.val[i.val]'hlt :: addrs6.val.drop (i.val + 1) = addrs6.val.drop i.val :=
          (List.cons_getElem_drop_succ (h := hlt))
        rw [List.singleton_append, hcons]
      rw [← hdrop_eq]; exact hfin

/-- What a run of the IPv4 group loop of `Ip.build` (`IpEffect.BuildGroup4Run`) from group `g4i` on
gives: the IP `ip'` after and whether every group was joined (`ok'`). -/
structure BuildGroup4Post
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (groups4 : Slice U32)
    (ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (ok1 : Bool) (g4i : Usize) (acc4 : List U32)
    (ip' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (ok' : Bool) : Prop where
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
  reports_eq : ip'.host.reports = ip.host.reports
  now_eq : ip'.host.now = ip.host.now
  want_wake_eq : ip'.host.want_wake = ip.host.want_wake
  path_mtu_eq : pathMtuState ip'.host = pathMtuState ip.host
  groups6_len_eq : ip'.host.groups6_len = ip.host.groups6_len
  groups6_eq : ip'.host.groups6 = ip.host.groups6
  /-- At most 8 IPv4 groups are joined. -/
  groups4_len_le : ip'.host.groups4_len.val ≤ 8
  ident4_eq : ip'.host.ident4 = ip.host.ident4
  ident6_eq : ip'.host.ident6 = ip.host.ident6
  acquiring4_eq : ip'.host.acquiring4 = ip.host.acquiring4
  /-- When the loop answers `true`, it was entered with `true`, the rest of the groups are
    reportable, and the group list reads back with them appended. -/
  joined : ok' = true → ok1 = true ∧
    (∀ g ∈ groups4.val.drop g4i.val, g.val / 2 ^ 28 = 14 ∧ g ≠ 0xe0000001#u32) ∧
    ∀ x, (ip'.host.groups4.val.take ip'.host.groups4_len.val).any (fun g => decide (g = x)) =
      (acc4 ++ groups4.val.drop g4i.val).any (fun g => decide (g = x))

theorem build_group4_post
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) {groups4 : Slice U32}
    {ip ip' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {ok1 ok' : Bool} {g4i : Usize}
    (run : IpEffect.BuildGroup4Run mem groups4 ip ok1 g4i ip' ok') :
    ∀ (acc4 : List U32),
      ip.host.groups4_len.val ≤ 8 →
      (∀ x, (ip.host.groups4.val.take ip.host.groups4_len.val).any (fun g => decide (g = x)) =
        acc4.any (fun g => decide (g = x))) →
      BuildGroup4Post mem groups4 ip ok1 g4i acc4 ip' ok' := by
  induction run with
  | @done ip ok1 i past =>
    intro acc4 hg4le hmem
    refine { reasm_eq := rfl, config_mtu := ⟨rfl, rfl⟩, v4_eq := rfl, v4_len_eq := rfl,
             v6_eq := rfl, v6_len_eq := rfl, limit_eq := rfl, limit4_eq := rfl, icmp_eq := rfl,
             routes4_len_eq := rfl, routes6_len_eq := rfl, reports_eq := rfl, now_eq := rfl, want_wake_eq := rfl,
             path_mtu_eq := rfl, groups6_len_eq := rfl, groups6_eq := rfl, groups4_len_le := hg4le,
             ident4_eq := rfl, ident6_eq := rfl, acquiring4_eq := rfl, joined := fun hok => ⟨hok, ?_, ?_⟩ }
    all_goals
      have hnot : ¬ (i < Slice.len groups4) := fun hlt => by simp [hlt, hok] at past
      have hge : groups4.length ≤ i.val := by scalar_tac
      have hdrop : groups4.val.drop i.val = [] :=
        List.drop_eq_nil_iff.mpr (by simpa [Slice.length] using hge)
    · rw [hdrop]; intro _ hm; cases hm
    · rw [hdrop, List.append_nil]; exact hmem
  | @step ip ipFinal h ok1 okFinal joined i iNext g below entered index join next rest ih =>
    intro acc4 hg4le hmem
    subst entered
    have hlt : i.val < groups4.length := by scalar_tac
    obtain ⟨grp, hgrp_ok, hgrp⟩ := ok_of_spec (Slice.index_usize_spec groups4 i hlt)
    have hg : g = grp := by rw [index, ok.injEq] at hgrp_ok; exact hgrp_ok
    subst hg
    have hostPost := host_join_group4_spec mem ip.host acc4 g hg4le hmem join
    cases joined with
    | false =>
      cases rest with
      | done _ =>
        exact { reasm_eq := rfl, config_mtu := hostPost.config_mtu, v4_eq := hostPost.v4_eq,
                v4_len_eq := hostPost.v4_len_eq, v6_eq := hostPost.v6_eq,
                v6_len_eq := hostPost.v6_len_eq, limit_eq := hostPost.limit_eq,
                limit4_eq := hostPost.limit4_eq, icmp_eq := hostPost.icmp_eq,
                routes4_len_eq := hostPost.routes4_len_eq, routes6_len_eq := hostPost.routes6_len_eq, reports_eq := hostPost.reports_eq,
                now_eq := hostPost.now_eq, want_wake_eq := hostPost.want_wake_eq,
                path_mtu_eq := hostPost.path_mtu_eq, groups6_len_eq := hostPost.groups6_len_eq,
                groups6_eq := hostPost.groups6_eq, groups4_len_le := hostPost.groups4_len_le,
                ident4_eq := hostPost.ident4_eq,
                ident6_eq := hostPost.ident6_eq,
                acquiring4_eq := hostPost.acquiring4_eq, joined := fun hok => Bool.noConfusion hok }
      | step _ entered' _ _ _ _ => exact absurd entered' (by decide)
    | true =>
      obtain ⟨hgd, hgne, hmem'⟩ := hostPost.joined rfl
      have post := ih (acc4 ++ [g]) hostPost.groups4_len_le hmem'
      refine { reasm_eq := post.reasm_eq,
               config_mtu := ⟨post.config_mtu.1.trans hostPost.config_mtu.1,
          post.config_mtu.2.trans hostPost.config_mtu.2⟩,
               v4_eq := post.v4_eq.trans hostPost.v4_eq, v4_len_eq := post.v4_len_eq.trans hostPost.v4_len_eq,
               v6_eq := post.v6_eq.trans hostPost.v6_eq, v6_len_eq := post.v6_len_eq.trans hostPost.v6_len_eq,
               limit_eq := post.limit_eq.trans hostPost.limit_eq,
               limit4_eq := post.limit4_eq.trans hostPost.limit4_eq,
               icmp_eq := post.icmp_eq.trans hostPost.icmp_eq,
               routes4_len_eq := post.routes4_len_eq.trans hostPost.routes4_len_eq,
               routes6_len_eq := post.routes6_len_eq.trans hostPost.routes6_len_eq, reports_eq := post.reports_eq.trans hostPost.reports_eq,
               now_eq := post.now_eq.trans hostPost.now_eq,
               want_wake_eq := post.want_wake_eq.trans hostPost.want_wake_eq,
               path_mtu_eq := post.path_mtu_eq.trans hostPost.path_mtu_eq,
               groups6_len_eq := post.groups6_len_eq.trans hostPost.groups6_len_eq,
               groups6_eq := post.groups6_eq.trans hostPost.groups6_eq,
               groups4_len_le := post.groups4_len_le,
               ident4_eq := post.ident4_eq.trans hostPost.ident4_eq,
               ident6_eq := post.ident6_eq.trans hostPost.ident6_eq,
               acquiring4_eq := post.acquiring4_eq.trans hostPost.acquiring4_eq,
               joined := fun hok => ?_ }
      obtain ⟨_, hrest_ok, hfin⟩ := post.joined hok
      have h1 : (1#usize : Usize).val = 1 := rfl
      have hnext : iNext.val = i.val + 1 := by rw [usize_add_ok_val next, h1]
      have hcons : g :: groups4.val.drop iNext.val = groups4.val.drop i.val := by
        rw [hnext, hgrp]; exact List.cons_getElem_drop_succ (h := hlt)
      refine ⟨rfl, fun g' hg' => ?_, fun x => ?_⟩
      · rw [← hcons, List.mem_cons] at hg'
        rcases hg' with rfl | htl
        · exact ⟨hgd, hgne⟩
        · exact hrest_ok g' htl
      · rw [hfin x, List.append_assoc, List.singleton_append, hcons]

/-- What a run of the IPv6 group loop of `Ip.build` (`IpEffect.BuildGroup6Run`) from group `g6i` on
gives: the IP `ip'` after and whether every group was joined (`ok'`). -/
structure BuildGroup6Post
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (groups6 : Slice U128)
    (ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (ok1 : Bool) (g6i : Usize) (acc6 : List U128)
    (ip' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (ok' : Bool) : Prop where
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
  reports_eq : ip'.host.reports = ip.host.reports
  now_eq : ip'.host.now = ip.host.now
  want_wake_eq : ip'.host.want_wake = ip.host.want_wake
  path_mtu_eq : pathMtuState ip'.host = pathMtuState ip.host
  groups4_len_eq : ip'.host.groups4_len = ip.host.groups4_len
  groups4_eq : ip'.host.groups4 = ip.host.groups4
  /-- At most 8 IPv6 groups are joined. -/
  groups6_len_le : ip'.host.groups6_len.val ≤ 8
  ident4_eq : ip'.host.ident4 = ip.host.ident4
  ident6_eq : ip'.host.ident6 = ip.host.ident6
  acquiring4_eq : ip'.host.acquiring4 = ip.host.acquiring4
  /-- When the loop answers `true`, it was entered with `true`, the rest of the groups are
    reportable, and the group list reads back with them appended. -/
  joined : ok' = true → ok1 = true ∧
    (∀ g ∈ groups6.val.drop g6i.val, g.val / 2 ^ 120 = 255 ∧ 2 ≤ (g.val / 2 ^ 112) % 16 ∧
      g ≠ mld.ALL_NODES ∧ 1280 ≤ ip.host.config.mtu.val) ∧
    ∀ x, (ip'.host.groups6.val.take ip'.host.groups6_len.val).any (fun g => decide (g = x)) =
      (acc6 ++ groups6.val.drop g6i.val).any (fun g => decide (g = x))

theorem build_group6_post
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) {groups6 : Slice U128}
    {ip ip' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {ok1 ok' : Bool} {g6i : Usize}
    (run : IpEffect.BuildGroup6Run mem groups6 ip ok1 g6i ip' ok') :
    ∀ (acc6 : List U128),
      ip.host.groups6_len.val ≤ 8 →
      (∀ x, (ip.host.groups6.val.take ip.host.groups6_len.val).any (fun g => decide (g = x)) =
        acc6.any (fun g => decide (g = x))) →
      BuildGroup6Post mem groups6 ip ok1 g6i acc6 ip' ok' := by
  induction run with
  | @done ip ok1 i past =>
    intro acc6 hg6le hmem
    refine { reasm_eq := rfl, config_mtu := ⟨rfl, rfl⟩, v4_eq := rfl, v4_len_eq := rfl,
             v6_eq := rfl, v6_len_eq := rfl, limit_eq := rfl, limit4_eq := rfl, icmp_eq := rfl,
             routes4_len_eq := rfl, routes6_len_eq := rfl, reports_eq := rfl, now_eq := rfl, want_wake_eq := rfl,
             path_mtu_eq := rfl, groups4_len_eq := rfl, groups4_eq := rfl, groups6_len_le := hg6le,
             ident4_eq := rfl, ident6_eq := rfl, acquiring4_eq := rfl, joined := fun hok => ⟨hok, ?_, ?_⟩ }
    all_goals
      have hnot : ¬ (i < Slice.len groups6) := fun hlt => by simp [hlt, hok] at past
      have hge : groups6.length ≤ i.val := by scalar_tac
      have hdrop : groups6.val.drop i.val = [] :=
        List.drop_eq_nil_iff.mpr (by simpa [Slice.length] using hge)
    · rw [hdrop]; intro _ hm; cases hm
    · rw [hdrop, List.append_nil]; exact hmem
  | @step ip ipFinal h ok1 okFinal joined i iNext g below entered index join next rest ih =>
    intro acc6 hg6le hmem
    subst entered
    have hlt : i.val < groups6.length := by scalar_tac
    obtain ⟨grp, hgrp_ok, hgrp⟩ := ok_of_spec (Slice.index_usize_spec groups6 i hlt)
    have hg : g = grp := by rw [index, ok.injEq] at hgrp_ok; exact hgrp_ok
    subst hg
    have hostPost := host_join_group6_spec mem ip.host acc6 g hg6le hmem join
    cases joined with
    | false =>
      cases rest with
      | done _ =>
        exact { reasm_eq := rfl, config_mtu := hostPost.config_mtu, v4_eq := hostPost.v4_eq,
                v4_len_eq := hostPost.v4_len_eq, v6_eq := hostPost.v6_eq,
                v6_len_eq := hostPost.v6_len_eq, limit_eq := hostPost.limit_eq,
                limit4_eq := hostPost.limit4_eq, icmp_eq := hostPost.icmp_eq,
                routes4_len_eq := hostPost.routes4_len_eq, routes6_len_eq := hostPost.routes6_len_eq, reports_eq := hostPost.reports_eq,
                now_eq := hostPost.now_eq, want_wake_eq := hostPost.want_wake_eq,
                path_mtu_eq := hostPost.path_mtu_eq, groups4_len_eq := hostPost.groups4_len_eq,
                groups4_eq := hostPost.groups4_eq, groups6_len_le := hostPost.groups6_len_le,
                ident4_eq := hostPost.ident4_eq,
                ident6_eq := hostPost.ident6_eq,
                acquiring4_eq := hostPost.acquiring4_eq, joined := fun hok => Bool.noConfusion hok }
      | step _ entered' _ _ _ _ => exact absurd entered' (by decide)
    | true =>
      obtain ⟨hff, hsc2, hgne, large, hmem'⟩ := hostPost.joined rfl
      have post := ih (acc6 ++ [g]) hostPost.groups6_len_le hmem'
      refine { reasm_eq := post.reasm_eq,
               config_mtu := ⟨post.config_mtu.1.trans hostPost.config_mtu.1,
          post.config_mtu.2.trans hostPost.config_mtu.2⟩,
               v4_eq := post.v4_eq.trans hostPost.v4_eq, v4_len_eq := post.v4_len_eq.trans hostPost.v4_len_eq,
               v6_eq := post.v6_eq.trans hostPost.v6_eq, v6_len_eq := post.v6_len_eq.trans hostPost.v6_len_eq,
               limit_eq := post.limit_eq.trans hostPost.limit_eq,
               limit4_eq := post.limit4_eq.trans hostPost.limit4_eq,
               icmp_eq := post.icmp_eq.trans hostPost.icmp_eq,
               routes4_len_eq := post.routes4_len_eq.trans hostPost.routes4_len_eq,
               routes6_len_eq := post.routes6_len_eq.trans hostPost.routes6_len_eq, reports_eq := post.reports_eq.trans hostPost.reports_eq,
               now_eq := post.now_eq.trans hostPost.now_eq,
               want_wake_eq := post.want_wake_eq.trans hostPost.want_wake_eq,
               path_mtu_eq := post.path_mtu_eq.trans hostPost.path_mtu_eq,
               groups4_len_eq := post.groups4_len_eq.trans hostPost.groups4_len_eq,
               groups4_eq := post.groups4_eq.trans hostPost.groups4_eq,
               groups6_len_le := post.groups6_len_le,
               ident4_eq := post.ident4_eq.trans hostPost.ident4_eq,
               ident6_eq := post.ident6_eq.trans hostPost.ident6_eq,
               acquiring4_eq := post.acquiring4_eq.trans hostPost.acquiring4_eq,
               joined := fun hok => ?_ }
      obtain ⟨_, hrest_ok, hfin⟩ := post.joined hok
      have h1 : (1#usize : Usize).val = 1 := rfl
      have hnext : iNext.val = i.val + 1 := by rw [usize_add_ok_val next, h1]
      have hcons : g :: groups6.val.drop iNext.val = groups6.val.drop i.val := by
        rw [hnext, hgrp]; exact List.cons_getElem_drop_succ (h := hlt)
      refine ⟨rfl, fun g' hg' => ?_, fun x => ?_⟩
      · rw [← hcons, List.mem_cons] at hg'
        rcases hg' with rfl | htl
        · exact ⟨hff, hsc2, hgne, large⟩
        · have := hrest_ok g' htl
          rwa [hostPost.config_mtu.1] at this
      · rw [hfin x, List.append_assoc, List.singleton_append, hcons]

end IpLayerBuild
