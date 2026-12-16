import IpLayer.Lemmas.Host.TakenSource4
import IpLayer.Lemmas.Host.BroadcastHop4
import IpLayer.Lemmas.SpecFields.HostPaths
import IpLayer.Lemmas.Pmtu

/-! # The IP layer's host configuration and routing, in `rfc/ip`'s terms

This file: `hostOf_mask4`, `is_direct4_taken_spec`, `is_direct4_spec`, `redirOf`, `PathsInv`, `pathsInv_initial`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerHost

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
export Machines (callNow call_time_eq callNow_val callNow_of_lt)

theorem hostOf_mask4 (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) (a : List UInt8) :
    (hostOf c e4 e6 g4 g6).mask4 a =
      match e4.find? (fun e => a == natBytes 4 e.address.val) with
      | some e => maskOf e.«prefix».val
      | none => BitVec.allOnes 32 := by
  unfold hostOf RfcFormIpReading.ipHostOf
  dsimp only
  induction e4 with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.find?_cons]
    cases a == natBytes 4 x.address.val with
    | true => rfl
    | false => exact ih

/-- On-link from any source: by RFC 1122 for an address the host holds, and by
`takenDirect4` for one it only takes in. -/
theorem is_direct4_taken_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s4 : Slice Cidr4)
    (href : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref h.v4 = ok s4)
    (hle : h.v4_len.val ≤ s4.length) (src dst : U32) {taken : Bool}
    (ours : v4.Host.any_ip_ours4 mem h src = ok taken) :
    Host.is_direct4 mem h src dst ⦃ b =>
      b = (direct4 (hostOf h.config (s4.val.take h.v4_len.val) e6 g4 g6)
            (natBytes 4 src.val) (natBytes 4 dst.val) ||
          (taken && takenDirect4 (s4.val.take h.v4_len.val) src dst)) ⦄ := by
  set e4 := s4.val.take h.v4_len.val
  set cfg := hostOf h.config e4 e6 g4 g6
  have hls : linkLocal4 (natBytes 4 src.val) = decide (src.val / 2 ^ 16 = 0xa9fe) :=
    linkLocal4_natBytes src
  have hld : linkLocal4 (natBytes 4 dst.val) = decide (dst.val / 2 ^ 16 = 0xa9fe) :=
    linkLocal4_natBytes dst
  have hlim : limited4 (natBytes 4 dst.val) = decide (dst = core.num.U32.MAX) := by
    have e : ([255, 255, 255, 255] : List UInt8) = natBytes 4 4294967295 := by decide
    rw [limited4, e, Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h1; exact UScalar.eq_of_val_eq (by rw [natBytes4_inj _ _ (u32_lt _) (by norm_num) h1]; rfl)
    · intro h1; rw [h1]; rfl
  have hz4 : zero4 (natBytes 4 dst.val) = decide (dst = 0#u32) := by
    have e : ([0, 0, 0, 0] : List UInt8) = natBytes 4 0 := by decide
    rw [zero4, e, Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h1; exact UScalar.eq_of_val_eq (by rw [natBytes4_inj _ _ (u32_lt _) (by norm_num) h1]; rfl)
    · intro h1; rw [h1]; rfl
  have hmc4 : multicast4 (natBytes 4 dst.val) = decide (dst.val / 2 ^ 28 = 14) := by
    rw [multicast4, byte0_natBytes4 _ (u32_lt _), Bool.eq_iff_iff]
    simp only [beq_iff_eq, decide_eq_true_eq]; omega
  have hbc4 : cfg.broadcast4 (natBytes 4 dst.val) =
      e4.any (fun e => decide (e.«prefix».val < 31) && decide (directed e = dst.bv)) := by
    rw [hostOf_broadcast4]
    apply List.any_congr rfl
    intro e
    congr 1
    rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h1
      have hv := natBytes4_inj _ _ (u32_lt dst) (BitVec.isLt (directed e)) h1
      exact BitVec.eq_of_toNat_eq hv.symm
    · intro h1; rw [h1]; rfl
  have hbe32 : ∀ x : U32, be32 (natBytes 4 x.val) 0 = x.val := by
    intro x
    unfold be32
    rw [beNat_natBytes]
    have := u32_lt x
    exact Nat.mod_eq_of_lt (by omega)
  have hland : ∀ (x : U32) (m : BitVec 32), x.val.land m.toNat = (x.bv &&& m).toNat := by
    intro x m; rw [BitVec.toNat_and]; rfl
  have hsameNet : (cfg.local4 (natBytes 4 src.val) && sameNet4 cfg (natBytes 4 src.val) (natBytes 4 dst.val)) =
      match e4.find? (fun e => decide (e.address = src)) with
      | some e => decide ((e.address.bv &&& maskOf e.«prefix».val) = (dst.bv &&& maskOf e.«prefix».val))
      | none => false := by
    have hfind : e4.find? (fun e => natBytes 4 src.val == natBytes 4 e.address.val) =
        e4.find? (fun e => decide (e.address = src)) := by
      congr 1; funext e
      rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq]
      constructor
      · intro h1; exact (UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) h1)).symm
      · intro h1; rw [h1]
    unfold sameNet4
    rw [hostOf_local4, hostOf_mask4, hfind, hbe32, hbe32]
    cases hf : e4.find? (fun e => decide (e.address = src)) with
    | none =>
      have hna : e4.any (fun e => natBytes 4 src.val == natBytes 4 e.address.val) = false := by
        rw [List.any_eq_false]
        intro e he
        rw [List.find?_eq_none] at hf
        have hne := hf e he
        simp only [decide_eq_true_eq] at hne
        simp only [beq_iff_eq]
        intro h1; exact hne (UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) h1)).symm
      simp [hna]
    | some e =>
      have hmem := List.mem_of_find?_eq_some hf
      have hpred := List.find?_some hf
      simp only [decide_eq_true_eq] at hpred
      have ha : e4.any (fun x => natBytes 4 src.val == natBytes 4 x.address.val) = true := by
        rw [List.any_eq_true]; exact ⟨e, hmem, by rw [hpred]; exact beq_self_eq_true _⟩
      rw [ha, Bool.true_and, hland, hland, ← hpred, Bool.eq_iff_iff]
      simp only [beq_iff_eq, decide_eq_true_eq]
      exact ⟨fun h1 => BitVec.eq_of_toNat_eq h1.symm, fun h1 => congrArg BitVec.toNat h1.symm⟩
  have hdirect_eq : direct4 cfg (natBytes 4 src.val) (natBytes 4 dst.val) =
      (decide (src.val / 2 ^ 16 = 0xa9fe) || decide (dst.val / 2 ^ 16 = 0xa9fe) ||
       decide (dst = core.num.U32.MAX) || decide (dst = 0#u32) || decide (dst.val / 2 ^ 28 = 14) ||
       isDirect4Loop src dst false e4) := by
    unfold direct4 connected4 broadcastTo4
    rw [hls, hld, hlim, hz4, hmc4, hbc4, hsameNet, isDirect4Loop_eq]
    simp only [Bool.not_false, Bool.true_and]
    cases decide (src.val / 2 ^ 16 = 0xa9fe) <;>
    cases decide (dst.val / 2 ^ 16 = 0xa9fe) <;>
    cases decide (dst = core.num.U32.MAX) <;>
    cases decide (dst = 0#u32) <;>
    cases decide (dst.val / 2 ^ 28 = 14) <;>
    cases e4.any (fun e => decide (e.«prefix».val < 31) && decide (directed e = dst.bv)) <;>
    simp only [Bool.false_or, Bool.or_false, Bool.true_or, Bool.or_true]
    rfl
  rw [hdirect_eq]
  unfold Host.is_direct4
  step as ⟨shs, hshs⟩
  step as ⟨shd, hshd⟩
  step as ⟨shm, hshm⟩
  have hshs_eq : (shs = 43518#u32) ↔ src.val / 2 ^ 16 = 0xa9fe := by
    have : shs.val = src.val / 2 ^ 16 := by rw [hshs, Nat.shiftRight_eq_div_pow]
    constructor
    · intro h1; rw [← this, h1]; rfl
    · intro h1; exact UScalar.eq_of_val_eq (by rw [this, h1]; rfl)
  have hshd_eq : (shd = 43518#u32) ↔ dst.val / 2 ^ 16 = 0xa9fe := by
    have : shd.val = dst.val / 2 ^ 16 := by rw [hshd, Nat.shiftRight_eq_div_pow]
    constructor
    · intro h1; rw [← this, h1]; rfl
    · intro h1; exact UScalar.eq_of_val_eq (by rw [this, h1]; rfl)
  have hshm_eq : (shm = 14#u32) ↔ dst.val / 2 ^ 28 = 14 := by
    have : shm.val = dst.val / 2 ^ 28 := by rw [hshm, Nat.shiftRight_eq_div_pow]
    constructor
    · intro h1; rw [← this, h1]; rfl
    · intro h1; exact UScalar.eq_of_val_eq (by rw [this, h1]; rfl)
  have hcond_eq :
      ((((decide (shs = 43518#u32) || decide (shd = 43518#u32)) ||
         decide (dst = core.num.U32.MAX)) || decide (dst = 0#u32)) || decide (shm = 14#u32)) =
      (decide (src.val / 2 ^ 16 = 0xa9fe) || decide (dst.val / 2 ^ 16 = 0xa9fe) ||
       decide (dst = core.num.U32.MAX) || decide (dst = 0#u32) || decide (dst.val / 2 ^ 28 = 14)) := by
    simp [hshs_eq, hshd_eq, hshm_eq]
  by_cases hfast : ((((decide (shs = 43518#u32) || decide (shd = 43518#u32)) ||
      decide (dst = core.num.U32.MAX)) || decide (dst = 0#u32)) || decide (shm = 14#u32)) = true
  · have hfast_rhs : (decide (src.val / 2 ^ 16 = 0xa9fe) || decide (dst.val / 2 ^ 16 = 0xa9fe) ||
        decide (dst = core.num.U32.MAX) || decide (dst = 0#u32) || decide (dst.val / 2 ^ 28 = 14)) = true :=
      hcond_eq ▸ hfast
    simp only [hfast, ↓reduceIte, hfast_rhs, Bool.true_or, WP.spec_ok]
  · have hfast_f : ((((decide (shs = 43518#u32) || decide (shd = 43518#u32)) ||
        decide (dst = core.num.U32.MAX)) || decide (dst = 0#u32)) || decide (shm = 14#u32)) = false :=
      Bool.eq_false_iff.mpr hfast
    have hfast_rhs : (decide (src.val / 2 ^ 16 = 0xa9fe) || decide (dst.val / 2 ^ 16 = 0xa9fe) ||
        decide (dst = core.num.U32.MAX) || decide (dst = 0#u32) || decide (dst.val / 2 ^ 28 = 14)) = false :=
      hcond_eq ▸ hfast_f
    simp only [hfast, hfast_rhs, Bool.false_or, href, bind_ok]
    obtain ⟨own, loopRun, meaning⟩ := ok_of_spec
      (is_direct4_loop_spec h.v4_len src dst s4 hle h.v4_len.val 0#usize false false (by simp))
    have same : own = isDirect4Loop src dst false e4 := by simpa [e4] using meaning
    obtain ⟨held, holds, heldIs⟩ := ok_of_spec (holds4_spec mem h s4 href hle src)
    obtain ⟨near, net, nearIs⟩ := ok_of_spec (on_arrival_net_eq mem h s4 href hle dst)
    change held = e4.any _ at heldIs
    change near = onNet4 e4 dst at nearIs
    simp only [Bool.false_eq_true, ↓reduceIte, loopRun, bind_ok, ours, holds, net]
    rw [← same]
    unfold takenDirect4
    rw [← heldIs, ← nearIs]
    cases own <;> cases taken <;> cases held <;> by_cases itself : src = dst <;>
      simp [itself, WP.spec_ok]

/-- From an address the host holds, or with `any_ip` not taking it in, on-link
is RFC 1122's rule. -/
theorem is_direct4_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s4 : Slice Cidr4)
    (href : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref h.v4 = ok s4)
    (hle : h.v4_len.val ≤ s4.length) (src dst : U32) (own : OwnSource4 mem h src) :
    Host.is_direct4 mem h src dst ⦃ b =>
      b = direct4 (hostOf h.config (s4.val.take h.v4_len.val) e6 g4 g6)
            (natBytes 4 src.val) (natBytes 4 dst.val) ⦄ := by
  obtain ⟨taken, ours, held⟩ := own
  apply WP.spec_mono (is_direct4_taken_spec mem h e6 g4 g6 s4 href hle src dst ours)
  intro b meaning
  rw [meaning]
  cases taken with
  | false => simp
  | true =>
    obtain ⟨b', run, value⟩ := ok_of_spec (holds4_spec mem h s4 href hle src)
    rw [held rfl] at run
    rw [← Library.ok_inj run] at value
    simp [takenDirect4, ← value]

/-! ## 1-entry Redirect cache, `PathsInv`, and unconditional `FirstHop` -/

/-- The 1-entry IPv4 Redirect cache extracted from `Host`. -/
def redirOf
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Option (U32 × U32 × U8 × U32) :=
  if h.redirect4_set then some (h.redirect4_src, h.redirect4_dst, h.redirect4_tos, h.redirect4_gw)
  else none

/-- Routing state invariant: no failed gateways, PMTU records only for IPv6 paths within the link MTU (`PmtuShape`), every cached
route entry names either the active 1-entry IPv4 Redirect cache or the host's
configured nonzero default gateway, and when a Redirect entry is active it is
present as the first matching route in `st.routes`. -/
def PathsInv (c : Config) (redir : Option (U32 × U32 × U8 × U32)) (st : HostPaths) : Prop :=
  st.failed = [] ∧ IpLayerPmtu.PmtuShape c.mtu.val st.paths ∧
  (∀ e ∈ st.routes,
    (e.key.ipv6 = true → c.gateway6 ≠ 0#u128 ∧ e.gateway = natBytes 16 c.gateway6.val) ∧
    (e.key.ipv6 = false →
      (∃ rs rd rt rg, redir = some (rs, rd, rt, rg) ∧
        e.key = ⟨false, natBytes 4 rs.val, natBytes 4 rd.val, rt.val⟩ ∧
        e.gateway = natBytes 4 rg.val) ∨
      (c.gateway4 ≠ 0#u32 ∧ e.gateway = natBytes 4 c.gateway4.val))) ∧
  (∀ rs rd rt rg, redir = some (rs, rd, rt, rg) →
    c.gateway4 ≠ 0#u32 ∧
    st.route ⟨false, natBytes 4 rs.val, natBytes 4 rd.val, rt.val⟩ =
      some ⟨⟨false, natBytes 4 rs.val, natBytes 4 rd.val, rt.val⟩, natBytes 4 rg.val⟩)

/-- The redirect a cached IPv4 route entry `e` came from (`PathsInv`), by name. -/
structure RedirectRoute (redir : Option (U32 × U32 × U8 × U32)) (e : RouteEntry) : Type where
  rs : U32
  rd : U32
  rt : U8
  rg : U32
  redir_eq : redir = some (rs, rd, rt, rg)
  key_eq : e.key = ⟨false, natBytes 4 rs.val, natBytes 4 rd.val, rt.val⟩
  gateway_eq : e.gateway = natBytes 4 rg.val

/-- The redirect of a cached IPv4 route entry, read by name. -/
theorem redirect_route {redir : Option (U32 × U32 × U8 × U32)} {e : RouteEntry}
    (h : ∃ rs rd rt rg, redir = some (rs, rd, rt, rg) ∧
      e.key = ⟨false, natBytes 4 rs.val, natBytes 4 rd.val, rt.val⟩ ∧
      e.gateway = natBytes 4 rg.val) :
    Nonempty (RedirectRoute redir e) := by
  obtain ⟨rs, rd, rt, rg, redir_eq, key_eq, gateway_eq⟩ := h
  exact ⟨{ rs := rs, rd := rd, rt := rt, rg := rg, redir_eq := redir_eq, key_eq := key_eq,
           gateway_eq := gateway_eq }⟩

/-- The redirect of a cached IPv4 route entry, from its named facts. -/
theorem RedirectRoute.spec {redir : Option (U32 × U32 × U8 × U32)} {e : RouteEntry}
    (h : RedirectRoute redir e) :
    ∃ rs rd rt rg, redir = some (rs, rd, rt, rg) ∧
      e.key = ⟨false, natBytes 4 rs.val, natBytes 4 rd.val, rt.val⟩ ∧
      e.gateway = natBytes 4 rg.val :=
  ⟨h.rs, h.rd, h.rt, h.rg, h.redir_eq, h.key_eq, h.gateway_eq⟩

theorem pathsInv_initial (c : Config) (st : HostPaths) (h : st.Initial) :
    PathsInv c none st := by
  obtain ⟨hr, hf, _, hp⟩ := h
  exact ⟨hf, by rw [hp]; exact IpLayerPmtu.shape_nil _, fun e he => by simp [hr] at he, fun _ _ _ _ hc => by cases hc⟩

/-- Reset the IPv6 route entries after changing its default gateway.
IPv4 lookups, including the current Redirect, and learned PMTU are retained. -/
theorem pathsInv_reconfigure6 (c : Config) (gateway : U128)
    (redir : Option (U32 × U32 × U8 × U32)) (st : HostPaths) (valid : PathsInv c redir st) :
    PathsInv { c with gateway6 := gateway } redir
      { st with routes := st.routes.filter (fun e => !e.key.ipv6) } := by
  obtain ⟨failed, pmtu, routes, redirect⟩ := valid
  refine ⟨failed, pmtu, ?_, ?_⟩
  · intro entry member
    obtain ⟨original, kept⟩ := List.mem_filter.mp member
    have ipv4 : entry.key.ipv6 = false := by simpa using kept
    refine ⟨fun family => ?_, fun family => (routes entry original).2 family⟩
    rw [ipv4] at family
    cases family
  · intro source destination tos hop option
    obtain ⟨gateway4, lookup⟩ := redirect source destination tos hop option
    refine ⟨gateway4, ?_⟩
    let key : PathKey := ⟨false, natBytes 4 source.val, natBytes 4 destination.val, tos.val⟩
    have retained (rows : List RouteEntry) :
        (rows.filter (fun e => !e.key.ipv6)).find? (fun e => decide (e.key = key)) =
          rows.find? (fun e => decide (e.key = key)) := by
      induction rows with
      | nil => rfl
      | cons row rest ih =>
        by_cases same : row.key = key
        · simp [same, key]
        · cases family : row.key.ipv6 <;> simp [same, family, ih]
    change (st.routes.filter fun e => !e.key.ipv6).find? (fun e => decide (e.key = key)) = _
    rw [retained]
    exact lookup


/-- Pure model of `Host.next_hop4_for_at` (with `routes4_len = 0`). -/
def hop4For (c : Config) (e4 : List Cidr4) (redir : Option (U32 × U32 × U8 × U32))
    (src dst : U32) (tos : U8) : Option U32 :=
  if direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) then some dst
  else
    match redir with
    | some (rs, rd, rt, rg) =>
      if rs = src ∧ rd = dst ∧ rt = tos then gatewayHop4 e4 rg
      else if c.gateway4 = 0#u32 then none else gatewayHop4 e4 c.gateway4
    | none => if c.gateway4 = 0#u32 then none else gatewayHop4 e4 c.gateway4

theorem direct4_indep (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) (src dst : List UInt8) :
    direct4 (hostOf c e4 e6 g4 g6) src dst = direct4 (hostOf c e4 [] [] []) src dst := by
  unfold direct4 connected4 sameNet4 broadcastTo4
  simp only [hostOf_local4, hostOf_broadcast4, hostOf_mask4]

theorem next_hop4_for_at_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (s4 : Slice Cidr4)
    (href : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref h.v4 = ok s4)
    (hle : h.v4_len.val ≤ s4.length) (hr4 : h.routes4_len = 0#usize)
    (src dst : U32) (tos : U8) (now : U64) (own : OwnSource4 mem h src) :
    Host.next_hop4_for_at mem h src dst tos now ⦃ r =>
      r = hop4For h.config (s4.val.take h.v4_len.val) (redirOf h) src dst tos ⦄ := by
  unfold Host.next_hop4_for_at hop4For redirOf
  step with is_direct4_spec mem h [] [] [] s4 href hle src dst own as ⟨b, hb⟩
  rw [← hb]
  have hgw := gateway4_hop_spec mem h s4 href hle
  cases b with
  | true => simp [WP.spec_ok]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hr0 : ¬ (h.routes4_len > 0#usize) := by rw [hr4]; scalar_tac
    cases hset : h.redirect4_set with
    | false =>
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, hr0]
      by_cases hg : h.config.gateway4 = 0#u32
      · simp [hg, WP.spec_ok]
      · simp only [hg, ↓reduceIte]
        exact hgw _
    | true =>
      simp only [Bool.true_and, ↓reduceIte, hr0]
      by_cases hmatch : h.redirect4_src = src ∧ h.redirect4_dst = dst ∧ h.redirect4_tos = tos
      · obtain ⟨h1, h2, h3⟩ := hmatch
        simp only [h1, h2, h3, decide_true, Bool.and_self, ↓reduceIte, and_self]
        exact hgw _
      · have hnot : ¬ (decide (h.redirect4_src = src) && decide (h.redirect4_dst = dst) &&
            decide (h.redirect4_tos = tos)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; tauto
        simp only [hnot, ↓reduceIte, hmatch]
        by_cases hg : h.config.gateway4 = 0#u32
        · simp [hg, WP.spec_ok]
        · simp only [hg, ↓reduceIte]
          exact hgw _

theorem next_hop4_for_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (s4 : Slice Cidr4)
    (href : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref h.v4 = ok s4)
    (hle : h.v4_len.val ≤ s4.length) (hr4 : h.routes4_len = 0#usize)
    (src dst : U32) (tos : U8) (own : OwnSource4 mem h src) :
    Host.next_hop4_for mem h src dst tos ⦃ r =>
      r = (hop4For h.config (s4.val.take h.v4_len.val) (redirOf h) src dst tos).map
        (fun y => .V4 (core.num.U32.to_be_bytes y)) ⦄ := by
  unfold Host.next_hop4_for
  step with next_hop4_for_at_spec mem h s4 href hle hr4 src dst tos h.now own as ⟨o, ho⟩
  rw [← ho]
  cases o with
  | none => simp [WP.spec_ok]
  | some hop => simp only [(addrOf_v4 hop).1, bind_ok, WP.spec_ok, Option.map_some]

/-- **Unconditional IPv4 `FirstHop` + `CacheAfterSend`** for ALL `src`, `dst`, `tos`
and any `PathsInv` state (including active 1-entry Redirect cache)! -/
theorem firstHop4_of_hop4For (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) (redir : Option (U32 × U32 × U8 × U32)) (st : HostPaths)
    (hp : PathsInv c redir st) (src dst : U32) (tos : U8) :
    let k : PathKey := ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩
    match hop4For c e4 redir src dst tos with
    | some y =>
      FirstHop (hostOf c e4 e6 g4 g6) st k (natBytes 4 y.val) ∧
        ∃ st', CacheAfterSend (hostOf c e4 e6 g4 g6) st k (natBytes 4 y.val) st' ∧
          PathsInv c redir st'
    | none => ¬ ∃ hop, FirstHop (hostOf c e4 e6 g4 g6) st k hop := by
  obtain ⟨hf, hpa, hrt, hred⟩ := hp
  intro k
  unfold hop4For
  have hd_eq : direct (hostOf c e4 e6 g4 g6) false (natBytes 4 src.val) (natBytes 4 dst.val) =
      direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) := by
    simp only [direct]; exact direct4_indep c e4 e6 g4 g6 _ _
  have hrep : ∀ g, ¬ Replaceable (hostOf c e4 e6 g4 g6) st false g := by
    intro g hr; unfold Replaceable at hr; rw [hf] at hr; exact List.not_mem_nil hr.2.1
  by_cases hdir : direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) = true
  · have hdt : direct (hostOf c e4 e6 g4 g6) false (natBytes 4 src.val) (natBytes 4 dst.val) = true :=
      hd_eq.trans hdir
    simp only [hdir, ↓reduceIte]
    exact ⟨FirstHop.onLink hdt, st,
      CacheAfterSendFields.spec { failed_eq := rfl, positive_eq := rfl, paths_eq := rfl,
                                  routes_from := fun _ h => Or.inl h,
                                  route_cached := fun h => by rw [hdt] at h; exact Bool.noConfusion h },
      (⟨hf, hpa, hrt, hred⟩ : PathsInv c redir st)⟩
  · have hdf_b : direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) = false :=
      Bool.eq_false_iff.mpr hdir
    have hdf : direct (hostOf c e4 e6 g4 g6) false (natBytes 4 src.val) (natBytes 4 dst.val) = false :=
      hd_eq.trans hdf_b
    simp only [hdf_b, Bool.false_eq_true, ↓reduceIte]
    -- Helper for the non-redirect (default gateway) case
    have hdefault :
        (∀ rs rd rt rg, redir = some (rs, rd, rt, rg) → ¬ (rs = src ∧ rd = dst ∧ rt = tos)) →
        match (if c.gateway4 = 0#u32 then none else gatewayHop4 e4 c.gateway4) with
        | some y =>
          FirstHop (hostOf c e4 e6 g4 g6) st k (natBytes 4 y.val) ∧
            ∃ st', CacheAfterSend (hostOf c e4 e6 g4 g6) st k (natBytes 4 y.val) st' ∧
              PathsInv c redir st'
        | none => ¬ ∃ hop, FirstHop (hostOf c e4 e6 g4 g6) st k hop := by
      intro hno_red
      have hkey_ne_red : ∀ rs rd rt rg, redir = some (rs, rd, rt, rg) →
          k ≠ ⟨false, natBytes 4 rs.val, natBytes 4 rd.val, rt.val⟩ := by
        intro rs rd rt rg hr heq
        apply hno_red rs rd rt rg hr
        have h1 := congrArg PathKey.source heq
        have h2 := congrArg PathKey.destination heq
        have h3 := congrArg PathKey.tos heq
        dsimp only [k] at h1 h2 h3
        refine ⟨UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) h1.symm),
          UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) h2.symm),
          UScalar.eq_of_val_eq h3.symm⟩
      by_cases hg : c.gateway4 = 0#u32
      · simp only [hg, ↓reduceIte]
        rintro ⟨hop, hfh⟩
        cases hfh with
        | onLink h => rw [hdf] at h; exact Bool.noConfusion h
        | cached e _ found _ _ =>
          have hmem := List.mem_of_find?_eq_some found
          have hpred := List.find?_some found
          simp only [decide_eq_true_eq] at hpred
          rcases (hrt e hmem).2 (by rw [hpred]) with hredirect | ⟨hne, _⟩
          · obtain ⟨r⟩ := redirect_route hredirect
            exact hkey_ne_red r.rs r.rd r.rt r.rg r.redir_eq (hpred.symm.trans r.key_eq)
          · exact hne hg
        | byDefault g _ _ listed _ _ =>
          simp [defaultGateways, hostOf, RfcFormIpReading.ipHostOf, hg] at listed
      · simp only [hg, ↓reduceIte]
        unfold gatewayHop4
        by_cases hb : bcastHop4 e4 c.gateway4 = true
        · -- RFC 1122 3.3.6: a broadcast gateway is no first hop of a remote path
          simp only [hb, ↓reduceIte]
          have hill := illegal_of_bcastHop4 c e4 e6 g4 g6 k rfl hdf c.gateway4 hb
          rintro ⟨hop, hfh⟩
          cases hfh with
          | onLink h => rw [hdf] at h; exact Bool.noConfusion h
          | cached e _ found _ legal =>
            have hmem := List.mem_of_find?_eq_some found
            have hpred := List.find?_some found
            simp only [decide_eq_true_eq] at hpred
            rcases (hrt e hmem).2 (by rw [hpred]) with hredirect | ⟨_, hegw⟩
            · obtain ⟨r⟩ := redirect_route hredirect
              exact hkey_ne_red r.rs r.rd r.rt r.rg r.redir_eq (hpred.symm.trans r.key_eq)
            · rw [hegw] at legal; exact hill legal
          | byDefault g _ _ listed _ legal =>
            have hgeq : hop = natBytes 4 c.gateway4.val := by
              simpa [defaultGateways, hostOf, RfcFormIpReading.ipHostOf, hg, k] using listed
            rw [hgeq] at legal; exact hill legal
        have hnb : bcastHop4 e4 c.gateway4 = false := by simpa using hb
        simp only [hnb, Bool.false_eq_true, ↓reduceIte]
        have hlegal := legal_of_not_bcastHop4 c e4 e6 g4 g6 k rfl c.gateway4 hnb
        have hfh : FirstHop (hostOf c e4 e6 g4 g6) st k (natBytes 4 c.gateway4.val) := by
          cases hlook : st.route k with
          | some e =>
            have hmem := List.mem_of_find?_eq_some hlook
            have hpred := List.find?_some hlook
            simp only [decide_eq_true_eq] at hpred
            rcases (hrt e hmem).2 (by rw [hpred]) with hredirect | ⟨_, hegw⟩
            · obtain ⟨r⟩ := redirect_route hredirect
              exact absurd (hpred.symm.trans r.key_eq) (hkey_ne_red r.rs r.rd r.rt r.rg r.redir_eq)
            · rw [← hegw]; exact FirstHop.cached e hdf hlook (hrep _) (hegw ▸ hlegal)
          | none =>
            refine FirstHop.byDefault (natBytes 4 c.gateway4.val) hdf
              (fun e he => by simp [hlook] at he) ?_ (hrep _) hlegal
            simp [defaultGateways, hostOf, RfcFormIpReading.ipHostOf, hg, k]
        let st' : HostPaths := { st with routes := ⟨k, natBytes 4 c.gateway4.val⟩ :: st.routes }
        refine ⟨hfh, st',
          CacheAfterSendFields.spec { failed_eq := rfl, positive_eq := rfl, paths_eq := rfl,
                                      routes_from := fun e he => ?_, route_cached := fun _ => ?_ },
          (⟨hf, hpa, fun e he => ?_, fun rs rd rt rg hr => ?_⟩ : PathsInv c redir st')⟩
        · simp only [st', List.mem_cons] at he
          rcases he with rfl | hm
          · exact Or.inr rfl
          · exact Or.inl hm
        · simp [st', HostPaths.route, k]
        · simp only [st', List.mem_cons] at he
          rcases he with rfl | hm
          · exact ⟨fun h => by simp [k] at h, fun _ => Or.inr ⟨hg, rfl⟩⟩
          · exact hrt e hm
        · obtain ⟨hgw4, hst_r⟩ := hred rs rd rt rg hr
          have hne := hkey_ne_red rs rd rt rg hr
          refine ⟨hgw4, ?_⟩
          unfold HostPaths.route at hst_r ⊢
          simp only [st', List.find?_cons]
          simp [hne, hst_r]
    cases redir with
    | none => exact hdefault (fun _ _ _ _ h => by cases h)
    | some q =>
      rcases q with ⟨rs, rd, rt, rg⟩
      by_cases hmatch : rs = src ∧ rd = dst ∧ rt = tos
      · obtain ⟨rfl, rfl, rfl⟩ := hmatch
        simp only [and_self, ↓reduceIte]
        obtain ⟨_, hst_r⟩ := hred rs rd rt rg rfl
        unfold gatewayHop4
        by_cases hb : bcastHop4 e4 rg = true
        · -- RFC 1122 3.3.6: the cached gateway is a broadcast address, no first hop
          simp only [hb, ↓reduceIte]
          have hill := illegal_of_bcastHop4 c e4 e6 g4 g6 k rfl hdf rg hb
          rintro ⟨hop, hfh⟩
          cases hfh with
          | onLink h => rw [hdf] at h; exact Bool.noConfusion h
          | cached e _ found _ legal =>
            rw [hst_r] at found; cases found; exact hill legal
          | byDefault g _ noEntry _ _ _ => exact hrep _ (noEntry _ hst_r)
        have hnb : bcastHop4 e4 rg = false := by simpa using hb
        simp only [hnb, Bool.false_eq_true, ↓reduceIte]
        have hfh : FirstHop (hostOf c e4 e6 g4 g6) st k (natBytes 4 rg.val) :=
          FirstHop.cached ⟨k, natBytes 4 rg.val⟩ hdf hst_r (hrep _)
            (legal_of_not_bcastHop4 c e4 e6 g4 g6 k rfl rg hnb)
        exact ⟨hfh, st,
          CacheAfterSendFields.spec { failed_eq := rfl, positive_eq := rfl, paths_eq := rfl,
                                      routes_from := fun _ h => Or.inl h, route_cached := fun _ => hst_r },
          (⟨hf, hpa, hrt, hred⟩ : PathsInv c _ st)⟩
      · simp only [hmatch, ↓reduceIte]
        exact hdefault (fun rs' rd' rt' rg' h => by cases h; exact hmatch)

/-- A remote path with a next hop under a usable Redirect cache has a default
gateway that is no broadcast address. -/
theorem gw4_usable_of_hop4For_some (c : Config) (e4 : List Cidr4)
    (redir : Option (U32 × U32 × U8 × U32)) (src dst : U32) (tos : U8) (y : U32)
    (hdir : direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) = false)
    (hy : hop4For c e4 redir src dst tos = some y)
    (hru : ∀ rs rd rt rg, redir = some (rs, rd, rt, rg) → bcastHop4 e4 c.gateway4 = false) :
    bcastHop4 e4 c.gateway4 = false := by
  cases redir with
  | some q => rcases q with ⟨rs, rd, rt, rg⟩; exact hru rs rd rt rg rfl
  | none =>
    unfold hop4For at hy
    simp only [hdir, Bool.false_eq_true, ↓reduceIte] at hy
    by_cases hg : c.gateway4 = 0#u32
    · simp [hg] at hy
    · simp only [hg, ↓reduceIte, gatewayHop4] at hy
      cases hb : bcastHop4 e4 c.gateway4 with
      | false => rfl
      | true => simp [hb] at hy

/-- A Redirect `redir` names no broadcast gateway, and is held only while the default
gateway is none either (`bcastHop4`, RFC 1122 3.3.6). -/
def RedirUsable (e4 : List Cidr4) (c : Config) (redir : Option (U32 × U32 × U8 × U32)) : Prop :=
  ∀ rs rd rt rg, redir = some (rs, rd, rt, rg) →
    bcastHop4 e4 c.gateway4 = false ∧ bcastHop4 e4 rg = false

/-- If `hop4For` returns `none` for one TOS under `PathsInv`, with a Redirect held only
while neither the default gateway nor the one it names is a broadcast address, then no
Redirect is held and the default gateway is unset or a broadcast address (RFC 1122 3.3.6),
so NO `FirstHop` exists for `(src, dst)` at ANY `tos : Nat`! -/
theorem no_firstHop4_any_tos (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) (redir : Option (U32 × U32 × U8 × U32))
    (st : HostPaths) (hp : PathsInv c redir st)
    (hredir : RedirUsable e4 c redir)
    (src dst : U32) (tos0 : U8)
    (hnone : hop4For c e4 redir src dst tos0 = none) (tos : Nat) :
    ¬ ∃ hop, FirstHop (hostOf c e4 e6 g4 g6) st ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos⟩ hop := by
  obtain ⟨hf, _, hrt, hred⟩ := hp
  have hd_eq : direct (hostOf c e4 e6 g4 g6) false (natBytes 4 src.val) (natBytes 4 dst.val) =
      direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) := by
    simp only [direct]; exact direct4_indep c e4 e6 g4 g6 _ _
  have hdf_b : direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) = false := by
    cases h : direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) with
    | false => rfl
    | true => unfold hop4For at hnone; simp [h] at hnone
  have hdf : direct (hostOf c e4 e6 g4 g6) false (natBytes 4 src.val) (natBytes 4 dst.val) = false :=
    hd_eq.trans hdf_b
  have hred_none : redir = none := by
    cases hr : redir with
    | none => rfl
    | some q =>
      rcases q with ⟨rs, rd, rt, rg⟩
      obtain ⟨hgw_ok, hrg_ok⟩ := hredir rs rd rt rg hr
      have hgw0 := (hred rs rd rt rg hr).1
      unfold hop4For at hnone
      rw [hdf_b, hr] at hnone
      simp only [Bool.false_eq_true, ↓reduceIte, hgw0] at hnone
      split at hnone
      · simp [gatewayHop4, hrg_ok] at hnone
      · simp [gatewayHop4, hgw_ok] at hnone
  -- The default gateway is unset, or a broadcast address
  have hgw : c.gateway4 = 0#u32 ∨ bcastHop4 e4 c.gateway4 = true := by
    unfold hop4For at hnone
    rw [hdf_b, hred_none] at hnone
    by_cases hg : c.gateway4 = 0#u32
    · exact Or.inl hg
    · simp only [Bool.false_eq_true, ↓reduceIte, hg] at hnone
      right
      cases hb : bcastHop4 e4 c.gateway4 with
      | true => rfl
      | false => simp [gatewayHop4, hb] at hnone
  have hk : (⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos⟩ : PathKey).ipv6 = false := rfl
  rintro ⟨hop, hfh⟩
  cases hfh with
  | onLink h => rw [hdf] at h; exact Bool.noConfusion h
  | cached e _ found _ legal =>
    have hmem := List.mem_of_find?_eq_some found
    have hpred := List.find?_some found
    simp only [decide_eq_true_eq] at hpred
    rcases (hrt e hmem).2 (by rw [hpred]) with hredirect | ⟨hne, hegw⟩
    · obtain ⟨r⟩ := redirect_route hredirect
      exact absurd (hred_none.symm.trans r.redir_eq) (by simp)
    · rcases hgw with hg0 | hb
      · exact hne hg0
      · rw [hegw] at legal
        exact illegal_of_bcastHop4 c e4 e6 g4 g6 _ hk hdf c.gateway4 hb legal
  | byDefault g _ _ listed _ legal =>
    by_cases hg0 : c.gateway4 = 0#u32
    · simp [defaultGateways, hostOf, RfcFormIpReading.ipHostOf, hg0] at listed
    · have hb : bcastHop4 e4 c.gateway4 = true := hgw.resolve_left hg0
      have hgeq : hop = natBytes 4 c.gateway4.val := by
        simpa [defaultGateways, hostOf, RfcFormIpReading.ipHostOf, hg0] using listed
      rw [hgeq] at legal
      exact illegal_of_bcastHop4 c e4 e6 g4 g6 _ hk hdf c.gateway4 hb legal

/-- Pure model of `Host.next_hop6`. -/
def hop6Of (gw : U128) (e6 : List Cidr6) (dst : U128) : Option U128 :=
  if dst.val / 2 ^ 120 = 255 ∨ dst.val / 2 ^ 118 = 1018 ∨
      e6.any (fun c => (c.address.bv &&& mask6Of c.«prefix».val) == (dst.bv &&& mask6Of c.«prefix».val))
  then some dst
  else if gw = 0#u128 then none else some gw

theorem next_hop6_at_loop_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (len : Usize) (r6 : R6) (dst : U128) (now : U64) (s : Slice Cidr6)
    (hle : len.val ≤ s.length) :
    ∀ (n : Nat) (k : Usize), len.val - k.val ≤ n →
      Host.next_hop6_at_loop mem c len 0#usize r6 dst now s k ⦃ r =>
        r = (if ((s.val.take len.val).drop k.val).any
            (fun cidr => (cidr.address.bv &&& mask6Of cidr.«prefix».val) ==
              (dst.bv &&& mask6Of cidr.«prefix».val))
          then some dst
          else if c.gateway6 = 0#u128 then none else some c.gateway6).map
            (fun y => .V6 (core.num.U128.to_be_bytes y)) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro k hk
    rw [Host.next_hop6_at_loop]
    have hge : ¬ k < len := by scalar_tac
    have hr0 : ¬ (0#usize > 0#usize) := by scalar_tac
    have hnil : (s.val.take len.val).drop k.val = [] := by
      rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hle; omega
    simp only [hge, hr0, ↓reduceIte, hnil, List.any_nil, Bool.false_eq_true]
    by_cases hg : c.gateway6 = 0#u128
    · simp [hg, WP.spec_ok]
    · simp only [hg, ↓reduceIte, (addrOf_v6 c.gateway6).1, bind_ok, WP.spec_ok, Option.map_some]
  | succ n ih =>
    intro k hk
    rw [Host.next_hop6_at_loop]
    by_cases hlt : k < len
    · simp only [hlt, ↓reduceIte]
      have hklt : k.val < s.length := by scalar_tac
      have hkl : k.val < (s.val.take len.val).length := by
        rw [List.length_take]; simp only [Slice.length] at hle; scalar_tac
      have hdrop : (s.val.take len.val).drop k.val =
          s.val[k.val] :: (s.val.take len.val).drop (k.val + 1) := by
        rw [List.drop_eq_getElem_cons hkl, List.getElem_take]
      step with Slice.index_usize_spec s k hklt as ⟨cidr, hcidr⟩
      step with mask6_spec cidr.«prefix» as ⟨mask, hmask⟩
      simp only [lift, bind_ok]
      have hbv1 : (cidr.address &&& mask).bv = cidr.address.bv &&& mask6Of cidr.«prefix».val := by
        rw [← hmask]; rfl
      have hbv2 : (dst &&& mask).bv = dst.bv &&& mask6Of cidr.«prefix».val := by
        rw [← hmask]; rfl
      have heq_iff : (cidr.address &&& mask) = (dst &&& mask) ↔
          (cidr.address.bv &&& mask6Of cidr.«prefix».val) = (dst.bv &&& mask6Of cidr.«prefix».val) := by
        rw [← hbv1, ← hbv2]
        exact ⟨fun h => congrArg UScalar.bv h, fun h => UScalar.eq_of_val_eq (congrArg BitVec.toNat h)⟩
      rw [hdrop, List.any_cons, ← hcidr]
      by_cases hm : (cidr.address &&& mask) = (dst &&& mask)
      · have hm' := heq_iff.mp hm
        simp only [hm, hm', beq_self_eq_true, Bool.true_or, ↓reduceIte,
          (addrOf_v6 dst).1, bind_ok, WP.spec_ok, Option.map_some]
      · have hm' : ((cidr.address.bv &&& mask6Of cidr.«prefix».val) ==
            (dst.bv &&& mask6Of cidr.«prefix».val)) = false := by
          simp only [beq_eq_false_iff_ne]
          exact fun e => hm (heq_iff.mpr e)
        simp only [hm, hm', Bool.false_or, ↓reduceIte]
        step as ⟨at1, hat1⟩
        simpa [hat1] using ih at1 (by omega)
    · have hnil : (s.val.take len.val).drop k.val = [] := by
        rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hle; scalar_tac
      have hr0 : ¬ (0#usize > 0#usize) := by scalar_tac
      simp only [hlt, hr0, ↓reduceIte, hnil, List.any_nil, Bool.false_eq_true]
      by_cases hg : c.gateway6 = 0#u128
      · simp [hg, WP.spec_ok]
      · simp only [hg, ↓reduceIte, (addrOf_v6 c.gateway6).1, bind_ok, WP.spec_ok, Option.map_some]

theorem next_hop6_at_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (s6 : Slice Cidr6)
    (href : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref h.v6 = ok s6)
    (hle : h.v6_len.val ≤ s6.length) (hr6 : h.routes6_len = 0#usize) (dst : U128) (now : U64) :
    Host.next_hop6_at mem h dst now ⦃ r =>
      r = (hop6Of h.config.gateway6 (s6.val.take h.v6_len.val) dst).map
        (fun y => .V6 (core.num.U128.to_be_bytes y)) ⦄ := by
  unfold Host.next_hop6_at hop6Of
  step as ⟨sh1, hsh1⟩
  have h1v : sh1.val = dst.val / 2 ^ 120 := by rw [hsh1, Nat.shiftRight_eq_div_pow]
  by_cases hm : sh1 = 255#u128
  · have hm' : dst.val / 2 ^ 120 = 255 := by rw [← h1v, hm]; rfl
    simp only [hm, hm', true_or, ↓reduceIte, (addrOf_v6 dst).1, bind_ok, WP.spec_ok, Option.map_some]
  · have hm' : dst.val / 2 ^ 120 ≠ 255 := fun e =>
      hm (UScalar.eq_of_val_eq (by rw [h1v, e]; rfl))
    simp only [hm, hm', false_or, ↓reduceIte]
    step as ⟨sh2, hsh2⟩
    have h2v : sh2.val = dst.val / 2 ^ 118 := by rw [hsh2, Nat.shiftRight_eq_div_pow]
    by_cases hll : sh2 = 1018#u128
    · have hll' : dst.val / 2 ^ 118 = 1018 := by rw [← h2v, hll]; rfl
      simp only [hll, hll', true_or, ↓reduceIte, (addrOf_v6 dst).1, bind_ok, WP.spec_ok,
        Option.map_some]
    · have hll' : dst.val / 2 ^ 118 ≠ 1018 := fun e =>
        hll (UScalar.eq_of_val_eq (by rw [h2v, e]; rfl))
      simp only [hll, hll', false_or, ↓reduceIte, href, bind_ok, hr6]
      have := next_hop6_at_loop_spec mem h.config h.v6_len h.routes6 dst now s6 hle h.v6_len.val 0#usize (by simp)
      simpa using this

theorem next_hop6_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (s6 : Slice Cidr6)
    (href : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref h.v6 = ok s6)
    (hle : h.v6_len.val ≤ s6.length) (hr6 : h.routes6_len = 0#usize) (dst : U128) :
    Host.next_hop6 mem h dst ⦃ r =>
      r = (hop6Of h.config.gateway6 (s6.val.take h.v6_len.val) dst).map
        (fun y => .V6 (core.num.U128.to_be_bytes y)) ⦄ :=
  next_hop6_at_spec mem h s6 href hle hr6 dst h.now

theorem next_hop6_v6_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (s6 : Slice Cidr6)
    (href : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref h.v6 = ok s6)
    (hle : h.v6_len.val ≤ s6.length) (hr6 : h.routes6_len = 0#usize) (src dst : U128) :
    Host.next_hop6_v6 mem h src dst ⦃ r =>
      r = if (s6.val.take h.v6_len.val).any (fun c => decide (c.address = src))
          then hop6Of h.config.gateway6 (s6.val.take h.v6_len.val) dst
          else none ⦄ := by
  unfold Host.next_hop6_v6
  step with holds6_spec mem h s6 href hle src as ⟨b, hb⟩
  rw [← hb]
  cases b with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
  | true =>
    simp only [↓reduceIte]
    step with next_hop6_spec mem h s6 href hle hr6 dst as ⟨o, ho⟩
    cases h6 : hop6Of h.config.gateway6 (s6.val.take h.v6_len.val) dst with
    | none =>
      rw [h6, Option.map_none] at ho
      subst ho; simp only [WP.spec_ok]
    | some y =>
      rw [h6, Option.map_some] at ho
      subst ho
      simp only [lift, bind_ok, WP.spec_ok, Option.some.injEq]
      apply UScalar.eq_of_val_eq
      rw [u128_from_be_bytes_val, u128_to_be_bytes_wire, beNat_natBytes]
      have hlt : y.val < 256 ^ 16 := by have := u128_lt y; norm_num at *; omega
      exact Nat.mod_eq_of_lt hlt

theorem direct6_iff (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) (dst : U128) :
    direct6 (hostOf c e4 e6 g4 g6) (natBytes 16 dst.val) = true ↔
      (dst.val / 2 ^ 120 = 255 ∨ dst.val / 2 ^ 118 = 1018 ∨
        e6.any (fun cidr => (cidr.address.bv &&& mask6Of cidr.«prefix».val) ==
          (dst.bv &&& mask6Of cidr.«prefix».val)) = true) := by
  have hlt := u128_lt dst
  have hb0 : byteAt (natBytes 16 dst.val) 0 = dst.val / 2 ^ 120 := byte0_natBytes16 _ hlt
  have hb1 : byteAt (natBytes 16 dst.val) 1 = dst.val / 2 ^ 112 % 256 := byte1_natBytes16 _ hlt
  have hmc : multicast6 (natBytes 16 dst.val) = true ↔ dst.val / 2 ^ 120 = 255 := by
    simp [multicast6, hb0]
  have hll : ((byteAt (natBytes 16 dst.val) 0 == 254) = true ∧
      (byteAt (natBytes 16 dst.val) 1 / 64 == 2) = true) ↔ dst.val / 2 ^ 118 = 1018 := by
    rw [hb0, hb1]; simp only [beq_iff_eq]
    have e1 : dst.val / 2 ^ 120 = (dst.val / 2 ^ 118) / 4 := by
      rw [Nat.div_div_eq_div_mul]; rfl
    have e2 : (dst.val / 2 ^ 112 % 256) / 64 = (dst.val / 2 ^ 118) % 4 := by
      have h1 : dst.val / 2 ^ 112 = (dst.val / 2 ^ 118) * 64 + (dst.val / 2 ^ 112) % 64 := by
        have : dst.val / 2 ^ 118 = (dst.val / 2 ^ 112) / 64 := by
          rw [Nat.div_div_eq_div_mul]; rfl
        omega
      omega
    omega
  have hon : (hostOf c e4 e6 g4 g6).onLink6 (natBytes 16 dst.val) = true ↔
      e6.any (fun cidr => (cidr.address.bv &&& mask6Of cidr.«prefix».val) ==
        (dst.bv &&& mask6Of cidr.«prefix».val)) = true := by
    rw [hostOf_onLink6]
    simp only [List.any_eq_true, beq_iff_eq]
    have hbv : BitVec.ofNat 128 (beNat (natBytes 16 dst.val) 0 16) = dst.bv := by
      rw [beNat_natBytes]
      have hpow : (256 : Nat) ^ 16 = 2 ^ 128 := by norm_num
      rw [hpow, Nat.mod_eq_of_lt hlt]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      rfl
    simp only [hbv]
    constructor
    · rintro ⟨x, hx, heq⟩; exact ⟨x, hx, heq.symm⟩
    · rintro ⟨x, hx, heq⟩; exact ⟨x, hx, heq.symm⟩
  unfold direct6 onLinkTo6
  simp only [Bool.or_eq_true, Bool.and_eq_true]
  rw [hmc, hll, hon]
  tauto

theorem firstHop6_of_hop6 (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) (redir : Option (U32 × U32 × U8 × U32)) (st : HostPaths)
    (hp : PathsInv c redir st) (src : List UInt8) (dst : U128) (tos : Nat) :
    match hop6Of c.gateway6 e6 dst with
    | some y =>
      FirstHop (hostOf c e4 e6 g4 g6) st ⟨true, src, natBytes 16 dst.val, tos⟩ (natBytes 16 y.val) ∧
        ∃ st', CacheAfterSend (hostOf c e4 e6 g4 g6) st ⟨true, src, natBytes 16 dst.val, tos⟩
          (natBytes 16 y.val) st' ∧ PathsInv c redir st'
    | none => ¬ ∃ hop, FirstHop (hostOf c e4 e6 g4 g6) st ⟨true, src, natBytes 16 dst.val, tos⟩ hop := by
  obtain ⟨hf, hpa, hrt, hred⟩ := hp
  have hd := direct6_iff c e4 e6 g4 g6 dst
  unfold hop6Of
  by_cases hdir : dst.val / 2 ^ 120 = 255 ∨ dst.val / 2 ^ 118 = 1018 ∨
      e6.any (fun cidr => (cidr.address.bv &&& mask6Of cidr.«prefix».val) ==
        (dst.bv &&& mask6Of cidr.«prefix».val)) = true
  · have hdt : direct (hostOf c e4 e6 g4 g6) true src (natBytes 16 dst.val) = true := by
      simpa [direct] using hd.mpr hdir
    simp only [hdir, ↓reduceIte]
    refine ⟨FirstHop.onLink hdt, st,
      CacheAfterSendFields.spec { failed_eq := rfl, positive_eq := rfl, paths_eq := rfl,
                                  routes_from := fun _ h => Or.inl h, route_cached := fun h => by simp [hdt] at h },
      (⟨hf, hpa, hrt, hred⟩ : PathsInv c redir st)⟩
  · have hdf : direct (hostOf c e4 e6 g4 g6) true src (natBytes 16 dst.val) = false := by
      cases h : direct (hostOf c e4 e6 g4 g6) true src (natBytes 16 dst.val)
      · rfl
      · exact absurd (hd.mp (by simpa [direct] using h)) hdir
    simp only [hdir, ↓reduceIte]
    by_cases hg : c.gateway6 = 0#u128
    · simp only [hg, ↓reduceIte]
      rintro ⟨hop, hfh⟩
      cases hfh with
      | onLink h => simp [hdf] at h
      | cached e _ found _ =>
        have hmem := List.mem_of_find?_eq_some found
        have hpred := List.find?_some found
        simp only [decide_eq_true_eq] at hpred
        exact ((hrt e hmem).1 (by rw [hpred])).1 hg
      | byDefault g _ _ listed _ =>
        simp [defaultGateways, hostOf, RfcFormIpReading.ipHostOf, hg] at listed
    · simp only [hg, ↓reduceIte]
      let k : PathKey := ⟨true, src, natBytes 16 dst.val, tos⟩
      have hrep : ∀ g, ¬ Replaceable (hostOf c e4 e6 g4 g6) st true g := by
        intro g hr; exact Bool.noConfusion hr.1
      -- IPv6 has no broadcast: every hop is one RFC 1122 3.3.6 allows
      have legal6 : ∀ g, LinkBroadcastLegal (hostOf c e4 e6 g4 g6) k g := fun _ => by
        simp [LinkBroadcastLegal, linkBroadcastLegal, linkBroadcastHop, k]
      have hfh : FirstHop (hostOf c e4 e6 g4 g6) st k (natBytes 16 c.gateway6.val) := by
        cases hlook : st.route k with
        | some e =>
          have hmem := List.mem_of_find?_eq_some hlook
          have hpred := List.find?_some hlook
          simp only [decide_eq_true_eq] at hpred
          have hegw : e.gateway = natBytes 16 c.gateway6.val :=
            ((hrt e hmem).1 (by rw [hpred])).2
          rw [← hegw]
          exact FirstHop.cached e hdf hlook (hrep _) (legal6 _)
        | none =>
          refine FirstHop.byDefault (natBytes 16 c.gateway6.val) hdf
            (fun e he => by simp [hlook] at he) ?_ (hrep _) (legal6 _)
          simp [defaultGateways, hostOf, RfcFormIpReading.ipHostOf, hg, k]
      let st' : HostPaths := { st with routes := ⟨k, natBytes 16 c.gateway6.val⟩ :: st.routes }
      refine ⟨hfh, st',
        CacheAfterSendFields.spec { failed_eq := rfl, positive_eq := rfl, paths_eq := rfl,
                                    routes_from := fun e he => ?_, route_cached := fun _ => ?_ },
        (⟨hf, hpa, fun e he => ?_, fun rs rd rt rg hr => ?_⟩ : PathsInv c redir st')⟩
      · simp only [st', List.mem_cons] at he
        rcases he with rfl | hm
        · exact Or.inr rfl
        · exact Or.inl hm
      · simp [st', HostPaths.route, k]
      · simp only [st', List.mem_cons] at he
        rcases he with rfl | hm
        · exact ⟨fun _ => ⟨hg, rfl⟩, fun h => by simp [k] at h⟩
        · exact hrt e hm
      · obtain ⟨hgw4, hst_r⟩ := hred rs rd rt rg hr
        refine ⟨hgw4, ?_⟩
        unfold HostPaths.route at hst_r ⊢
        simp only [st', List.find?_cons]
        have hne : k ≠ ⟨false, natBytes 4 rs.val, natBytes 4 rd.val, rt.val⟩ := by
          intro h; have := congrArg PathKey.ipv6 h; simp [k] at this
        simp [hne, hst_r]

/-! ## `Ip.addrs_valid` specification (for `Ip.build`) -/

theorem addrs_valid_loop0_loop0_spec (addrs4 : Slice Cidr4) (addr : U32) :
    ∀ (n : Nat) (ok1 : Bool) (j : Usize), addrs4.length - j.val ≤ n →
      Ip.addrs_valid_loop0_loop0 addrs4 ok1 addr j ⦃ b =>
        b = true → ok1 = true ∧
          ∀ f ∈ addrs4.val.drop j.val, f.«prefix».val < 31 → addr.val ≠ (directed f).toNat ⦄ := by
  intro n
  induction n with
  | zero =>
    intro ok1 j hj
    rw [Ip.addrs_valid_loop0_loop0]
    have hge : ¬ j < Slice.len addrs4 := by scalar_tac
    have hnil : addrs4.val.drop j.val = [] := List.drop_eq_nil_iff.mpr (by simp only [Slice.length] at hj; omega)
    simp [hge, hnil, WP.spec_ok]
  | succ n ih =>
    intro ok1 j hj
    rw [Ip.addrs_valid_loop0_loop0]
    by_cases hcond : j < Slice.len addrs4 ∧ ok1 = true
    · obtain ⟨hlt, rfl⟩ := hcond
      simp only [hlt, decide_true, Bool.and_true, ↓reduceIte]
      have hjlt : j.val < addrs4.length := by scalar_tac
      have hdrop : addrs4.val.drop j.val = addrs4.val[j.val] :: addrs4.val.drop (j.val + 1) :=
        List.drop_eq_getElem_cons (by simpa [Slice.length] using hjlt)
      step with Slice.index_usize_spec addrs4 j hjlt as ⟨f, hf⟩
      set ok2 : Bool := if f.«prefix».val < 31 ∧ addr.val = (directed f).toNat then false else true
      have hok2_step :
          (if f.«prefix» < 31#u8 then do
             let fm ← mask4 f.«prefix»
             let i2 ← lift (f.address &&& fm)
             let i3 ← lift (~~~ fm)
             let i4 ← lift (i2 ||| i3)
             if addr = i4 then ok false else ok true
           else ok true) ⦃ r => r = ok2 ⦄ := by
        dsimp only [ok2]
        by_cases hp : f.«prefix» < 31#u8
        · have hpv : f.«prefix».val < 31 := by scalar_tac
          simp only [hp, ↓reduceIte]
          step with mask4_spec f.«prefix» as ⟨fm, hfm⟩
          simp only [lift, bind_ok]
          have hbv : ((f.address &&& fm) ||| ~~~fm).bv = directed f := by
            unfold directed RfcFormIpReading.ipDirected; unfold maskOf at hfm; rw [← hfm]; rfl
          have heq_iff : (addr = ((f.address &&& fm) ||| ~~~fm)) ↔ addr.val = (directed f).toNat := by
            constructor
            · intro h1; rw [h1, ← hbv]; rfl
            · intro h1; apply UScalar.eq_of_val_eq; rw [h1, ← hbv]; rfl
          by_cases he : addr = ((f.address &&& fm) ||| ~~~fm)
          · have hbad : ((f.address &&& fm) ||| ~~~fm).val = (directed f).toNat := by
              rw [← he]; exact heq_iff.mp he
            simp only [he, hpv, hbad, and_self, ↓reduceIte, WP.spec_ok]
          · have hne : addr.val ≠ (directed f).toNat := fun h => he (heq_iff.mpr h)
            simp [he, hpv, hne, WP.spec_ok]
        · have hpv : ¬ f.«prefix».val < 31 := by scalar_tac
          simp [hp, hpv, WP.spec_ok]
      step with hok2_step as ⟨r2, hr2⟩
      step as ⟨j1, hj1⟩
      apply WP.spec_mono (ih r2 j1 (by omega))
      intro b hb hbt
      obtain ⟨hr2t, hrest⟩ := hb hbt
      rw [hdrop]
      intro x hx hxp
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hxm
      · rw [← hf] at hxp ⊢
        intro hbad
        rw [hr2] at hr2t
        simp [hxp, hbad] at hr2t
      · rw [← hj1] at hxm
        exact hrest x hxm hxp
    · by_cases hokf : ok1 = false
      · subst hokf; simp [WP.spec_ok]
      · have hokt : ok1 = true := by cases ok1 <;> simp_all
        have hge : ¬ j < Slice.len addrs4 := fun h => hcond ⟨h, hokt⟩
        have hnil : addrs4.val.drop j.val = [] := List.drop_eq_nil_iff.mpr (by scalar_tac)
        simp [hge, hokt, hnil, WP.spec_ok]

end IpLayerHost
