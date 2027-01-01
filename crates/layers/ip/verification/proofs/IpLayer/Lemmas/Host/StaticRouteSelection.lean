import IpLayer.Lemmas.Host.StaticHop4
import IpLayer.Lemmas.Host.OnLink6
import IpLayer.Top.Routes.Lookup4Loop

/-! Next-hop selection, without and with configured static routes: the bodies of
`Host::route4_at`, `routes4_by`, `next_hop4_for_at`, `next_hop4_for`, `next_hop6_at` and `next_hop6` are read here only. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerHost

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-! ## The router the routes give -/

/-- `Host::gateway4_hop` answers the gateway unless it is a broadcast address. -/
theorem gateway4_hop_run (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) {addresses : Slice Cidr4}
    (read : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref h.v4 = ok addresses)
    (fits : h.v4_len.val ≤ addresses.length) (gateway : U32) :
    Host.gateway4_hop mem h gateway = ok (gatewayHop4 (addresses.val.take h.v4_len.val) gateway) := by
  obtain ⟨_, run, rfl⟩ := ok_of_spec (gateway4_hop_spec mem h addresses read fits gateway)
  exact run

/-- With no static route, the routes give the default router. -/
theorem route4_at_default (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) {addresses : Slice Cidr4}
    (read : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref h.v4 = ok addresses)
    (fits : h.v4_len.val ≤ addresses.length) (empty : h.routes4_len = 0#usize) (dst : U32) (now : U64) :
    Host.route4_at mem h dst now = ok (staticOrDefault4 h.config (addresses.val.take h.v4_len.val) none) := by
  have none_ : ¬ (0#usize > 0#usize) := by scalar_tac
  simp only [Host.route4_at, staticOrDefault4, empty, none_, ↓reduceIte, gateway4_hop_run mem h read fits]
  split <;> rfl

/-- The routes give the router of the longest prefix that holds the address, else the default router. -/
theorem route4_at_static (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) {addresses : Slice Cidr4} {table : Slice routes.Route4}
    (read : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref h.v4 = ok addresses)
    (fits : h.v4_len.val ≤ addresses.length)
    (readTable : mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst.as_ref h.routes4 = ok table) (dst : U32) (now : U64) :
    ∃ staticGateway : Option U32,
      routes.lookup4 table h.routes4_len h.default4 dst now = ok staticGateway ∧
      LongestPrefixRoute4
        ((table.val.take h.routes4_len.val).map fun r =>
          ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩)
        dst.bv now.val (staticGateway.map UScalar.bv) ∧
      Host.route4_at mem h dst now =
        ok (staticOrDefault4 h.config (addresses.val.take h.v4_len.val) staticGateway) := by
  obtain ⟨staticGateway, lookup, longest⟩ := IpLayerRoutes.lookup4_rfc table h.routes4_len h.default4 dst now
  refine ⟨staticGateway, lookup, longest, ?_⟩
  by_cases count : h.routes4_len > 0#usize
  · simp only [Host.route4_at, count, ↓reduceIte, readTable, lookup, bind_ok, gateway4_hop_run mem h read fits]
    cases staticGateway with
    | none => simp only [staticOrDefault4]; split <;> rfl
    | some gateway => rfl
  · have empty : h.routes4_len = 0#usize := by scalar_tac
    have noStatic : staticGateway = none := by
      cases staticGateway with
      | none => rfl
      | some gateway => simp [LongestPrefixRoute4, empty] at longest
    rw [noStatic, route4_at_default mem h read fits empty]

/-- `Host::routes4_by` answers whether the routes give the router. -/
theorem routes4_by_run {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {dst : U32} {now : U64} {routed : Option U32}
    (route : Host.route4_at mem h dst now = ok routed) (router : U32) :
    Host.routes4_by mem h router dst now = ok (decide (routed = some router)) := by
  unfold Host.routes4_by
  rw [route, bind_ok]
  cases routed <;> simp

/-- The next hop from any source, once the routes have given a router. -/
theorem next_hop4_for_at_route (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) {addresses : Slice Cidr4}
    (read : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref h.v4 = ok addresses)
    (fits : h.v4_len.val ≤ addresses.length) (src dst : U32) (tos : U8) (now : U64) {taken : Bool}
    (ours : v4.Host.any_ip_ours4 mem h src = ok taken) {staticGateway : Option U32}
    (route : Host.route4_at mem h dst now =
      ok (staticOrDefault4 h.config (addresses.val.take h.v4_len.val) staticGateway)) :
    Host.next_hop4_for_at mem h src dst tos now ⦃ r =>
      r = if taken && takenDirect4 (addresses.val.take h.v4_len.val) src dst then some dst
        else hop4Routed h.config (addresses.val.take h.v4_len.val) h.redirect4_router (redirOf h) staticGateway
          src dst tos ⦄ := by
  unfold Host.next_hop4_for_at
  step with is_direct4_taken_spec mem h ⟨[], [], []⟩ [] [] addresses read fits src dst ours as ⟨b, direct⟩
  cases b with
  | true =>
    rcases (Bool.or_eq_true _ _).mp direct.symm with onLink | onLink <;>
      simp [onLink, hop4Routed, hop4WithStatic, WP.spec_ok]
  | false =>
    obtain ⟨remote, other⟩ := Bool.or_eq_false_iff.mp direct.symm
    simp only [other, routes4_by_run route, route, gateway4_hop_run mem h read fits, bind_ok, hop4Routed,
      hop4WithStatic, remote, redirOf, Bool.false_eq_true, ↓reduceIte]
    cases h.redirect4_set with
    | false => simp [WP.spec_ok]
    | true =>
      by_cases routed : staticOrDefault4 h.config (addresses.val.take h.v4_len.val) staticGateway =
          some h.redirect4_router <;>
        by_cases path : h.redirect4_src = src ∧ h.redirect4_dst = dst ∧ h.redirect4_tos = tos <;>
          simp [routed, path, and_assoc, WP.spec_ok]

/-- The same from a source of the host's own. -/
theorem next_hop4_for_at_own (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) {addresses : Slice Cidr4}
    (read : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref h.v4 = ok addresses)
    (fits : h.v4_len.val ≤ addresses.length) (src dst : U32) (tos : U8) (now : U64) (own : OwnSource4 mem h src)
    {staticGateway : Option U32} (route : Host.route4_at mem h dst now =
      ok (staticOrDefault4 h.config (addresses.val.take h.v4_len.val) staticGateway)) :
    Host.next_hop4_for_at mem h src dst tos now ⦃ r =>
      r = hop4Routed h.config (addresses.val.take h.v4_len.val) h.redirect4_router (redirOf h) staticGateway
        src dst tos ⦄ := by
  obtain ⟨taken, ours, held⟩ := own
  refine WP.spec_mono (next_hop4_for_at_route mem h read fits src dst tos now ours route) fun r value => ?_
  cases taken with
  | false => simpa using value
  | true =>
    obtain ⟨b, run, meaning⟩ := ok_of_spec (holds4_spec mem h addresses read fits src)
    rw [held rfl] at run
    rw [← Library.ok_inj run] at meaning
    simpa [takenDirect4, ← meaning] using value

/-! ## Without static routes -/

theorem next_hop4_for_at_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (s4 : Slice Cidr4)
    (href : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref h.v4 = ok s4)
    (hle : h.v4_len.val ≤ s4.length) (hr4 : h.routes4_len = 0#usize)
    (routed : h.redirect4_set = true →
      staticOrDefault4 h.config (s4.val.take h.v4_len.val) none = some h.redirect4_router)
    (src dst : U32) (tos : U8) (now : U64) (own : OwnSource4 mem h src) :
    Host.next_hop4_for_at mem h src dst tos now ⦃ r =>
      r = hop4For h.config (s4.val.take h.v4_len.val) (redirOf h) src dst tos ⦄ := by
  exact WP.spec_mono (next_hop4_for_at_own mem h href hle src dst tos now own
    (route4_at_default mem h href hle hr4 dst now)) fun r value =>
      value.trans (hop4Routed_of_routed (redirOf_none_or routed))

theorem next_hop4_for_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (s4 : Slice Cidr4)
    (href : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref h.v4 = ok s4)
    (hle : h.v4_len.val ≤ s4.length) (hr4 : h.routes4_len = 0#usize)
    (routed : h.redirect4_set = true →
      staticOrDefault4 h.config (s4.val.take h.v4_len.val) none = some h.redirect4_router)
    (src dst : U32) (tos : U8) (own : OwnSource4 mem h src) :
    Host.next_hop4_for mem h src dst tos ⦃ r =>
      r = (hop4For h.config (s4.val.take h.v4_len.val) (redirOf h) src dst tos).map
        (fun y => .V4 (core.num.U32.to_be_bytes y)) ⦄ := by
  unfold Host.next_hop4_for
  step with next_hop4_for_at_spec mem h s4 href hle hr4 routed src dst tos h.now own as ⟨o, ho⟩
  rw [← ho]
  cases o with
  | none => simp [WP.spec_ok]
  | some hop => simp only [(addrOf_v4 hop).1, bind_ok, WP.spec_ok, Option.map_some]

theorem next_hop6_at_loop_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (len first : Usize) (r6 : R6) (dst : U128) (now : U64) (s : Slice Cidr6)
    (hle : len.val ≤ s.length) :
    ∀ (n : Nat) (k : Usize), len.val - k.val ≤ n →
      Host.next_hop6_at_loop mem c len 0#usize first r6 dst now s k ⦃ r =>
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
      r = (hop6Of h.config.gateway6 ⟨s6.val.take h.v6_len.val, configuredCidrs h.six, duplicateCidrs h.six⟩ dst).map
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
      simp only [hll, hll', false_or, ↓reduceIte, on_link_run, bind_ok, Addresses6.networks, List.any_append]
      cases near : (configuredCidrs h.six).any (onNetwork6 dst) with
      | true =>
        have near' := near
        unfold onNetwork6 at near'
        simp only [near', Bool.or_true, ↓reduceIte, (addrOf_v6 dst).1, bind_ok, WP.spec_ok, Option.map_some]
      | false =>
        unfold onNetwork6 at near
        simp only [near, Bool.or_false, Bool.false_eq_true, ↓reduceIte, href, bind_ok, hr6]
        have := next_hop6_at_loop_spec mem h.config h.v6_len h.default6 h.routes6 dst now s6 hle h.v6_len.val 0#usize (by simp)
        simpa using this

theorem next_hop6_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (s6 : Slice Cidr6)
    (href : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref h.v6 = ok s6)
    (hle : h.v6_len.val ≤ s6.length) (hr6 : h.routes6_len = 0#usize) (dst : U128) :
    Host.next_hop6 mem h dst ⦃ r =>
      r = (hop6Of h.config.gateway6 ⟨s6.val.take h.v6_len.val, configuredCidrs h.six, duplicateCidrs h.six⟩ dst).map
        (fun y => .V6 (core.num.U128.to_be_bytes y)) ⦄ :=
  next_hop6_at_spec mem h s6 href hle hr6 dst h.now

theorem next_hop6_v6_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (s6 : Slice Cidr6)
    (href : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref h.v6 = ok s6)
    (hle : h.v6_len.val ≤ s6.length) (hr6 : h.routes6_len = 0#usize) (src dst : U128) :
    Host.next_hop6_v6 mem h src dst ⦃ r =>
      r = if (s6.val.take h.v6_len.val).any (fun c => decide (c.address = src))
          then hop6Of h.config.gateway6 ⟨s6.val.take h.v6_len.val, configuredCidrs h.six, duplicateCidrs h.six⟩ dst
          else none ⦄ := by
  unfold Host.next_hop6_v6
  step with holds6_spec mem h s6 href hle src as ⟨b, hb⟩
  rw [← hb]
  cases b with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
  | true =>
    simp only [↓reduceIte]
    step with next_hop6_spec mem h s6 href hle hr6 dst as ⟨o, ho⟩
    cases h6 : hop6Of h.config.gateway6 ⟨s6.val.take h.v6_len.val, configuredCidrs h.six, duplicateCidrs h.six⟩ dst with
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

/-! ## What they read of the host -/

theorem route4_at_reads (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {a b : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (same : SameRouting a b) (d : U32) (now : U64) :
    Host.route4_at mem a d now = Host.route4_at mem b d now := by
  unfold Host.route4_at
  simp only [gateway4_hop_reads mem same, same.config, same.routes4, same.routes4_len, same.default4]

theorem next_hop4_for_at_reads (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {a b : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (same : SameRouting a b)
    (s d : U32) (tos : U8) (now : U64) :
    Host.next_hop4_for_at mem a s d tos now = Host.next_hop4_for_at mem b s d tos now := by
  unfold Host.next_hop4_for_at Host.routes4_by
  simp only [is_direct4_reads mem same, gateway4_hop_reads mem same, route4_at_reads mem same, same.redirect4_set,
    same.redirect4_src, same.redirect4_dst, same.redirect4_tos, same.redirect4_gw, same.redirect4_router]

theorem next_hop4_for_reads (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {a b : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (same : SameRouting a b) (s d : U32) (tos : U8) :
    Host.next_hop4_for mem a s d tos = Host.next_hop4_for mem b s d tos := by
  unfold Host.next_hop4_for
  simp only [next_hop4_for_at_reads mem same, same.now]

theorem next_hop6_at_reads (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {a b : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (same : SameRouting a b)
    (d : U128) (now : U64) : Host.next_hop6_at mem a d now = Host.next_hop6_at mem b d now := by
  unfold Host.next_hop6_at
  simp only [same.config, same.v6, same.v6_len, same.routes6, same.routes6_len, same.default6, on_link_run, same.networks]

theorem next_hop6_reads (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {a b : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (same : SameRouting a b) (d : U128) :
    Host.next_hop6 mem a d = Host.next_hop6 mem b d := by
  unfold Host.next_hop6
  simp only [next_hop6_at_reads mem same, same.now]

/-! ## With static routes -/

/-- An address the host holds is its own, with `any_ip` on or off. -/
theorem OwnSource4.of_held
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (addresses : Slice Cidr4) (table : Slice routes.Route4)
    (readAddresses : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref h.v4 = ok addresses)
    (addressBound : h.v4_len.val ≤ addresses.length)
    (readTable : mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst.as_ref h.routes4 = ok table)
    (src : U32) (held : (addresses.val.take h.v4_len.val).any (fun c => decide (c.address = src)) = true) :
    OwnSource4 mem h src := by
  obtain ⟨taken, ours, _⟩ :=
    IpLayerRoutes.any_ip_ours4_rfc mem h addresses table readAddresses readTable addressBound src
  obtain ⟨answer, run, meaning⟩ := ok_of_spec (holds4_spec mem h addresses readAddresses addressBound src)
  exact ⟨taken, ours, fun _ => by rw [run, meaning, held]⟩

/-- The next hop from any source, with the table scan's gateway: an address the
host only takes in reaches itself and the host's networks directly, and is
routed like any other otherwise. -/
theorem next_hop4_for_at_static_taken_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (addresses : Slice Cidr4) (table : Slice routes.Route4)
    (readAddresses : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref h.v4 = ok addresses)
    (addressBound : h.v4_len.val ≤ addresses.length)
    (readTable : mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst.as_ref h.routes4 = ok table)
    (src dst : U32) (tos : U8) (now : U64) {taken : Bool}
    (ours : v4.Host.any_ip_ours4 mem h src = ok taken) :
    ∃ staticGateway : Option U32,
      routes.lookup4 table h.routes4_len h.default4 dst now = ok staticGateway ∧
      LongestPrefixRoute4
        ((table.val.take h.routes4_len.val).map fun r =>
          ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩)
        dst.bv now.val (staticGateway.map UScalar.bv) ∧
      Host.next_hop4_for_at mem h src dst tos now ⦃ r =>
        r = if taken && takenDirect4 (addresses.val.take h.v4_len.val) src dst then some dst
          else hop4Routed h.config (addresses.val.take h.v4_len.val) h.redirect4_router
            (redirOf h) staticGateway src dst tos ⦄ := by
  obtain ⟨staticGateway, lookup, longest, route⟩ := route4_at_static mem h readAddresses addressBound readTable dst now
  exact ⟨staticGateway, lookup, longest,
    next_hop4_for_at_route mem h readAddresses addressBound src dst tos now ours route⟩

/-- The next hop always has an answer. -/
theorem next_hop4_for_at_total
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (addresses : Slice Cidr4) (table : Slice routes.Route4)
    (readAddresses : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref h.v4 = ok addresses)
    (addressBound : h.v4_len.val ≤ addresses.length)
    (readTable : mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst.as_ref h.routes4 = ok table)
    (src dst : U32) (tos : U8) (now : U64) :
    ∃ hop, Host.next_hop4_for_at mem h src dst tos now = ok hop := by
  obtain ⟨_, ours, _⟩ :=
    IpLayerRoutes.any_ip_ours4_rfc mem h addresses table readAddresses readTable addressBound src
  obtain ⟨_, _, _, spec⟩ := next_hop4_for_at_static_taken_spec mem h addresses table
    readAddresses addressBound readTable src dst tos now ours
  exact (ok_of_spec spec).imp fun _ found => found.1

/-- The native table scan supplies the exact gateway used by the next-hop
selection, including its order among equal-length prefixes. -/
theorem next_hop4_for_at_static_lookup_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (addresses : Slice Cidr4) (table : Slice routes.Route4)
    (readAddresses : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref h.v4 = ok addresses)
    (addressBound : h.v4_len.val ≤ addresses.length)
    (readTable : mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst.as_ref h.routes4 = ok table)
    (src dst : U32) (tos : U8) (now : U64) (own : OwnSource4 mem h src) :
    ∃ staticGateway : Option U32,
      routes.lookup4 table h.routes4_len h.default4 dst now = ok staticGateway ∧
      LongestPrefixRoute4
        ((table.val.take h.routes4_len.val).map fun r =>
          ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩)
        dst.bv now.val (staticGateway.map UScalar.bv) ∧
      Host.next_hop4_for_at mem h src dst tos now ⦃ r =>
        r = hop4Routed h.config (addresses.val.take h.v4_len.val) h.redirect4_router
          (redirOf h) staticGateway src dst tos ⦄ := by
  obtain ⟨staticGateway, lookup, longest, route⟩ := route4_at_static mem h readAddresses addressBound readTable dst now
  exact ⟨staticGateway, lookup, longest,
    next_hop4_for_at_own mem h readAddresses addressBound src dst tos now own route⟩

/-- Selection uses the RFC longest-prefix result at the native clock,
including its expiration check. A matching Redirect outranks the router in whose place it stands. -/
theorem next_hop4_for_at_static_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (addresses : Slice Cidr4) (table : Slice routes.Route4)
    (readAddresses : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref h.v4 = ok addresses)
    (addressBound : h.v4_len.val ≤ addresses.length)
    (readTable : mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst.as_ref h.routes4 = ok table)
    (src dst : U32) (tos : U8) (now : U64) (own : OwnSource4 mem h src) :
    ∃ staticGateway : Option U32,
      LongestPrefixRoute4
        ((table.val.take h.routes4_len.val).map fun r =>
          ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩)
        dst.bv now.val (staticGateway.map UScalar.bv) ∧
      Host.next_hop4_for_at mem h src dst tos now ⦃ r =>
        r = hop4Routed h.config (addresses.val.take h.v4_len.val) h.redirect4_router
          (redirOf h) staticGateway src dst tos ⦄ := by
  obtain ⟨gateway, _, longest, spec⟩ := next_hop4_for_at_static_lookup_spec mem h addresses table
    readAddresses addressBound readTable src dst tos now own
  exact ⟨gateway, longest, spec⟩

#print axioms next_hop4_for_at_static_taken_spec
#print axioms next_hop4_for_at_static_lookup_spec
#print axioms next_hop4_for_at_static_spec

/-- The loop over the addresses with the router `selected` of a static route, if there is one, is the one of a host
whose default router it is. -/
theorem next_hop6_loop_static_eq
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (addressLen routeLen first : Usize) (routes : R6)
    (addresses : Slice Cidr6) (table : Slice fictionet_layer_ip.routes.Route6)
    (addressBound : addressLen.val ≤ addresses.length)
    (readTable : mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref routes = ok table)
    (dst : U128) (now : U64) (selected : Option U128)
    (lookup : fictionet_layer_ip.routes.lookup6 table routeLen first dst now = ok selected)
    (whenEmpty : routeLen.val = 0 → selected = none)
    (nonzero : ∀ gateway, selected = some gateway → gateway ≠ 0#u128)
    (cursor : Usize) :
    Host.next_hop6_at_loop mem c addressLen routeLen first routes dst now addresses cursor =
      Host.next_hop6_at_loop mem { c with gateway6 := selected.getD c.gateway6 }
        addressLen 0#usize first routes dst now addresses cursor := by
  conv_lhs => rw [Host.next_hop6_at_loop]
  conv_rhs => rw [Host.next_hop6_at_loop]
  by_cases inside : cursor < addressLen
  · have indexBound : cursor.val < addresses.length := by scalar_tac
    obtain ⟨cidr, read, _⟩ := ok_of_spec (Slice.index_usize_spec addresses cursor indexBound)
    obtain ⟨mask, maskOk, _⟩ := ok_of_spec (mask6_spec cidr.«prefix»)
    simp only [inside, ↓reduceIte, read, maskOk, bind_ok, lift]
    split
    · rfl
    · obtain ⟨next, increment, increased⟩ := ok_of_spec
        (Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac))
      simp only [increment, bind_ok]
      exact next_hop6_loop_static_eq mem c addressLen routeLen first routes addresses table addressBound readTable
        dst now selected lookup whenEmpty nonzero next
  · have noRoutes : ¬ (0#usize > 0#usize) := by scalar_tac
    simp only [inside, noRoutes, ↓reduceIte]
    by_cases hasRoutes : routeLen > 0#usize
    · simp only [hasRoutes, ↓reduceIte, readTable, lookup, bind_ok]
      cases chosen : selected with
      | none => rfl
      | some gateway =>
        simp only [Option.getD_some, nonzero gateway chosen, ↓reduceIte]
    · have empty : routeLen.val = 0 := by scalar_tac
      simp only [hasRoutes, ↓reduceIte, whenEmpty empty, Option.getD_none]
termination_by addressLen.val - cursor.val
decreasing_by scalar_tac

/-- IPv6 multicast, link-local and connected prefixes outrank the static
longest-prefix result, which in turn outranks the configured default. -/
theorem next_hop6_at_static_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (addresses : Slice Cidr6) (table : Slice routes.Route6)
    (readAddresses : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref h.v6 = ok addresses)
    (addressBound : h.v6_len.val ≤ addresses.length)
    (readTable : mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref h.routes6 = ok table)
    (dst : U128) (now : U64) :
    ∃ staticGateway : Option U128,
      LongestPrefixRoute6
        ((table.val.take h.routes6_len.val).map fun r =>
          ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩)
        dst.bv now.val (staticGateway.map UScalar.bv) ∧
      Host.next_hop6_at mem h dst now ⦃ r =>
        r = (hop6Of (staticGateway.getD h.config.gateway6)
          ⟨addresses.val.take h.v6_len.val, configuredCidrs h.six, duplicateCidrs h.six⟩ dst).map
            (fun gateway => .V6 (core.num.U128.to_be_bytes gateway)) ⦄ := by
  obtain ⟨selected, lookup, longest⟩ := IpLayerRoutes.lookup6_rfc table h.routes6_len h.default6 dst now
  refine ⟨selected, longest, ?_⟩
  have whenEmpty : h.routes6_len.val = 0 → selected = none := by
    intro zero
    cases selected with
    | none => rfl
    | some gateway => simp [LongestPrefixRoute6, zero] at longest
  have nonzero : ∀ gateway, selected = some gateway → gateway ≠ 0#u128 := by
    intro gateway chosen zero
    rw [chosen, zero] at longest
    obtain ⟨route, _, matched, gw, _⟩ := longest
    exact matched.2.2.1 (by rw [gw]; rfl)
  let model := { h with config := { h.config with gateway6 := selected.getD h.config.gateway6 },
                        routes6_len := 0#usize }
  have same : Host.next_hop6_at mem h dst now = Host.next_hop6_at mem model dst now := by
    simp only [Host.next_hop6_at, model, readAddresses, bind_ok]
    congr 1
    funext multicast
    split
    · rfl
    · congr 1
      funext linkLocal
      split
      · rfl
      · congr 1
        funext near
        split
        · rfl
        · exact next_hop6_loop_static_eq mem h.config h.v6_len h.routes6_len h.default6 h.routes6 addresses table
            addressBound readTable dst now selected lookup whenEmpty nonzero 0#usize
  rw [same]
  exact next_hop6_at_spec mem model addresses readAddresses addressBound rfl dst now

/-- The IPv6 native cache fill checks that the packet's source is
configured before applying static next-hop selection. -/
theorem next_hop6_v6_static_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (addresses : Slice Cidr6) (table : Slice routes.Route6)
    (readAddresses : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref h.v6 = ok addresses)
    (addressBound : h.v6_len.val ≤ addresses.length)
    (readTable : mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref h.routes6 = ok table)
    (src dst : U128) :
    ∃ staticGateway : Option U128,
      LongestPrefixRoute6
        ((table.val.take h.routes6_len.val).map fun r =>
          ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩)
        dst.bv h.now.val (staticGateway.map UScalar.bv) ∧
      Host.next_hop6_v6 mem h src dst ⦃ r =>
        r = if (addresses.val.take h.v6_len.val).any (fun c => decide (c.address = src))
          then hop6Of (staticGateway.getD h.config.gateway6)
              ⟨addresses.val.take h.v6_len.val, configuredCidrs h.six, duplicateCidrs h.six⟩ dst
          else none ⦄ := by
  obtain ⟨staticGateway, longest, hopSpec⟩ :=
    next_hop6_at_static_spec mem h addresses table readAddresses addressBound readTable dst h.now
  refine ⟨staticGateway, longest, ?_⟩
  unfold Host.next_hop6_v6 Host.next_hop6
  step with holds6_spec mem h addresses readAddresses addressBound src as ⟨held, heldEq⟩
  rw [← heldEq]
  cases held with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
  | true =>
    simp only [↓reduceIte]
    step with hopSpec as ⟨result, resultEq⟩
    cases hop : hop6Of (staticGateway.getD h.config.gateway6)
        ⟨addresses.val.take h.v6_len.val, configuredCidrs h.six, duplicateCidrs h.six⟩ dst with
    | none =>
      rw [hop, Option.map_none] at resultEq
      subst result
      simp only [WP.spec_ok]
    | some gateway =>
      rw [hop, Option.map_some] at resultEq
      subst result
      simp only [lift, bind_ok, WP.spec_ok, Option.some.injEq]
      apply UScalar.eq_of_val_eq
      rw [u128_from_be_bytes_val, u128_to_be_bytes_wire, beNat_natBytes]
      have fits : gateway.val < 256 ^ 16 := by have := u128_lt gateway; norm_num at *; omega
      exact Nat.mod_eq_of_lt fits

#print axioms next_hop6_at_static_spec
#print axioms next_hop6_v6_static_spec

end IpLayerHost
