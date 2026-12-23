import IpLayer.Top.Routes.Lookup4Loop
import Library

/-! # `Host::any_ip_ours4` and `Host::any_ip_ours6` (`layers/ip/src/v4.rs`, `v6.rs`)

Which addresses `any_ip` takes in (`any_ip_ours4_accepts`, `any_ip_ours6_accepts`): none
with it off or without a static route (`IpInv0.routes4Empty`, `routes6Empty`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
open FictionetSpec.Ip
set_option autoImplicit false

namespace IpEffect
open IpLayerRoutes

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- An address is among the configured ones exactly when its bits are. -/
private theorem any_address4 (held : List Cidr4) (a : U32) :
    held.any (fun c => decide (c.address = a)) = true ↔ a.bv ∈ held.map (fun c => c.address.bv) := by
  simp only [List.any_eq_true, List.mem_map, decide_eq_true_eq]
  exact ⟨fun ⟨c, inside, same⟩ => ⟨c, inside, congrArg _ same⟩,
    fun ⟨c, inside, same⟩ => ⟨c, inside, UScalar.eq_of_val_eq (congrArg BitVec.toNat same)⟩⟩

/-- An address is among the configured ones exactly when its bits are. -/
private theorem any_address6 (held : List Cidr6) (a : U128) :
    held.any (fun c => decide (c.address = a)) = true ↔ a.bv ∈ held.map (fun c => c.address.bv) := by
  simp only [List.any_eq_true, List.mem_map, decide_eq_true_eq]
  exact ⟨fun ⟨c, inside, same⟩ => ⟨c, inside, congrArg _ same⟩,
    fun ⟨c, inside, same⟩ => ⟨c, inside, UScalar.eq_of_val_eq (congrArg BitVec.toNat same)⟩⟩

/-- IPv4 `any_ip` acceptance (`v4.Host.any_ip_ours4`): accepts a valid unicast
destination iff `any_ip` is enabled and its longest-prefix unexpired static
route points to one of this host's own IPv4 addresses. -/
theorem any_ip_ours4_accepts
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s4 : Slice Cidr4) (sr4 : Slice routes.Route4)
    (hs4 : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref h.v4 = ok s4)
    (hsr4 : mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst.as_ref h.routes4 = ok sr4)
    (hle4 : h.v4_len.val ≤ s4.length) (dst : U32) :
    ∃ b, v4.Host.any_ip_ours4 mem h dst = ok b ∧
      AnyIpAccepts4 h.config.any_ip
        ((s4.val.take h.v4_len.val).map (fun c => c.address.bv))
        ((sr4.val.take h.routes4_len.val).map (fun r =>
          ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩))
        dst.bv h.now.val false b := by
  have hspec : v4.Host.any_ip_ours4 mem h dst ⦃ b =>
      AnyIpAccepts4 h.config.any_ip
        ((s4.val.take h.v4_len.val).map (fun c => c.address.bv))
        ((sr4.val.take h.routes4_len.val).map (fun r =>
          ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩))
        dst.bv h.now.val false b ⦄ := by
    unfold v4.Host.any_ip_ours4
    by_cases hany : h.config.any_ip = true
    · simp only [hany, ↓reduceIte]
      step with is_unicast4_spec dst as ⟨bu, hbu⟩
      by_cases hbu_t : bu = true
      · simp only [hbu_t, ↓reduceIte, hsr4, bind_ok]
        have huni : validUnicast4 dst.bv := hbu.mp hbu_t
        obtain ⟨res, hres, hlpm⟩ := lookup4_rfc sr4 h.routes4_len dst h.now
        change LongestPrefixRoute4 ((sr4.val.take h.routes4_len.val).map (fun r =>
          ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩))
          dst.bv h.now.val (res.map UScalar.bv) at hlpm
        rw [hres, bind_ok]
        cases res with
        | none =>
          simp only [WP.spec_ok]
          refine AnyIpAccepts4Fields.spec ⟨fun hf => Bool.noConfusion hf, fun hq => ?_⟩
          obtain ⟨gw, hgw⟩ := hq.routed
          obtain ⟨r, hbest⟩ := hgw.best
          exact absurd hbest.route_matches (hlpm r hbest.mem)
        | some gw =>
          apply WP.spec_mono (IpLayerHost.holds4_spec mem h s4 hs4 hle4 gw)
          intro b value
          have hb := (Bool.eq_iff_iff.mp value).trans (any_address4 _ gw)
          exact AnyIpAccepts4Fields.spec
            ⟨fun hbt => { any_ip := rfl, not_link_broadcast := rfl, unicast := huni,
                          routed_own := ⟨gw.bv, hlpm, hb.mp hbt⟩ },
             fun hq => hb.mpr (hq.routes_own gw.bv hlpm)⟩
      · simp only [hbu_t, Bool.false_eq_true, ↓reduceIte, WP.spec_ok, AnyIpAccepts4]
        refine ⟨fun hf => False.elim hf, ?_⟩
        rintro ⟨_, _, huni, _⟩
        exact absurd (hbu.mpr huni) hbu_t
    · have hany_f : h.config.any_ip = false := Bool.eq_false_iff.mpr hany
      simp only [hany_f, Bool.false_eq_true, ↓reduceIte, WP.spec_ok, AnyIpAccepts4]
      exact ⟨fun hf => False.elim hf, fun ⟨ha, _⟩ => False.elim ha⟩
  exact ok_of_spec hspec

/-- IPv6 `any_ip` acceptance (`v6.Host.any_ip_ours6`): accepts a valid unicast
destination iff `any_ip` is enabled and its longest-prefix unexpired static
route points to one of this node's own IPv6 addresses. -/
theorem any_ip_ours6_accepts
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s6 : Slice Cidr6) (sr6 : Slice routes.Route6)
    (hs6 : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref h.v6 = ok s6)
    (hsr6 : mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref h.routes6 = ok sr6)
    (hle6 : h.v6_len.val ≤ s6.length) (dst : U128) :
    ∃ b, v6.Host.any_ip_ours6 mem h dst = ok b ∧
      AnyIpAccepts6 h.config.any_ip
        ((s6.val.take h.v6_len.val).map (fun c => c.address.bv))
        ((sr6.val.take h.routes6_len.val).map (fun r =>
          ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩))
        dst.bv h.now.val b := by
  have hspec : v6.Host.any_ip_ours6 mem h dst ⦃ b =>
      AnyIpAccepts6 h.config.any_ip
        ((s6.val.take h.v6_len.val).map (fun c => c.address.bv))
        ((sr6.val.take h.routes6_len.val).map (fun r =>
          ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩))
        dst.bv h.now.val b ⦄ := by
    unfold v6.Host.any_ip_ours6
    by_cases hany : h.config.any_ip = true
    · simp only [hany, ↓reduceIte]
      step with is_unicast6_spec dst as ⟨bu, hbu⟩
      by_cases hbu_t : bu = true
      · simp only [hbu_t, ↓reduceIte, hsr6, bind_ok]
        have huni : validUnicast6 dst.bv := hbu.mp hbu_t
        obtain ⟨res, hres, hlpm⟩ := lookup6_rfc sr6 h.routes6_len dst h.now
        change LongestPrefixRoute6 ((sr6.val.take h.routes6_len.val).map (fun r =>
          ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩))
          dst.bv h.now.val (res.map UScalar.bv) at hlpm
        rw [hres, bind_ok]
        cases res with
        | none =>
          simp only [WP.spec_ok]
          refine AnyIpAccepts6Fields.spec ⟨fun hf => Bool.noConfusion hf, fun hq => ?_⟩
          obtain ⟨gw, hgw⟩ := hq.routed
          obtain ⟨r, hbest⟩ := hgw.best
          exact absurd hbest.route_matches (hlpm r hbest.mem)
        | some gw =>
          apply WP.spec_mono (IpLayerHost.own6_spec mem h s6 hs6 hle6 gw)
          intro b value
          have hb := (Bool.eq_iff_iff.mp value).trans (any_address6 _ gw)
          exact AnyIpAccepts6Fields.spec
            ⟨fun hbt => { any_ip := rfl, unicast := huni, routed_own := ⟨gw.bv, hlpm, hb.mp hbt⟩ },
             fun hq => hb.mpr (hq.routes_own gw.bv hlpm)⟩
      · simp only [hbu_t, Bool.false_eq_true, ↓reduceIte, WP.spec_ok, AnyIpAccepts6]
        refine ⟨fun hf => False.elim hf, ?_⟩
        rintro ⟨_, huni, _⟩
        exact absurd (hbu.mpr huni) hbu_t
    · have hany_f : h.config.any_ip = false := Bool.eq_false_iff.mpr hany
      simp only [hany_f, Bool.false_eq_true, ↓reduceIte, WP.spec_ok, AnyIpAccepts6]
      exact ⟨fun hf => False.elim hf, fun ⟨ha, _⟩ => False.elim ha⟩
  exact ok_of_spec hspec

/-- `any_ip` off takes nothing in. -/
theorem any_ip_ours4_closed (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (a : U32)
    (off : h.config.any_ip = false) : v4.Host.any_ip_ours4 mem h a = ok false := by
  unfold v4.Host.any_ip_ours4
  simp [off]

/-- `any_ip` off takes nothing in. -/
theorem any_ip_ours6_closed (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (a : U128)
    (off : h.config.any_ip = false) : v6.Host.any_ip_ours6 mem h a = ok false := by
  unfold v6.Host.any_ip_ours6
  simp [off]

end IpEffect

namespace IpLayerRoutes

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- An address `any_ip` takes in is unicast, and its route leads to a gateway
the host holds, with `any_ip` on. -/
theorem any_ip_ours4_taken (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {a : U32}
    (taken : v4.Host.any_ip_ours4 mem h a = ok true) :
    h.config.any_ip = true ∧ routes.is_unicast4 a = ok true ∧
      ∃ table gateway, mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst.as_ref h.routes4 = ok table ∧
        routes.lookup4 table h.routes4_len a h.now = ok (some gateway) ∧
        Host.holds4 mem h gateway = ok true := by
  unfold v4.Host.any_ip_ours4 at taken
  split at taken
  · rename_i anyIp
    obtain ⟨_, unicast, taken⟩ := Library.bind_ok_inv taken
    split at taken
    · rename_i onlyUnicast
      obtain ⟨table, tableRead, taken⟩ := Library.bind_ok_inv taken
      obtain ⟨next, lookedUp, taken⟩ := Library.bind_ok_inv taken
      cases next with
      | none => simp at taken
      | some gateway =>
        rw [onlyUnicast] at unicast
        exact ⟨anyIp, unicast, table, gateway, tableRead, lookedUp, taken⟩
    · simp at taken
  · simp at taken

/-- An address `any_ip` takes in is unicast, and its route leads to a gateway
the host holds, with `any_ip` on. -/
theorem any_ip_ours6_taken (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {a : U128}
    (taken : v6.Host.any_ip_ours6 mem h a = ok true) :
    h.config.any_ip = true ∧ routes.is_unicast6 a = ok true ∧
      ∃ table gateway, mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref h.routes6 = ok table ∧
        routes.lookup6 table h.routes6_len a h.now = ok (some gateway) ∧
        v6.Host.own6 mem h gateway = ok true := by
  unfold v6.Host.any_ip_ours6 at taken
  split at taken
  · rename_i anyIp
    obtain ⟨_, unicast, taken⟩ := Library.bind_ok_inv taken
    split at taken
    · rename_i onlyUnicast
      obtain ⟨table, tableRead, taken⟩ := Library.bind_ok_inv taken
      obtain ⟨next, lookedUp, taken⟩ := Library.bind_ok_inv taken
      cases next with
      | none => simp at taken
      | some gateway =>
        rw [onlyUnicast] at unicast
        exact ⟨anyIp, unicast, table, gateway, tableRead, lookedUp, taken⟩
    · simp at taken
  · simp at taken

end IpLayerRoutes

namespace IpLayerNoRoutes
open IpLayerRoutes

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

theorem lookup4_none (table : Slice routes.Route4) (a : U32) (now : U64) :
    routes.lookup4 table 0#usize a now = ok none := by
  obtain ⟨found, run, longest⟩ := lookup4_rfc table 0#usize a now
  cases found with
  | none => exact run
  | some gateway => obtain ⟨_, inside, _⟩ := longest; simp at inside

theorem any_ip_ours4_noRoutes {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (laws : IpLayerWire.MemLaws mem) {h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (empty : h.routes4_len = 0#usize) (a : U32) : v4.Host.any_ip_ours4 mem h a = ok false := by
  obtain ⟨table, _, read, _⟩ := laws.lawR4 h.routes4
  obtain ⟨b, unicast, _⟩ := ok_of_spec (is_unicast4_spec a)
  unfold v4.Host.any_ip_ours4
  rw [unicast, read, empty]
  simp only [bind_ok, lookup4_none]
  split <;> first | rfl | (split <;> rfl)

theorem lookup6_none (table : Slice routes.Route6) (a : U128) (now : U64) :
    routes.lookup6 table 0#usize a now = ok none := by
  obtain ⟨found, run, longest⟩ := lookup6_rfc table 0#usize a now
  cases found with
  | none => exact run
  | some gateway => obtain ⟨_, inside, _⟩ := longest; simp at inside

theorem any_ip_ours6_noRoutes {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (laws : IpLayerWire.MemLaws mem) {h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (empty : h.routes6_len = 0#usize) (a : U128) : v6.Host.any_ip_ours6 mem h a = ok false := by
  obtain ⟨table, _, read, _⟩ := laws.lawR6 h.routes6
  obtain ⟨b, unicast, _⟩ := ok_of_spec (is_unicast6_spec a)
  unfold v6.Host.any_ip_ours6
  rw [unicast, read, empty]
  simp only [bind_ok, lookup6_none]
  split <;> first | rfl | (split <;> rfl)

end IpLayerNoRoutes

namespace IpLayerHost

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

theorem any_ip_ours4_reads (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {a b : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (same : SameRouting a b) (x : U32) :
    v4.Host.any_ip_ours4 mem a x = v4.Host.any_ip_ours4 mem b x := by
  unfold v4.Host.any_ip_ours4
  simp only [same.config, same.routes4, same.routes4_len, same.now, holds4_reads mem same]

theorem any_ip_ours6_reads (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {a b : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (same : SameRouting a b) (x : U128) :
    v6.Host.any_ip_ours6 mem a x = v6.Host.any_ip_ours6 mem b x := by
  unfold v6.Host.any_ip_ours6
  simp only [same.config, same.routes6, same.routes6_len, same.now, own6_reads mem same]

end IpLayerHost
