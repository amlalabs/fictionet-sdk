import IpLayer.Effect.Ip.Unreachable
import IpLayer.Lemmas.Host.StaticRouteLifetime
import IpLayer.Lemmas.Wire
import IpLayer.Top.Routes.DefaultPlace

/-! # `Ip::pass_default`: the default route through a silent router is passed over -/

open Aeneas Aeneas.Std Result
open Machines (callNow callNow_val)
open fictionet_layer_ip IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The host `after` begins the round of its default routes behind the one that `before` used, if that one went through the
silent router `hop`. Else nothing moved. `rows4` and `rows6` are the static routes. -/
structure PassedDefault (rows4 : List routes.Route4) (rows6 : List routes.Route6) (hop : List UInt8)
    (before after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    Prop extends IpEffect.DefaultsMoved before after where
  default4 : after.default4.val = passedDefault (liveDefault4 before.now.val)
    (fun row => decide (natBytes 4 row.gateway.val = hop)) before.default4.val rows4
  default6 : after.default6.val = passedDefault (liveDefault6 before.now.val)
    (fun row => decide (natBytes 16 row.gateway.val = hop)) before.default6.val rows6

/-- The clock that the host moves on to when a router was silent. -/
theorem later_clock (now before : U64) :
    (if callNow (callNow now) > before then callNow (callNow now) else before).val = max (callNow now).val before.val := by
  have := callNow_val now
  have := callNow_val (callNow now)
  split <;> scalar_tac

/-- No default route goes through the router, so the round begins where it did. -/
theorem passedDefault_none {α : Type} {live through : α → Bool} {first : Nat} {rows : List α}
    (none_ : ∀ row, through row = false) : passedDefault live through first rows = first := by
  unfold passedDefault
  split <;> [skip; rfl]
  rw [(Option.any_eq_false _ _).mpr fun row _ => by simp [none_ row]]; rfl

theorem pass_default_spec {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {table4 : Slice routes.Route4} {table6 : Slice routes.Route6}
    (read4 : mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst.as_ref ip.host.routes4 = ok table4)
    (read6 : mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref ip.host.routes6 = ok table6)
    (hop : fictionet_core.addresses.Address) :
    ∃ host, Ip.pass_default mem ip hop = ok { ip with host } ∧
      PassedDefault (table4.val.take ip.host.routes4_len.val) (table6.val.take ip.host.routes6_len.val) (addrOf hop)
        ip.host host := by
  unfold Ip.pass_default
  cases hop with
  | V4 router =>
    obtain ⟨next, run, value⟩ := ok_of_spec (pass_default4_spec table4 ip.host.routes4_len ip.host.default4
      (core.num.U32.from_be_bytes router) ip.host.now)
    refine ⟨{ ip.host with default4 := next }, by simp [read4, run, lift], ⟨rfl, .inl rfl⟩, ?_, ?_⟩
    · rw [value]
      congr 1; funext row
      rw [addrOf, ← u32_from_be_bytes_wire]
      exact decide_eq_decide.mpr ⟨fun same => same ▸ rfl, fun same => UScalar.eq_of_val_eq (natBytes4_inj _ _ row.gateway.hBounds (UScalar.hBounds _) same)⟩
    · refine (passedDefault_none fun row => decide_eq_false fun same => ?_).symm
      simpa [addrOf] using congrArg List.length same
  | V6 router =>
    obtain ⟨next, run, value⟩ := ok_of_spec (pass_default6_spec table6 ip.host.routes6_len ip.host.default6
      (core.num.U128.from_be_bytes router) ip.host.now)
    refine ⟨{ ip.host with
      default6 := next, last6 := (0#u128, 0#u128, none), last6_until := core.num.U64.MAX }, by simp [read6, run, lift],
      ⟨rfl, .inr ⟨rfl, rfl⟩⟩, ?_, ?_⟩
    · refine (passedDefault_none fun row => decide_eq_false fun same => ?_).symm
      simpa [addrOf] using congrArg List.length same
    · rw [value]
      congr 1; funext row
      rw [addrOf, ← u128_from_be_bytes_wire]
      exact decide_eq_decide.mpr ⟨fun same => same ▸ rfl, fun same => UScalar.eq_of_val_eq (natBytes16_inj _ _ row.gateway.hBounds (UScalar.hBounds _) same)⟩

/-- The same once the clock moved on to `now`: that leaves the static routes. -/
theorem set_now_pass_default {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {clocked : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
    {table4 : Slice routes.Route4} {table6 : Slice routes.Route6}
    (read4 : mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst.as_ref ip.host.routes4 = ok table4)
    (read6 : mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref ip.host.routes6 = ok table6)
    (timed : Host.set_now mem ip.host now = ok clocked) (hop : fictionet_core.addresses.Address) :
    ∃ host, Ip.pass_default mem { ip with host := clocked } hop = ok { ip with host } ∧
      PassedDefault (table4.val.take ip.host.routes4_len.val) (table6.val.take ip.host.routes6_len.val) (addrOf hop)
        clocked host := by
  have same := Library.ok_inj ((IpLayerHost.set_now_route_cache_eq mem ip.host now).symm.trans timed)
  have passes := pass_default_spec (ip := { ip with host := clocked }) (table4 := table4) (table6 := table6)
    (by rw [← same]; exact read4) (by rw [← same]; exact read6) hop
  rwa [show clocked.routes4_len = ip.host.routes4_len by rw [← same],
    show clocked.routes6_len = ip.host.routes6_len by rw [← same]] at passes

end IpLayerTop
