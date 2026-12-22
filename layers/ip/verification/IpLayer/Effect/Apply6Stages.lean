import FictionetLayerIp.Groups.Ip_configure6_loop
import FictionetLayerIp.Groups.Ip_apply6
import Library
import IpLayer.Lemmas.NativeOwedReturn

/-! # The stages of `Ip::apply6` and `Ip::configure6`

The one file that opens the two bodies. `apply6_stages`: `Ip::apply6` answers exactly when its two
installs and its recheck of the owed messages do, with the state they leave. `configure6_stages`:
`Ip::configure6` is `Ip::apply6` on the table its loop fills. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire

set_option autoImplicit false

namespace IpLayerSix

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The IPv6 gateway `Ip::apply6` sets: the configured router, else the one the link named. -/
def gatewayOf (six : Configured6) : U128 := if six.gateway != 0#u128 then six.gateway else six.router

/-- The host `Ip::apply6` rechecks the owed messages on: `host` with the gateway of its table, and no
IPv6 route kept from the last lookup. -/
def routedSix (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 :=
  { host with
    config := { host.config with gateway6 := gatewayOf host.six }
    last6 := (0#u128, 0#u128, none), last6_until := core.num.U64.MAX }

/-- `Ip::apply6` answers `after` exactly when, from no address held, it installs the preferred addresses
and then the deprecated ones, sets the gateway, rechecks the owed messages if there are any, and
counts one change. -/
theorem apply6_stages (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {before after : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} :
    Ip.apply6 mem before now = ok after ↔ ∃ preferred installed rechecked,
      Host.hold6 mem { before.host with v6_len := 0#usize } false = ok preferred ∧
      Host.hold6 mem preferred true = ok installed ∧
      (if installed.icmp.len = 0#usize then rechecked = routedSix installed
        else Host.revalidate_owed mem (routedSix installed) now .V6 = ok rechecked) ∧
      after = { before with host := { rechecked with six := { rechecked.six with
        changes := core.num.U64.wrapping_add rechecked.six.changes 1#u64 } } } := by
  have gateway (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
      (if host.six.gateway != 0#u128 then ok host.six.gateway else ok host.six.router : Result U128) =
        ok (gatewayOf host.six) := by
    unfold gatewayOf; split <;> rfl
  unfold Ip.apply6
  constructor
  · intro run
    obtain ⟨preferred, prefers, run⟩ := Library.bind_ok_inv run
    obtain ⟨installed, installs, run⟩ := Library.bind_ok_inv run
    rw [gateway, bind_ok] at run
    obtain ⟨rechecked, recheck, run⟩ := Library.bind_ok_inv run
    obtain ⟨changes, counted, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj counted
    refine ⟨preferred, installed, rechecked, prefers, installs, ?_, (Library.ok_inj run).symm⟩
    by_cases empty : installed.icmp.len = 0#usize
    · simp only [empty, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at recheck ⊢
      exact (Library.ok_inj recheck).symm
    · simp only [bne_iff_ne, ne_eq, empty, not_false_eq_true, ↓reduceIte] at recheck ⊢
      exact recheck
  · rintro ⟨preferred, installed, rechecked, prefers, installs, recheck, rfl⟩
    rw [prefers, bind_ok, installs, bind_ok, gateway, bind_ok]
    by_cases empty : installed.icmp.len = 0#usize
    · simp only [empty, ↓reduceIte] at recheck
      subst recheck
      simp only [empty, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_ok, lift]
      rfl
    · simp only [empty, ↓reduceIte] at recheck
      simp only [bne_iff_ne, ne_eq, empty, not_false_eq_true, ↓reduceIte, lift]
      show (Host.revalidate_owed mem (routedSix installed) now .V6 >>= _) = _
      rw [recheck]
      exact (bind_ok _ _).trans (bind_ok _ _)

/-- `Ip::configure6` answers `after` exactly when its loop fills a table and `Ip::apply6` answers
`after` on that table with the router given. -/
theorem configure6_stages (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {before after : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {addrs : Slice Cidr6} {gateway : U128} :
    Ip.configure6 mem before now addrs gateway = ok after ↔ ∃ six count,
      Ip.configure6_loop addrs before.host.six before.host.six 0#usize = ok (six, count) ∧
      Ip.apply6 mem { before with host := { before.host with six := { six with len := count, gateway } } } now =
        ok after := by
  unfold Ip.configure6
  constructor
  · intro run
    obtain ⟨⟨six, count⟩, loop, run⟩ := Library.bind_ok_inv run
    exact ⟨six, count, loop, run⟩
  · rintro ⟨six, count, loop, run⟩
    rw [loop, bind_ok]
    exact run

end IpLayerSix
