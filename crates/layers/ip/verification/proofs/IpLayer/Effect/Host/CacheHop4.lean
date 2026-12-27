import FictionetLayerIp.Groups.Host_cache_hop4
import CodecMeaning

/-! # `Host::cache_hop4`, the one place proofs read it

`cache_hop4` fills the last-route cache of IPv4 with the next hop of one
destination, or empties it. It fills it only where that hop answers for every
source and TOS the host may send with (`OneHop4`). It writes no other field:
a Redirect the host holds stays. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpEffect

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {host after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {source destination : U32} {tos : U8}

/-- The next hop to a destination is one for every source and TOS: the host has one IPv4 address,
no static route and no Redirect, and `source` is neither in `0/8` nor link-local. -/
structure OneHop4 (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (source : U32) : Prop where
  address : host.v4_len = 1#usize
  noRedirect : host.redirect4_set = false
  noRoute : host.routes4_len = 0#usize
  assigned : source.val / 2 ^ 24 ≠ 0
  notLinkLocal : source.val / 2 ^ 16 ≠ 43518

/-- What `Host.cache_hop4 mem host source destination tos` leaves of the host. -/
inductive CacheHop4Run (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (source destination : U32) (tos : U8) :
    Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → Prop
  /-- The cache holds the route table's next hop. -/
  | filled {hop : Option U32} (one : OneHop4 host source)
      (route : Host.next_hop4_for_at mem host source destination tos host.now = ok hop) :
      CacheHop4Run mem host source destination tos
        { host with last4 := (destination, hop), last4_until := core.num.U64.MAX }
  /-- The cache is empty. -/
  | emptied (many : ¬ OneHop4 host source) :
      CacheHop4Run mem host source destination tos
        { host with last4 := (0#u32, none), last4_until := core.num.U64.MAX }

theorem cache_hop4_effect :
    Host.cache_hop4 mem host source destination tos = ok after ↔
      CacheHop4Run mem host source destination tos after := by
  obtain ⟨top8, shift8, value8, _⟩ := Library.ok_of_spec
    (U32.ShiftRight_IScalar_spec source 24#i32 (by decide) (by decide))
  obtain ⟨top16, shift16, value16, _⟩ := Library.ok_of_spec
    (U32.ShiftRight_IScalar_spec source 16#i32 (by decide) (by decide))
  rw [Nat.shiftRight_eq_div_pow] at value8 value16
  unfold Host.cache_hop4
  simp only [shift8, shift16, bind_ok]
  split <;> rename_i chosen <;>
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, Bool.not_eq_true] at chosen
  · obtain ⟨⟨⟨⟨address, noRedirect⟩, noRoute⟩, assigned⟩, notLinkLocal⟩ := chosen
    have one : OneHop4 host source := ⟨address, noRedirect, noRoute,
      fun zero => assigned (UScalar.eq_of_val_eq (value8.trans zero)),
      fun zero => notLinkLocal (UScalar.eq_of_val_eq (value16.trans zero))⟩
    constructor <;> intro run
    · obtain ⟨_, route, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      exact .filled one route
    · cases run with
      | filled _ route => rw [route, bind_ok]
      | emptied many => exact absurd one many
  · have many : ¬ OneHop4 host source := fun one => chosen
      ⟨⟨⟨⟨one.address, one.noRedirect⟩, one.noRoute⟩,
        fun zero => one.assigned (value8.symm.trans (congrArg UScalar.val zero))⟩,
        fun zero => one.notLinkLocal (value16.symm.trans (congrArg UScalar.val zero))⟩
    constructor <;> intro run
    · cases Library.ok_inj run
      exact .emptied many
    · cases run with
      | filled one _ => exact absurd one many
      | emptied => rfl

/-- `cache_hop4` writes the last-route cache of IPv4 and nothing else. -/
theorem cache_hop4_writes (run : Host.cache_hop4 mem host source destination tos = ok after) :
    ∃ last until_, after = { host with last4 := last, last4_until := until_ } := by
  cases cache_hop4_effect.mp run <;> exact ⟨_, _, rfl⟩

end IpEffect
