import IpLayer.Top.Inside.Event
import IpLayer.Top.Routed.FirstHop6

/-! # An IPv6 source inside the host has a next hop

It is on a network of the host, or a route of the host leads there. So an ICMPv6 error about a packet that the host sent
to itself never stays back for want of a hop. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {h : Hosted} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {st : IpEvolvedState} {now : U64}

theorem RoutedAt.hop_to_self6 (at_ : RoutedAt mem c₀ h s st) {d : U128}
    (self : st.ToSelf c₀ now.val (natBytes 16 d.val))
    (source : List UInt8) :
    ∃ hop, OrderedFirstHopWithStatic h.host h.routes4 h.routes6 st.q.paths now.val
      ⟨true, source, natBytes 16 d.val, 0⟩ hop := by
  have held {a : U128} (own : (st.hostConfig c₀).own6 (natBytes 16 a.val) = true) :
      ∃ e ∈ h.addresses6.held, a = e.address := by
    rw [at_.host, hostOf_own6, List.any_eq_true] at own
    obtain ⟨e, inside, same⟩ := own
    exact ⟨e, inside, UScalar.eq_of_val_eq (natBytes16_inj _ _ (u128_lt _) (u128_lt _) (eq_of_beq same))⟩
  have first := at_.inv.paths.first_hop6 at_.entries6 (selectRoute6_longest _ d now) h.addresses4 h.addresses6 h.routes4
    h.groups4 h.groups6 source 0
  suffices some_ : hop6Of (router6 h.config h.routes6 d now) h.addresses6 d ≠ none by
    obtain ⟨hop, is⟩ := Option.ne_none_iff_exists'.mp some_
    rw [is] at first
    exact ⟨_, first⟩
  unfold hop6Of
  split_ifs with here zero
  · nofun
  · rcases at_.self6 self with own | ⟨clock, when_, takes, -⟩
    · obtain ⟨e, inside, rfl⟩ := held own
      exact (here (.inr (.inr (List.any_eq_true.mpr ⟨e, List.mem_append_left _ inside, beq_self_eq_true _⟩)))).elim
    · obtain rfl : clock = now := UScalar.eq_of_val_eq when_
      simp only [IpEvolvedState.takes6, Bool.and_eq_true, Option.any_eq_true] at takes
      obtain ⟨-, router, chosen, own⟩ := takes
      rw [at_.routes6] at chosen
      rw [router6, chosen, Option.getD_some] at zero
      obtain ⟨e, inside, rfl⟩ := held (a := router)
        (List.any_eq_true.mpr ((List.any_eq_true.mp own).imp fun _ there => ⟨there.1, beq_iff_eq.mpr (eq_of_beq there.2).symm⟩))
      exact ((at_.inv.cfgOk.addrs6_ok e inside).2.2.1 (by rw [zero]; rfl)).elim
  · nofun

end IpLayerTop
