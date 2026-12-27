import IpLayer.Effect.Ip.Unreachable
import IpLayer.Lemmas.FrontFitting
import IpLayer.Lemmas.Host.StaticRouteLifetime
import IpLayer.Top.Rfc.IpRelAged
import IpLayer.Top.Routes.PassDefault

/-! # A silent router on a host without static routes

Such a host has no other default route to take. Its clock goes on, and the rules age its estimates. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend IpEffect
open FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {H : Whole.Hosts} {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
  {ct : Whole.State → Prop} {zeroOk : FictionetSpec.Ip.Host.Zero → Prop} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {l : List Whole.Ev} {h : List IpEv} {q : Whole.State}

/-- What holds of IP goes on when a router was silent, at the later clock. -/
theorem IpInv.after_silence (inv : IpInv mem c e4 e6 g4 g6 s q) (now : U64) (hop : fictionet_core.addresses.Address) :
    ∃ s', afterSilence mem true now hop s = ok s' ∧ IpInv mem c e4 e6 g4 g6 s' q ∧
      s'.host.now.val = max (callNow now).val s.host.now.val ∧ s'.host.ident4 = s.host.ident4 := by
  have below := inv.nowBelowMax
  have small := callNow_val now
  have clock := set_now_route_cache_eq mem s.host (callNow now)
  have value := later_clock now s.host.now
  generalize (if callNow (callNow now) > s.host.now then callNow (callNow now) else s.host.now) = later at clock value
  obtain ⟨_, -, table4, -⟩ := inv.memLaws.lawR4 s.host.routes4
  obtain ⟨_, -, table6, -⟩ := inv.memLaws.lawR6 s.host.routes6
  obtain ⟨host, passes, passed⟩ := set_now_pass_default table4 table6 clock hop
  refine ⟨{ s with host }, by simp only [afterSilence, ↓reduceIte, clock, Std.bind_ok, passes], ?_, ?_, ?_⟩
  · have timed := IpLayerV4.ipInv_with_now inv later (by omega) (by omega)
    rw [passed.host]
    refine IpInvFrame.inv_frame timed [.last4, .last4Until, .last6, .last6Until, .default4, .default6] [] (by ip_frame_same)
      (by ip_frame_same) ?_
    ip_frame_rest
    case last4 =>
      intro d nh same
      dsimp only at same
      split at same
      · cases same
      · exact inv.last4 d nh same
    case last4Redir =>
      intro set
      dsimp only
      split
      · rfl
      · exact inv.last4Redir set
    case last6 =>
      intro src dst nh same
      dsimp only at same
      rcases passed.last6 with kept | ⟨cleared, -⟩
      · rw [(Prod.mk.inj (Prod.mk.inj kept).2).1] at same
        dsimp only at same
        split at same
        · cases same
        · exact inv.last6 src dst nh same
      · cases cleared.symm.trans same
  · rw [passed.host]; exact value
  · rw [passed.host]

/-- The rules go on with IP: at most one event `age` at the clock of the call. -/
theorem IpRelAt.after_silence (rel : IpRelAt mem H c e4 e6 g4 g6 ct zeroOk s l h q) (silent : Bool) (now : U64)
    (hop : fictionet_core.addresses.Address) :
    ∃ s' es q', afterSilence mem silent now hop s = ok s' ∧ IpRelAt mem H c e4 e6 g4 g6 ct zeroOk s' (l ++ es) h q' ∧
      (Whole.wholeAnyIds4 H ipChoices).At ((Whole.wholeAnyIds4 H ipChoices).clock l now) es := by
  cases silent with
  | false => exact ⟨s, [], q, rfl, by simpa using rel, by simp [Machines.Rfc.At]⟩
  | true =>
    obtain ⟨s', run, inv, clock, same⟩ := IpInv.after_silence rel.inv now hop
    obtain ⟨ev, qa, age⟩ := IpLayerAge.ip_age inv s'.host.now.val (by have := rel.inv.agedLe; omega) le_rfl
    refine ⟨s', [ev], qa, run, rel.aged_to age (IpLayerId4.hostIds_idle same (by omega)), fun x here t timed => ?_⟩
    obtain rfl := List.mem_singleton.mp here
    rw [Whole.io_time age.time_eq, Option.some.injEq] at timed
    change _ = max (Machines.callTime now) ((Whole.wholeAnyIds4 H ipChoices).latest l)
    rw [← timed, clock, rel.now_eq, callNow_val]
    rfl

end IpLayerTop
