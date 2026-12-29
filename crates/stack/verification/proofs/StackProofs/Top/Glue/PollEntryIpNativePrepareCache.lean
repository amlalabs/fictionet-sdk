import IpLayer.Top.SendKeepsRouting
import IpLayer.Lemmas.PrepareMoves
import StackProofs.Top.Glue.PollEntryIpNativeCacheClock
import StackProofs.Lemmas.Driven.IpMemory

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_ip
open Machines
open StackDriven.Prepare (ipLayer)
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory}

/-- Native IP preparation preserves the IPv6 route count. With a static route
installed it brings IP to the poll clock, and with an IPv6 one it leaves a future
cache deadline, for either an offered frame or a quiet result. -/
theorem ipNative_prepare_last6Fresh
    {s next : StackDriven.IpState im} {tick : U64}
    {header : Option (layer.Header (fictionet_interface_packets.Frame U32))}
    (hClock : s.host.now.val ≤ callTime tick)
    (hPrepare : (ipLayer im).prepare s tick = ok (header, next)) :
    next.host.routes6_len = s.host.routes6_len ∧
      (HasRoutes next → next.host.now.val = callTime tick) ∧
      IpSendLast6Fresh (triedRoutes6 next) next := by
  obtain ⟨_, start, -, set, moves, -⟩ := IpLayerMoves.prepare_moves StackDriven.ipMem_laws hPrepare
  have kept := IpLayerTop.prepare_keeps_routing hPrepare
  have fresh (live : HasRoutes next) :
      next.host.now.val = callTime tick ∧ next.host.now.val < next.host.last6_until.val := by
    have routed : ((s.host.routes4_len ||| s.host.routes6_len) != 0#usize) = true := by
      rw [bne_iff_ne, ne_eq, IpEffect.no_routes_iff, IpEffect.NoRoutes, not_and_or]
      exact live.of_lens kept.routes4_len kept.routes6_len
    rw [ite_eq_left routed,
      IpLayerHost.set_now_route_cache_eq_of_le (ipMem im) _ _ (by rwa [callNow_callNow, callNow_val]), callNow_callNow] at set
    cases Library.ok_inj set
    have called : (callNow tick).val = callTime tick := callNow_val tick
    have below : callTime tick < core.num.U64.MAX.val := by
      rw [IpLayerReassemble.u64_max_val]; unfold callTime; scalar_tac
    have clock := moves.clock
    have late := moves.late
    dsimp only at clock late
    have at_ : next.host.now.val = callTime tick := by omega
    refine ⟨at_, ?_⟩
    rcases moves.last6 with ⟨-, until_⟩ | ⟨-, until_⟩ <;> rw [until_, at_]
    · dsimp only
      split
      · exact below
      · rename_i later
        have : ¬ s.host.last6_until.val ≤ (callNow tick).val := later
        omega
    · exact below
  exact ⟨kept.routes6_len, fun live => (fresh live).1, fun live => .inr (fresh (.of_routes6 live)).2⟩

#print axioms ipNative_prepare_last6Fresh

end StackGlue.Poll
