import FictionetLayerTcp
import TcpLayer.Lemmas.Scoreboard

/-! # `matches_peer` is `matches_row` on the segment's ends

`find_for` compares a row against the incoming network and ports in place
(`matches_peer`); `matches_row` compares it against `Ends`. For the ends
`ends_of` builds from the segment they answer alike. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerCalls

open TcpLayerScoreboard (ok_inj)

theorem matches_peer_eq_matches_row {B E : Type} (row : conn.Conn B E)
    (network : fictionet_proto_tcp.segment.Network) (sp dp : U16) (ends : conn.Ends)
    (hends : ends_of network sp dp = ok ends) :
    matches_peer row network sp dp = matches_row row ends := by
  have hb_eq : bound_to_peer row.bound network = bound_to row.bound ends.network := by
    cases network <;> unfold ends_of at hends <;> obtain rfl := ok_inj hends <;>
      cases row.bound <;> rfl
  have hs_eq : (if (row.ends.local_port != dp) || (row.ends.remote_port != sp) then ok Match.No else
      match (generalizing := false) row.ends.network with
      | .V4 l r => match (generalizing := false) network with
        | .V4 p u => if (l = u) && (r = p) then ok Match.Connection else ok Match.No
        | .V6 _ _ => ok Match.No
      | .V6 l r => match (generalizing := false) network with
        | .V4 _ _ => ok Match.No
        | .V6 p u => if (l = u) && (r = p) then ok Match.Connection else ok Match.No) =
      (same_ends row.ends ends >>= fun b2 => if b2 then ok Match.Connection else ok Match.No) := by
    cases network <;> unfold ends_of at hends <;> obtain rfl := ok_inj hends <;>
      unfold same_ends same_addresses <;> cases row.ends.network <;>
      (try dsimp only) <;>
      by_cases h1 : row.ends.local_port = dp <;> by_cases h2 : row.ends.remote_port = sp <;>
      simp [h1, h2]
  have hdp : ends.local_port = dp := by
    cases network <;> unfold ends_of at hends <;> obtain rfl := ok_inj hends <;> rfl
  unfold matches_peer matches_peer_early matches_row
  cases row.incarnation.state <;> simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hb_eq, hdp]
  all_goals exact hs_eq

end TcpLayerCalls
