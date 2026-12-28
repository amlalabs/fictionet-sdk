import StackProofs.Top.Glue.PollAnyIpSender4Native
import IpLayer.Top.Routed.StaticHop4

/-! The static router under which an IPv4 send from any source has the first hop its header found,
or none when it found none: in the path state itself when no stale default stands against the
router, and in the view a wrap reads in every case. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

variable {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4} {g4 : List U32}
  {g6 : List U128} {redir : Option (U32 × U32 × U8 × U32)} {st : HostPaths} {now : U64} {router src dst nh : U32} {tos : U8}

theorem sender4_firstHop_none (valid : RoutedPaths c redir router st) (usable : RedirUnicast e4 redir router)
    (found : SenderHop4 c e4 r4 router redir now src dst tos none)
    (fresh : (∃ gw : U32, LongestPrefixRoute4 (r4.map toSpecRoute4) dst.bv now.val (some gw.bv)) →
      (∀ e, st.route ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ = some e → e.insteadOf ≠ none) ∨
        c.gateway4 = 0#u32 ∨ bcastHop4 e4 c.gateway4 = true) :
    ∃ sg4, (∀ gw, sg4 = some gw →
        LongestPrefixRoute4 (r4.map toSpecRoute4) dst.bv now.val (some gw.bv)) ∧
      ¬ ∃ hop, FirstHop (hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none)
          (senderAddress4 c e4 r4 now src dst)) st ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ hop := by
  obtain ⟨sg4, longest, missing⟩ := found
  cases near : takenSender4 c e4 r4 now src && takenDirect4 e4 src dst with
  | true => simp [senderHop4, near] at missing
  | false =>
    refine ⟨sg4, fun gw is => by subst is; exact longest, fun ⟨hop, first⟩ => ?_⟩
    refine no_firstHop_of_hop4Routed_none (e6 := e6) (g4 := g4) (g6 := g6) valid usable (senderHop4_none missing).symm
      (fun some_ => ?_) ⟨hop, (firstHop4_sender_far near).mp first⟩
    obtain ⟨gw, rfl⟩ := Option.ne_none_iff_exists'.mp some_
    exact fresh ⟨gw, longest⟩

#print axioms sender4_firstHop_none

end StackGlue.Poll
