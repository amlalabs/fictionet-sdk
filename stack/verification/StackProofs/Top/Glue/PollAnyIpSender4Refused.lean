import StackProofs.Top.Glue.PollAnyIpSender4Native
import StackProofs.Top.Glue.PollEntryIpNativeHeaderRefusalsHops

/-! The static router under which an IPv4 send from any source has the first hop its header found,
or none when it found none: in the path state itself when no stale default stands against the
router, and in the view a wrap reads in every case. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

variable {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {r4 : List routes.Route4} {g4 : List U32}
  {g6 : List U128} {redir : Option (U32 × U32 × U8 × U32)} {st : HostPaths} {now : U64} {src dst nh : U32} {tos : U8}

/-- The hop found, with no special case: the configured one. -/
private theorem configured_of_far {hop : Option U32}
    (far : (takenSender4 c e4 r4 now src && takenDirect4 e4 src dst) = false)
    (found : SenderHop4 c e4 r4 redir now src dst tos hop) :
    ConfiguredHop4 c e4 r4 redir now src dst tos hop := by
  obtain ⟨gateway, longest, same⟩ := found
  exact ⟨gateway, longest, by simpa [senderHop4, far] using same⟩

private theorem near_hop {hop : Option U32}
    (near : (takenSender4 c e4 r4 now src && takenDirect4 e4 src dst) = true)
    (found : SenderHop4 c e4 r4 redir now src dst tos hop) : hop = some dst := by
  obtain ⟨_, _, same⟩ := found
  simpa [senderHop4, near] using same

theorem sender4_firstHop_some (valid : ConfiguredPaths c redir st)
    (found : SenderHop4 c e4 r4 redir now src dst tos (some nh))
    (clean : (c.gateway4 ≠ 0#u32 → bcastHop4 e4 c.gateway4 = false) ∨
      ∀ entry, st.route ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ = some entry →
        entry.gateway ≠ natBytes 4 c.gateway4.val) :
    ∃ sg4 hop, (∀ gw, sg4 = some gw →
        LongestPrefixRoute4 (r4.map toSpecRoute4) dst.bv now.val (some gw.bv)) ∧
      FirstHop (hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none)
          (senderAddress4 c e4 r4 now src dst)) st ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ hop := by
  cases near : takenSender4 c e4 r4 now src && takenDirect4 e4 src dst with
  | true => exact ⟨none, _, (fun _ h => nomatch h), (firstHop4_sender_near near).mpr rfl⟩
  | false =>
    rcases ipNative_firstHop4_of_configuredHop4_some_operative (e6 := e6) (g4 := g4) (g6 := g6) valid
        (configured_of_far near found) clean with ⟨hop, first⟩ | ⟨gw, longest, first⟩
    · exact ⟨none, hop, (fun _ h => nomatch h), (firstHop4_sender_far near).mpr first⟩
    · exact ⟨some gw, _, (fun _ h => by cases h; exact longest), (firstHop4_sender_far near).mpr first⟩

theorem sender4_firstHop_none (valid : ConfiguredPaths c redir st)
    (found : SenderHop4 c e4 r4 redir now src dst tos none)
    (fresh : (∃ gw : U32, LongestPrefixRoute4 (r4.map toSpecRoute4) dst.bv now.val (some gw.bv)) →
      st.route ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ = none ∨
        c.gateway4 = 0#u32 ∨ bcastHop4 e4 c.gateway4 = true) :
    ∃ sg4, (∀ gw, sg4 = some gw →
        LongestPrefixRoute4 (r4.map toSpecRoute4) dst.bv now.val (some gw.bv)) ∧
      ¬ ∃ hop, FirstHop (hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none)
          (senderAddress4 c e4 r4 now src dst)) st ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ hop := by
  cases near : takenSender4 c e4 r4 now src && takenDirect4 e4 src dst with
  | true => cases near_hop near found
  | false =>
    rcases ipNative_no_firstHop4_of_configuredHop4_none_operative (e6 := e6) (g4 := g4) (g6 := g6) valid
        (configured_of_far near found) fresh with noHop | ⟨gw, longest, noHop⟩
    · exact ⟨none, (fun _ h => nomatch h), fun ⟨hop, first⟩ => noHop ⟨hop, (firstHop4_sender_far near).mp first⟩⟩
    · exact ⟨some gw, (fun _ h => by cases h; exact longest),
        fun ⟨hop, first⟩ => noHop ⟨hop, (firstHop4_sender_far near).mp first⟩⟩

theorem sender4_firstHop_some_view (valid : ConfiguredPaths c redir st)
    (found : SenderHop4 c e4 r4 redir now src dst tos (some nh)) :
    ∃ sg4, (∀ gw, sg4 = some gw →
        LongestPrefixRoute4 (r4.map toSpecRoute4) dst.bv now.val (some gw.bv)) ∧
      FirstHop (hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none)
          (senderAddress4 c e4 r4 now src dst)) (staticRoutePathView st redir false)
        ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ (natBytes 4 nh.val) := by
  cases near : takenSender4 c e4 r4 now src && takenDirect4 e4 src dst with
  | true =>
    cases near_hop near found
    exact ⟨none, (fun _ h => nomatch h), (firstHop4_sender_near near).mpr rfl⟩
  | false =>
    obtain ⟨sg4, longest, first⟩ := ipNative_firstHop4_of_configuredHop4_some_provisional
      (e6 := e6) (g4 := g4) (g6 := g6) valid (configured_of_far near found)
    exact ⟨sg4, longest, (firstHop4_sender_far near).mpr first⟩

theorem sender4_firstHop_none_view (valid : ConfiguredPaths c redir st)
    (found : SenderHop4 c e4 r4 redir now src dst tos none) :
    ∃ sg4, (∀ gw, sg4 = some gw →
        LongestPrefixRoute4 (r4.map toSpecRoute4) dst.bv now.val (some gw.bv)) ∧
      ¬ ∃ hop, FirstHop (hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none)
          (senderAddress4 c e4 r4 now src dst)) (staticRoutePathView st redir false)
        ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ hop := by
  cases near : takenSender4 c e4 r4 now src && takenDirect4 e4 src dst with
  | true => cases near_hop near found
  | false =>
    obtain ⟨sg4, longest, noHop⟩ := ipNative_no_firstHop4_of_configuredHop4_none_provisional
      (e6 := e6) (g4 := g4) (g6 := g6) valid (configured_of_far near found)
    exact ⟨sg4, longest, fun ⟨hop, first⟩ => noHop ⟨hop, (firstHop4_sender_far near).mp first⟩⟩

#print axioms sender4_firstHop_some
#print axioms sender4_firstHop_none
#print axioms sender4_firstHop_some_view
#print axioms sender4_firstHop_none_view

end StackGlue.Poll
