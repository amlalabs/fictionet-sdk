import StackProofs.Top.Glue.PollEntryIpArriveClockLeaves
import StackProofs.Top.Glue.PollNativeRoutedLiftExpire
import IpLayer.Top.Routed.ExpireKey

/-! Native expiry before a fragment of one IPv4 datagram on the routed native IP invariant,
with arbitrary static routes, broadcast ties and Redirect state. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)
open scoped Classical

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory}

private theorem ek4_routed_bind {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (hx : x = ok a) (hf : f a = r) : (do let y ← x; f y) = r := by
  rw [hx, bind_ok, hf]

/-- An expiry event is silent. It names the reassembly that ended or the oversized reply it discarded. -/
def RoutedExpiryAt (c₀ : Config) (t : Nat) (e : IpNativeRoutedEv) : Prop :=
  e.SilentAt c₀ t ∧ ((∃ ended, e.reasmEnd = some ended) ∨ ∃ f, e = .evolved (.normal (.outTooBig t f)))

/-- What `Ip.expire_key` does at `t` before a fragment of the datagram `k`, on the routed relation. -/
abbrev RoutedKeyEnds (c₀ : Config) (k : Key) (t : Nat) (s : StackDriven.IpState im) (st : IpEvolvedState)
    (s1 : StackDriven.IpState im) (q0 : Whole.State) (pre : List IpNativeRoutedEv) : Prop :=
  KeyEnds (IpNativeRoutedStep c₀) (RoutedExpiryAt c₀ t) (·.reasmEnd) k t s st s1 q0 pre

/-- What `v4.fragment` does at `t` before it looks for the slot of the datagram `k`; `dropped` is the
fragment's drop before `Ip.expire_key`. -/
abbrev RoutedFragmentEnds (c₀ : Config) (dropped : Prop) (k : Key) (t : Nat) (s : StackDriven.IpState im)
    (st : IpEvolvedState) (s1 : StackDriven.IpState im) (q0 : Whole.State) (pre : List IpNativeRoutedEv) : Prop :=
  FragmentEnds (IpNativeRoutedStep c₀) (RoutedExpiryAt c₀ t) (·.reasmEnd) dropped k t s st s1 q0 pre

/-- Postcondition of `Ip.expire_key` on a `.V4` key in `IpNativeRoutedInv`. -/
structure ExpireKey4RoutedPost
    (c₀ c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState im) (st : IpEvolvedState) (key : reasm.Key) (eff : U64)
    (s1 : StackDriven.IpState im) (q0 : Whole.State) (pre : List IpNativeRoutedEv) : Prop where
  run : Ip.expire_key (ipMem im) s key eff = ok s1
  ends : RoutedKeyEnds c₀ (keyOf key) eff.val s st s1 q0 pre
  inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s1 q0
  v6_entries : ReasmV6Inv (hostOf c e4 e6 g4 g6) q0.reasm
  count : s1.reasm.count = s.reasm.count
  data_max : s1.reasm.data_max = s.reasm.data_max
  now_le : s1.host.now.val ≤ eff.val
  limit_last : NoSweep6 st.q (keyOf key) eff.val → s1.host.limit.last = s.host.limit.last
  sent4 : q0.sent4 = st.q.sent4
  aged_eq : q0.aged = st.q.aged
  paths_eq : q0.paths = st.q.paths
  redir_eq : redirOf s1.host = redirOf s.host
  reasm_subset : ∀ e ∈ q0.reasm, e ∈ st.q.reasm
  /-- Each end of a reassembly has its reason, or its route. -/
  explained : AccountedRun c₀ st pre { st with q := q0 }
  ids : RoutedIdsRun c₀ st (IpLayerId4.hostIds s.host) pre { st with q := q0 } (IpLayerId4.hostIds s1.host)

/-- `Ip.expire_key` on the key of an IPv4 datagram. -/
theorem expire_key4_routed
    {c₀ c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState im} {st : IpEvolvedState}
    (at_ : RoutedAt (ipMem im) c₀ ⟨c, e4, e6, r4, r6, g4, g6⟩ s st)
    (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s st.q)
    {key : reasm.Key} (canonical : KeyCanonical key) (four : key.version = .V4)
    {eff : U64} (later : s.host.now.val ≤ eff.val) (small : eff.val < U64.max) :
    ∃ s1 q0 pre, ExpireKey4RoutedPost c₀ c e4 e6 r4 r6 g4 g6 s st key eff s1 q0 pre := by
  obtain ⟨s1, pre, st1, run, all⟩ := expire_key_routed at_ canonical later small
  have swept := all.toEnded.swept inv
  have ends : RoutedKeyEnds c₀ (keyOf key) eff.val s st s1 st1.q pre := {
    runs := swept.settings ▸ all.toEnded.runs
    quiet := fun e inside => ⟨(all.toEnded.between e inside).silent,
      (all.ends e inside).elim Or.inr fun ⟨_, _, shown, _, _⟩ => .inl ⟨_, shown⟩⟩
    none_ended := fun none_ => (all.toEnded.none_expired none_).imp id (congrArg _)
    now_eq := fun some_ => congrArg _ (all.toEnded.now_eq some_)
    ended := swept.ended
    kept := fun entry member other stays => stays.elim (fun own => by
      rw [all.left]
      refine List.mem_filter.mpr ⟨member, decide_eq_true fun e inside same => ?_⟩
      rcases all.own own with rfl | ⟨drops, last, rfl, named⟩
      · cases inside
      · rcases List.mem_append.mp inside with early | final
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp early
          cases same
        · cases List.mem_singleton.mp final
          exact other (congrArg Prod.snd (Option.some.inj (same.symm.trans named)))) (swept.kept entry member)
    own := fun member => (all.own member).imp id fun ⟨_, ev, list, named⟩ =>
      ⟨_, ev, list, fun e inside => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp inside; rfl, named⟩
    unexpired := all.unexpired
    none_due := all.none_due }
  exact ⟨s1, st1.q, pre, {
    run, ends
    inv := all.toEnded.native inv
    v6_entries := all.at_.stored
    count := all.count
    data_max := all.data_max
    now_le := (ends.clock later).2
    limit_last := fun late => swept.limit_last fun x member source destination id same => by
      subst x
      obtain ⟨k, r, timeKey, held, due⟩ := swept.ended _ member
      rcases late with own | late
      · obtain ⟨e, inside, shown⟩ := List.mem_filterMap.mp member
        rcases all.own own with rfl | ⟨_, _, rfl, named⟩
        · cases inside
        · rcases List.mem_append.mp inside with early | final
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp early
            cases shown
          · cases List.mem_singleton.mp final
            have six := named.symm.trans shown
            simp [keyOf, four] at six
      · exact absurd (late (k, r) held ⟨source, destination, id, (congrArg Prod.snd timeKey).symm⟩) (Nat.not_lt.mpr due)
    sent4 := swept.sent4
    aged_eq := by rw [all.rest]
    paths_eq := by rw [all.rest]
    redir_eq := all.redirect
    reasm_subset := all.kept
    explained := swept.settings ▸ all.toEnded.accounted
    ids := swept.settings ▸ all.toEnded.ids }⟩

#print axioms expire_key4_routed

end StackGlue.Poll
