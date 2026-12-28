import IpLayer.Lemmas.DropTo
import IpLayer.Lemmas.Redirect

/-! # The routes of a host once the link gave up a next hop

The Redirect through that hop ends and the IPv4 route cache loses the entries through it (RFC 1122
3.3.1.4). The routing invariant holds of what is left, and an owed message to another next hop is as
ready to leave as before. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerRedirect IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerDropTo

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The Redirect, unless it goes through `hop`. -/
def redirectPast (hop : List UInt8) (redir : Option (U32 × U32 × U8 × U32)) : Option (U32 × U32 × U8 × U32) :=
  redir.filter fun r => decide (natBytes 4 r.2.2.2.val ≠ hop)

/-- The paths without the IPv4 route cache entries through `hop`. -/
def pathsPast (hop : List UInt8) (st : HostPaths) : HostPaths :=
  { st with routes := st.routes.filter fun e => e.key.ipv6 || decide (e.gateway ≠ hop) }

/-- The RFC host once the link gave up `hop`: it owes no message to that hop, and routes nothing through it. -/
abbrev hopLost (hop : fictionet_core.addresses.Address) (q : Whole.State) : Whole.State :=
  { q with owed := q.owed.filter (Keep hop), paths := pathsPast (addrOf hop) q.paths }

/-- Whether the host still holds its Redirect once the link gave up `hop`. -/
def holdsPast (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (hop : fictionet_core.addresses.Address) : Bool :=
  host.redirect4_set && decide (natBytes 4 host.redirect4_gw.val ≠ addrOf hop)

theorem held_of_holdsPast {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {hop : fictionet_core.addresses.Address}
    (held : holdsPast host hop = true) : host.redirect4_set = true :=
  (Bool.and_eq_true_iff.mp held).1

theorem holdsPast_v6 (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (router : Std.Array U8 16#usize) :
    holdsPast host (.V6 router) = host.redirect4_set := by
  have other : natBytes 4 host.redirect4_gw.val ≠ addrOf (.V6 router) := fun same => by
    simpa [addrOf] using congrArg List.length same
  simp [holdsPast, other]

theorem holdsPast_v4 (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (router : Std.Array U8 4#usize) :
    holdsPast host (.V4 router) =
      if host.redirect4_gw = core.num.U32.from_be_bytes router then false else host.redirect4_set := by
  have through : natBytes 4 host.redirect4_gw.val = addrOf (.V4 router) ↔
      host.redirect4_gw = core.num.U32.from_be_bytes router := by
    rw [addrOf, ← u32_from_be_bytes_wire]
    exact ⟨fun same => UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) same), fun same => by rw [same]⟩
  unfold holdsPast
  split
  · next same => rw [decide_eq_false (not_not.mpr (through.mpr same)), Bool.and_false]
  · next other => rw [decide_eq_true (mt through.mp other), Bool.and_true]

theorem holdsPast_of_unset {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {hop : fictionet_core.addresses.Address}
    (unset : host.redirect4_set = false) : holdsPast host hop = false := by
  simp [holdsPast, unset]

theorem redirOf_past (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (hop : fictionet_core.addresses.Address)
    (icmp : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    redirOf { host with icmp, redirect4_set := holdsPast host hop } = redirectPast (addrOf hop) (redirOf host) := by
  unfold redirOf redirectPast holdsPast
  cases host.redirect4_set <;> by_cases through : natBytes 4 host.redirect4_gw.val = addrOf hop <;>
    simp [Option.filter, through]

theorem redirectPast_eq_some {hop : List UInt8} {redir : Option (U32 × U32 × U8 × U32)} {rs rd : U32} {rt : U8}
    {rg : U32} : redirectPast hop redir = some (rs, rd, rt, rg) ↔
      redir = some (rs, rd, rt, rg) ∧ natBytes 4 rg.val ≠ hop := by
  simp [redirectPast, Option.filter_eq_some_iff]

/-- The Redirect that made an entry left in the route cache is left. -/
theorem redirect_left {hop : List UInt8} {redir : Option (U32 × U32 × U8 × U32)} {st : HostPaths} {e : RouteEntry}
    {rs rd rg : U32} {rt : U8} (left : e ∈ (pathsPast hop st).routes) (v4 : e.key.ipv6 = false)
    (is : redir = some (rs, rd, rt, rg)) (gateway : e.gateway = natBytes 4 rg.val) :
    redirectPast hop redir = some (rs, rd, rt, rg) :=
  redirectPast_eq_some.mpr ⟨is, by simpa [v4, gateway] using (List.mem_filter.mp left).2⟩

/-- An entry left in the route cache that a Redirect made goes with the Redirect left. -/
theorem redirect_entry_past {hop : List UInt8} {router : U32} {redir : Option (U32 × U32 × U8 × U32)} {st : HostPaths}
    {e : RouteEntry} (left : e ∈ (pathsPast hop st).routes) (v4 : e.key.ipv6 = false)
    (made : ∃ rs rd rt rg, redir = some (rs, rd, rt, rg) ∧
      e.key = ⟨false, natBytes 4 rs.val, natBytes 4 rd.val, rt.val⟩ ∧ e.gateway = natBytes 4 rg.val ∧
      e.insteadOf = some (natBytes 4 router.val)) :
    ∃ rs rd rt rg, redirectPast hop redir = some (rs, rd, rt, rg) ∧
      e.key = ⟨false, natBytes 4 rs.val, natBytes 4 rd.val, rt.val⟩ ∧ e.gateway = natBytes 4 rg.val ∧
      e.insteadOf = some (natBytes 4 router.val) := by
  obtain ⟨rs, rd, rt, rg, is, key, gateway, instead⟩ := made
  exact ⟨rs, rd, rt, rg, redirect_left left v4 is gateway, key, gateway, instead⟩

/-- The entry of a Redirect left is still the route of its path. -/
theorem redirect_route_past {hop : List UInt8} {st : HostPaths} {k : PathKey} {rg : U32} {own : Option (List UInt8)}
    (other : natBytes 4 rg.val ≠ hop) (found : st.route k = some ⟨k, natBytes 4 rg.val, own⟩) :
    (pathsPast hop st).route k = some ⟨k, natBytes 4 rg.val, own⟩ :=
  route_filter st _ k _ found (by simp [other])

theorem pathsInv_past {c : Config} {redir : Option (U32 × U32 × U8 × U32)} {st : HostPaths}
    (paths : PathsInv c redir st) (hop : List UInt8) :
    PathsInv c (redirectPast hop redir) (pathsPast hop st) := by
  obtain ⟨failed, learned, entries, held⟩ := paths
  refine ⟨failed, learned, fun e left => ?_, fun rs rd rt rg is => ?_⟩
  · have old := entries e (List.mem_filter.mp left).1
    exact ⟨old.1, fun v4 => (old.2 v4).imp_left (redirect_entry_past left v4)⟩
  · obtain ⟨is, other⟩ := redirectPast_eq_some.mp is
    exact ⟨(held rs rd rt rg is).1, redirect_route_past other (held rs rd rt rg is).2⟩

/-- An owed message to another next hop does not go by the Redirect that ended. -/
theorem owedOk_past {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {redir : Option (U32 × U32 × U8 × U32)} {st : HostPaths} {f : StackBoundary.Frame} {hop : List UInt8}
    (paths : PathsInv c redir st) (ready : OwedFrameOk c e4 e6 g4 g6 redir f) (other : f.nextHop ≠ hop) :
    OwedFrameOk c e4 e6 g4 g6 (redirectPast hop redir) f := by
  by_cases six : decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = true
  · exact ok6_keep c e4 e6 g4 g6 redir _ st paths f ready six
  · have four := Bool.eq_false_iff.mpr six
    obtain ⟨⟨_, meaning⟩, -⟩ := ready.2.2.1 four
    obtain ⟨s, d, t, key⟩ := key4_form f.bytes (ipv4Meaning_len meaning)
    refine ok4_keep c e4 e6 g4 g6 redir _ st paths f ready four s d t key ?_
    have first := (ready.2.2.2 st paths).1
    simp only [four, Bool.false_eq_true, ↓reduceIte, key] at first
    obtain ⟨y, chosen, is⟩ :=
      owedHop4 c e4 e6 g4 g6 redir st paths s d t _ first
    match redir with
    | none => rfl
    | some (rs, rd, rt, rg) =>
      by_cases through : natBytes 4 rg.val = hop
      · rw [show redirectPast hop (some (rs, rd, rt, rg)) = none by simp [redirectPast, Option.filter, through]]
        unfold hop4For at chosen ⊢
        split
        · rfl
        · next far =>
          have apart : ¬(rs = s ∧ rd = d ∧ rt = t) := fun same => by
            simp only [far, Bool.false_eq_true, ↓reduceIte, same, and_self, gatewayHop4] at chosen
            split at chosen
            · cases chosen
            · cases chosen; exact other (is.trans through)
          simp only [apart, ↓reduceIte]
      · rw [redirectPast_eq_some.mpr ⟨rfl, through⟩]

end IpLayerDropTo
