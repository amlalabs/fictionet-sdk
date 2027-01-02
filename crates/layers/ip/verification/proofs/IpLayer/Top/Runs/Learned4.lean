import IpLayer.Top.Runs.Began4
import IpLayer.Top.Runs.NewRoute4

/-! # The IPv4 routes that Redirects gave

A Redirect counts only from the router the host uses (RFC 1122 3.2.2.2). So each route a Redirect gave the host goes back to the
router in whose place it stands, by Redirects that came, each from the router that the one before it named (`Learned4`). -/

open Aeneas.Std
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open IpLayerHost
open IpLayerReassemble (ReassemblesFirst)

set_option autoImplicit false

namespace IpLayerTop

variable {sender : List UInt8} {came more : List Whole.Below} {cfg : HostConfig} {ch : Choices} {st st' : HostPaths}
  {k : PathKey} {g : List UInt8}

/-- One of the packets `came` brings an ICMP Redirect in which the router `from_` says that datagrams to `dst` go by `to_`
(RFC 792). The first fragment of a Redirect may end before the destination. -/
def Redirected4 (came : List Whole.Below) (dst from_ to_ : List UInt8) : Prop :=
  ∃ p link, .input (.ipv4 p link) ∈ came ∧ IsRedirect4 p ∧ v4FragmentOffset p = 0 ∧ source4 p = from_ ∧
    let message := payload4 p
    8 ≤ message.length ∧ slice message 4 4 = to_ ∧
      (28 ≤ message.length ∧ slice message 24 4 = dst ∨ v4MF p = true ∧ message.length < 28)

theorem Redirected4.mono {dst from_ to_ : List UInt8} (said : Redirected4 came dst from_ to_) (sub : came ⊆ more) :
    Redirected4 more dst from_ to_ :=
  let ⟨p, link, there, is⟩ := said
  ⟨p, link, sub there, is⟩

/-- **A Redirect put together from fragments is said by its first one**, when each octet is that of the first fragment that brought
it. -/
theorem Began4.redirected {q : Whole.State} (began : Began4 came q) {key : Key} {r : Reassembly} {n code : Nat} {z : Zero}
    {body p : List UInt8} (held : (key, r) ∈ q.reasm) (v4 : ∃ s d pr i, key = .v4 s d pr i) (zero : r.zero = some z)
    (joined : ReassemblesFirst r.fragments n body) (is : p = reassembledEcn4 z.header n code ++ body) (icmp : v4Protocol p = 1)
    (long : 28 ≤ (payload4 p).length) (type : byteAt (payload4 p) 0 = 5) :
    Redirected4 came (slice (payload4 p) 24 4) (source4 p) (slice (payload4 p) 4 4) := by
  subst is
  have begins := began.payload4_prefix held v4 zero n code body
  generalize payload4 (reassembledEcn4 z.header n code ++ body) = data at begins long type ⊢
  have size_ := begins.length_le
  obtain ⟨-, all, alone, -⟩ := began key r held v4
  obtain ⟨f, first, -⟩ := joined.2 0 _ (List.getElem?_eq_getElem (by omega))
  have covers : f.start ≤ 0 ∧ 0 < f.finish := by simpa using List.find?_some first
  obtain ⟨part, link, input, same, rfl, cut, aligned, -⟩ := all f (List.mem_of_find?_eq_some first)
  have starts : v4FragmentOffset part = 0 := by have := covers.1; simp only [piece4] at this; omega
  have size : (piece4 part).finish = (payload4 part).length := by simp [Fragment.finish, piece4, starts]
  have more : v4MF part = true := by by_contra last; exact cut ⟨by simpa using last, starts⟩
  have whole : (payload4 part).length % 8 = 0 := aligned more
  have octet (i : Nat) (inside : i < (payload4 part).length) (there : i < data.length) : data[i]? = (payload4 part)[i]? := by
    obtain ⟨f', at_, holds⟩ := joined.2 i _ (List.getElem?_eq_getElem (by omega))
    cases (alone _ i first (size ▸ inside)).symm.trans at_
    rw [List.getElem?_eq_getElem there, begins.getElem there, ← holds]
    simp [Fragment.byteAt, piece4, starts]
  have cuts (i : Nat) (inside : i + 4 ≤ (payload4 part).length) (there : i + 4 ≤ data.length) :
      slice (payload4 part) i 4 = slice data i 4 := List.ext_getElem? fun j => by
    unfold slice
    by_cases small : j < 4
    · rw [List.getElem?_take_of_lt small, List.getElem?_take_of_lt small, List.getElem?_drop, List.getElem?_drop,
        octet _ (by omega) (by omega)]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  have reads := (began.reassembled held v4 zero n code body).1 part same
  have some_ := covers.2
  rw [size] at some_
  refine ⟨part, link, input, isRedirect4_of_payload (reads.2.2.symm.trans icmp) ?_, starts, reads.1.symm, by omega,
    cuts 4 (by omega) (by omega), ?_⟩
  · unfold byteAt at type ⊢; rw [← octet 0 some_ (by omega)]; exact type
  · by_cases all_ : 28 ≤ (payload4 part).length
    · exact .inl ⟨all_, cuts 24 (by omega) (by omega)⟩
    · exact .inr ⟨more, by omega⟩

/-- Each IPv4 route stands in the place of a router, from which Redirects that `came` lead to its gateway, which is no group. -/
def Learned4 (came : List Whole.Below) (st : HostPaths) : Prop :=
  ∀ e ∈ st.routes, e.key.ipv6 = false → (e.gateway.headD 0).toNat / 16 ≠ 14 ∧ ∃ own, e.insteadOf = some own ∧
    Relation.TransGen (Redirected4 came e.key.destination) own e.gateway

theorem Learned4.mono (learned : Learned4 came st) (sub : came ⊆ more) : Learned4 more st := fun e member four =>
  (learned e member four).imp_right (.imp fun _ => .imp_right
    (Relation.TransGen.mono (r := Redirected4 came _) (fun _ _ said => said.mono sub) _ _))

/-- Fewer routes are reached as before. -/
theorem Learned4.sub (learned : Learned4 came st) (fewer : ∀ e ∈ st'.routes, e.key.ipv6 = false → e ∈ st.routes) :
    Learned4 came st' :=
  fun e member four => learned e (fewer e member four) four

/-- **The host follows a Redirect that came.** -/
theorem Learned4.follow (learned : Learned4 came st) (kept : RedirectKept4 cfg ch st sender k g st')
    (said : Redirected4 came k.destination sender g) : Learned4 came st' := by
  by_cases takes : RedirectAcceptable4 cfg st sender k g
  · obtain ⟨⟨own, marked, -, adds⟩, -⟩ := kept.1.1 takes
    intro e member four
    rcases adds e member with old | rfl
    · exact learned e old four
    · refine ⟨takes.2.2.2.2.2.2.1, own, rfl, ?_⟩
      rcases marked with ⟨earlier, found, -, rfl, instead⟩ | ⟨-, rfl⟩
      · have same : earlier.key = k := by simpa using List.find?_some found
        obtain ⟨-, _, is, chain⟩ := learned earlier (List.mem_of_find?_eq_some found) (same ▸ four)
        cases instead.symm.trans is
        exact .tail (same ▸ chain) said
      · exact .single said
  · rw [kept.1.2 takes]; exact learned

/-- The answer to an ICMPv4 message follows no Redirect but the one that `came`. -/
theorem Learned4.answer {now longest : Nat} {cache : Pmtu4Cache} {p : List UInt8} {link : StackBoundary.LinkCast}
    {act : Icmp4Action} {owe : List StackBoundary.Frame} (learned : Learned4 came st)
    (answer : Answer4 cfg ch now st cache longest p link act owe st')
    (said : let message := payload4 p
      28 ≤ message.length → icmpType message = 5 → Redirected4 came (slice message 24 4) (source4 p) (slice message 4 4)) :
    Learned4 came st' := by
  by_cases follows : ∃ d g n, act = .updateRoute d g n
  · obtain ⟨_, _, _, rfl⟩ := follows
    obtain ⟨long, type, kept⟩ := answer4_redirect answer
    exact learned.follow kept (said long type)
  · exact learned.sub ((answer4_routing answer fun d g n is => follows ⟨d, g, n, is⟩).routes ▸ fun _ member _ => member)

/-- The route of a path, when it stands in the place of `router`, is reached from there, and is no group. -/
theorem Learned4.reached (learned : Learned4 came st) {source destination gateway router : U32} {tos : Nat}
    (found : st.route (PathKey.v4 source.val destination.val tos) =
      some ⟨PathKey.v4 source.val destination.val tos, natBytes 4 gateway.val,
        some (natBytes 4 router.val)⟩) :
    ((natBytes 4 gateway.val).headD 0).toNat / 16 ≠ 14 ∧
      Relation.TransGen (Redirected4 came (natBytes 4 destination.val)) (natBytes 4 router.val) (natBytes 4 gateway.val) := by
  obtain ⟨single, _, is, chain⟩ := learned _ (List.mem_of_find?_eq_some found) rfl
  cases is
  exact ⟨single, chain⟩

end IpLayerTop
