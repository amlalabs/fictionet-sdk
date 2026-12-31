import IpLayer.Lemmas.V6.Send.HostSameCore
import IpLayer.Top.Routed.FirstHop6

/-! # What an ICMPv6 error message leaves of the host

`Owing6`: the message goes in the ring of owed messages, or none does. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The host `h'` owes `owe` at `now` beside what `s` owed, over the longest static route to the message's
destination. Its settings, addresses, routes and Redirect are those of `s`. -/
structure Owing6 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (c : Config) (e6 : Addresses6)
    (r6 : List routes.Route6) (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64)
    (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (owe : Option StackBoundary.Frame) : Prop where
  core : HostSameCore s.host h'
  last : h'.limit.last.val ≤ now.val
  owes : Owes mem h'.icmp (q.owed ++ owe.toList)
  size : h'.icmp.size = s.host.icmp.size
  /-- A message goes only while the ring has room for it. -/
  room : owe = none ∨ q.messages < q.ring
  limit : LimitInv h'.limit (q.errors6 ++ (owe.map (fun _ => now.val)).toList)
  sent : ∀ f, owe = some f → f.bytes.length ≤ 1280 ∧ f.bytes.length ≤ c.mtu.val ∧
    ∃ dst, Goes6 (hop6Of (router6 c r6 dst now) e6 dst) dst f

/-- Without static routes the state after it is again one between two calls. -/
theorem Owing6.ipInv {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c : Config} {e4 : List Cidr4}
    {e6 : Addresses6} {g4 : List U32} {g6 : List U128} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
    {now : U64} {h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {owe : Option StackBoundary.Frame}
    (owing : Owing6 mem c e6 [] s q now h' owe) (inv : IpInv mem c e4 e6 g4 g6 s q) (clock : now.val = s.host.now.val) :
    IpInv mem c e4 e6 g4 g6 { s with host := h' }
      { q.owe q.paths owe with errors6 := q.errors6 ++ (owe.map (fun _ => now.val)).toList } :=
  ipInv_of_hostSameCore
    (q' := { q.owe q.paths owe with errors6 := q.errors6 ++ (owe.map (fun _ => now.val)).toList })
    inv h' owing.core rfl rfl rfl owing.owes owing.size (by
      rw [hostSameCore_redirOf owing.core]
      refine inv.owedOk.append inv.paths fun f new => ?_
      obtain ⟨_, fits, dst, goes⟩ := owing.sent f (by simpa using new)
      exact goes.owed_ok e4 g4 g6 _ fits) owing.limit (by rw [owing.core.now_eq, ← clock]; exact owing.last)
    ((taken_sent (ends_option owe) (owing.room.imp (fun none_ => by rw [none_]; rfl) id)).trans inv.waits)

end IpLayerV6
