import RfcFormIpHost

/-! # Named views of parts of the reassembly clauses of `Whole.Step`

The `dropReasm4` and `dropReasm6` reasons name a fragment that ends past the
datagram's last octet, or past the end of the final fragment; an
`expireReasm4` that owes a reply names the reply. Each view is a structure
with one named field per conjunct of the clause's text, in order, and a
theorem between it and the clause; proofs read the facts by name. -/

set_option autoImplicit false

namespace FictionetSpec.Ip.Host.Whole

open FictionetSpec.Ip (Ipv4Datagram Icmp4Message Icmp4ErrorResponse natBytes)

/-- Fragment `g` of `r` ends past the datagram's known end `n`, by name. -/
structure FragmentPastLast (r : Reassembly) (g : Fragment) (n : Nat) : Prop where
  mem : g ∈ r.fragments
  last_eq : r.last = some n
  past : n < g.finish

/-- The reason `∃ g ∈ r.fragments, ∃ n, r.last = some n ∧ n < g.finish`, read by name. -/
theorem fragment_past_last {r : Reassembly}
    (hview : ∃ g ∈ r.fragments, ∃ n, r.last = some n ∧ n < g.finish) :
    ∃ g n, FragmentPastLast r g n := by
  obtain ⟨g, x_mem, n, x_last_eq, x_past⟩ := hview
  exact ⟨g, n, x_mem, x_last_eq, x_past⟩

/-- Fragment `g` of `r` ends past the end of the final fragment `f`, by name. -/
structure FragmentPastFinal (r : Reassembly) (f g : Fragment) : Prop where
  final_mem : f ∈ r.fragments
  final : f.more = false
  mem : g ∈ r.fragments
  past : f.finish < g.finish

/-- The reason `∃ f ∈ r.fragments, f.more = false ∧ ∃ g ∈ r.fragments, f.finish < g.finish`, read by name. -/
theorem fragment_past_final {r : Reassembly}
    (hview : ∃ f ∈ r.fragments, f.more = false ∧ ∃ g ∈ r.fragments, f.finish < g.finish) :
    ∃ f g, FragmentPastFinal r f g := by
  obtain ⟨f, x_final_mem, x_final, g, x_mem, x_past⟩ := hview
  exact ⟨f, g, x_final_mem, x_final, x_mem, x_past⟩

/-- The reply an `expireReasm4` owes (RFC 792, RFC 1122 3.3.2): the slot's offset-zero fragment `z`, the
time-exceeded datagram `full` with its message `x`, and the datagram `out` the owed frames carry: `full`,
or `full` with its quote cut (`QuoteCut`), by name. -/
structure ExpireReasm4Reply (cfg : HostConfig) (q : State) (r : Reassembly)
    (owe : List StackBoundary.Frame) (z : Zero) (full out : Ipv4Datagram) (x : Icmp4Message) : Prop where
  zero_eq : r.zero = some z
  not_abandoned : r.abandoned = false
  owed_about : ¬ zeroNoErrorAbout4 z
  cut : out = full ∨ QuoteCut (min cfg.mtu4 (q.paths.sendLimit cfg (key4Datagram full))) z.invoking full out
  carries : Carries4Reply (min cfg.mtu4 (q.paths.sendLimit cfg (key4Datagram full))) out owe
  response : Icmp4ErrorResponse (errorContext4 cfg cfg.upper4)
    ⟨z.invoking, if z.linkGroup then .broadcast else .unicast,
      broadcastTo4 cfg (destination4 z.header)⟩
    .reassemblyTimeout full x

/-- The second clause of an `expireReasm4`'s reply, from its named facts. -/
theorem ExpireReasm4Reply.reply {cfg : HostConfig} {q : State} {r : Reassembly}
    {owe : List StackBoundary.Frame} {z : Zero} {full out : Ipv4Datagram} {x : Icmp4Message}
    (hne : owe ≠ []) (hview : ExpireReasm4Reply cfg q r owe z full out x) :
    owe ≠ [] ∧ ∃ z full out x, r.zero = some z ∧ r.abandoned = false ∧ ¬ zeroNoErrorAbout4 z ∧
      let limit := min cfg.mtu4 (q.paths.sendLimit cfg (key4Datagram full))
      (out = full ∨ QuoteCut limit z.invoking full out) ∧ Carries4Reply limit out owe ∧
      Icmp4ErrorResponse (errorContext4 cfg cfg.upper4)
        ⟨z.invoking, if z.linkGroup then .broadcast else .unicast,
          broadcastTo4 cfg (destination4 z.header)⟩
        .reassemblyTimeout full x := by
  obtain ⟨x_zero_eq, x_not_abandoned, x_owed_about, x_cut, x_carries, x_response⟩ := hview
  exact ⟨hne, z, full, out, x, x_zero_eq, x_not_abandoned, x_owed_about, x_cut, x_carries, x_response⟩

/-- The datagram `full` a finished reassembly `r` (`n` octets, offset-zero fragment `z`) rebuilds:
its octets `body` and ECN code `code`, by name (the first clause of `HeldReleasedCache4` on IPv4). -/
structure Rebuilt4 (r : Reassembly) (n : Nat) (z : Zero) (full : List UInt8) (body : List UInt8)
    (code : Nat) : Prop where
  reassembles : Reassembles r.fragments n body
  ecn : ReassemblyEcn r.fragments code
  full_eq : full = reassembledEcn4 z.header n code ++ body

/-- The first clause of `HeldReleasedCache4` on IPv4, from its named facts. -/
theorem Rebuilt4.rebuilt {r : Reassembly} {n : Nat} {z : Zero} {full body : List UInt8} {code : Nat}
    (hview : Rebuilt4 r n z full body code) :
    ∃ body code, Reassembles r.fragments n body ∧ ReassemblyEcn r.fragments code ∧
      full = reassembledEcn4 z.header n code ++ body := by
  obtain ⟨x_reassembles, x_ecn, x_full_eq⟩ := hview
  exact ⟨body, code, x_reassembles, x_ecn, x_full_eq⟩

/-- What `HeldReleased` asks of an IPv6 key: the reassembled octets `body` and ECN code `code`, and
whether the rebuilt packet is a Packet Too Big the paths learn from, by name. -/
structure HeldReleased6Fields (cfg : HostConfig) (q : State) (now : Nat) (r : Reassembly) (n : Nat)
    (z : Zero) (paths : HostPaths) (body : List UInt8) (code : Nat) : Prop where
  reassembles : Reassembles r.fragments n body
  ecn : ReassemblyEcn r.fragments code
  paths_after : ((∃ mtu q0, HeldTooBig6 cfg r (rebuildEcn6 z body code) mtu q0 ∧
                   cachedTooBig6 q.pmtu6Slots cfg q.paths now (key6 q0) mtu.toNat
                     (decide ((source6 q0, destination6 q0) ∈ q.sent6)) paths) ∨
                 ((¬ ∃ mtu q0, HeldTooBig6 cfg r (rebuildEcn6 z body code) mtu q0) ∧ paths = q.paths))

/-- `HeldReleased` on an IPv6 key, from its named facts. -/
theorem HeldReleased6Fields.spec {cfg : HostConfig} {q : State} {now : Nat} {r : Reassembly} {n : Nat}
    {z : Zero} {paths : HostPaths} {body : List UInt8} {code : Nat}
    {s d : List UInt8} {i : Nat} (hview : HeldReleased6Fields cfg q now r n z paths body code) :
    HeldReleased cfg q now (.v6 s d i) r n z paths := by
  obtain ⟨x_reassembles, x_ecn, x_paths_after⟩ := hview
  exact ⟨body, code, x_reassembles, x_ecn, x_paths_after⟩

end FictionetSpec.Ip.Host.Whole
