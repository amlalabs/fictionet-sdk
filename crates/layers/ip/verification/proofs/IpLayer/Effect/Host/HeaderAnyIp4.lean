import FictionetLayerIp
import CodecMeaning
import Library
import CallTime

/-! # `Host::header_any_ip4`, the one place proofs read it

`header_any_ip4` gives the header of an IPv4 send from a source the host
does not hold but accepts under its any-IP rule. A destination in `0/8` or
`127/8`, or a source that is a broadcast address of the host's networks, is
refused (`Arguments`); otherwise the next hop is `next_hop4_for_at`'s, as
for a source the host holds, and `header_to` makes the header at the
destination's path limit.

`header_any_ip4_effect` states a run as `HeaderAnyIp4Run`. It is the only
proof that unfolds `Host.header_any_ip4`. `Address4` is the next hop as an
`Address`, which `Host.header_for` computes the same way. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpEffect

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)

/-- An IPv4 next hop as an `Address`: none stays none, a hop is `Address.v4` of it. -/
inductive Address4 : Option U32 → Option fictionet_core.addresses.Address → Prop
  | none : Address4 none none
  | some {nextHop : U32} {a : fictionet_core.addresses.Address}
      (address : fictionet_core.addresses.Address.v4 nextHop = ok a) : Address4 (some nextHop) (some a)

/-- What `Host.header_any_ip4 mem host send source destination` answers. -/
inductive HeaderAnyIp4Run (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) (source destination : U32) :
    fictionet_core.layer.Sending (fictionet_interface_packets.Frame U32)
      fictionet_interface_datagrams.SendRefusal → Prop
  /-- A destination in `0/8` or `127/8`: refused. -/
  | refused {first : U32} (destinationTop : destination >>> 24#i32 = ok first)
      (refused : first = 0#u32 ∨ first = 127#u32) :
      HeaderAnyIp4Run host send source destination (.Never .Arguments)
  /-- A source that is a broadcast address of the host's networks: refused. -/
  | broadcast {first : U32} (destinationTop : destination >>> 24#i32 = ok first)
      (notZero : first ≠ 0#u32) (notLoopback : first ≠ 127#u32)
      (sourceBroadcast : v4.broadcast4 mem host source = ok true) :
      HeaderAnyIp4Run host send source destination (.Never .Arguments)
  /-- The header toward the next hop. -/
  | routed {first : U32} {hop : Option U32} {address : Option fictionet_core.addresses.Address}
      {r : fictionet_core.layer.Sending (fictionet_interface_packets.Frame U32)
        fictionet_interface_datagrams.SendRefusal}
      (destinationTop : destination >>> 24#i32 = ok first)
      (notZero : first ≠ 0#u32) (notLoopback : first ≠ 127#u32)
      (route : Host.next_hop4_for_at mem host source destination send.tos host.now = ok hop)
      (made : Address4 hop address)
      (header : Host.header4 mem host send destination address = ok r)
      (notBroadcast : v4.broadcast4 mem host source = ok false) :
      HeaderAnyIp4Run host send source destination r

theorem header_any_ip4_to_run {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {source destination : U32}
    {r : fictionet_core.layer.Sending (fictionet_interface_packets.Frame U32)
      fictionet_interface_datagrams.SendRefusal}
    (run : Host.header_any_ip4 mem host send source destination = ok r) :
    HeaderAnyIp4Run mem host send source destination r := by
  unfold Host.header_any_ip4 at run
  obtain ⟨first, destinationTop, run⟩ := CodecMeaning.bind_eq_ok run
  by_cases refused : first = 0#u32 ∨ first = 127#u32
  · have cond : (decide (first = 0#u32) || decide (first = 127#u32)) = true := by
      simpa only [Bool.or_eq_true, decide_eq_true_eq] using refused
    simp only [cond, ↓reduceIte, ok.injEq] at run
    subst run
    exact .refused destinationTop refused
  · have cond : (decide (first = 0#u32) || decide (first = 127#u32)) = false := by
      simpa only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_or] using refused
    simp only [cond, Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨notZero, notLoopback⟩ := not_or.mp refused
    obtain ⟨isBroadcast, sourceBroadcast, run⟩ := CodecMeaning.bind_eq_ok run
    cases isBroadcast with
    | true =>
      simp only [↓reduceIte, ok.injEq] at run
      subst run
      exact .broadcast destinationTop notZero notLoopback sourceBroadcast
    | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨hop, route, run⟩ := CodecMeaning.bind_eq_ok run
    obtain ⟨address, addressed, run⟩ := CodecMeaning.bind_eq_ok run
    cases hop with
    | none =>
      simp only [ok.injEq] at addressed
      subst addressed
      exact .routed destinationTop notZero notLoopback route .none run sourceBroadcast
    | some nextHop =>
      dsimp only at addressed
      obtain ⟨a, made, addressed⟩ := CodecMeaning.bind_eq_ok addressed
      simp only [ok.injEq] at addressed
      subst addressed
      exact .routed destinationTop notZero notLoopback route (.some made) run sourceBroadcast

theorem header_any_ip4_of_run {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {source destination : U32}
    {r : fictionet_core.layer.Sending (fictionet_interface_packets.Frame U32)
      fictionet_interface_datagrams.SendRefusal}
    (run : HeaderAnyIp4Run mem host send source destination r) :
    Host.header_any_ip4 mem host send source destination = ok r := by
  cases run with
  | @refused first destinationTop refused =>
    have cond : (decide (first = 0#u32) || decide (first = 127#u32)) = true := by
      simpa only [Bool.or_eq_true, decide_eq_true_eq] using refused
    unfold Host.header_any_ip4
    simp only [destinationTop, bind_ok, cond, ↓reduceIte]
  | @broadcast first destinationTop notZero notLoopback sourceBroadcast =>
    have cond : (decide (first = 0#u32) || decide (first = 127#u32)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨notZero, notLoopback⟩
    unfold Host.header_any_ip4
    simp only [destinationTop, bind_ok, cond, Bool.false_eq_true, ↓reduceIte, sourceBroadcast]
  | @routed first _ _ _ destinationTop notZero notLoopback route made header notBroadcast =>
    have cond : (decide (first = 0#u32) || decide (first = 127#u32)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨notZero, notLoopback⟩
    unfold Host.header_any_ip4
    cases made with
    | none =>
      simp only [destinationTop, bind_ok, cond, Bool.false_eq_true, ↓reduceIte, notBroadcast, route, header]
    | some made =>
      simp only [destinationTop, bind_ok, cond, Bool.false_eq_true, ↓reduceIte, notBroadcast, route, made, header]

theorem header_any_ip4_effect (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) (source destination : U32)
    (r : fictionet_core.layer.Sending (fictionet_interface_packets.Frame U32)
      fictionet_interface_datagrams.SendRefusal) :
    Host.header_any_ip4 mem host send source destination = ok r ↔ HeaderAnyIp4Run mem host send source destination r :=
  ⟨header_any_ip4_to_run mem, header_any_ip4_of_run mem⟩

/-- A refusal from routing or the size check. -/
theorem header4_refused {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {destination most : U32}
    {address : Option fictionet_core.addresses.Address}
    {why : fictionet_interface_datagrams.SendRefusal}
    (limit : Host.payload_max4 mem host destination = ok most)
    (refusal : header_to send v4.HEADER most address = ok (.Never why)) :
    Host.header4 mem host send destination address = ok (.Never why) := by
  unfold Host.header4
  rw [limit, bind_ok, refusal]

theorem header4_now {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {destination most : U32}
    {address : Option fictionet_core.addresses.Address}
    {hd : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)}
    (limit : Host.payload_max4 mem host destination = ok most)
    (header : header_to send v4.HEADER most address = ok (.Now hd)) :
    Host.header4 mem host send destination address = ok (.Now hd) := by
  unfold Host.header4
  rw [limit, bind_ok, header]

/-- A header that answers reads the destination's path limit and is
`header_to`'s answer at that limit. -/
theorem header4_run {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {destination : U32}
    {address : Option fictionet_core.addresses.Address}
    {r : fictionet_core.layer.Sending (fictionet_interface_packets.Frame U32)
      fictionet_interface_datagrams.SendRefusal}
    (run : Host.header4 mem host send destination address = ok r) :
    ∃ most, Host.payload_max4 mem host destination = ok most ∧
      header_to send v4.HEADER most address = ok r := by
  unfold Host.header4 at run
  obtain ⟨most, limit, run⟩ := CodecMeaning.bind_eq_ok run
  exact ⟨most, limit, run⟩

/-- Only a cached Want request needs the destination lookup. -/
theorem send_df4_eq (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (mode : fictionet_interface_datagrams.DfMode) (dst : U32) :
    Host.send_df4 mem host mode dst =
      match mode with
      | .Dont => ok Df.Clear
      | .Want => if host.has_pmtu4 then Host.df4 mem host dst else ok Df.Set
      | .Do => ok Df.Set := by
  cases mode <;> cases learned : host.has_pmtu4 <;> simp [Host.send_df4, learned]

end IpEffect
