import IpLayer.Top.Routed.EchoTold6
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV6Wire
import StackProofs.Top.Glue.PollEntryIpNativeRouted
import StackProofs.Top.Glue.PollNativeEchoReply6

/-! # `v6.echo` with any static routes, on the stack's memory

`v6_echo_taking`: what IP's `v6_echo_told` says of a host with `IpEvolvedInv`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev IpHostV6E (R MB : Usize) :=
  Host (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
    (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
    (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
    (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)

section V6EchoEvolved

variable {R MB : Usize}

/-- Answered Echo Request outcome on `IpEvolvedInv`, carrying the exact static-selected
IPv6 gateway `sg6` and `Answer6` against `hostConfigWithStatic`. -/
structure V6EchoEvolvedAnswered
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State) (now : U64) (p : Slice U8) (at_ : Usize)
    (hadFrag : Bool) (h' : IpHostV6E R MB) (act : Icmp6Action)
    (owe : List StackBoundary.Frame) (sg6 : Option U128)
    (wide : HostConfig := hostOf c e4 e6 g4 g6) : Prop where
  route_ok : ∀ gw, sg6 = some gw → ∃ dst6,
    LongestPrefixRoute6 (r6.map toSpecRoute6) dst6 s.host.now.val (some gw.bv)
  answer : Answer6 (q.cfg6 (hostConfigWithStatic wide none sg6)) ipChoices now.val
    q.paths q.sent6 q.sent6Frag (wire p.val) at_.val act owe q.sent6Frag q.paths hadFrag q.pmtu6Slots
  owe_shape : ((owe = [] ∧ ∀ pr msg, act ≠ .toUpperLayer pr msg) ∨ ∃ f, owe = [f] ∧ act = .reply f.bytes)
  inv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } { q with owed := q.owed ++ owe }
  reply : ∀ out, act = .reply out → EchoReply6 c e4 e6 r6 g4 g6 (redirOf s.host) s.host.now.val
      (min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6 (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6))
        ⟨true, destination6 (wire p.val), source6 (wire p.val), 0⟩))
      (wire p.val) at_.val sg6 owe
  silent : act = .discard → NoEchoReply6 c e4 e6 g4 g6 (wire p.val)

/-- Full postcondition of `v6.echo` on `IpEvolvedInv`. -/
structure V6EchoEvolvedPost
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State) (now : U64)
    (h : fictionet_proto_ip.ipv6.Packet) (at_ : Usize) (req : fictionet_proto_ip.icmp.Echo) (p : Slice U8)
    (hadFrag : Bool) (h' : IpHostV6E R MB)
    (wide : HostConfig := hostOf c e4 e6 g4 g6) : Prop where
  echo_ok : v6.echo (StackEffect.Tx.ipMem R MB) s.host h at_ req p = ok h'
  core : HostSameCore s.host h'
  routes4 : h'.routes4 = s.host.routes4
  routes6 : h'.routes6 = s.host.routes6
  last6_until : h'.last6_until = s.host.last6_until
  limit : h'.limit = s.host.limit
  outcome : ((∃ act owe sg6, V6EchoEvolvedAnswered c e4 e6 r4 r6 g4 g6 s q now p at_ hadFrag h' act owe sg6 wide) ∨
       (IpEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } q ∧ s.host.icmp.len.val = s.host.icmp.count.val))

theorem v6_echo_taking
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    (s : StackDriven.IpState R MB) (q : Whole.State) (now : U64)
    {taken : TakenAddress}
    (hinv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (aged : q.aged = s.host.now.val)
    (h : fictionet_proto_ip.ipv6.Packet) (at_ : Usize) (req : fictionet_proto_ip.icmp.Echo) (p : Slice U8)
    (h40 : 40 ≤ p.length) (h40_at : 40 ≤ at_.val)
    (hle : at_.val ≤ h.end.val) (hend_le : h.end.val ≤ p.length) (hend32 : h.end.val ≤ U32.max)
    (hlim : h.end.val = limit6 (wire p.val))
    (hsrc : h.source.val = v6Src (wire p.val)) (hdst : h.destination.val = v6Dst (wire p.val))
    (haddr : Addressed6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) (wire p.val))
    (hno_err : ∀ e, ¬ Icmp6HasError (addr6 (source6 (wire p.val))) (addr6 (destination6 (wire p.val)))
      (slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val)) e)
    {code : BitVec 8}
    (hmean : icmp6Meaning (slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val)) =
      some (.echoRequest code (BitVec.ofNat 16 req.identifier.val) (BitVec.ofNat 16 req.sequence.val)
        ((slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val)).drop 8)))
    (hadFrag : Bool) :
    ∃ h', V6EchoEvolvedPost c e4 e6 r4 r6 g4 g6 s q now h at_ req p hadFrag h'
      (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) := by
  have inv := (IpEvolvedInv.toNative hinv).routed
  obtain ⟨h', act, owe, told⟩ := v6_echo_told inv aged ⟨h40, h40_at, hle, hend_le, hend32, hlim, hsrc, hdst⟩ haddr hno_err
    hmean hadFrag
  have routes : h'.routes4 = s.host.routes4 ∧ h'.routes6 = s.host.routes6 ∧ h'.last6_until = s.host.last6_until := by
    rw [told.kept]; exact ⟨rfl, rfl, rfl⟩
  have kept : IpEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } { q with owed := q.owed ++ owe } :=
    ipEvolvedInv_of_hostSameCore hinv h' told.core routes.1 routes.2.1 routes.2.2 rfl told.owes told.count told.size
      (fun f member => (List.mem_append.mp member).elim (hinv.owedWire f) fun new =>
        have sent := told.sent f new
        ⟨sent.2.2.1, sent.2.2.2.1.tos⟩)
      (by rw [told.limit]; exact hinv.limit) (by rw [told.limit, told.core.now_eq]; exact hinv.limitLeNow)
  refine ⟨h', told.run, told.core, routes.1, routes.2.1, routes.2.2, told.limit, ?_⟩
  by_cases room : q.owed.length < q.ring
  · refine .inl ⟨act, owe, selectRoute6 r6 h.source s.host.now, fun gw picked => ⟨h.source.bv, ?_⟩,
      told.answer now.val room, ?_, kept, fun out reply => ?_, fun quiet => ?_⟩
    · have := inv.longest6 h.source s.host.now
      rwa [picked] at this
    · cases owe with
      | nil => exact .inl ⟨rfl, told.alone⟩
      | cons f rest => obtain ⟨reply, one, -⟩ := told.sent f List.mem_cons_self; exact .inr ⟨f, one, reply⟩
    · have asker : source6 (wire p.val) = natBytes 16 h.source.val := by
        rw [source6_eq _ (by simpa [wire_length] using h40), ← hsrc]
      refine {
        specified := told.replied out reply, remote := haddr.fields.src_not_loopback
        longest := by rw [asker, addr6_natBytes]; exact inv.longest6 h.source s.host.now
        silent := fun none_ => (told.unsent out reply none_).imp_left fun none_ => ?_
        owed := fun f member => ?_ }
      · cases chosen : selectRoute6 r6 h.source s.host.now with
        | none => exact ⟨rfl, h.source, asker, by simpa [IpLayerTop.router6, chosen] using none_⟩
        | some gw =>
          rw [IpLayerTop.router6, chosen, Option.getD_some, hop6Of] at none_
          split_ifs at none_ with _ zero
          exact absurd zero (selectRoute6_nonzero r6 h.source s.host.now chosen)
      · obtain ⟨-, -, fits, goes, long⟩ := told.sent f member
        refine ⟨⟨goes.length_ge, goes.version, goes.owed_ok (c := { c with gateway6 := _ }) e4 g4 g6 _ fits,
          fun _ chosen => selectRoute6_nonzero r6 h.source s.host.now chosen, ?_⟩, ⟨_, by rw [asker]; exact goes.key⟩, long⟩
        rw [destination6_eq f.bytes goes.length_ge, goes.destination, addr6_natBytes]
        exact inv.longest6 h.source s.host.now
    · rcases told.discarded quiet with full | zero | ⟨many, rfl⟩
      · omega
      · exact .inl zero
      · exact .inr (.inr ⟨many, fun ⟨a, held⟩ => Bool.noConfusion (held : false = true)⟩)
  · obtain ⟨rfl, full⟩ := told.full inv room
    exact .inr ⟨by simpa using kept, full⟩

end V6EchoEvolved

#print axioms v6_echo_taking

end StackGlue.Poll
