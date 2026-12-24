import IpLayer.Top.Routed.EchoTold6

/-! # `v6.echo` without static routes

`v6_echo_spec`: what `v6_echo_told` says of a host with `IpInv`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The answer `act` to an Echo Request and the frames `owe` it leaves owed, with the state it
leaves, by name. -/
structure V6EchoAnswered
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64) (p : Slice U8) (at_ : Usize)
    (hadFrag : Bool) (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (act : Icmp6Action)
    (owe : List StackBoundary.Frame) : Prop where
  answer : Answer6 (q.cfg6 (hostOf c e4 e6 g4 g6)) ipChoices now.val q.paths q.sent6 q.sent6Frag
            (wire p.val) at_.val act owe q.sent6Frag q.paths hadFrag q.pmtu6Slots
  silent : owe = [] → ∀ out, act = .reply out → IpLayerFrontFitting.NoReplyFits (hostOf c e4 e6 g4 g6) q (wire p.val) out at_.val
  owe_shape : ((owe = [] ∧ ∀ pr msg, act ≠ .toUpperLayer pr msg) ∨ ∃ f, owe = [f] ∧ act = .reply f.bytes)
  inv : IpInv mem c e4 e6 g4 g6 { s with host := h' } { q with owed := q.owed ++ owe }

/-- What `v6.echo` gives for an Echo Request: the host `h'`, and either the
reply owed with the state it leaves, or nothing sent because the queue is full. -/
structure V6EchoPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64)
    (h : fictionet_proto_ip.ipv6.Packet) (at_ : Usize) (req : fictionet_proto_ip.icmp.Echo) (p : Slice U8)
    (hadFrag : Bool) (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  echo_ok : v6.echo mem s.host h at_ req p = ok h'
  core : HostSameCore s.host h'
  limit : h'.limit = s.host.limit
  outcome : ((∃ act owe, V6EchoAnswered mem c e4 e6 g4 g6 s q now p at_ hadFrag h' act owe) ∨
       (IpInv mem c e4 e6 g4 g6 { s with host := h' } q ∧ s.host.icmp.len.val = s.host.icmp.count.val))

theorem v6_echo_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (aged : q.aged = s.host.now.val)
    (h : fictionet_proto_ip.ipv6.Packet) (at_ : Usize) (req : fictionet_proto_ip.icmp.Echo) (p : Slice U8)
    (h40 : 40 ≤ p.length) (h40_at : 40 ≤ at_.val)
    (hle : at_.val ≤ h.end.val) (hend_le : h.end.val ≤ p.length) (hend32 : h.end.val ≤ U32.max)
    (hlim : h.end.val = limit6 (wire p.val))
    (hsrc : h.source.val = v6Src (wire p.val)) (hdst : h.destination.val = v6Dst (wire p.val))
    (haddr : Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val))
    (hno_err : ∀ e, ¬ Icmp6HasError (addr6 (source6 (wire p.val))) (addr6 (destination6 (wire p.val)))
      (slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val)) e)
    {code : BitVec 8}
    (hmean : icmp6Meaning (slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val)) =
      some (.echoRequest code (BitVec.ofNat 16 req.identifier.val) (BitVec.ofNat 16 req.sequence.val)
        ((slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val)).drop 8)))
    (hadFrag : Bool) :
    ∃ h', V6EchoPost mem c e4 e6 g4 g6 s q now h at_ req p hadFrag h' := by
  have plain : echoHost c e4 e6 [] g4 g6 {} h.source s.host.now = hostOf c e4 e6 g4 g6 := hostConfigTaking_none _
  obtain ⟨h', act, owe, told⟩ := v6_echo_told (taken := {}) (RoutedInv.of_ipInv hinv) aged
    ⟨h40, h40_at, hle, hend_le, hend32, hlim, hsrc, hdst⟩ (by rwa [hostConfigTaking_none]) hno_err hmean hadFrag
  have redirect := hostSameCore_redirOf told.core
  have kept : IpInv mem c e4 e6 g4 g6 { s with host := h' } { q with owed := q.owed ++ owe } :=
    ipInv_of_hostSameCore hinv h' told.core rfl rfl rfl told.owes told.size
      (fun f member => by
        rw [redirect]
        rcases List.mem_append.mp member with old | new
        · exact hinv.owedOk f old
        · obtain ⟨-, -, fits, goes, -⟩ := told.sent f new
          exact goes.owed_ok e4 g4 g6 _ fits)
      (by rw [told.limit]; exact hinv.limit) (by rw [told.limit, told.core.now_eq]; exact hinv.limitLeNow)
  refine ⟨h', told.run, told.core, told.limit, ?_⟩
  by_cases room : q.owed.length < q.ring
  · refine .inl ⟨act, owe, by simpa only [plain] using told.answer now.val room, fun none_ out reply => by
      simpa only [plain] using told.refused out reply none_, ?_, kept⟩
    cases owe with
    | nil => exact .inl ⟨rfl, told.alone⟩
    | cons f rest => obtain ⟨reply, one, -⟩ := told.sent f List.mem_cons_self; exact .inr ⟨f, one, reply⟩
  · obtain ⟨rfl, full⟩ := told.full (RoutedInv.of_ipInv hinv) room
    exact .inr ⟨by simpa using kept, full⟩

end IpLayerV6
