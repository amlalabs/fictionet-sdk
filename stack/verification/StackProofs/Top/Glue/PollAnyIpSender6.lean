import StackProofs.Top.Glue.PollAnyIpSender
import StackProofs.Top.Glue.PollEntryIpNativeHeaderBase
import StackProofs.Top.Glue.PollNativeIpAdmissionStack
import IpLayer.Lemmas.Send.Ipv6BuiltOfWrite

/-! An IPv6 send from any source the host sends from, with `any_ip` on or off: which sources get a
header, what the host answers for them, and that the packet it writes is one it may send. A source
only taken in counts as its own for that send. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip fictionet_interface_datagrams
open IpLayerWire IpLayerHost IpLayerV4 IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {r4 : List routes.Route4}
  {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {clock : U64}
  {s : StackDriven.IpState R MB} {q : Whole.State} {rq : IpSend U32 Unit}

/-- The sources `header_for` sends an IPv6 packet from at the clock `clock`: none, in address
initialization; an address the host holds; one it only takes in. -/
def SendSource6 (c : Config) (e6 : List Cidr6) (r6 : List routes.Route6) (clock : U64)
    (rq : IpSend U32 Unit) (src : U128) : Prop :=
  (src.val = 0 ∧ Initialization6Send (sendOf rq []) = true) ∨
    (src.val ≠ 0 ∧
      (e6.any (fun e => e.address == src) = true ∨ takenSender6 c e6 r6 clock src = true))

theorem takenSender6_nil {src : U128} : takenSender6 c e6 [] clock src = false := by
  simp [takenSender6, selectRoute6_nil]

/-- Without an IPv6 route the host sends from the addresses it holds only. -/
theorem SendSource6.held_of_nil {src : U128} (may : SendSource6 c e6 [] clock rq src) :
    (src.val = 0 ∧ Initialization6Send (sendOf rq []) = true) ∨
      (src.val ≠ 0 ∧ e6.any (fun e => e.address == src) = true) :=
  may.imp id fun ⟨set, from_⟩ => ⟨set, from_.resolve_right (by simp [takenSender6_nil])⟩

/-- What the host only takes in and sends from, read off its own answers. -/
theorem IpNativeEvolvedInv.takenSender6_run {times : IpTimes} (inv : IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s q) (src : U128) :
    ∃ takes holds, v6.Host.any_ip_ours6 (ipMem R MB) s.host src = ok takes ∧
      Host.holds6 (ipMem R MB) s.host src = ok holds ∧
      holds = e6.any (fun cidr => cidr.address == src) ∧
      takenSender6 c e6 r6 s.host.now src = (takes && !holds) := by
  obtain ⟨addrs, read, fits, _⟩ := inv.addr4
  obtain rfl : addrs = s.host.v4.to_slice := (Library.ok_inj read).symm
  obtain ⟨addrs6, read6, fits6, taken⟩ := inv.addr6
  obtain rfl : addrs6 = s.host.v6.to_slice := (Library.ok_inj read6).symm
  have reads := ipAdmissionView_reads s.host (by simpa using fits) (by simpa using fits6)
  have config : (ipAdmissionView s.host).config = { c with reassembly_timeout_ms := times.stored } := inv.stored
  have held : (ipAdmissionView s.host).addresses6 = e6 := by simpa [ipAdmissionView] using taken
  have rows : (ipAdmissionView s.host).routes6 = r6 := inv.routes6Take
  have holds : (ipAdmissionView s.host).holds6 =
      fun router => e6.any fun cidr => decide (cidr.address = router) := by
    funext router; rw [IpAdmissionView.holds6, held]
  refine ⟨_, _, reads.takes6_run src, reads.holds6_run src, ?_, ?_⟩
  · rw [holds]
    exact List.any_congr rfl fun e => by by_cases h : e.address = src <;> simp [h]
  · unfold takenSender6 IpAdmissionView.takes6
    rw [config, rows, holds]
    rfl

/-- A route for a send comes from such a source: the last-route cache names held sources only. -/
theorem IpNativeEvolvedInv.sendSource6_of_pick {times : IpTimes} (inv : IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s q)
    {da : Std.Array U8 16#usize} (destination : rq.destination = .V6 da) {src : U128}
    {hop : Option addresses.Address}
    (pick : IpEffect.Pick6 (ipMem R MB) s.host rq src (core.num.U128.from_be_bytes da) (.Ok hop)) :
    SendSource6 c e6 r6 s.host.now rq src := by
  have nonzero (set : src ≠ 0#u128) : src.val ≠ 0 := fun zero => set (UScalar.eq_of_val_eq (by rw [zero]; rfl))
  obtain ⟨takes, holds, takesRun, holdsRun, holdsIs, is⟩ := inv.takenSender6_run src
  cases pick with
  | unspecified zero initialization _ =>
    have same := initialization6_eq rq rq da [] destination rfl rfl rfl
    exact .inl ⟨by rw [zero]; rfl, Library.ok_inj (same.symm.trans initialization)⟩
  | cached set cache _ =>
    refine .inr ⟨nonzero set, .inl ?_⟩
    rcases stored : s.host.last6 with ⟨source, target, found⟩
    cases found with
    | none => simp [IpEffect.cachedHop6, stored] at cache
    | some next =>
      simp only [IpEffect.cachedHop6, stored] at cache
      split at cache
      · next same =>
        obtain ⟨⟨rfl, rfl⟩, _⟩ := same
        simpa [beq_iff_eq] using (inv.routeCache.last6_valid _ _ next stored).1
      · cases cache
  | lookup set _ found =>
    refine .inr ⟨nonzero set, ?_⟩
    cases found with
    | held held _ => exact .inl (holdsIs.symm.trans (Library.ok_inj (holdsRun.symm.trans held)))
    | anyIp held ours _ =>
      cases Library.ok_inj (takesRun.symm.trans ours)
      cases Library.ok_inj (holdsRun.symm.trans held)
      exact .inr is

/-- From such a source `route6_for` answers the cached hop or that of the route table. -/
theorem IpNativeEvolvedInv.pick6_of_sendSource {times : IpTimes} (inv : IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s q)
    {da : Std.Array U8 16#usize} (destination : rq.destination = .V6 da) {src : U128}
    (may : SendSource6 c e6 r6 s.host.now rq src) {hop : Option addresses.Address}
    (route : Host.next_hop6 (ipMem R MB) s.host (core.num.U128.from_be_bytes da) = ok hop)
    (noCache : src ≠ 0#u128 →
      IpEffect.cachedHop6 s.host src (core.num.U128.from_be_bytes da) = none) :
    IpEffect.Pick6 (ipMem R MB) s.host rq src (core.num.U128.from_be_bytes da) (.Ok hop) := by
  obtain ⟨takes, holds, takesRun, holdsRun, holdsIs, is⟩ := inv.takenSender6_run src
  rcases may with ⟨zero, initialization⟩ | ⟨set, from_⟩
  · exact .unspecified (UScalar.eq_of_val_eq zero)
      ((initialization6_eq rq rq da [] destination rfl rfl rfl).trans (by rw [initialization])) route
  · have set' : src ≠ 0#u128 := fun zero => set (by rw [zero]; rfl)
    refine .lookup set' (noCache set') ?_
    cases holds with
    | true => exact .held holdsRun route
    | false =>
      rw [← holdsIs] at from_
      rw [from_.resolve_left (by simp)] at is
      cases takes with
      | true => exact .anyIp holdsRun takesRun route
      | false => cases is

/-- From any other source the header waits: a notice of the link may still bring the address. -/
theorem IpNativeEvolvedInv.later6_of_not_sendSource {times : IpTimes} (inv : IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s q)
    {src dst : U128} (set : src ≠ 0#u128) (not : ¬ SendSource6 c e6 r6 s.host.now rq src) :
    IpEffect.Pick6 (ipMem R MB) s.host rq src dst (.Err .Later) := by
  obtain ⟨takes, holds, takesRun, holdsRun, holdsIs, is⟩ := inv.takenSender6_run src
  have nonzero : src.val ≠ 0 := fun zero => set (UScalar.eq_of_val_eq (by rw [zero]; rfl))
  have notHeld : e6.any (fun e => e.address == src) = false :=
    Bool.eq_false_iff.mpr fun held => not (.inr ⟨nonzero, .inl held⟩)
  have notTaken : takenSender6 c e6 r6 s.host.now src = false :=
    Bool.eq_false_iff.mpr fun taken => not (.inr ⟨nonzero, .inr taken⟩)
  rw [notHeld] at holdsIs
  subst holdsIs
  rw [notTaken] at is
  have noTake : takes = false := by simpa using is.symm
  subst noTake
  refine .lookup set ?_ (.later holdsRun takesRun)
  rcases stored : s.host.last6 with ⟨source, target, found⟩
  cases found with
  | none => simp only [IpEffect.cachedHop6, stored]
  | some next =>
    simp only [IpEffect.cachedHop6, stored]
    split
    · next same =>
      obtain ⟨⟨rfl, _⟩, _⟩ := same
      have held : e6.any (fun e => e.address == source) = true := by
        simpa [beq_iff_eq] using (inv.routeCache.last6_valid _ _ next stored).1
      rw [notHeld] at held; cases held
    · rfl

/-- What `ipv6.write` wrote for a send from `s` to `d`, and that `host` may send it. -/
structure SenderWrote6 (host : HostConfig) (c : Config) (rq : IpSend U32 Unit) (s d : Std.Array U8 16#usize)
    (nh : U128) (out out' : Slice U8) : Prop where
  write_eq : fictionet_proto_ip.ipv6.write out
      { traffic_class := rq.tos, flow_label := 0#u32, next_header := rq.protocol,
        hop_limit := rq.hop_limit.getD c.hop_limit,
        source := core.num.U128.from_be_bytes s, destination := core.num.U128.from_be_bytes d } =
      ok (true, out')
  length_eq : out'.length = out.length
  drop_eq : out'.val.drop 40 = out.val.drop 40
  source_eq : source6 (wire out'.val) = wire s.val
  destination_eq : destination6 (wire out'.val) = wire d.val
  traffic_class_eq : trafficClass6 (wire out'.val) = rq.tos.val
  next_header_eq : v6NextHeader (wire out'.val) = rq.protocol.val
  built : Ipv6Built host (sendOf rq (wire (out.val.drop 40))) ⟨natBytes 16 nh.val, wire out'.val, rq.tos.val⟩

/-- The packet written for a send from `s`, and that the host with the source among its own may
send it. -/
theorem sender6_built_of_write (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (clock : U64)
    (rq : IpSend U32 Unit) (s d : Std.Array U8 16#usize) (nh : U128) (out : Slice U8)
    (hsrc_eq : rq.source = .V6 s) (hdst_eq : rq.destination = .V6 d)
    (h40 : 40 ≤ out.length) (hmax : out.length - 40 ≤ 65535)
    (hp0 : rq.protocol.val ≠ 0) (hp43 : rq.protocol.val ≠ 43) (hp44 : rq.protocol.val ≠ 44)
    (hp46 : rq.protocol.val ≠ 46) (hp50 : rq.protocol.val ≠ 50) (hp51 : rq.protocol.val ≠ 51)
    (hp59 : rq.protocol.val ≠ 59) (hp60 : rq.protocol.val ≠ 60)
    (hd0 : (core.num.U128.from_be_bytes d).val ≠ 0)
    (hd1 : (core.num.U128.from_be_bytes d).val ≠ 1)
    (hdmc : ¬ ((core.num.U128.from_be_bytes d).val / 2 ^ 120 = 255 ∧
      ((core.num.U128.from_be_bytes d).val / 2 ^ 112) % 16 = 0))
    (hs1 : (core.num.U128.from_be_bytes s).val ≠ 1)
    (hsmc : (core.num.U128.from_be_bytes s).val / 2 ^ 120 ≠ 255)
    (hs_ok : SendSource6 c e6 r6 clock rq (core.num.U128.from_be_bytes s)) :
    ∃ out', SenderWrote6 (sendHost c e4 e6 g4 g6 r4 r6 clock rq) c rq s d nh out out' := by
  unfold sendHost
  rw [senderOf_v6 hsrc_eq hdst_eq]
  set src := core.num.U128.from_be_bytes s with srcIs
  cases is : takenSender6 c e6 r6 clock src with
  | false =>
    obtain ⟨out', written⟩ := ipv6_built_of_write c e4 e6 g4 g6 rq s d nh out hsrc_eq hdst_eq h40 hmax
      hp0 hp43 hp44 hp46 hp50 hp51 hp59 hp60 hd0 hd1 hdmc hs1 hsmc
      (hs_ok.imp id fun ok => ⟨ok.1, ok.2.resolve_right (by rw [is]; simp)⟩)
    refine ⟨out', written.write_eq, written.length_eq, written.drop_eq, written.source_eq, written.destination_eq,
      written.traffic_class_eq, written.next_header_eq, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte, hostConfigTaking_none]
    exact written.built
  | true =>
    have set' : src.val ≠ 0 := fun zero => by
      have none_ : src = 0#u128 := UScalar.eq_of_val_eq zero
      rw [none_] at is
      simp [takenSender6, unicastSource6] at is
    obtain ⟨out', written⟩ := ipv6_built_of_write c e4 [⟨src, 128#u8⟩] g4 g6 rq s d nh out hsrc_eq hdst_eq h40 hmax
      hp0 hp43 hp44 hp46 hp50 hp51 hp59 hp60 hd0 hd1 hdmc hs1 hsmc (.inr ⟨set', by simp [← srcIs]⟩)
    refine ⟨out', written.write_eq, written.length_eq, written.drop_eq, written.source_eq, written.destination_eq,
      written.traffic_class_eq, written.next_header_eq, ?_⟩
    obtain ⟨pk, off, fields⟩ := written.built.fields
    refine Ipv6BuiltFields.spec (pk := pk) (off := off) { fields with
      encodes := fields.encodes, hop_limit_eq := fields.hop_limit_eq, may_send := ?_ }
    refine ⟨fields.may_send.1.imp (fun own => ?_) id, fields.may_send.2⟩
    simp only [nodeAddresses, hostOf_own6, List.any_cons, List.any_nil, Bool.or_false, beq_iff_eq] at own
    show (hostConfigTaking _ _).own6 (natBytes 16 pk.header.src.toNat) = true
    simp only [↓reduceIte, hostConfigTaking, TakenAddress.names6, Bool.or_eq_true]
    exact .inr (by simpa using own)

#print axioms IpNativeEvolvedInv.takenSender6_run
#print axioms IpNativeEvolvedInv.sendSource6_of_pick
#print axioms IpNativeEvolvedInv.pick6_of_sendSource
#print axioms IpNativeEvolvedInv.later6_of_not_sendSource
#print axioms sender6_built_of_write

end StackGlue.Poll
