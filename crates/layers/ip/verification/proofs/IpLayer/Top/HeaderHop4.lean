import IpLayer.Effect.HeaderTo
import IpLayer.Effect.Initialization4
import IpLayer.Effect.Host.HeaderFor
import IpLayer.Top.Admission.Reads
import IpLayer.Top.RecordHop4

/-! # Where IP sends an IPv4 packet of a transport, or why it does not

From an address the host holds, to a destination outside 0/8 and 127/8 and with time to live: the header goes to the next
hop that IP's reading gives at IP's clock, also when IP takes that hop from the last route it chose. IP refuses only a
packet that is too large or has no next hop, and it never asks to wait. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4}
  {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {q : Whole.State} {view : IpHostView}

/-- What IP answers for a packet whose next hop is `hop`. -/
def AnswersHop4 (hop : Option U32) : fictionet_core.layer.Sending (fictionet_interface_packets.Frame U32)
    fictionet_interface_datagrams.SendRefusal → Prop
  | .Now head => ∃ next, hop = some next ∧ head.requested.next_hop = .V4 (core.num.U32.to_be_bytes next)
  | .Never why => hop = none ∨ ∃ most, why = .TooLarge most
  | .Later => False

/-- Once the hop is known, IP refuses only a packet that is too large or has no hop. -/
private theorem header4_answers {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {request : fictionet_interface_datagrams.IpSend U32 Unit} {destination : U32} {hop address} {answer}
    (made : IpEffect.Address4 hop address) (run : Host.header4 mem host request destination address = ok answer) :
    AnswersHop4 hop answer := by
  obtain ⟨_, _, run⟩ := IpEffect.header4_run mem run
  cases (IpEffect.header_to_effect _ _ _ _ _).mp run with
  | noRoute => cases made; exact .inl rfl
  | tooLarge => exact .inr ⟨_, rfl⟩
  | now =>
    cases made with
    | some read =>
      simp only [fictionet_core.addresses.Address.v4, lift, Std.bind_ok] at read
      cases Library.ok_inj read
      exact ⟨_, rfl, rfl⟩

private theorem top_octet {address top : U32} (read : address >>> 24#i32 = ok top) : top.val = address.val / 2 ^ 24 := by
  obtain ⟨_, run, value⟩ := Library.ok_of_spec (show address >>> 24#i32 ⦃ r => r.val = address.val / 2 ^ 24 ⦄ by
    step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
  cases Library.ok_inj (run.symm.trans read)
  exact value

/-- The last route IP chose is the one its reading gives, from every address the host holds. -/
private theorem RoutedInv.cached_hop4 (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 ip q) (reads : IpReads mem ip view)
    {source destination hop : U32} (cached : IpEffect.cachedHop4 ip.host.last4 destination = some hop)
    (held : view.holds4 source = true) (clock : U64) (tos : U8) :
    view.nextHop4 clock source destination tos = some hop := by
  have last : ip.host.last4 = (destination, some hop) := by
    unfold IpEffect.cachedHop4 at cached
    grind
  have unrouted : r4 = [] := by
    by_contra some_
    cases (congrArg Prod.snd last).symm.trans (inv.routeCache.last4_empty some_)
  obtain ⟨rfl, rfl, plain⟩ := inv.reads4 reads
  obtain ⟨free, hop4⟩ := inv.last4 _ _ last
  obtain ⟨_, inside, is⟩ := List.any_eq_true.mp held
  have goes := hop4 source tos ((of_decide_eq_true is) ▸ (inv.cfgOk.addrs4_ok _ inside).net_ne_zero) held
  rw [IpAdmissionView.nextHop4, view.not_taken held, Bool.and_false, ite_eq_right Bool.false_ne_true, reads.redirect4,
    plain, unrouted, redirOf, free]
  exact (ite_self _).trans goes

/-- IP refuses the arguments of an IPv4 packet without time to live. -/
theorem header_lives {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {request : fictionet_interface_datagrams.IpSend U32 Unit}
    {destination : Std.Array U8 4#usize} (to_ : request.destination = .V4 destination) {answer}
    (run : Host.header_for mem host request = ok answer) (takes : answer ≠ .Never .Arguments) :
    request.hop_limit ≠ some 0#u8 := by
  intro zero
  have ttl : IpEffect.ttl4 host request = 0#u8 := by rw [IpEffect.ttl4, zero]; rfl
  cases (IpEffect.header_for_effect mem _ _ _).mp run with
  | mixed | zeroTtl | unspecifiedRefused | unowned => exact takes rfl
  | v6 there | v6Refused there => cases to_.symm.trans there
  | unspecified _ _ lives | held _ _ lives | anyIp _ _ lives => exact lives ttl

/-- IP refuses the arguments of a packet to 0/8 or 127/8. -/
theorem header_away {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {request : fictionet_interface_datagrams.IpSend U32 Unit}
    {destination : Std.Array U8 4#usize} (to_ : request.destination = .V4 destination) {answer}
    (run : Host.header_for mem host request = ok answer) (takes : answer ≠ .Never .Arguments) :
    (core.num.U32.from_be_bytes destination).val / 2 ^ 24 ≠ 0 ∧
      (core.num.U32.from_be_bytes destination).val / 2 ^ 24 ≠ 127 := by
  have away {first : U32} (read : core.num.U32.from_be_bytes destination >>> 24#i32 = ok first) (zero : first ≠ 0#u32)
      (loop : first ≠ 127#u32) : (core.num.U32.from_be_bytes destination).val / 2 ^ 24 ≠ 0 ∧
        (core.num.U32.from_be_bytes destination).val / 2 ^ 24 ≠ 127 :=
    ⟨fun is => zero (UScalar.eq_of_val_eq ((top_octet read).trans is)),
      fun is => loop (UScalar.eq_of_val_eq ((top_octet read).trans is))⟩
  cases (IpEffect.header_for_effect mem _ _ _).mp run with
  | mixed | zeroTtl | unspecifiedRefused | unowned => exact absurd rfl takes
  | v6 there | v6Refused there => cases to_.symm.trans there
  | unspecified there _ _ _ _ _ route | held there _ _ _ _ _ route =>
    cases to_.symm.trans there
    cases route with
    | badDestination => exact absurd rfl takes
    | routed read zero loop => exact away read zero loop
  | anyIp there _ _ _ _ _ _ header =>
    cases to_.symm.trans there
    cases IpEffect.header_any_ip4_to_run mem header with
    | refused | broadcast => exact absurd rfl takes
    | routed read zero loop => exact away read zero loop

/-- What IP answers for an IPv4 packet of a transport, by the next hop of its reading. -/
theorem RoutedInv.header_hop4 (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 ip q) (reads : IpReads mem ip view)
    {request : fictionet_interface_datagrams.IpSend U32 Unit} {source destination : Std.Array U8 4#usize}
    (four : request.source = .V4 source) (to_ : request.destination = .V4 destination) {answer}
    (run : Host.header_for mem ip.host request = ok answer)
    (held : view.holds4 (core.num.U32.from_be_bytes source) = true) (lives : request.hop_limit ≠ some 0#u8)
    (away : (core.num.U32.from_be_bytes destination).val / 2 ^ 24 ≠ 0 ∧
      (core.num.U32.from_be_bytes destination).val / 2 ^ 24 ≠ 127) :
    AnswersHop4 (view.nextHop4 ip.host.now (core.num.U32.from_be_bytes source) (core.num.U32.from_be_bytes destination)
      request.tos) answer := by
  have assigned : (core.num.U32.from_be_bytes source).val / 2 ^ 24 ≠ 0 := by
    obtain ⟨_, inside, is⟩ := List.any_eq_true.mp held
    rw [(inv.reads4 reads).2.1] at inside
    exact of_decide_eq_true is ▸ (inv.cfgOk.addrs4_ok _ inside).net_ne_zero
  have admission := inv.admission_reads reads
  have holds := admission.holds4_run (core.num.U32.from_be_bytes source)
  rw [held] at holds
  cases (IpEffect.header_for_effect mem _ _ _).mp run with
  | mixed _ here => cases four.symm.trans here
  | v6 there | v6Refused there => cases to_.symm.trans there
  | zeroTtl _ _ ttl =>
    unfold IpEffect.ttl4 at ttl
    cases limit : request.hop_limit with
    | some own => rw [limit] at ttl lives; exact absurd (congrArg some ttl) lives
    | none =>
      have positive := inv.cfgOk.hop_limit_pos
      rw [limit, inv.cfgEq] at ttl
      rw [show c.hop_limit = 0#u8 from ttl] at positive
      exact absurd positive (by decide)
  | unspecifiedRefused _ here _ top zero | unspecified _ here _ top zero =>
    cases four.symm.trans here
    rw [zero] at top
    exact absurd (top_octet top).symm assigned
  | anyIp _ here _ _ _ not_ | unowned _ here _ _ _ not_ =>
    cases four.symm.trans here
    cases Library.ok_inj (holds.symm.trans not_)
  | held there here _ _ _ _ route =>
    cases to_.symm.trans there; cases four.symm.trans here
    cases route with
    | badDestination read refused =>
      have value := top_octet read
      rcases refused with rfl | rfl
      · exact absurd value.symm away.1
      · exact absurd value.symm away.2
    | @routed _ hop _ _ _ _ _ found address header =>
      have next : view.nextHop4 ip.host.now (core.num.U32.from_be_bytes source)
          (core.num.U32.from_be_bytes destination) request.tos = hop := by
        cases found with
        | lookup _ route => exact Library.ok_inj ((admission.next_hop4_run _ _ _ _).symm.trans route)
        | cached _ cached => exact inv.cached_hop4 reads cached held _ _
      rw [next]
      exact header4_answers address header

/-- An unheld, named IPv4 source accepted by IP uses the any-IP route and never waits at IP. -/
theorem RoutedInv.header_taken_hop4 (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 ip q) (reads : IpReads mem ip view)
    {request : fictionet_interface_datagrams.IpSend U32 Unit} {source destination : Std.Array U8 4#usize}
    (four : request.source = .V4 source) (to_ : request.destination = .V4 destination)
    (named : core.num.U32.from_be_bytes source ≠ 0#u32)
    (unheld : view.holds4 (core.num.U32.from_be_bytes source) = false) {answer}
    (run : Host.header_for mem ip.host request = ok answer)
    (takes : ∀ why, answer ≠ .Never why) :
    view.takes4 (core.num.U32.from_be_bytes source) = true ∧
      AnswersHop4 (view.nextHop4 ip.host.now (core.num.U32.from_be_bytes source)
        (core.num.U32.from_be_bytes destination) request.tos) answer := by
  have admission := inv.admission_reads reads
  cases (IpEffect.header_for_effect mem _ _ _).mp run with
  | mixed | zeroTtl | unspecifiedRefused | unowned => exact (takes _ rfl).elim
  | v6 there | v6Refused there => cases to_.symm.trans there
  | unspecified _ here _ _ _ boot _ =>
    cases four.symm.trans here
    have boot := Library.ok_inj ((IpEffect.initialization4_eq _ _ _).symm.trans boot)
    simp only [IpEffect.initializing4, Bool.and_eq_true, decide_eq_true_eq] at boot
    exact (named boot.1.2).elim
  | held _ here _ _ _ own _ =>
    cases four.symm.trans here
    rw [admission.holds4_run, unheld] at own
    cases Library.ok_inj own
  | anyIp there here _ _ _ _ ours header =>
    cases four.symm.trans here
    cases to_.symm.trans there
    have take := Library.ok_inj ((admission.takes4_run _).symm.trans ours)
    refine ⟨take, ?_⟩
    cases IpEffect.header_any_ip4_to_run mem header with
    | refused | broadcast => exact (takes _ rfl).elim
    | routed _ _ _ route address made _ =>
      rw [Library.ok_inj ((admission.next_hop4_run _ _ _ _).symm.trans route)]
      exact header4_answers address made

/-- The limited broadcast address is its own next hop, from any source: it is never forwarded (RFC 1122 3.2.1.3 (c)). -/
private theorem nextHop4_limited (view : IpAdmissionView) (clock : U64) (source : U32) (tos : U8) :
    view.nextHop4 clock source core.num.U32.MAX tos = some core.num.U32.MAX := by
  have direct (cfg : HostConfig) (from_ : List UInt8) : direct4 cfg from_ (natBytes 4 core.num.U32.MAX.val) = true := by
    unfold direct4
    rw [show limited4 (natBytes 4 core.num.U32.MAX.val) = true by decide, Bool.or_true, Bool.true_or, Bool.true_or]
  simp only [IpAdmissionView.nextHop4, hop4WithStatic_direct (direct _ _), ite_self]

/-- A packet that IP takes to the limited broadcast address goes to that address, from any source. -/
theorem RoutedInv.header_limited4 (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 ip q) (reads : IpReads mem ip view)
    {request : fictionet_interface_datagrams.IpSend U32 Unit}
    (to_ : request.destination = .V4 (core.num.U32.to_be_bytes core.num.U32.MAX)) {answer}
    (run : Host.header_for mem ip.host request = ok answer) (takes : ∀ why, answer ≠ .Never why) :
    ∃ header, answer = .Now header ∧ header.requested.next_hop = .V4 (core.num.U32.to_be_bytes core.num.U32.MAX) := by
  have admission := inv.admission_reads reads
  suffices AnswersHop4 (some core.num.U32.MAX) answer by
    cases answer with
    | Now header => obtain ⟨_, is, goes⟩ := this; cases is; exact ⟨header, rfl, goes⟩
    | Later => exact this.elim
    | Never => exact (takes _ rfl).elim
  have table {source : U32} {hop} (route : Host.next_hop4_for_at mem ip.host source core.num.U32.MAX request.tos
      ip.host.now = ok hop) : hop = some core.num.U32.MAX :=
    Library.ok_inj (route.symm.trans ((admission.next_hop4_run _ _ _ _).trans (congrArg ok (nextHop4_limited _ _ _ _))))
  cases (IpEffect.header_for_effect mem _ _ _).mp run with
  | mixed | zeroTtl | unspecifiedRefused | unowned => exact (takes _ rfl).elim
  | v6 there | v6Refused there => cases to_.symm.trans there
  | unspecified there _ _ _ zero _ route =>
    cases to_.symm.trans there
    cases route with
    | badDestination => exact (takes _ rfl).elim
    | routed _ _ _ found address header =>
      rw [AddressOctets.u32_from_to] at found
      cases found with
      | lookup _ route => exact table route ▸ header4_answers address header
      | cached assigned => exact (assigned zero).elim
  | held there _ _ _ _ own route =>
    cases to_.symm.trans there
    have own := Library.ok_inj ((admission.holds4_run _).symm.trans own)
    cases route with
    | badDestination => exact (takes _ rfl).elim
    | routed _ _ _ found address header =>
      rw [AddressOctets.u32_from_to] at found
      cases found with
      | lookup _ route => exact table route ▸ header4_answers address header
      | cached _ cached =>
        exact (inv.cached_hop4 reads cached own ip.host.now request.tos).symm.trans (nextHop4_limited _ _ _ _) ▸
          header4_answers address header
  | anyIp there _ _ _ _ _ _ header =>
    cases to_.symm.trans there
    rw [AddressOctets.u32_from_to] at header
    cases IpEffect.header_any_ip4_to_run mem header with
    | refused | broadcast => exact (takes _ rfl).elim
    | routed _ _ _ route address header => exact table route ▸ header4_answers address header

#print axioms RoutedInv.header_hop4
#print axioms RoutedInv.header_limited4

end IpLayerTop
