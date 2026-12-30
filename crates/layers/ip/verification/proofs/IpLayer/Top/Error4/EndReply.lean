import IpLayer.Lemmas.V4.Timeout
import IpLayer.Top.Admission.ErrorSource4
import IpLayer.Top.Admission.InOrder
import IpLayer.Top.Admission.Named4
import IpLayer.Top.Error4.Key
import IpLayer.Top.Error4.Send
import IpLayer.Top.Routed.OrderedHop4
import IpLayer.Top.Routed.PathsHop
import IpLayer.Top.Routed.Reads

/-! # When a Time Exceeded about an IPv4 fragment is valid, on a host with any static routes

The host reads its addresses, its routes and what it takes in from `hostView`. `RoutedInv.reply4`: the message it
sends is a valid one to the first hop. `RoutedInv.no_reply4`: where it finds no next hop, no message is valid. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV4 IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c c₀ : Config} {e4 : List Cidr4} {e6 : Addresses6}
  {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
  {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}

/-- The host with the router its routes give for `source`, and with the destination it takes in for a datagram from
there among its own. -/
abbrev askedHost (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (r4 : List routes.Route4) (g4 : List U32)
    (g6 : List U128) (now : U64) (source : U32) (address : TakenAddress) : HostConfig :=
  hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) (selectRoute4 r4 source now) none) address

/-- An address the host holds or takes in is that of one host. -/
theorem RoutedInv.single4 (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) {source destination a : U32}
    (own : (hostView c e4 e6 r4 r6 s.host).holds4 a = true ∨
      ((hostView c e4 e6 r4 r6 s.host).arrivesFor4 source destination).v4 = some a) : SingleHost4 e4 a := by
  rcases own with held | taken
  · obtain ⟨cidr, inside, same⟩ := List.any_eq_true.mp held
    exact .of_local (inv.cfgOk.at1280 (any := false)) ⟨cidr, inside, congrArg UScalar.val (of_decide_eq_true same)⟩
  · exact IpAdmissionView.arrivesFor4_single taken

/-- From an address it only takes in, the host reaches that address itself directly. -/
theorem IpAdmissionView.nextHop4_self {view : IpAdmissionView} {a : U32} {clock : U64} {tos : U8}
    (takes : view.takes4 a = true) (free : view.holds4 a = false) : view.nextHop4 clock a a tos = some a := by
  have none_ : view.addresses4.any (fun cidr => decide (cidr.address = a)) = false := free
  simp [IpAdmissionView.nextHop4, takenDirect4, takes, none_]

/-- The next hop of a message back to `source`, from an address the host holds or takes in, is its first hop. A datagram
that an address taken in sent to itself is answered from that address. -/
theorem RoutedInv.first_hop4 (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q)
    (fresh : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths) {from_ source destination : U32} {tos : U8}
    {hop : List UInt8} (own : (hostView c e4 e6 r4 r6 s.host).holds4 from_ = true ∨
      ((hostView c e4 e6 r4 r6 s.host).arrivesFor4 source destination).v4 = some from_)
    (apart : ((hostView c e4 e6 r4 r6 s.host).arrivesFor4 source destination).v4 = some source → from_ = destination) :
    FirstHop (askedHost c e4 e6 r4 g4 g6 s.host.now source
        ((hostView c e4 e6 r4 r6 s.host).arrivesFor4 source destination)) q.paths
      ⟨false, natBytes 4 from_.val, natBytes 4 source.val, tos.val⟩ hop ↔
    ∃ next, (hostView c e4 e6 r4 r6 s.host).nextHop4 s.host.now from_ source tos = some next ∧
      hop = natBytes 4 next.val := by
  set view := hostView c e4 e6 r4 r6 s.host with viewIs
  have held := firstHop_hostConfigWithStatic_iff_hop4Routed (e6 := e6) (g4 := g4) (g6 := g6) inv.paths
    (redirUnicast_of_host inv.redirGateway) fresh (selectRoute4 r4 source s.host.now) (fun none_ => by rw [none_]; rfl)
    from_ source tos hop
  rw [← inv.tried4 s.host, ← viewIs] at held ⊢
  refine nextHop4_firstHop_taking (view := view) ?_ held
  rcases own with holds | named
  · -- an address held is no address taken in
    have other {a : U32} (differs : ∀ d, (view.arrivesFor4 source destination).v4 = some d → a ≠ d) :
        (view.arrivesFor4 source destination).names4 (natBytes 4 a.val) = false := by
      rw [TakenAddress.names4]
      cases taken : (view.arrivesFor4 source destination).v4 with
      | none => rfl
      | some d =>
        simp only [Option.any_some, beq_eq_false_iff_ne, ne_eq]
        exact fun equal => differs d taken (UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) equal))
    have named {d : U32} (taken : (view.arrivesFor4 source destination).v4 = some d) : d = destination ∧ from_ ≠ d := by
      obtain ⟨is, -, free, -⟩ := (view.arrivesFor4_named source destination).2.2 d taken
      exact ⟨is, by rintro rfl; rw [holds] at free; cases free⟩
    refine .inl ⟨holds, other fun d taken => (named taken).2, other ?_⟩
    rintro d taken rfl
    exact (named taken).2 ((apart taken).trans (named taken).1.symm)
  · obtain ⟨rfl, takes, free, -⟩ := (view.arrivesFor4_named source destination).2.2 _ named
    refine .inr ⟨named, takes, free, ?_⟩
    unfold IpAdmissionView.arrivesFor4 at named ⊢
    split
    · simp [IpAdmissionView.takenFrom4, takes, free]
    · rename_i closed; rw [ite_eq_right closed] at named; cases named

/-- Where the host has no next hop back to `source`, neither from the destination of the fragment nor from an address
it holds, no error about the fragment is valid. -/
theorem RoutedInv.no_reply4 (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q)
    (fresh : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths) (z : Zero)
    (silent : ∀ from_, from_ = wireDestination4 z.invoking ∨ (hostView c e4 e6 r4 r6 s.host).holds4 from_ = true →
      (hostView c e4 e6 r4 r6 s.host).nextHop4 s.host.now from_ (wireSource4 z.invoking) 0#u8 = none) :
    ¬ ∃ fs, TakenExpire4ReplyOk c₀ (hostOf c e4 e6 g4 g6) q.paths
      ((hostView c e4 e6 r4 r6 s.host).arrivesFor4 (wireSource4 z.invoking) (wireDestination4 z.invoking))
      (selectRoute4 r4 (wireSource4 z.invoking) s.host.now) z fs := by
  rintro ⟨fs, some_, _, out, part, x, response, cut, carries, each⟩
  obtain ⟨f, inside⟩ := List.exists_mem_of_ne_nil fs some_
  obtain ⟨_, tos, first⟩ := each f inside
  let from_ : U32 := ⟨out.header.src⟩
  have own := (IpAdmissionView.taking_local4 (hostView c e4 e6 r4 r6 s.host) e6 g4 g6 _ _ from_).mp response.fields.src_own
  have back : out.header.dst.toNat = (wireSource4 z.invoking).val := by rw [response.fields.dst_eq]; rfl
  rw [key4_of_carries4Reply carries inside tos, (ends_of_cut cut).1, (ends_of_cut cut).2, back] at first
  have apart (taken : ((hostView c e4 e6 r4 r6 s.host).arrivesFor4 (wireSource4 z.invoking)
      (wireDestination4 z.invoking)).v4 = some (wireSource4 z.invoking)) : from_ = wireDestination4 z.invoking := by
    obtain ⟨same, takes, free, -⟩ := (IpAdmissionView.arrivesFor4_named _ _ _).2.2 _ taken
    have none_ := silent _ (.inl rfl)
    rw [← same, IpAdmissionView.nextHop4_self takes free] at none_
    cases none_
  obtain ⟨next, found, _⟩ := (inv.first_hop4 (tos := 0#u8) fresh own apart).mp first
  rw [silent from_ (own.symm.imp (fun named => ((IpAdmissionView.arrivesFor4_named _ _ _).2.2 _ named).1) id)] at found
  cases found

/-- The Time Exceeded `f` about the first fragment `z` that `v4::send` queues to its next hop is valid at the host
with the destination it takes in, and goes to its first hop. -/
theorem RoutedInv.reply4 (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q)
    (fresh : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths) {z : Zero} {source destination from_ next : U32}
    {quote cut : Slice U8} {f : StackBoundary.Frame} {out : Ipv4Datagram} (kept : FirstPart4 z source destination)
    (quoted : Quotes c.mtu.val z.invoking quote)
    (alone : z.linkGroup = false) (named : source.val / 2 ^ 24 ≠ 0) (notClassE : source.val / 2 ^ 28 ≠ 15)
    (noError : ¬ zeroNoErrorAbout4 z)
    (valid : validSource4 (hostOf c e4 e6 g4 g6) (source4 z.invoking) = true)
    (ours : (hostView c e4 e6 r4 r6 s.host).holds4 destination = true ∨
      ((hostView c e4 e6 r4 r6 s.host).arrivesFor4 source destination).v4 = some destination)
    (which : from_ = destination ∨ (hostView c e4 e6 r4 r6 s.host).holds4 from_ = true)
    (apart : ((hostView c e4 e6 r4 r6 s.host).arrivesFor4 source destination).v4 = some source → from_ = destination)
    (found : (hostView c e4 e6 r4 r6 s.host).nextHop4 s.host.now from_ source 0#u8 = some next)
    (sent : SentFrame4 c from_ source (.timeExceeded 1 (wire quote.val)) quote cut next f out)
    (fits : f.bytes.length ≤ c.mtu.val) :
    TakenExpire4ReplyOk c (hostOf c e4 e6 g4 g6) q.paths
      ((hostView c e4 e6 r4 r6 s.host).arrivesFor4 source destination) (selectRoute4 r4 source s.host.now) z [f] := by
  set view := hostView c e4 e6 r4 r6 s.host with viewIs
  have own : view.holds4 from_ = true ∨ (view.arrivesFor4 source destination).v4 = some from_ :=
    which.elim (fun same => same ▸ ours) .inl
  rw [kept.source_octets, validSource4_hostOf_iff] at valid
  have word {a : U32} {n : Nat} (value : a.val = n) : BitVec.ofNat 32 n = a.bv :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, ← value, Nat.mod_eq_of_lt (u32_lt a)]; rfl)
  have response := timeExceeded4_response (cfg := askedHost c e4 e6 r4 g4 g6 s.host.now source
      (view.arrivesFor4 source destination))
    ⟨broadcast4_hostOf_iff c e4 e6 g4 g6, (IpAdmissionView.taking_local4 view e6 g4 g6 _ _ _).mpr own, inv.single4 own,
      inv.single4 ours, word kept.source_val, word kept.destination_val, valid, notClassE, named⟩
    kept.trusted kept.first kept.more alone kept.kept kept.destination_octets noError quoted.quote
    sent.carries.1.choose_spec sent.unfragmented (by rw [sent.ttl_eq]; have := inv.cfgOk.hop_limit_pos; omega)
    sent.protocol_icmp sent.src_eq sent.dst_eq sent.payload_encodes
  obtain ⟨part, cut, carried⟩ := carries4Reply_of_carriesCut (e4 := e4) (e6 := e6) (g4 := g4) (g6 := g6)
    q.paths sent.carries quoted fits
  obtain ⟨_, written, _, _, key, _⟩ := sent.written
  have goes : Whole.key4 f.bytes = wayBack4 from_ source :=
    (key4_of_carries4 ⟨written.encodes, by rw [sent.tos, written.tos]; rfl⟩).trans key
  refine ⟨by simp, noError, out, part, _, response, cut, carried, fun f' inside => ?_⟩
  obtain rfl := List.mem_singleton.mp inside
  exact ⟨fits, sent.tos, by rw [goes, sent.next_hop]; exact (inv.first_hop4 fresh own apart).mpr ⟨next, found, rfl⟩⟩

/-- The rule for a destination the host holds asks the same of an error, at the host with the address it takes in. -/
theorem ordered_reply4_iff {cfg : HostConfig} {paths : HostPaths} (live : paths.failed = []) (address : TakenAddress)
    (now : U64) (z : Zero) (fs : List StackBoundary.Frame) :
    OrderedExpire4ReplyOk c₀ (hostConfigTaking cfg address) r4 r6 paths now.val z fs ↔
      TakenExpire4ReplyOk c₀ cfg paths address (selectRoute4 r4 (wireSource4 z.invoking) now) z fs := by
  unfold OrderedExpire4ReplyOk TakenExpire4ReplyOk
  refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun full => exists_congr fun out =>
    exists_congr fun x => and_congr_right fun response => and_congr_right fun cut => and_congr_right fun carries =>
    forall₂_congr fun f inside => and_congr_right fun _ => and_congr_right fun tos => ?_
  have back : out.header.dst.toNat = (wireSource4 z.invoking).val := by
    rw [(ends_of_cut cut).2, response.fields.dst_eq]; rfl
  rw [key4_of_carries4Reply carries inside tos, back]
  exact orderedFirstHop4_iff live (by rw [addr4_natBytes]; exact selectRoute4_ordered r4 _ _)

end IpLayerTop
