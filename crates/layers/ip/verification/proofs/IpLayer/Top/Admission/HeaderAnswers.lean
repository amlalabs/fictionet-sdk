import IpLayer.Effect.Host.HeaderInside
import IpLayer.Effect.Host.Hop6For
import IpLayer.Effect.Host.Route6For
import IpLayer.Effect.Constants
import IpLayer.Effect.Initialization4
import IpLayer.Effect.PayloadMax4
import IpLayer.Effect.PayloadMax6
import IpLayer.Lemmas.Queue.Front
import IpLayer.Lemmas.Send.Ipv4BuiltOfWrite
import IpLayer.Top.Admission.TakesLocal
import IpLayer.Top.HeaderSizes
import IpLayer.Top.MaxSizes4
import IpLayer.Top.MaxSizes6

/-! # The header of a packet always gets an answer

On a host whose addresses, routes and learned path sizes can be read, every request is answered: by `Host::header_for`
for a packet to the link (`header_out_answers`) and by `Ip::header_inside` for one that stays inside
(`header_inside_answers`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerSend IpEffect IpLayerPmtu IpLayerWire IpLayerHost

set_option autoImplicit false

namespace IpLayerTop

local notation "Answer" => fictionet_core.layer.Sending (fictionet_interface_packets.Frame U32)
  fictionet_interface_datagrams.SendRefusal

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {view : IpAdmissionView}

private theorem first4 (address : U32) : ∃ first, address >>> 24#i32 = ok first :=
  let ⟨first, shift, _⟩ := ok_of_spec (show address >>> 24#i32 ⦃ _ => True ⦄ by step as ⟨_⟩)
  ⟨first, shift⟩

private theorem first6 (address : U128) :
    (∃ first, address >>> 112#i32 = ok first) ∧ ∃ first, address >>> 120#i32 = ok first :=
  let ⟨two, shift2, _⟩ := ok_of_spec (show address >>> 112#i32 ⦃ _ => True ⦄ by step as ⟨_⟩)
  let ⟨one, shift1, _⟩ := ok_of_spec (show address >>> 120#i32 ⦃ _ => True ⦄ by step as ⟨_⟩)
  ⟨⟨two, shift2⟩, one, shift1⟩

private theorem header_to_answers (send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) {len : Usize} {most : U32}
    (hop : Option fictionet_core.addresses.Address) (short : len.val ≤ 40) (small : most.val ≤ 65535) :
    ∃ answer, header_to send len most hop = ok answer := by
  unfold header_to
  cases hop with
  | none => exact ⟨_, rfl⟩
  | some next =>
    dsimp only
    split
    · exact ⟨_, rfl⟩
    · obtain ⟨width, value⟩ := IpLayerQueue.length_u32_ok len (by scalar_tac)
      obtain ⟨total, sum, _⟩ := ok_of_spec (U32.add_spec (x := .cast .U32 len) (y := send.payload) (by scalar_tac))
      simp [width, sum]

private theorem inside4_answers {most : U32} (small : most.val ≤ 65535) (send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)
    (destination : U32) : ∃ answer, Inside4 send most destination answer := by
  obtain ⟨top, shift⟩ := first4 destination
  by_cases refused : top = 0#u32 ∨ top = 127#u32
  · exact ⟨_, .badDestination shift refused⟩
  · obtain ⟨answer, header⟩ := header_to_answers send (some send.destination) (len := v4.HEADER)
      (by rw [v4_HEADER_eq]; decide) small
    exact ⟨answer, .routed shift (fun zero => refused (.inl zero)) (fun loop => refused (.inr loop)) header⟩

private theorem address4_eq (hop : U32) : fictionet_core.addresses.Address.v4 hop = ok (.V4 (core.num.U32.to_be_bytes hop)) := by
  simp [fictionet_core.addresses.Address.v4, lift]

private theorem routed4_answers (reads : IpAdmissionReads mem host view) (source destination : U32) (tos : U8) :
    ∃ hop address, Host.next_hop4_for_at mem host source destination tos host.now = ok hop ∧ Address4 hop address := by
  have route := reads.next_hop4_run source destination tos host.now
  cases hop : view.nextHop4 host.now source destination tos <;> rw [hop] at route
  · exact ⟨_, _, route, .none⟩
  · exact ⟨_, _, route, .some (address4_eq _)⟩

private theorem header4_answers {table : Slice PathMtu4} (learned : Pmtu4View mem host table)
    (small : host.payload_max.1.val ≤ 65535) (send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) (destination : U32)
    (address : Option fictionet_core.addresses.Address) :
    ∃ answer, Host.header4 mem host send destination address = ok answer := by
  obtain ⟨most, limit, value⟩ := payload_max4_native mem host table learned destination
  obtain ⟨answer, header⟩ := header_to_answers send address (len := v4.HEADER) (most := most)
    (by rw [v4_HEADER_eq]; decide) (by rw [value]; split <;> omega)
  exact ⟨answer, by unfold Host.header4; rw [limit, bind_ok, header]⟩

private theorem route4_answers (reads : IpAdmissionReads mem host view) {table : Slice PathMtu4}
    (learned : Pmtu4View mem host table) (small : host.payload_max.1.val ≤ 65535)
    (send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) (top source destination : U32) :
    ∃ answer, Route4 mem host send top source destination answer := by
  obtain ⟨first, shift⟩ := first4 destination
  by_cases refused : first = 0#u32 ∨ first = 127#u32
  · exact ⟨_, .badDestination shift refused⟩
  obtain ⟨hop, address, found, made⟩ : ∃ hop address, Hop4 mem host top source destination send.tos hop ∧
      Address4 hop address := by
    by_cases fresh : top = 0#u32 ∨ cachedHop4 host.last4 destination = none
    · obtain ⟨hop, address, route, made⟩ := routed4_answers reads source destination send.tos
      exact ⟨hop, address, .lookup fresh route, made⟩
    · obtain ⟨assigned, known⟩ := not_or.mp fresh
      obtain ⟨hop, cache⟩ := Option.ne_none_iff_exists'.mp known
      exact ⟨_, _, .cached assigned cache, .some (address4_eq _)⟩
  obtain ⟨answer, header⟩ := header4_answers learned small send destination address
  exact ⟨answer, .routed shift (fun zero => refused (.inl zero)) (fun loop => refused (.inr loop)) found made header⟩

private theorem any_ip4_answers (reads : IpAdmissionReads mem host view) {table : Slice PathMtu4}
    (learned : Pmtu4View mem host table) (small : host.payload_max.1.val ≤ 65535)
    (send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) (source destination : U32) :
    ∃ answer, Host.header_any_ip4 mem host send source destination = ok answer := by
  simp only [header_any_ip4_effect]
  obtain ⟨first, shift⟩ := first4 destination
  by_cases refused : first = 0#u32 ∨ first = 127#u32
  · exact ⟨_, .refused shift refused⟩
  obtain ⟨zero, loop⟩ := not_or.mp refused
  have own := reads.broadcast4_run source
  cases is : bcast4 view.addresses4 source with
  | true => exact ⟨_, .broadcast shift zero loop (is ▸ own)⟩
  | false =>
    obtain ⟨hop, address, route, made⟩ := routed4_answers reads source destination send.tos
    obtain ⟨answer, header⟩ := header4_answers learned small send destination address
    exact ⟨answer, .routed shift zero loop route made header (is ▸ own)⟩

/-- A header is answered when each of its parts is. -/
private theorem header_run_answers (send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)
    {Held Ours : Std.Array U8 4#usize → Result Bool} {Route : U32 → U32 → U32 → Answer → Prop}
    {Hop6 : U128 → core.result.Result (Option fictionet_core.addresses.Address) Answer → Prop} {most6 : U32}
    (held : ∀ s, send.source = .V4 s → ∃ is, Held s = ok is) (ours : ∀ s, ∃ is, Ours s = ok is)
    (route : ∀ top source destination, ∃ answer, Route top source destination answer)
    (anyIp : ∀ s destination, Ours s = ok true →
      ∃ answer, Host.header_any_ip4 mem host send (core.num.U32.from_be_bytes s) destination = ok answer)
    (hop6 : ∀ d, send.destination = .V6 d → ∃ found, Hop6 (core.num.U128.from_be_bytes d) found)
    (small : most6.val ≤ 65535) : ∃ answer, HeaderForRun mem host send Held Ours Route Hop6 most6 answer := by
  cases aim : send.destination with
  | V4 d =>
    cases source : send.source with
    | V6 s => exact ⟨_, .mixed aim source⟩
    | V4 s =>
      by_cases ttl : ttl4 host send = 0#u8
      · exact ⟨_, .zeroTtl aim source ttl⟩
      obtain ⟨top, shift⟩ := first4 (core.num.U32.from_be_bytes s)
      obtain ⟨answer, routed⟩ := route top (core.num.U32.from_be_bytes s) (core.num.U32.from_be_bytes d)
      by_cases zero : top = 0#u32
      · cases asked : initializing4 send (core.num.U32.from_be_bytes s) (core.num.U32.from_be_bytes d) with
        | true => exact ⟨_, .unspecified aim source ttl shift zero (asked ▸ initialization4_eq ..) routed⟩
        | false => exact ⟨_, .unspecifiedRefused aim source ttl shift zero (asked ▸ initialization4_eq ..)⟩
      · obtain ⟨_ | _, holds⟩ := held s source
        · obtain ⟨_ | _, own⟩ := ours s
          · exact ⟨_, .unowned aim source ttl shift zero holds own⟩
          · obtain ⟨answer, header⟩ := anyIp s (core.num.U32.from_be_bytes d) own
            exact ⟨answer, .anyIp aim source ttl shift zero holds own header⟩
        · exact ⟨_, .held aim source ttl shift zero holds routed⟩
  | V6 d =>
    obtain ⟨hop | _, found⟩ := hop6 d aim
    · obtain ⟨answer, header⟩ := header_to_answers send hop (len := v6.HEADER) (by rw [v6_header_eq]; decide) small
      exact ⟨answer, .v6 aim found header⟩
    · exact ⟨_, .v6Refused aim found⟩

/-- An IPv6 send is answered when one is whose addresses may be sent from and to. -/
private theorem run6_answers {Pick : U128 → core.result.Result (Option fictionet_core.addresses.Address) Answer → Prop}
    (pick : ∀ source, ∃ answer, Pick source answer) (loopback : Bool)
    (send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) (destination : U128) :
    ∃ answer, Route6ForRun Pick loopback send destination answer := by
  cases source : send.source with
  | V4 s => exact ⟨_, .v4Source source⟩
  | V6 s =>
    by_cases extension : notCarried6 send
    · exact ⟨_, .extension source extension⟩
    obtain ⟨⟨high16, scope⟩, high8, top⟩ := first6 destination
    by_cases badDestination : destinationRefused6 loopback destination high16 high8
    · exact ⟨_, .badDestination source extension scope top badDestination⟩
    obtain ⟨_, first, sourceTop⟩ := first6 (core.num.U128.from_be_bytes s)
    by_cases badSource : sourceRefused6 (core.num.U128.from_be_bytes s) first
    · exact ⟨_, .badSource source extension scope top badDestination sourceTop badSource⟩
    exact (pick _).imp fun _ => .checked source extension scope top badDestination sourceTop badSource

private theorem initialization6_answers {send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {d : Std.Array U8 16#usize}
    (aim : send.destination = .V6 d) : ∃ is, initialization6 send (core.num.U128.from_be_bytes d) = ok is :=
  ⟨_, initialization6_eq send send d [] aim rfl rfl rfl⟩

private theorem hop6_answers (reads : IpAdmissionReads mem host view) {table : Slice Pmtu6}
    (learned : Pmtu6View mem host table) {send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {d : Std.Array U8 16#usize}
    (aim : send.destination = .V6 d) : ∃ found, Host.hop6_for mem host send (core.num.U128.from_be_bytes d) = ok found := by
  have route := reads.six.next_hop6_run (core.num.U128.from_be_bytes d) host.now
  obtain ⟨answer, found⟩ := run6_answers (Pick := (Pick6 mem host send · (core.num.U128.from_be_bytes d)))
    (fun source => by
      by_cases zero : source = 0#u128
      · obtain ⟨_ | _, asked⟩ := initialization6_answers aim
        · exact ⟨_, .unspecifiedRefused zero asked⟩
        · exact ⟨_, .unspecified zero asked route⟩
      cases cache : cachedHop6 host source (core.num.U128.from_be_bytes d) with
      | some hop => exact ⟨_, .cached zero cache (by simp [fictionet_core.addresses.Address.v6, lift]; rfl)⟩
      | none =>
        have held := reads.holds6_run source
        have taken := reads.takes6_run source
        cases holds : view.holds6 source <;> rw [holds] at held
        · cases takes : view.takes6 source <;> rw [takes] at taken
          · exact ⟨_, .lookup zero cache (.later held taken rfl)⟩
          · exact ⟨_, .lookup zero cache (.anyIp held taken route)⟩
        · exact ⟨_, .lookup zero cache (.held held route)⟩) host.config.loopback send (core.num.U128.from_be_bytes d)
  replace found := (route6_for_effect mem host send _ _).mpr found
  obtain ⟨most, limit, _⟩ := payload_max6_native mem host table learned (core.num.U128.from_be_bytes d)
  unfold Host.hop6_for
  simp only [found, bind_ok, finish_hop6_eq, limit]
  cases answer <;> exact ⟨_, rfl⟩

/-- `Host::header_for` answers on a host that can be read. -/
theorem header_out_answers (reads : IpAdmissionReads mem host view) {table4 : Slice PathMtu4} {table6 : Slice Pmtu6}
    (learned4 : Pmtu4View mem host table4) (learned6 : Pmtu6View mem host table6)
    (small4 : host.payload_max.1.val ≤ 65535) (small6 : host.payload_max.2.val ≤ 65535)
    (send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) : ∃ answer, Host.header_for mem host send = ok answer := by
  simp only [header_for_effect]
  exact header_run_answers send (fun _ _ => ⟨_, reads.holds4_run _⟩) (fun _ => ⟨_, reads.takes4_run _⟩)
    (route4_answers reads learned4 small4 send) (fun _ _ _ => any_ip4_answers reads learned4 small4 send _ _)
    (fun _ => hop6_answers reads learned6) small6

private theorem header_local_answers (reads : IpAdmissionReads mem host view) {most : U32} (small : most.val ≤ 65535)
    (send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) : ∃ answer, HeaderLocalRun mem host send most answer := by
  refine header_run_answers send (fun _ _ => ⟨_, reads.takes_local_run _⟩) (fun _ => ⟨_, rfl⟩)
    (fun _ _ => inside4_answers small send) (fun _ _ ours => by simp at ours) (fun d aim => ?_) small
  obtain ⟨checked, check⟩ := run6_answers (Pick := Check6 mem host send false (core.num.U128.from_be_bytes d))
    (fun source => by
      by_cases zero : source = 0#u128
      · obtain ⟨_ | _, asked⟩ := initialization6_answers aim
        · exact ⟨_, .unspecifiedRefused zero asked⟩
        · exact ⟨_, .unspecified zero asked⟩
      have held := reads.holds6_run source
      have taken := reads.takes6_run source
      cases holds : view.holds6 source <;> rw [holds] at held
      · cases takes : view.takes6 source <;> rw [takes] at taken
        · exact ⟨_, .sender zero nofun (.later held taken rfl)⟩
        · exact ⟨_, .sender zero nofun (.anyIp held taken)⟩
      · exact ⟨_, .sender zero nofun (.held held)⟩) host.config.loopback send (core.num.U128.from_be_bytes d)
  replace check := (check_send6_effect mem host send _ false _).mpr check
  have own := reads.takes_local_run send.source
  cases checked with
  | Err answer => exact ⟨_, .refused check⟩
  | Ok hop =>
    cases is : view.takesLocal send.source <;> rw [is] at own
    · exact ⟨_, .foreign check own⟩
    · exact ⟨_, .passed check own⟩

/-- `Ip::header_inside` answers on a host that can be read. -/
theorem header_inside_answers {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (reads : IpAdmissionReads mem s.host view)
    {table4 : Slice PathMtu4} {table6 : Slice Pmtu6} (learned4 : Pmtu4View mem s.host table4)
    (learned6 : Pmtu6View mem s.host table6) (send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) :
    ∃ answer, Ip.header_inside mem s send = ok answer := by
  simp only [header_inside_effect]
  suffices ∃ most, InsideMost mem s send.tos send.destination most ∧ most.val ≤ 65535 by
    obtain ⟨most, inside, small⟩ := this
    exact (header_local_answers reads small send).imp fun _ run => ⟨most, inside, run⟩
  cases send.destination with
  | V4 d =>
    obtain ⟨_, sizes, most, _⟩ := max_sizes4_native mem s s.host.now (0#u32, core.num.U32.from_be_bytes d, send.tos) _ learned4
    exact ⟨_, .v4 sizes, by omega⟩
  | V6 d =>
    obtain ⟨_, sizes, most, _⟩ := max_sizes6_native mem s _ learned6 (core.num.U128.from_be_bytes d)
    exact ⟨_, .v6 sizes, by omega⟩

end IpLayerTop
