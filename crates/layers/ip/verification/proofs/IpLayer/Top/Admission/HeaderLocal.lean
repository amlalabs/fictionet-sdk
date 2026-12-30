import IpLayer.Effect.Host.HeaderFor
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

/-! # The header of a packet that stays inside always gets an answer

`header_local_answers`: on a host whose addresses, routes and learned path sizes can be read, `Host::header_local`
answers every request. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerSend IpEffect IpLayerPmtu IpLayerWire

set_option autoImplicit false

namespace IpLayerTop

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

private theorem header_to_answers (send : fictionet_interface_datagrams.IpSend U32 Unit) {len : Usize} {most : U32}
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

private theorem header4_answers {table : Slice PathMtu4} (learned : Pmtu4View mem host table)
    (small : host.payload_max.1.val ≤ 65535) (send : fictionet_interface_datagrams.IpSend U32 Unit) (destination : U32)
    (hop : Option fictionet_core.addresses.Address) :
    ∃ answer, Host.header4 mem host send destination hop = ok answer := by
  obtain ⟨most, limit, value⟩ := payload_max4_native mem host table learned destination
  unfold Host.header4
  rw [limit, bind_ok]
  exact header_to_answers send hop (by rw [v4_HEADER_eq]; decide) (by split at value <;> omega)

private theorem inside4_answers {table : Slice PathMtu4} (learned : Pmtu4View mem host table)
    (small : host.payload_max.1.val ≤ 65535) (send : fictionet_interface_datagrams.IpSend U32 Unit)
    (destination : U32) : ∃ answer, Inside4 mem host send destination answer := by
  obtain ⟨top, shift⟩ := first4 destination
  by_cases refused : top = 0#u32 ∨ top = 127#u32
  · exact ⟨_, .badDestination shift refused⟩
  · obtain ⟨answer, header⟩ := header4_answers learned small send destination (some send.destination)
    exact ⟨answer, .routed shift (fun zero => refused (.inl zero)) (fun loop => refused (.inr loop)) header⟩

/-- `Host::header_local` answers on a host that can be read. -/
theorem header_local_answers (reads : IpAdmissionReads mem host view) {table4 : Slice PathMtu4}
    {table6 : Slice Pmtu6} (learned4 : Pmtu4View mem host table4) (learned6 : Pmtu6View mem host table6)
    (small4 : host.payload_max.1.val ≤ 65535) (small6 : host.payload_max.2.val ≤ 65535)
    (send : fictionet_interface_datagrams.IpSend U32 Unit) :
    ∃ answer, Host.header_local mem host send = ok answer := by
  simp only [header_local_effect]
  cases aim : send.destination with
  | V4 d =>
    cases source : send.source with
    | V6 s => exact ⟨_, .mixed aim source⟩
    | V4 s =>
      by_cases ttl : ttl4 host send = 0#u8
      · exact ⟨_, .zeroTtl aim source ttl⟩
      obtain ⟨top, shift⟩ := first4 (core.num.U32.from_be_bytes s)
      obtain ⟨answer, inside⟩ := inside4_answers learned4 small4 send (core.num.U32.from_be_bytes d)
      by_cases zero : top = 0#u32
      · cases asked : initializing4 send (core.num.U32.from_be_bytes s) (core.num.U32.from_be_bytes d) with
        | true => exact ⟨_, .unspecified aim source ttl shift zero (asked ▸ initialization4_eq ..) inside⟩
        | false => exact ⟨_, .unspecifiedRefused aim source ttl shift zero (asked ▸ initialization4_eq ..)⟩
      · cases own : view.takesLocal send.source with
        | true => exact ⟨_, .held aim source ttl shift zero (own ▸ reads.takes_local_run _) inside⟩
        | false => exact ⟨_, .unowned aim source ttl shift zero (own ▸ reads.takes_local_run _) rfl⟩
  | V6 d =>
    obtain ⟨checked, check⟩ : ∃ checked, Host.check_send6 mem host send (core.num.U128.from_be_bytes d) false =
        ok checked := by
      simp only [check_send6_effect]
      cases source : send.source with
      | V4 s => exact ⟨_, .v4Source source⟩
      | V6 s =>
        by_cases extension : extensionProtocol6 send.protocol
        · exact ⟨_, .extension source extension⟩
        obtain ⟨⟨high16, scope⟩, high8, top⟩ := first6 (core.num.U128.from_be_bytes d)
        by_cases badDestination : destinationRefused6 host.config.loopback (core.num.U128.from_be_bytes d) high16 high8
        · exact ⟨_, .badDestination source extension scope top badDestination⟩
        obtain ⟨_, first, sourceTop⟩ := first6 (core.num.U128.from_be_bytes s)
        by_cases badSource : sourceRefused6 (core.num.U128.from_be_bytes s) first
        · exact ⟨_, .badSource source extension scope top badDestination sourceTop badSource⟩
        suffices ∃ answer, Check6 mem host send false (core.num.U128.from_be_bytes d) (core.num.U128.from_be_bytes s)
            answer from this.imp fun _ pick =>
          .checked source extension scope top badDestination sourceTop badSource pick
        by_cases zero : core.num.U128.from_be_bytes s = 0#u128
        · have asked := initialization6_eq send send d [] aim rfl rfl rfl
          cases initial : FictionetSpec.Ip.Host.Initialization6Send (sendOf send []) with
          | true => exact ⟨_, .unspecified zero (initial ▸ asked)⟩
          | false => exact ⟨_, .unspecifiedRefused zero (initial ▸ asked)⟩
        · cases held : view.holds6 (core.num.U128.from_be_bytes s) with
          | true => exact ⟨_, .sender zero nofun (.held (held ▸ reads.holds6_run _))⟩
          | false =>
            cases taken : view.takes6 (core.num.U128.from_be_bytes s) with
            | true => exact ⟨_, .sender zero nofun (.anyIp (held ▸ reads.holds6_run _) (taken ▸ reads.takes6_run _))⟩
            | false =>
              exact ⟨_, .sender zero nofun (.later (held ▸ reads.holds6_run _) (taken ▸ reads.takes6_run _) rfl)⟩
    cases checked with
    | Err answer => exact ⟨_, .v6Refused aim (.refused check)⟩
    | Ok hop =>
      have own := reads.takes_local_run send.source
      cases is : view.takesLocal send.source with
      | false => exact ⟨_, .v6Refused aim (.foreign check (is ▸ own))⟩
      | true =>
        rw [is] at own
        obtain ⟨most, limit, _⟩ := payload_max6_native mem host table6 learned6 (core.num.U128.from_be_bytes d)
        have fits := finish_hop6_eq mem host send (core.num.U128.from_be_bytes d) (some send.destination)
        rw [limit, bind_ok] at fits
        split at fits
        · exact ⟨_, .v6Refused aim (.passed check own fits)⟩
        · obtain ⟨answer, header⟩ := header_to_answers send (some send.destination) (len := v6.HEADER)
            (by rw [v6_header_eq]; decide) small6
          exact ⟨_, .v6 aim (.passed check own fits) header⟩

end IpLayerTop
