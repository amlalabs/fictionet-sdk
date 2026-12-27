module

public import FictionetProtoUdp.Groups.datagram_refuses_no_checksum
public import ProtoUdp.Effect.IsZeroChecksumError
public import ProtoUdp.Effect.Reject
public import ProtoUdp.Effect.DatagramRead
public import ProtoUdp.Effect.ZeroChecksumPermitted
public import ProtoUdp.Effect.ZeroChecksumAddressesValid
public import ProtoUdp.Effect.RefusesNoChecksum
public import ProtoUdp.Effect.Verify
import Library
import PzProofs
public import FictionetProtoUdp.Groups.datagram_receive
import all FictionetProtoUdp.Groups.datagram_receive
import all FictionetPz.Groups.byteorder_U16_get

/-! # `datagram::receive`, the one place proofs read it

`receive` evaluates `is_zero_checksum_error`, rejects invalid source addresses,
parses the datagram with `read`, and checks either the zero-checksum policy
(`zero_checksum_permitted`, `zero_checksum_addresses_valid`,
`refuses_no_checksum`) or the checksum (`verify`).

`receive_effect` states every outcome as `ReceiveRun`. This is the only file
that unfolds `datagram.receive`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_udp

set_option autoImplicit false

namespace ProtoUdpEffect

/-- The `ReceiveError` corresponding to a `datagram.read` refusal. -/
def receiveRefusalError : datagram.Refusal → datagram.ReceiveError
  | .Short => .TruncatedHeader
  | .Length => .LengthBelowMinimum
  | .Exceeds => .LengthExceedsPayload

/-- The accepted outcome built from a parsed datagram and receive context. -/
def receiveAccepted (d : datagram.Datagram) (context : datagram.ReceiveContext)
    (checksummed : Bool) : datagram.ReceiveOutcome :=
  let dst_port := core.num.U16.from_be_bytes d.header.destination
  let src_port := core.num.U16.from_be_bytes d.header.source
  let reply_port := if src_port = 0#u16 then none else some src_port
  datagram.ReceiveOutcome.Accept
    (datagram.Received.mk reply_port dst_port d.data context.addresses checksummed
      context.specific_destination)

/-- Handling a parsed datagram `d` in `receive` after checking its header fields. -/
inductive ReceiveDatagramRun {T : Type} (inst : datagram.ReceiveTunnels T)
    (d : datagram.Datagram) (context : datagram.ReceiveContext) (tunnels : T)
    (zero_log : Bool) : datagram.ReceiveOutcome → Prop
  | zero_not_permitted
      (csum_zero : core.num.U16.from_be_bytes d.header.checksum = 0#u16)
      (perm_run : ZeroChecksumPermittedRun inst context.addresses
        (core.num.U16.from_be_bytes d.header.destination) tunnels false) :
      ReceiveDatagramRun inst d context tunnels zero_log
        (rejectValue .ZeroChecksumIpv6 zero_log)
  | zero_bad_addrs
      (csum_zero : core.num.U16.from_be_bytes d.header.checksum = 0#u16)
      (perm_run : ZeroChecksumPermittedRun inst context.addresses
        (core.num.U16.from_be_bytes d.header.destination) tunnels true)
      (addrs_run : ZeroChecksumAddressesValidRun inst context.addresses
        (core.num.U16.from_be_bytes d.header.destination) tunnels false) :
      ReceiveDatagramRun inst d context tunnels zero_log
        (rejectValue .ZeroChecksumAddresses zero_log)
  | zero_refused
      (csum_zero : core.num.U16.from_be_bytes d.header.checksum = 0#u16)
      (perm_run : ZeroChecksumPermittedRun inst context.addresses
        (core.num.U16.from_be_bytes d.header.destination) tunnels true)
      (addrs_run : ZeroChecksumAddressesValidRun inst context.addresses
        (core.num.U16.from_be_bytes d.header.destination) tunnels true)
      (refuses : refusesNoChecksumValue context = true) :
      ReceiveDatagramRun inst d context tunnels zero_log
        (rejectValue .NoChecksumRefused zero_log)
  | zero_accepted
      (csum_zero : core.num.U16.from_be_bytes d.header.checksum = 0#u16)
      (perm_run : ZeroChecksumPermittedRun inst context.addresses
        (core.num.U16.from_be_bytes d.header.destination) tunnels true)
      (addrs_run : ZeroChecksumAddressesValidRun inst context.addresses
        (core.num.U16.from_be_bytes d.header.destination) tunnels true)
      (accepts : refusesNoChecksumValue context = false) :
      ReceiveDatagramRun inst d context tunnels zero_log
        (receiveAccepted d context false)
  | verify_ok
      (csum_nonzero : core.num.U16.from_be_bytes d.header.checksum ≠ 0#u16)
      (verify_run : VerifyRun context.addresses d.octets true) :
      ReceiveDatagramRun inst d context tunnels zero_log
        (receiveAccepted d context true)
  | verify_fail
      (csum_nonzero : core.num.U16.from_be_bytes d.header.checksum ≠ 0#u16)
      (verify_run : VerifyRun context.addresses d.octets false) :
      ReceiveDatagramRun inst d context tunnels zero_log
        (rejectValue .ChecksumMismatch zero_log)

/-- What a run of `datagram::receive` answers. -/
inductive ReceiveRun {T : Type} (inst : datagram.ReceiveTunnels T) (bytes : Slice U8)
    (context : datagram.ReceiveContext) (tunnels : T) :
    datagram.ReceiveOutcome → Prop
  | invalid_source {zero_log : Bool}
      (zero_err_run : IsZeroChecksumErrorRun inst bytes context.addresses tunnels zero_log)
      (is_invalid : context.source = .Invalid) :
      ReceiveRun inst bytes context tunnels (rejectValue .InvalidSource zero_log)
  | read_refused {zero_log : Bool} {ref : datagram.Refusal}
      (zero_err_run : IsZeroChecksumErrorRun inst bytes context.addresses tunnels zero_log)
      (is_valid : context.source = .Valid)
      (read_run : DatagramReadRun bytes (.Err ref)) :
      ReceiveRun inst bytes context tunnels
        (rejectValue (receiveRefusalError ref) zero_log)
  | read_ok {zero_log : Bool} {d : datagram.Datagram} {out : datagram.ReceiveOutcome}
      (zero_err_run : IsZeroChecksumErrorRun inst bytes context.addresses tunnels zero_log)
      (is_valid : context.source = .Valid)
      (read_run : DatagramReadRun bytes (.Ok d))
      (datagram_run : ReceiveDatagramRun inst d context tunnels zero_log out) :
      ReceiveRun inst bytes context tunnels out

private theorem reply_port_ok (src_port : Std.U16) :
    (if src_port = 0#u16 then ok none else ok (some src_port)) =
    ok (if src_port = 0#u16 then none else some src_port) := by
  split <;> rfl

theorem receive_to_run {T : Type} {inst : datagram.ReceiveTunnels T} {bytes : Slice U8}
    {context : datagram.ReceiveContext} {tunnels : T} {out : datagram.ReceiveOutcome}
    (h : datagram.receive inst bytes context tunnels = ok out) :
    ReceiveRun inst bytes context tunnels out := by
  unfold datagram.receive at h
  obtain ⟨zero_log, hz, h1⟩ := Library.bind_ok_inv h
  have hrz := is_zero_checksum_error_to_run hz
  cases hsrc : context.source with
  | Invalid =>
    rw [hsrc] at h1
    simp only [bind_ok, ↓reduceIte, reject_eq, Result.ok.injEq] at h1
    subst h1
    exact .invalid_source hrz hsrc
  | Valid =>
    rw [hsrc] at h1
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at h1
    obtain ⟨r, hr, h2⟩ := Library.bind_ok_inv h1
    have hrr := datagram_read_to_run hr
    cases r with
    | Err ref =>
      cases ref with
      | Short =>
        dsimp only at h2
        rw [reject_eq, Result.ok.injEq] at h2
        subst h2
        exact .read_refused hrz hsrc hrr
      | Length =>
        dsimp only at h2
        rw [reject_eq, Result.ok.injEq] at h2
        subst h2
        exact .read_refused hrz hsrc hrr
      | Exceeds =>
        dsimp only at h2
        rw [reject_eq, Result.ok.injEq] at h2
        subst h2
        exact .read_refused hrz hsrc hrr
    | Ok d =>
      simp only [Pz.u16_get, bind_ok, reply_port_ok] at h2
      by_cases hcz : core.num.U16.from_be_bytes d.header.checksum = 0#u16
      · simp only [hcz, ↓reduceIte] at h2
        obtain ⟨b1, hb1, h3⟩ := Library.bind_ok_inv h2
        have hrp := zero_checksum_permitted_to_run hb1
        cases b1 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, reject_eq, Result.ok.injEq] at h3
          subst h3
          exact .read_ok hrz hsrc hrr (.zero_not_permitted hcz hrp)
        | true =>
          simp only [↓reduceIte] at h3
          obtain ⟨b2, hb2, h4⟩ := Library.bind_ok_inv h3
          have hra := zero_checksum_addresses_valid_to_run hb2
          cases b2 with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, reject_eq, Result.ok.injEq] at h4
            subst h4
            exact .read_ok hrz hsrc hrr (.zero_bad_addrs hcz hrp hra)
          | true =>
            simp only [↓reduceIte, refuses_no_checksum_eq, bind_ok] at h4
            cases href : refusesNoChecksumValue context with
            | true =>
              simp only [href, ↓reduceIte, reject_eq, Result.ok.injEq] at h4
              subst h4
              exact .read_ok hrz hsrc hrr (.zero_refused hcz hrp hra href)
            | false =>
              simp only [href, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h4
              subst h4
              exact .read_ok hrz hsrc hrr (.zero_accepted hcz hrp hra href)
      · simp only [hcz, ↓reduceIte] at h2
        obtain ⟨b1, hb1, h3⟩ := Library.bind_ok_inv h2
        have hrv := verify_to_run hb1
        cases b1 with
        | true =>
          simp only [↓reduceIte, Result.ok.injEq] at h3
          subst h3
          exact .read_ok hrz hsrc hrr (.verify_ok hcz hrv)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, reject_eq, Result.ok.injEq] at h3
          subst h3
          exact .read_ok hrz hsrc hrr (.verify_fail hcz hrv)

private theorem receive_datagram_eval {T : Type} {inst : datagram.ReceiveTunnels T}
    {d : datagram.Datagram} {context : datagram.ReceiveContext} {tunnels : T}
    {zero_log : Bool} {out : datagram.ReceiveOutcome}
    (h : ReceiveDatagramRun inst d context tunnels zero_log out) :
    (do
      let checksum_field ← fictionet_pz.byteorder.U16.get d.header.checksum
      let dst_port ← fictionet_pz.byteorder.U16.get d.header.destination
      let src_port ← fictionet_pz.byteorder.U16.get d.header.source
      let reply_port ← if src_port = 0#u16 then ok none else ok (some src_port)
      if checksum_field = 0#u16 then
        let b1 ← datagram.zero_checksum_permitted inst context.addresses dst_port tunnels
        if b1 then
          let b2 ← datagram.zero_checksum_addresses_valid inst context.addresses dst_port tunnels
          if b2 then
            let b3 ← datagram.refuses_no_checksum context
            if b3 then datagram.reject datagram.ReceiveError.NoChecksumRefused zero_log
            else ok (datagram.ReceiveOutcome.Accept
              (datagram.Received.mk reply_port dst_port d.data context.addresses false
                context.specific_destination))
          else datagram.reject datagram.ReceiveError.ZeroChecksumAddresses zero_log
        else datagram.reject datagram.ReceiveError.ZeroChecksumIpv6 zero_log
      else
        let b1 ← datagram.verify context.addresses d.octets
        if b1 then ok (datagram.ReceiveOutcome.Accept
          (datagram.Received.mk reply_port dst_port d.data context.addresses true
            context.specific_destination))
        else datagram.reject datagram.ReceiveError.ChecksumMismatch zero_log) = ok out := by
  simp only [Pz.u16_get, bind_ok, reply_port_ok]
  match h with
  | .zero_not_permitted (csum_zero := hcz) (perm_run := hrp) =>
    simp only [hcz, ↓reduceIte]
    rw [zero_checksum_permitted_of_run hrp, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte, reject_eq]
  | .zero_bad_addrs (csum_zero := hcz) (perm_run := hrp) (addrs_run := hra) =>
    simp only [hcz, ↓reduceIte]
    rw [zero_checksum_permitted_of_run hrp, bind_ok]
    simp only [↓reduceIte]
    rw [zero_checksum_addresses_valid_of_run hra, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte, reject_eq]
  | .zero_refused (csum_zero := hcz) (perm_run := hrp) (addrs_run := hra) (refuses := href) =>
    simp only [hcz, ↓reduceIte]
    rw [zero_checksum_permitted_of_run hrp, bind_ok]
    simp only [↓reduceIte]
    rw [zero_checksum_addresses_valid_of_run hra, bind_ok]
    simp only [↓reduceIte, refuses_no_checksum_eq, bind_ok, href, reject_eq]
  | .zero_accepted (csum_zero := hcz) (perm_run := hrp) (addrs_run := hra) (accepts := href) =>
    simp only [hcz, ↓reduceIte]
    rw [zero_checksum_permitted_of_run hrp, bind_ok]
    simp only [↓reduceIte]
    rw [zero_checksum_addresses_valid_of_run hra, bind_ok]
    simp only [↓reduceIte, refuses_no_checksum_eq, bind_ok, href, Bool.false_eq_true]
    rfl
  | .verify_ok (csum_nonzero := hcnz) (verify_run := hrv) =>
    simp only [hcnz, ↓reduceIte]
    rw [verify_of_run hrv, bind_ok]
    simp only [↓reduceIte]
    rfl
  | .verify_fail (csum_nonzero := hcnz) (verify_run := hrv) =>
    simp only [hcnz, ↓reduceIte]
    rw [verify_of_run hrv, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte, reject_eq]

theorem receive_of_run {T : Type} {inst : datagram.ReceiveTunnels T} {bytes : Slice U8}
    {context : datagram.ReceiveContext} {tunnels : T} {out : datagram.ReceiveOutcome} (run : ReceiveRun inst bytes context tunnels out) :
    datagram.receive inst bytes context tunnels = ok out := by
  unfold datagram.receive
  match run with
  | .invalid_source (zero_err_run := hrz) (is_invalid := hsrc) =>
    rw [is_zero_checksum_error_of_run hrz, bind_ok, hsrc]
    simp only [bind_ok, ↓reduceIte, reject_eq]
  | .read_refused (ref := ref) (zero_err_run := hrz) (is_valid := hsrc) (read_run := hrr) =>
    rw [is_zero_checksum_error_of_run hrz, bind_ok, hsrc]
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
    rw [datagram_read_of_run hrr, bind_ok]
    dsimp only
    cases ref <;> exact reject_eq _ _
  | .read_ok (zero_err_run := hrz) (is_valid := hsrc) (read_run := hrr) (datagram_run := hrd) =>
    rw [is_zero_checksum_error_of_run hrz, bind_ok, hsrc]
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
    rw [datagram_read_of_run hrr, bind_ok]
    exact receive_datagram_eval hrd

/-- `datagram::receive` returns `out` if and only if a `ReceiveRun` yields `out`. -/
theorem receive_effect {T : Type} (inst : datagram.ReceiveTunnels T) (bytes : Slice U8)
    (context : datagram.ReceiveContext) (tunnels : T) (out : datagram.ReceiveOutcome) :
    datagram.receive inst bytes context tunnels = ok out ↔
      ReceiveRun inst bytes context tunnels out :=
  ⟨receive_to_run, receive_of_run⟩

end ProtoUdpEffect
