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

/-! # `datagram::receive`, the one place proofs read it

`receive` evaluates `is_zero_checksum_error`, rejects invalid source addresses,
parses the datagram with `read`, and checks either the zero-checksum policy
(`zero_checksum_permitted`, `zero_checksum_addresses_valid`,
`refuses_no_checksum`) or the checksum (`verify`).

`receive_effect` states every outcome as `ReceiveRun`, carrying the step count
of the call plus the helpers run on that branch. This is the only file that
unfolds `datagram.receive`. -/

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
    (zero_log : Bool) : datagram.ReceiveOutcome → Nat → Prop
  | zero_not_permitted {wp : Nat}
      (csum_zero : core.num.U16.from_be_bytes d.header.checksum = 0#u16)
      (perm_run : ZeroChecksumPermittedRun inst context.addresses
        (core.num.U16.from_be_bytes d.header.destination) tunnels false wp) :
      ReceiveDatagramRun inst d context tunnels zero_log
        (rejectValue .ZeroChecksumIpv6 zero_log) (wp + 1)
  | zero_bad_addrs {wp wa : Nat}
      (csum_zero : core.num.U16.from_be_bytes d.header.checksum = 0#u16)
      (perm_run : ZeroChecksumPermittedRun inst context.addresses
        (core.num.U16.from_be_bytes d.header.destination) tunnels true wp)
      (addrs_run : ZeroChecksumAddressesValidRun inst context.addresses
        (core.num.U16.from_be_bytes d.header.destination) tunnels false wa) :
      ReceiveDatagramRun inst d context tunnels zero_log
        (rejectValue .ZeroChecksumAddresses zero_log) (wp + wa + 1)
  | zero_refused {wp wa : Nat}
      (csum_zero : core.num.U16.from_be_bytes d.header.checksum = 0#u16)
      (perm_run : ZeroChecksumPermittedRun inst context.addresses
        (core.num.U16.from_be_bytes d.header.destination) tunnels true wp)
      (addrs_run : ZeroChecksumAddressesValidRun inst context.addresses
        (core.num.U16.from_be_bytes d.header.destination) tunnels true wa)
      (refuses : refusesNoChecksumValue context = true) :
      ReceiveDatagramRun inst d context tunnels zero_log
        (rejectValue .NoChecksumRefused zero_log) (wp + wa + 1 + 1)
  | zero_accepted {wp wa : Nat}
      (csum_zero : core.num.U16.from_be_bytes d.header.checksum = 0#u16)
      (perm_run : ZeroChecksumPermittedRun inst context.addresses
        (core.num.U16.from_be_bytes d.header.destination) tunnels true wp)
      (addrs_run : ZeroChecksumAddressesValidRun inst context.addresses
        (core.num.U16.from_be_bytes d.header.destination) tunnels true wa)
      (accepts : refusesNoChecksumValue context = false) :
      ReceiveDatagramRun inst d context tunnels zero_log
        (receiveAccepted d context false) (wp + wa + 1)
  | verify_ok {wv : Nat}
      (csum_nonzero : core.num.U16.from_be_bytes d.header.checksum ≠ 0#u16)
      (verify_run : VerifyRun context.addresses d.octets true wv) :
      ReceiveDatagramRun inst d context tunnels zero_log
        (receiveAccepted d context true) wv
  | verify_fail {wv : Nat}
      (csum_nonzero : core.num.U16.from_be_bytes d.header.checksum ≠ 0#u16)
      (verify_run : VerifyRun context.addresses d.octets false wv) :
      ReceiveDatagramRun inst d context tunnels zero_log
        (rejectValue .ChecksumMismatch zero_log) (wv + 1)

/-- What a run of `datagram::receive` answers and the steps it takes. -/
inductive ReceiveRun {T : Type} (inst : datagram.ReceiveTunnels T) (bytes : Slice U8)
    (context : datagram.ReceiveContext) (tunnels : T) :
    datagram.ReceiveOutcome → Nat → Prop
  | invalid_source {zero_log : Bool} {wz : Nat}
      (zero_err_run : IsZeroChecksumErrorRun inst bytes context.addresses tunnels zero_log wz)
      (is_invalid : context.source = .Invalid) :
      ReceiveRun inst bytes context tunnels (rejectValue .InvalidSource zero_log) (1 + wz + 1)
  | read_refused {zero_log : Bool} {ref : datagram.Refusal} {wz wr : Nat}
      (zero_err_run : IsZeroChecksumErrorRun inst bytes context.addresses tunnels zero_log wz)
      (is_valid : context.source = .Valid)
      (read_run : DatagramReadRun bytes (.Err ref) wr) :
      ReceiveRun inst bytes context tunnels
        (rejectValue (receiveRefusalError ref) zero_log) (1 + wz + wr + 1)
  | read_ok {zero_log : Bool} {d : datagram.Datagram} {out : datagram.ReceiveOutcome}
      {wz wr wd : Nat}
      (zero_err_run : IsZeroChecksumErrorRun inst bytes context.addresses tunnels zero_log wz)
      (is_valid : context.source = .Valid)
      (read_run : DatagramReadRun bytes (.Ok d) wr)
      (datagram_run : ReceiveDatagramRun inst d context tunnels zero_log out wd) :
      ReceiveRun inst bytes context tunnels out (1 + wz + wr + 3 + wd)

private theorem receive_datagram_det {T : Type} {inst : datagram.ReceiveTunnels T}
    {d : datagram.Datagram} {context : datagram.ReceiveContext} {tunnels : T}
    {zero_log : Bool} {o1 o2 : datagram.ReceiveOutcome} {s1 s2 : Nat}
    (r1 : ReceiveDatagramRun inst d context tunnels zero_log o1 s1)
    (r2 : ReceiveDatagramRun inst d context tunnels zero_log o2 s2) :
    o1 = o2 ∧ s1 = s2 := by
  match r1, r2 with
  | .zero_not_permitted (perm_run := hp1) .., .zero_not_permitted (perm_run := hp2) .. =>
    obtain ⟨_, rfl⟩ := ZeroChecksumPermittedRun.det hp1 hp2
    exact ⟨rfl, rfl⟩
  | .zero_not_permitted (perm_run := hp1) .., .zero_bad_addrs (perm_run := hp2) .. =>
    exact absurd (ZeroChecksumPermittedRun.det hp1 hp2).1 (by decide)
  | .zero_not_permitted (perm_run := hp1) .., .zero_refused (perm_run := hp2) .. =>
    exact absurd (ZeroChecksumPermittedRun.det hp1 hp2).1 (by decide)
  | .zero_not_permitted (perm_run := hp1) .., .zero_accepted (perm_run := hp2) .. =>
    exact absurd (ZeroChecksumPermittedRun.det hp1 hp2).1 (by decide)
  | .zero_not_permitted (csum_zero := hz1) .., .verify_ok (csum_nonzero := hnz2) .. =>
    exact absurd hz1 hnz2
  | .zero_not_permitted (csum_zero := hz1) .., .verify_fail (csum_nonzero := hnz2) .. =>
    exact absurd hz1 hnz2
  | .zero_bad_addrs (perm_run := hp1) .., .zero_not_permitted (perm_run := hp2) .. =>
    exact absurd (ZeroChecksumPermittedRun.det hp1 hp2).1 (by decide)
  | .zero_bad_addrs (perm_run := hp1) (addrs_run := ha1) ..,
    .zero_bad_addrs (perm_run := hp2) (addrs_run := ha2) .. =>
    obtain ⟨_, rfl⟩ := ZeroChecksumPermittedRun.det hp1 hp2
    obtain ⟨_, rfl⟩ := ZeroChecksumAddressesValidRun.det ha1 ha2
    exact ⟨rfl, rfl⟩
  | .zero_bad_addrs (addrs_run := ha1) .., .zero_refused (addrs_run := ha2) .. =>
    exact absurd (ZeroChecksumAddressesValidRun.det ha1 ha2).1 (by decide)
  | .zero_bad_addrs (addrs_run := ha1) .., .zero_accepted (addrs_run := ha2) .. =>
    exact absurd (ZeroChecksumAddressesValidRun.det ha1 ha2).1 (by decide)
  | .zero_bad_addrs (csum_zero := hz1) .., .verify_ok (csum_nonzero := hnz2) .. =>
    exact absurd hz1 hnz2
  | .zero_bad_addrs (csum_zero := hz1) .., .verify_fail (csum_nonzero := hnz2) .. =>
    exact absurd hz1 hnz2
  | .zero_refused (perm_run := hp1) .., .zero_not_permitted (perm_run := hp2) .. =>
    exact absurd (ZeroChecksumPermittedRun.det hp1 hp2).1 (by decide)
  | .zero_refused (addrs_run := ha1) .., .zero_bad_addrs (addrs_run := ha2) .. =>
    exact absurd (ZeroChecksumAddressesValidRun.det ha1 ha2).1 (by decide)
  | .zero_refused (perm_run := hp1) (addrs_run := ha1) ..,
    .zero_refused (perm_run := hp2) (addrs_run := ha2) .. =>
    obtain ⟨_, rfl⟩ := ZeroChecksumPermittedRun.det hp1 hp2
    obtain ⟨_, rfl⟩ := ZeroChecksumAddressesValidRun.det ha1 ha2
    exact ⟨rfl, rfl⟩
  | .zero_refused (refuses := hr1) .., .zero_accepted (accepts := ha2) .. =>
    rw [hr1] at ha2; exact absurd ha2 (by decide)
  | .zero_refused (csum_zero := hz1) .., .verify_ok (csum_nonzero := hnz2) .. =>
    exact absurd hz1 hnz2
  | .zero_refused (csum_zero := hz1) .., .verify_fail (csum_nonzero := hnz2) .. =>
    exact absurd hz1 hnz2
  | .zero_accepted (perm_run := hp1) .., .zero_not_permitted (perm_run := hp2) .. =>
    exact absurd (ZeroChecksumPermittedRun.det hp1 hp2).1 (by decide)
  | .zero_accepted (addrs_run := ha1) .., .zero_bad_addrs (addrs_run := ha2) .. =>
    exact absurd (ZeroChecksumAddressesValidRun.det ha1 ha2).1 (by decide)
  | .zero_accepted (accepts := ha1) .., .zero_refused (refuses := hr2) .. =>
    rw [ha1] at hr2; exact absurd hr2 (by decide)
  | .zero_accepted (perm_run := hp1) (addrs_run := ha1) ..,
    .zero_accepted (perm_run := hp2) (addrs_run := ha2) .. =>
    obtain ⟨_, rfl⟩ := ZeroChecksumPermittedRun.det hp1 hp2
    obtain ⟨_, rfl⟩ := ZeroChecksumAddressesValidRun.det ha1 ha2
    exact ⟨rfl, rfl⟩
  | .zero_accepted (csum_zero := hz1) .., .verify_ok (csum_nonzero := hnz2) .. =>
    exact absurd hz1 hnz2
  | .zero_accepted (csum_zero := hz1) .., .verify_fail (csum_nonzero := hnz2) .. =>
    exact absurd hz1 hnz2
  | .verify_ok (csum_nonzero := hnz1) .., .zero_not_permitted (csum_zero := hz2) .. =>
    exact absurd hz2 hnz1
  | .verify_ok (csum_nonzero := hnz1) .., .zero_bad_addrs (csum_zero := hz2) .. =>
    exact absurd hz2 hnz1
  | .verify_ok (csum_nonzero := hnz1) .., .zero_refused (csum_zero := hz2) .. =>
    exact absurd hz2 hnz1
  | .verify_ok (csum_nonzero := hnz1) .., .zero_accepted (csum_zero := hz2) .. =>
    exact absurd hz2 hnz1
  | .verify_ok (verify_run := hv1) .., .verify_ok (verify_run := hv2) .. =>
    obtain ⟨_, rfl⟩ := VerifyRun.det hv1 hv2
    exact ⟨rfl, rfl⟩
  | .verify_ok (verify_run := hv1) .., .verify_fail (verify_run := hv2) .. =>
    exact absurd (VerifyRun.det hv1 hv2).1 (by decide)
  | .verify_fail (csum_nonzero := hnz1) .., .zero_not_permitted (csum_zero := hz2) .. =>
    exact absurd hz2 hnz1
  | .verify_fail (csum_nonzero := hnz1) .., .zero_bad_addrs (csum_zero := hz2) .. =>
    exact absurd hz2 hnz1
  | .verify_fail (csum_nonzero := hnz1) .., .zero_refused (csum_zero := hz2) .. =>
    exact absurd hz2 hnz1
  | .verify_fail (csum_nonzero := hnz1) .., .zero_accepted (csum_zero := hz2) .. =>
    exact absurd hz2 hnz1
  | .verify_fail (verify_run := hv1) .., .verify_ok (verify_run := hv2) .. =>
    exact absurd (VerifyRun.det hv1 hv2).1 (by decide)
  | .verify_fail (verify_run := hv1) .., .verify_fail (verify_run := hv2) .. =>
    obtain ⟨_, rfl⟩ := VerifyRun.det hv1 hv2
    exact ⟨rfl, rfl⟩

/-- Every run of `datagram::receive` produces the same outcome and step count. -/
theorem ReceiveRun.det {T : Type} {inst : datagram.ReceiveTunnels T} {bytes : Slice U8}
    {context : datagram.ReceiveContext} {tunnels : T}
    {out1 out2 : datagram.ReceiveOutcome} {s1 s2 : Nat}
    (r1 : ReceiveRun inst bytes context tunnels out1 s1)
    (r2 : ReceiveRun inst bytes context tunnels out2 s2) :
    out1 = out2 ∧ s1 = s2 := by
  match r1, r2 with
  | .invalid_source (zero_err_run := hz1) .., .invalid_source (zero_err_run := hz2) .. =>
    obtain ⟨rfl, rfl⟩ := IsZeroChecksumErrorRun.det hz1 hz2
    exact ⟨rfl, rfl⟩
  | .invalid_source (is_invalid := hi1) .., .read_refused (is_valid := hv2) .. =>
    rw [hi1] at hv2; cases hv2
  | .invalid_source (is_invalid := hi1) .., .read_ok (is_valid := hv2) .. =>
    rw [hi1] at hv2; cases hv2
  | .read_refused (is_valid := hv1) .., .invalid_source (is_invalid := hi2) .. =>
    rw [hv1] at hi2; cases hi2
  | .read_refused (zero_err_run := hz1) (read_run := hr1) ..,
    .read_refused (zero_err_run := hz2) (read_run := hr2) .. =>
    obtain ⟨rfl, rfl⟩ := IsZeroChecksumErrorRun.det hz1 hz2
    obtain ⟨heq, rfl⟩ := DatagramReadRun.det hr1 hr2
    cases heq
    exact ⟨rfl, rfl⟩
  | .read_refused (read_run := hr1) .., .read_ok (read_run := hr2) .. =>
    obtain ⟨heq, _⟩ := DatagramReadRun.det hr1 hr2
    cases heq
  | .read_ok (is_valid := hv1) .., .invalid_source (is_invalid := hi2) .. =>
    rw [hv1] at hi2; cases hi2
  | .read_ok (read_run := hr1) .., .read_refused (read_run := hr2) .. =>
    obtain ⟨heq, _⟩ := DatagramReadRun.det hr1 hr2
    cases heq
  | .read_ok (zero_err_run := hz1) (read_run := hr1) (datagram_run := hd1) ..,
    .read_ok (zero_err_run := hz2) (read_run := hr2) (datagram_run := hd2) .. =>
    obtain ⟨rfl, rfl⟩ := IsZeroChecksumErrorRun.det hz1 hz2
    obtain ⟨heq, rfl⟩ := DatagramReadRun.det hr1 hr2
    cases heq
    obtain ⟨rfl, rfl⟩ := receive_datagram_det hd1 hd2
    exact ⟨rfl, rfl⟩

/-- Exact step count of `datagram::receive` from its inputs. -/
noncomputable def receiveSteps {T : Type} (inst : datagram.ReceiveTunnels T) (bytes : Slice U8)
    (context : datagram.ReceiveContext) (tunnels : T) : Nat :=
  open Classical in
  if h : ∃ out w, ReceiveRun inst bytes context tunnels out w then
    h.choose_spec.choose
  else 0

private theorem reply_port_ok (src_port : Std.U16) :
    (if src_port = 0#u16 then ok none else ok (some src_port)) =
    ok (if src_port = 0#u16 then none else some src_port) := by
  split <;> rfl

theorem receive_to_run {T : Type} {inst : datagram.ReceiveTunnels T} {bytes : Slice U8}
    {context : datagram.ReceiveContext} {tunnels : T} {out : datagram.ReceiveOutcome}
    (h : datagram.receive inst bytes context tunnels = ok out) :
    ReceiveRun inst bytes context tunnels out (receiveSteps inst bytes context tunnels) := by
  have hrun : ∃ w, ReceiveRun inst bytes context tunnels out w := by
    unfold datagram.receive at h
    obtain ⟨zero_log, hz, h1⟩ := Library.bind_ok_inv h
    have hrz := is_zero_checksum_error_to_run hz
    cases hsrc : context.source with
    | Invalid =>
      rw [hsrc] at h1
      simp only [bind_ok, ↓reduceIte, reject_eq, Result.ok.injEq] at h1
      subst h1
      exact ⟨_, .invalid_source hrz hsrc⟩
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
          exact ⟨_, .read_refused hrz hsrc hrr⟩
        | Length =>
          dsimp only at h2
          rw [reject_eq, Result.ok.injEq] at h2
          subst h2
          exact ⟨_, .read_refused hrz hsrc hrr⟩
        | Exceeds =>
          dsimp only at h2
          rw [reject_eq, Result.ok.injEq] at h2
          subst h2
          exact ⟨_, .read_refused hrz hsrc hrr⟩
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
            exact ⟨_, .read_ok hrz hsrc hrr (.zero_not_permitted hcz hrp)⟩
          | true =>
            simp only [↓reduceIte] at h3
            obtain ⟨b2, hb2, h4⟩ := Library.bind_ok_inv h3
            have hra := zero_checksum_addresses_valid_to_run hb2
            cases b2 with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, reject_eq, Result.ok.injEq] at h4
              subst h4
              exact ⟨_, .read_ok hrz hsrc hrr (.zero_bad_addrs hcz hrp hra)⟩
            | true =>
              simp only [↓reduceIte, refuses_no_checksum_eq, bind_ok] at h4
              cases href : refusesNoChecksumValue context with
              | true =>
                simp only [href, ↓reduceIte, reject_eq, Result.ok.injEq] at h4
                subst h4
                exact ⟨_, .read_ok hrz hsrc hrr (.zero_refused hcz hrp hra href)⟩
              | false =>
                simp only [href, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h4
                subst h4
                exact ⟨_, .read_ok hrz hsrc hrr (.zero_accepted hcz hrp hra href)⟩
        · simp only [hcz, ↓reduceIte] at h2
          obtain ⟨b1, hb1, h3⟩ := Library.bind_ok_inv h2
          have hrv := verify_to_run hb1
          cases b1 with
          | true =>
            simp only [↓reduceIte, Result.ok.injEq] at h3
            subst h3
            exact ⟨_, .read_ok hrz hsrc hrr (.verify_ok hcz hrv)⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, reject_eq, Result.ok.injEq] at h3
            subst h3
            exact ⟨_, .read_ok hrz hsrc hrr (.verify_fail hcz hrv)⟩
  obtain ⟨w, run⟩ := hrun
  have hst : receiveSteps inst bytes context tunnels = w := by
    unfold receiveSteps
    have hex : ∃ o s, ReceiveRun inst bytes context tunnels o s := ⟨out, w, run⟩
    simp only [hex, ↓reduceDIte]
    exact (ReceiveRun.det hex.choose_spec.choose_spec run).2
  rwa [hst]

private theorem receive_datagram_eval {T : Type} {inst : datagram.ReceiveTunnels T}
    {d : datagram.Datagram} {context : datagram.ReceiveContext} {tunnels : T}
    {zero_log : Bool} {out : datagram.ReceiveOutcome} {wd : Nat}
    (h : ReceiveDatagramRun inst d context tunnels zero_log out wd) :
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
    {context : datagram.ReceiveContext} {tunnels : T} {out : datagram.ReceiveOutcome}
    {steps : Nat} (run : ReceiveRun inst bytes context tunnels out steps) :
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
      ReceiveRun inst bytes context tunnels out (receiveSteps inst bytes context tunnels) :=
  ⟨receive_to_run, receive_of_run⟩

end ProtoUdpEffect
